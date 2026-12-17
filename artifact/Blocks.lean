import Std

/- The actual word-cover predicate and a way to put independent tests into one string.
   Coordinates use integers so a word can start before a local test's first letter.
   h is the word length minus one. -/
namespace EqualCover

abbrev Text := Int → Nat
abbrev Pos (h : Int) := {i : Int // 0 ≤ i ∧ i ≤ h}
abbrev Word (h : Int) := Pos h → Nat
abbrev Dict (h : Int) := List (Word h)

variable {h : Int}

def solo (h : Int) (a : Nat) (x : Int) : Word h :=
  fun j => if j.val = x then a else 0

def piece (X : Text) (h p : Int) : Word h := fun j => X (p+j.val)

structure Block where
  size : Int
  val : Text
  pos : 0 < size
  zero : ∀ i, i < 0 ∨ size ≤ i → val i = 0

/-- Standard coverage. Every used occurrence must fit in the finite text. -/
def Covers (D : Dict h) (B : Block) : Prop :=
  ∀ i, 0 ≤ i → i < B.size →
    ∃ s, 0 ≤ s ∧ s+h < B.size ∧ s ≤ i ∧ i ≤ s+h ∧ piece B.val h s ∈ D

def Affordable (B : Block) (h : Int) (budget : Nat) : Prop :=
  ∃ D : Dict h, D.length ≤ budget ∧ Covers D B

/-- Local coverage. The block extends by zeros, only its core must be covered. -/
def Inside (D : Dict h) (B : Block) : Prop :=
  ∀ i, 0 ≤ i → i < B.size → ∃ s, s ≤ i ∧ i ≤ s+h ∧ piece B.val h s ∈ D

def Ends (D : Dict h) : Prop := solo h 1 0 ∈ D ∧ solo h 1 h ∈ D

def cat (A B : Block) : Block where
  size := A.size + B.size
  val i := if i < A.size then A.val i else B.val (i-A.size)
  pos := by have := A.pos; have := B.pos; omega
  zero := by
    intro i hi
    have ap := A.pos
    have bp := B.pos
    split
    · apply A.zero; omega
    · apply B.zero; omega

def Slice (A B : Block) (b : Int) : Prop :=
  0 ≤ b ∧ b+A.size ≤ B.size ∧ ∀ i, 0 ≤ i → i < A.size → B.val (b+i) = A.val i

theorem same_slice (A : Block) : Slice A A 0 := by
  refine ⟨by omega, by omega, ?_⟩
  intro i _ _
  simp

theorem join_slice {A B C : Block} {a b : Int} (s : Slice A B a) (t : Slice B C b) :
    Slice A C (b+a) := by
  obtain ⟨h1,h2,h3⟩ := s
  obtain ⟨h4,h5,h6⟩ := t
  refine ⟨by omega, by omega, ?_⟩
  intro j j0 j1
  rw [Int.add_assoc, h6 _ (by omega) (by omega), h3 j j0 j1]

theorem left_slice (A B : Block) : Slice A (cat A B) 0 := by
  have := B.pos
  refine ⟨by omega, show 0 + A.size ≤ A.size + B.size by omega, ?_⟩
  intro i _ hi
  simp [cat,hi]

theorem right_slice (A B : Block) : Slice B (cat A B) A.size := by
  refine ⟨Int.le_of_lt A.pos, by simp [cat], ?_⟩
  intro i hi _
  have le : ¬ A.size+i < A.size := by omega
  simp [cat,le, show A.size+i-A.size = i by omega]

theorem hit_slice {D : Dict h} {A B : Block} {a i : Int}
    (sub : Slice A B a) (ok : Covers D A) (lo : 0 ≤ i) (hi : i < A.size) :
    ∃ s, 0 ≤ s ∧ s+h < B.size ∧ s ≤ a+i ∧ a+i ≤ s+h ∧ piece B.val h s ∈ D := by
  obtain ⟨s,sl,sr,s0,s1,sm⟩ := ok i lo hi
  obtain ⟨p,q,r⟩ := sub
  refine ⟨a+s, by omega, by omega, by omega, by omega, ?_⟩
  have eq : piece B.val h (a+s) = piece A.val h s := by
    funext j
    have ⟨u,v⟩ := j.property
    unfold piece
    rw [Int.add_assoc, r (s+j.val) (by omega) (by omega)]
  rwa [eq]

theorem join_cover {D : Dict h} {A B : Block} (a : Covers D A) (b : Covers D B) :
    Covers D (cat A B) := by
  intro i h0 h1
  change i < A.size+B.size at h1
  by_cases hi : i < A.size
  · simpa using hit_slice (left_slice A B) a h0 hi
  · have h2 := hit_slice (right_slice A B) b (i:=i-A.size) (by omega) (by omega)
    rwa [show A.size + (i-A.size) = i by omega] at h2

def border (h : Int) (hh : 0 < h) (s : Int) (lo : 0 ≤ s) (hi : s ≤ h) : Block where
  size := h+1
  val i := if i = s then 1 else 0
  pos := by omega
  zero := by
    intro i hz
    exact if_neg (by omega)

abbrev startB (h : Int) (hh : 0 < h) := border h hh 0 (by omega) (by omega)
abbrev endB (h : Int) (hh : 0 < h) := border h hh h (by omega) (by omega)

theorem border_word (hh : 0 < h) (s : Int) (lo : 0 ≤ s) (hi : s ≤ h) :
    piece (border h hh s lo hi).val h 0 = solo h 1 s := by
  funext j
  simp [border,piece,solo]

theorem border_ok {D : Dict h} (hh : 0 < h) (s : Int) (lo : 0 ≤ s) (hi : s ≤ h)
    (mem : solo h 1 s ∈ D) : Covers D (border h hh s lo hi) := by
  intro i h0 h1
  change i < h+1 at h1
  exact ⟨0, by omega, show 0+h < h+1 by omega, h0, by omega, by rwa [border_word]⟩

def framed (h : Int) (hh : 0 < h) (A : Block) :=
  cat (startB h hh) (cat A (endB h hh))

theorem frame_size (hh : 0 < h) (A : Block) :
    (framed h hh A).size = h+1+(A.size+(h+1)) := rfl

theorem core_symbol (hh : 0 < h) (A : Block) (i : Int)
    (l : -h ≤ i) (r : i < A.size+h) :
    (framed h hh A).val (h+1+i) = A.val i := by
  change (if h+1+i < h+1 then (if h+1+i = 0 then 1 else 0)
    else (if h+1+i-(h+1) < A.size then A.val (h+1+i-(h+1))
      else if h+1+i-(h+1)-A.size = h then 1 else 0)) = A.val i
  rw [show h+1+i-(h+1) = i by omega]
  by_cases hi : i < 0
  · rw [if_pos (by omega), if_neg (by omega), A.zero i (Or.inl hi)]
  · rw [if_neg (by omega)]
    split
    · rfl
    · rw [if_neg (by omega), A.zero i (by omega)]

theorem core_word (hh : 0 < h) (A : Block) (s : Int)
    (l : -h ≤ s) (r : s < A.size) :
    piece (framed h hh A).val h (h+1+s) = piece A.val h s := by
  funext j
  have ⟨u,v⟩ := j.property
  unfold piece
  rw [Int.add_assoc, core_symbol hh A (s+j.val) (by omega) (by omega)]

theorem inside_framed {D : Dict h} (hh : 0 < h) {B A : Block} {b : Int}
    (sub : Slice (framed h hh A) B b) (cov : Covers D B) :
    Inside D A := by
  intro i i0 i1
  obtain ⟨b0,b1,eq⟩ := sub
  rw [frame_size] at b1
  obtain ⟨s,_,_,sl,sr,sm⟩ := cov (b+(h+1+i)) (by omega) (by omega)
  let j := s-b-(h+1)
  have l : -h ≤ j := by unfold j; omega
  have r : j < A.size := by unfold j; omega
  refine ⟨j, by unfold j; omega, by unfold j; omega, ?_⟩
  have same : piece B.val h s = piece (framed h hh A).val h (h+1+j) := by
    funext a
    have ⟨ha,hA⟩ := a.property
    have aux := eq (h+1+j+a.val) (by omega) (by rw [frame_size]; omega)
    rw [show b + (h+1+j+a.val) = s+a.val by unfold j; omega] at aux
    exact aux
  rwa [← core_word hh A j l r, ← same]

theorem framed_ok {D : Dict h} (hh : 0 < h) {A : Block}
    (ends : Ends D) (inside : Inside D A) : Covers D (framed h hh A) := by
  intro i i0 i1
  rw [frame_size] at i1
  by_cases first : i < h+1
  · have z : Covers D (startB h hh) := border_ok hh _ _ _ ends.1
    simpa [framed] using hit_slice (left_slice _ (cat A (endB h hh))) z i0 first
  by_cases last : h+1+A.size ≤ i
  · have z : Covers D (endB h hh) := border_ok hh _ _ _ ends.2
    have sl : Slice (endB h hh) (framed h hh A) (h+1+A.size) :=
      join_slice (right_slice A _) (right_slice (startB h hh) _)
    have hp := hit_slice sl z (i:=i-(h+1+A.size)) (by omega) (show _ < h+1 by omega)
    rwa [show h+1+A.size + (i-(h+1+A.size)) = i by omega] at hp
  obtain ⟨s,sl,sr,sm⟩ := inside (i-(h+1)) (by omega) (by omega)
  exact ⟨h+1+s, by omega, by rw [frame_size]; omega, by omega, by omega,
    by rwa [core_word hh A s (by omega) (by omega)]⟩

def chain (h : Int) (hh : 0 < h) : List Block → Block
  | [] => endB h hh
  | x::xs => cat (framed h hh x) (chain h hh xs)

def together (h : Int) (hh : 0 < h) (xs : List Block) :=
  cat (startB h hh) (chain h hh xs)

theorem chain_end (hh : 0 < h) (xs : List Block) :
    ∃ b, Slice (endB h hh) (chain h hh xs) b ∧ b+(h+1) = (chain h hh xs).size := by
  induction xs with
  | nil =>
    exact ⟨0, same_slice _, show 0+(h+1) = h+1 by omega⟩
  | cons x xs ih =>
    obtain ⟨b,s,e⟩ := ih
    rw [chain]
    refine ⟨_, join_slice s (right_slice _ _), ?_⟩
    simp only [cat]
    omega

theorem chain_sub (hh : 0 < h) (xs : List Block) (x : Block) (hx : x ∈ xs) :
    ∃ b, Slice (framed h hh x) (chain h hh xs) b := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with hxy | hy
    · subst y
      rw [chain]
      exact ⟨_, left_slice _ _⟩
    · obtain ⟨b,s⟩ := ih hy
      rw [chain]
      exact ⟨_, join_slice s (right_slice _ _)⟩

theorem fixed_ends {D : Dict h} (hh : 0 < h) (xs : List Block)
    (cov : Covers D (together h hh xs)) : Ends D := by
  let X := together h hh xs
  have lp := X.pos
  change Covers D X at cov
  constructor
  · obtain ⟨s,x,_,y,_,mem⟩ := cov 0 (by omega) lp
    have sl : Slice (startB h hh) X 0 := left_slice _ _
    have eq : piece X.val h s = piece (startB h hh).val h 0 := by
      funext j
      obtain ⟨l,r⟩ := j.property
      unfold piece
      rw [show s = 0 by omega,Int.zero_add]
      simpa using sl.2.2 j.val l (show j.val < h+1 by omega)
    rw [eq,border_word] at mem
    exact mem
  · obtain ⟨b,sl,hb⟩ := chain_end hh xs
    have sr : Slice (endB h hh) X (h+1+b) := join_slice sl (right_slice (startB h hh) _)
    have size : X.size = h+1+(chain h hh xs).size := rfl
    obtain ⟨s,_,y,_,z,mem⟩ := cov (X.size-1) (by omega) (by omega)
    have eq : piece X.val h s = piece (endB h hh).val h 0 := by
      funext j
      obtain ⟨l,r⟩ := j.property
      unfold piece
      rw [show s = h+1+b by omega, Int.zero_add]
      exact sr.2.2 j.val l (show j.val < h+1 by omega)
    rw [eq,border_word] at mem
    exact mem

/-- Complete reduction from local tests to one ordinary finite text. -/
theorem put_together {D : Dict h} (hh : 0 < h) (xs : List Block) :
    Covers D (together h hh xs) ↔ Ends D ∧ (∀ A ∈ xs, Inside D A) := by
  constructor
  · intro cov
    refine ⟨fixed_ends hh xs cov, ?_⟩
    intro A mem
    obtain ⟨b,s⟩ := chain_sub hh xs A mem
    exact inside_framed hh (join_slice s (right_slice (startB h hh) _)) cov
  · rintro ⟨ends, good⟩
    apply join_cover
    · exact border_ok hh 0 _ _ ends.1
    induction xs with
    | nil => exact border_ok hh h (by omega) (by omega) ends.2
    | cons x xs ih =>
      rw [chain]
      exact join_cover (framed_ok hh ends (good x (by simp)))
        (ih (by intro A hx; exact good _ (List.mem_cons_of_mem _ hx)))

#print axioms put_together

end EqualCover
