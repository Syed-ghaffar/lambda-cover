import Std

/- Cell coding for dictionary counts. A letter is an a-bit vector, stored
   as a predicate on natural indices 0 through a-1. Words may start on any
   bit. Input outside the queried interval is immaterial. -/
namespace CellCode

abbrev Source := Nat → Nat → Prop
abbrev Stream := Nat → Prop
def half (a : Nat) := 4 + 2*a
def size (a : Nat) := half a + half a

def cell (a : Nat) (letter : Nat → Prop) (r : Nat) : Prop :=
  r < 3 ∨ ∃ i, i < a ∧ letter i ∧ (r = 4+2*i ∨ r = half a+4+2*i)

def pack (a : Nat) (x : Source) : Stream :=
  fun t => cell a (x (t / size a)) (t % size a)

def three (w : Stream) (s : Nat) : Prop := w s ∧ w (s+1) ∧ w (s+2)

def EqualAt (w v : Stream) (i j n : Nat) : Prop :=
  ∀ t, t < n → (w (i+t) ↔ v (j+t))

def address (a q u : Nat) := size a*q+u

def rounded (a q u : Nat) := if u ≤ half a then q else q+1

def offset (a u : Nat) : Int :=
  if u ≤ half a then (u : Int) else (u : Int)-(size a : Int)

variable {a q q' u v k i j r : Nat} {X Y : Source}

theorem size_pos (a : Nat) : 0 < size a := by unfold size half; omega

theorem unpack (X : Source) (q : Nat) (hr : r < size a) :
    pack a X (size a*q+r) ↔ cell a (X q) r := by
  unfold pack
  rw [Nat.mul_add_div (size_pos a),Nat.div_eq_of_lt hr,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

private theorem even_bit (on : cell a (X q) r) :
    r < 3 ∨ ∃ t, r=4+2*t := by
  rcases on with h | ⟨j,_,_,h|h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,h⟩
  · unfold half at h
    exact Or.inr ⟨2+a+j,by omega⟩

theorem marker (X : Source) (q : Nat) (hu : u < size a) :
    three (pack a X) (size a*q+u) ↔ u=0 := by
  have width : size a=8+4*a := by unfold size half; omega
  constructor
  · rintro ⟨f,g,h⟩
    have u1 := even_bit ((unpack X q hu).mp f)
    have first : u+1 < size a := by
      rcases u1 with l|⟨t,l⟩ <;> omega
    rw [Nat.add_assoc] at g
    have u2 := even_bit ((unpack X q first).mp g)
    have second : u+2 < size a := by
      rcases u2 with l|⟨t,l⟩ <;> omega
    rw [Nat.add_assoc] at h
    have u3 := even_bit ((unpack X q second).mp h)
    rcases u1 with l|⟨t,l⟩ <;> rcases u2 with m|⟨s,m⟩ <;>
      rcases u3 with z|⟨p,z⟩ <;> omega
  · intro eq
    unfold three
    rw [Nat.add_assoc,Nat.add_assoc]
    exact ⟨(unpack X q hu).mpr (Or.inl (by omega)),
      (unpack X q (show u+1 < size a by omega)).mpr (Or.inl (by omega)),
      (unpack X q (show u+2 < size a by omega)).mpr (Or.inl (by omega))⟩

theorem read_phase (X : Source) (q : Nat) (hu : u < size a) (hr : r < size a) :
    three (pack a X) (address a q u+r) ↔ u+r=0 ∨ u+r=size a := by
  unfold address
  by_cases low : u+r < size a
  · rw [Nat.add_assoc,marker X q low]
    omega
  · have rem : u+r-size a < size a := by omega
    have eq : size a*q+u+r=size a*(q+1)+(u+r-size a) := by
      rw [Nat.mul_succ]
      omega
    rw [eq,marker X (q+1) rem]
    omega

theorem same_phase (hu : u < size a) (hv : v < size a) (hk : 2 ≤ k)
    (same : EqualAt (pack a X) (pack a Y) (address a q u) (address a q' v) (size a*k)) :
    u=v := by
  let r := if u=0 then 0 else size a-u
  have hr : r < size a := by unfold r; split <;> omega
  have z : u+r=0 ∨ u+r=size a := by unfold r; split <;> omega
  have big := Nat.mul_le_mul_left (size a) hk
  rw [Nat.mul_two] at big
  have width : size a=8+4*a := by unfold size half; omega
  have start := (read_phase X q hu hr).mpr z
  have finish : three (pack a Y) (address a q' v+r) := by
    unfold three at start ⊢
    rw [Nat.add_assoc,Nat.add_assoc] at start ⊢
    exact ⟨(same r (by omega)).mp start.1,(same (r+1) (by omega)).mp start.2.1,
      (same (r+2) (by omega)).mp start.2.2⟩
  have endHere := (read_phase Y q' hv hr).mp finish
  omega

theorem payload (X : Source) (q : Nat) (hj : j < a) (r : Nat)
    (hr : r=4+2*j ∨ r=half a+4+2*j) :
    pack a X (size a*q+r) ↔ X q j := by
  have h : half a=4+2*a := rfl
  have bound : r < size a := by unfold size; omega
  rw [unpack X q bound]
  constructor
  · rintro (early|⟨i,hi,bit,addr⟩)
    · omega
    rwa [show j=i by omega]
  exact fun bit => Or.inr ⟨j,hj,bit,hr⟩

/-- The offset of a source bit inside the binary word, and the copy that survives. -/
def kept (a u j : Nat) := if u ≤ half a then half a+4+2*j else 4+2*j

def localBit (a u j : Nat) :=
  if u ≤ half a then half a+4+2*j-u else size a+4+2*j-u

theorem local_lt (hu : u < size a) (hj : j < a) : localBit a u j < size a := by
  unfold localBit size half at *
  split <;> omega

theorem bit_address (q i j : Nat) (hu : u < size a) :
    address a q u + (size a*i + localBit a u j) =
      size a*(rounded a q u+i) + kept a u j := by
  have h : size a=half a+half a := rfl
  have w : half a=4+2*a := rfl
  unfold address localBit kept rounded
  by_cases l : u ≤ half a
  · simp only [if_pos l,Nat.mul_add]
    omega
  · simp only [if_neg l,Nat.mul_add,Nat.mul_one]
    omega

theorem read_bit (X : Source) (q i : Nat) (hu : u < size a) (hj : j < a) :
    pack a X (address a q u + (size a*i + localBit a u j)) ↔
    X (rounded a q u+i) j := by
  rw [bit_address q i j hu]
  refine payload X _ hj _ ?_
  unfold kept
  split <;> simp

/-- Equality of arbitrary binary factors preserves phase and source identity. -/
theorem recover (hu : u < size a) (hv : v < size a) (hk : 2 ≤ k)
    (same : EqualAt (pack a X) (pack a Y) (address a q u) (address a q' v) (size a*k)) :
    u=v ∧ ∀ i, i < k → ∀ j, j < a →
      (X (rounded a q u+i) j ↔ Y (rounded a q' v+i) j) := by
  have eq := same_phase hu hv hk same
  subst v
  refine ⟨rfl,?_⟩
  intro i hi j hj
  have border := Nat.mul_le_mul_left (size a) (show i+1 ≤ k by omega)
  rw [Nat.mul_succ] at border
  have last := local_lt hu hj
  exact (read_bit X q i hu hj).symm.trans
    ((same (size a*i + localBit a u j) (by omega)).trans (read_bit Y q' i hu hj))

theorem offset_eq (a q u : Nat) :
    (address a q u : Int) = (size a : Int) * (rounded a q u : Int) + offset a u := by
  unfold address rounded offset
  split <;> simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.mul_add,Int.mul_one]
  all_goals omega

theorem offset_range (hu : u < size a) :
    -(half a : Int) < offset a u ∧ offset a u ≤ (half a : Int) := by
  have w := size_pos a
  unfold offset size at *
  split <;> omega

theorem centered (a u : Nat) (hu : u < size a) (h : offset a u = 0) : u = 0 := by
  unfold offset at h
  split at h <;> omega

end CellCode
