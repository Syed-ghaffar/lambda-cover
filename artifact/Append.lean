import Std

/- The cache transfer on page 13. Coordinates are zero based. A word is an actual
   function of its W characters. A list can contain duplicates. Removing duplicate
   starts or sorting a list does not alter the coverage predicate or increase cost. -/
namespace Prefix

abbrev Word (w : Nat) := Fin w → Nat
abbrev Text := Nat → Nat

def piece (w : Nat) (f : Text) (start : Nat) : Word w :=
  fun j => f (start+j.val)

/-- Full words must fit, but only their initial s letters count towards coverage.
    The target interval is [0, n-w+s). Its extremes enforce both endpoint starts. -/
def Layout {w : Nat} (s n : Nat) (f : Text) (free paid : List (Word w))
    (rows : List Nat) : Prop :=
  (∀ a ∈ rows, a+w ≤ n ∧ (piece w f a ∈ free ∨ piece w f a ∈ paid)) ∧
  ∀ j, j+w < n+s → ∃ a ∈ rows, a ≤ j ∧ j < a+s

structure Cut where
  w : Nat
  s : Nat
  n : Nat
  m : Nat
  alphabet : Nat
  X : Text
  ns : 0 < s
  sw : s < w
  fit : w ≤ n
  old : 0 < m
  bounded : ∀ i, i < n → X i < alphabet

namespace Cut
variable (c : Cut)

abbrev A := c.m*c.s
abbrev oldLength := c.A+(c.w-c.s)
abbrev newLength := c.A+c.n

def extended : Text :=
  fun j => if j<c.A then c.alphabet+j else c.X (j-c.A)

def front : List Nat := (List.range c.m).map (fun i => i*c.s)

def cache : List (Word c.w) := c.front.map (piece c.w c.extended)

def short (a : Nat) := a-c.A

def convert (v : Word c.w) : Word c.w :=
  if v ⟨0,Nat.lt_trans c.ns c.sw⟩ < c.alphabet then v else piece c.w c.X 0

/-- The prior index consists of the regular stride positions, including the tail. -/
theorem front_row (i : Nat) (hi : i<c.m) : i*c.s ∈ c.front :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem front_extent {a : Nat} (ha : a ∈ c.front) : a+c.s ≤ c.A := by
  obtain ⟨i,p,rfl⟩ := List.mem_map.mp ha
  have hi := List.mem_range.mp p
  have step := Nat.mul_le_mul_right c.s (show i+1 ≤ c.m by omega)
  rw [Nat.add_mul, Nat.one_mul] at step
  exact step

theorem front_hits {x : Nat} (hx : x<c.A) : ∃ a ∈ c.front, a ≤ x ∧ x<a+c.s := by
  have h := c.ns
  have i : x/c.s < c.m := (Nat.div_lt_iff_lt_mul h).mpr hx
  refine ⟨_,c.front_row _ i,Nat.div_mul_le_self x c.s,?_⟩
  have rem := Nat.mod_lt x h
  have eq := Nat.div_add_mod x c.s
  rw [Nat.mul_comm] at eq
  omega

theorem old_valid : Layout c.s c.oldLength c.extended c.cache [] c.front := by
  have hs := c.sw
  constructor
  · intro a ha
    have bound := c.front_extent ha
    exact ⟨by unfold oldLength; omega, Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩
  · intro x hx
    apply c.front_hits
    unfold oldLength at hx
    omega

theorem first_letter (a : Nat) :
    (piece c.w c.extended a) ⟨0,Nat.lt_trans c.ns c.sw⟩ =
      (if a<c.A then c.alphabet+a else c.X (a-c.A)) := by
  simp [piece,extended]

theorem disjoint {a b : Nat} (ha : a+c.w ≤ c.newLength) (hb : b ∈ c.front)
    (eq : piece c.w c.extended a = piece c.w c.extended b) : a = b := by
  have hs := c.ns
  have hw := c.sw
  have n := c.fit
  have bound := c.front_extent hb
  unfold newLength at ha
  have e := congrFun eq ⟨0,Nat.lt_trans c.ns c.sw⟩
  rw [c.first_letter a, c.first_letter b, if_pos (show b<c.A by omega)] at e
  split at e
  · omega
  · have := c.bounded (a-c.A) (by omega)
    omega

theorem unique_cache {i j : Nat} (hi : i<c.m) (hj : j<c.m)
    (eq : piece c.w c.extended (i*c.s) = piece c.w c.extended (j*c.s)) : i=j := by
  have bound := c.front_extent (c.front_row i hi)
  have fit := c.fit
  have mem := c.disjoint (by unfold newLength; omega) (c.front_row j hj) eq
  exact Nat.eq_of_mul_eq_mul_right c.ns mem

theorem not_free {a : Nat} (ha : a+c.w ≤ c.newLength) (after : c.A<a+c.s) :
    piece c.w c.extended a ∉ c.cache := by
  intro mem
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
  have e := c.disjoint ha hb eq.symm
  have := c.front_extent hb
  omega

theorem internal {a : Nat} (ha : c.A≤a) :
    piece c.w c.extended a = piece c.w c.X (c.short a) := by
  funext j
  unfold piece extended short
  rw [if_neg (show ¬a+j.val<c.A by omega),show a+j.val-c.A=a-c.A+j.val by omega]

theorem converted {a : Nat} (ha : a+c.w ≤ c.newLength) :
    c.convert (piece c.w c.extended a) = piece c.w c.X (c.short a) := by
  unfold convert
  rw [c.first_letter a]
  by_cases before : a<c.A
  · rw [if_pos before, if_neg (by omega)]
    rw [show c.short a = 0 by unfold short; omega]
  · have ns := c.ns
    have sw := c.sw
    have word := c.bounded (a-c.A) (by unfold newLength at ha; omega)
    rw [if_neg before, if_pos word]
    exact c.internal (by omega)

def retained (xs : List Nat) := (xs.filter fun a => decide (c.A<a+c.s)).map c.short

/-- Any feasible update yields a cover of the full suffix X. -/
theorem lower {D : List (Word c.w)} {xs : List Nat}
    (ok : Layout c.s c.newLength c.extended c.cache D xs) :
    Layout c.s c.n c.X [] (D.map c.convert) (c.retained xs) ∧
      (D.map c.convert).length = D.length ∧ (c.retained xs).length ≤ xs.length := by
  obtain ⟨fits,full⟩ := ok
  have fit := c.fit
  refine ⟨⟨?_,?_⟩,by simp,?_⟩
  · intro u hu
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hu
    obtain ⟨m,h⟩ := List.mem_filter.mp mem
    obtain ⟨inside,off⟩ := fits a m
    have paid := off.resolve_left (c.not_free inside (of_decide_eq_true h))
    exact ⟨by unfold short; unfold newLength at inside; omega,
           Or.inr (List.mem_map.mpr ⟨piece c.w c.extended a,paid,c.converted inside⟩)⟩
  · intro i hi
    obtain ⟨a,m,l,r⟩ := full (c.A+i) (by unfold newLength; omega)
    refine ⟨c.short a,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨m,decide_eq_true (by omega)⟩,rfl⟩,
      by unfold short; omega, by unfold short; omega⟩
  · simp only [retained,List.length_map]
    apply List.length_filter_le

/-- Prepend the old starts and translate the suffix starts. Every old hit stays free. -/
theorem upper {D : List (Word c.w)} {xs : List Nat}
    (ok : Layout c.s c.n c.X [] D xs) :
    Layout c.s c.newLength c.extended c.cache D (c.front ++ xs.map (fun a => c.A+a)) ∧
    (c.front ++ xs.map (fun a => c.A+a)).length = c.m + xs.length := by
  have n := c.fit
  obtain ⟨fits,full⟩ := ok
  refine ⟨⟨?_,?_⟩,by simp [front]⟩
  · intro u hu
    rcases List.mem_append.mp hu with left | right
    · have bound := c.front_extent left
      exact ⟨by unfold newLength; omega,Or.inl (List.mem_map.mpr ⟨u,left,rfl⟩)⟩
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp right
    obtain ⟨bound,m⟩ := fits a mem
    refine ⟨by unfold newLength; omega,Or.inr ?_⟩
    rw [c.internal (by omega),show c.short (c.A+a)=a by unfold short; omega]
    simpa using m
  · intro i hi
    by_cases prev : i<c.A
    · obtain ⟨a,m,l,r⟩ := c.front_hits prev
      exact ⟨a,List.mem_append.mpr (Or.inl m),l,r⟩
    obtain ⟨a,m,l,r⟩ := full (i-c.A) (by unfold newLength at hi; omega)
    exact ⟨c.A+a,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,m,rfl⟩)), by omega, by omega⟩

theorem small_edit (pad : 100*c.n ≤ c.A) :
    c.oldLength < c.newLength ∧ 100*(c.newLength-c.oldLength) ≤ c.oldLength := by
  have := c.sw
  have := c.fit
  have := c.ns
  unfold oldLength newLength
  omega

theorem row_bound {C R : Nat} (cap : c.newLength+c.s ≤ C*c.s+c.w)
    (pad : 200*R ≤ c.m) {xs : List Nat} (size : xs.length ≤ 2*R) :
    c.m+xs.length ≤ C+C/100 := by
  have n := c.fit
  have s := c.ns
  have enough : c.m ≤ C := by
    apply Nat.le_of_not_gt
    intro fail
    have := Nat.mul_le_mul_right c.s (show C ≤ c.m by omega)
    unfold newLength A at cap
    omega
  omega

#print axioms old_valid
#print axioms unique_cache
#print axioms lower
#print axioms upper
#print axioms small_edit
#print axioms row_bound

end Cut
end Prefix
