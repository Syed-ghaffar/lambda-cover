import Binary

/- Why unaligned windows add no dictionaries in the anchored construction.
   A projected word has a single phase once the distinct-word budget is
   tight. A gap of exactly k defines a directed inequality on the phases.
   Intervening projected occurrences are tested against the entire dictionary,
   even those that the particular covering layout does not use. -/
namespace CellCode

universe u
variable {α : Type u}

theorem short_gap {l r k : Nat} {x y b : Int}
    (bp : 0 < b) (spread : x < y+b)
    (fits : b*r+y ≤ b*l+x+b*k) : r ≤ l+k := by
  by_cases large : l+k+1 ≤ r
  · have z := Int.mul_le_mul_of_nonneg_left
      (show (l : Int)+(k : Int)+1 ≤ (r : Int) by omega) (show 0 ≤ b by omega)
    rw [Int.mul_add,Int.mul_add,Int.mul_one] at z
    omega
  omega

theorem near_keeps_gap {a q v u t k : Nat}
    (hu : u < size a) (hv : v < size a)
    (gap : address a t v ≤ address a q u + size a*k) :
    rounded a t v ≤ rounded a q u + k := by
  have bp := size_pos a
  have m := offset_range hu
  have n := offset_range hv
  apply short_gap (x:=offset a u) (y:=offset a v) (b:=(size a : Int)) (by omega)
  · have bound : size a=half a+half a := rfl
    omega
  · have c := offset_eq a t v
    have r := offset_eq a q u
    have z : (address a t v : Int) ≤ (address a q u : Int) + ((size a*k : Nat) : Int) := by omega
    rwa [c,r,Int.natCast_mul] at z

theorem monotone_round {a q v u t : Nat}
    (hu : u < size a) (hv : v < size a)
    (le : address a q u ≤ address a t v) : rounded a q u ≤ rounded a t v :=
  near_keeps_gap (k:=0) hv hu (by simpa using le)

structure Layout (α : Type u) where
  last : Nat
  width : Nat
  step_count : Nat
  scale : Int
  point : Nat → Nat
  key : Nat → α
  allowed : α → Prop
  phase : α → Int
  positive : 0 < scale
  start : point 0 = 0
  finish : point step_count = last
  reaches : ∀ i, i ≤ step_count → point i ≤ last ∧ allowed (key (point i))
  limits : ∀ i, i < step_count →
    scale*point (i+1) + phase (key (point (i+1))) ≤
      scale*point i + phase (key (point i)) + scale*width
  range : ∀ x y, allowed x → allowed y → phase x < phase y + scale
  left : phase (key 0) = 0
  right : phase (key last) = 0

namespace Layout
variable (a : Layout α)

def Tight (x y : α) : Prop :=
  ∃ s, s+a.width ≤ a.last ∧ 0 < a.width ∧ a.key s=x ∧ a.key (s+a.width)=y ∧
    ∀ j, s < j → j < s+a.width → ¬a.allowed (a.key j)

inductive Path : α → α → Prop
  | refl (x : α) : Path x x
  | snoc {x y z : α} : Path x y → Tight a y z → Path x z

def End (x : α) : Prop := x=a.key 0 ∨ x=a.key a.last

def Anchored : Prop :=
  ∀ x, a.allowed x →
    (∃ y, a.End y ∧ a.Path y x) ∧ (∃ z, a.End z ∧ a.Path x z)

theorem cross {s : Nat} (sl : s < a.last) :
    ∃ i, i < a.step_count ∧ a.point i ≤ s ∧ s < a.point (i+1) := by
  suffices aux : ∀ z, s < a.point z → ∃ i, i < z ∧ a.point i ≤ s ∧ s < a.point (i+1) by
    exact aux a.step_count (by rwa [a.finish])
  intro z
  induction z with
  | zero => rw [a.start]; omega
  | succ i ih =>
    intro h
    by_cases le : a.point i ≤ s
    · exact ⟨i,by omega,le,h⟩
    · obtain ⟨j,_,f,g⟩ := ih (by omega)
      exact ⟨j,by omega,f,g⟩

theorem inequality {x y : α} (e : a.Tight x y) : a.phase y ≤ a.phase x := by
  obtain ⟨s,bound,w,ex,ey,empty⟩ := e
  obtain ⟨i,hi,le,lt⟩ := a.cross (show s < a.last by omega)
  have l := (a.reaches i (by omega)).2
  have r := (a.reaches (i+1) (by omega)).2
  have edge := a.limits i hi
  have gap := short_gap a.positive (a.range _ _ l r) edge
  have stop : s+a.width ≤ a.point (i+1) :=
    Nat.le_of_not_gt fun short => empty _ lt short r
  have leftEq : a.point i = s := by omega
  have rightEq : a.point (i+1) = s+a.width := by omega
  rw [leftEq,rightEq,ex,ey,Int.natCast_add,Int.mul_add] at edge
  omega

theorem path_bound {x y : α} (p : a.Path x y) : a.phase y ≤ a.phase x := by
  induction p with
  | refl => omega
  | snoc _ e ih =>
    have := a.inequality e
    omega

theorem at_end {x : α} (e : a.End x) : a.phase x = 0 := by
  rcases e with rfl|rfl
  · exact a.left
  · exact a.right

/-- A projected layout may omit many allowed occurrences. Its phase still
    vanishes identically when the graph of tight gaps connects to both bounds. -/
theorem pinned (p : a.Anchored) (x : α) (h : a.allowed x) : a.phase x = 0 := by
  obtain ⟨⟨y,ey,py⟩,z,ez,pz⟩ := p x h
  have f := a.path_bound py
  have g := a.path_bound pz
  rw [a.at_end ey] at f
  rw [a.at_end ez] at g
  omega

theorem no_extra_phase (p : a.Anchored) {x : α} (h : a.allowed x)
    {b u : Nat} (pos : u < size b) (model : a.phase x=offset b u) : u=0 :=
  centered b u pos (model.symm.trans (a.pinned p x h))

end Layout
end CellCode
