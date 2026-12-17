import Reduction

/- Supply the grid for arbitrary nonempty finite binary relations.
   The alphabet is the natural numbers, 0 is the filler.
   N is the common variable-domain size. M bounds the number of rows. -/
namespace EqualCover

structure Input where
  r : Nat
  q : Nat
  n : Int
  m : Nat
  N : 0 < n
  M : 0 < m
  last : Nat → Nat
  endpoint : Nat → Bool → Nat
  lookup : Nat → Nat → Bool → Int
  length_ok : ∀ i, i < q → last i < m
  end_ok : ∀ i, i < q → ∀ b, endpoint i b < r
  cell_ok : ∀ i, i < q → ∀ j, j ≤ last i → ∀ b, 0 ≤ lookup i j b ∧ lookup i j b < n

namespace Input

variable (c : Input)

def unitStep (j : Nat) := (j : Int) * (2*c.n)

theorem scale_up {i j : Nat} (le : i < j) : c.unitStep i + 2*c.n ≤ c.unitStep j := by
  have pos := c.N
  have step := Int.mul_le_mul_of_nonneg_right (show (i:Int)+1 ≤ (j:Int) by omega)
    (show 0 ≤ 2*c.n by omega)
  rw [Int.add_mul, Int.one_mul] at step
  exact step

theorem scale_pos (j : Nat) : 0 ≤ c.unitStep j := by
  have := c.N
  unfold unitStep
  exact Int.mul_nonneg (by omega) (by omega)

def table : Tables where
  r := c.r
  q := c.q
  n := c.n
  t := c.unitStep c.m
  N := c.N
  T := by
    have := c.scale_up c.M
    have := c.scale_pos 0
    omega
  last := c.last
  left := c.endpoint
  cell := c.lookup
  grid j := c.unitStep c.m + c.unitStep j
  origin := by simp [unitStep]
  end_ok := c.end_ok
  cell_ok := c.cell_ok
  grid_ok := by
    intro i hi j hj
    have := c.length_ok i hi
    have := c.scale_pos j
    have := c.scale_up (i:=j) (j:=c.m) (by omega)
    omega
  apart := by
    intro i j hi
    have := c.scale_up hi
    omega

def Feasible : Prop :=
  ∃ x : Nat → Int, (∀ u, u < c.r → 0 ≤ x u ∧ x u < c.n) ∧
    ∀ e, e < c.q → ∃ j, j ≤ c.last e ∧
      (x (c.endpoint e false) = c.lookup e j false ∧
       x (c.endpoint e true) = c.lookup e j true)

theorem solve : c.table.Solved ↔ c.Feasible := by
  constructor
  · rintro ⟨x,row,domain,sat⟩
    refine ⟨x,domain,?_⟩
    intro e he
    obtain ⟨le,p⟩ := sat e he
    exact ⟨row e,le,p false,p true⟩
  · rintro ⟨x,domain,sat⟩
    obtain ⟨row,good⟩ := select (fun e => e < c.q)
      (fun e j => j ≤ c.last e ∧ x (c.endpoint e false) = c.lookup e j false ∧
         x (c.endpoint e true) = c.lookup e j true) sat
    refine ⟨x,row,domain,?_⟩
    intro i hi
    obtain ⟨le,u,v⟩ := good i hi
    refine ⟨le,?_⟩
    intro b
    cases b
    · exact u
    · exact v

/-- Dictionary size λ = 6 + r + 2q and word length 4(M·2N)+1.
    The word definition indexes its characters from zero through length minus one.
    No restrictions are placed on what substrings are used in a dictionary. -/
theorem answer :
    Affordable c.table.text (4*((c.m : Int)*(2*c.n))) (6+c.r+2*c.q) ↔ c.Feasible :=
  c.table.reduction.trans c.solve

theorem tight :
    ¬ Affordable c.table.text (4*((c.m : Int)*(2*c.n))) (6+c.r+2*c.q-1) := by
  apply c.table.no_smaller
  change 6+c.r+2*c.q-1 < 6+c.r+2*c.q
  omega

#print axioms answer
#print axioms tight

end Input
end EqualCover
