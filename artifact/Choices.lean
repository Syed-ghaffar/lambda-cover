import Slots

namespace EqualCover

variable {h t n d g x y a b j l v w : Int}
variable {s r m i : Nat} {D : Dict h}

-- Total constructors, also at dummy indices outside the lists of tests.
def checkPair (u v : Nat) (d : Int) :=
  if hp : 0 < d then two u v d hp else one u

def interval (h : Int) (u v w : Nat) (l r : Int) :=
  if good : 0 ≤ l ∧ l ≤ r ∧ r ≤ h then
    three u v w (r+1) (h+1-l) (by omega) (by omega)
  else one v

def narrow (h : Int) (v : Nat) (l r : Int) := interval h 2 v 3 l r
def wide (h : Int) (v : Nat) (l r : Int) := interval h 4 v 5 l r

theorem pair_iff {u v : Nat} (nm : Normal D) (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    Inside D (checkPair u v d) ↔ Bridge D u v d := by
  rw [checkPair, dif_pos hd]
  exact ⟨take_pair hd hu hv nm,use_pair hd⟩

theorem interval_need {u v w : Nat} (nm : Normal D) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (bounds : 0 ≤ x ∧ x ≤ y ∧ y ≤ h) (ok : Inside D (interval h u v w x y)) :
    ∃ z, Pick D v z ∧ x ≤ z ∧ z ≤ y := by
  rw [interval, dif_pos bounds] at ok
  obtain ⟨z,p,l,r⟩ := take_three _ _ hu hv hw nm ok
  exact ⟨z,p,by omega,by omega⟩

theorem interval_use {u v w : Nat} {p q z : Int}
    (left : Pick D u p) (right : Pick D w q)
    (mid : Pick D v z) (lo : x ≤ z) (hi : z ≤ y)
    (bounds : 0 ≤ x ∧ x ≤ y ∧ y ≤ h)
    (clear : h-y ≤ p ∧ p ≤ h-(y-x) ∧ y-x ≤ q ∧ q ≤ h-x) :
    Inside D (interval h u v w x y) := by
  rw [interval, dif_pos bounds]
  exact use_three _ _ left mid right (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

theorem same_span {X : Nat} (lt : x ≤ h-g) (rt : g ≤ y)
    (sep : 2*g > h)
    (only : ∀ u, Pick D X u → u=x ∨ u=y)
    (close : Bridge D X X (h+1-g))
    (far : Bridge D X X (h+1+g)) :
    y = x+g := by
  obtain ⟨p,q,lp,rp,l,r,c⟩ := close
  obtain ⟨s,t,ls,rs,_,_,f⟩ := far
  have ep := only p lp
  have eq := only q rp
  have es := only s ls
  have et := only t rs
  omega

theorem span_use {X : Nat} (low : Pick D X x) (high : Pick D X (x+g))
    (pos : 0 < g) :
    Bridge D X X (h+1-g) ∧ Bridge D X X (h+1+g) := by
  have lx := low.1
  have hx := high.2.1
  exact ⟨⟨_,_,high,low,by omega,by omega,by omega⟩,
         ⟨_,_,low,high,by omega,by omega,by omega⟩⟩

theorem snap (f : Nat → Int) (k : Nat)
    (start : f 0 ≤ x) (finish : x ≤ f k)
    (steps : ∀ i, i < k → f (i+1) ≤ x ∨ x ≤ f i) : ∃ i, i ≤ k ∧ x = f i := by
  induction k with
  | zero => exact ⟨0,by omega,by omega⟩
  | succ k ih =>
    rcases steps k (by omega) with ge|le
    · exact ⟨k+1,by omega,by omega⟩
    obtain ⟨i,a,b⟩ := ih le (fun i hi => steps i (by omega))
    exact ⟨i,by omega,b⟩

/-- A test selects only the row at position l. Its two directions impose
    opposite inequalities on the variable value. -/
def forward (t n l v : Int) := 4*t+1-(l+n-v)
def backward (t l v : Int) := 1+2*t+l-v

theorem implication {A B : Nat} {D : Dict (4*t)}
    (hn : 0 < n) (ht : 2*n ≤ t)
    (bl : t ≤ l ∧ l ≤ 2*t-2*n)
    (bx : t ≤ x ∧ x ≤ 2*t-2*n)
    (bv : 0 ≤ v ∧ v < n) (bw : 0 ≤ w ∧ w < n)
    (space : x+2*n ≤ l ∨ x=l ∨ l+2*n ≤ x)
    (pl : Pick D A x) (ph : Pick D A (x+(2*t+n)))
    (pb : Pick D B (2*t+w))
    (aonly : ∀ p, Pick D A p → p=x ∨ p=x+(2*t+n))
    (bonly : ∀ p, Pick D B p → p=2*t+w) :
    (Bridge D A B (forward t n l v) ∧ Bridge D B A (backward t l v)) ↔
      (x=l → w=v) := by
  unfold forward backward
  constructor
  · rintro ⟨⟨p,q,pa,qb,c1,_,c2⟩,⟨s,r,sb,ra,_,c3,c4⟩⟩ eq
    have e1 := aonly p pa
    have e2 := bonly q qb
    have e3 := bonly s sb
    have e4 := aonly r ra
    omega
  intro link
  rcases space with less|eq|more
  · exact ⟨⟨_,_,ph,pb,by omega,by omega,by omega⟩,
           ⟨_,_,pb,ph,by omega,by omega,by omega⟩⟩
  · have we := link eq
    exact ⟨⟨_,_,ph,pb,by omega,by omega,by omega⟩,
           ⟨_,_,pb,pl,by omega,by omega,by omega⟩⟩
  · exact ⟨⟨_,_,pl,pb,by omega,by omega,by omega⟩,
           ⟨_,_,pb,pl,by omega,by omega,by omega⟩⟩

/-- A bounded finite system. Values and offsets are integers.
    Each relation uses rows 0 to last inclusive, with two endpoints. -/
structure Tables where
  r : Nat
  q : Nat
  n : Int
  t : Int
  N : 0 < n
  T : 2*n ≤ t
  last : Nat → Nat
  left : Nat → Bool → Nat
  cell : Nat → Nat → Bool → Int
  grid : Nat → Int
  origin : grid 0 = t
  end_ok : ∀ i, i < q → ∀ b, left i b < r
  cell_ok : ∀ i, i < q → ∀ j, j ≤ last i → ∀ b, 0 ≤ cell i j b ∧ cell i j b < n
  grid_ok : ∀ i, i < q → ∀ j, j ≤ last i → t ≤ grid j ∧ grid j ≤ 2*t-2*n
  apart : ∀ i j : Nat, i < j → grid i + 2*n ≤ grid j

namespace Tables

variable (p : Tables)

abbrev W := 4*p.t
abbrev gap := 2*p.t+p.n
abbrev base := 6+p.r
abbrev budget := p.base+2*p.q
abbrev A (i : Nat) := p.base+i
def B (u : Nat) := 6+u

theorem positive : 0 < p.W := by
  have := p.N
  have := p.T
  unfold W
  omega

theorem wide_gap : p.W/2 < p.gap ∧ p.gap ≤ p.W := by
  have := p.N
  have := p.T
  unfold W gap
  omega

theorem base_size : 6 ≤ p.base := by unfold base; omega

theorem node {u : Nat} (hu : u < p.r) : 6 ≤ B u ∧ B u < p.base := by
  unfold B base
  omega

theorem ordering (i j : Nat) :
    p.grid i + 2*p.n ≤ p.grid j ∨ p.grid i = p.grid j ∨
    p.grid j + 2*p.n ≤ p.grid i := by
  by_cases a : i < j
  · exact Or.inl (p.apart _ _ a)
  by_cases b : i=j
  · rw [b]; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (p.apart _ _ (by omega)))

theorem mono {i j} (hij : i ≤ j) : p.grid i ≤ p.grid j := by
  have := p.N
  by_cases he : i=j
  · simp [he]
  have := p.apart i j (by omega)
  omega

theorem distinct {i j} (eq : p.grid i = p.grid j) : i=j := by
  have := p.N
  by_cases he : i=j
  · exact he
  by_cases lt : i<j
  · have := p.apart _ _ lt
    omega
  have := p.apart j i (by omega)
  omega

def Solved : Prop :=
  ∃ (assign : Nat → Int) (row : Nat → Nat),
    (∀ u, u < p.r → 0 ≤ assign u ∧ assign u < p.n) ∧
    ∀ i, i < p.q → row i ≤ p.last i ∧
      ∀ b, assign (p.left i b) = p.cell i (row i) b

/-- Conditions on the zero-based shifts of the two words per relation and
    one word per variable. The guards are handled separately. -/
structure Located (z : Shifts) : Prop where
  val : ∀ u, u < p.r → 2*p.t ≤ z.main (B u) ∧ z.main (B u) ≤ 2*p.t+p.n-1
  edge : ∀ i, i < p.q → ∃ j, j ≤ p.last i ∧
    z.low i = p.grid j ∧ z.high i = p.grid j+p.gap

def Guards (z : Shifts) : Prop :=
  z.main 2 = 3*p.t ∧ z.main 3 = p.t-p.n ∧
  z.main 4 = 2*p.t-p.n ∧ z.main 5 = 2*p.t+p.n

def Compatible (z : Shifts) : Prop :=
  ∀ i, i < p.q → ∀ j, j ≤ p.last i → ∀ b,
    z.low i = p.grid j → z.main (B (p.left i b)) - 2*p.t = p.cell i j b

theorem assignments :
    p.Solved ↔ ∃ z, p.Located z ∧ p.Guards z ∧ p.Compatible z := by
  constructor
  · rintro ⟨u,e,un,rows⟩
    let z : Shifts := {
      main := fun a =>
        if a=2 then 3*p.t else if a=3 then p.t-p.n else
        if a=4 then 2*p.t-p.n else if a=5 then 2*p.t+p.n else 2*p.t+u (a-6)
      low := fun i => p.grid (e i)
      high := fun i => p.grid (e i)+p.gap
    }
    have main : ∀ i, z.main (B i) = 2*p.t+u i := by
      intro i
      simp only [z,B,if_neg (show 6+i≠2 by omega),if_neg (show 6+i≠3 by omega),
        if_neg (show 6+i≠4 by omega),if_neg (show 6+i≠5 by omega),
        show 6+i-6=i by omega]
    refine ⟨z,⟨?_,?_⟩,by simp [Guards,z],?_⟩
    · intro i hi
      rw [main]
      have := un i hi
      omega
    · intro i hi
      exact ⟨e i,(rows i hi).1,rfl,rfl⟩
    intro i hi j _ b equal
    have ej : e i = j := p.distinct equal
    subst j
    rw [main,(rows i hi).2]
    omega
  · rintro ⟨z,hz,_,ok⟩
    obtain ⟨e,inc⟩ := select (fun i => i < p.q)
      (fun i j => j ≤ p.last i ∧ z.low i = p.grid j ∧ z.high i = p.grid j+p.gap) hz.edge
    refine ⟨fun u => z.main (B u)-2*p.t,e,?_,?_⟩
    · intro i hi
      have := hz.val i hi
      dsimp only
      omega
    intro i hi
    obtain ⟨le,eq,_⟩ := inc i hi
    exact ⟨le,fun b => ok i hi (e i) le b eq⟩

theorem choose_book {z : Shifts} (loc : p.Located z) (guards : p.Guards z) :
    ∃ D : Dict p.W, D.length = p.budget ∧ Matches D p.base p.q z := by
  have ht := p.T
  have hn := p.N
  have hb := p.base_size
  unfold budget
  apply build_book p.positive (by omega)
  · intro u ul ur
    obtain ⟨g2,g3,g4,g5⟩ := guards
    unfold W
    by_cases h : u < 6
    · have : u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> omega
    unfold base at ur
    have b := loc.val (u-6) (by omega)
    rw [show B (u-6) = u by unfold B; omega] at b
    omega
  · intro i hi
    obtain ⟨j,hj,le,he⟩ := loc.edge i hi
    have := p.grid_ok i hi j hj
    rw [le,he]
    unfold gap W
    omega

end Tables

#print axioms same_span
#print axioms implication
#print axioms Tables.assignments
#print axioms Tables.choose_book
end EqualCover
