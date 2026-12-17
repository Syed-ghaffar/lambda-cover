import Choices

namespace EqualCover
variable {h : Int} {D : Dict h}

def Holds (D : Dict h) (xs : List Block) := ∀ x ∈ xs, Inside D x

def family (n : Nat) (f : Nat → List Block) := (List.range n).flatMap f

theorem holds_family (n : Nat) (f : Nat → List Block) :
    Holds D (family n f) ↔ ∀ i, i < n → Holds D (f i) := by
  constructor
  · intro ok i hi x hx
    exact ok x (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hx⟩)
  · intro ok x hx
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hx
    exact ok i (List.mem_range.mp hi) x mem

theorem holds_cat (xs ys : List Block) :
    Holds D (xs ++ ys) ↔ Holds D xs ∧ Holds D ys := by
  simp [Holds,List.mem_append,or_imp,forall_and]

theorem holds_cons (x : Block) (xs : List Block) :
    Holds D (x :: xs) ↔ Inside D x ∧ Holds D xs := by
  simp [Holds,List.mem_cons,or_imp,forall_and]

theorem holds_nil : Holds D [] := by simp [Holds]

namespace Tables

variable (p : Tables) {z : Shifts}

def testB (u : Nat) :=
  narrow p.W (B u) (2*p.t) (2*p.t+p.n-1)

def short (i : Nat) := checkPair (p.A i) (p.A i) (p.W+1-p.gap)
def long (i : Nat) := checkPair (p.A i) (p.A i) (p.W+1+p.gap)
def first (i : Nat) := narrow p.W (p.A i) (p.grid 0) (p.grid (p.last i))
def second (i : Nat) := narrow p.W (p.A i) (p.grid 0+p.gap) (p.grid (p.last i)+p.gap)
def between (i j : Nat) := wide p.W (p.A i) (p.grid (j+1)) (p.grid j+p.gap)

def tests (i j : Nat) (b : Bool) :=
  [checkPair (p.A i) (B (p.left i b)) (forward p.t p.n (p.grid j) (p.cell i j b)),
   checkPair (B (p.left i b)) (p.A i) (backward p.t (p.grid j) (p.cell i j b))]

def relation (i : Nat) : List Block :=
  [one (p.A i),p.short i,p.first i,p.second i,p.long i] ++
    (family (p.last i) (fun j => [p.between i j]) ++
      family (p.last i+1) (fun j => p.tests i j false ++ p.tests i j true))

def clauses : List Block :=
  family (p.base-2) (fun i => [one (2+i)]) ++
    (family p.r (fun u => [p.testB u]) ++ family p.q p.relation)

def text := together p.W p.positive p.clauses

structure AllTests (D : Dict p.W) : Prop where
  frame : Ends D
  sing : ∀ u, 2 ≤ u → u < p.base → Inside D (one u)
  vert : ∀ u, u < p.r → Inside D (p.testB u)
  iso : ∀ i, i < p.q → Inside D (one (p.A i))
  close : ∀ i, i < p.q → Inside D (p.short i)
  first : ∀ i, i < p.q → Inside D (p.first i)
  second : ∀ i, i < p.q → Inside D (p.second i)
  far : ∀ i, i < p.q → Inside D (p.long i)
  skip : ∀ i, i < p.q → ∀ j, j < p.last i → Inside D (p.between i j)
  links : ∀ i, i < p.q → ∀ j, j ≤ p.last i → ∀ b, Holds D (p.tests i j b)

theorem whole {D : Dict p.W} : Covers D p.text ↔ p.AllTests D := by
  unfold text
  rw [put_together]
  change Ends D ∧ Holds D p.clauses ↔ _
  simp only [clauses,relation,holds_cat,holds_family,holds_cons,holds_nil,and_true]
  constructor
  · rintro ⟨ends,a,b,c⟩
    have f : ∀ u, 2 ≤ u → u < p.base → Inside D (one u) := by
      intro u l r
      have := a (u-2) (by omega)
      rwa [show 2+(u-2)=u by omega] at this
    refine ⟨ends,f,b,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun i hi => (c i hi).1.1
    · exact fun i hi => (c i hi).1.2.1
    · exact fun i hi => (c i hi).1.2.2.1
    · exact fun i hi => (c i hi).1.2.2.2.1
    · exact fun i hi => (c i hi).1.2.2.2.2
    · exact fun i hi => (c i hi).2.1
    intro i hi j hj side
    have e := (c i hi).2.2 j (by omega)
    cases side
    · exact e.1
    · exact e.2
  · intro ok
    refine ⟨ok.frame,fun j hj => ok.sing (2+j) (by omega) (by omega),ok.vert,?_⟩
    intro i hi
    exact ⟨⟨ok.iso i hi,ok.close i hi,ok.first i hi,ok.second i hi,ok.far i hi⟩,
      ok.skip i hi, fun j hj =>
        ⟨ok.links i hi j (by omega) false,ok.links i hi j (by omega) true⟩⟩

theorem extract {D : Dict p.W} (all : p.AllTests D) (cap : D.length ≤ p.budget) :
    ∃ z : Shifts, D.length = p.budget ∧ Matches D p.base p.q z ∧
      (∀ i, i < p.q → z.low i ≤ p.W-p.gap ∧ p.gap ≤ z.high i) := by
  have big := p.base_size
  have hp := p.positive
  have r := p.wide_gap.2
  have strong : p.W+2 ≤ 2*p.gap := by
    have := p.N
    unfold W gap
    omega
  apply force_shifts hp (by omega) cap strong r all.frame all.sing all.iso
  · intro i hi
    have cl := all.close i hi
    rw [short,checkPair,dif_pos (show 0 < p.W+1-p.gap by omega)] at cl
    exact cl
  · intro i hi
    have fa := all.far i hi
    rw [long,checkPair,dif_pos (show 0 < p.W+1+p.gap by omega)] at fa
    exact fa

theorem recover {D : Dict p.W} (all : p.AllTests D)
    (mt : Matches D p.base p.q z)
    (bounds : ∀ i, i < p.q → z.low i ≤ p.W-p.gap ∧ p.gap ≤ z.high i) :
    p.Located z := by
  have hn := p.N
  have ht := p.T
  have hw : p.W = 4*p.t := rfl
  have hg : p.gap = 2*p.t+p.n := rfl
  have ha := p.base_size
  constructor
  · intro u hu
    obtain ⟨a,b⟩ := p.node hu
    obtain ⟨x,m,l,r⟩ := interval_need (u:=2) (w:=3) (v:=B u)
      (x:=2*p.t) (y:=2*p.t+p.n-1) mt.normal (by decide) (by omega) (by decide)
      (by omega) (all.vert u hu)
    rw [mt.mainOnly _ (by omega) b x m] at l r
    exact ⟨l,r⟩
  intro i hi
  obtain ⟨lx,hy⟩ := bounds i hi
  have app : 0 < p.A i := by unfold A; omega
  have e1 := (pair_iff mt.normal app app (show 0 < p.W+1-p.gap by omega)).mp (all.close i hi)
  have e2 := (pair_iff mt.normal app app (show 0 < p.W+1+p.gap by omega)).mp (all.far i hi)
  have diff := same_span lx hy (by omega) (mt.pairOnly i hi) e1 e2
  have i0 := p.grid_ok i hi 0 (by omega)
  have il := p.grid_ok i hi (p.last i) (by omega)
  have im := p.mono (i:=0) (j:=p.last i) (by omega)
  obtain ⟨u,pu,lu,ru⟩ := interval_need (u:=2) (w:=3)
    (x:=p.grid 0) (y:=p.grid (p.last i)) mt.normal (by decide) app (by decide)
    (by omega) (all.first i hi)
  have eq : u = z.low i := by
    have := mt.pairOnly i hi _ pu
    omega
  subst u
  have allSteps : ∀ j, j < p.last i →
      p.grid (j+1) ≤ z.low i ∨ z.low i ≤ p.grid j := by
    intro j hj
    have aj := p.grid_ok i hi j (by omega)
    have bj := p.grid_ok i hi (j+1) (by omega)
    obtain ⟨v,pv,lv,rv⟩ := interval_need (u:=4) (w:=5)
      (x:=p.grid (j+1)) (y:=p.grid j+p.gap) mt.normal (by decide) app (by decide)
      (by omega) (all.skip i hi j hj)
    have := mt.pairOnly i hi _ pv
    omega
  obtain ⟨j,hj,eqj⟩ := snap p.grid (p.last i) lu ru allSteps
  exact ⟨j,hj,eqj,by omega⟩

theorem links_iff {D : Dict p.W} (mt : Matches D p.base p.q z)
    (loc : p.Located z) (i : Nat) (hi : i < p.q) (j : Nat) (hj : j ≤ p.last i)
    (b : Bool) :
    Holds D (p.tests i j b) ↔
      (z.low i = p.grid j → z.main (B (p.left i b))-2*p.t = p.cell i j b) := by
  have hn := p.N
  have ht := p.T
  have ha := p.base_size
  have app : 0 < p.A i := by unfold A; omega
  have bound := p.end_ok i hi b
  obtain ⟨u,v⟩ := p.node bound
  have bpp : 0 < B (p.left i b) := by omega
  obtain ⟨k,hk,l,r⟩ := loc.edge i hi
  have pl := mt.low i hi
  have ph := mt.high i hi
  rw [l] at pl
  rw [r] at ph
  have pb := mt.main _ (by omega) v
  have vb := loc.val _ bound
  have val := p.cell_ok i hi j hj b
  have grid := p.grid_ok i hi j hj
  have front : 0 < forward p.t p.n (p.grid j) (p.cell i j b) := by unfold forward; omega
  have back : 0 < backward p.t (p.grid j) (p.cell i j b) := by unfold backward; omega
  simp only [tests,holds_cons,holds_nil,and_true]
  rw [pair_iff mt.normal app bpp front,pair_iff mt.normal bpp app back,l]
  apply implication (w:=z.main (B (p.left i b))-2*p.t)
    hn ht grid (p.grid_ok i hi k hk) val (by omega) (p.ordering k j) pl ph
  · rwa [show 2*p.t+(z.main (B (p.left i b))-2*p.t)=z.main (B (p.left i b)) by omega]
  · intro x px
    have := mt.pairOnly i hi x px
    unfold gap at r
    omega
  · intro x px
    have := mt.mainOnly _ (by omega) v x px
    omega

set_option maxHeartbeats 800000 in
theorem use_tests {D : Dict p.W} (mt : Matches D p.base p.q z)
    (loc : p.Located z) (guards : p.Guards z) (ok : p.Compatible z) :
    p.AllTests D := by
  have hn := p.N
  have ht := p.T
  have hw : p.W = 4*p.t := rfl
  have hg : p.gap = 2*p.t+p.n := rfl
  have ha := p.base_size
  obtain ⟨g2,g3,g4,g5⟩ := guards
  have p2 := mt.main 2 (by decide) (by omega)
  have p3 := mt.main 3 (by decide) (by omega)
  have p4 := mt.main 4 (by decide) (by omega)
  have p5 := mt.main 5 (by decide) (by omega)
  rw [g2] at p2
  rw [g3] at p3
  rw [g4] at p4
  rw [g5] at p5
  have exactGap : ∀ i, i < p.q →
      Bridge D (p.A i) (p.A i) (p.W+1-p.gap) ∧
      Bridge D (p.A i) (p.A i) (p.W+1+p.gap) := by
    intro i hi
    obtain ⟨_,_,l,r⟩ := loc.edge i hi
    have eq : z.high i = z.low i + p.gap := by omega
    have ph := mt.high i hi
    rw [eq] at ph
    exact span_use (mt.low i hi) ph (by omega)
  refine ⟨mt.frame,fun u l r => use_one (mt.main u l r),?_,
    fun i hi => use_one (mt.low i hi),?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨l,r⟩ := p.node hu
    obtain ⟨lo,up⟩ := loc.val u hu
    exact interval_use (x:=2*p.t) (y:=2*p.t+p.n-1)
      p2 p3 (mt.main _ (by omega) r) lo up (by omega) (by omega)
  · intro i hi
    unfold short checkPair
    rw [dif_pos (show 0 < p.W+1-p.gap by omega)]
    exact use_pair _ (exactGap i hi).1
  · intro i hi
    obtain ⟨k,hk,lo,_⟩ := loc.edge i hi
    have f := p.grid_ok i hi 0 (by omega)
    have l := p.grid_ok i hi (p.last i) (by omega)
    have a := p.mono (i:=0) (j:=k) (by omega)
    have b := p.mono hk
    exact interval_use (x:=p.grid 0) (y:=p.grid (p.last i)) p2 p3 (mt.low i hi)
      (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    obtain ⟨k,hk,_,up⟩ := loc.edge i hi
    have f := p.origin
    have l := p.grid_ok i hi (p.last i) (by omega)
    have a := p.mono (i:=0) (j:=k) (by omega)
    have b := p.mono hk
    exact interval_use (x:=p.grid 0+p.gap) (y:=p.grid (p.last i)+p.gap)
      p2 p3 (mt.high i hi) (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    unfold long checkPair
    rw [dif_pos (show 0 < p.W+1+p.gap by omega)]
    exact use_pair _ (exactGap i hi).2
  · intro i hi j hj
    obtain ⟨k,hk,lo,up⟩ := loc.edge i hi
    have a := p.grid_ok i hi j (by omega)
    have b := p.grid_ok i hi (j+1) (by omega)
    have c := p.grid_ok i hi k hk
    have f := p.apart j (j+1) (by omega)
    by_cases lowIndex : k ≤ j
    · have l := p.mono lowIndex
      exact interval_use (x:=p.grid (j+1)) (y:=p.grid j+p.gap)
        p4 p5 (mt.high i hi) (by omega) (by omega) (by omega) (by omega)
    · have l := p.mono (i:=j+1) (j:=k) (by omega)
      exact interval_use (x:=p.grid (j+1)) (y:=p.grid j+p.gap)
        p4 p5 (mt.low i hi) (by omega) (by omega) (by omega) (by omega)
  exact fun i hi j hj b => (p.links_iff mt loc i hi j hj b).mpr (ok i hi j hj b)

/-- From any ordinary dictionary at or below the bound,
    recover a satisfying choice and prove that the bound is tight. -/
theorem decode {D : Dict p.W} (cap : D.length ≤ p.budget) (cov : Covers D p.text) :
    D.length = p.budget ∧ p.Solved := by
  have all := p.whole.mp cov
  obtain ⟨z,len,mt,bounds⟩ := p.extract all cap
  have loc := p.recover all mt bounds
  have valid : p.Compatible z :=
    fun i hi j hj b => (p.links_iff mt loc i hi j hj b).mp (all.links i hi j hj b)
  obtain ⟨row,ok⟩ := select (fun i => i < p.q)
    (fun i j => j ≤ p.last i ∧ z.low i=p.grid j ∧ z.high i=p.grid j+p.gap) loc.edge
  refine ⟨len,fun u => z.main (B u)-2*p.t,row,?_,?_⟩
  · intro u hu
    have := loc.val u hu
    dsimp only
    omega
  intro i hi
  obtain ⟨le,eq,_⟩ := ok i hi
  exact ⟨le,fun b => valid i hi (row i) le b eq⟩

/-- The simultaneous reduction. All words have the supplied common length.
    No restriction on the dictionary or on the starts of its occurrences is assumed. -/
theorem reduction : Affordable p.text p.W p.budget ↔ p.Solved := by
  constructor
  · rintro ⟨D,cap,cov⟩
    exact (p.decode cap cov).2
  · intro solved
    obtain ⟨z,loc,g,ok⟩ := p.assignments.mp solved
    obtain ⟨D,size,mt⟩ := p.choose_book loc g
    exact ⟨D,Nat.le_of_eq size,p.whole.mpr (p.use_tests mt loc g ok)⟩

theorem no_smaller {b : Nat} (small : b < p.budget) : ¬ Affordable p.text p.W b := by
  rintro ⟨D,cap,cov⟩
  have := (p.decode (D:=D) (by omega) cov).1
  omega

#print axioms decode
#print axioms reduction
#print axioms no_smaller
end Tables

end EqualCover
