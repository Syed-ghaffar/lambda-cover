import Blocks

/- Short, long and mixed tests on markers in a sea of zeros. -/
namespace EqualCover

variable {h d a b c x y : Int} {u v w : Nat} {D : Dict h}

def one (u : Nat) : Block where
  size := 1
  val j := if j = 0 then u else 0
  pos := by decide
  zero := by intro i bad; exact if_neg (by omega)

def two (u v : Nat) (d : Int) (hd : 0 < d) : Block where
  size := d+1
  val j := if j = 0 then u else if j = d then v else 0
  pos := by omega
  zero := by
    intro i bad
    rw [if_neg (by omega), if_neg (by omega)]

def three (u v w : Nat) (a b : Int) (ha : 0 < a) (hb : 0 < b) : Block where
  size := a+b+1
  val j := if j = 0 then u else if j = a then v else if j = a+b then w else 0
  pos := by omega
  zero := by
    intro i bad
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

def Pick (D : Dict h) (u : Nat) (x : Int) : Prop :=
  0 ≤ x ∧ x ≤ h ∧ solo h u x ∈ D

def Normal (D : Dict h) : Prop :=
  ∀ W ∈ D, ∃ u x, 0 < u ∧ 0 ≤ x ∧ x ≤ h ∧ W = solo h u x

def Only (W : Word h) (u : Nat) : Prop :=
  (∃ j, W j = u) ∧ ∀ j, W j = u ∨ W j = 0

def Charged (D : Dict h) : Prop := ∀ W ∈ D, ∃ j, W j ≠ 0

theorem solo_only (u : Nat) (x0 : 0 ≤ x) (xh : x ≤ h) : Only (solo h u x) u := by
  constructor
  · exact ⟨⟨x,x0,xh⟩, by simp [solo]⟩
  intro j
  unfold solo
  split <;> simp

theorem only_unique {W : Word h} (hu : 0 < u) (a : Only W u) (b : Only W v) :
    u = v := by
  obtain ⟨i,hi⟩ := a.1
  rcases b.2 i with eq|eq <;> omega

theorem solo_unique (hu : 0 < u) (x0 : 0 ≤ x) (xh : x ≤ h)
    (eq : solo h u x = solo h v y) : u = v ∧ x = y := by
  have atx := congrFun eq ⟨x,x0,xh⟩
  simp only [solo, if_true] at atx
  split at atx <;> omega

theorem only_two {s i : Int} (hd : 0 < d) (inside : i=0 ∨ i=d)
    (p : s ≤ i) (q : i ≤ s+h) : Only (piece (two u u d hd).val h s) u := by
  constructor
  · refine ⟨⟨i-s,by omega,by omega⟩, ?_⟩
    simp only [piece,two]
    split <;> first | rfl | rw [if_pos (by omega)]
  intro j
  simp only [piece,two]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem pin {X : Text} {s i : Int} {U : Nat} (neq : X i ≠ 0)
    (p : s ≤ i) (q : i ≤ s+h) (eq : piece X h s = solo h U x) :
    X i = U ∧ i-s = x := by
  have val := congrFun eq ⟨i-s, by omega, by omega⟩
  simp only [piece,solo,show s+(i-s)=i by omega] at val
  split at val
  · exact ⟨val,by assumption⟩
  · contradiction

theorem solo_place {X : Text} {s i : Int} (at_i : X i = u)
    (clear : ∀ p, s ≤ p → p ≤ s+h → p ≠ i → X p = 0) :
    piece X h s = solo h u (i-s) := by
  funext j
  have ⟨l,r⟩ := j.property
  simp only [piece,solo]
  split
  · rw [show s+j.val=i by omega, at_i]
  · apply clear <;> omega

theorem take_one (ok : Inside D (one u)) : ∃ x, Pick D u x := by
  obtain ⟨s,a,b,c⟩ := ok 0 (by omega) (one u).pos
  have same : piece (one u).val h s = solo h u (0-s) := by
    apply solo_place (by simp [one])
    intro p _ _ pn
    simp [one,pn]
  exact ⟨0-s, by omega, by omega, by rwa [← same]⟩

theorem use_one (px : Pick D u x) : Inside D (one u) := by
  intro i l r
  change i < 1 at r
  obtain ⟨hl,hr,mem⟩ := px
  have same : piece (one u).val h (-x) = solo h u x := by
    funext j
    simp only [piece,one,solo]
    split <;> split <;> first | rfl | omega
  exact ⟨-x, by omega, by omega, by rwa [same]⟩

theorem second_word (hu : 0 < u) (hd : 0 < d) (short : 2*d ≤ h)
    (ok : Inside D (two u u d hd)) (x : Int) :
    ∃ W ∈ D, Only W u ∧ W ≠ solo h u x := by
  obtain ⟨s,p,q,ms⟩ := ok 0 (by omega) (show 0 < d+1 by omega)
  obtain ⟨t,r,z,mt⟩ := ok d (by omega) (show d < d+1 by omega)
  have non0 : (two u u d hd).val 0 ≠ 0 := by simp [two]; omega
  have nond : (two u u d hd).val d ≠ 0 := by simp [two,show d≠0 by omega]; omega
  by_cases es : piece (two u u d hd).val h s = solo h u x
  · refine ⟨_, mt, only_two hd (Or.inr rfl) r z, ?_⟩
    intro et
    have h0 := (pin non0 p q es).2
    have h1 := (pin nond r z et).2
    by_cases a : d ≤ s+h
    · have hd' := (pin nond (by omega) a es).2
      omega
    · have ht := (pin non0 (s:=t) (by omega) (by omega) et).2
      omega
  exact ⟨_, ms, only_two hd (Or.inl rfl) p q, es⟩

theorem distant (ch : Charged D) (hh : 0 < h)
    (sep : h/2 < a) (small : a ≤ h)
    (ok : Inside D (two u u (h+1+a) (by omega))) :
    (∃ x, Pick D u x ∧ x ≤ h-a) ∧ (∃ y, Pick D u y ∧ a ≤ y) := by
  let g := h+1+a
  have hg : 0 < g := by unfold g; omega
  let X := two u u g hg
  change Inside D X at ok
  constructor
  · obtain ⟨s,sl,sr,ms⟩ := ok a (by omega) (show a < g+1 by unfold g; omega)
    obtain ⟨j,jh⟩ := ch _ ms
    have ⟨l,r⟩ := j.property
    have sg : s+h < g := by unfold g; omega
    have hit : s+j.val=0 := by
      apply Classical.byContradiction
      intro bad
      exact jh (by simp [piece,X,two,bad,show s+j.val≠g by omega])
    have eq : piece X.val h s = solo h u (0-s) := by
      apply solo_place (by simp [X,two])
      intro p _ _ pn
      simp [X,two,pn,show p≠g by omega]
    exact ⟨0-s,⟨by omega,by omega,by rwa [← eq]⟩,by omega⟩
  · obtain ⟨s,sl,sr,ms⟩ := ok (h+1) (by omega) (show h+1 < g+1 by unfold g; omega)
    obtain ⟨j,jh⟩ := ch _ ms
    have ⟨l,r⟩ := j.property
    have hit : s+j.val=g := by
      apply Classical.byContradiction
      intro bad
      exact jh (by simp [piece,X,two,bad,show s+j.val≠0 by omega])
    have eq : piece X.val h s = solo h u (g-s) := by
      apply solo_place (by simp [X,two,show g≠0 by omega])
      intro p _ _ pn
      simp [X,two,pn,show p≠0 by omega]
    refine ⟨g-s,⟨by omega,by omega,by rwa [← eq]⟩,?_⟩
    unfold g
    omega

/-- For two markers the chosen left and right occurrences avoid the opposite
    marker and meet or overlap. -/
def Bridge (D : Dict h) (u v : Nat) (d : Int) : Prop :=
  ∃ x y, Pick D u x ∧ Pick D v y ∧ h < d+x ∧ y < d ∧ d+x ≤ h+1+y

theorem use_pair (hd : 0 < d) (ok : Bridge D u v d) :
    Inside D (two u v d hd) := by
  obtain ⟨p,q,⟨pl,ph,pm⟩,⟨ql,qh,qm⟩,h1,h2,h3⟩ := ok
  intro i i0 i1
  change i < d+1 at i1
  by_cases l : i ≤ -p+h
  · refine ⟨-p, by omega, l, ?_⟩
    have eq : piece (two u v d hd).val h (-p) = solo h u (0-(-p)) := by
      apply solo_place (by simp [two])
      intro j _ _ j0
      simp [two, j0,show j≠d by omega]
    rwa [eq, show 0-(-p)=p by omega]
  · refine ⟨d-q, by omega, by omega, ?_⟩
    have eq : piece (two u v d hd).val h (d-q) = solo h v (d-(d-q)) := by
      apply solo_place (by simp [two,show d≠0 by omega])
      intro j _ _ j0
      simp [two,j0,show j≠0 by omega]
    rwa [eq, show d-(d-q)=q by omega]

theorem in_pair {s : Int} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (nm : Normal D) (mem : piece (two u v d hd).val h s ∈ D) :
    (Pick D u (0-s) ∧ s ≤ 0 ∧ 0 ≤ s+h ∧ s+h < d) ∨
    (Pick D v (d-s) ∧ 0 < s ∧ s ≤ d ∧ d ≤ s+h) := by
  obtain ⟨U,z,pos,z0,zh,eq⟩ := nm _ mem
  have has : (two u v d hd).val (s+z) = U := by
    have e := congrFun eq ⟨z,z0,zh⟩
    simpa [piece,solo] using e
  have at0 : (two u v d hd).val 0 ≠ 0 := by simp [two]; omega
  have atd : (two u v d hd).val d ≠ 0 := by simp [two,show d≠0 by omega]; omega
  rw [eq] at mem
  by_cases s0 : s+z = 0
  · obtain ⟨a,b⟩ := pin at0 (s:=s) (by omega) (by omega) eq
    have ue : u = U := by simpa [two] using a
    have cut : s+h < d := by
      apply Classical.byContradiction
      intro bad
      have := (pin atd (s:=s) (by omega) (by omega) eq).2
      omega
    exact Or.inl ⟨⟨by omega,by omega,by rwa [ue,b]⟩, by omega,by omega,cut⟩
  have sd : s+z = d := by
    apply Classical.byContradiction
    intro bad
    simp [two,s0,bad] at has
    omega
  obtain ⟨a,b⟩ := pin atd (s:=s) (by omega) (by omega) eq
  have ve : v = U := by simpa [two,show d≠0 by omega] using a
  have cut : 0 < s := by
    apply Classical.byContradiction
    intro bad
    have := (pin at0 (s:=s) (by omega) (by omega) eq).2
    omega
  exact Or.inr ⟨⟨by omega,by omega,by rwa [ve,b]⟩,cut,by omega,by omega⟩

theorem take_pair (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (nm : Normal D) (ok : Inside D (two u v d hd)) : Bridge D u v d := by
  apply Classical.byContradiction
  intro fail
  -- If a bridge is impossible, a left occurrence must cover each next point.
  have all : ∀ n : Nat, (n:Int) ≤ d →
      ∃ x, Pick D u x ∧ h < d+x ∧ (n:Int)+x ≤ h := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨s,a,b,m⟩ := ok 0 (by omega) (show 0 < d+1 by omega)
      rcases in_pair hd hu hv nm m with hleft|hright
      · obtain ⟨p,_,_,hl⟩ := hleft
        exact ⟨_,p,by omega,by omega⟩
      · have := hright.2.1
        omega
    | succ n ih =>
      intro nd
      obtain ⟨x,p,ha,hb⟩ := ih (by omega)
      obtain ⟨s,a,b,m⟩ := ok (n+1:Nat) (by omega) (show ((n+1:Nat):Int) < d+1 by omega)
      rcases in_pair hd hu hv nm m with hleft|hright
      · obtain ⟨q,_,_,hl⟩ := hleft
        exact ⟨_,q,by omega,by omega⟩
      · obtain ⟨q,hs,_,_⟩ := hright
        exact False.elim (fail ⟨x,_,p,q,ha,by omega,by omega⟩)
  obtain ⟨x,_,hx,hy⟩ := all d.toNat (by omega)
  omega

/-- Necessary center shift for a test with a marker on each side. -/
theorem take_three (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (nm : Normal D) (ok : Inside D (three u v w a b ha hb)) :
    ∃ z, Pick D v z ∧ h+1-b ≤ z ∧ z < a := by
  obtain ⟨s,sl,sr,ms⟩ := ok a (by omega) (show a < a+b+1 by omega)
  obtain ⟨U,z,_,z0,zh,eq⟩ := nm _ ms
  have nv : (three u v w a b ha hb).val a = v := by simp [three, show a≠0 by omega]
  have av : (three u v w a b ha hb).val a ≠ 0 := by rw [nv]; omega
  obtain ⟨vu,dz⟩ := pin av sl sr eq
  rw [nv] at vu
  have left : 0 < s := by
    apply Classical.byContradiction
    intro bad
    have nu : (three u v w a b ha hb).val 0 ≠ 0 := by simp [three]; omega
    have := (pin nu (s:=s) (by omega) (by omega) eq).2
    omega
  have right : s+h < a+b := by
    apply Classical.byContradiction
    intro bad
    have nw : (three u v w a b ha hb).val (a+b) ≠ 0 := by
      simp [three,show a+b≠0 by omega,show a+b≠a by omega]; omega
    have := (pin nw (s:=s) (by omega) (by omega) eq).2
    omega
  rw [eq] at ms
  exact ⟨z,⟨z0,zh,by rwa [vu]⟩,by omega,by omega⟩

/-- For an interval [l,r], a=r+1 and b=h+1-l. -/
theorem use_three {p q z : Int} (ha : 0 < a) (hb : 0 < b)
    (lp : Pick D u p) (mid : Pick D v z) (rq : Pick D w q)
    (l : h+1-b ≤ z) (r : z < a)
    (f : h < a+p) (g : q < b) (f' : a+p ≤ h+1+z) (g' : b+z ≤ h+1+q) :
    Inside D (three u v w a b ha hb) := by
  obtain ⟨p0,ph,pm⟩ := lp
  obtain ⟨q0,qh,qm⟩ := rq
  obtain ⟨z0,zh,zm⟩ := mid
  intro i i0 i1
  change i < a+b+1 at i1
  by_cases lt : i ≤ -p+h
  · refine ⟨-p,by omega,lt,?_⟩
    have eq : piece (three u v w a b ha hb).val h (-p) = solo h u (0-(-p)) := by
      apply solo_place (by simp [three])
      intro j _ _ j0
      simp [three,j0,show j≠a by omega,show j≠a+b by omega]
    rwa [eq,show 0-(-p)=p by omega]
  by_cases rt : a+b-q ≤ i
  · refine ⟨a+b-q,rt,by omega,?_⟩
    have eq : piece (three u v w a b ha hb).val h (a+b-q) =
        solo h w (a+b-(a+b-q)) := by
      apply solo_place (by simp [three,show a+b≠0 by omega,show a+b≠a by omega])
      intro j _ _ j0
      simp [three,j0,show j≠0 by omega,show j≠a by omega]
    rwa [eq,show a+b-(a+b-q)=q by omega]
  refine ⟨a-z,by omega,by omega,?_⟩
  have eq : piece (three u v w a b ha hb).val h (a-z) = solo h v (a-(a-z)) := by
    apply solo_place (by simp [three,show a≠0 by omega])
    intro j _ _ j0
    simp [three,j0,show j≠0 by omega,show j≠a+b by omega]
  rwa [eq,show a-(a-z)=z by omega]

#print axioms second_word
#print axioms distant
#print axioms take_pair
#print axioms use_pair
#print axioms take_three
#print axioms use_three

end EqualCover
