import Markers

/- Count dictionary slots without assuming in advance that the only
   available words are those intended by the reduction. -/
namespace EqualCover
variable {h : Int} {a q : Nat} {D : Dict h}

theorem paid {α : Type} (f : Nat → α) {n : Nat} {L : List α}
    (mem : ∀ i, i < n → f i ∈ L)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    n ≤ L.length ∧ (L.length ≤ n → ∀ x ∈ L, ∃ i < n, x = f i) := by
  classical
  induction n generalizing L with
  | zero =>
    refine ⟨by omega,?_⟩
    intro z x hx
    have e : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e] at hx
  | succ n ih =>
    have last := mem n (by omega)
    have len := List.length_erase_of_mem last
    have incl : ∀ i, i < n → f i ∈ L.erase (f n) := by
      intro i hi
      have ne : f i ≠ f n := by
        intro eq
        have := inj i n (by omega) (by omega) eq
        omega
      exact (List.mem_erase_of_ne ne).mpr (mem i (by omega))
    obtain ⟨a,b⟩ := ih incl (fun i j x y => inj i j (by omega) (by omega))
    have pos : 0 < L.length := List.length_pos_of_mem last
    refine ⟨by omega,?_⟩
    intro s x hx
    by_cases e : x = f n
    · exact ⟨n,by omega,e⟩
    · obtain ⟨j,hj,eq⟩ := b (by omega) x ((List.mem_erase_of_ne e).mpr hx)
      exact ⟨j,by omega,eq⟩

theorem select {α : Type} [Inhabited α] (valid : Nat → Prop)
    (pred : Nat → α → Prop) (ok : ∀ i, valid i → ∃ w, pred i w) :
    ∃ f : Nat → α, ∀ i, valid i → pred i (f i) := by
  classical
  have choice : ∀ i, ∃ w, valid i → pred i w := by
    intro i
    by_cases c : valid i
    · obtain ⟨w,h⟩ := ok i c
      exact ⟨w,fun _ => h⟩
    · exact ⟨default, fun h => False.elim (c h)⟩
  exact ⟨fun i => Classical.choose (choice i), fun i => Classical.choose_spec (choice i)⟩

structure Supply (h : Int) where
  main : Nat → Word h
  low : Nat → Word h
  high : Nat → Word h

def book (f : Supply h) (a q i : Nat) : Word h :=
  if i = 0 then solo h 1 0
  else if i = 1 then solo h 1 h
  else if i < a then f.main i
  else if i < a+q then f.low (i-a)
  else f.high (i-(a+q))

def tag (a q i : Nat) :=
  if i < 2 then 1 else if i < a+q then i else i-q

def inventory (f : Supply h) (a q : Nat) : Dict h :=
  (List.range (a+2*q)).map (book f a q)

theorem book_entry (f : Supply h) (a q i : Nat) (hi : i < a+2*q) :
    book f a q i ∈ inventory f a q :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

def Valid (a q : Nat) (D : Dict h) (f : Supply h) : Prop :=
  Ends D ∧
  (∀ u, 2 ≤ u → u < a → f.main u ∈ D ∧ Only (f.main u) u) ∧
  ∀ e, e < q →
    f.low e ∈ D ∧ Only (f.low e) (a+e) ∧
    f.high e ∈ D ∧ Only (f.high e) (a+e) ∧ f.low e ≠ f.high e

theorem entry_type {f : Supply h} (hh : 0 < h) (ha : 2 ≤ a)
    (ok : Valid a q D f) (i : Nat) (hi : i < a+2*q) :
    book f a q i ∈ D ∧ Only (book f a q i) (tag a q i) := by
  obtain ⟨ends,m,p⟩ := ok
  by_cases i0 : i=0
  · subst i
    exact ⟨ends.1,solo_only 1 (by omega) (by omega)⟩
  by_cases i1 : i=1
  · subst i
    exact ⟨ends.2,solo_only 1 (by omega) (by omega)⟩
  have z : ¬ i < 2 := by omega
  by_cases sm : i<a
  · simpa [book,tag,i0,i1,z,sm,show i<a+q by omega] using m i (by omega) sm
  by_cases lo : i<a+q
  · obtain ⟨w,u,_⟩ := p (i-a) (by omega)
    rw [show a+(i-a) = i by omega] at u
    simpa [book,tag,i0,i1,z,sm,lo] using And.intro w u
  obtain ⟨_,_,w,u,_⟩ := p (i-(a+q)) (by omega)
  rw [show a+(i-(a+q)) = i-q by omega] at u
  simpa [book,tag,i0,i1,z,sm,lo] using And.intro w u

theorem book_inj {f : Supply h} (hh : 0 < h) (ha : 2 ≤ a)
    (ok : Valid a q D f) (i j : Nat) (hi : i < a+2*q) (hj : j < a+2*q)
    (eq : book f a q i = book f a q j) : i = j := by
  have first := (entry_type hh ha ok i hi).2
  have second := (entry_type hh ha ok j hj).2
  rw [← eq] at second
  have pos : 0 < tag a q i := by unfold tag; split <;> (first | omega | split <;> omega)
  have tags := only_unique pos first second
  have ends : book f a q 0 ≠ book f a q 1 := by
    intro e
    have ne := (solo_unique (u:=1) (v:=1) (x:=0) (y:=h) (h:=h)
      (by omega) (by omega) (by omega) e).2
    omega
  have dif : ∀ x, a ≤ x → x < a+q → book f a q x ≠ book f a q (x+q) := by
    intro x l r
    have ne := (ok.2.2 (x-a) (by omega)).2.2.2.2
    simp only [book,if_neg (show x ≠ 0 by omega),if_neg (show x ≠ 1 by omega),
      if_neg (show ¬x<a by omega), if_pos r,
      if_neg (show x+q≠0 by omega),if_neg (show x+q≠1 by omega),
      if_neg (show ¬x+q<a by omega),if_neg (show ¬x+q<a+q by omega),
      show x+q-(a+q)=x-a by omega]
    exact ne
  have cases : i = j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
      (a ≤ i ∧ i < a+q ∧ j=i+q) ∨ (a ≤ j ∧ j < a+q ∧ i=j+q) := by
    unfold tag at tags
    split at tags <;> split at tags <;> (first | omega | split at tags <;>
      (first | omega | split at tags <;> omega))
  rcases cases with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨l,r,rfl⟩|⟨l,r,rfl⟩
  · exact e
  · exact False.elim (ends eq)
  · exact False.elim (ends eq.symm)
  · exact False.elim (dif _ l r eq)
  · exact False.elim (dif _ l r eq.symm)

/-- The budget leaves no room for any additional word. -/
theorem exact_book {f : Supply h} (hh : 0 < h) (ha : 2 ≤ a)
    (ok : Valid a q D f) (cap : D.length ≤ a+2*q) :
    D.length = a+2*q ∧ ∀ W ∈ D,
      W = solo h 1 0 ∨ W = solo h 1 h ∨
      (∃ u, 2 ≤ u ∧ u < a ∧ W = f.main u) ∨
      ∃ e, e < q ∧ (W = f.low e ∨ W = f.high e) := by
  obtain ⟨l,r⟩ := paid (book f a q) (fun i hi => (entry_type hh ha ok i hi).1)
    (book_inj hh ha ok)
  refine ⟨by omega,?_⟩
  intro W hw
  obtain ⟨i,hi,rfl⟩ := r cap W hw
  by_cases z : i = 0
  · left; simp [book,z]
  by_cases o : i = 1
  · right; left; simp [book,o]
  right; right
  by_cases u : i < a
  · exact Or.inl ⟨i,by omega,u,by simp [book,z,o,u]⟩
  right
  by_cases e : i < a+q
  · exact ⟨i-a,by omega,Or.inl (by simp [book,z,o,u,e])⟩
  exact ⟨i-(a+q),by omega,Or.inr (by simp [book,z,o,u,e])⟩

theorem charged_book {f : Supply h} (hh : 0 < h) (ha : 2 ≤ a)
    (ok : Valid a q D f) (cap : D.length ≤ a+2*q) :
    Charged D := by
  obtain ⟨_,all⟩ := paid (book f a q) (fun i hi => (entry_type hh ha ok i hi).1)
    (book_inj hh ha ok)
  intro W hw
  obtain ⟨i,hi,rfl⟩ := all cap W hw
  obtain ⟨j,hj⟩ := (entry_type hh ha ok i hi).2.1
  have pos : 0 < tag a q i := by unfold tag; split <;> (first | omega | split <;> omega)
  exact ⟨j,by omega⟩

structure Shifts where
  main : Nat → Int
  low : Nat → Int
  high : Nat → Int

def words (h : Int) (a : Nat) (z : Shifts) : Supply h where
  main u := solo h u (z.main u)
  low e := solo h (a+e) (z.low e)
  high e := solo h (a+e) (z.high e)

structure Matches (D : Dict h) (a q : Nat) (z : Shifts) : Prop where
  frame : Ends D
  normal : Normal D
  main : ∀ u, 2 ≤ u → u < a → Pick D u (z.main u)
  low : ∀ e, e < q → Pick D (a+e) (z.low e)
  high : ∀ e, e < q → Pick D (a+e) (z.high e)
  mainOnly : ∀ u, 2 ≤ u → u < a → ∀ x, Pick D u x → x = z.main u
  pairOnly : ∀ e, e < q → ∀ x, Pick D (a+e) x → x = z.low e ∨ x = z.high e

theorem normal_form {z : Shifts} (hh : 0 < h) (ha : 2 ≤ a)
    (cap : D.length ≤ a+2*q) (ends : Ends D)
    (single : ∀ u, 2 ≤ u → u < a → Pick D u (z.main u))
    (lo : ∀ e, e < q → Pick D (a+e) (z.low e))
    (hi : ∀ e, e < q → Pick D (a+e) (z.high e))
    (different : ∀ e, e < q → z.low e ≠ z.high e) :
    D.length = a+2*q ∧ Matches D a q z := by
  have val : Valid a q D (words h a z) := by
    refine ⟨ends,?_,?_⟩
    · intro u l r
      obtain ⟨p,q,m⟩ := single u l r
      exact ⟨m,solo_only _ p q⟩
    intro e he
    obtain ⟨l1,l2,lm⟩ := lo e he
    obtain ⟨r1,r2,rm⟩ := hi e he
    refine ⟨lm,solo_only _ l1 l2,rm,solo_only _ r1 r2,?_⟩
    intro eq
    exact different e he (solo_unique (u:=a+e) (v:=a+e) (y:=z.high e)
      (by omega) l1 l2 eq).2
  obtain ⟨size,out⟩ := exact_book hh ha val cap
  simp only [words] at out
  refine ⟨size,ends,?_,single,lo,hi,?_,?_⟩
  · intro W hw
    rcases out W hw with rfl|rfl|⟨u,ul,ur,rfl⟩|⟨e,he,eq⟩
    · exact ⟨1,0,by omega,by omega,by omega,rfl⟩
    · exact ⟨1,h,by omega,by omega,by omega,rfl⟩
    · obtain ⟨p,s,_⟩ := single u ul ur
      exact ⟨u,z.main u,by omega,p,s,rfl⟩
    rcases eq with rfl | rfl
    · obtain ⟨p,s,_⟩ := lo e he
      exact ⟨a+e,z.low e,by omega,p,s,rfl⟩
    · obtain ⟨p,s,_⟩ := hi e he
      exact ⟨a+e,z.high e,by omega,p,s,rfl⟩
  · intro u ul ur x px
    have check := fun {v y} (eq : solo h u x = solo h v y) =>
      solo_unique (by omega) px.1 px.2.1 eq
    rcases out _ px.2.2 with eq|eq|⟨v,vl,vr,eq⟩|⟨e,he,eq|eq⟩
    · have := (check eq).1; omega
    · have := (check eq).1; omega
    · obtain ⟨a1,a2⟩ := check eq
      rwa [a1]
    · have := (check eq).1; omega
    · have := (check eq).1; omega
  · intro e he x px
    have check := fun {v y} (eq : solo h (a+e) x = solo h v y) =>
      solo_unique (by omega) px.1 px.2.1 eq
    rcases out _ px.2.2 with eq|eq|⟨v,vl,vr,eq⟩|⟨f,hf,eq|eq⟩
    · have := (check eq).1; omega
    · have := (check eq).1; omega
    · have := (check eq).1; omega
    · obtain ⟨a1,a2⟩ := check eq
      exact Or.inl (by rwa [show e=f by omega])
    · obtain ⟨a1,a2⟩ := check eq
      exact Or.inr (by rwa [show e=f by omega])

theorem build_book {z : Shifts} (hh : 0 < h) (ha : 2 ≤ a)
    (single : ∀ u, 2 ≤ u → u < a → 0 ≤ z.main u ∧ z.main u ≤ h)
    (pair : ∀ e, e < q → 0 ≤ z.low e ∧ z.low e < z.high e ∧ z.high e ≤ h) :
    ∃ D : Dict h, D.length = a+2*q ∧ Matches D a q z := by
  let f := words h a z
  let D := inventory f a q
  refine ⟨D, normal_form hh ha (by simp [D,inventory]) ?_ ?_ ?_ ?_ ?_⟩
  · exact ⟨book_entry f a q 0 (by omega),book_entry f a q 1 (by omega)⟩
  · intro u u0 u1
    obtain ⟨l,r⟩ := single u u0 u1
    have hit := book_entry f a q u (by omega)
    refine ⟨l,r,?_⟩
    simpa only [book,if_neg (show u≠0 by omega),if_neg (show u≠1 by omega),
      if_pos u1] using hit
  · intro e he
    obtain ⟨l,c,r⟩ := pair e he
    have hit := book_entry f a q (a+e) (by omega)
    refine ⟨l,by omega,?_⟩
    simpa only [book,if_neg (show a+e≠0 by omega),if_neg (show a+e≠1 by omega),
      if_neg (show ¬a+e<a by omega),if_pos (show a+e<a+q by omega),
      show a+e-a=e by omega] using hit
  · intro e he
    obtain ⟨l,c,r⟩ := pair e he
    have hit := book_entry f a q (a+q+e) (by omega)
    refine ⟨by omega,r,?_⟩
    simpa only [book,if_neg (show a+q+e≠0 by omega),if_neg (show a+q+e≠1 by omega),
      if_neg (show ¬a+q+e<a by omega),if_neg (show ¬a+q+e<a+q by omega),
      show a+q+e-(a+q)=e by omega] using hit
  · intro e he
    exact Int.ne_of_lt (pair e he).2.1

theorem force_shifts {g : Int} (hh : 0 < h) (ha : 2 ≤ a) (cap : D.length ≤ a+2*q)
    (tight : h+2 ≤ 2*g) (small : g ≤ h)
    (ends : Ends D)
    (units : ∀ u, 2 ≤ u → u < a → Inside D (one u))
    (iso : ∀ i, i < q → Inside D (one (a+i)))
    (close : ∀ i, i < q → Inside D (two (a+i) (a+i) (h+1-g) (by omega)))
    (far : ∀ i, i < q → Inside D (two (a+i) (a+i) (h+1+g) (by omega))) :
    ∃ z : Shifts, D.length = a+2*q ∧ Matches D a q z ∧
      (∀ i, i < q → z.low i ≤ h-g ∧ g ≤ z.high i) := by
  have large : h/2 < g := by omega
  obtain ⟨s,main⟩ := select (fun u => 2 ≤ u ∧ u < a) (fun u x => Pick D u x)
    (fun u p => take_one (units u p.1 p.2))
  obtain ⟨f,first⟩ := select (fun i => i < q) (fun i x => Pick D (a+i) x)
    (fun i p => take_one (iso i p))
  obtain ⟨b,other⟩ := select (fun i => i < q)
    (fun i W => W ∈ D ∧ Only W (a+i) ∧ W ≠ solo h (a+i) (f i))
    (fun i p => second_word (u:=a+i) (d:=h+1-g) (h:=h) (by omega) (by omega) (by omega) (close i p) (f i))
  let init : Supply h :=
    ⟨fun u => solo h u (s u), fun i => solo h (a+i) (f i), b⟩
  have val : Valid a q D init := by
    refine ⟨ends,?_,?_⟩
    · intro u l r
      obtain ⟨sl,sr,m⟩ := main u ⟨l,r⟩
      exact ⟨m,solo_only _ sl sr⟩
    intro i hi
    obtain ⟨p,r,w⟩ := first i hi
    obtain ⟨m,o,n⟩ := other i hi
    exact ⟨w,solo_only _ p r,m,o,fun e => n e.symm⟩
  have ch := charged_book hh ha val cap
  have dist := fun i hi => distant ch hh large small (far i hi)
  obtain ⟨lo,lp⟩ := select (fun i => i < q)
    (fun i x => Pick D (a+i) x ∧ x ≤ h-g) (fun i hi => (dist i hi).1)
  obtain ⟨up,hp⟩ := select (fun i => i < q)
    (fun i y => Pick D (a+i) y ∧ g ≤ y) (fun i hi => (dist i hi).2)
  let z : Shifts := ⟨s,lo,up⟩
  obtain ⟨l,m⟩ := normal_form (z:=z) hh ha cap ends
    (fun u x y => main u ⟨x,y⟩) (fun i hi => (lp i hi).1) (fun i hi => (hp i hi).1)
    (by
      intro i hi
      have := (lp i hi).2
      have := (hp i hi).2
      change lo i ≠ up i
      omega)
  exact ⟨z,l,m,fun i hi => ⟨(lp i hi).2,(hp i hi).2⟩⟩

#print axioms paid
#print axioms build_book
#print axioms force_shifts

end EqualCover
