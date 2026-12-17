import Input

/- Strengthening of the archive's budget theorem to the distinct-set
   convention of ESA 2020. The witnesses also occur in the finite text. -/
namespace EqualCover

private theorem shrink {α : Type} (xs : List α) (bad : ¬ xs.Nodup) :
    ∃ ys : List α, ys.length < xs.length ∧ ∀ z, z ∈ xs → z ∈ ys := by
  induction xs with
  | nil => simp at bad
  | cons x xs ih =>
    by_cases dup : x ∈ xs
    · refine ⟨xs, by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq | mem
      · exact eq.symm ▸ dup
      · exact mem
    · have rest : ¬ xs.Nodup := fun h => bad (List.nodup_cons.mpr ⟨dup,h⟩)
      obtain ⟨ys,len,inc⟩ := ih rest
      refine ⟨x :: ys, by simpa using len, ?_⟩
      intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right (inc z))

def OccursAtWidth (B : Block) {h : Int} (w : Word h) : Prop :=
  ∃ i, 0 ≤ i ∧ i+h < B.size ∧ piece B.val h i = w

def ExactCover (B : Block) (h : Int) (b : Nat) : Prop :=
  ∃ D : Dict h, D.Nodup ∧ D.length = b ∧
    (∀ w ∈ D, OccursAtWidth B w) ∧ Covers D B

theorem exact_of_tight {B : Block} {h : Int} {b : Nat}
    (tight : ¬ Affordable B h (b-1)) :
    ExactCover B h b ↔ Affordable B h b := by
  classical
  constructor
  · rintro ⟨D,_,len,_,works⟩
    exact ⟨D,by omega,works⟩
  · rintro ⟨D,len,works⟩
    have lower : ∀ E : Dict h, Covers E B → b ≤ E.length := by
      intro E c
      apply Classical.byContradiction
      intro small
      exact tight ⟨E,by omega,c⟩
    let E := D.filter (fun w => decide (OccursAtWidth B w))
    have valid : Covers E B := by
      intro i hi hj
      obtain ⟨s,sl,sr,si,is',m⟩ := works i hi hj
      exact ⟨s,sl,sr,si,is', List.mem_filter.mpr
        ⟨m,decide_eq_true (show OccursAtWidth B _ from ⟨s,sl,sr,rfl⟩)⟩⟩
    have sub : E.length ≤ D.length := List.length_filter_le _ _
    have same : E.length = b := Nat.le_antisymm (Nat.le_trans sub len) (lower E valid)
    refine ⟨E,?_,same,?_,valid⟩
    · apply Classical.byContradiction
      intro bad
      obtain ⟨F,short,inc⟩ := shrink E bad
      have ok : Covers F B := by
        intro i hi hj
        obtain ⟨s,sl,sr,si,is',m⟩ := valid i hi hj
        exact ⟨s,sl,sr,si,is',inc _ m⟩
      have := lower F ok
      omega
    · intro w hw
      exact of_decide_eq_true (List.mem_filter.mp hw).2

theorem Input.exact_answer (c : Input) :
    ExactCover c.table.text (4*((c.m : Int)*(2*c.n))) (6+c.r+2*c.q) ↔ c.Feasible :=
  (exact_of_tight c.tight).trans c.answer

#print axioms Input.exact_answer
end EqualCover
