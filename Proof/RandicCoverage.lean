import RandicCertMass
namespace Randic.Gram
def Safe (B : Box) : Prop :=
  ∀ p, fits B.cells p → ∃ C : Box, C.g = B.g ∧ fits C.cells p ∧ mass (selfAdj C) < limit C

theorem sweep_sound {ls : List String} {todo : List Box}
    (ok : sweep ls todo = true) : ∀ B ∈ todo, Safe B := by
  induction ls generalizing todo with
  | nil =>
    cases todo <;> simp [sweep] at *
  | cons r rs ih =>
    cases todo with
    | nil => simp
    | cons B bs =>
      rw [sweep] at ok
      rw [List.forall_mem_cons]
      split at ok
      · cases hd : divide B.cells (chosen B.cells) with
        | none => simp [hd] at ok
        | some ab =>
          obtain ⟨a,b⟩ := ab
          simp only [hd] at ok
          have children := ih ok
          rw [List.forall_mem_cons,List.forall_mem_cons] at children
          refine ⟨?_,children.2.2⟩
          intro p hp
          rcases divide_covers hd hp with h|h
          · exact children.1 p h
          · exact children.2.1 p h
      · obtain ⟨_,ok'⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp ok'
        exact ⟨fun _ h => ⟨B,rfl,h,sound hc⟩,ih hr⟩

theorem all_envelopes : ∀ B ∈ starts, Safe B := sweep_sound checked.2.2

theorem all_contractions (B : Box) (hb : B ∈ starts) (p : Point) (hp : fits B.cells p) :
    ∃ C : Box, C.g = B.g ∧ fits C.cells p ∧
      ∀ (X : Matrix (Fin C.dim) (Fin C.dim) ℝ) (hX : X.IsHermitian)
        (cs : List (Cut (Fin C.dim))),
        (∀ i j, X i j = mask cs i j * envelope C i j) → mass hX < limit C := by
  obtain ⟨C,hg,hf,hm⟩ := all_envelopes B hb p hp
  exact ⟨C,hg,hf,fun _ hX cs eq => (contracts hX (selfAdj C) cs eq).trans_lt hm⟩
#print axioms all_envelopes
#print axioms all_contractions
end Randic.Gram
