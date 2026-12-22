import RandicActualBill
import RandicNoLeaves
import RandicGrow
open SimpleGraph Finset Real
open scoped Classical
noncomputable section
namespace Randic.Pendant
open Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
    (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

variable [DecidableEq L] [DecidableEq J]
theorem many (hc : H.Connected) (hs : 2 ≤ Fintype.card C)
    (hn : 3 < Fintype.card (Pieces C L J)) (hv : Valid H l a) :
    Resolved (ornament H l a) := by
  by_contra bad
  obtain ⟨hd,ho⟩ := competitive _ hn bad
  have bill := actual_bill H l a hc hs hv
  have sparse := bill_sparse H l a hc bill hd
  obtain ⟨g,hg,eq,⟨e⟩⟩ := Grow.classified hc sparse hs
  rw [← eq] at hg
  have hr : g.n ∈ List.range' 2 8 := by
    have := sparse.1
    rw [List.mem_range'_1]
    omega
  obtain ⟨c,he,budget⟩ := bill_sum H l a bill (g.n+Fintype.card L) hd (fun h => ho (by
    simp only [Pieces,Fintype.card_sum]
    omega))
  by_cases hu : Fintype.card L = 0
  · by_cases h2 : g.n = 2
    · exact bad (two_empty H l a hc (by omega) hu)
    have h3 : g.n = 3 → (∑ i, cost H l a i) ≠ 0 := by
      intro h3 hz
      have h := zero_cost H l a hc hs hz
      simp only [Pieces,Fintype.card_sum] at hn
      omega
    have keep : Grow.skip g (Fintype.card L) (∑ i, cost H l a i) = false := by
      by_cases h : g.n = 3
      · simp [Grow.skip,h2,h,h3 h]
      simp [Grow.skip,h2,h]
    exact bad (Grow.use_shape l a hg hr e hc sparse c he budget keep)
  have keep : Grow.skip g (Fintype.card L) (∑ i, cost H l a i) = false := by
    simp [Grow.skip,hu]
    intro _ _
    by_contra! h
    apply hu
    rw [← sum_copies l]
    apply sum_eq_zero
    intro i _
    have t := h i
    have hi := Grow.positive_degree hc hs i
    unfold cost score at t
    split at t <;> omega
  exact bad (Grow.use_shape l a hg hr e hc sparse c he budget keep)
#print axioms many
end Randic.Pendant

