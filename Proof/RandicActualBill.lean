import RandicCharge
import RandicMarkedDegrees
import RandicTransport
open SimpleGraph Finset Real
open scoped Classical
noncomputable section
namespace Randic.Pendant
open Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
    (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

def Valid := ∀ i, 2 ≤ H.degree i + copies l i + copies a i ∧
    (0 < copies l i → 3 ≤ H.degree i + copies l i + copies a i)

variable [DecidableEq L] [DecidableEq J]
theorem actual_bill (hc : H.Connected) (hs : 2 ≤ Fintype.card C)
    (hv : Valid H l a) : Bill H l a (deficit (ornament H l a)) := by
  have hk := Grow.positive_degree hc hs
  obtain ⟨c,he,hh⟩ := spanning_deficit H l a (pos_of_connected H l a hc hs)
    (light H l a) (fun i hi => Site.light_spec (hk i) (mem_filter.mp hi).2)
  have hb : (∑ i, payment H l a i) ≤ ∑ i, (site H l a i).gamma :=
    sum_le_sum fun i _ => Site.charge_bound _ _ _ (hk i) (hv i).1 (hv i).2
  exact ⟨c,he,(add_le_add_right hb _).trans hh⟩

omit [DecidableEq L] [DecidableEq J] in
theorem zero_cost (hc : H.Connected) (hs : 2 ≤ Fintype.card C)
    (hz : (∑ i, cost H l a i) = 0) : Fintype.card J = 0 := by
  rw [← sum_copies a]
  apply sum_eq_zero
  intro i hi
  have h : cost H l a i ≤ ∑ j, cost H l a j := single_le_sum (f:=cost H l a)
    (fun _ _ => Nat.zero_le _) hi
  have hk := Grow.positive_degree hc hs i
  rw [hz,cost] at h
  unfold score at h
  split at h <;> omega

#print axioms actual_bill
end Randic.Pendant
