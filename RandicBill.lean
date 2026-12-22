import RandicCosts
import RandicPrune
noncomputable section
namespace Randic
open SimpleGraph Finset
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
    (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

def cost (i : C) := score (H.degree i) (copies a i) (copies l i)
def payment (i : C) := charge (H.degree i) (copies a i) (copies l i)
def light := univ.filter (fun i => cost H l a i ≤ 40)
def bonus (c : C → Nat) := (light H l a).card - ((light H l a).image c).card
def Bill (D : ℝ) : Prop :=
  ∃ c : C → Nat, ConstantOnEdges (common H) (light H l a) c ∧
    (∑ i, payment H l a i) + (bonus H l a c:ℝ)/16 ≤ D

theorem cost_le (i : C) : (cost H l a i:ℝ)/10000 ≤ payment H l a i :=
  (score_spec _ _ _).1

theorem bill_sparse (hc : H.Connected) {D : ℝ} (h : Bill H l a D) (hd : D < 2*delta) :
    Sparse H := by
  obtain ⟨c,he,t⟩ := h
  apply small_sparse hc (light H l a) c he (payment H l a) _ _ _ (t.trans_lt hd)
  · exact fun i => le_trans (by positivity) (cost_le H l a i)
  · intro i hi
    have h' := (score_spec (H.degree i) (copies a i) (copies l i)).2.1 hi
    exact ⟨fun hh => (not_le.mpr h'.1) (mem_filter.mp hh).2,h'.2⟩
  · intro i hi
    apply (score_spec _ _ _).2.2
    exact lt_of_not_ge fun ht => hi (mem_filter.mpr ⟨mem_univ _,ht⟩)

theorem bill_sum {D : ℝ} (h : Bill H l a D) (n : Nat) (hd : D < 2*delta)
    (ho : n%2 = 1 → D ≤ delta) :
    ∃ c, ConstantOnEdges (common H) (light H l a) c ∧
      (∑ i, cost H l a i) + 625*bonus H l a c < Grow.cap n := by
  obtain ⟨c,he,t⟩ := h
  refine ⟨c,he,?_⟩
  have q : (∑ i, (cost H l a i:ℝ)/10000) ≤ ∑ i, payment H l a i :=
    sum_le_sum (fun i _ => cost_le H l a i)
  rw [← sum_div] at q
  have r : (↑((∑ i, cost H l a i) + 625*bonus H l a c) : ℝ) < (Grow.cap n:ℝ) := by
    unfold Grow.cap
    split
    · rename_i hn;push_cast;linarith [delta_small,ho hn]
    · push_cast;linarith [delta_small]
  exact_mod_cast r

theorem sum_copies (f : L → C) : ∑ i, copies f i = Fintype.card L := by
  have e (i : C) : copies f i = ∑ j, if f j = i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id];rfl
  simp only [e]
  rw [sum_comm]
  simp

#print axioms bill_sparse
end Randic

