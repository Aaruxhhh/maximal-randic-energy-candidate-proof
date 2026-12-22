import RandicAnalytic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
open RandicAnalytic
namespace Randic

noncomputable def delta : ℝ := 3 - 2 * Real.sqrt 2

theorem delta_small : delta < (1716:ℝ)/10000 :=
  (delta_bounds (Real.sqrt_nonneg 2) (Real.mul_self_sqrt (by norm_num))).2.1

-- b counts vertices of degree at least three, p the other nonlight
-- vertices, and q the light vertices. f is the maximum forest size.
-- These are implications from the aggregate estimates, not a proof of them.
theorem core_count_bound {b p q f : ℕ} {D : ℝ}
    (competitor : D < 2 * delta)
    (cost : b * delta + (9:ℝ)/100*p + (f:ℝ)/16 ≤ D)
    (without : b = 0 → q ≤ f + 2 + p)
    (withOne : b = 1 → q ≤ f + 4 + 2*p) :
    b ≤ 1 ∧ p ≤ 3 ∧ (b = 1 → p ≤ 1) ∧ b + p + q ≤ 9 := by
  have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hf0 : 0 ≤ (f:ℝ) := Nat.cast_nonneg _
  have hb0 : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have hd : 0 < delta := by
    have h := (delta_bounds (Real.sqrt_nonneg 2) (Real.mul_self_sqrt (by norm_num))).1
    unfold delta
    linarith
  have hb : b ≤ 1 := by
    by_contra! hn
    have h : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    linarith [mul_le_mul_of_nonneg_right h hd.le]
  have hp : p ≤ 3 := by
    by_contra! hn
    have h : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    linarith [delta_small,mul_nonneg hb0 hd.le]
  have hp1 : b = 1 → p ≤ 1 := by
    intro e
    subst b
    by_contra! hn
    have h : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    push_cast at cost
    linarith [delta_small]
  refine ⟨hb,hp,hp1,?_⟩
  have small : (↑(b+p+q) : ℝ) < 10 := by
    rcases (show b = 0 ∨ b = 1 by omega) with e|e
    · have htwo := core_size_lt_ten_no_branch (Real.sqrt_nonneg 2)
        (Real.mul_self_sqrt (by norm_num)) hp
      have hc : (q:ℝ) ≤ f + 2 + p := by exact_mod_cast without e
      subst b
      unfold delta at cost competitor
      push_cast at cost ⊢
      linarith
    · have hthree := core_size_lt_ten_one_branch (Real.sqrt_nonneg 2)
        (Real.mul_self_sqrt (by norm_num)) (hp1 e)
      have hc : (q:ℝ) ≤ f + 4 + 2*p := by exact_mod_cast withOne e
      subst b
      unfold delta at cost competitor
      push_cast at cost ⊢
      linarith
  have : b+p+q < 10 := by exact_mod_cast small
  omega

theorem max_core_degree {p k f : ℕ} {D : ℝ}
    (hp : p ≤ 1) (clique : k ≤ f+p+1)
    (competitor : D < 2 * delta)
    (cost : delta + (9:ℝ)/100*p + (f:ℝ)/16 ≤ D) : k ≤ 3 := by
  by_contra! h
  have e := branch_k_ge_4_excluded (Real.sqrt_nonneg 2)
    (Real.mul_self_sqrt (by norm_num)) (show 4 ≤ k by omega) hp
  have hc : (k:ℝ) ≤ f+p+1 := by exact_mod_cast clique
  unfold delta at cost competitor
  linarith

#print axioms core_count_bound
#print axioms max_core_degree
end Randic
