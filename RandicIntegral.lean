import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology Real Set MeasureTheory
namespace Randic

def kernel (a x : ℝ) := log (1 + (a*x)^2) / x^2
def primitive (a x : ℝ) := (2*a)*arctan (a*x) - log (1+(a*x)^2)/x

theorem primitive_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive a) (kernel a x) x := by
  have v : HasDerivAt (fun y : ℝ => a*y) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  have hp : 1+(a*x)^2 ≠ 0 := by positivity
  have u := ((v.pow 2).const_add 1).log hp
  have h := (v.arctan.const_mul (2*a)).sub (u.div (hasDerivAt_id' x) hx.ne')
  convert h using 1
  unfold kernel
  field_simp
  ring

theorem kernel_integrable (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IntervalIntegrable (kernel a) volume b c := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
  · apply ContinuousOn.log
    · exact (continuous_const.add ((continuous_const.mul continuous_id').pow 2)).continuousOn
    · intro x _
      positivity
  · exact (continuous_id'.pow 2).continuousOn
  · intro x hx
    exact pow_ne_zero _ (lt_of_lt_of_le (lt_min hb hc) hx.1).ne'

theorem kernel_integral (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∫ x in b..c, kernel a x) = primitive a c - primitive a b := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => primitive_deriv a (lt_of_lt_of_le (lt_min hb hc) hx.1))
    (kernel_integrable a hb hc)

theorem log_term_top (a : ℝ) :
    Tendsto (fun x : ℝ => log (1+(a*x)^2)/x) atTop (𝓝 0) := by
  have up : Tendsto (fun x : ℝ => log (1+a^2)*x⁻¹ + 2*(log x / x)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (log (1+a^2))).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) hx.le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have xp : 0 < x := by linarith
    have h : 1+(a*x)^2 ≤ (1+a^2)*x^2 := by nlinarith [sq_nonneg (x-1)]
    have e := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at e
    calc
      _ ≤ (log (1+a^2) + (↑(2:ℕ) : ℝ)*log x) / x := div_le_div_of_nonneg_right e xp.le
      _ = _ := by push_cast; rw [div_eq_mul_inv,div_eq_mul_inv]; ring

theorem log_term_small (a : ℝ) :
    Tendsto (fun r : ℝ => log (1+(a*r⁻¹)^2)/r⁻¹) atTop (𝓝 0) := by
  have up : Tendsto (fun r : ℝ => a^2*r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (a^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [div_le_iff₀ (by positivity : 0 < r⁻¹)]
    have H := Real.log_le_sub_one_of_pos (show 0 < 1+(a*r⁻¹)^2 by positivity)
    linarith

theorem scalar_integral (a : ℝ) :
    Tendsto (fun r : ℝ => ∫ x in r⁻¹..r, kernel a x) atTop (𝓝 (π*|a|)) := by
  by_cases hz : a = 0
  · subst a
    simp [kernel]
  have ht : Tendsto (fun r : ℝ => arctan (|a| * r)) atTop (𝓝 (π/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop (abs_pos.mpr hz))
  have hzero : Tendsto (fun r : ℝ => arctan (|a| * r⁻¹)) atTop (𝓝 0) := by
    simpa using (Real.continuous_arctan.tendsto _).comp
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul |a|)
  have h := ((ht.const_mul (2*|a|)).sub (log_term_top |a|)).sub
    ((hzero.const_mul (2*|a|)).sub (log_term_small |a|))
  rw [show 2*|a| * (π/2)-0-(2*|a| * 0-0) = π*|a| by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have e : kernel a = kernel |a| := by funext x; simp only [kernel,mul_pow,sq_abs]
  rw [e, kernel_integral |a| (by positivity) hr]
  rfl

#print axioms scalar_integral
end Randic
