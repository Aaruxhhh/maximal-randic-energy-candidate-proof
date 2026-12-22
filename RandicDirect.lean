import RandicQuadratic
import RandicCorrection
open Real
noncomputable section
namespace Randic.Global
def radius (b t : ℝ) := √(1+t+b+2*√b)

theorem val_base {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Value (fun x => log ((poly b t x)^2)/x^2) (2*radius b t) := by
  have e : (radius b t)^2 = 1+t+b+2*√b := Real.sq_sqrt (by positivity)
  have d : 4*√b ≤ (radius b t)^2 := by
    rw [e];nlinarith [sq_nonneg (1-√b),Real.sq_sqrt hb]
  have h := (val_quad (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) d).mul 2
  have f (x : ℝ) : quad (radius b t) (√b) x = poly b t x := by
    rw [quad,mul_pow (radius b t),e,poly]
    linear_combination x^4 * Real.sq_sqrt hb
  convert h using 1
  funext x
  unfold radius at f
  rw [f,Real.log_pow,mul_div_assoc]
  norm_num

theorem leaf_mass {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (c : ℝ) :
    mass (symmW c b t) ≤ 2*radius b t + c^2/(4*√b) := by
  have h := (val_base hb.le ht).add ((val_correction hb).mul (c^2))
  rw [← mul_div_assoc,mul_one] at h
  apply (val_det (symmW c b t)).le h
  intro x hx
  rw [integr,local_poly hb.le ht]
  have hp : 0 < poly b t x := by unfold poly;positivity
  have hp2 : (1+x^2)*(1+b*x^2) ≤ poly b t x := by
    unfold poly
    nlinarith [mul_nonneg ht (sq_nonneg x)]
  let u := (c*x*(1+x^2))^2 / (poly b t x)^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ (c*x)^2 / (1+b*x^2)^2 := by
    refine le_trans (div_le_div_of_nonneg_left (sq_nonneg _)
      (show 0 < ((1+x^2)*(1+b*x^2))^2 by positivity)
      (pow_le_pow_left₀ (by positivity) hp2 2)) ?_
    rw [mul_pow,mul_pow (1+x^2)]
    exact le_of_eq (by field_simp; ring)
  have e : (poly b t x)^2 + (c*x*(1+x^2))^2 = (poly b t x)^2 * (1+u) := by
    unfold u;field_simp
  rw [e,Real.log_mul (by positivity) (by positivity),add_div]
  apply add_le_add_left
  have hlog : log (1+u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1+u by positivity)]
  refine le_trans (div_le_div_of_nonneg_right (hlog.trans hu') (sq_nonneg x)) ?_
  exact le_of_eq (by field_simp; ring)

namespace Site
variable (v : Site)

theorem first (hu : 0 < v.u) :
    3+v.u - 2*radius v.b v.t - (v.k:ℝ)/(2*v.d^2*√v.b) ≤ v.gamma := by
  have hd : 0 < v.d := by unfold d; positivity
  have hb : 0 < v.b := by unfold b; positivity
  have h : mass v.symm ≤ 2*radius v.b v.t + v.c^2/(4*√v.b) := leaf_mass hb v.tn _
  have e : v.c^2/(4*√v.b) = (v.k:ℝ)/(2*v.d^2*√v.b) := by
    rw [c,div_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [e] at h
  unfold gamma
  linarith
end Site
end Randic.Global


