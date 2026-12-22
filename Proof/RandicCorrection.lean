import RandicGainIntegral
open Real Filter Topology MeasureTheory
noncomputable section
namespace Randic.Global
def lor (a x : ℝ) := a/(1+(a*x)^2)

theorem val_lor {a : ℝ} (ha : 0 < a) : Value (lor a) (1/2) := by
  have cont : Continuous (lor a) := continuous_const.div
    (continuous_const.add ((continuous_const.mul continuous_id').pow 2)) (fun _ => by positivity)
  have der (x : ℝ) : HasDerivAt (fun y => arctan (a*y)) (lor a x) x := by
    simpa [lor,div_eq_mul_inv,mul_comm] using ((hasDerivAt_id' x).const_mul a).arctan
  refine ⟨fun {_ _} _ _ => cont.intervalIntegrable _ _,?_⟩
  have h1 : Tendsto (fun r : ℝ => arctan (a*r)) atTop (𝓝 (π/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun r : ℝ => arctan (a*r⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_arctan.tendsto (a*0)).comp
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul a)
  rw [← mul_div_assoc,mul_one,← sub_zero (π/2)]
  apply (h1.sub h2).congr'
  filter_upwards with r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (cont.intervalIntegrable _ _)]

theorem val_correction {b : ℝ} (hb : 0 < b) :
    Value (fun x => 1/(1+b*x^2)^2) (1/(4*√b)) := by
  let a := √b
  have ha : 0 < a := Real.sqrt_pos.mpr hb
  have he : a^2 = b := Real.sq_sqrt hb.le
  have h := ((val_lor ha).add ((val_gain (inv_pos.mpr ha)).mul (-4))).mul a⁻¹
  have e : (fun x => a⁻¹*(lor a x + -4*gain a⁻¹ x)) = (fun x => 1/(1+b*x^2)^2) := by
    funext x
    unfold lor gain
    rw [← he,show a⁻¹^2+x^2 = (1+(a*x)^2)/a^2 by field_simp; ring]
    field_simp
    ring
  rw [e,show a⁻¹*(1/2 + -4*(1/16)) = 1/(4*a) by ring] at h
  exact h
#print axioms val_correction
end Randic.Global

