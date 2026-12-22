import RandicIntegral
open Real Filter Topology MeasureTheory
noncomputable section
namespace Randic.Global

def gain (a x : ℝ) := a * x^2 / (4 * (a^2 + x^2)^2)
def prim (a x : ℝ) := (arctan (a⁻¹*x) - a*x/(a^2+x^2))/8

variable {a : ℝ}
theorem deriv (ha : 0 < a) (x : ℝ) :
    HasDerivAt (prim a) (gain a x) x := by
  have v := hasDerivAt_id' x
  have h := (((v.const_mul a⁻¹).arctan).sub
    ((v.const_mul a).div ((v.pow 2).const_add (a^2)) (by positivity))).div_const 8
  convert h using 1
  unfold gain
  field_simp
  ring

theorem gain_int (ha : 0 < a) (l u : ℝ) :
    IntervalIntegrable (gain a) volume l u := by
  have c : Continuous (gain a) := by
    unfold gain
    exact (continuous_const.mul (continuous_id'.pow 2)).div
      (continuous_const.mul ((continuous_const.add (continuous_id'.pow 2)).pow 2))
      (fun _ => by positivity)
  exact c.intervalIntegrable l u

theorem gain_lim (ha : 0 < a) :
    Tendsto (fun r : ℝ => ∫ x in r⁻¹..r, gain a x) atTop (𝓝 (π/16)) := by
  have h1 : Tendsto (fun r : ℝ => arctan (a⁻¹*r)) atTop (𝓝 (π/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop (inv_pos.mpr ha))
  have h2 : Tendsto (fun r : ℝ => a*r/(a^2+r^2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun r : ℝ => a*r⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul a) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      calc
        _ ≤ a*r/r^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_add_of_nonneg_left (sq_nonneg _))
        _ = _ := by field_simp; ring
  have hc : Continuous (prim a) := by
    unfold prim
    exact ((Real.continuous_arctan.comp (continuous_const.mul continuous_id')).sub
      ((continuous_const.mul continuous_id').div (continuous_const.add (continuous_id'.pow 2))
      (fun _ => by positivity))).div_const _
  have hz : Tendsto (fun r : ℝ => prim a r⁻¹) atTop (𝓝 0) := by
    have h : prim a 0 = 0 := by simp [prim]
    rw [← h]
    exact (hc.tendsto 0).comp tendsto_inv_atTop_zero
  have t := ((h1.sub h2).div_const 8).sub hz
  rw [show (π/2-0)/8-0 = π/16 by ring] at t
  apply t.congr'
  filter_upwards with r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => deriv ha x) (gain_int ha _ _)]
  rfl

#print axioms gain_lim
end Randic.Global


namespace Randic.Global

structure Value (f : ℝ → ℝ) (a : ℝ) : Prop where
  int : ∀ {l u : ℝ}, 0 < l → 0 < u → IntervalIntegrable f volume l u
  lim : Tendsto (fun r : ℝ => ∫ x in r⁻¹..r, f x) atTop (𝓝 (π*a))

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem Value.add (h : Value f a) (k : Value g b) : Value (fun x => f x + g x) (a+b) := by
  refine ⟨fun l u => (h.int l u).add (k.int l u),?_⟩
  rw [mul_add]
  apply (h.lim.add k.lim).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (intervalIntegral.integral_add (h.int (inv_pos.mpr hr) hr) (k.int (inv_pos.mpr hr) hr)).symm

theorem Value.mul (h : Value f a) (d : ℝ) : Value (fun x => d*f x) (d*a) := by
  refine ⟨fun l u => (h.int l u).const_mul d,?_⟩
  rw [mul_left_comm]
  apply (h.lim.const_mul d).congr'
  filter_upwards with r
  rw [intervalIntegral.integral_const_mul]

theorem val_sum {C : Type} [Fintype C] (F : C → ℝ → ℝ) (v : C → ℝ)
    (h : ∀ i, Value (F i) (v i)) :
    Value (fun x => ∑ i, F i x) (∑ i, v i) := by
  classical
  generalize (Finset.univ : Finset C) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; constructor <;> simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Value.le (h : Value f a) (k : Value g b) (u : ∀ x, 0 < x → f x ≤ g x) : a ≤ b := by
  apply le_of_mul_le_mul_left _ Real.pi_pos
  apply le_of_tendsto_of_tendsto h.lim k.lim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hp : 0 < r := by linarith
  have hv := inv_pos.mpr hp
  exact intervalIntegral.integral_mono_on ((inv_le_one_of_one_le₀ hr).trans hr)
    (h.int hv hp) (k.int hv hp) (fun x hx => u x (hv.trans_le hx.1))

theorem val_gain (ha : 0 < a) : Value (gain a) (1/16) := by
  refine ⟨fun {_ _} _ _ => gain_int ha _ _,?_⟩
  rw [← mul_div_assoc,mul_one]
  exact gain_lim ha
end Randic.Global
