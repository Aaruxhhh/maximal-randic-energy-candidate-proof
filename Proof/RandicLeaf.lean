import RandicDirect
import RandicCosts
import RandicAnalyticExtended
open Real
noncomputable section
namespace Randic.Global.Site
variable (v : Site)

theorem rad (hu : 0 < v.u) :
    radius v.b v.t ≤ √2 + √(v.u:ℝ)/√v.d := by
  have hd : 0 < v.d := by unfold d; positivity
  have h : v.t + v.b ≤ 1+(v.u:ℝ)/v.d := by
    unfold t b
    field_simp
    apply div_le_div_of_nonneg_right _ hd.le
    unfold d
    linarith [Nat.cast_nonneg (α:=ℝ) v.k]
  have he : √v.b = √2 * (√(v.u:ℝ)/√v.d) := by
    rw [b,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),mul_div_assoc]
  have q : (√(v.u:ℝ)/√v.d)^2 = (v.u:ℝ)/v.d := by
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hd.le]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [he,add_sq,q,Real.sq_sqrt (by positivity)]
  linarith

theorem correction (hu : 0 < v.u) :
    (v.k:ℝ)/(2*v.d^2*√v.b) ≤ 1/(2*√(2*v.u))/√v.d := by
  have hd : 0 < v.d := by unfold d;positivity
  have he : √v.b = √(2*v.u)/√v.d := Real.sqrt_div (by positivity) _
  have hk : (v.k:ℝ) ≤ v.d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) v.u,Nat.cast_nonneg (α:=ℝ) v.m]
  rw [he]
  refine (div_le_div_of_nonneg_right hk (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  linear_combination (2*v.d*(√2*√(v.u:ℝ)))*Real.sq_sqrt hd.le

theorem second (hu : 0 < v.u) :
    3+v.u - 2*√2 - (2*√(v.u:ℝ)+1/(2*√(2*v.u)))/√v.d ≤ v.gamma := by
  rw [add_div,mul_div_assoc]
  linarith [v.rad hu,v.correction hu,v.first hu]

theorem large (hu : 0 < v.u) (h2 : v.u = 2 → 3 ≤ v.d) (h1 : v.u = 1 → 9 ≤ v.d) :
    (3432:ℝ)/10000 < v.gamma := by
  have hd : 0 < v.d := by unfold d;positivity
  have hs := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  apply lt_of_lt_of_le _ (v.second hu)
  have h := RandicRefExtended.direct_leaf_u2_u1_all (Real.sqrt_nonneg _) hs
    (Real.sqrt_pos.mpr hd) (Real.mul_self_sqrt hd.le)
  by_cases a : v.u = 1
  · simpa only [a,Nat.cast_one,Real.sqrt_one,mul_one,show (3:ℝ)+1=4 by norm_num] using h.2 (h1 a)
  by_cases b : v.u = 2
  · rw [b,Nat.cast_ofNat,show (3:ℝ)+2=5 by norm_num,show √(2*2:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num,
      show (2:ℝ)*2=4 by norm_num]
    exact h.1 (h2 b)
  exact RandicRefExtended.direct_leaf_u_ge_3_all (Real.sqrt_nonneg _) hs
    (by exact_mod_cast (by omega : 3 ≤ v.u)) (by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) v.k,Nat.cast_nonneg (α:=ℝ) v.m])
    (Real.sqrt_nonneg _) (Real.mul_self_sqrt (by positivity)) (Real.sqrt_pos.mpr hd)
    (Real.mul_self_sqrt hd.le) (by positivity) (Real.mul_self_sqrt (by positivity))
end Randic.Global.Site

