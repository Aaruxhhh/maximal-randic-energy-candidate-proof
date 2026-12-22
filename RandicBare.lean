import RandicQuadratic
import RandicCosts
open Real RandicAnalytic
noncomputable section
namespace Randic.Global.Site
variable (v : Site)

theorem bare (hu : v.u = 0) (hk : 1 ≤ v.k) (a y : ℝ)
    (ha : a * √(2*v.k) = (v.k:ℝ))
    (h : 1 ≤ (3-y-v.c)/2 ∧ 0 ≤ cubicG a (3-y) v.c) : y ≤ v.gamma := by
  have hd : 0 < v.d := by unfold d; positivity
  have ht : v.t = 1-a*v.c := by
    rw [t,c,← mul_div_assoc,ha]
    field_simp
    simp [d,hu]
  have hc : 0 ≤ v.c := by unfold c; positivity
  have hb : v.b = 0 := by simp [b,hu]
  have m := bare_mass hc v.tn h.1 (by
    rw [ht]
    unfold cubicG at h
    linarith only [h.2])
  have q : mass v.symm ≤ 2*((3-y-v.c)/2)+v.c := by
    change mass (symmW v.c v.b v.t) ≤ _
    rw [hb]
    exact m
  rw [gamma,hu,Nat.cast_zero]
  linarith

theorem bare_bound (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ k+m) :
    charge k m 0 ≤ (Site.mk k m 0).gamma := by
  let w := Site.mk k m 0
  have hd : 0 < w.d := by simp [w,d]; positivity
  have c0 : 0 < w.c := by unfold c; dsimp [w] at *; positivity
  have s := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s4 : √(4:ℝ) = 2 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num
  rcases k with _|(_|(_|k))
  · omega
  · have a : √2 / 2 * √(2*w.k) = (w.k:ℝ) := by simp [w];nlinarith
    rcases m with _|(_|m)
    · omega
    · have h : w.c ≤ √2/2 := by norm_num [w,c,d]
      have t := cubic_table_row1 (Real.sqrt_nonneg _) s c0.le h
      apply w.bare rfl hk (√2/2) _ a
      simpa only [charge,score,if_neg (by omega : ¬ (3 ≤ 1 ∧ 0 = 0)),Nat.cast_ofNat] using And.intro t.1 t.2.le
    · have h : w.c ≤ √2/3 := by
        norm_num [c,w]
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        simp [d]; linarith
      have t := cubic_table_row2 (Real.sqrt_nonneg _) s c0.le h
      apply w.bare rfl hk (√2/2) _ a
      simpa only [charge,score,if_neg (by omega : ¬ (3 ≤ 1 ∧ 0 = 0)),Nat.cast_ofNat] using And.intro t.1 t.2.le
  · have a : 1 * √(2*w.k) = (w.k:ℝ) := by norm_num [w,s4]
    apply w.bare rfl hk 1 _ a
    rcases m with _|m
    · norm_num [c,w,d,charge,score,cubicG,s4]
    have h : w.c ≤ 2/3 := by
      norm_num [w,c,d,s4]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    have t := cubic_table_row3 c0.le h
    simpa only [charge,score,if_neg (by omega : ¬ (3 ≤ 2 ∧ 0 = 0)),Nat.cast_ofNat] using And.intro t.1 t.2.le
  · let a := √(2*w.k)/2
    have k3 : 3 ≤ (w.k:ℝ) := by simp [w];linarith
    have ss := Real.mul_self_sqrt (show 0 ≤ 2*(w.k:ℝ) by positivity)
    have ha : a * √(2*w.k) = (w.k:ℝ) := by unfold a;nlinarith
    have aa : a*a = (w.k:ℝ)/2 := by unfold a;nlinarith
    have h : w.c ≤ √(2/3) := by
      apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
      rw [c,div_pow,Real.sq_sqrt (by positivity)]
      apply (div_le_iff₀ (by positivity)).mpr
      have le : (w.k:ℝ) ≤ w.d := by unfold d; simp [w]
      nlinarith
    have t := cubic_k_ge_3 (Real.sqrt_nonneg _) s (Real.sqrt_nonneg _)
      (Real.mul_self_sqrt (by norm_num)) (show 0 ≤ a by unfold a; positivity) aa k3 c0 h
    rw [charge,if_pos (by omega)]
    exact w.bare rfl hk a _ ha ⟨t.1.le,t.2.le⟩

#print axioms bare_bound
end Randic.Global.Site


