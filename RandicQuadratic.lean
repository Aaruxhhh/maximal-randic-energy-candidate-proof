import RandicValues
import RandicSite
open Real Matrix
noncomputable section
namespace Randic.Global

def poly (b t x : ℝ) := 1 + (1+t+b)*x^2 + b*x^4
theorem local_poly {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (c x : ℝ) :
    Complex.normSq (shift (localW c b t) x).det =
    (poly b t x)^2 + (c*x*(1+x^2))^2 := by
  rw [local_det _ _ _ _ hb ht,map_mul,
    show 1+(x:ℂ)^2 = ↑(1+x^2:ℝ) by push_cast; rfl,Complex.normSq_ofReal]
  have h : poly b t x = (1+x^2) * D b t x := by
    unfold poly D
    field_simp
    ring
  rw [h]
  simp [Complex.normSq_apply,z]
  ring

def quad (s v x : ℝ) := (1-v*x^2)^2 + (s*x)^2

theorem val_quad {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (h : 4*v ≤ s^2) :
    Value (fun x => log (quad s v x)/x^2) s := by
  let r := √(s^2 - 4*v)
  have hr : r^2 = s^2 - 4*v := Real.sq_sqrt (by linarith)
  have rl : r ≤ s := by nlinarith
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  let p := (s+r)/2
  let q := (s-r)/2
  have hp : 0 ≤ p := by unfold p; linarith
  have hq : 0 ≤ q := by unfold q; linarith
  have e : p+q = s := by unfold p q;ring
  have u : p*q = v := by unfold p q;nlinarith
  have f : (fun x => log (quad s v x)/x^2) = (fun x => kernel p x + kernel q x) := by
    funext x
    have a : quad s v x = (1+(p*x)^2)*(1+(q*x)^2) := by
      rw [quad,← e,← u];ring
    rw [a,Real.log_mul (by positivity) (by positivity),add_div];rfl
  have t := (val_kernel p).add (val_kernel q)
  rwa [abs_of_nonneg hp,abs_of_nonneg hq,e,← f] at t

theorem bare_mass {c t z : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hz : 1 ≤ z)
    (h : t*z ≤ (z+c)*(z^2-1)) :
    mass (symmW c 0 t) ≤ 2*z+c := by
  have zp : 0 < z := by linarith
  let v := c/z
  have vz : v*z = c := div_mul_cancel₀ _ zp.ne'
  have vl : v ≤ c := (div_le_iff₀ zp).mpr (by nlinarith)
  have vn : 0 ≤ v := div_nonneg hc zp.le
  have q := val_quad (show 0 ≤ z+c by positivity) vn
    (by nlinarith [sq_nonneg (z-c)] : 4*v ≤ (z+c)^2)
  have w := (val_kernel z).add q
  rw [abs_of_pos zp,show z+(z+c) = 2*z+c by ring] at w
  apply (val_det (symmW c 0 t)).le w
  intro x hx
  let y := z^2+z*c-v
  have hy : 1+t ≤ y := by
    apply le_of_mul_le_mul_right _ zp
    unfold y
    nlinarith
  have eq : (1+(z*x)^2)*quad (z+c) v x =
      (1+y*x^2)^2 + (c*x*(1+x^2))^2 := by
    unfold quad y
    conv_rhs => rw [← vz]
    conv_lhs => rw [← vz]
    ring
  rw [integr,local_poly (by norm_num) ht,kernel,← add_div,
    ← Real.log_mul (by positivity) (by unfold quad; positivity),eq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg x)
  simp only [poly,add_zero,zero_mul]
  apply Real.log_le_log (by positivity)
  exact add_le_add_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_right hy (sq_nonneg x)) _) 2) _
#print axioms bare_mass
end Randic.Global

