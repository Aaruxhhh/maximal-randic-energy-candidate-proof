import RandicSpider
import RandicGainIntegral
open Matrix Real Finset
noncomputable section
namespace Randic.Global
structure Site where
  k : ℕ
  m : ℕ
  u : ℕ
namespace Site
variable (v : Site)
def d : ℝ := ↑v.k + ↑v.u + ↑v.m
def b : ℝ := 2*v.u/v.d
def t : ℝ := v.m/v.d
def c : ℝ := √(2*v.k)/v.d
def r (x : ℝ) := v.d * D v.b v.t x
def q (x : ℝ) := (v.r x)^2 + v.k*(2*x^2)
def W := localW v.c v.b v.t
theorem symm : v.W.IsHermitian := symmW _ _ _
def gamma := 3 + (v.u:ℝ) - mass v.symm
def Light := v = ⟨2,0,0⟩ ∨ v = ⟨1,1,0⟩
def factor : ℝ := if v.k = 2 then 1 else 2
theorem fp : 0 < v.factor := by unfold factor; split <;> norm_num
theorem bn : 0 ≤ v.b := by unfold b d; positivity
theorem tn : 0 ≤ v.t := by unfold t d; positivity
theorem qp (h : 0 < v.d) (x : ℝ) : 0 < v.q x := by
  have := v.bn
  have := v.tn
  unfold q r D
  positivity
theorem local_norm (h : 0 < v.d) (x : ℝ) :
    Complex.normSq (shift v.W x).det * v.d^2 = (1+x^2)^2 * v.q x := by
  rw [W,local_det _ _ _ _ v.bn v.tn,map_mul,
    show (1+(x:ℂ)^2) = ↑(1+x^2:ℝ) by push_cast; rfl,Complex.normSq_ofReal]
  have he : v.c^2 * v.d^2 = 2*v.k := by
    rw [c,div_pow,div_mul_cancel₀ _ (by positivity),Real.sq_sqrt (by positivity)]
  simp [Complex.normSq_apply,z,q,r]
  linear_combination ((1+x^2)^2*x^2)*he

theorem log_q (h : 0 < v.d) (x : ℝ) :
    2*log (1+x^2) + log (v.q x) =
      log (Complex.normSq (shift v.W x).det) + log (v.d^2) := by
  have h1 := mt Complex.normSq_eq_zero.mp (shift_nonzero v.symm x)
  rw [← Real.log_mul h1 (by positivity),v.local_norm h,
    Real.log_mul (by positivity) (v.qp h x).ne',Real.log_pow]
  norm_num

theorem light_q (x : ℝ) (h : v.Light) :
    (v.factor = 1 ∧ v.q x ≤ 4+4*x^2) ∨ (v.factor = 2 ∧ v.q x ≤ 9+2*x^2) := by
  rcases h with rfl|rfl
  · left; norm_num [factor,q,r,D,b,t,d]; ring_nf; exact le_rfl
  · right
    constructor
    · norm_num [factor]
    have u : x^2/(1+x^2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have l : 0 ≤ x^2/(1+x^2) := by positivity
    norm_num [q,r,D,b,t,d]
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 5+x^2/(1+x^2) by positivity)]

theorem edge_q (w : Site) (x : ℝ) (hv : v.Light) (hw : w.Light) :
    v.factor*w.factor * (v.q x * w.q x) ≤ 16*((v.factor*w.factor)^2+x^2)^2 := by
  have v0 : 0 ≤ v.q x := by unfold q; positivity
  have x4 : 0 ≤ x^4 := by positivity
  rcases v.light_q x hv with ⟨f,e⟩|⟨f,e⟩ <;>
    rcases w.light_q x hw with ⟨g,t⟩|⟨g,t⟩ <;>
    rw [f,g] <;> nlinarith only [x4,sq_nonneg x,mul_le_mul e t (show 0 ≤ w.q x by unfold q; positivity) (v0.trans e)]
end Site
end Randic.Global

