import RandicIntegral
import RandicSpectral

open Filter Topology Real Matrix Finset
noncomputable section
namespace Randic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Real determinant form: det(I + x² A²) = product (1 + x² λᵢ²).
theorem det_shift {A : Matrix ι ι ℝ} (h : A.IsHermitian) (x : ℝ) :
    (1 + x^2 • (A*A)).det = ∏ i, (1+(h.eigenvalues i * x)^2) := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hU : U * star U = 1 := h.eigenvectorUnitary.property.2
  have hV : star U * U = 1 := h.eigenvectorUnitary.property.1
  have d : star U * A * U = diagonal h.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h.star_mul_self_mul_eq_diagonal
  have dd : star U * (A*A) * U = diagonal h.eigenvalues * diagonal h.eigenvalues := by
    rw [← d]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U),hU,one_mul]
  let M := 1 + x^2 • (A*A)
  have he : star U * M * U = diagonal (fun i => 1+(h.eigenvalues i*x)^2) := by
    unfold M
    rw [Matrix.mul_add,Matrix.add_mul,mul_one,hV,Matrix.mul_smul,Matrix.smul_mul,dd,
        Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul,
        ← Matrix.diagonal_one,Matrix.diagonal_add]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  calc
    _ = (star U * M * U).det := by
      rw [Matrix.det_mul,Matrix.det_mul,mul_comm (star U).det,mul_assoc,
          ← Matrix.det_mul,hV,Matrix.det_one,mul_one]
    _ = _ := by rw [he, Matrix.det_diagonal]

def detIntegrand (A : Matrix ι ι ℝ) (x : ℝ) : ℝ := log (1 + x^2 • (A*A)).det / x^2

theorem det_integrand_eq {A : Matrix ι ι ℝ} (h : A.IsHermitian) (x : ℝ) :
    detIntegrand A x = ∑ i, kernel (h.eigenvalues i) x := by
  unfold detIntegrand kernel
  rw [det_shift h,Real.log_prod,Finset.sum_div]
  intro i _
  positivity

theorem determinant_integral {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    Tendsto (fun r : ℝ => ∫ x in r⁻¹..r, detIntegrand A x) atTop (𝓝 (π * mass h)) := by
  unfold mass
  rw [Finset.mul_sum]
  have lim := tendsto_finset_sum univ (fun i _ => scalar_integral (h.eigenvalues i))
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have e : detIntegrand A = fun x => ∑ i, kernel (h.eigenvalues i) x :=
    funext (det_integrand_eq h)
  rw [e,intervalIntegral.integral_finset_sum (f := fun i x => kernel (h.eigenvalues i) x)
    (fun i _ => kernel_integrable _ (by positivity) hr)]

theorem graph_integral (G : SimpleGraph ι) [DecidableRel G.Adj] :
    Tendsto (fun r : ℝ => ∫ x in r⁻¹..r, detIntegrand (matrixR G) x)
      atTop (𝓝 (π * energy G)) := determinant_integral (hermitianR G)

#print axioms graph_integral
end Randic
