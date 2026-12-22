import RandicGainIntegral
import RandicComplex
open Matrix Real Finset Filter
noncomputable section
namespace Randic.Global
variable {C : Type} [Fintype C] [DecidableEq C]

theorem val_kernel (a : ℝ) : Value (kernel a) |a| :=
  ⟨fun {_ _} l u => kernel_integrable _ l u, scalar_integral _⟩

def integr (A : Matrix C C ℝ) (x : ℝ) := log (Complex.normSq (shift A x).det) / x^2

theorem val_det {A : Matrix C C ℝ} (h : A.IsHermitian) : Value (integr A) (mass h) := by
  have e : integr A = fun x => ∑ i, kernel (h.eigenvalues i) x := by
    funext x
    rw [integr,complex_shift h]
    exact det_integrand_eq h x
  rw [e]
  exact val_sum _ _ (fun i => val_kernel _)

theorem val_scale {A : Matrix C C ℝ} (h : A.IsHermitian) (s : ℝ) (hs : 0 ≤ s) :
    Value (integr (s • A)) (s * mass h) := by
  have e : integr (s • A) = fun x => ∑ i, kernel (s * h.eigenvalues i) x := by
    funext x
    have t : shift (s • A) x = shift A (s*x) := by
      ext i j
      simp [shift,Matrix.smul_apply]
      ring
    rw [integr,t,complex_shift h,det_shift h,Real.log_prod,Finset.sum_div]
    · apply sum_congr rfl
      intro i _
      unfold kernel
      rw [mul_assoc s, mul_left_comm]
    · exact fun i _ => by positivity
  rw [e,mass,Finset.mul_sum]
  apply val_sum
  intro i
  simpa only [abs_mul,abs_of_nonneg hs] using val_kernel (s*h.eigenvalues i)

omit [Fintype C] [DecidableEq C] in
theorem val_edges (kids : Finset C) (w : C → ℝ) (hw : ∀ i, 0 < w i) :
    Value (fun x => ∑ i ∈ kids, gain (w i) x) (kids.card / 16 : ℝ) := by
  classical
  induction kids using Finset.induction_on with
  | empty => simp only [sum_empty,card_empty,Nat.cast_zero,zero_div]; constructor <;> simp
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,add_div]
    rw [add_comm (_/16)]
    exact (val_gain (hw i)).add ih
end Randic.Global

