import RandicArms
import RandicReindex
import RandicSunDegrees
import RandicThreshold
open Matrix
open scoped Classical
noncomputable section
namespace Randic

def cArm : ℝ := Real.sqrt (1/2)
theorem cArm_sq : cArm*cArm = 1/2 := Real.mul_self_sqrt (by norm_num)
theorem cArm_eq : cArm = (Real.sqrt 2)⁻¹ := by
  rw [cArm, Real.sqrt_div (by norm_num), Real.sqrt_one,one_div]

abbrev singleZero : (0 : Matrix Unit Unit ℝ).IsHermitian := isHermitian_zero
def oneWeight (x : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => x

theorem compressed_sun :
    mass (armed_symm singleZero (oneWeight cArm) cArm) = 2 := by
  rw [mass_of_cube]
  · simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_sum_type,
      armed,joined,wide,pairs,oneWeight,cArm_sq]
    norm_num
  · ext (i|i|i) (j|j|j) <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,armed,joined,wide,pairs,oneWeight,cArm_sq] <;>
      ring

def sunW (p : Nat) := oneWeight (cArm / Real.sqrt p)
def allOne (p : Nat) : Fin p → Unit := fun _ => ()

theorem sun_collect {p : Nat} (hp : 0 < p) :
    collectCols (sunW p) (allOne p) = oneWeight cArm := by
  ext i j
  have h : copies (allOne p) j = p := by simp [copies,allOne]
  simp only [collectCols,sunW,oneWeight,Matrix.of_apply,h]
  exact div_mul_cancel₀ _ (by positivity)

theorem sun_block (p : Nat) :
    mass (armed_symm singleZero (expand (sunW p) (allOne p)) cArm) = energy (sun p) := by
  apply mass_equiv _ (hermitianR (sun p)) (sunLabel p)
  have a (u v) : (sun p).Adj u v = sunAdj u v := rfl
  have h := sun_degrees p
  rintro (i|i|i) (j|j|j) <;>
    simp [matrixR,sunLabel,a,sunAdj,h.1,fun t => (h.2 t).1,fun t => (h.2 t).2,
      armed,joined,wide,pairs,sunW,oneWeight,expand,cArm_eq,Matrix.one_apply,div_eq_mul_inv,
      mul_comm, eq_comm]

theorem sun_energy {p : Nat} (hp : 0 < p) :
    energy (sun p) - ((2*p+1:Nat):ℝ) * cArm = Gram.offset (2*p+1) := by
  have e := compress_arms singleZero (sunW p) (allOne p) (show 0 ≤ cArm from Real.sqrt_nonneg _)
  rw [sun_block,sun_collect hp,compressed_sun] at e
  rw [Gram.offset,if_pos (by omega : (2*p+1)%2 = 1)]
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin] at e
  change _ = 2 - 3*cArm
  push_cast at e ⊢
  linarith
#print axioms sun_energy
end Randic

