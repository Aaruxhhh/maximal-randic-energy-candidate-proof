import RandicDeterminant
import RandicForest

noncomputable section
open Matrix Real Finset Filter Topology
namespace Randic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shift (A : Matrix ι ι ℝ) (x : ℝ) : Matrix ι ι ℂ :=
  1 + (Complex.I * (x:ℂ)) • Complex.ofRealHom.mapMatrix A

theorem complex_shift {A : Matrix ι ι ℝ} (h : A.IsHermitian) (x : ℝ) :
    Complex.normSq (shift A x).det = (1 + x^2 • (A*A)).det := by
  let f := Complex.ofRealHom
  let M := f.mapMatrix A
  have ha : Mᴴ = M := by
    ext i j
    change star (↑(A j i) : ℂ) = ↑(A i j)
    have symm := congrArg (fun L : Matrix ι ι ℝ => L i j) h
    have e : A j i = A i j := by simpa using symm
    rw [e,Complex.star_def,Complex.conj_ofReal]
  let z := Complex.I * (x:ℂ)
  have hz : star z = -z := by simp [z,Complex.star_def]
  have hsq : z*z = -((x:ℂ)^2) := by
    unfold z
    rw [mul_mul_mul_comm, Complex.I_mul_I,neg_one_mul,sq]
  have he : shift A x * (shift A x)ᴴ = 1 + (x:ℂ)^2 • (M*M) := by
    change (1 + z • M : Matrix ι ι ℂ) * (1 + z • M : Matrix ι ι ℂ)ᴴ = _
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
      ha,hz,neg_smul,← sub_eq_add_neg, Matrix.mul_sub, mul_one, Matrix.add_mul,
      one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, neg_smul]
    abel
  have em : f.mapMatrix (1 + x^2 • (A*A)) = 1 + (x:ℂ)^2 • (M*M) := by
    rw [map_add,map_one,← map_mul]
    congr 1
    ext i j
    change ↑((x^2) * (A*A) i j) = (x:ℂ)^2 * ↑((A*A) i j)
    push_cast
    rfl
  apply Complex.ofReal_injective
  change _ = f _
  rw [← Complex.mul_conj,← Complex.star_def,← Matrix.det_conjTranspose,← Matrix.det_mul,
    he,f.map_det,em]

theorem shift_nonzero {A : Matrix ι ι ℝ} (h : A.IsHermitian) (x : ℝ) :
    (shift A x).det ≠ 0 := by
  intro he
  have hp : 0 < Complex.normSq (shift A x).det := by
    rw [complex_shift h,det_shift h]
    exact Finset.prod_pos fun i _ => by positivity
  simp [he] at hp

theorem complex_integral {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    Tendsto (fun r : ℝ => ∫ x in r⁻¹..r, log (Complex.normSq (shift A x).det) / x^2)
      atTop (𝓝 (π * mass h)) := by
  simp_rw [complex_shift h]
  exact determinant_integral h

#print axioms complex_integral
#print axioms shift_nonzero
end Randic
