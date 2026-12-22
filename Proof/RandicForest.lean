import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Matrix Finset Real
noncomputable section
namespace Randic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Apply log u ≤ u-1 to the positive eigenvalues of the Gram matrix.
theorem gram_log_bound (A : Matrix ι ι ℂ) (ha : A.det ≠ 0) :
    log (Complex.normSq A.det) ≤ (A * Aᴴ).trace.re - Fintype.card ι := by
  let h := Matrix.isHermitian_mul_conjTranspose_self A
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hd : Complex.normSq A.det = ∏ i, h.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod,← Complex.mul_conj,← Complex.star_def,
        ← Matrix.det_conjTranspose,← Matrix.det_mul,h.det_eq_prod_eigenvalues]
    rfl
  have ht : (A * Aᴴ).trace.re = ∑ i, h.eigenvalues i := by
    have htr : (A * Aᴴ).trace = (↑(∑ i, h.eigenvalues i) : ℂ) := by
      rw [Complex.ofReal_sum]
      calc
        _ = (U * diagonal (fun i => (h.eigenvalues i : ℂ)) * star U).trace :=
          congrArg Matrix.trace h.spectral_theorem
        _ = _ := by rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,one_mul,Matrix.trace_diagonal]
    rw [htr,Complex.ofReal_re]
  have hp (i : ι) : 0 < h.eigenvalues i := by
    refine lt_of_le_of_ne (Matrix.eigenvalues_self_mul_conjTranspose_nonneg A i) ?_
    intro he
    have hz := Finset.prod_eq_zero (s := univ) (f := h.eigenvalues) (mem_univ i) he.symm
    exact ha (Complex.normSq_eq_zero.mp (hd.trans hz))
  rw [ht,hd,Real.log_prod _ _ (fun i _ => (hp i).ne')]
  have ineq := Finset.sum_le_sum (s := (univ : Finset ι))
    (fun i _ => Real.log_le_sub_one_of_pos (hp i))
  simpa [Finset.sum_sub_distrib] using ineq

-- A root uses coefficient zero. A nonroot removes the projection onto
-- its original parent. The triangular operation preserves the determinant.
def projection (p : ι → ι) (c : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if p i = j then c i else 0

theorem projected_diag (A : Matrix ι ι ℂ) (unitRows : ∀ i, (A*Aᴴ) i i = 1)
    (p : ι → ι) (c : ι → ℂ) (hc : ∀ i, c i = 0 ∨ c i = (A*Aᴴ) i (p i))
    (i : ι) :
    let B := (1-projection p c)*A
    (B*Bᴴ) i i = 1 - (Complex.normSq (c i) : ℂ) := by
  let P := projection p c
  let G := A * Aᴴ
  have left (X : Matrix ι ι ℂ) (j : ι) : (P*X) i j = c i * X (p i) j := by
    simp [Matrix.mul_apply,P,projection,ite_mul]
  have right (X : Matrix ι ι ℂ) (j : ι) : (X*Pᴴ) j i = X j (p i) * star (c i) := by
    simp [Matrix.mul_apply,P,projection,apply_ite,mul_ite]
  have diag : G (p i) (p i) = 1 := unitRows _
  have symm : G (p i) i = star (G i (p i)) :=
    (congrArg (fun M : Matrix ι ι ℂ => M (p i) i)
      (Matrix.isHermitian_mul_conjTranspose_self A)).symm
  have self : G i i = 1 := unitRows _
  dsimp only
  change ((((1 : Matrix ι ι ℂ)-P)*A)*(((1 : Matrix ι ι ℂ)-P)*A)ᴴ : Matrix ι ι ℂ) i i = _
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (1-P) A,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  change ((1-P)*G*(1-Pᴴ) : Matrix ι ι ℂ) i i = _
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,Matrix.sub_apply,right,
    Matrix.sub_apply,Matrix.sub_apply,left,left,self,symm,diag]
  rcases hc i with hz|hz
  · simp [hz]
  · change c i = G i (p i) at hz
    rw [← hz,← Complex.mul_conj,Complex.star_def]
    ring

theorem forest_log_gain [LinearOrder ι] (A : Matrix ι ι ℂ) (ha : A.det ≠ 0)
    (unitRows : ∀ i, (A*Aᴴ) i i = 1) (p : ι → ι) (c : ι → ℂ)
    (hc : ∀ i, c i = 0 ∨ (p i < i ∧ c i = (A*Aᴴ) i (p i))) :
    log (Complex.normSq A.det) ≤ -(∑ i, Complex.normSq (c i)) := by
  let T := 1 - projection p c
  have td : T.det = 1 := by
    have tri : T.BlockTriangular OrderDual.toDual := by
      intro i j h
      change i < j at h
      rcases hc i with z|⟨lt,_⟩
      · simp [T,projection,Matrix.one_apply,h.ne,z]
      · simp [T,projection,Matrix.one_apply,h.ne,(lt.trans h).ne]
    rw [Matrix.det_of_lowerTriangular _ tri]
    apply Finset.prod_eq_one
    intro i _
    rcases hc i with z|⟨lt,_⟩
    · simp [T,projection,z]
    · simp [T,projection,lt.ne]
  have bd : (T*A).det = A.det := by rw [Matrix.det_mul,td,one_mul]
  have h := gram_log_bound (T*A) (by rwa [bd])
  have ht : ((T*A)*(T*A)ᴴ).trace = ∑ i, (1-(Complex.normSq (c i) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact projected_diag A unitRows p c (fun j => (hc j).imp_right And.right) i
  rw [bd,ht,Finset.sum_sub_distrib,← Complex.ofReal_sum] at h
  simpa using h

#print axioms forest_log_gain
end Randic
