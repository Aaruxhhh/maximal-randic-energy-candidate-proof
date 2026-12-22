import RandicSchur
open Matrix Finset
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C] [DecidableEq L] [DecidableEq J]

def tall (Z : Matrix C J ℝ) : Matrix (C ⊕ L) J ℝ :=
  Matrix.of fun i => Sum.elim Z (fun _ _ => 0) i
def spider (K : Matrix C C ℝ) (Y : Matrix C L ℝ) (Z : Matrix C J ℝ) :=
  armed (joined K Y 0) (tall Z) 1

omit [Fintype C] [Fintype L] [Fintype J] [DecidableEq C] [DecidableEq L] in
theorem spider_symm {K : Matrix C C ℝ} (h : K.IsHermitian) (Y : Matrix C L ℝ) (Z : Matrix C J ℝ) :
    (spider K Y Z).IsHermitian := armed_symm (joined_symm h Y (by simp [IsHermitian])) _ _

def reduced (K : Matrix C C ℝ) (Y : Matrix C L ℝ) (Z : Matrix C J ℝ) (x : ℝ) :=
  Matrix.of fun i k => shift K x i k +
    (x:ℂ)^2/(1+(x:ℂ)^2) * ((Z * Zᵀ) i k : ℂ) + (x:ℂ)^2 * ((Y * Yᵀ) i k : ℂ)

theorem spider_det (K : Matrix C C ℝ) (Y : Matrix C L ℝ) (Z : Matrix C J ℝ) (x : ℝ) :
    (shift (spider K Y Z) x).det =
      (1+(x:ℂ)^2)^Fintype.card J * (reduced K Y Z x).det := by
  rw [spider,arms_det]
  let P := Matrix.of fun i j => z x * (Y i j:ℂ)
  let U := Matrix.of fun i k => shift K x i k +
    (x:ℂ)^2/(1+(x:ℂ)^2) * ((Z * Zᵀ) i k : ℂ)
  have em : (Matrix.of fun i k => shift (joined K Y 0) x i k +
      (x:ℂ)^2/(1+(x:ℂ)^2) *
        ((tall (L:=L) Z * (tall Z)ᵀ) i k : ℂ)) =
      fromBlocks U P Pᵀ 1 := by
    ext (i|i) (j|j) <;>
      simp [U,P,shift_apply,tall,Matrix.mul_apply,joined,Matrix.one_apply]
  rw [em,det_fromBlocks_one₂₂]
  congr 2
  ext i k
  have ep : (P * Pᵀ) i k = -((x:ℂ)^2 * ((Y * Yᵀ) i k : ℂ)) := by
    simp [P,Matrix.mul_apply,mul_mul_mul_comm (z x) _ (z x),z_sq,Finset.mul_sum]
  rw [Matrix.sub_apply,ep,sub_neg_eq_add]
  rfl

def singleM (r : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => r
def localW (c b t : ℝ) := spider (singleM c) (singleM (Real.sqrt b)) (singleM (Real.sqrt t))
theorem symmW (c b t : ℝ) : (localW c b t).IsHermitian :=
  spider_symm (by ext; simp [singleM]) _ _
def D (b t x : ℝ) := 1 + x^2/(1+x^2)*t + x^2*b
theorem local_det (c b t x : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (shift (localW c b t) x).det =
      (1+(x:ℂ)^2) * (↑(D b t x) + z x * (c:ℂ)) := by
  rw [localW,spider_det,Matrix.det_unique]
  simp [reduced,singleM,shift_apply,Matrix.mul_apply,Real.mul_self_sqrt hb,
    Real.mul_self_sqrt ht,D]
  left
  ring
#print axioms local_det
end Randic.Global

