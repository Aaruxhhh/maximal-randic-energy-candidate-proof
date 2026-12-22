import RandicTransfer
noncomputable section
namespace Randic
open Matrix
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

def liftBlock (ι : Type) [DecidableEq ι] (T : Matrix κ ν ℝ) :=
  fromBlocks (1 : Matrix ι ι ℝ) 0 0 T

def joined (K : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) :=
  fromBlocks K C Cᴴ S

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem joined_symm {K : Matrix ι ι ℝ} {S : Matrix κ κ ℝ}
    (hk : K.IsHermitian) (C : Matrix ι κ ℝ) (hs : S.IsHermitian) :
    (joined K C S).IsHermitian := hk.fromBlocks rfl hs

variable (K : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (D : Matrix ι ν ℝ)
  (S : Matrix κ κ ℝ) (U : Matrix ν ν ℝ) (T : Matrix κ ν ℝ)

omit [DecidableEq κ] [DecidableEq ν] in
theorem joined_intertwine (hd : C*T = D) (hc : D*Tᴴ = C) (hs : S*T = T*U) :
    joined K C S * liftBlock ι T = liftBlock ι T * joined K D U := by
  have h := congrArg Matrix.conjTranspose hc
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  simp only [joined,liftBlock,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.one_mul,Matrix.mul_one,add_zero,zero_add,hd,h,hs]

omit [DecidableEq ν] in
theorem joined_residual {r : ℝ} (hsq : S*S = r^2 • (1 : Matrix κ κ ℝ))
    (hd : C*T = D) (hc : D*Tᴴ = C) (hs : S*T = T*U) (hu : U*Tᴴ = Tᴴ*S) :
    let A := joined K C S
    let R := 1 - liftBlock ι T * liftBlock ι Tᴴ
    A * (A * R) = r^2 • R := by
  let E := 1 - T*Tᴴ
  have ce : C * E = 0 := by
    unfold E
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hd,hc,sub_self]
  have se : S * E = E * S := by
    unfold E
    rw [Matrix.mul_sub, Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc,
      hs,Matrix.mul_assoc,hu,Matrix.mul_assoc]
  have re : 1 - liftBlock ι T * liftBlock ι Tᴴ =
      fromBlocks (0 : Matrix ι ι ℝ) 0 0 E := by
    simp only [liftBlock,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.one_mul,add_zero,zero_add]
    ext (i|i) (j|j) <;> simp [E,Matrix.one_apply]
  have cs : C * (S * E) = 0 := by rw [se,← Matrix.mul_assoc,ce,Matrix.zero_mul]
  have ss : S * (S * E) = r^2 • E := by
    rw [← Matrix.mul_assoc,hsq,Matrix.smul_mul,Matrix.one_mul]
  dsimp only
  rw [re]
  simp only [joined,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    zero_add,ce,cs,ss,fromBlocks_smul,smul_zero]

theorem joined_mass {r : ℝ} (hr : 0 ≤ r) (hk : K.IsHermitian)
    (hs : S.IsHermitian) (hu : U.IsHermitian) (hsq : S*S = r^2 • (1 : Matrix κ κ ℝ))
    (huq : U*U = r^2 • (1 : Matrix ν ν ℝ))
    (hd : C*T = D) (hc : D*Tᴴ = C) (ht : S*T = T*U) :
    mass (joined_symm hk C hs) - (Fintype.card (ι ⊕ κ):ℝ)*r =
    mass (joined_symm hk D hu) - (Fintype.card (ι ⊕ ν):ℝ)*r := by
  have h := congrArg Matrix.conjTranspose ht.symm
  rw [conjTranspose_mul,conjTranspose_mul,hs.eq,hu.eq] at h
  apply mass_transfer _ _ hr _ (liftBlock ι Tᴴ) (joined_intertwine K C D S U T hd hc ht)
    (joined_residual K C D S U T hsq hd hc ht h)
  simpa only [conjTranspose_conjTranspose] using
    joined_residual K D C U S Tᴴ huq hc (by simpa only [conjTranspose_conjTranspose] using hd) h
      (by simpa only [conjTranspose_conjTranspose] using ht)
#print axioms joined_mass
end Randic
