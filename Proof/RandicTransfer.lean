import RandicSpectral
open Matrix Finset
noncomputable section
namespace Randic
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

def basisM (h : A.IsHermitian) : Matrix ι ι ℝ := h.eigenvectorUnitary
theorem basis_left (h : A.IsHermitian) : star (basisM h) * basisM h = 1 :=
  h.eigenvectorUnitary.property.1
theorem basis_right (h : A.IsHermitian) : basisM h * star (basisM h) = 1 :=
  h.eigenvectorUnitary.property.2

theorem basis_eq (h : A.IsHermitian) :
    star (basisM h) * A = diagonal h.eigenvalues * star (basisM h) := by
  have d : star (basisM h) * A * basisM h = diagonal h.eigenvalues := by
    simpa only [basisM,RCLike.ofReal_real_eq_id,Function.id_comp] using
      h.star_mul_self_mul_eq_diagonal
  rw [← d,Matrix.mul_assoc _ (basisM h),basis_right,mul_one]

theorem eq_basis (h : A.IsHermitian) :
    A * basisM h = basisM h * diagonal h.eigenvalues := by
  have d := congrArg (fun M => basisM h * M * basisM h) (basis_eq h)
  simpa only [← Matrix.mul_assoc,basis_right,one_mul,
    Matrix.mul_assoc (basisM h * diagonal h.eigenvalues) (star (basisM h)),basis_left,mul_one] using d

def shifted (h : A.IsHermitian) (r : ℝ) :=
  basisM h * diagonal (fun i => |h.eigenvalues i| - r) * star (basisM h)

theorem trace_shifted (h : A.IsHermitian) (r : ℝ) :
    (shifted h r).trace = mass h - (Fintype.card ι:ℝ) * r := by
  unfold shifted
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,basis_left,one_mul,Matrix.trace_diagonal]
  simp [sum_sub_distrib,mass]

theorem transfer (h : A.IsHermitian) (k : B.IsHermitian) (r : ℝ)
    (P : Matrix ι κ ℝ) (hp : A * P = P * B) :
    shifted h r * P = P * shifted k r := by
  let W := star (basisM h) * P * basisM k
  have e : diagonal h.eigenvalues * W = W * diagonal k.eigenvalues := by
    unfold W
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← basis_eq,
      Matrix.mul_assoc _ A,hp,Matrix.mul_assoc _ _ (basisM k),Matrix.mul_assoc P B,eq_basis]
    simp only [Matrix.mul_assoc]
  have d : diagonal (fun i => |h.eigenvalues i| - r) * W =
      W * diagonal (fun i => |k.eigenvalues i| - r) := by
    ext i j
    have v := congrArg (fun M : Matrix ι κ ℝ => M i j) e
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at v ⊢
    by_cases hz : W i j = 0
    · simp [hz]
    · rw [mul_comm (W i j)] at v
      rw [mul_right_cancel₀ hz v,mul_comm]
  have t := congrArg (fun M => basisM h * M * star (basisM k)) d
  dsimp only [W] at t
  simp only [Matrix.mul_assoc,basis_right,Matrix.mul_one] at t
  rw [← Matrix.mul_assoc (basisM h) (star (basisM h)), basis_right,Matrix.one_mul] at t
  simpa only [shifted,Matrix.mul_assoc] using t

theorem kills (h : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (R : Matrix ι ι ℝ) (e : A * (A * R) = r^2 • R) :
    shifted h r * R = 0 := by
  have d := congrArg (fun M => star (basisM h) * M) e
  dsimp only at d
  rw [← Matrix.mul_assoc,basis_eq,Matrix.mul_assoc,← Matrix.mul_assoc _ A,
    basis_eq,Matrix.mul_assoc,Matrix.mul_smul] at d
  have z : diagonal (fun i => |h.eigenvalues i| - r) * (star (basisM h) * R) = 0 := by
    ext i j
    have a := congrArg (fun M : Matrix ι ι ℝ => M i j) d
    simp only [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at a ⊢
    by_cases hz : (star (basisM h) * R) i j = 0
    · simp [hz]
    rw [← mul_assoc,← sq] at a
    have ha := congrArg Real.sqrt (mul_right_cancel₀ hz a)
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hr] at ha
    rw [ha,sub_self,zero_mul]
  rw [shifted,Matrix.mul_assoc,Matrix.mul_assoc,z,Matrix.mul_zero]

theorem mass_transfer (h : A.IsHermitian) (k : B.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (P : Matrix ι κ ℝ) (Q : Matrix κ ι ℝ) (hp : A * P = P * B)
    (ha : A * (A * (1 - P*Q)) = r^2 • (1 - P*Q))
    (hb : B * (B * (1 - Q*P)) = r^2 • (1 - Q*P)) :
    mass h - (Fintype.card ι:ℝ)*r = mass k - (Fintype.card κ:ℝ)*r := by
  have ea := kills h hr _ ha
  have eb := kills k hr _ hb
  rw [Matrix.mul_sub,mul_one,sub_eq_zero,← Matrix.mul_assoc,transfer h k r P hp] at ea
  rw [Matrix.mul_sub,mul_one,sub_eq_zero] at eb
  rw [← trace_shifted,← trace_shifted,ea,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc,← eb]
#print axioms mass_transfer
end Randic

