import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Tactic.Linarith

open Matrix Finset
noncomputable section
namespace Randic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mass {A : Matrix ι ι ℝ} (h : A.IsHermitian) :=
  ∑ i, |h.eigenvalues i|

def matrixR (G : SimpleGraph ι) [DecidableRel G.Adj] : Matrix ι ι ℝ :=
  Matrix.of fun i j => if G.Adj i j then
    1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0

omit [DecidableEq ι] in
theorem hermitianR (G : SimpleGraph ι) [DecidableRel G.Adj] : (matrixR G).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [matrixR, Matrix.of_apply, star_trivial]
  by_cases a : G.Adj i j
  · simp only [if_pos a, if_pos a.symm, mul_comm]
  · have b : ¬G.Adj j i := fun t => a t.symm
    simp only [if_neg a,if_neg b]

def energy (G : SimpleGraph ι) [DecidableRel G.Adj] := mass (hermitianR G)

-- For a real orthogonal change of basis the absolute diagonal sum is
-- bounded by the sum of absolute values of the original diagonal.
theorem diagonal_bound (W : Matrix ι ι ℝ) (hW : star W * W = 1) (d : ι → ℝ) :
    ∑ i, |(W * diagonal d * star W) i i| ≤ ∑ j, |d j| := by
  have col (j : ι) : ∑ i, W i j * W i j = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M j j) hW
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,star_trivial,Matrix.one_apply_eq] using h
  calc
    _ ≤ ∑ i, ∑ j, (W i j * W i j) * |d j| := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, star_trivial,
        show W i j * d j * W i j = (W i j * W i j) * d j by ring,
        abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,col,one_mul]

theorem rotated_bound {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian)
    (W : Matrix ι ι ℝ) (hW : star W * W = 1) :
    ∑ i, |(W * Y * star W) i i| ≤ mass hY := by
  let V : Matrix ι ι ℝ := hY.eigenvectorUnitary
  have hV : star V * V = 1 := hY.eigenvectorUnitary.property.1
  have hWV : star (W*V) * (W*V) = 1 := by
    rw [Matrix.star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star W),hW,one_mul,hV]
  have spec : Y = V * diagonal hY.eigenvalues * star V := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hY.spectral_theorem
  have he : W * Y * star W = (W*V) * diagonal hY.eigenvalues * star (W*V) := by
    calc
      _ = W * (V * diagonal hY.eigenvalues * star V) * star W :=
        congrArg (fun A => W * A * star W) spec
      _ = _ := by simp only [Matrix.star_mul, Matrix.mul_assoc]
  rw [he]
  exact diagonal_bound _ hWV _

-- The spectral mass bound for ANY finite convex average of orthogonal
-- conjugates. Does not require that all the matrices commute.
theorem orbit_bound {κ : Type*} [Fintype κ] {X Y : Matrix ι ι ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (Q : κ → Matrix ι ι ℝ) (hQ : ∀ k, star (Q k) * Q k = 1)
    (hx : X = ∑ k, p k • (Q k * Y * star (Q k))) :
    mass hX ≤ mass hY := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  let W := fun k => star U * Q k
  have hU : U * star U = 1 := hX.eigenvectorUnitary.property.2
  have hW (k : κ) : star (W k) * W k = 1 := by
    dsimp [W]
    rw [Matrix.star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U,hU,one_mul,hQ]
  have de : diagonal hX.eigenvalues = ∑ k, p k • (W k * Y * star (W k)) := by
    calc
      _ = star U * X * U := by
        simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
          hX.star_mul_self_mul_eq_diagonal.symm
      _ = _ := by
        rw [hx, Matrix.mul_sum, Matrix.sum_mul]
        simp only [W, Matrix.star_mul,star_star,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  calc
    mass hX ≤ ∑ i, ∑ k, p k * |(W k * Y * star (W k)) i i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Matrix.diagonal_apply_eq hX.eigenvalues i,de,Matrix.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hp k)]
    _ ≤ ∑ k, p k * mass hY := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rotated_bound hY _ (hW k)) (hp k)
    _ = mass hY := by rw [← Finset.sum_mul, hs, one_mul]

theorem sign_contraction {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (D : ι → ℝ) (hs : ∀ i, D i * D i = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hxy : ∀ i j, X i j = ((1+r)/2 + (1-r)/2 * (D i * D j)) * Y i j) :
    mass hX ≤ mass hY := by
  let p : Bool → ℝ := fun b => if b then (1+r)/2 else (1-r)/2
  let Q : Bool → Matrix ι ι ℝ := fun b => if b then 1 else diagonal D
  have ds : star (diagonal D) = diagonal D := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,star_trivial]
    by_cases e : i = j
    · subst j
      rfl
    · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ (Ne.symm e)]
  apply orbit_bound hX hY p _ _ Q
  · intro b
    cases b
    · change star (diagonal D) * diagonal D = 1
      rw [ds, Matrix.diagonal_mul_diagonal, funext hs,Matrix.diagonal_one]
    · change star (1 : Matrix ι ι ℝ) * 1 = 1
      simp
  · ext i j
    rw [hxy, Fintype.sum_bool]
    simp only [p,Q,if_true,Bool.false_eq_true,if_false,star_one,one_mul,mul_one,ds,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring
  · intro b
    cases b <;> simp [p] <;> linarith
  · rw [Fintype.sum_bool]
    simp [p]
    ring

structure Cut (ι : Type*) where
  D : ι → ℝ
  signs : ∀ i, D i * D i = 1
  r : ℝ
  le : 0 ≤ r
  ge : r ≤ 1

def Cut.factor (c : Cut ι) (i j : ι) :=
  (1+c.r)/2 + (1-c.r)/2 * (c.D i * c.D j)

def mask (cs : List (Cut ι)) (i j : ι) := (cs.map fun c => c.factor i j).prod

omit [Fintype ι] [DecidableEq ι] in
theorem mask_symm (cs : List (Cut ι)) (i j : ι) : mask cs i j = mask cs j i := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.factor i j * mask cs i j = c.factor j i * mask cs j i
    rw [ih]
    unfold Cut.factor
    rw [mul_comm (c.D i)]

-- A cut contributes r exactly on the edges crossing its two sign classes.
theorem contracts {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (cs : List (Cut ι)) (eq : ∀ i j, X i j = mask cs i j * Y i j) :
    mass hX ≤ mass hY := by
  induction cs generalizing X with
  | nil =>
    have he : X = Y := by
      ext i j
      simpa only [mask, List.map_nil, List.prod_nil, one_mul] using eq i j
    subst X
    exact le_rfl
  | cons c cs ih =>
    let Z : Matrix ι ι ℝ := Matrix.of fun i j => mask cs i j * Y i j
    have hz : Z.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      have h : Y j i = Y i j := by
        have h' := congrArg (fun M : Matrix ι ι ℝ => M i j) hY
        simpa using h'
      simp only [Z, Matrix.of_apply, star_trivial,mask_symm cs j i,h]
    refine (sign_contraction hX hz c.D c.signs c.r c.le c.ge ?_).trans (ih hz (fun _ _ => rfl))
    intro i j
    rw [eq]
    change (c.factor i j * mask cs i j) * Y i j = c.factor i j * (mask cs i j * Y i j)
    exact mul_assoc _ _ _

#print axioms contracts
#print axioms sign_contraction
#print axioms orbit_bound
end Randic
