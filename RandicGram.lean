import RandicSpectral
import RandicBounds

open Matrix Finset
noncomputable section
namespace Randic.Gram
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rot (W : Matrix ι ι ℝ) (A : ι → ι → ℝ) (i : ι) :=
  ∑ j, ∑ k, W i j * A j k * W i k

theorem norm_sq (W : Matrix ι ι ℝ) (hw : star W * W = 1) (v : ι → ℝ) :
    ∑ i, (∑ j, W i j * v j)^2 = ∑ j, v j ^ 2 := by
  have h (j k : ι) : ∑ i, W i j * W i k = if j = k then (1:ℝ) else 0 := by
    have e := congrArg (fun M : Matrix ι ι ℝ => M j k) hw
    simpa [Matrix.mul_apply, Matrix.one_apply] using e
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp_rw [show ∀ i k, W i k * v k * (W i j * v j) =
    W i j * W i k * (v j * v k) from fun i k => by ring, ← Finset.sum_mul, h]
  simp

theorem residual (W : Matrix ι ι ℝ) (hw : star W * W = 1)
    (A : ι → ι → ℝ) (e : ℝ) (ha : ∀ j k, |A j k| ≤ e) :
    ∑ i, |rot W A i| ≤ (Fintype.card ι : ℝ)^2 * e := by
  have col (j : ι) : ∑ i, W i j ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M j j) hw
    simpa [Matrix.mul_apply,sq] using h
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, (W i j ^ 2 + W i k ^ 2) / 2 * e := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun k _ => ?_
      rw [mul_right_comm,abs_mul,abs_mul]
      apply mul_le_mul _ (ha j k) (abs_nonneg _) (by positivity)
      nlinarith [sq_nonneg (|W i j| - |W i k|), sq_abs (W i j), sq_abs (W i k)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [show ∀ j, (∑ i, ∑ k, (W i j ^ 2 + W i k ^ 2) / 2 * e) =
        ∑ _k : ι, e from fun j => by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_mul, ← sum_div, sum_add_distrib, col, col]
          ring]
      simp [sq,mul_assoc]

theorem signed_rank (W : Matrix ι ι ℝ) (hw : star W * W = 1) (v : ι → ℝ)
    (s : ℝ) (hs : |s| = 1) :
    ∑ i, |rot W (fun j k => s * v j * v k) i| = ∑ j, v j ^ 2 := by
  rw [← norm_sq W hw v]
  refine sum_congr rfl fun i _ => ?_
  have h : rot W (fun j k => s * v j * v k) i = s * (∑ j, W i j * v j)^2 := by
    simp only [rot,sq,sum_mul,mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [h, abs_mul,hs,one_mul,abs_of_nonneg (sq_nonneg _)]




def fit (cols : List (ℝ × (ι → ℝ))) (j k : ι) :=
  (cols.map fun z => z.1 * z.2 j * z.2 k).sum
def cost (cols : List (ℝ × (ι → ℝ))) :=
  (cols.map fun z => ∑ j, z.2 j ^ 2).sum

omit [DecidableEq ι] in
theorem rot_add (W : Matrix ι ι ℝ) (A B : ι → ι → ℝ) :
    ∑ i, |rot W (fun j k => A j k + B j k) i| ≤
    (∑ i, |rot W A i|) + ∑ i, |rot W B i| := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [rot,mul_add,add_mul,sum_add_distrib]
  exact abs_add_le _ _

theorem fit_bound (W : Matrix ι ι ℝ) (hw : star W * W = 1)
    (cols : List (ℝ × (ι → ℝ))) (hs : ∀ z ∈ cols, |z.1| = 1) :
    ∑ i, |rot W (fit cols) i| ≤ cost cols := by
  induction cols with
  | nil => simp [rot,fit,cost]
  | cons z zs ih =>
    rw [List.forall_mem_cons] at hs
    change ∑ i, |rot W (fit (z :: zs)) i| ≤ cost (z :: zs)
    rw [show fit (z::zs) = fun j k => z.1 * z.2 j * z.2 k + fit zs j k by
      funext j k; simp [fit]]
    refine (rot_add _ _ _).trans ?_
    rw [signed_rank W hw z.2 z.1 hs.1]
    simpa [cost] using add_le_add_right (ih hs.2) (∑ j, z.2 j ^ 2)

theorem approx_mass {A : Matrix ι ι ℝ} (h : A.IsHermitian)
    (cols : List (ℝ × (ι → ℝ))) (hs : ∀ z ∈ cols, |z.1| = 1)
    (d e : ℝ) (hd : 0 < d) (ha : ∀ j k, |d * A j k - fit cols j k| ≤ e) :
    d * mass h ≤ cost cols + (Fintype.card ι : ℝ)^2 * e := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let W := star U
  have hw : star W * W = 1 := by
    unfold W
    rw [star_star]
    exact h.eigenvectorUnitary.property.2
  have de : W * A * star W = diagonal h.eigenvalues := by
    unfold W
    rw [star_star]
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h.star_mul_self_mul_eq_diagonal
  have hi (i : ι) : rot W (fun j k => d * A j k) i = d * h.eigenvalues i := by
    rw [← diagonal_apply_eq h.eigenvalues i, ← de]
    simp only [rot, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,star_trivial,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  let R := fun j k => d * A j k - fit cols j k
  have hb := (rot_add W (fit cols) R).trans
    (add_le_add (fit_bound W hw cols hs) (residual W hw R e ha))
  simp only [R,add_sub_cancel,hi,abs_mul,abs_of_pos hd,← mul_sum] at hb
  exact hb
#print axioms approx_mass
end Randic.Gram

