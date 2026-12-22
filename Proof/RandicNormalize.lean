import RandicForest
open Matrix Finset Real
noncomputable section
namespace Randic.Global
variable {C : Type} [Fintype C] [DecidableEq C]

def normalized (A : Matrix C C ℂ) (q : C → ℝ) :=
  diagonal (fun i => ((Real.sqrt (q i) : ℂ))⁻¹) * A

theorem gram_normalized (A : Matrix C C ℂ) (q : C → ℝ) (i j : C) :
    (normalized A q * (normalized A q)ᴴ) i j =
    (A * Aᴴ) i j / (↑(Real.sqrt (q i)) * ↑(Real.sqrt (q j))) := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_div]
  apply sum_congr rfl
  intro k _
  simp [normalized,conjTranspose_apply,diagonal_mul,div_eq_mul_inv,Complex.star_def]
  ring

theorem normal_forest [LinearOrder C] (A : Matrix C C ℂ) (hA : A.det ≠ 0)
    (q : C → ℝ) (hq : ∀ i, 0 < q i) (diag : ∀ i, (A*Aᴴ) i i = ↑(q i))
    (p : C → C) (kids : Finset C) (ord : ∀ i ∈ kids, p i < i) :
    log (Complex.normSq A.det) +
      (∑ i ∈ kids, Complex.normSq ((A*Aᴴ) i (p i)) / (q i * q (p i))) ≤
      ∑ i, log (q i) := by
  let B := normalized A q
  have hp (i : C) : (Real.sqrt (q i):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hq i)).ne'
  have hb : B.det ≠ 0 := by
    rw [show B = normalized A q by rfl,normalized,det_mul,det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (hp i))) hA
  have unit (i : C) : (B*Bᴴ) i i = 1 := by
    rw [show B = normalized A q by rfl,gram_normalized,diag,
        ← Complex.ofReal_mul,Real.mul_self_sqrt (hq i).le,div_self (Complex.ofReal_ne_zero.mpr (hq i).ne')]
  let c := fun i => if i ∈ kids then (B*Bᴴ) i (p i) else 0
  have b := forest_log_gain B hb unit p c (by
    intro i
    by_cases hi : i ∈ kids
    · exact Or.inr ⟨ord i hi,if_pos hi⟩
    exact Or.inl (if_neg hi))
  have e : ∑ i, Complex.normSq (c i) =
      ∑ i ∈ kids, Complex.normSq ((A*Aᴴ) i (p i)) / (q i * q (p i)) := by
    rw [← sum_subset (subset_univ kids) (f := fun i => Complex.normSq (c i))
      (fun i _ h => by simp [c,h])]
    apply sum_congr rfl
    intro i hi
    simp only [c,if_pos hi,B,gram_normalized,map_div₀,map_mul,Complex.normSq_ofReal,
      Real.mul_self_sqrt (hq i).le,Real.mul_self_sqrt (hq (p i)).le]
  have ds : Complex.normSq B.det = (∏ i, q i)⁻¹ * Complex.normSq A.det := by
    rw [show B = normalized A q by rfl,normalized,det_mul,det_diagonal,map_mul,map_prod,
      ← prod_inv_distrib]
    congr 1
    exact prod_congr rfl (fun i _ => by
      rw [map_inv₀,Complex.normSq_ofReal,Real.mul_self_sqrt (hq i).le])
  have hprod := prod_pos (s := univ) (fun i _ => hq i)
  rw [e,ds,Real.log_mul (inv_pos.mpr hprod).ne' (mt Complex.normSq_eq_zero.mp hA),
    Real.log_inv,Real.log_prod _ _ (fun i _ => (hq i).ne')] at b
  linarith
#print axioms normal_forest
end Randic.Global


