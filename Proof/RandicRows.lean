import RandicSite
import RandicNormalize
import RandicSunDegrees
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
  (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

def site (i : C) : Site := ⟨H.degree i, copies a i, copies l i⟩
local notation "V" => site H l a
def rows (x : ℝ) : Matrix C C ℂ := Matrix.of fun i j =>
  if i = j then ↑((V i).r x) else if H.Adj i j then z x * ↑(√2:ℝ) else 0

theorem gram_diag (x : ℝ) (i : C) :
    (rows H l a x * (rows H l a x)ᴴ) i i = ↑((V i).q x) := by
  have term (j : C) :
      (rows H l a x) i j * (rows H l a x)ᴴ j i =
      (if i = j then (↑((V i).r x):ℂ)^2 else 0) +
      (if H.Adj i j then 1 else 0) * (2*(x:ℂ)^2) := by
    by_cases e : i = j
    · subst j; simp [rows,Complex.star_def,sq]
    by_cases b : H.Adj i j
    · have hs : (↑(√2:ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      simp [rows,e,b,Complex.star_def,z]
      linear_combination -(Complex.I^2)*(x:ℂ)^2*hs - 2*(x:ℂ)^2 * Complex.I_sq
    simp [rows,e,b]
  rw [Matrix.mul_apply]
  simp only [term,Finset.sum_add_distrib,← Finset.sum_mul]
  have ed : (∑ j, if H.Adj i j then (1:ℂ) else 0) = ↑(H.degree i) := by
    rw [count_adj];push_cast;rfl
  rw [ed]
  simp [Site.q,site]

theorem gram_pair (x : ℝ) (i j : C) (e : i ≠ j)
    (hc : ∃ k, H.Adj i k ∧ H.Adj j k) :
    (2*x^2)^2 ≤ Complex.normSq ((rows H l a x * (rows H l a x)ᴴ) i j) := by
  obtain ⟨k,hk,tk⟩ := hc
  let A := rows H l a x
  let g := fun r => (A i r * Aᴴ r j).re
  have eq (r : C) (hi : H.Adj i r) (hj : H.Adj j r) : g r = 2*x^2 := by
    simp [g,A,rows,hi.ne,hj.ne,hi,hj,Complex.star_def,z]
    nlinarith [congrArg (fun y : ℝ => x^2*y) (Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]
  have ge (r : C) : 0 ≤ g r := by
    by_cases u : H.Adj i r
    · by_cases w : H.Adj j r
      · rw [eq r u w]; positivity
      simp [g,A,rows,u.ne,u,w,Complex.star_def,z]
      split <;> simp
    by_cases v : i = r
    · subst r
      simp [g,A,rows,e.symm,Complex.star_def,z]
      split <;> simp
    simp [g,A,rows,u,v]
  have low : 2*x^2 ≤ ((A * Aᴴ) i j).re := by
    rw [Matrix.mul_apply,Complex.re_sum,← eq k hk tk]
    exact single_le_sum (fun r _ => ge r) (mem_univ k)
  apply le_trans (sq_le_sq₀ (by positivity) ((show 0 ≤ 2*x^2 by positivity).trans low) |>.mpr low)
  rw [Complex.normSq_apply,sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)
def wgt (p : C → C) (i : C) := (V i).factor * (V (p i)).factor
def admissible (p : C → C) (kids : Finset C) : Prop := ∀ i ∈ kids,
    (V i).Light ∧ (V (p i)).Light ∧ ∃ k, H.Adj i k ∧ H.Adj (p i) k

theorem rows_bound [LinearOrder C] (hd : ∀ i, 0 < (V i).d)
    (p : C → C) (kids : Finset C) (ord : ∀ i ∈ kids, p i < i)
    (ok : admissible H l a p kids) (x : ℝ) (h : (rows H l a x).det ≠ 0) :
    log (Complex.normSq (rows H l a x).det) +
    ∑ i ∈ kids, x^2 * gain (wgt H l a p i) x ≤ ∑ i, log ((V i).q x) := by
  refine le_trans (add_le_add_left (sum_le_sum ?_) _) (normal_forest _ h
    (fun i => (V i).q x) (fun i => (V i).qp (hd i) x) (gram_diag H l a x) p kids ord)
  intro i hi
  obtain ⟨e,t,u⟩ := ok i hi
  have ep := gram_pair H l a x i (p i) (ord i hi).ne' u
  have hq := (V i).edge_q (V (p i)) x e t
  have q1 := (V i).qp (hd i) x
  have q2 := (V (p i)).qp (hd (p i)) x
  let y := wgt H l a p i
  have hy : 0 < y := mul_pos (V i).fp (V (p i)).fp
  change y * _ ≤ 16*(y^2+x^2)^2 at hq
  refine le_trans ?_ (div_le_div_of_nonneg_right ep (mul_pos q1 q2).le)
  change x^2 * (y*x^2/(4*(y^2+x^2)^2)) ≤ _
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination x^4*hq
#print axioms rows_bound
end Randic.Global

