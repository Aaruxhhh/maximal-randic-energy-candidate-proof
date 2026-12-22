import RandicCosts
open Real
open scoped Classical
noncomputable section
namespace Randic

theorem duo_bound (d p q : ℕ) (r s : ℝ)
    (hr : 0 < r) (hrd : r^2 ≤ d) (hs : 0 ≤ s)
    (hsv : s^2 ≤ 1/(((p+1)*(q+1):ℕ):ℝ))
    (h : (2+2/r)^2 < 2*(4+4*s-2*((p+q:ℕ):ℝ)/(((p+1)*(q+1):ℕ):ℝ))) :
    2+2/√(d:ℝ) < √2 * duoTerm p q := by
  have v := (Real.le_sqrt hr.le (by positivity)).mpr hrd
  have w := (Real.le_sqrt hs (by positivity)).mpr hsv
  apply lt_of_le_of_lt (add_le_add_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hr v) _)
  unfold duoTerm lastTerm
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have ge (x : ℝ) : x ≤ √x ^ 2 := by
    rcases le_total 0 x with hx|hx
    · exact (Real.sq_sqrt hx).symm.le
    exact hx.trans (sq_nonneg _)
  linarith [ge (4+4*√(1/(((p+1)*(q+1):ℕ):ℝ))-2*((p+q:ℕ):ℝ)/(((p+1)*(q+1):ℕ):ℝ))]

theorem small_duo (d : ℕ) (lo : 3 ≤ d) (hi : d ≤ 5) :
    ∃ p q : ℕ, p+q+1 = d ∧ 2+2/√(d:ℝ) < √2 * duoTerm p q := by
  rcases (by omega : d=3 ∨ d=4 ∨ d=5) with rfl|rfl|rfl
  · refine ⟨1,1,rfl,duo_bound _ _ _ (1732/1000) (1/2) ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num
  · refine ⟨1,2,rfl,duo_bound _ _ _ 2 (4/10) ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num
  · refine ⟨2,2,rfl,duo_bound _ _ _ (22/10) (1/3) ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tiny_resolve (d : ℕ) (hn : Fintype.card V = 2*d) (lo : 3 ≤ d) (hi : d ≤ 5)
    (hb : 4-2*√2-2/√(d:ℝ) ≤ deficit G) : Resolved G := by
  obtain ⟨u,v,e,h⟩ := small_duo d lo hi
  have en := congrArg (fun x : ℝ => √2 * x) (double_energy u v)
  have hc : √2 * cArm = 1 := by rw [cArm_eq,mul_inv_cancel₀ (by positivity)]
  have he : Fintype.card V = 2*u+2*v+2 := by omega
  dsimp only at en
  rw [← he,mul_sub,mul_left_comm _ (Fintype.card V:ℝ),hc,mul_one,mul_sub,
    mul_left_comm _ (6:ℝ),hc,mul_one] at en
  have lt : energy G < energy (doubleSun u v) := by
    apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg 2)
    unfold deficit at hb
    linarith
  constructor
  · intro p hp; omega
  intro p q hq b c
  have a := lt.trans_le (double_best (by omega : u+v=p+q) b c).1
  exact ⟨a.le,fun h => (a.ne h).elim⟩
#print axioms tiny_resolve
end Randic

