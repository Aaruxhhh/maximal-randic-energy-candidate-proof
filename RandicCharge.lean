import RandicLeaf
import RandicBare
namespace Randic.Global.Site
open Real
noncomputable section

theorem u1 (k m : ℕ) (hk : 1 ≤ k) (hd : 3 ≤ k+1+m) (hi : k+1+m ≤ 8) :
    charge k m 1 ≤ (Site.mk k m 1).gamma := by
  let v := Site.mk k m 1
  let n := k+1+m
  have dn : (n:ℝ) = v.d := by simp [v,n,d]
  have bn : 2/(n:ℝ) = v.b := by rw [dn];simp [v,b]
  have mn : n-1-k = m := by unfold n;omega
  have e : 1 + (↑(n-1-k):ℝ) / n + 2 / n + 2 * √v.b = 1 + v.t + v.b + 2*√v.b := by
    rw [mn,bn,dn];rfl
  have h := RandicAnalytic.direct_leaf_u1_pair n k hd hi hk (by unfold n; omega)
    (Real.sqrt_nonneg v.b) ((Real.mul_self_sqrt v.bn).trans bn.symm)
    (Real.sqrt_nonneg (1+v.t+v.b+2*√v.b))
    ((Real.mul_self_sqrt (by have := v.bn;have := v.tn;positivity)).trans e.symm)
  rw [mn,dn] at h
  refine le_trans ?_ (v.first (by simp [v]))
  change _ ≤ 3+↑(1:ℕ) - 2*radius v.b v.t - (k:ℝ)/(2*v.d^2*√v.b)
  rw [Nat.cast_one,show (3:ℝ)+1=4 by norm_num]
  refine le_trans ?_ (le_of_lt h)
  rw [charge,if_neg (by omega)]
  clear h e mn bn dn
  rcases k with _|(_|(_|k)) <;> rcases m with _|(_|(_|m)) <;>
    first | omega | norm_num [score]
  all_goals rw [if_neg (by omega)]
  · change (↑(3432:ℕ):ℝ)/10000 ≤ _
    norm_num

theorem charge_bound (k m u : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ k+u+m)
    (hu : 0 < u → 3 ≤ k+u+m) : charge k m u ≤ (Site.mk k m u).gamma := by
  by_cases a : u = 0
  · subst u;exact bare_bound k m hk hd
  have up : 0 < u := by omega
  have small : charge k m u ≤ (3432:ℝ)/10000 := by
    rw [charge,if_neg (by omega)]
    unfold score
    split <;> norm_num
  by_cases z : u = 1 ∧ k+u+m ≤ 8
  · obtain ⟨rfl,h⟩ := z
    exact u1 k m hk (hu up) h
  refine small.trans (le_of_lt (large _ up ?_ ?_))
  · intro _
    simp only [d]
    exact_mod_cast hu up
  · intro h
    change u = 1 at h
    simp only [d]
    exact_mod_cast (by omega : 9 ≤ k+u+m)

theorem light_spec {k m u : ℕ} (hk : 1 ≤ k) (h : score k m u ≤ 40) :
    (Site.mk k m u).Light := by
  unfold score at h
  split at h <;> first | omega | simp [Light]
#print axioms charge_bound
end
end Randic.Global.Site



