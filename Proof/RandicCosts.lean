import RandicSparse
import RandicResolved
namespace Randic
open SimpleGraph Finset
noncomputable section
open scoped Classical

def score : Nat → Nat → Nat → Nat
  | 0,_,0 => 0
  | 0,_,1 => 0
  | 1,1,0 => 40
  | 1,_m+2,0 => 900
  | 1,1,1 => 1100
  | 1,2,1 => 2500
  | 2,0,0 => 0
  | 2,_m+1,0 => 1300
  | 2,0,1 => 2200
  | _k+3,_,0 => 1715
  | _,_,_ => 3432

def charge (k m u : Nat) : ℝ :=
  if 3 ≤ k ∧ u = 0 then delta else (score k m u : ℝ)/10000

theorem score_spec (k m u : Nat) :
    (score k m u : ℝ)/10000 ≤ charge k m u ∧
    (3 ≤ k → 40 < score k m u ∧ delta ≤ charge k m u) ∧
    (40 < score k m u → (9:ℝ)/100 ≤ charge k m u) := by
  have lo := delta_lower
  have hi := delta_small
  by_cases h : 3 ≤ k ∧ u = 0
  · obtain ⟨hk,rfl⟩ := h
    obtain ⟨j,rfl⟩ : ∃ j, k = j + 3 := ⟨k-3,by omega⟩
    norm_num [score,charge,show 3 ≤ j + 3 by omega]
    constructor <;> linarith
  rw [charge,if_neg h]
  unfold score
  split <;> norm_num <;> first | omega | (intro h3; linarith)

set_option maxHeartbeats 1500000 in
theorem score_option {k m u : Nat} (hk : 1 ≤ k) (hd : k ≤ 3) (h : score k m u < 3432) :
    ∃ c : Cell, (c,score k m u) ∈ options k ∧
      c.lo ≤ m ∧ (∀ b, c.hi = some b → m ≤ b) ∧ c.u = u := by
  rcases k with _|(_|(_|(_|k))) <;> try omega
  all_goals rcases m with _|(_|(_|m)) <;> rcases u with _|(_|u) <;> try (norm_num [score] at h)
  all_goals try (change 3432 < 3432 at h; omega)
  all_goals first
  | refine ⟨⟨1,some 1,0⟩,?_⟩; simp [options,score]; done
  | refine ⟨⟨2,none,0⟩,?_⟩; simp [options,score]; done
  | refine ⟨⟨1,some 1,1⟩,?_⟩; simp [options,score]; done
  | refine ⟨⟨2,some 2,1⟩,?_⟩; simp [options,score]; done
  | refine ⟨⟨0,some 0,0⟩,?_⟩; simp [options,score]; done
  | refine ⟨⟨1,none,0⟩,?_⟩; simp [options,score]; done
  | refine ⟨⟨0,some 0,1⟩,?_⟩; simp [options,score]; done
  | refine ⟨⟨0,none,0⟩,?_⟩; simp [options,score]


variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def deficit := (Fintype.card V:ℝ) - Real.sqrt 2 * energy G

theorem competitive (hn : 3 < Fintype.card V) (h : ¬ Resolved G) :
    deficit G < 2*delta ∧ (Fintype.card V % 2 = 1 → deficit G ≤ delta) := by
  have hc : Real.sqrt 2 * cArm = 1 := by rw [cArm_eq,mul_inv_cancel₀ (by positivity)]
  have hs : 0 < Real.sqrt 2 := by positivity
  have hd : 0 < delta := by linarith [delta_lower]
  have cmp : Gram.offset (Fintype.card V) ≤ energy G - Fintype.card V * cArm := by
    by_contra! bad
    apply h
    constructor
    · intro p hp
      rw [hp,← sun_energy (by omega : 0 < p)] at bad
      have lt : energy G < energy (sun p) := by linarith
      exact ⟨lt.le,fun e => (lt.ne e).elim⟩
    · intro p q hp a b
      rw [hp,← balanced_energy a b] at bad
      have lt : energy G < energy (doubleSun p q) := by linarith
      exact ⟨lt.le,fun e => (lt.ne e).elim⟩
  have hmul := mul_le_mul_of_nonneg_left cmp hs.le
  rw [mul_sub,mul_left_comm _ (Fintype.card V:ℝ),hc,mul_one] at hmul
  unfold Gram.offset at hmul
  unfold deficit delta
  by_cases ho : Fintype.card V % 2 = 1
  · rw [if_pos ho] at hmul
    unfold cArm at hc
    unfold delta at hd
    constructor
    · linarith
    · intro _;linarith
  · rw [if_neg ho] at hmul
    unfold cArm at hc
    have ht := mul_lt_mul_of_pos_left (Gram.tail_gt (Fintype.card V)) hs
    exact ⟨by linarith,fun h => (ho h).elim⟩
end
end Randic




