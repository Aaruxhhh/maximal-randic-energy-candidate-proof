import RandicModel
import RandicValues
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
  (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

local notation "V" => site H l a
variable [DecidableEq J]
open Pendant
set_option maxHeartbeats 800000 in
theorem graph_eq (hd : ∀ i, 0 < (V i).d) :
    S H l a = (√2:ℝ) • matrixR (ornament H l a) := by
  have adj (i j) : (ornament H l a).Adj i j = edges H l a i j := rfl
  have deg (i : C) : ((ornament H l a).degree (.inl (.inl i)):ℝ) = (V i).d := by
    rw [degree_c]
    simp [site,Site.d]
  have hk (i : C) : √((V i).d) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  have s (i : C) : 0 ≤ (V i).d := (hd i).le
  ext ((i|i)|i|i) ((j|j)|j|j) <;>
    simp [S,spider,armed,wide,tall,joined,K,Y,Z,incidence,pairs,Matrix.one_apply,
      matrixR,degree_j,degree_l,degree_e,deg,adj,edges,Real.sqrt_mul (s _)]
  all_goals split_ifs <;> try simp_all only [mul_zero,one_mul,zero_mul]
  all_goals first | contradiction | (field_simp [hk] <;> ring)

variable [DecidableEq L]
theorem val_S (hd : ∀ i, 0 < (V i).d) :
    Value (integr (S H l a)) (√2 * energy (ornament H l a)) := by
  rw [graph_eq H l a hd]
  exact val_scale (hermitianR _) _ (by positivity)
end Randic.Global



