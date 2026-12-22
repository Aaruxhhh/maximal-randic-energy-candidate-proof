import RandicGlobalDeficit
import RandicOrient
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
  (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

open Pendant
local notation "V" => site H l a
variable [DecidableEq J] [DecidableEq L]

def lightEdges (F : SimpleGraph C) : Prop :=
  ∀ i j, F.Adj i j → (V i).Light ∧ (V j).Light ∧ ∃ k, H.Adj i k ∧ H.Adj j k

theorem equation_three (hd : ∀ i, 0 < (V i).d) (F : SimpleGraph C) [Fintype F.edgeSet]
    (acyclic : F.IsAcyclic) (edges : lightEdges H l a F) :
    (∑ i, (V i).gamma) + (F.edgeFinset.card:ℝ) / 16 ≤
      Fintype.card (Pieces C L J) - √2 * energy (ornament H l a) := by
  obtain ⟨r,p,kids,size,h⟩ := orient F acyclic
  obtain ⟨o,t⟩ := order_rank r
  letI : LinearOrder C := o
  have ord : ∀ i ∈ kids, p i < i := fun i hi => t _ _ (h i hi).2
  have ok : admissible H l a p kids := fun i hi => edges _ _ (h i hi).1
  refine le_trans ?_ (global_deficit H l a hd p kids ord ok)
  exact add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by norm_num)) _

omit [DecidableEq J] [DecidableEq L] in
theorem pos_of_connected (hc : H.Connected) (hn : 2 ≤ Fintype.card C) (i : C) :
    0 < (V i).d := by
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  obtain ⟨v,hv⟩ := Pendant.neighbor hc hj.symm
  have hk : 0 < H.degree i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨v,(H.mem_neighborFinset i v).mpr hv⟩
  simp only [site,Site.d]
  positivity

theorem connected_deficit {T : Type} [Fintype T] [DecidableEq T]
    (G : SimpleGraph T) [DecidableRel G.Adj] (e : ornament H l a ≃g G)
    (hc : H.Connected) (hn : 2 ≤ Fintype.card C)
    (F : SimpleGraph C) [Fintype F.edgeSet] (acyclic : F.IsAcyclic)
    (edges : lightEdges H l a F) :
    (∑ i, (V i).gamma) + (F.edgeFinset.card:ℝ) / 16 ≤
      Fintype.card T - √2 * energy G := by
  rw [← energy_equiv _ _ e,← Fintype.card_congr e.toEquiv]
  exact equation_three H l a (pos_of_connected H l a hc hn) F acyclic edges
#print axioms equation_three
#print axioms connected_deficit
end Randic.Global
