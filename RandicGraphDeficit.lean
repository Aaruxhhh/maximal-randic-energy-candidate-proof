import RandicEquationThree
open Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
open Pendant

variable {T : Type} [Fintype T] [DecidableEq T] (G : SimpleGraph T) [DecidableRel G.Adj]

theorem marked_deficit (hc : G.Connected) (hn : 3 < Fintype.card T) (nc : NoChain G)
    (hs : 2 ≤ Fintype.card (Center G)) (m : Marking G)
    (F : SimpleGraph (Center G))
    (acyclic : F.IsAcyclic) (edges : lightEdges (base G) m.leaf m.hub F) :
    (∑ i, (site (base G) m.leaf m.hub i).gamma) + (F.edgeFinset.card:ℝ)/16 ≤
      Fintype.card T - √2 * energy G := by
  exact connected_deficit (base G) m.leaf m.hub G m.iso (base_connected hc hn nc) hs F acyclic edges

theorem graph_deficit (hc : G.Connected) (hn : 3 < Fintype.card T) (nc : NoChain G)
    (hs : 2 ≤ Fintype.card (Center G)) :
    ∃ m : Marking G, ∀ (F : SimpleGraph (Center G)),
      F.IsAcyclic → lightEdges (base G) m.leaf m.hub F →
      (∑ i, (site (base G) m.leaf m.hub i).gamma) + (F.edgeFinset.card:ℝ)/16 ≤
      Fintype.card T - √2 * energy G := by
  obtain ⟨m⟩ := mark hc hn nc
  exact ⟨m,fun F => marked_deficit G hc hn nc hs m F⟩

#print axioms graph_deficit
#print axioms marked_deficit
#print axioms equation_three
#print axioms spanning_deficit
end Randic.Global

