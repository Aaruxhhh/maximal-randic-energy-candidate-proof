import RandicMany
import RandicOne
import RandicSmall
import RandicChain

open SimpleGraph
open scoped Classical
namespace Randic
open Pendant

theorem resolve_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) : Resolved G := by
  by_cases hn : Fintype.card V ≤ 3
  · exact resolve_small hc hn
  have ht := Nat.lt_of_not_ge hn
  rcases chain_or_core hc ht with solved | ⟨nc,hc'⟩
  · exact solved
  obtain ⟨m⟩ := mark hc ht nc
  have hv : Valid (base G) m.leaf m.hub := m.valid hc ht
  have n : 3 < Fintype.card (Pieces (Center G) (Direct G) (Elbow G)) := by
    exact ht.trans_eq (Fintype.card_congr m.iso.toEquiv).symm
  have hp : 0 < Fintype.card (Center G) := Fintype.card_pos_iff.mpr hc'.nonempty
  apply resolve_iso m.iso.symm
  by_cases hs : Fintype.card (Center G) = 1
  · exact Pendant.one (base G) m.leaf m.hub hs n hv
  have h2 : 2 ≤ Fintype.card (Center G) := by omega
  exact many (base G) m.leaf m.hub hc' h2 n hv

/-- Gutman's maximal Randić energy conjecture, including equality and the triangle exception. -/
theorem maximal_randic : MaximalRandic := by
  apply target_iff.mpr
  intro V _ _ G _ hc
  exact resolve_connected G hc

#print MaximalRandic
#check maximal_randic
#print axioms maximal_randic
end Randic

