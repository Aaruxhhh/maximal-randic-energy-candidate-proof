import RandicRooting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
open SimpleGraph Finset
noncomputable section
namespace Randic.Global
variable {C : Type} [Fintype C] (G : SimpleGraph C) [Fintype G.edgeSet]

theorem orient (acyclic : G.IsAcyclic) :
    ∃ (r : C → ℕ) (p : C → C) (kids : Finset C),
    G.edgeFinset.card ≤ kids.card ∧
      ∀ i ∈ kids, G.Adj i (p i) ∧ r (p i) < r i := by
  classical
  let r := fun i => distance G i (rep G i)
  let kids := univ.filter fun i => i ≠ rep G i
  have par (i : C) : ∃ k, i ∈ kids → G.Adj i k ∧ r k < r i := by
    by_cases hi : i ∈ kids
    · obtain ⟨k,t,u⟩ := step G (rep_reach G i) (mem_filter.mp hi).2
      refine ⟨k,fun _ => ⟨t,?_⟩⟩
      unfold r
      rwa [← rep_same G t]
    exact ⟨i,fun hi' => (hi hi').elim⟩
  choose p hp using par
  refine ⟨r,p,kids,?_,hp⟩
  let f := fun i => s(i,p i)
  apply le_trans _ (card_image_le (f:=f) (s:=kids))
  apply card_le_card
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro he
    have adj : G.Adj u v := mem_edgeFinset.mp he
    have bridge := (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp acyclic adj)).2
    by_contra miss
    let B := G \ fromEdgeSet {s(u,v)}
    have path (n : ℕ) (i : C) (hi : r i ≤ n) : B.Reachable i (rep G i) := by
      induction n generalizing i with
      | zero =>
        by_cases hi' : i = rep G i
        · rw [← hi']
        have t := hp i (mem_filter.mpr ⟨mem_univ _,hi'⟩)
        omega
      | succ n ih =>
        by_cases hi' : i = rep G i
        · rw [← hi']
        have hk : i ∈ kids := mem_filter.mpr ⟨mem_univ _,hi'⟩
        obtain ⟨a,b⟩ := hp i hk
        have t : B.Adj i (p i) := by
          refine ⟨a,fun h => miss (mem_image.mpr ⟨i,hk,?_⟩)⟩
          exact ((fromEdgeSet_adj _).mp h).1
        rw [rep_same G a]
        exact t.reachable.trans (ih _ (by omega))
    have a := path _ u le_rfl
    rw [rep_same G adj] at a
    exact bridge (a.trans (path _ v le_rfl).symm)
#print axioms orient
end Randic.Global

