import RandicGraphDeficit
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Randic.Pendant.Marking
variable {T : Type} [Fintype T] [DecidableEq T] {G : SimpleGraph T} [DecidableRel G.Adj]

omit [DecidableEq T] in
theorem min_core (hc : G.Connected) (hn : 3 < Fintype.card T) (i : Center G) :
    2 ≤ G.degree i.val := by
  obtain ⟨z,hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card T) i.val
  obtain ⟨y,hy⟩ := neighbor hc hz.symm
  have hy' := (G.mem_neighborFinset _ _).mpr hy
  rw [← card_neighborFinset_eq_degree]
  by_contra! h
  have he := card_pos.mpr ⟨_,hy'⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (by omega : (G.neighborFinset i.val).card = 1)
  apply i.property.1
  refine ⟨w,?_,?_⟩
  · rw [← mem_neighborFinset,hw]; simp
  intro t ht
  simpa [hw] using (G.mem_neighborFinset _ _).mpr ht

omit [DecidableEq T] in
theorem min_leaf (hc : G.Connected) (hn : 3 < Fintype.card T) (i : Center G)
    (j : T) (hj : EndAt G j i.val) :
    3 ≤ G.degree i.val := by
  have h := min_core hc hn i
  by_contra! t
  have e : (G.neighborFinset i.val).card = 2 := by rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨y,z,ne,eq⟩ := card_eq_two.mp e
  have mem (w : T) : G.Adj i.val w ↔ w = y ∨ w = z := by
    rw [← mem_neighborFinset,eq]; simp
  apply i.property.2
  rcases (mem j).mp hj.1.symm with rfl|rfl
  · exact ⟨j,z,hj,ne,hj.1.symm,(mem z).mpr (Or.inr rfl),fun w a => (mem w).mp a⟩
  exact ⟨j,y,hj,ne.symm,hj.1.symm,(mem y).mpr (Or.inl rfl),fun w a => ((mem w).mp a).symm⟩

variable (m : Marking G)
theorem center_degree (i : Center G) :
    G.degree i.val = (base G).degree i + copies m.leaf i + copies m.hub i := by
  let v : Pieces (Center G) (Direct G) (Elbow G) := .inl (.inl i)
  have e : (ornament (base G) m.leaf m.hub).degree v = G.degree (m.iso v) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree,← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (m.iso.toEquiv.subtypeEquiv (fun _ => m.iso.map_rel_iff.symm))
  exact e.symm.trans (Global.degree_c _ _ _ _)

theorem valid (hc : G.Connected) (hn : 3 < Fintype.card T) (i : Center G) :
    2 ≤ (base G).degree i + copies m.leaf i + copies m.hub i ∧
    (0 < copies m.leaf i → 3 ≤ (base G).degree i + copies m.leaf i + copies m.hub i) := by
  rw [← m.center_degree]
  refine ⟨min_core hc hn i,fun h => ?_⟩
  obtain ⟨j,t⟩ := card_pos.mp h
  have he : m.leaf j = i := (mem_filter.mp t).2
  subst i
  exact min_leaf hc hn _ _ (m.leaf_ok j)
end Randic.Pendant.Marking

