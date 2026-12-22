import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

namespace Randic
open SimpleGraph Finset
variable {V : Type*}

def common (H : SimpleGraph V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ k, H.Adj i k ∧ H.Adj j k
  symm := by
    rintro i j ⟨h,k,a,b⟩
    exact ⟨h.symm,k,b,a⟩
  loopless := fun _ h => h.1 rfl

variable {H : SimpleGraph V}
theorem shared {x y z : V} (hx : H.Adj x z) (hy : H.Adj y z) :
    (common H).Reachable x y := by
  by_cases h : x = y
  · subst x
    exact Reachable.rfl
  · exact Adj.reachable (G := common H) ⟨h,z,hx,hy⟩

theorem two_classes {x y : V} (w : H.Walk x y) :
    (common H).Reachable x y ∨ ∃ z, H.Adj x z ∧ (common H).Reachable z y := by
  induction w with
  | nil => exact Or.inl Reachable.rfl
  | cons h _ ih =>
    rcases ih with e | ⟨z,hz,hzy⟩
    · exact Or.inr ⟨_,h,e⟩
    · exact Or.inl ((shared h hz.symm).trans hzy)

theorem two_representatives (hc : H.Connected) :
    ∃ x y, ∀ z, (common H).Reachable x z ∨ (common H).Reachable y z := by
  obtain ⟨x,hx⟩ := (connected_iff_exists_forall_reachable H).mp hc
  by_cases a : ∃ y, H.Adj x y
  · obtain ⟨y,hy⟩ := a
    refine ⟨x,y,fun z => ?_⟩
    obtain ⟨p⟩ := hx z
    rcases two_classes p with e|⟨u,hu,r⟩
    · exact Or.inl e
    · exact Or.inr ((shared hy.symm hu.symm).trans r)
  · refine ⟨x,x,fun z => ?_⟩
    obtain ⟨p⟩ := hx z
    rcases two_classes p with e|⟨u,hu,_⟩
    · exact Or.inl e
    · exact False.elim (a ⟨u,hu⟩)

theorem common_components (hc : H.Connected) [Fintype (common H).ConnectedComponent] :
    Fintype.card (common H).ConnectedComponent ≤ 2 := by
  obtain ⟨x,y,h⟩ := two_representatives hc
  let f : Bool → (common H).ConnectedComponent :=
    fun b => (common H).connectedComponentMk (if b then x else y)
  have surj : Function.Surjective f := by
    intro c
    refine ConnectedComponent.ind (fun v => ?_) c
    rcases h v with l|r
    · exact ⟨true,ConnectedComponent.sound l⟩
    · exact ⟨false,ConnectedComponent.sound r⟩
  simpa using Fintype.card_le_of_surjective f surj

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj]

theorem two_step_degree [DecidableRel (common H).Adj] (i : V) :
    (common H).degree i ≤ ∑ j ∈ H.neighborFinset i, (H.degree j - 1) := by
  let f := fun j => (H.neighborFinset j).erase i
  have sub : (common H).neighborFinset i ⊆ (H.neighborFinset i).biUnion f := by
    intro v hv
    obtain ⟨h,j,a,b⟩ := (common H).mem_neighborFinset i v |>.mp hv
    exact mem_biUnion.mpr ⟨j,(H.mem_neighborFinset i j).mpr a,
      mem_erase.mpr ⟨h.symm,(H.mem_neighborFinset j v).mpr b.symm⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro j hj
  have b := (H.mem_neighborFinset j i).mpr ((H.mem_neighborFinset i j).mp hj).symm
  simp only [f,card_erase_of_mem b, SimpleGraph.card_neighborFinset_eq_degree]
  exact le_rfl

theorem no_branch_degree [DecidableRel (common H).Adj] (hm : ∀ x, H.degree x ≤ 2)
    (i : V) : (common H).degree i ≤ 2 := by
  refine (two_step_degree i).trans ?_
  have h : ∑ j ∈ H.neighborFinset i, (H.degree j - 1) ≤
      ∑ _j ∈ H.neighborFinset i, 1 := Finset.sum_le_sum fun j _ => by
        have := hm j
        omega
  simpa using h.trans (by simpa using hm i : (∑ _j ∈ H.neighborFinset i, 1) ≤ 2)

theorem branch_degree [DecidableRel (common H).Adj] (b : V)
    (hb : H.degree b ≤ 3) (hm : ∀ x, x ≠ b → H.degree x ≤ 2)
    (i : V) : (common H).degree i ≤ 3 := by
  refine (two_step_degree i).trans ?_
  have h : ∑ j ∈ H.neighborFinset i, (H.degree j - 1) ≤
      ∑ j ∈ H.neighborFinset i, (1 + if j = b then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = b
    · subst j
      simp only [if_true]
      omega
    · rw [if_neg e]
      have := hm j e
      omega
  refine h.trans ?_
  rw [Finset.sum_add_distrib]
  by_cases e : i = b
  · subst i
    simpa using hb
  · have := hm i e
    simp
    split <;> omega

theorem at_most_one_cycle (b : V)
    (hb : H.degree b ≤ 3) (hm : ∀ x, x ≠ b → H.degree x ≤ 2) :
    H.edgeFinset.card ≤ Fintype.card V := by
  have h : ∑ j, H.degree j ≤ ∑ j, (2 + if j = b then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = b
    · subst j
      simpa using hb
    · simpa [e] using hm j e
  rw [H.sum_degrees_eq_twice_card_edges,Finset.sum_add_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at h
  omega

#print axioms common_components
#print axioms branch_degree
#print axioms at_most_one_cycle
end Randic
