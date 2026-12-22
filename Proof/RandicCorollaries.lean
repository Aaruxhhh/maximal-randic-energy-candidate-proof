import RandicStatementAudit
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph
open scoped Classical
namespace Randic
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem odd_eq_iff (hc : G.Connected) {p : ℕ} (hn : Fintype.card V = 2*p+1) :
    energy G = energy (sun p) ↔ Nonempty (G ≃g sun p) ∨ (p = 1 ∧ G = ⊤) := by
  refine ⟨((maximal_randic V G hc).1 p hn).2, ?_⟩
  rintro (⟨e⟩ | ⟨rfl, ht⟩)
  · exact energy_equiv G _ (Classical.choice e)
  · have h : Fintype.card V = Fintype.card Three := by simp [Three, hn]
    let e : G ≃g (⊤ : SimpleGraph Three) :=
      ⟨Fintype.equivOfCardEq h, by intro i j; simp [ht]⟩
    exact (energy_equiv G _ e).trans RandicStatementAudit.triangle_tie

theorem even_eq_iff (hc : G.Connected) {p q : ℕ}
    (hn : Fintype.card V = 2*p+2*q+2) (a : p ≤ q+1) (b : q ≤ p+1) :
    energy G = energy (doubleSun p q) ↔ Nonempty (G ≃g doubleSun p q) := by
  refine ⟨((maximal_randic V G hc).2 p q hn a b).2, ?_⟩
  rintro ⟨e⟩
  exact energy_equiv G _ e

-- Every edge is accounted for by a non-root vertex and its parent.
private theorem parent_tree {H : SimpleGraph W} (hc : G.Connected) (e : G ≃g H)
    (root : W) (f : W → W)
    (cover : ∀ x y, H.Adj x y → (x ≠ root ∧ f x = y) ∨ (y ≠ root ∧ f y = x)) :
    G.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let t := Finset.univ.erase root
  let edge : W → Sym2 V := fun x => s(e.symm x, e.symm (f x))
  have sub : G.edgeFinset ⊆ t.image edge := by
    intro z
    induction z using Sym2.inductionOn with
    | _ x y =>
      intro h
      have ha : G.Adj x y := (G.mem_edgeSet).mp (mem_edgeFinset.mp h)
      rcases cover (e x) (e y) (e.map_rel_iff.mpr ha) with ⟨ne, he⟩ | ⟨ne, he⟩
      · exact Finset.mem_image.mpr ⟨e x, by simp [t, ne], by simp [edge, he]⟩
      · exact Finset.mem_image.mpr ⟨e y, by simp [t, ne], by simp [edge, he, Sym2.eq_swap]⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card,
    Fintype.card_congr e.toEquiv]
  exact (Nat.add_le_add_right h 1).trans_eq (by
    simpa [t] using Finset.card_erase_add_one (Finset.mem_univ root))

private def up {p : ℕ} : SunV p → SunV p
  | some (i,true) => some (i,false)
  | _ => none

private theorem arm_cover {p : ℕ} (x y : SunV p) (h : (sun p).Adj x y) :
    (x ≠ none ∧ up x = y) ∨ (y ≠ none ∧ up y = x) := by
  rcases x with _|⟨i,_|_⟩ <;> rcases y with _|⟨j,_|_⟩ <;>
    simp_all [sun,sunAdj,up,eq_comm]

theorem tree_of_sun_iso (hc : G.Connected) {p : ℕ} (e : G ≃g sun p) : G.IsTree :=
  parent_tree hc e none up arm_cover

theorem tree_of_double_iso (hc : G.Connected) {p q : ℕ} (e : G ≃g doubleSun p q) :
    G.IsTree := by
  let f : SunV p ⊕ SunV q → SunV p ⊕ SunV q
    | .inl x => .inl (up x)
    | .inr none => .inl none
    | .inr (some x) => .inr (up (some x))
  apply parent_tree hc e (.inl none) f
  rintro (x|x) (y|y) h
  · rcases arm_cover x y h with ⟨hx,he⟩ | ⟨hy,he⟩
    · exact Or.inl ⟨by simp [hx], congrArg Sum.inl he⟩
    · exact Or.inr ⟨by simp [hy], congrArg Sum.inl he⟩
  · change x = none ∧ y = none at h
    rw [h.1,h.2]
    exact Or.inr ⟨by simp,rfl⟩
  · change y = none ∧ x = none at h
    rw [h.1,h.2]
    exact Or.inl ⟨by simp,rfl⟩
  · rcases arm_cover x y h with ⟨hx,he⟩ | ⟨hy,he⟩
    · cases x with
      | none => exact (hx rfl).elim
      | some x => exact Or.inl ⟨by simp, congrArg Sum.inr he⟩
    · cases y with
      | none => exact (hy rfl).elim
      | some y => exact Or.inr ⟨by simp, congrArg Sum.inr he⟩

theorem sun_tree (p : ℕ) : (sun p).IsTree :=
  tree_of_sun_iso (RandicStatementAudit.sun_ok p) Iso.refl
theorem double_tree (p q : ℕ) : (doubleSun p q).IsTree :=
  tree_of_double_iso (RandicStatementAudit.pair_ok p q) Iso.refl

private theorem top_size (U : Type) [Fintype U] [DecidableEq U] :
    Nat.card (⊤ : SimpleGraph U).edgeSet = (Fintype.card U).choose 2 := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact card_edgeFinset_top_eq_card_choose_two

theorem tree_extremal (ht : G.IsTree) :
    (∀ p, Fintype.card V = 2*p+1 → energy G ≤ energy (sun p) ∧
      (energy G = energy (sun p) ↔ Nonempty (G ≃g sun p))) ∧
    (∀ p q, Fintype.card V = 2*p+2*q+2 → p ≤ q+1 → q ≤ p+1 →
      energy G ≤ energy (doubleSun p q) ∧
      (energy G = energy (doubleSun p q) ↔ Nonempty (G ≃g doubleSun p q))) := by
  have hc := ht.isConnected
  have m := maximal_randic V G hc
  constructor
  · intro p hn
    refine ⟨(m.1 p hn).1, ?_⟩
    rw [odd_eq_iff hc hn]
    refine or_iff_left ?_
    rintro ⟨rfl,rfl⟩
    have h := (isTree_iff_connected_and_card.mp ht).2
    rw [top_size, Nat.card_eq_fintype_card, hn] at h
    exact (by decide : ¬ ((2*1+1 : ℕ).choose 2 + 1 = 2*1+1)) h
  · exact fun p q hn a b => ⟨(m.2 p q hn a b).1, even_eq_iff hc hn a b⟩

/-- Compete against all connected graphs of the same order, on any finite labels. -/
theorem maximizer_is_tree (hc : G.Connected) (hn : 4 ≤ Fintype.card V)
    (best : ∀ (U : Type) [Fintype U] [DecidableEq U] (H : SimpleGraph U)
      [DecidableRel H.Adj], H.Connected → Fintype.card U = Fintype.card V →
      energy H ≤ energy G) : G.IsTree := by
  have m := maximal_randic V G hc
  by_cases h : Fintype.card V % 2 = 0
  · obtain ⟨p,q,hcard,a,b⟩ := balanced_exists _ (by omega) h
    have hi := best _ _ (RandicStatementAudit.pair_ok p q) hcard
    rw [double_order] at hcard
    obtain ⟨e⟩ := (m.2 p q hcard.symm a b).2 (le_antisymm (m.2 p q hcard.symm a b).1 hi)
    exact tree_of_double_iso hc e
  · let p := Fintype.card V / 2
    have hp : Fintype.card V = 2*p+1 := by dsimp [p]; omega
    have hi := best _ _ (RandicStatementAudit.sun_ok p) ((sun_order p).trans hp.symm)
    rcases (m.1 p hp).2 (le_antisymm (m.1 p hp).1 hi) with ⟨e⟩ | ⟨he,_⟩
    · exact tree_of_sun_iso hc (Classical.choice e)
    · omega
end Randic
