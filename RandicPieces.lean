import RandicPendant
open SimpleGraph
noncomputable section
namespace Randic.Pendant
variable {V : Type} {G : SimpleGraph V}
abbrev Center (G : SimpleGraph V) := {x // Core G x}
abbrev Direct (G : SimpleGraph V) := {y // ∃ x : Center G, EndAt G y x.val}
abbrev Elbow (G : SimpleGraph V) := {j // Joint G j}
abbrev Pieces (C L J : Type) := (C ⊕ L) ⊕ J ⊕ J

structure Marking (G : SimpleGraph V) where
  leaf : Direct G → Center G
  hub : Elbow G → Center G
  tip : Elbow G → V
  leaf_ok : ∀ i, EndAt G i.val (leaf i).val
  tip_ok : ∀ j, EndAt G (tip j) j.val
  fork_ok : ∀ j, Fork G j.val (tip j) (hub j).val
  whole : ∀ y, Leaf G y → ∃ x, EndAt G y x ∧ (Core G x ∨ Joint G x)

theorem mark [Fintype V] [DecidableEq V] (hc : G.Connected)
    (hn : 3 < Fintype.card V) (nc : NoChain G) : Nonempty (Marking G) := by
  have he (j : Elbow G) : ∃ x : Center G, ∃ y, EndAt G y j.val ∧ Fork G j.val y x.val := by
    obtain ⟨y,z,a,b⟩ := j.property
    exact ⟨⟨z,joint_target hc hn nc a b⟩,y,a,b⟩
  choose hub tip ht hf using he
  refine ⟨⟨fun i => i.property.choose,hub,tip,fun i => i.property.choose_spec,ht,hf,?_⟩⟩
  rintro y ⟨x,h⟩
  refine ⟨x,h,?_⟩
  by_cases hj : Joint G x
  · exact Or.inr hj
  exact Or.inl ⟨no_pair hc (by omega) h,hj⟩

namespace Marking
variable (m : Marking G)

include m in
theorem elbow_bad (j : Elbow G) : ¬ Leaf G j.val := fork_not_leaf (m.fork_ok j)

include m in
theorem leaf_bad (i : Direct G) : Leaf G i.val := ⟨_,m.leaf_ok i⟩

theorem tip_bad (j : Elbow G) : Leaf G (m.tip j) := ⟨_,m.tip_ok j⟩

theorem unique_tip (j : Elbow G) {y : V} (a : EndAt G y j.val) : y = m.tip j :=
  ((m.fork_ok j).2.2.2 y a.1.symm).resolve_right (by
    intro h
    exact (m.hub j).property.1 ⟨j.val,h ▸ a⟩)

theorem leaf_tip (i : Direct G) (j : Elbow G) : i.val ≠ m.tip j := by
  intro he
  have e := (m.leaf_ok i).2 _ (he.symm ▸ (m.tip_ok j).1)
  exact (m.leaf i).property.2 (e ▸ j.property)

theorem tip_inj : Function.Injective m.tip := by
  intro i j h
  exact Subtype.ext ((m.tip_ok j).2 _ (h ▸ (m.tip_ok i).1))

def decode : Pieces (Center G) (Direct G) (Elbow G) → V
  | .inl (.inl x) => x.val
  | .inl (.inr i) => i.val
  | .inr (.inl j) => j.val
  | .inr (.inr j) => m.tip j

theorem injective : Function.Injective m.decode := by
  have cd (x : Center G) (i : Direct G) : x.val ≠ i.val := by
    intro h; exact x.property.1 (h.symm ▸ m.leaf_bad i)
  have cj (x : Center G) (j : Elbow G) : x.val ≠ j.val := by
    intro h; exact x.property.2 (h.symm ▸ j.property)
  have ct (x : Center G) (j : Elbow G) : x.val ≠ m.tip j := by
    intro h; exact x.property.1 (h.symm ▸ m.tip_bad j)
  have dj (i : Direct G) (j : Elbow G) : i.val ≠ j.val := by
    intro h; exact m.elbow_bad j (h ▸ m.leaf_bad i)
  have jt (i j : Elbow G) : i.val ≠ m.tip j := by
    intro h; exact m.elbow_bad i (h.symm ▸ m.tip_bad j)
  rintro ((i|i)|i|i) ((j|j)|j|j) h <;> simp only [decode] at h
  all_goals first
    | simp [Subtype.ext h]
    | simp [m.tip_inj h]
    | exact (cd _ _ h).elim
    | exact (cd _ _ h.symm).elim
    | exact (cj _ _ h).elim
    | exact (cj _ _ h.symm).elim
    | exact (ct _ _ h).elim
    | exact (ct _ _ h.symm).elim
    | exact (dj _ _ h).elim
    | exact (dj _ _ h.symm).elim
    | exact (jt _ _ h).elim
    | exact (jt _ _ h.symm).elim
    | exact (m.leaf_tip _ _ h).elim
    | exact (m.leaf_tip _ _ h.symm).elim

theorem surjective : Function.Surjective m.decode := by
  intro y
  by_cases hl : Leaf G y
  · obtain ⟨x,h,hc|hj⟩ := m.whole y hl
    · exact ⟨.inl (.inr ⟨y,⟨⟨x,hc⟩,h⟩⟩),rfl⟩
    · exact ⟨.inr (.inr ⟨x,hj⟩),(m.unique_tip ⟨x,hj⟩ h).symm⟩
  by_cases hj : Joint G y
  · exact ⟨.inr (.inl ⟨y,hj⟩),rfl⟩
  exact ⟨.inl (.inl ⟨y,hl,hj⟩),rfl⟩

def equiv := Equiv.ofBijective m.decode ⟨m.injective,m.surjective⟩
end Marking
end Randic.Pendant
