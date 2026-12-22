import RandicExtremal
open SimpleGraph
open scoped Classical
namespace Randic

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
def Resolved (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
    (∀ p, Fintype.card V = 2*p+1 →
      energy G ≤ energy (sun p) ∧
      (energy G = energy (sun p) →
        Nonempty (G ≃g sun p) ∨ (p = 1 ∧ G = ⊤))) ∧
    (∀ p q, Fintype.card V = 2*p+2*q+2 → p ≤ q+1 → q ≤ p+1 →
      energy G ≤ energy (doubleSun p q) ∧
      (energy G = energy (doubleSun p q) → Nonempty (G ≃g doubleSun p q)))

theorem target_iff : MaximalRandic ↔
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → Resolved G := Iff.rfl

theorem resolve_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (h : Resolved H) :
    Resolved G := by
  have en := energy_equiv G H e
  have hn := Fintype.card_congr e.toEquiv
  constructor
  · intro p hp
    obtain ⟨a,b⟩ := h.1 p (hn.symm.trans hp)
    refine ⟨en.trans_le a, fun eq => ?_⟩
    rcases b (en.symm.trans eq) with hf|⟨he,ht⟩
    · obtain ⟨f⟩ := hf
      exact Or.inl ⟨e.trans f⟩
    · refine Or.inr ⟨he,?_⟩
      ext i j
      rw [← e.map_rel_iff]
      simp [ht]
  · intro p q hp a b
    obtain ⟨l,t⟩ := h.2 p q (hn.symm.trans hp) a b
    refine ⟨en.trans_le l,fun eq => ?_⟩
    obtain ⟨f⟩ := t (en.symm.trans eq)
    exact ⟨e.trans f⟩

theorem resolve_sun (k : Nat) : Resolved (sun k) := by
  constructor
  · intro p hn
    rw [sun_order] at hn
    have h : k = p := by omega
    subst k
    exact ⟨le_rfl,fun _ => Or.inl ⟨SimpleGraph.Iso.refl⟩⟩
  · intro p q hn
    rw [sun_order] at hn
    omega

theorem resolve_double (u v : Nat) : Resolved (doubleSun u v) := by
  constructor
  · intro p hn
    rw [double_order] at hn
    omega
  · intro p q hn hp hq
    rw [double_order] at hn
    exact double_best (by omega) hp hq

#print axioms resolve_iso
#print axioms resolve_double
end Randic

