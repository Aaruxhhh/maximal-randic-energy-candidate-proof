import RandicComplete
open SimpleGraph Randic
open scoped Classical
namespace RandicStatementAudit
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem odd (hc : G.Connected) (h : Fintype.card V % 2 = 1) :
    energy G ≤ energy (sun (Fintype.card V / 2)) :=
  ((maximal_randic V G hc).1 _ (by omega)).1

theorem even (hc : G.Connected) (h : Fintype.card V % 2 = 0) :
    energy G ≤ energy (doubleSun (Fintype.card V / 4) ((Fintype.card V - 2) / 4)) := by
  have hp := Fintype.card_pos_iff.mpr hc.nonempty
  exact ((maximal_randic V G hc).2 _ _ (by omega) (by omega) (by omega)).1

theorem arm (p : ℕ) (i : SunV p) : (sun p).Reachable none i := by
  rcases i with _|⟨i,_|_⟩
  · exact Reachable.refl _
  · exact Adj.reachable (by simp [sun,sunAdj])
  · exact (Adj.reachable (show (sun p).Adj none (some (i,false)) by simp [sun,sunAdj])).trans
      (Adj.reachable (by simp [sun,sunAdj]))

theorem sun_ok (p : ℕ) : (sun p).Connected := by
  constructor
  exact fun i j => (arm p i).symm.trans (arm p j)

theorem pair_ok (p q : ℕ) : (doubleSun p q).Connected := by
  let A : sun p →g doubleSun p q := ⟨Sum.inl,fun h => h⟩
  let B : sun q →g doubleSun p q := ⟨Sum.inr,fun h => h⟩
  have reach (i) : (doubleSun p q).Reachable (.inl none) i := by
    cases i with
    | inl i => exact (arm p i).map A
    | inr i => exact (Adj.reachable (show (doubleSun p q).Adj (.inl none) (.inr none) from ⟨rfl,rfl⟩)).trans ((arm q i).map B)
  constructor
  exact fun i j => (reach i).symm.trans (reach j)
#print axioms odd
#print axioms even
#print axioms sun_ok
#print axioms pair_ok
end RandicStatementAudit
namespace RandicStatementAudit
theorem triangle_tie : energy (⊤ : SimpleGraph Three) = energy (sun 1) := by
  have h := sun_energy (p := 1) (by decide)
  rw [Gram.offset,if_pos (by decide)] at h
  norm_num [cArm] at h
  rw [triangle_top]
  linarith
theorem orders (n : ℕ) (hn : 0 < n) :
    (n%2 = 1 → Fintype.card (SunV (n/2)) = n) ∧
    (n%2 = 0 → Fintype.card (SunV (n/4) ⊕ SunV ((n-2)/4)) = n ∧
      (n-2)/4 ≤ n/4 ∧ n/4 ≤ (n-2)/4+1) := by
  rw [sun_order,double_order]
  omega
#print axioms triangle_tie
#print axioms orders
end RandicStatementAudit
