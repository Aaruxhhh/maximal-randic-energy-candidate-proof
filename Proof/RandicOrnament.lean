import RandicPieces
open SimpleGraph
noncomputable section
namespace Randic.Pendant

variable {C L J : Type}
def edges (H : SimpleGraph C) (l : L → C) (a : J → C) :
    Pieces C L J → Pieces C L J → Prop
  | .inl (.inl i), .inl (.inl j) => H.Adj i j
  | .inl (.inl i), .inl (.inr j) | .inl (.inr j), .inl (.inl i) => i = l j
  | .inl (.inl i), .inr (.inl j) | .inr (.inl j), .inl (.inl i) => i = a j
  | .inr (.inl i), .inr (.inr j) | .inr (.inr j), .inr (.inl i) => i = j
  | _,_ => False

def ornament (H : SimpleGraph C) (l : L → C) (a : J → C) : SimpleGraph (Pieces C L J) where
  Adj := edges H l a
  symm := by
    rintro ((i|i)|i|i) ((j|j)|j|j) h <;> simp only [edges] at h ⊢ <;> try exact h
    exact h.symm
  loopless := by rintro ((i|i)|i|i) <;> simp [edges]

variable {V : Type} {G : SimpleGraph V}
namespace Marking
variable (m : Marking G)
theorem end_edge {i j : Pieces (Center G) (Direct G) (Elbow G)}
    (h : EndAt G (m.decode i) (m.decode j)) (k) :
    G.Adj (m.decode i) (m.decode k) ↔ k = j := by
  exact ⟨fun e => m.injective (h.2 _ e),fun e => e.symm ▸ h.1⟩

theorem joint_edge (i : Elbow G) (k) :
    G.Adj (m.decode (.inr (.inl i))) (m.decode k) ↔
      k = .inr (.inr i) ∨ k = .inl (.inl (m.hub i)) := by
  constructor
  · intro he
    rcases (m.fork_ok i).2.2.2 _ he with h|h
    · exact Or.inl (m.injective h)
    · exact Or.inr (m.injective h)
  · rintro (rfl|rfl)
    · exact (m.fork_ok i).2.1
    · exact (m.fork_ok i).2.2.1

def iso : ornament (base G) m.leaf m.hub ≃g G where
  toEquiv := m.equiv
  map_rel_iff' := by
    have leafEdge (i : Direct G) := m.end_edge
      (i := .inl (.inr i)) (j := .inl (.inl (m.leaf i))) (m.leaf_ok i)
    have tipEdge (i : Elbow G) := m.end_edge
      (i := .inr (.inr i)) (j := .inr (.inl i)) (m.tip_ok i)
    intro i j
    change G.Adj (m.decode i) (m.decode j) ↔ edges (base G) m.leaf m.hub i j
    rcases i with ((i|i)|i|i) <;> rcases j with ((j|j)|j|j)
    · rfl
    all_goals
      first
      | rw [leafEdge]
      | rw [tipEdge]
      | rw [m.joint_edge]
      | rw [G.adj_comm,leafEdge]
      | rw [G.adj_comm,tipEdge]
      | rw [G.adj_comm,m.joint_edge]
    all_goals simp [edges,eq_comm]
end Marking
end Randic.Pendant
