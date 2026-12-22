import RandicResolved
import RandicLift
open scoped Classical
namespace Randic
open Gram

theorem resolve_decorated (B : Box) (hb : B ∈ starts) (p : Point)
    (hp : fits B.cells p) : Resolved (decorated B.g p) := by
  constructor
  · intro k hn
    have h := decorated_odd B hb p hp k hn
    exact ⟨h.le,fun he => (h.ne he).elim⟩
  · intro k l hn hk hl
    have h := decorated_even B hb p hp k l hn hk hl
    exact ⟨h.le,fun he => (h.ne he).elim⟩

variable {V : Type} [Fintype V] [DecidableEq V]
def CertifiedFamily (G : SimpleGraph V) : Prop :=
  (∃ k, Nonempty (G ≃g sun k)) ∨
  (∃ k l, Nonempty (G ≃g doubleSun k l)) ∨
  ∃ B ∈ starts, ∃ p : Point, fits B.cells p ∧ Nonempty (G ≃g decorated B.g p)

theorem resolve_family {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : CertifiedFamily G) : Resolved G := by
  rcases h with ⟨k,⟨e⟩⟩|⟨k,l,⟨e⟩⟩|⟨B,hb,p,hp,⟨e⟩⟩
  · exact resolve_iso e (resolve_sun k)
  · exact resolve_iso e (resolve_double k l)
  · exact resolve_iso e (resolve_decorated B hb p hp)
#print axioms resolve_family
end Randic
