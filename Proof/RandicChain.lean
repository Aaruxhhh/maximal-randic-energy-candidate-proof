import RandicResolved
import RandicPendant
open SimpleGraph
open scoped Classical
namespace Randic.Pendant
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem resolve_chain (hn : Fintype.card V = 4)
    {x y z w : V} (a : EndAt G y x) (b : Fork G x y z)
    (c : EndAt G w z) (d : Fork G z w x) : Resolved G := by
  have wy : w ≠ y := by
    rintro rfl
    exact b.2.2.1.ne (c.2 _ a.1)
  have xy := a.1.ne.symm
  have xz := b.2.2.1.ne
  have xw := d.1.symm
  have yz := b.1
  have zw := c.1.ne.symm
  have nyz : ¬ G.Adj y z := fun h => xz (a.2 _ h).symm
  have nyw : ¬ G.Adj y w := fun h => xw (a.2 _ h).symm
  have nwx : ¬ G.Adj w x := fun h => xz (c.2 _ h)
  have nzy : ¬ G.Adj z y := fun h => nyz h.symm
  have nwy : ¬ G.Adj w y := fun h => nyw h.symm
  have nxw : ¬ G.Adj x w := fun h => nwx h.symm
  let f : SunV 1 ⊕ SunV 0 → V
    | .inl none => z
    | .inl (some (_,false)) => x
    | .inl (some (_,true)) => y
    | .inr _ => w
  have uniq (i j : Fin 1) : (i=j) ↔ True := iff_true_intro (Subsingleton.elim i j)
  have t (i : SunV 0) : i = none := by
    rcases i with _|⟨i,j⟩
    · rfl
    · exact Fin.elim0 i
  have inj : Function.Injective f := by
    rintro ((_|⟨i,_|_⟩)|i) ((_|⟨j,_|_⟩)|j) <;>
      simp [f,uniq,xy,xy.symm,xz,xz.symm,xw,xw.symm,yz,yz.symm,wy,wy.symm,zw,zw.symm]
    rw [t i,t j]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [double_order,hn]⟩)
  have iso : doubleSun 1 0 ≃g G := ⟨e,by
    rintro ((_|⟨i,_|_⟩)|i) ((_|⟨j,_|_⟩)|j) <;>
      simp [e,f,uniq,doubleSun,doubleAdj,sun,sunAdj,a.1,a.1.symm,b.2.2.1,b.2.2.1.symm,
        c.1,c.1.symm,nyz,nzy,nyw,nwy,nwx,nxw]
    all_goals first | rw [t i,t j]; simp [sunAdj] | exact t _⟩
  exact resolve_iso iso.symm (resolve_double 1 0)

theorem chain_or_core (hc : G.Connected) (hn : 3 < Fintype.card V) :
    Resolved G ∨ (NoChain G ∧ (base G).Connected) := by
  by_cases nc : NoChain G
  · exact Or.inr ⟨nc,base_connected hc hn nc⟩
  have h4 : Fintype.card V = 4 := by
    by_contra h
    exact nc (no_chain hc (by omega))
  unfold NoChain at nc
  push_neg at nc
  obtain ⟨_,_,_,_,a,b,c,d⟩ := nc
  exact Or.inl (resolve_chain h4 a b c d.1)
#print axioms chain_or_core
end Randic.Pendant

