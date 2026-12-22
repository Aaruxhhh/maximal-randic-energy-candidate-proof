import RandicSlots
import RandicFibers
namespace Randic.Gram
open Finset

def us (p : Point) := p.map Prod.snd
abbrev ArmV (g : Shape) (p : Point) := Σ i : CoreV g, Fin (atP p i).1
def ownerOf (g : Shape) (p : Point) (a : ArmV g p) : CoreV g := a.1

def regular (g : Shape) (u : List Nat) : Bool :=
  u.length == g.n &&
  (List.finRange u.sum).all (fun j => parent u j < g.n) &&
  (List.finRange g.n).all fun i =>
    ((List.ofFn fun j : CoreV g => if linked g i j then 1 else 0).sum ==
      (g.neighbors i).length) &&
    ((List.ofFn fun j : LeafV u => if i.val = parent u j then 1 else 0).sum ==
      u[i.val]?.getD 0)

theorem regular_checked : starts.all (fun B => regular B.g (B.cells.map Cell.u)) = true := by
  native_decide

theorem regular_start {B : Box} (hb : B ∈ starts) {p : Point} (hp : fits B.cells p) :
    regular B.g (us p) = true := by
  have h := List.all_eq_true.mp regular_checked B hb
  rwa [(shape_info hp).2] at h

variable {g : Shape} {p : Point}
theorem regular_spec (hr : regular g (us p) = true) :
    p.length = g.n ∧ (∀ j : LeafV (us p), parent (us p) j < g.n) ∧
    ∀ i : CoreV g, (∑ j : CoreV g, if linked g i j then 1 else 0) = (g.neighbors i).length ∧
       (∑ j : LeafV (us p), if i.val = parent (us p) j then 1 else 0) = (atP p i).2 := by
  simp only [regular,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
    Fin.sum_ofFn] at hr
  refine ⟨by simpa [us] using hr.1.1,fun j => hr.1.2 j (by simp),fun i => ?_⟩
  obtain ⟨h,k⟩ := hr.2 i (by simp)
  refine ⟨h,k.trans ?_⟩
  simp only [us,List.getElem?_map,atP]
  cases p[i.val]? <;> rfl

theorem copies_arm (g : Shape) (p : Point) (i : CoreV g) :
    copies (ownerOf g p) i = (atP p i).1 := by
  unfold copies
  rw [← Nat.cast_id (Finset.card _),← Finset.sum_boole]
  simp only [ArmV,Fintype.sum_sigma,ownerOf]
  simp [apply_ite]

theorem order_arms (hr : regular g (us p) = true) :
    Fintype.card (FixedV g (us p) ⊕ ArmV g p ⊕ ArmV g p) = order g p := by
  have hl := (regular_spec hr).1
  have e : Fintype.card (ArmV g p) = (p.map Prod.fst).sum := by
    simp only [ArmV,Fintype.card_sigma,Fintype.card_fin]
    rw [← Fin.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hl]
    intro i hi hj
    simp only [List.length_map] at hj
    simp [atP,List.getElem?_eq_getElem hj]
  simp only [FixedV,CoreV,LeafV,Fintype.card_sum,Fintype.card_fin,e,order,us]
  clear hr hl e
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons,List.sum_cons]
    omega
#print axioms regular_start
end Randic.Gram
