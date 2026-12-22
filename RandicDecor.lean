import RandicRegular
import RandicSunDegrees
noncomputable section
namespace Randic.Gram
open SimpleGraph Finset
open scoped Classical

abbrev FullV (g : Shape) (p : Point) := FixedV g (us p) ⊕ ArmV g p ⊕ ArmV g p

def connects (g : Shape) (p : Point) : FullV g p → FullV g p → Prop
  | .inl (.inl i), .inl (.inl j) => linked g i j
  | .inl (.inl i), .inl (.inr j) | .inl (.inr j), .inl (.inl i) => i.val = parent (us p) j
  | .inl (.inl i), .inr (.inl a) | .inr (.inl a), .inl (.inl i) => ownerOf g p a = i
  | .inr (.inl a), .inr (.inr b) | .inr (.inr b), .inr (.inl a) => a = b
  | _,_ => False

def decorated (g : Shape) (p : Point) : SimpleGraph (FullV g p) where
  Adj := connects g p
  symm := by
    rintro ((i|i)|i|i) ((j|j)|j|j) h <;> simp only [connects] at h ⊢ <;> try exact h
    rw [link_symm]
    exact h
  loopless := by rintro ((i|i)|i|i) <;> simp [connects,linked]

variable {g : Shape} {p : Point}

def centerDeg (g : Shape) (p : Point) (i : CoreV g) :=
  baseDeg g i (atP p i).2 + (atP p i).1

theorem ite_same (q : Prop) (d e : Decidable q) :
    @ite Nat q d 1 0 = @ite Nat q e 1 0 := by rw [Subsingleton.elim d e]

theorem deg_core (hr : regular g (us p) = true) (i : CoreV g) :
    (decorated g p).degree (.inl (.inl i)) = centerDeg g p i := by
  have hc : (∑ a : ArmV g p, if ownerOf g p a = i then 1 else 0) = (atP p i).1 := by
    rw [sum_boole,Nat.cast_id]
    exact copies_arm g p i
  obtain ⟨a,b⟩ := (regular_spec hr).2.2 i
  simp only [count_adj,FullV,FixedV,Fintype.sum_sum_type,decorated,connects]
  simp only [if_false,sum_const_zero,add_zero]
  refine Eq.trans ?_ (congrArg₂ Nat.add (congrArg₂ Nat.add a b) hc)
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
  all_goals exact sum_congr rfl fun _ _ => ite_same _ _ _

theorem deg_leaf (hr : regular g (us p) = true) (j : LeafV (us p)) :
    (decorated g p).degree (.inl (.inr j)) = 1 := by
  let i : CoreV g := ⟨parent (us p) j,(regular_spec hr).2.1 j⟩
  have e (k : CoreV g) : k.val = parent (us p) j ↔ k = i := ⟨fun h => Fin.ext h,fun h => by rw [h]⟩
  simp only [count_adj,FullV,FixedV,Fintype.sum_sum_type,decorated,connects]
  simp [e]

theorem deg_joint (a : ArmV g p) : (decorated g p).degree (.inr (.inl a)) = 2 := by
  simp only [count_adj,FullV,FixedV,Fintype.sum_sum_type,decorated,connects]
  simp only [if_false,sum_const_zero,zero_add,add_zero]
  have a1 (i : CoreV g) : (∑ j : CoreV g, if i = j then 1 else 0) = (1:Nat) := by simp
  have a2 (i : ArmV g p) : (∑ j : ArmV g p, if i = j then 1 else 0) = (1:Nat) := by simp
  refine Eq.trans ?_ (congrArg₂ Nat.add (a1 (ownerOf g p a)) (a2 a))
  refine congrArg₂ Nat.add ?_ ?_
  all_goals exact sum_congr rfl fun _ _ => ite_same _ _ _

theorem deg_tip (a : ArmV g p) : (decorated g p).degree (.inr (.inr a)) = 1 := by
  simp only [count_adj,FullV,FixedV,Fintype.sum_sum_type,decorated,connects]
  simp only [if_false,sum_const_zero,zero_add,add_zero]
  have a2 (i : ArmV g p) : (∑ j : ArmV g p, if j = i then 1 else 0) = (1:Nat) := by simp
  exact (sum_congr rfl fun _ _ => ite_same _ _ _).trans (a2 a)

end Randic.Gram


