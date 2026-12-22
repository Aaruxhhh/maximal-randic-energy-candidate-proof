import RandicSun
noncomputable section
open Matrix
open scoped Classical
namespace Randic
abbrev Sides (p q : Nat) := Fin p ⊕ Fin q
abbrev Duo (p q : Nat) := Bool ⊕ Sides p q ⊕ Sides p q

def sideOf (p q : Nat) : Sides p q → Bool := Sum.elim (fun _ => false) (fun _ => true)
def duoLabel (p q : Nat) : Duo p q ≃ SunV p ⊕ SunV q where
  toFun
    | .inl false => .inl none
    | .inl true => .inr none
    | .inr (.inl (.inl i)) => .inl (some (i,false))
    | .inr (.inl (.inr i)) => .inr (some (i,false))
    | .inr (.inr (.inl i)) => .inl (some (i,true))
    | .inr (.inr (.inr i)) => .inr (some (i,true))
  invFun
    | .inl none => .inl false
    | .inr none => .inl true
    | .inl (some (i,false)) => .inr (.inl (.inl i))
    | .inr (some (i,false)) => .inr (.inl (.inr i))
    | .inl (some (i,true)) => .inr (.inr (.inl i))
    | .inr (some (i,true)) => .inr (.inr (.inr i))
  left_inv := by rintro ((_|_)|(_|_)|(_|_)) <;> rfl
  right_inv := by rintro ((_|⟨i,_|_⟩)|(_|⟨i,_|_⟩)) <;> rfl

def cross (z : ℝ) : Matrix Bool Bool ℝ := Matrix.of fun i j => if i = j then 0 else z
theorem cross_symm (z : ℝ) : (cross z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [cross,eq_comm]

def both (x y : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.diagonal (fun i => if i then y else x)

def hub (p : Nat) : ℝ := (Real.sqrt (p+1:ℝ))⁻¹
def spoke (p : Nat) := cArm * hub p
def merged (p : Nat) := spoke p * Real.sqrt p

theorem side_copies (p q : Nat) (i : Bool) :
    copies (sideOf p q) i = if i then q else p := by
  unfold copies
  rw [← Nat.cast_id (Finset.card _),← Finset.sum_boole]
  simp only [Sides,Fintype.sum_sum_type]
  cases i <;> simp [sideOf]

theorem duo_collect (p q : Nat) :
    collectCols (both (spoke p) (spoke q)) (sideOf p q) = both (merged p) (merged q) := by
  ext (i|i) (j|j) <;> simp [collectCols,both,merged,side_copies,Matrix.diagonal_apply]

set_option maxHeartbeats 1600000 in
theorem double_block (p q : Nat) :
    mass (armed_symm (cross_symm (hub p * hub q))
      (expand (both (spoke p) (spoke q)) (sideOf p q)) cArm) = energy (doubleSun p q) := by
  apply mass_equiv _ (hermitianR (doubleSun p q)) (duoLabel p q)
  have a (u v) : (doubleSun p q).Adj u v = doubleAdj u v := rfl
  have b (n : Nat) (u v) : (sun n).Adj u v = sunAdj u v := rfl
  have h := double_degrees p q
  have s := sun_degrees
  rintro ((_|_)|(i|i)|(i|i)) ((_|_)|(j|j)|(j|j)) <;>
    simp [matrixR,duoLabel,a,doubleAdj,b,sunAdj,h.1,h.2,fun n => (s n).1,
      fun n t => ((s n).2 t).1,fun n t => ((s n).2 t).2,armed,joined,wide,pairs,
      cross,expand,both,sideOf,hub,spoke,cArm_eq,Matrix.one_apply,Matrix.diagonal_apply,
      mul_comm,eq_comm]
end Randic


