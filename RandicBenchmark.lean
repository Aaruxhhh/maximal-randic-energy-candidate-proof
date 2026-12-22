import RandicDouble
import RandicSix
import Mathlib.Tactic.FinCases

noncomputable section
open Matrix
open scoped Classical
namespace Randic
abbrev SixV := Bool ⊕ Bool ⊕ Bool
def sixLabel : (Three ⊕ Three) ≃ SixV where
  toFun := Sum.elim ![.inr (.inr false), .inl false, .inr (.inl true)]
    ![.inr (.inl false), .inl true, .inr (.inr true)]
  invFun
    | .inl false => .inl 1
    | .inl true => .inr 1
    | .inr (.inl false) => .inr 0
    | .inr (.inl true) => .inl 2
    | .inr (.inr false) => .inl 0
    | .inr (.inr true) => .inr 2
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by rintro ((_|_)|(_|_)|(_|_)) <;> rfl

set_option maxHeartbeats 800000 in
theorem six_relabel (x z y : ℝ) :
    mass (armed_symm (cross_symm z) (both x y) cArm) =
    mass (bip_symm (pathHalf cArm x z y)) := by
  symm
  apply mass_equiv _ _ sixLabel
  rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [armed,joined,cross,both,pairs,wide,Matrix.one_apply,Matrix.diagonal_apply,
      sixLabel,bip,pathHalf]

theorem hub_sq (p : Nat) : hub p ^ 2 = 1 / ((p:ℝ)+1) := by
  rw [hub,inv_pow,Real.sq_sqrt (by positivity),one_div]

theorem merged_sq (p : Nat) : merged p ^ 2 = (1 - 1/((p:ℝ)+1))/2 := by
  rw [merged,spoke,mul_pow,mul_pow,hub_sq,Real.sq_sqrt (by positivity),
    show cArm^2 = 1/2 by rw [sq,cArm_sq]]
  field_simp
  ring_nf
  simp

def duoTerm (p q : Nat) := lastTerm (p+q) ((p+1)*(q+1))
theorem double_energy (p q : Nat) :
    energy (doubleSun p q) - ((2*p+2*q+2:Nat):ℝ)*cArm = 2 + duoTerm p q - 6*cArm := by
  have e := compress_arms (cross_symm (hub p * hub q)) (both (spoke p) (spoke q))
    (sideOf p q) (show 0 ≤ cArm from Real.sqrt_nonneg _)
  rw [double_block,duo_collect,six_relabel,six_mass (merged_sq p) (merged_sq q)
    (by rw [mul_pow,hub_sq,hub_sq])] at e
  have eq : 1/((p:ℝ)+1) + 1/((q:ℝ)+1) - 2*(1/((p:ℝ)+1))*(1/((q:ℝ)+1)) =
      ((p:ℝ)+q) / (((p:ℝ)+1)*(q+1)) := by field_simp; ring
  rw [eq,div_mul_div_comm,one_mul] at e
  simp only [Sides,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] at e
  unfold duoTerm lastTerm
  push_cast at e ⊢
  rw [mul_div_assoc]
  linarith

theorem balanced_energy {p q : Nat} (hp : p ≤ q+1) (hq : q ≤ p+1) :
    energy (doubleSun p q) - ((2*p+2*q+2:Nat):ℝ)*cArm = Gram.offset (2*p+2*q+2) := by
  rw [double_energy,Gram.offset,if_neg (by omega : (2*p+2*q+2)%2 ≠ 1)]
  unfold Gram.tailTerm duoTerm
  rw [show (2*p+2*q+2)/2-1 = p+q by omega]
  dsimp only
  rcases le_total p q with h|h
  · rw [show (p+q)/2 = p by omega,show p+q-p = q by omega]; rfl
  · rw [show (p+q)/2 = q by omega,show p+q-q = p by omega,mul_comm (q+1) (p+1)]; rfl

#print axioms double_energy
#print axioms balanced_energy
end Randic

