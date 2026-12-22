import RandicGlobalLog
import RandicScaled
import RandicRooting
import RandicReindex
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace Randic.Global
variable {C L J : Type} [Fintype C] [Fintype L] [Fintype J] [DecidableEq C]
  (H : SimpleGraph C) [DecidableRel H.Adj] (l : L → C) (a : J → C)

open Pendant
local notation "V" => site H l a
variable [DecidableEq J] [DecidableEq L]

theorem global_deficit [LinearOrder C] (hd : ∀ i, 0 < (V i).d)
    (p : C → C) (kids : Finset C) (ord : ∀ i ∈ kids, p i < i)
    (ok : admissible H l a p kids) :
    (∑ i, (V i).gamma) + (kids.card:ℝ) / 16 ≤
    Fintype.card (Pieces C L J) - √2 * energy (ornament H l a) := by
  have unit : Value (kernel 1) 1 := by simpa using val_kernel 1
  have v := (val_S H l a hd).add
    (val_edges kids (wgt H l a p) (fun i => mul_pos (V i).fp (V (p i)).fp))
  have w := val_sum (fun i => integr (V i).W) (fun i => mass (V i).symm)
    (fun i => val_det (V i).symm)
  have b := (v.add (unit.mul (2*Fintype.card C))).le (w.add (unit.mul (2*Fintype.card J)))
    (point H l a hd p kids ord ok)
  have u : ∑ i, (↑((V i).u):ℝ) = Fintype.card L := by
    simp only [site,← Nat.cast_sum,total]
  simp only [Site.gamma,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,u,
    Pieces,Fintype.card_sum,Nat.cast_add]
  linarith

theorem spanning_deficit (hd : ∀ i, 0 < (V i).d)
    (s : Finset C) (hs : ∀ i ∈ s, (V i).Light) :
    ∃ c, ConstantOnEdges (common H) s c ∧
    (∑ i, (V i).gamma) + (↑(s.card - (s.image c).card):ℝ) / 16 ≤
    Fintype.card (Pieces C L J) - √2 * energy (ornament H l a) := by
  obtain ⟨c,r,p,kids,hc,hb,h⟩ := rooting (common H) s
  obtain ⟨o,t⟩ := order_rank r
  letI : LinearOrder C := o
  have ord : ∀ i ∈ kids, p i < i := fun i hi => t _ _ (h i hi).2.2.2
  have ok : admissible H l a p kids := fun i hi =>
    ⟨hs _ (h i hi).1,hs _ (h i hi).2.1,(h i hi).2.2.1.2⟩
  refine ⟨c,hc,le_trans ?_ (global_deficit H l a hd p kids ord ok)⟩
  exact add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by norm_num)) _

#print axioms global_deficit
#print axioms spanning_deficit
end Randic.Global
