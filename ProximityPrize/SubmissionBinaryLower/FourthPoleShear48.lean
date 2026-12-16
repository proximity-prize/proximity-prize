import ProximityPrize.SubmissionBinaryLower.FourthPoleJoint48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Tangent
open B6402MissedFibres Tangent47
def equations (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
    (d cap:ℕ) : Tri K →ₗ[K] (Box d cap → K) where
  toFun Q r := (powerShear (fibre F x y 0) (fibre F x y 1)
    (lineShiftHom x y Q) (2*r.1.2.val) (r.1.1.val-r.1.2.val)).coeff r.2.val
  map_add' u v := by
    funext r
    simp only [map_add,powerShear,coeff_add,mul_add,add_mul,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' c Q := by
    have e:lineShiftHom x y (c • Q)=c • lineShiftHom x y Q := by
      rw [Algebra.smul_def,Algebra.smul_def]
      change lineShiftHom x y (C (C (C c))*Q)=C (C (C c))*lineShiftHom x y Q
      rw [map_mul,lineShiftHom_CC]
    funext r
    simp only [e,powerShear,Polynomial.coeff_smul,mul_smul_comm,smul_mul_assoc,
      ←Finset.smul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

def Sheared (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (Q:Tri K) (d:ℕ) : Prop :=
  ∀a b:ℕ,a+b< d→ powerShear (fibre F x y 0) (fibre F x y 1) (lineShiftHom x y Q) (2*a) b=0

theorem sufficient (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (Q:Tri K) (d top q H:ℕ)
    (hy:y.natDegree≤ q) (hf:mixed q F≤ H)
    (zz:∀j i,(((lineShiftHom x y Q).coeff j).coeff i).natDegree≤ top)
    (test:equations F x y d (top+2*d*H) Q=0) :
    Sheared F x y Q d := by
  intro a b hab
  ext l
  rw [coeff_zero]
  by_cases hl : l< top+2*d*H+1
  · have h:=congrFun test ⟨⟨⟨a+b,hab⟩,⟨a,by simp⟩⟩,⟨l,hl⟩⟩
    change (powerShear _ _ (lineShiftHom x y Q) (2*a) (a+b-a)).coeff l = 0 at h
    simpa only [Nat.add_sub_cancel_left] using h
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ?_ (Nat.lt_of_succ_le (Nat.le_of_not_gt hl))
  unfold powerShear
  apply natDegree_sum_le_of_forall_le
  intro j hj
  replace hj:=Finset.mem_range.mp hj
  refine le_trans (b:=0+top+j*H+(2*a-j)*H) ?_ ?_
  · refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (natDegree_mul_le.trans (add_le_add ?_ (zz _ _)))
         (by rw [natDegree_pow]; exact Nat.mul_le_mul_left j (fibre_cap x y hy hf 0))))
          (by rw [natDegree_pow]; exact Nat.mul_le_mul_left (2*a-j) (fibre_cap x y hy hf 1)))
    simp
  rw [zero_add,add_assoc,←Nat.add_mul]
  exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
end Tangent


end
end ProximityPrize.SubmissionBinaryLower.Pole48
