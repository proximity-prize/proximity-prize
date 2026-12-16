import ProximityPrize.SubmissionBinaryLower.FourthPoleShear48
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
open B6407OffPlaneTangent B6402MissedFibres Tangent47 B6407Prefix B6401KerDOrders B6401ListAndMCA
theorem shifted (Q:Tri K) (x:K) (y:K[X]) (z:K) :
    sd47 x y z Q=shiftBi x (y.eval z) (specialize Q z) := by
  rw [sd47,lineShiftHom_apply]
  exact seed_line_shift Q x y z

theorem solved (F:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X]) (d:ℕ)
    (lf:F.natDegree≤1) (df:contactDeriv F=0) (test:Sheared F x y Q d)
    (z:K) (hn:(fibre F x y 1).eval z ≠ 0)
    (fl:flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0) :
    OrdinaryOrder (sd47 x y z Q) d ∧ ∀P:K[X],P.eval x=y.eval z →
      evalContact (evalZContact F z) P=0 →
      (X-C x)^(2*d)∣(specialize Q z).eval P := by
  let A:=evalZContact F z
  have fd:A.natDegree≤1:=natDegree_map_le.trans lf
  have fl':(A.coeff 1)*dXBi (specialize Q z)=(A.coeff 0)*(specialize Q z).derivative :=
    (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
  have e:sd47 x y z (F.coeff 1)*dXBi (sd47 x y z Q)=
      sd47 x y z (F.coeff 0)*(sd47 x y z Q).derivative := by
    rw [sd_F,sd_F,shifted,(shiftD _ _ _).1,(shiftD _ _ _).2,←shiftBi_mul,←shiftBi_mul,fl']
  have dz:=sd_d F z df
  have H:=shifts47 A A x (y.eval z) 2 fd (fd.trans (by decide)) (by decide) dz dz
  dsimp only [A] at H
  rw [←sd_F,←sd_F] at H
  have t:=local47 _ _ _ d (by rw [sd_coeff];exact hn) H.1 H.2.1 H.2.2.1 e
    (by intro a b hab;rw [sd_coeff,sd_coeff];exact powerShear_eval _ _ _ _ _ z hn (test a b hab))
  refine ⟨t.1,?_⟩
  intro P fit onF
  let V:=P.comp (C x+X)-C (y.eval z)
  have v:V.eval 0=0:=by simp [V,eval_comp,fit]
  have aa : (A.coeff 0).eval P=(A.coeff 1).eval P*P.derivative := by
    have r:=resultant_on_witness A (X:ContactPoly K) P 1 fd (by simp) onF
    simp [resultant_deg1_char2, Finset.sum_range_succ,evalContact] at r
    exact r
  have eq:(sd47 x y z (F.coeff 0)).eval V=(sd47 x y z (F.coeff 1)).eval V*V.derivative := by
    rw [sd_F,sd_F,sd_e,sd_e,aa,mul_comp]
    simp [V,derivative_comp,A]
  have tv:=t.2 V v eq
  rw [shifted,sd_e] at tv
  have ts:=map_dvd (compRingHom (X-C x)) tv
  simp only [map_pow,coe_compRingHom,X_comp,comp_assoc,add_comp,C_comp,X_comp,
      add_sub_cancel,comp_X] at ts
  exact ts
end Tangent


end
end ProximityPrize.SubmissionBinaryLower.Pole48
