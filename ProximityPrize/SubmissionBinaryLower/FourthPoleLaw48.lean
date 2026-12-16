import ProximityPrize.SubmissionBinaryLower.FourthPoleTangent48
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
open B6402MissedFibres Tangent47 B6407Prefix B6401KerDOrders B6401ListAndMCA
theorem lift [Fintype K] (F:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X])
    (q H top d:ℕ)
    (lf:F.natDegree≤1) (df:contactDeriv F=0) (test:Sheared F x y Q d)
    (hy:y.natDegree≤ q) (hf:mixed q F≤ H)
    (zz:∀j i,(((lineShiftHom x y Q).coeff j).coeff i).natDegree≤ top)
    (fl:∀z:K,flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
    (room:top+H< Fintype.card K)
    (hn:fibre F x y 1≠0) : OrdGE Q x y d := by
  intro i j ij
  let a:= ((lineShiftHom x y Q).coeff j).coeff i
  suffices h : a*fibre F x y 1=0 from (mul_eq_zero.mp h).resolve_right hn
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
  · intro z
    rw [id_eq,eval_mul]
    by_cases hz:(fibre F x y 1).eval z=0
    · rw [hz,mul_zero]
    have o:=(solved F Q x y d lf df test z hz (fl z)).1 i j ij
    simp only [sd47,coeff_map,coe_mapRingHom,coe_evalRingHom] at o
    exact mul_eq_zero_of_left o _
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add (zz j i) (fibre_cap x y hy hf 1)).trans_lt room)

theorem slope_unit (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
    (z:K) (P:K[X]) (fit:P.eval x=y.eval z) (hn:(fibre F x y 1).eval z≠0) :
    IsCoprime (X-C x) (((evalZContact F z).coeff 1).eval P) := by
  let A:=evalZContact F z
  let V:=P.comp (C x+X)-C (y.eval z)
  have v:V.eval 0=0:=by simp [V,eval_comp,fit]
  refine (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ?_)
  change ((A.coeff 1).eval P).eval x≠0
  have r:=congrArg (fun p:K[X]=>p.eval 0) (sd_e x (y.eval z) P (A.coeff 1))
  change ((shiftBi x _ (A.coeff 1)).eval V).eval 0=_ at r
  have b (R:BiPoly K) : (R.eval V).eval 0=(R.map (evalRingHom 0)).eval (V.eval 0) :=
    (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) V).symm
  rw [b,v,←coeff_zero_eq_eval_zero,
    coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
  unfold A at r ⊢
  rw [←r,←sd_F,sd_coeff]
  exact hn

theorem fitted (F G:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X]) (z:K)
    (s d:ℕ) (P W t:K[X]) (lf:F.natDegree≤1) (lg:G.natDegree≤ s)
    (df:contactDeriv F=0) (test:Sheared F x y Q d)
    (fl:flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
    (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
    (tn:t≠0) (we:evalContact (evalZContact G z) P=t^(4*s)*W)
    (hit:P.eval x=y.eval z) (hn:(fibre F x y 1).eval z≠0) (onF:evalContact (evalZContact F z) P=0) :
    (X-C x)^(2*d)∣W := by
  have ord:=(solved F Q x y d lf df test z hn fl).2 P hit onF
  have e:=resultant_on_witness (evalZContact F z) (evalZContact G z) P s
    (natDegree_map_le.trans lf) (natDegree_map_le.trans lg) onF
  rw [←spec_res,spec_multiple _ _ _ _ eq,eval_mul,eval_C,we,mul_left_comm _ (t^(4*s))] at e
  have q:=mul_left_cancel₀ (pow_ne_zero _ tn) e
  rw [q] at ord
  exact (slope_unit F x y z P hit hn).pow.dvd_of_dvd_mul_left ord
end Tangent


end
end ProximityPrize.SubmissionBinaryLower.Pole48
