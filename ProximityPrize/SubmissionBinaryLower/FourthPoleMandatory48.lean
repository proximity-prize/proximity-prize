import ProximityPrize.SubmissionBinaryLower.FourthPoleDivide48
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
open B6402MissedFibres Tangent47
namespace Mandatory
structure Center (R:K[X]) (A B:K[X][X]) (F:ContactPoly (Polynomial K)) (z:K) (P:K[X]) : Prop where
  cop : IsCoprime R (B.map (evalRingHom z))
  center : R∣A.map (evalRingHom z)-B.map (evalRingHom z)*P
  hf : R∣((evalZContact F z).coeff 1).eval P
  unit : IsCoprime R (((evalZContact F z).coeff 1).eval P).derivative
  contact : ((evalZContact F z).coeff 0).eval P=((evalZContact F z).coeff 1).eval P*P.derivative

theorem gate (R:K[X]) (F:ContactPoly (Polynomial K)) (A B:K[X][X])
    (n J top H:ℕ)
    (mon:Monic R) (ac:Cap A H) (bc:Cap B H)
    (z:Fin (top+J*H+1)↪K) (pc:∀i,∃P,Center R A B F (z i) P) :
    ∃T:Tri K →ₗ[K] (Fin (top+J*H+1)×Box n R.natDegree→ K),
      ∀Q:Tri K,
      F.natDegree≤1 → contactDeriv F=0 →
      (∀w:K,flow ((evalZContact F w).coeff 0) ((evalZContact F w).coeff 1) (specialize Q w)=0) →
      Q.natDegree≤ J → (∀i,Cap (Q.coeff i) top) →
      T Q=0 → ∀w:K,∀p:K[X],Center R A B F w p →
        Order R (taylor p (specialize Q w)) (2*n) := by
  let P:=fun i=> (pc i).choose
  have Cn (i):Center R A B F (z i) (P i):=(pc i).choose_spec
  refine ⟨LinearMap.pi (fun i:Fin (top+J*H+1)×Box n R.natDegree =>
    (LinearMap.proj i.2).comp ((record R n).comp
      ((translated (P i.1)).comp (Fixed.specL (z i.1))))),?_⟩
  intro Q fd df fl qd qc zero w p hp
  refine mix z Q A B J (2*n) top H qc ac bc qd (by simp) R P
    (fun i=>(Cn i).cop) (fun i=>(Cn i).center) ?_ w p hp.cop hp.center
  intro i
  exact local_order R (P i) (evalZContact F (z i)) _ _
    (natDegree_map_le.trans fd) (sd_d _ _ df) (Cn i).contact (fl _) mon
    (Cn i).hf (Cn i).unit (funext fun b=>congrFun zero (i,b))

theorem Order.dvd (R:K[X]) (P:K[X]) (Q:BiPoly K) (m:ℕ)
    (ord:Order R (taylor P Q) m) : R^m∣Q.eval P := by
  simpa only [Nat.sub_zero,taylor_apply,coeff_zero_eq_eval_zero,eval_comp,
    eval_add,eval_X,eval_C,zero_add] using ord 0
end Mandatory


end
end ProximityPrize.SubmissionBinaryLower.Pole48
