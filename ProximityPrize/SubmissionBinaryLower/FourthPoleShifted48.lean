import ProximityPrize.SubmissionBinaryLower.FourthPoleEuler48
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
namespace Mandatory
open Tangent47 B6402MissedFibres
def translated (P:K[X]) : BiPoly K →ₗ[K] BiPoly K where
  toFun Q:=taylor P Q
  map_add' Q V:=by rw [map_add]
  map_smul' c Q:=by
    simp only [taylor_apply,RingHom.id_apply,Algebra.smul_def]
    change (C (C c)*Q).comp _ = C (C c)*_
    rw [mul_comp,C_comp]

theorem local_order (R P:K[X]) (F:ContactPoly K) (Q:BiPoly K) (n:ℕ)
    (lf:F.natDegree≤1) (df:contactDeriv F=0)
    (onF:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative)
    (fl:flow (F.coeff 0) (F.coeff 1) Q=0)
    (m:Monic R) (hf:R∣(F.coeff 1).eval P) (cop:IsCoprime R ((F.coeff 1).eval P).derivative)
    (test:record R n (taylor P Q)=0) : Order R (taylor P Q) (2*n) := by
  let f:=F.coeff 0
  let h:=F.coeff 1
  let Z₁:=X+C P
  have inv : dXBi h+f.derivative=0:=by
    simpa [h,f,coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 1) df
  have fy:f.derivative=dXBi h:=(eq_neg_of_add_eq_zero_right inv).trans (CharTwo.neg_eq _)
  have hy : h.derivative=0 := by
    have e:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
    have z:dXBi (0:BiPoly K)=0:=by ext j; simp [coeff_dXBi]
    simpa [h,coeff_contactDeriv,e,z] using congrArg (fun p:ContactPoly K=>p.coeff 2) df
  have e0 (G:BiPoly K): (G.comp Z₁).coeff 0=G.eval P := by
    rw [coeff_zero_eq_eval_zero,eval_comp]
    simp [Z₁]
  let hs:=h.comp Z₁
  let fs:=f.comp Z₁+hs*C P.derivative
  have gen : fs.derivative=dXBi hs := by
    unfold fs hs
    rw [derivative_add,derivative_mul,derivative_C,mul_zero,add_zero,derivative_comp,
      derivative_comp,hy,zero_comp,mul_zero,zero_mul,add_zero,fy,dcomp,hy,zero_comp,zero_mul,add_zero]
    simp [Z₁]
  have lift : h*dXBi Q=f*Q.derivative :=
    (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
  have ge : hs*dXBi (taylor P Q)=fs*(taylor P Q).derivative := by
    have hZ:dXBi Z₁=C P.derivative:=by rw [show Z₁=X+C P from rfl,dXBi_add,dxX,dxC,zero_add]
    have zY:Z₁.derivative=1:=by simp [Z₁]
    unfold fs hs
    rw [taylor_apply,dcomp,derivative_comp,hZ,zY,one_mul,mul_add,←mul_comp,lift,mul_comp]
    ring
  have hc:hs.coeff 0=h.eval P:=e0 h
  refine euler hs fs (taylor P Q) R n ge ?_ ?_ (by rw [hc];exact hf) (by rw [hc];exact cop) m test
  · rw [show fs=f.comp Z₁+hs*C P.derivative from rfl,coeff_add,coeff_mul_C,e0,hc]
    change (F.coeff 0).eval P+(F.coeff 1).eval P*P.derivative=0
    rw [onF,CharTwo.add_self_eq_zero]
  · have hh:=congrArg (fun W:BiPoly K=>W.coeff 0) gen
    simpa only [coeff_dXBi,coeff_derivative,Nat.cast_zero,zero_add,mul_one] using hh
end Mandatory


end
end ProximityPrize.SubmissionBinaryLower.Pole48
