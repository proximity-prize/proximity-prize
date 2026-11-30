import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

/-- The actual flat Wronskian and its flat product with the odd part
give the ratio and the flat odd part in the native fraction field. -/
theorem native_flat_wronskian_ratio {D : KerD45Data} (q : K[X])
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0) (qn : q≠0) :
    let f := nativeBetaCoefficient D
    let O := rationalOdd f
    ∃ L : E, planeMap q=O*L^2 ∧
      planeMap (C (Ndom.coeff 1))*f=O^2*(planeMap Ndom+L^4) ∧
      rationalDerivative O=0 := by
  let f := nativeBetaCoefficient D
  let O := rationalOdd f
  have pq : rationalDerivative (planeMap q*O)=0 := productFlat
  obtain ⟨h,hv⟩ := (rational_derivative_eq_zero_iff_square (planeMap q*O)).mp pq
  let L := h/O
  have Lr : planeMap q=O*L^2 := by
    unfold L
    have On' : O≠0 := On
    rw [div_pow,←mul_div_assoc,←hv,eq_div_iff (pow_ne_zero _ On')]
    ring
  have fr : planeMap (C (Ndom.coeff 1))*f=O^2*(planeMap Ndom+L^4) := by
    have e := native_general_q_squared q q2
    change (planeMap q)^2=planeMap (C (Ndom.coeff 1))*f+planeMap Ndom*O^2 at e
    rw [Lr,mul_pow,←pow_mul] at e
    linear_combination -e-(planeMap Ndom*O^2)*CharTwo.two_eq_zero (R:=E)
  have qN : planeMap q≠0 := fun z => qn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  have oflat : rationalDerivative O=0 := by
    rw [rationalDerivative_mul,rationalDerivative_algebraMap,qFlat,map_zero,zero_mul,zero_add] at pq
    exact (mul_eq_zero.mp pq).resolve_left qN
  exact ⟨L,Lr,fr,oflat⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
