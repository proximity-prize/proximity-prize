import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open B6407ExteriorNative Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem first_wronskian41 (A : NativeAlphaData s p q R T) :
    planeMap Ndom*A.P^2+planeMap A.Y*A.Q^2=A.layer.next*(planeMap A.G)^4 := by
  have der₄ (p : K[X]) : (p^4).derivative=0 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
    exact CharTwo.add_self_eq_zero _
  have der₂ (p : K[X]) : (p^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm (derivative p) p]
    exact CharTwo.add_self_eq_zero _
  have der : A.Y.derivative=A.layer.den^4 := by
    change (alphaY (C A.eta) A.layer.num A.layer.den).derivative=_
    simp only [alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
  have loc : planeMap Ndom*(planeMap A.layer.den)^4=
      (planeMap (C A.gamma))^4*planeMap A.Y+(planeMap A.G)^4 := by
    have h : Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4 := A.layer.locator
    simpa only [map_mul,map_add,map_pow] using congrArg planeMap h
  change planeMap Ndom*rationalDerivative (A.layer.next*planeMap A.Y)+
    planeMap A.Y*rationalDerivative (planeMap Ndom*A.layer.next)=_
  rw [rationalDerivative_mul,rationalDerivative_mul,rationalDerivative_algebraMap,
      rationalDerivative_algebraMap,der,locator_structure.1,←A.gamma_eq,C_pow,map_pow,map_pow]
  linear_combination A.layer.next*loc+(planeMap Ndom*planeMap A.Y*rationalDerivative A.layer.next+
    A.layer.next*planeMap A.Y*(planeMap (C A.gamma))^4)*CharTwo.two_eq_zero (R:=E)

theorem first_min41 (A : NativeAlphaData s p q R T) (x : L)
    (fn : ext A.layer.next≠0) (gn : ext (planeMap A.G)≠0)
    (mn : ext (planeMap Ndom)≠0) (yn : ext (planeMap A.Y)≠0)
    (pn : ext A.P≠0) (qn : ext A.Q≠0) :
    min (ord x (ext A.P)) (ord x (ext A.Q)) ≤
      ord x (ext A.layer.next)/2+2*ord x (ext (planeMap A.G)) := by
  have hi := congrArg ext A.first_wronskian41
  simp only [map_add,map_mul,map_pow] at hi
  have low := min_le_ord_add x (mul_ne_zero mn (pow_ne_zero 2 pn)) (mul_ne_zero yn (pow_ne_zero 2 qn))
    (hi.symm ▸ mul_ne_zero fn (pow_ne_zero _ gn))
  rw [hi,ord_mul _ fn (pow_ne_zero _ gn),ord_mul _ mn (pow_ne_zero _ pn),ord_mul _ yn (pow_ne_zero _ qn),
      ord_pow _ gn,ord_pow _ pn,ord_pow _ qn] at low
  have m : 0 ≤ ord x (ext (planeMap Ndom)) := by rw [extended_polynomial_order]; positivity
  have y : 0 ≤ ord x (ext (planeMap A.Y)) := by rw [extended_polynomial_order]; positivity
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
