import ProximityPrize.SubmissionBinaryLower.NativeAlphaAssembly6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 5600

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

noncomputable def secondG (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : K[X] :=
  alphaG (C A.gamma) A.nu B.num B.den

noncomputable def cross (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : K[X] :=
  A.layer.num*B.den+B.num*A.layer.den

noncomputable def secondPhi (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap B.den*R+planeMap (A.secondG B)*T

theorem cross_locator (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    C A.gamma*A.cross B=A.G*B.den+A.secondG B*A.layer.den := by
  unfold cross G secondG alphaG
  linear_combination -(A.nu*A.layer.den*B.den)*CharTwo.two_eq_zero (R:=K[X])

theorem cross_eq (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    A.P=B.next*(planeMap (A.cross B))^2 :=
  alpha_second_cross A.layer B

theorem phi_ne (A : NativeAlphaData s p q R T) (r : K[X]) (p0 : s.P0≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) : A.phi≠0 := by
  intro zero
  apply native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [A.shifted_eq r p2 q2 r2 normal,zero,zero_pow (by decide),mul_zero]

theorem common_companion_of_secondPhi_zero (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (h : A.secondPhi B=0) :
    ∃ U : E, R=planeMap (A.secondG B)*U ∧ T=planeMap B.den*U ∧
      A.phi=planeMap (C A.gamma)*planeMap (A.cross B)*U := by
  have zd : planeMap B.den≠0 := fun e => B.den_ne
    (IsFractionRing.injective K[X] E (by simpa [planeMap] using e))
  let U := T/planeMap B.den
  have t : T=planeMap B.den*U := (mul_div_cancel₀ _ zd).symm
  have r₀ : planeMap B.den*R=planeMap (A.secondG B)*T :=
    (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  have rr : R=planeMap (A.secondG B)*U := by
    unfold U
    rw [←mul_div_assoc]
    exact (eq_div_iff zd).mpr ((mul_comm _ _).trans r₀)
  have eq := congrArg planeMap (A.cross_locator B)
  simp only [map_add,map_mul] at eq
  refine ⟨U,rr,t,?_⟩
  unfold phi
  linear_combination planeMap A.layer.den*rr+planeMap A.G*t-U*eq

theorem cross_ne_of_secondPhi_zero (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (h : A.secondPhi B=0) (ph : A.phi≠0) : A.P≠0 := by
  obtain ⟨U,_,_,eq⟩ := A.common_companion_of_secondPhi_zero B h
  intro pz
  have pz := (A.cross_eq B).symm.trans pz
  have w : planeMap (A.cross B)=0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp pz).resolve_left B.next_ne)
  apply ph
  rw [eq,w,mul_zero,zero_mul]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
