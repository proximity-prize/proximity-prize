import ProximityPrize.SubmissionBinaryLower.FourthABOdd48
import ProximityPrize.SubmissionBinaryLower.FourthABPole48
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}

theorem jet_deriv50 {A B H:K[X]} (tn:t≠0) (cp:IsCoprime t H)
    (pa:t^2∣(t*H*A).derivative) (pb:t^2∣(t*H*B).derivative):t∣(A*B).derivative:=by
  apply cp.dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left tn).mp
  rw [←pow_two,show t*(H*(A*B).derivative) =
      B*(t*H*A).derivative+A*(t*H*B).derivative by
    simp only [derivative_mul]
    linear_combination -(t.derivative*H+t*H.derivative)*A*B*CharTwo.two_eq_zero (R:=K[X])]
  exact dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _)

theorem jet_base50 {A B F H:K[X]} (tn:t≠0) (cp:IsCoprime t H)
    (pa:t^2∣(t*H*A).derivative) (pb:t^2∣(t*H*B).derivative) (pc:t^2∣(t*H*F).derivative):
    t^2∣base A B F:=by
  exact dvd_add (pow_dvd_pow_of_dvd (jet_deriv50 tn cp pa pc) 2)
    (by rw [pow_two];exact mul_dvd_mul (jet_deriv50 tn cp pa pb) (jet_deriv50 tn cp pb pc))

theorem jet_mix50 {A B F H L m n:K[X]} (l:K[X]) (cp:IsCoprime t H)
    (pm:t∣H*m+L*F) (pn:t∣H*n+L*B) (pz:t∣L*A):
    t^2∣A*mix A B F (t*l) m n:=by
  obtain ⟨U,pu⟩:=pm
  obtain ⟨V,pv⟩:=pn
  obtain ⟨Z₀,hz⟩:=pz
  have pm:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
  have pn:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
  have num:H^2*(A*mix A B F (t*l) m n)=A*mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
  have cy:IsCoprime (t^2) (H^2):=cp.pow_left.pow_right
  apply cy.dvd_of_dvd_mul_left
  rw [num,pm,pn,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
    t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
    show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
  refine ⟨A*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
    Z₀*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
  linear_combination t*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U))*hz +
    A*F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])

theorem jet_op50 {A H J:K[X]} (κ:K[X]) (tn:t≠0) (cp:IsCoprime t H)
    (pa:t^2∣(t*H*A).derivative) (pj:t^2∣A*J):t^2∣op A κ J:=by
  obtain ⟨W,hw⟩:=pa
  obtain ⟨Z₀,hz⟩:=pj
  have h2:=congrArg (fun x:K[X]=>x^2) hw
  simp only [derivative_mul,add_pow_char _ _ 2,mul_pow] at h2
  have sq:L κ (t^2)=t.derivative^2:=by rw [L,hasse2_square,derivative_square,mul_zero,add_zero]
  have cy:IsCoprime (t^2) (H^2):=cp.pow_left.pow_right
  apply cy.dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp
  rw [Span47.Square.op_L47,hz,Span47.delta_product,sq,derivative_square,zero_mul,add_zero]
  refine ⟨H^2*A*L κ Z₀+J*W^2+A*H.derivative^2*Z₀,?_⟩
  linear_combination J*h2-A*(t.derivative^2*H^2+t^2*H.derivative^2)*hz-
    t^4*A*H.derivative^2*Z₀*CharTwo.two_eq_zero (R:=K[X])

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
