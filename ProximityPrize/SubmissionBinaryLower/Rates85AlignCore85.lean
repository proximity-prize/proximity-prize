import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsAlignPay73
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
set_option autoImplicit false
set_option maxHeartbeats 70000000
variable {k r e w a H c b v i p T u z L xT:ℤ}


theorem ufO (h:uba k r e w a H 0 c b v i p T u z L xT)
 (ht:T≤0) (hk:a-2*w+1≤k):
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) ∧ (a≤1 ∨ 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*(1-e)+v-2*i))) ∨
 ((0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) ∧ (a≤1 ∨ (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(2*(1-e)+r+1-2*w)))) ∨
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) ∧ (a≤1 ∨ 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a+20*(3*r-2*a+2*(1-e)-e+1))) ∨
 (0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) ∧ (a≤1 ∨ 0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8))) ∨
 (0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16) ∧ (a≤1 ∨ 0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+21+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16))):=by
 by_cases ab:a≤1
 ·rcases h.zero67 with h0|h0|h0|h0|h0|h0|h0
  ·omega
  ·omega
  ·exact .inl ⟨h0,.inl ab⟩
  ·exact .inr (.inl ⟨h0,.inl ab⟩)
  ·exact .inr (.inr (.inl ⟨h0,.inl ab⟩))
  ·exact .inr (.inr (.inr (.inl ⟨h0,.inl ab⟩)))
  ·exact .inr (.inr (.inr (.inr (⟨h0,.inl ab⟩))))
 rcases h.ucM with h0|h0|h0|h0|h0|h0|h0|h0
 ·omega
 ·omega
 ·contradiction
 ·exact .inl ⟨by omega,.inr h0⟩
 ·exact .inr (.inl ⟨by omega,.inr h0⟩)
 ·exact .inr (.inr (.inl ⟨by omega,.inr h0⟩))
 ·exact .inr (.inr (.inr (.inl ⟨by omega,.inr h0⟩)))
 ·exact .inr (.inr (.inr (.inr (⟨by omega,.inr h0⟩))))
end ProximityPrize.SubmissionBinaryLower.ube.ubf.uba
end ProofsAlignPay73
