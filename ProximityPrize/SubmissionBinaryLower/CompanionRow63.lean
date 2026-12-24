import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CompanionPriorRow63
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63q (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v):
 0≤ 23*k-9*l-20*s+7*a+5*d+2*o-7*(a%2)+89*i-13*b-4*R+5*H+6*w+9*P:=by
 exact row63q_from_prior r pr (row_q r pr) (row62q r pr)
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
