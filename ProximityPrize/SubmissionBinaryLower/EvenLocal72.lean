import ProximityPrize.SubmissionBinaryLower.EvenMid72
import ProximityPrize.SubmissionBinaryLower.EvenHigh72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
variable {i b v k r e w a g c D:ℤ}
theorem even_low72 (h:EvenSlot72 true i b v k r e w a g c D):
  53*v-49*i-5*b≤28*k+15*r-21*w-12*e+5*(a-a%2)+7*c+16*(if 0<g then e else 0)-5*g+40*D:=by
  have t:=even_mid72 h
  have ne:=h.1.toSite.en
  split_ifs at * <;> omega
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
