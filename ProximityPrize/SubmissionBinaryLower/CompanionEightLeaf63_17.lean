import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_17 {d o g:ℤ}
 (hypa2:0≤ -g) (hypj:0≤ -1+g∧0≤ -1-2*d+o):False:=by
 linarith only[hypa2,hypj]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
