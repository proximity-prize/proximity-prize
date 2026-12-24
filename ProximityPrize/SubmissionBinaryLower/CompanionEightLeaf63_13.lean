import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEight63_13 {b:ℤ}
 (hypC:0≤ -1+b) (hypc:0≤ -b):False:=by
 linarith only[hypC,hypc]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
