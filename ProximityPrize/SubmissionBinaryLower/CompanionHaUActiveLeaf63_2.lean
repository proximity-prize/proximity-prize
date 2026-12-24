import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_2 {xr rE:ℤ}
 (hypa3:0≤ 2-rE) (hypa7:0≤ -4-xr+rE) (hypf4:0≤ xr):False:=by
 linarith only[hypa3,hypa7,hypf4]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
