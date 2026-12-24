import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockEa63_4 {xr rD:ℤ}
 (hypC:0≤ -xr) (hypU:0≤ 2-rD) (hypg3:0≤ -4+xr+rD):False:=by
 linarith only[hypC,hypU,hypg3]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
