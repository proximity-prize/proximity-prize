import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_23 {rB rE rU:ℤ}
 (hypj3:0≤ rE) (hypl9:0≤ rB) (hyplift5cut1:4≤ rU-rB-rE)
 (hyprUend:rU≤2):False:=by
 linarith only[hypj3,hypl9,hyplift5cut1,hyprUend]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
