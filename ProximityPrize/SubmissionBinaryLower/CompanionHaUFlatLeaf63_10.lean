import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUFlat63_10 {rA rZ rU:ℤ}
 (hypS:0≤ 2-rA) (hyplift1cut1:4≤ rU-rZ+rA) (hyprZfrom:0≤rZ)
 (hypuA:rU≤0):False:=by
 linarith only[hypS,hyplift1cut1,hyprZfrom,hypuA]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
