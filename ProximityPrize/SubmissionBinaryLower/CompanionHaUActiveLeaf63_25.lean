import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_25 {a d o i e m:ℤ}
 (hypBOOST:1≤a∧m≤0) (hypa2:0≤ -a-2*d+3*o+i) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d) (hypp:0≤ 1+2*d-o) (hypx:0≤ -i+e):False:=by
 linarith only[hypBOOST,hypa2,hypb1,hypb6,hypp,hypx]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
