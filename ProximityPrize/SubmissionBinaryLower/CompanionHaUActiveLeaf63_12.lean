import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_12 {k l s a d o z i b yy R H T v g e xr yr uu rA rB rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:b≤0) (hypE:0≤ g)
 (hypL:0≤ k+3*i+T) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i) (hypb1:0≤ 1-e)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc5:0≤ l-2*s+o)
 (hypcutxrPuuP4RNrBA1:xr+uu+4*R-rB≤ -4) (hypg8:0≤ 2-rF) (hyph6:0≤ k-2*z)
 (hyph9:0≤ 2-rB) (hyplift17cut2:yr-uu-rF+rU≤ 0) (hyplift28cut1:0≤ R-T+uu-rU)
 (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypu:0≤ -4+R-T) (hypuA:0≤rU+2*W)
 (hypx:0≤ -i+e):False:=by
 linarith only[hypB,hypBOOST,hypE,hypL,hypQ,hypS,hypV,hypa1,hypb1,hypc0,hypc2,hypc5,hypcutxrPuuP4RNrBA1,hypg8,hyph6,hyph9,hyplift17cut2,hyplift28cut1,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
