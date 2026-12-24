import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_30 {k l s a d o z i b yy R H T v g e m xr uu rA rE W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypI:0≤ a-z) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa7:0≤ xr-rE)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypc5:0≤ -s∨0≤ l-2*s+o)
 (hypd3:0≤ i) (hypj3:0≤ rE) (hyplift28cut1:R-T+uu-rU≤ -4)
 (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e):False:=by
 rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypBOOST,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypa7,hypc5,hypd3,hypj3,hyplift28cut1,hypp,hyprUend,hypt,hyptargetBad,hypuA]};{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa1,hypa2,hypa7,hypb0,hypb1,hypc5,hypj3,hyplift28cut1,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa1,hypa2,hypa7,hypb1,hypc5,hypj3,hyplift28cut1,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
