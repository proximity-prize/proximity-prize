import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_20 {k l s a d o z i b yy R H v g e m xr yr rA rE rF W rU:ℤ}
 (hypA:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypBOOST:b≤0)
 (hypE:0≤ g) (hypI:0≤ a-z) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa7:0≤ xr-rE) (hypb1:0≤ 1-e)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypf1:0≤ -4-yr+rF) (hypg8:0≤ 2-rF) (hypj3:0≤ rE)
 (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e):False:=by
 rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypBOOST,hypE,hypI,hypM,hypS,hypV,hypa1,hypa2,hypa7,hypb1,hypc2,hypc5,hypd0,hypf1,hypg8,hypj3,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx]};{linarith only[hypA,hypa1,hypc2,hypf1,hypg8]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
