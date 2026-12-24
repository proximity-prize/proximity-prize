import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_43 {k l s a d o z i b yy R H T v g e xr yr uu zz rA rF W rU:ℤ}
 (hypB:0≤ H) (hypE:0≤ g) (hypF0:0≤ i-b)
 (hypI:0≤ a-z) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ -s∨0≤ l-2*s+o) (hypd0:0≤ z) (hypd3:0≤ i)
 (hypf1:0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypk3:0≤ rF) (hyplift28cut1:R-T+uu-rU≤ -4)
 (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:yr≤zz) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e):False:=by
 rcases hypc5 with hypc5|hypc5;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]};{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA]}};{linarith only[hypB,hypE,hypF0,hypI,hypQ,hypS,hypV,hypa2,hypb0,hypb1,hypc4,hypc5,hypf1,hypg0,hyph,hypk3,hyplift28cut1,hypp,hyprUend,hyptargetBad,hyptu1,hypuA,hypx]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
