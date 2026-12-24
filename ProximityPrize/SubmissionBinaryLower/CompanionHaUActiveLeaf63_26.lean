import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_26 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb6:0≤ d) (hypc1:0≤ -yr)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s)
 (hypd0:0≤ z) (hypd3:0≤ i) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypg1:0≤ -a+z∨0≤ -2+a-z) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:uu≤zz) (hypuA:0≤rU+2*W)
 (hypx:0≤ -i+e):False:=by
 rcases hypn with hypn|hypn;{rcases hyph6 with hyph6|hyph6;{rcases hypf4 with hypf4|hypf4;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypa2,hypb0,hypb1,hypb6,hypc1,hypc2,hypc5,hypf4,hyph6,hypq,hyprUend,hyptargetBad,hypuA,hypx]};{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypa2,hypb0,hypb1,hypb6,hypc1,hypc2,hypc5,hypf4,hyph6,hypq,hyprUend,hyptargetBad,hypuA,hypx]}};{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypS,hypV,hypa2,hypb6,hypc1,hypc2,hypc5,hypd3,hypf4,hyph6,hypn,hypq,hyprUend,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypS,hypV,hypa2,hypb6,hypc1,hypc2,hypc5,hypd3,hypf4,hyph6,hypn,hypq,hyprUend,hyptargetBad,hypuA]}}};{rcases hyph6 with hyph6|hyph6;{rcases hypf4 with hypf4|hypf4;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypa2,hypb0,hypb1,hypb6,hypc1,hypc2,hypc5,hypf4,hyph6,hypq,hyprUend,hyptargetBad,hypuA,hypx]};{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypa2,hypb0,hypb1,hypb6,hypc1,hypc2,hypc5,hypf4,hyph6,hypq,hyprUend,hyptargetBad,hypuA,hypx]}};{rcases hypg1 with hypg1|hypg1;{linarith only[hypB,hypBOOST,hypE,hypF0,hypV,hypa2,hypb6,hypc1,hypc2,hypc5,hypd3,hypg1,hyph6,hypn,hypq,hyprUend,hypt,hyptargetBad,hypuA]};{linarith only[hypB,hypE,hypF0,hypL,hypQ,hypV,hypa2,hypb6,hypc4,hypc5,hypd0,hypd3,hypg1,hyph6,hypn,hyprUend,hypt,hyptargetBad,hyptu1,hypuA]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
