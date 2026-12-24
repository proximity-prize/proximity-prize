import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_2 {k l s a d o z i yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l+2*i)
 (hypa2:0≤ -a-2*d+3*o+i) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypd3:0≤ i)
 (hype4:0≤ m) (hypf4:0≤ xr-yr) (hypg1:0≤ -a+z∨0≤ -2+a-z)
 (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (hypk8:0≤ -4-3*R-T) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypt:0≤ yy) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypg1 with hypg1|hypg1;{rcases hypn with hypn|hypn;{rcases hyph3 with hyph3|hyph3;{rcases hypb6 with hypb6|hypb6;{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypL,hypQ,hypa1,hypa2,hypb1,hypb6,hypc0,hypc1,hypf4,hyph3,hypk8,hypp,hypx,hypy]};{linarith only[hypE,hypQ,hypa1,hypa2,hypb1,hypb6,hypc1,hyph3,hypk8,hypp,hypx,hypy]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypE,hypM,hypQ,hypS,hypV,hypa1,hypb0,hypb1,hypb6,hypc1,hypc5,hypf4,hypg1,hyph3,hypk8,hypn,hyptargetBad,hypx,hypy]};{linarith only[hypE,hypM,hypQ,hypS,hypV,hypa1,hypb0,hypb1,hypb6,hypc1,hypc5,hypf4,hypg1,hyph3,hypk8,hypn,hyptargetBad,hypx,hypy]}}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypE,hypF,hypQ,hypS,hypa2,hypb0,hypb1,hypc1,hypc4,hypf4,hypg1,hyph3,hypk8,hypn,hypp,hypx,hypy]};{linarith only[hypE,hypF,hypQ,hypS,hypa2,hypb0,hypb1,hypc1,hypc4,hypg1,hyph3,hypk8,hypn,hypp,hypx,hypy]}}};{rcases hypb6 with hypb6|hypb6;{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypI,hypL,hypV,hypa1,hypa2,hypb1,hypb6,hypc0,hypc1,hypc5,hypk8,hypn,hypp,hypt,hyptargetBad,hypx]};{rcases hyph3 with hyph3|hyph3;{linarith only[hypE,hypQ,hypa1,hypa2,hypb1,hypb6,hypc1,hyph3,hypk8,hypp,hypx,hypy]};{rcases hypW with hypW|hypW;{linarith only[hypB,hypC,hypF,hypI,hypL,hypQ,hypV,hypW,hypa1,hypa2,hypb1,hypb6,hypc1,hypc4,hypc5,hype4,hyph3,hypk8,hypn,hypp,hypt,hyptargetBad,hypx,hypy]};{linarith only[hypF,hypQ,hypW,hypa2,hypb1,hypb6,hypc1,hypc4,hype4,hyph3,hypk8,hypp,hypt,hypx,hypy]}}}};{rcases hyph3 with hyph3|hyph3;{rcases hypW with hypW|hypW;{linarith only[hypM,hypQ,hypV,hypW,hypa1,hypb0,hypb6,hypc5,hypf4,hyph3,hypk8,hypn,hypt,hyptargetBad,hypy]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypM,hypQ,hypV,hypW,hypa1,hypb0,hypb1,hypb6,hypc1,hypc5,hype4,hypf4,hypg1,hyph3,hypk8,hypn,hypt,hyptargetBad,hypx,hypy]};{linarith only[hypM,hypQ,hypV,hypW,hypa1,hypb0,hypb1,hypb6,hypc1,hypc5,hype4,hypf4,hypg1,hyph3,hypk8,hypn,hypt,hyptargetBad,hypx,hypy]}}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypE,hypF,hypL,hypQ,hypV,hypa1,hypb0,hypb1,hypb6,hypc0,hypc1,hypc4,hypc5,hypf4,hypg1,hyph3,hypk8,hypn,hypt,hyptargetBad,hypx,hypy]};{linarith only[hypB,hypE,hypF,hypL,hypM,hypQ,hypV,hypa1,hypb0,hypb6,hypc1,hypc4,hypc5,hypf4,hypg1,hyph3,hypk8,hypn,hypt,hyptargetBad,hypy]}}}}};{linarith only[hypB,hypE,hypL,hypM,hypQ,hypS,hypV,hypa1,hypa2,hypb0,hypc5,hypd3,hypf4,hypg1,hypp,hypt,hyptargetBad,hypy]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
