import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_50 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rE rF W rZ rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb6:0≤ -1-d∨0≤ d) (hypc5:0≤ l-2*s+o)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypj3:0≤ rE) (hypk3:0≤ rF)
 (hypl9:0≤ rB) (hyplift28cut1:0≤ R-T+uu-rU) (hyplift5cut1:rU-rB-rE≤ 0∨4≤ rU-rB-rE)
 (hypn:0≤ -4+yy-g+rA) (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2)
 (hyprUfrom:0≤rU) (hyprZend:rZ≤2) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hypuA:0≤rU+2*W) (hypuB:zz-rZ≤2*W+uu) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypy with hypy|hypy;{rcases hyph6 with hyph6|hyph6;{rcases hypf4 with hypf4|hypf4;{rcases hypf with hypf|hypf|hypf;{linarith only[hypBOOST,hypE,hypF0,hypI,hypL,hypM,hypQ,hypS,hypV,hypb0,hypc5,hypf,hypf4,hypf6,hyph,hyph6,hyplift28cut1,hypn,hypp,hyprUfrom,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypBOOST,hypE,hypF0,hypI,hypL,hypM,hypQ,hypS,hypV,hypb0,hypb1,hypc5,hypf,hypf4,hypf6,hyph,hyph6,hyplift28cut1,hypn,hyprUfrom,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypBOOST,hypF0,hypI,hypL,hypM,hypQ,hypS,hypV,hypb0,hypb1,hypc5,hypf,hypf4,hypf6,hyph,hyph6,hyplift28cut1,hypn,hypp,hyprUfrom,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypBOOST,hypE,hypF,hypF0,hypI,hypM,hypS,hypV,hypW,hypb0,hypb1,hypc5,hypf1,hypf4,hypf6,hypg0,hyph,hyph6,hypk3,hypn,hyprZend,hyptargetBad,hypuB,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypS,hypV,hypW,hypb0,hypb1,hypc5,hypf1,hypf6,hypg0,hyph,hyph6,hypk3,hypn,hyprZend,hyptargetBad,hypuB,hypx,hypy]}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypS,hypV,hypa2,hypb1,hypb6,hypc5,hypf6,hypg0,hyph,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypx,hypy]};{rcases hyplift5cut1 with hyplift5cut1|hyplift5cut1;{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypS,hypV,hypa5,hypb0,hypb1,hypb6,hypc5,hypf6,hypg0,hyph,hyplift28cut1,hypn,hyprUend,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypj3,hypl9,hyplift5cut1,hyprUend]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
