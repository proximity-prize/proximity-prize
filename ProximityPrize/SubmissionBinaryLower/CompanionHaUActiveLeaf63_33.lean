import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHaUActive63_33 {k l s a d o z i b yy R H T v g m xr yr uu zz rA rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i) (hypa5:0≤ -a+o-2*R+T+2*g-uu)
 (hypb6:0≤ -1-d∨0≤ d) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ -s) (hypd0:0≤ z) (hypd3:0≤ i)
 (hypf1:0≤ -4-yr+rF∨0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr) (hypf6:0≤ 2*a+2*i+4*R+m)
 (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF) (hypk3:0≤ rF)
 (hyplift17cut2:yr-uu-rF+rU≤ 0) (hyplift28cut1:R-T+uu-rU≤ -4∨0≤ R-T+uu-rU) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:uu≤zz) (hypuA:0≤rU+2*W)
 (hypw5:0≤ -4-2*R+2*T-yr+rF∨0≤ 2*R-2*T+yr-rF) (hypy:0≤ yr-uu):False:=by
 rcases hypf4 with hypf4|hypf4;{rcases hypn with hypn|hypn;{rcases hypf1 with hypf1|hypf1;{rcases hypw5 with hypw5|hypw5;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hyptargetBad,hypuA,hypw5,hypy]};{linarith only[hypB,hypF0,hypI,hypL,hypS,hypV,hypa5,hypc5,hypd0,hypd3,hypf1,hyplift17cut2,hypn,hypp,hyptargetBad,hypuA,hypw5]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypI,hypM,hypS,hypV,hypa2,hypc5,hypd0,hypd3,hypf1,hypf4,hypf6,hypk3,hyplift17cut2,hypn,hypp,hyptargetBad,hypuA,hypy]}};{rcases hypf1 with hypf1|hypf1;{rcases hypw5 with hypw5|hypw5;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypV,hypa2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hypuA,hypw5,hypy]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypV,hypa2,hypa5,hypb6,hypc2,hypc5,hypd0,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hypq,hypt,hyptargetBad,hypuA,hypw5]};{linarith only[hypB,hypF0,hypI,hypL,hypM,hypV,hypa5,hypb6,hypc2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg5,hypg8,hyplift17cut2,hypn,hypq,hypt,hyptargetBad,hypuA,hypw5]}}};{linarith only[hypB,hypBOOST,hypF0,hypI,hypL,hypM,hypQ,hypV,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypf6,hypk3,hyplift17cut2,hypn,hypp,hyptargetBad,hyptu1,hypuA]}}};{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc5,hypd0,hypd3,hypf4,hypg8,hyplift17cut2,hyplift28cut1,hypp,hypt,hyptargetBad,hypuA,hypy]};{rcases hypn with hypn|hypn;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypS,hypV,hypa5,hypc5,hypd0,hypd3,hypf4,hypf6,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA]};{rcases hypf1 with hypf1|hypf1;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypV,hypa2,hypc2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hypq,hypt,hyptargetBad,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypL,hypM,hypQ,hypV,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypf6,hyplift17cut2,hypn,hypp,hyptargetBad,hyptu1,hypuA]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
