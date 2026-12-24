import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_38_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ -s∨0≤ l-2*s+o) (hypcutxrPuuP4RNrBA1:xr+uu+4*R-rB≤ -4∨0≤ xr+uu+4*R-rB) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF)
 (hypf4:0≤ xr-yr∨0≤ xr) (hypf6:0≤ 2*a+2*i+4*R+m) (hypg5:0≤ -2*d+o)
 (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph9:0≤ 2-rB)
 (hypk3:0≤ rF) (hypl9:0≤ rB) (hyplift17cut2:yr-uu-rF+rU≤ 0)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2)
 (hyprUfrom:0≤rU) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:uu≤zz) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-zz):False:=by
 rcases hypcutxrPuuP4RNrBA1 with hypcutxrPuuP4RNrBA1|hypcutxrPuuP4RNrBA1;{rcases hypc5 with hypc5|hypc5;{rcases hypf1 with hypf1|hypf1;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypy]};{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypI,hypL,hypQ,hypV,hypa2,hypb1,hypc0,hypc4,hypc5,hypcutxrPuuP4RNrBA1,hypf1,hypf6,hyph9,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypx]}};{rcases hypf4 with hypf4|hypf4;{rcases hypf1 with hypf1|hypf1;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypa2,hypb1,hypb6,hypc0,hypcutxrPuuP4RNrBA1,hypf1,hypf6,hyph9,hyplift17cut2,hypp,hyprUfrom,hypx]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypb6,hypc1,hypc5,hypf1,hypf4,hypf6,hyph,hyplift17cut2,hypn,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypb6,hypc1,hypc5,hypf1,hypf4,hypf6,hyph,hyplift17cut2,hypn,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]}}}};{rcases hypf1 with hypf1|hypf1;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypBOOST,hypa2,hypb1,hypb6,hypc0,hypcutxrPuuP4RNrBA1,hypf1,hypf6,hyph9,hyplift17cut2,hypp,hyprUfrom,hypx]};{rcases hypc1 with hypc1|hypc1;{rcases hypc3 with hypc3|hypc3;{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypE,hypF0,hypI,hypL,hypQ,hypV,hypa2,hypb0,hypb6,hypc0,hypc1,hypc3,hypc5,hypcutxrPuuP4RNrBA1,hypf,hypf1,hyph,hyph9,hyplift17cut2,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypb0,hypb1,hypc3,hypc5,hypf,hypf1,hypf4,hypf6,hyph,hyplift17cut2,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypB,hypF0,hypI,hypL,hypQ,hypV,hypa2,hypb0,hypb1,hypb6,hypc0,hypc1,hypc3,hypc5,hypcutxrPuuP4RNrBA1,hypf,hypf1,hyph,hyph9,hyplift17cut2,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{linarith only[hypB,hypF,hypF0,hypI,hypL,hypQ,hypV,hypb0,hypb1,hypb6,hypc0,hypc1,hypc3,hypc5,hypg5,hyph,hypn,hyprUend,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypb6,hypc1,hypc5,hypf1,hypf4,hypf6,hyph,hyplift17cut2,hypn,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]}}}}}};{rcases hypc5 with hypc5|hypc5;{rcases hypf4 with hypf4|hypf4;{rcases hypf1 with hypf1|hypf1;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypL,hypM,hypQ,hypV,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypf6,hypk3,hyplift17cut2,hypn,hypp,hyptargetBad,hyptu1,hypuA]}};{rcases hypf1 with hypf1|hypf1;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypL,hypM,hypQ,hypV,hypc4,hypc5,hypd0,hypd3,hypf1,hypf4,hypf6,hyplift17cut2,hypn,hypp,hyptargetBad,hyptu1,hypuA]}}};{rcases hypc3 with hypc3|hypc3;{rcases hypf1 with hypf1|hypf1;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}};{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypb0,hypc3,hypc5,hypcutxrPuuP4RNrBA1,hypf1,hypf4,hypf6,hypg8,hyph,hypk3,hypl9,hyplift17cut2,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF,hypF0,hypI,hypM,hypV,hypb0,hypc3,hypc5,hypcutxrPuuP4RNrBA1,hypf1,hypf4,hypf6,hypg8,hyph,hypl9,hyplift17cut2,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypy]}}};{rcases hypc1 with hypc1|hypc1;{rcases hypf1 with hypf1|hypf1;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypB,hypE,hypF,hypF0,hypI,hypM,hypV,hypa2,hypb0,hypb1,hypc5,hypf1,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypF0,hypI,hypL,hypQ,hypV,hypa2,hypb0,hypb1,hypc0,hypc1,hypc3,hypc5,hypf1,hypg8,hyph,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{linarith only[hypB,hypF,hypF0,hypI,hypL,hypQ,hypV,hypa2,hypb0,hypb1,hypc1,hypc3,hypc5,hypg8,hyph,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hyptu1,hypuA,hypx,hypy]}}}}

theorem blockHaUActive63_38 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rB rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:m+1≤k+2*i) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o)
 (hypcutxrPuuP4RNrBA1:xr+uu+4*R-rB≤ -4∨0≤ xr+uu+4*R-rB) (hypd0:0≤ z) (hypd3:0≤ i)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph9:0≤ 2-rB) (hypk3:0≤ rF)
 (hypl9:0≤ rB) (hyplift17cut2:yr-uu-rF+rU≤ 0) (hyplift28cut1:R-T+uu-rU≤ -4∨0≤ R-T+uu-rU)
 (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hyprUend:rU≤2)
 (hyprUfrom:0≤rU) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:uu≤zz) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-zz):False:=by
 rcases hypn with hypn|hypn;{rcases hypc5 with hypc5|hypc5;{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypM,hypS,hypV,hypa2,hypc5,hypd0,hypd3,hypf4,hypf6,hypg8,hyplift17cut2,hypn,hypp,hyptargetBad,hyptu1,hypuA,hypy]};{rcases hyplift28cut1 with hyplift28cut1|hyplift28cut1;{linarith only[hypB,hypE,hypF0,hypI,hypM,hypQ,hypS,hypV,hypa2,hypc5,hypd0,hypd3,hypf4,hypg8,hyplift17cut2,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypS,hypV,hypa5,hypc5,hypd0,hypd3,hypf4,hypf6,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA]}}};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypI,hypL,hypQ,hypS,hypV,hypa2,hypb0,hypb1,hypc5,hypf6,hypg8,hyph,hyplift17cut2,hypn,hypp,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{exact blockHaUActive63_38_aux0 hypB hypBOOST hypE hypF hypF0 hypI hypL hypM hypQ hypV hypa2 hypb0 hypb1 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutxrPuuP4RNrBA1 hypd0 hypd3 hypf hypf1 hypf4 hypf6 hypg5 hypg8 hyph hyph9 hypk3 hypl9 hyplift17cut2 hypn hypp hyprUend hyprUfrom hypt hyptargetBad hyptu1 hypuA hypx hypy}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
