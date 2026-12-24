import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_31_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g) (hypb6:0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ yr-rF)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg5:0≤ -2*d+o)
 (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z)
 (hypj3:0≤ rE) (hypk3:0≤ rF) (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU)
 (hyplift28cut1:0≤ R-T+uu-rU) (hypn:0≤ -4+yy-g+rA) (hypp:0≤ 1+2*d-o)
 (hyprUend:rU≤2) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:yr≤zz)
 (hypu:0≤ -R+T∨0≤ -4+R-T) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu) (hypy4:0≤ 4-R+T∨0≤ -8+R-T):False:=by
 rcases hypa1 with hypa1|hypa1;{rcases hypu with hypu|hypu;{rcases hyph6 with hyph6|hyph6;{rcases hypf with hypf|hypf|hypf;{linarith only[hypBOOST,hypE,hypF0,hypL,hypM,hypQ,hypS,hypV,hypa7,hypb0,hypc4,hypc5,hypf,hypf6,hyph,hyph6,hypj3,hyplift28cut1,hypp,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypB,hypBOOST,hypE,hypL,hypONE,hypQ,hypS,hypV,hypb0,hypb1,hypc5,hypf,hypf6,hyph,hyph6,hyplift28cut1,hypn,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypBOOST,hypONE]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypONE,hypQ,hypS,hypV,hypb0,hypb1,hypc5,hypf,hypf6,hyph,hyph6,hyplift28cut1,hypn,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypONE,hypb0,hyph6]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypONE,hypQ,hypS,hypV,hypb0,hypc5,hyph,hyph6,hyplift28cut1,hypn,hypp,hyptargetBad,hypu,hypuA,hypy]}};{linarith only[hypb2,hypf]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypQ,hypS,hypV,hypc5,hypd0,hypd3,hypf6,hyph,hyph6,hyplift28cut1,hypn,hypp,hyptargetBad,hypu,hypuA,hypy]}};{rcases hyplift17cut2 with hyplift17cut2|hyplift17cut2;{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypF0,hypG,hypL,hypM,hypa5,hypa7,hypb0,hypb1,hypb2,hypb6,hypc2,hypc5,hypg0,hypg5,hypg8,hyph6,hypj3,hyplift17cut2,hyptargetBad,hypu,hypuA,hypx]};{rcases hypc1 with hypc1|hypc1;{rcases hypy4 with hypy4|hypy4;{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypb0,hypc0,hypc1,hypc5,hypf,hypf1,hyph,hyph6,hyplift17cut2,hypn,hypp,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypb0,hypc0,hypc1,hypc5,hypf,hypf1,hyph,hyph6,hyplift17cut2,hypn,hyptargetBad,hypuA,hypy,hypy4]};{linarith only[hypB,hypBOOST,hypF0,hypL,hypQ,hypS,hypV,hypb0,hypb1,hypc0,hypc1,hypc5,hypf,hypf1,hyph,hyph6,hyplift17cut2,hypn,hypp,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypb0,hypb1,hypc0,hypc1,hypc5,hypf1,hyph,hyplift17cut2,hypn,hypp,hyptargetBad,hypuA,hypx,hypy,hypy4]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypS,hypV,hypa1,hypa5,hypa7,hypb0,hypb1,hypb6,hypc1,hypc2,hypc5,hypf1,hypj3,hyplift17cut2,hypn,hyptargetBad,hypu,hypuA,hypx]}}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypa1,hypb0,hypb1,hypb6,hypc5,hyph,hypk3,hyplift17cut2,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypx]}}};{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypa1,hypb0,hypc5,hypf,hypf6,hyph,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA,hypx,hypy]};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypB,hypBOOST,hypE,hypL,hypONE,hypQ,hypS,hypV,hypa1,hypb0,hypb1,hypc5,hypf,hypf6,hyph,hyplift28cut1,hypn,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypBOOST,hypONE]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypONE,hypQ,hypS,hypV,hypa1,hypb0,hypb1,hypc5,hypf,hypf6,hyph,hyplift28cut1,hypn,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypONE,hypS,hypV,hypa1,hypa5,hypb0,hypc5,hypd3,hypf,hypf6,hyplift28cut1,hypn,hyptargetBad,hypuA]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypONE,hypQ,hypS,hypV,hypa1,hypb0,hypb1,hypc5,hypf,hyph,hyplift28cut1,hypn,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypb2,hypf]}}

theorem blockHaUActive63_31 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg5:0≤ -2*d+o)
 (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z)
 (hypj3:0≤ rE) (hypk3:0≤ rF) (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU)
 (hyplift28cut1:0≤ R-T+uu-rU) (hypn:0≤ -4+yy-g+rA) (hypp:0≤ 1+2*d-o)
 (hyprUend:rU≤2) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:yr≤zz)
 (hypu:0≤ -R+T∨0≤ -4+R-T) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz) (hypy4:0≤ 4-R+T∨0≤ -8+R-T):False:=by
 rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypBOOST,hypF0,hypI,hypM,hypS,hypV,hypa5,hypa7,hypc5,hypd3,hypf6,hypj3,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA]};{rcases hypy with hypy|hypy;{rcases hypb2 with hypb2|hypb2;{rcases hypb6 with hypb6|hypb6;{linarith only[hypBOOST,hypa2,hypb1,hypb6,hypp,hypx]};{rcases hypf1 with hypf1|hypf1;{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypS,hypV,hypa1,hypa5,hypa7,hypb0,hypb1,hypb6,hypc2,hypc5,hypf1,hypg8,hypj3,hyplift28cut1,hypn,hyptargetBad,hypuA,hypx]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypS,hypV,hypa1,hypa5,hypa7,hypb0,hypb1,hypb6,hypc2,hypc5,hypf1,hypg5,hypg8,hypj3,hyplift28cut1,hypn,hyptargetBad,hypuA,hypx]}};{exact blockHaUActive63_31_aux0 hypB hypBOOST hypE hypF0 hypG hypL hypM hypONE hypQ hypS hypV hypa1 hypa5 hypa7 hypb0 hypb1 hypb2 hypb6 hypc0 hypc1 hypc2 hypc4 hypc5 hypd0 hypd3 hypf hypf1 hypf6 hypg0 hypg5 hypg8 hyph hyph6 hypj3 hypk3 hyplift17cut2 hyplift28cut1 hypn hypp hyprUend hyptargetBad hyptu1 hypu hypuA hypx hypy hypy4}}};{linarith only[hypE,hypS,hypb2,hypn]}};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypS,hypV,hypa5,hypa7,hypb0,hypb1,hypc5,hypf6,hyph,hypj3,hyplift28cut1,hypn,hypp,hyptargetBad,hypuA,hypx,hypy]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
