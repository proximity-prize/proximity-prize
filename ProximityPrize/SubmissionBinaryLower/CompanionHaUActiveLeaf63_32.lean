import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_32_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb6:0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc3:0≤ -rA∨0≤ -2+rA)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF)
 (hypf4:0≤ xr-yr∨0≤ xr) (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg1:0≤ -a+z∨0≤ -2+a-z) (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypj3:0≤ rE)
 (hypj5:0≤ yy-g+rA) (hypk3:0≤ rF) (hypk7:0≤ 1-d∨0≤ -2+d)
 (hypl3:0≤ -yr+rF) (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU) (hyplift28cut1:0≤ R-T+uu-rU)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o)
 (hyprUend:rU≤2) (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1)
 (hyptu1:yr≤zz) (hypu:0≤ -R+T∨0≤ -4+R-T) (hypuA:0≤rU+2*W)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz) (hypy4:0≤ 4-R+T∨0≤ -8+R-T):False:=by
 rcases hyph6 with hyph6|hyph6;{rcases hypy with hypy|hypy;{rcases hypg1 with hypg1|hypg1;{rcases hypf with hypf|hypf|hypf;{linarith only[hypBOOST,hypE,hypF0,hypL,hypM,hypQ,hypS,hypV,hypa7,hypb0,hypc4,hypc5,hypf,hypf6,hyph,hyph6,hypj3,hyplift28cut1,hypp,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypB,hypE,hypI,hypL,hypM,hypONE,hypQ,hypV,hypa7,hypb0,hypb1,hypc4,hypc5,hypf,hyph,hyph6,hypj3,hyplift28cut1,hypn,hyptargetBad,hyptu1,hypuA,hypx,hypy]};{linarith only[hypBOOST,hypONE]};{linarith only[hypONE,hypb0,hypg1]};{linarith only[hypONE,hypb0,hyph6]};{linarith only[hypE,hypF0,hypI,hypL,hypM,hypONE,hypQ,hypV,hypa7,hypb0,hypb1,hypc5,hypf,hypg1,hyph,hyph6,hypj3,hyplift28cut1,hypn,hypt,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypF0,hypI,hypL,hypM,hypQ,hypV,hypa7,hypb0,hypb1,hypc4,hypc5,hypf,hyph,hyph6,hypj3,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{linarith only[hypB,hypE,hypF0,hypL,hypM,hypQ,hypV,hypa7,hypb0,hypb1,hypc4,hypc5,hypg1,hyph,hyph6,hypj3,hyplift28cut1,hypn,hypp,hyptargetBad,hyptu1,hypuA,hypx,hypy]}};{rcases hypk7 with hypk7|hypk7;{rcases hypf with hypf|hypf|hypf;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypa2,hypa7,hypb0,hypb6,hypc2,hypf,hypg0,hypg8,hyph6,hypj3,hypl3,hypq,hyprUend,hyptargetBad,hypuA,hypx]};{rcases hypg1 with hypg1|hypg1;{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypBOOST,hypF,hypM,hypONE,hypV,hypa5,hypa7,hypb0,hypc5,hypf,hypf6,hypg0,hyph,hyph6,hypj3,hypk7,hyplift28cut1,hypn,hypt,hyptargetBad,hypuA,hypy]};{linarith only[hypBOOST,hypONE]};{linarith only[hypONE,hypb0,hypg1]};{linarith only[hypONE,hypb0,hyph6]};{linarith only[hypBOOST,hypF0,hypG,hypM,hypONE,hypa7,hypb0,hypb1,hypb6,hypc5,hypg0,hypg5,hyph6,hypj3,hyprUend,hyptargetBad,hypuA,hypx]}};{linarith only[hypB,hypBOOST,hypF0,hypV,hypa5,hypb0,hypb1,hypc2,hypc4,hypc5,hypf,hypf6,hypg0,hypg1,hyph6,hypk7,hyplift28cut1,hypn,hyptargetBad,hyptu1,hypuA,hypx]}};{rcases hypc3 with hypc3|hypc3;{linarith only[hypB,hypBOOST,hypF,hypF0,hypM,hypV,hypa2,hypa7,hypb0,hypb6,hypc3,hypc5,hypf,hypf6,hyph,hypj3,hypj5,hyprUend,hyptargetBad,hypuA,hypy]};{linarith only[hypF0,hypG,hypM,hypa7,hypb0,hypb1,hypb6,hypc2,hypc3,hypc4,hypf,hypg0,hypg8,hyph6,hypj3,hypl3,hypn,hypq,hyprUend,hypt,hyptargetBad,hyptu1,hypuA,hypx]}}};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypV,hypa2,hypa5,hypa7,hypb0,hypb1,hypc2,hypc5,hypf6,hypg0,hypg5,hypg8,hyph,hyph6,hypj3,hypk7,hypl3,hyplift28cut1,hypn,hypq,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}}};{rcases hypa1 with hypa1|hypa1;{rcases hypg1 with hypg1|hypg1;{rcases hyplift17cut2 with hyplift17cut2|hyplift17cut2;{rcases hypy with hypy|hypy;{rcases hypc1 with hypc1|hypc1;{rcases hypf1 with hypf1|hypf1;{rcases hypu with hypu|hypu;{linarith only[hypB,hypE,hypF0,hypQ,hypV,hypa2,hypb6,hypc5,hypd0,hypd3,hypf1,hypg8,hyph,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypy]};{rcases hypf4 with hypf4|hypf4;{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypM,hypV,hypa1,hypc2,hypc5,hypf4,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypV,hypa1,hypc2,hypc5,hypd0,hypd3,hypf1,hypf4,hypg8,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA]}}};{rcases hypy4 with hypy4|hypy4;{rcases hypf with hypf|hypf|hypf;{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypV,hypb0,hypc0,hypc1,hypc5,hypf,hypf1,hyph,hyph6,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypV,hypb0,hypc0,hypc1,hypc5,hypf,hypf1,hyph,hyph6,hyplift17cut2,hypn,hypt,hyptargetBad,hypuA,hypy,hypy4]};{linarith only[hypB,hypBOOST,hypF0,hypL,hypQ,hypV,hypb0,hypb1,hypc0,hypc1,hypc5,hypf,hypf1,hyph,hyph6,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypV,hypb0,hypb1,hypc0,hypc1,hypc5,hypf1,hyph,hyplift17cut2,hypn,hypp,hypt,hyptargetBad,hypuA,hypx,hypy,hypy4]}}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypV,hypa1,hypa5,hypa7,hypc1,hypc2,hypc5,hypg1,hypg8,hyph6,hypj3,hyplift17cut2,hyplift28cut1,hypn,hypp,hypt,hyptargetBad,hypuA,hypy]}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypV,hypa1,hypc5,hypd3,hypf6,hypg1,hyph,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypI,hypL,hypQ,hypV,hypa1,hypb6,hypc5,hyph,hyph6,hypk3,hypl3,hyplift17cut2,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA]}};{linarith only[hypB,hypBOOST,hypF0,hypV,hypa1,hypc5,hypd0,hypf6,hypg0,hypg1,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypV,hypa1,hypa2,hypa7,hypb6,hypc2,hypc4,hypc5,hypd0,hyph6,hypj3,hypn,hyprUend,hypt,hyptargetBad,hyptu1,hypuA]}}

private theorem blockHaUActive63_32_aux1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o)
 (hypd0:0≤ z) (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg1:0≤ -a+z∨0≤ -2+a-z)
 (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypj3:0≤ rE) (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (hypk3:0≤ rF) (hypk7:0≤ 1-d∨0≤ -2+d) (hypl3:0≤ -yr+rF∨0≤ -4+yr-rF)
 (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU) (hyplift28cut1:0≤ R-T+uu-rU) (hypn:0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:yr≤zz)
 (hypu:0≤ -R+T∨0≤ -4+R-T) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz) (hypy4:0≤ 4-R+T∨0≤ -8+R-T):False:=by
 rcases hypc5 with hypc5|hypc5;{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypF0,hypM,hypV,hypa2,hypa7,hypb0,hypb6,hypc2,hypc4,hypc5,hypf6,hypg0,hyph6,hypj3,hypn,hypq,hyprUend,hyptargetBad,hyptu1,hypuA]};{linarith only[hypB,hypBOOST,hypF0,hypM,hypV,hypa2,hypa7,hypb6,hypc2,hypc4,hypc5,hypd0,hypd3,hyph6,hypj3,hypn,hypq,hyprUend,hyptargetBad,hyptu1,hypuA]}};{rcases hypl3 with hypl3|hypl3;{rcases hypj5 with hypj5|hypj5;{exact blockHaUActive63_32_aux0 hypB hypBOOST hypE hypF hypF0 hypG hypI hypL hypM hypONE hypQ hypS hypV hypa1 hypa2 hypa5 hypa7 hypb0 hypb1 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc5 hypd0 hypd3 hypf hypf1 hypf4 hypf6 hypg0 hypg1 hypg5 hypg8 hyph hyph6 hypj3 hypj5 hypk3 hypk7 hypl3 hyplift17cut2 hyplift28cut1 hypn hypp hypq hyprUend hypt hyptargetBad hyptu1 hypu hypuA hypx hypy hypy4};{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypBOOST,hypF0,hypM,hypV,hypa1,hypa7,hypb0,hypb1,hypb6,hypc5,hypf6,hypg0,hypj3,hypj5,hyprUend,hypt,hyptargetBad,hypuA,hypx]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypV,hypa1,hypa7,hypb0,hypb1,hypb6,hypc5,hypf6,hypg0,hypg5,hypj3,hypj5,hyprUend,hypt,hyptargetBad,hypuA,hypx]}}};{rcases hypa1 with hypa1|hypa1;{rcases hypj5 with hypj5|hypj5;{rcases hypy with hypy|hypy;{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypV,hypb0,hypb1,hypc0,hypc1,hypc5,hypf6,hyph,hypk3,hypl3,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]};{linarith only[hypc1,hypk3,hypl3]}};{rcases hypk7 with hypk7|hypk7;{rcases hypb2 with hypb2|hypb2;{linarith only[hypB,hypBOOST,hypF0,hypM,hypV,hypa7,hypb0,hypb1,hypb2,hypc4,hypc5,hypf6,hyph,hypj3,hypk3,hypk7,hypl3,hypn,hypp,hyprUend,hyptargetBad,hyptu1,hypuA,hypx]};{rcases hyph6 with hyph6|hyph6;{rcases hypg1 with hypg1|hypg1;{rcases hypd7 with hypd7|hypd7;{linarith only[hypBOOST,hypS,hypb1,hypb2,hypc4,hypd7,hypf6,hypj5,hypk3,hypl3,hypp,hyptu1,hypx]};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypBOOST,hypF,hypM,hypONE,hypS,hypV,hypa7,hypb0,hypc5,hypd7,hypf6,hypg0,hyph,hyph6,hypj3,hypk3,hypl3,hypn,hyprUend,hypt,hyptargetBad,hypuA,hypy]};{linarith only[hypBOOST,hypONE]};{linarith only[hypONE,hypb0,hypg1]};{linarith only[hypONE,hypb0,hyph6]};{linarith only[hypBOOST,hypF0,hypG,hypM,hypONE,hypa7,hypb0,hypb1,hypb6,hypc5,hypg0,hypg5,hyph6,hypj3,hyprUend,hyptargetBad,hypuA,hypx]}}};{linarith only[hypB,hypF0,hypM,hypS,hypa7,hypb0,hypb1,hypb2,hypc2,hypc4,hypg0,hypg1,hyph6,hypj3,hypj5,hypk3,hypk7,hypl3,hypq,hyprUend,hyptargetBad,hyptu1,hypuA,hypx]}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypS,hypV,hypc5,hypd0,hypd3,hypf6,hyph,hyph6,hypk3,hypl3,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypy]}}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypM,hypV,hypa1,hypa7,hypb0,hypc5,hypf6,hypg5,hyph,hypj3,hypk7,hypn,hyprUend,hypt,hyptargetBad,hypuA,hypy]}}};{linarith only[hypB,hypBOOST,hypF0,hypM,hypV,hypa1,hypa7,hypb0,hypb1,hypb6,hypc5,hypf6,hypg0,hypj3,hypj5,hyprUend,hypt,hyptargetBad,hypuA,hypx]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypV,hypa1,hypa7,hypb0,hypb1,hypc2,hypc4,hypc5,hypf6,hypj3,hypk3,hypl3,hypn,hypp,hyprUend,hyptargetBad,hyptu1,hypuA,hypx]}}}

theorem blockHaUActive63_32 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ xr-rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ -s∨0≤ l-2*s+o)
 (hypd0:0≤ z) (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf1:0≤ -4-yr+rF∨0≤ yr-rF) (hypf4:0≤ xr-yr∨0≤ xr)
 (hypf6:0≤ 2*a+2*i+4*R+m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg1:0≤ -a+z∨0≤ -2+a-z)
 (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypj3:0≤ rE) (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (hypk3:0≤ rF) (hypk7:0≤ 1-d∨0≤ -2+d) (hypl3:0≤ -yr+rF∨0≤ -4+yr-rF)
 (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU) (hyplift28cut1:0≤ R-T+uu-rU) (hypn:0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hyptu1:yr≤zz)
 (hypu:0≤ -R+T∨0≤ -4+R-T) (hypuA:0≤rU+2*W) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz) (hypy4:0≤ 4-R+T∨0≤ -8+R-T):False:=by
 rcases hypb6 with hypb6|hypb6;{linarith only[hypBOOST,hypa2,hypb1,hypb6,hypp,hypx]};{exact blockHaUActive63_32_aux1 hypB hypBOOST hypE hypF hypF0 hypG hypI hypL hypM hypONE hypQ hypS hypV hypa1 hypa2 hypa5 hypa7 hypb0 hypb1 hypb2 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc5 hypd0 hypd3 hypd7 hypf hypf1 hypf4 hypf6 hypg0 hypg1 hypg5 hypg8 hyph hyph6 hypj3 hypj5 hypk3 hypk7 hypl3 hyplift17cut2 hyplift28cut1 hypn hypp hypq hyprUend hypt hyptargetBad hyptu1 hypu hypuA hypx hypy hypy4}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
