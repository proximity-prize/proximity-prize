import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHaUActive63_29_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypa1:0≤ -l+2*i) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ -4-xr+rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc5:0≤ -s∨0≤ l-2*s+o)
 (hypd0:0≤ z) (hypd3:0≤ i) (hypf4:0≤ xr-yr)
 (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z)
 (hypk3:0≤ rF) (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypu:0≤ -R+T∨0≤ -4+R-T)
 (hypuA:0≤rU+2*W) (hypw5:0≤ -4-2*R+2*T-yr+rF∨0≤ 2*R-2*T+yr-rF) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypn with hypn|hypn;{rcases hypc5 with hypc5|hypc5;{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypS,hypV,hypa2,hypa3,hypa7,hypb0,hypc2,hypc5,hypf4,hyph6,hypn,hypp,hypq,hyprUend,hyptargetBad,hypuA]};{rcases hypu with hypu|hypu;{rcases hypy with hypy|hypy;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypQ,hypS,hypV,hypa2,hypa3,hypa7,hypc5,hypd3,hypf4,hyph6,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypS,hypV,hypa2,hypa3,hypa7,hypc5,hypd3,hypf4,hyph6,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypG,hypL,hypM,hypS,hypV,hypa2,hypc2,hypc5,hypd3,hypf4,hyph6,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA]}}};{rcases hypu with hypu|hypu;{rcases hypw5 with hypw5|hypw5;{rcases hypy with hypy|hypy;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypQ,hypS,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypS,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hyph,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypa3,hypa7,hypf4,hypk3,hypu,hypw5]}};{rcases hyph6 with hyph6|hyph6;{rcases hyplift17cut2 with hyplift17cut2|hyplift17cut2;{rcases hypy with hypy|hypy;{rcases hypw5 with hypw5|hypw5;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypQ,hypa2,hypb0,hypb1,hypc5,hypf4,hypg8,hyph,hyph6,hyplift17cut2,hypp,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]};{linarith only[hypB,hypE,hypF0,hypG,hypI,hypL,hypM,hypQ,hypb0,hypb1,hypc5,hypf4,hyph,hyph6,hyplift17cut2,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypF,hypF0,hypL,hypS,hypV,hypa2,hypa5,hypb0,hypb1,hypc5,hypg8,hyph,hyph6,hyplift17cut2,hypp,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypa2,hypb0,hypb1,hypc5,hyph,hyph6,hypk3,hyplift17cut2,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypM,hypS,hypV,hypa1,hypc2,hypc5,hypf4,hyph6,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA]}}}};{rcases hypy with hypy|hypy;{rcases hypc5 with hypc5|hypc5;{rcases hypu with hypu|hypu;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypQ,hypV,hypa2,hypa3,hypa7,hypb0,hypc5,hypd3,hypf4,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypy]};{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypE,hypF0,hypG,hypL,hypM,hypa2,hypb0,hypb1,hypc2,hypc5,hypf4,hyph6,hypp,hypq,hyprUend,hyptargetBad,hypu,hypuA,hypx]};{linarith only[hypB,hypBOOST,hypF0,hypL,hypV,hypa2,hypc5,hypd0,hypd3,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA]}}};{rcases hypu with hypu|hypu;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypQ,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]};{rcases hyph6 with hyph6|hyph6;{rcases hyplift17cut2 with hyplift17cut2|hyplift17cut2;{rcases hypw5 with hypw5|hypw5;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypQ,hypa2,hypb0,hypb1,hypc5,hypf4,hypg8,hyph,hyph6,hyplift17cut2,hypp,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]};{linarith only[hypB,hypE,hypF0,hypG,hypI,hypL,hypM,hypQ,hypb0,hypb1,hypc5,hypf4,hyph,hyph6,hyplift17cut2,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypa2,hypb0,hypb1,hypc5,hyph,hyph6,hypk3,hyplift17cut2,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypM,hypV,hypa1,hypc2,hypc5,hypf4,hyph6,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA]}}}};{rcases hypc5 with hypc5|hypc5;{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypV,hypa2,hypa3,hypa7,hypb0,hypc5,hypd3,hypf4,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}}}

private theorem blockHaUActive63_29_aux1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa7:0≤ -4-xr+rE) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb6:0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypc5:0≤ -s∨0≤ l-2*s+o) (hypd0:0≤ z) (hypd3:0≤ i)
 (hypf4:0≤ xr-yr) (hypg5:0≤ -2*d+o) (hypg8:0≤ 2-rF)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z) (hypk3:0≤ rF)
 (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2) (hypt:0≤ yy)
 (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypu:0≤ -R+T∨0≤ -4+R-T) (hypuA:0≤rU+2*W)
 (hypw5:0≤ -4-2*R+2*T-yr+rF∨0≤ 2*R-2*T+yr-rF) (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypc5 with hypc5|hypc5;{rcases hyph6 with hyph6|hyph6;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypa3,hypa7,hypb0,hypb6,hypc2,hypc5,hypd3,hypf4,hypg5,hyph6,hypq,hyprUend,hyptargetBad,hypuA]};{rcases hypn with hypn|hypn;{rcases hypu with hypu|hypu;{rcases hypy with hypy|hypy;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypQ,hypS,hypV,hypa2,hypa3,hypa7,hypc5,hypd3,hypf4,hyph6,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypy]};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypS,hypV,hypa2,hypa3,hypa7,hypc5,hypd3,hypf4,hyph6,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypG,hypL,hypM,hypS,hypV,hypa2,hypc2,hypc5,hypd3,hypf4,hyph6,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA]}};{linarith only[hypB,hypBOOST,hypF0,hypV,hypa2,hypa3,hypa7,hypb6,hypc0,hypc5,hypd0,hypd3,hyph6,hypn,hyprUend,hypt,hyptargetBad,hypuA]}}};{rcases hyplift17cut2 with hyplift17cut2|hyplift17cut2;{rcases hypn with hypn|hypn;{rcases hyph6 with hyph6|hyph6;{rcases hypy with hypy|hypy;{rcases hypu with hypu|hypu;{rcases hypw5 with hypw5|hypw5;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypQ,hypS,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hypg8,hyph,hypn,hypp,hyprUend,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]};{linarith only[hypa3,hypa7,hypf4,hypk3,hypu,hypw5]}};{rcases hypw5 with hypw5|hypw5;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypQ,hypa2,hypb0,hypb1,hypc5,hypf4,hypg8,hyph,hyph6,hyplift17cut2,hypp,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]};{linarith only[hypB,hypE,hypF0,hypG,hypI,hypL,hypM,hypQ,hypb0,hypb1,hypc5,hypf4,hyph,hyph6,hyplift17cut2,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]}}};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypS,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hyph,hypn,hypp,hyprUend,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypS,hypV,hypa1,hypa2,hypa3,hypa7,hypb6,hypc0,hypc5,hypd0,hypd3,hyph6,hypn,hyprUend,hyptargetBad,hypuA]}};{rcases hyph6 with hyph6|hyph6;{rcases hypy with hypy|hypy;{rcases hypu with hypu|hypu;{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypQ,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypu,hypuA,hypx,hypy]};{rcases hypw5 with hypw5|hypw5;{linarith only[hypBOOST,hypE,hypF0,hypG,hypM,hypQ,hypa2,hypb0,hypb1,hypc5,hypf4,hypg8,hyph,hyph6,hyplift17cut2,hypp,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]};{linarith only[hypB,hypE,hypF0,hypG,hypI,hypL,hypM,hypQ,hypb0,hypb1,hypc5,hypf4,hyph,hyph6,hyplift17cut2,hyptargetBad,hypu,hypuA,hypw5,hypx,hypy]}}};{linarith only[hypB,hypBOOST,hypE,hypF,hypF0,hypM,hypV,hypa2,hypa3,hypa7,hypb0,hypb1,hypc5,hypf4,hyph,hypn,hypp,hyprUend,hypt,hyptargetBad,hypuA,hypx,hypy]}};{linarith only[hypB,hypBOOST,hypE,hypF0,hypM,hypV,hypa1,hypa2,hypa3,hypa7,hypb6,hypc2,hypc5,hypd0,hypf4,hyph6,hypn,hyprUend,hypt,hyptargetBad,hypuA]}}};{rcases hypn with hypn|hypn;{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypS,hypV,hypa1,hypa3,hypa7,hypb0,hypb1,hypb6,hypc0,hypc5,hypg5,hyph,hypk3,hyplift17cut2,hypn,hyprUend,hyptargetBad,hypuA,hypx]};{linarith only[hypB,hypBOOST,hypE,hypF0,hypL,hypQ,hypV,hypa1,hypa3,hypa7,hypb0,hypb1,hypb6,hypc0,hypc5,hypg5,hyph,hypk3,hyplift17cut2,hypn,hyprUend,hypt,hyptargetBad,hypuA,hypx]}}}

theorem blockHaUActive63_29 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE rF W rU:ℤ}
 (hypB:0≤ H) (hypBOOST:1≤a∧m≤0) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypF0:0≤ i-b) (hypG:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ a-z) (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa5:0≤ -a+o-2*R+T+2*g-uu) (hypa7:0≤ -4-xr+rE) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc2:0≤ l+2*a-o+4*R-2*g+2*yr) (hypc5:0≤ -s∨0≤ l-2*s+o) (hypd0:0≤ z)
 (hypd3:0≤ i) (hypf4:0≤ xr-yr∨0≤ xr) (hypg5:0≤ -2*d+o)
 (hypg8:0≤ 2-rF) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph6:0≤ -4-k+2*z∨0≤ k-2*z)
 (hypk3:0≤ rF) (hyplift17cut2:yr-uu-rF+rU≤ 0∨4≤ yr-uu-rF+rU) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (hypp:0≤ 1+2*d-o) (hypq:0≤ -l+2*s-o) (hyprUend:rU≤2)
 (hypt:0≤ yy) (hyptargetBad:4*k-8*s+4*a+2*d+2*o-4*z+17*i-4*b+6*yy+R+17*H+3*v+6*W≤ -1) (hypu:0≤ -R+T∨0≤ -4+R-T)
 (hypuA:0≤rU+2*W) (hypw5:0≤ -4-2*R+2*T-yr+rF∨0≤ 2*R-2*T+yr-rF) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypf4 with hypf4|hypf4;{rcases hypa1 with hypa1|hypa1;{exact blockHaUActive63_29_aux0 hypB hypBOOST hypE hypF hypF0 hypG hypI hypL hypM hypQ hypS hypV hypa1 hypa2 hypa3 hypa5 hypa7 hypb0 hypb1 hypc2 hypc5 hypd0 hypd3 hypf4 hypg8 hyph hyph6 hypk3 hyplift17cut2 hypn hypp hypq hyprUend hypt hyptargetBad hypu hypuA hypw5 hypx hypy};{rcases hypb6 with hypb6|hypb6;{linarith only[hypBOOST,hypa2,hypb1,hypb6,hypp,hypx]};{exact blockHaUActive63_29_aux1 hypB hypBOOST hypE hypF hypF0 hypG hypI hypL hypM hypQ hypS hypV hypa1 hypa2 hypa3 hypa7 hypb0 hypb1 hypb6 hypc0 hypc2 hypc5 hypd0 hypd3 hypf4 hypg5 hypg8 hyph hyph6 hypk3 hyplift17cut2 hypn hypp hypq hyprUend hypt hyptargetBad hypu hypuA hypw5 hypx hypy}}};{linarith only[hypa3,hypa7,hypf4]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
