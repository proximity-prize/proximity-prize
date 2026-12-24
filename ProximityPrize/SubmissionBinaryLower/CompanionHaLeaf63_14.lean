import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHa63_14_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE:ℤ}
 (hypA:0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA)
 (hypV:0≤ yy+v-g+rA) (hypW:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypa3:0≤ 2-rE) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb2:0≤ -g∨0≤ -yy) (hypb5:0≤ a) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -yr) (hypc3:0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:0≤ k-4*g-2*z) (hypcutkN4gN2zA2:k-4*g-2*z≤ 0∨4≤ k-4*g-2*z)
 (hypcutkN4gN2zA3:k-4*g-2*z≤ 4∨8≤ k-4*g-2*z) (hypcutkP2iNmA0:k+2*i-m≤ 0∨1≤ k+2*i-m) (hypd3:0≤ i)
 (hype1:0≤ -1+s) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg1:0≤ -a+z)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph3:0≤ l+o+2*T+2*g) (hypj:0≤ b)
 (hypj3:0≤ rE) (hypj4:0≤ -e) (hypk7:0≤ 1-d∨0≤ -2+d)
 (hypk8:0≤ -4-3*R-T) (hypl0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (hypm1:0≤ 3-d∨0≤ -4+d)
 (hypn:0≤ -yy+g-rA) (hypn0:0≤ -4+yy-R+T-g+2*zz+rA) (hypp:0≤ 1+2*d-o)
 (hypp0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i) (hypq:0≤ -l+2*s-o)
 (hyps2:0≤ rA) (hyps9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA) (hypt:0≤ yy)
 (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1) (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypk7 with hypk7|hypk7;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypQ,hypW,hypb1,hypb2,hypb5,hypc1,hypc4,hypk7,hypn,hypn0,hypp,hyps2,hypx,hypy]};{rcases hypp0 with hypp0|hypp0;{linarith only[hypA,hypQ,hypS,hypW,hypb2,hypb5,hypc1,hypc4,hypj4,hypk7,hypp,hypp0,hypx,hypy]};{rcases hypcutkN4gN2zA2 with hypcutkN4gN2zA2|hypcutkN4gN2zA2;{rcases hypparity with hypparity|hypparity|hypparity|hypparity|hypparity;{linarith only[hypA,hypQ,hypb1,hypb2,hypb5,hypc1,hypc3,hypc4,hypk7,hypn,hypn0,hypp,hypparity,hypx,hypy]};{linarith only[hypA,hypQ,hypb1,hypb2,hypc1,hypc3,hypc4,hypk7,hypn,hypn0,hypp,hypparity,hypy]};{rcases hypl0 with hypl0|hypl0;{linarith only[hypA,hypB,hypI,hypQ,hypV,hypa1,hypa3,hypc0,hypc1,hypc3,hypc4,hypc5,hypk7,hypl0,hypn0,hypp,hypparity,hypt,hyptargetBad,hypy]};{linarith only[hypA,hypI,hypM,hypQ,hypS,hypV,hypa1,hypb0,hypb2,hypc1,hypc4,hypc5,hypcutkN4gN2zA2,hypj3,hypj4,hypl0,hypn0,hypp,hypparity,hyptargetBad,hypx,hypy]}};{linarith only[hypA,hypC,hypI,hypQ,hypS,hypb2,hypc1,hypc4,hypcutkN4gN2zA2,hypj4,hypk7,hypn0,hypp,hypparity,hypx,hypy]};{linarith only[hypA,hypI,hypQ,hypS,hypW,hypb1,hypb2,hypc1,hypc4,hypk7,hypn0,hypp,hypparity,hypy]}};{linarith only[hypA,hypB,hypF,hypV,hypW,hypa1,hypb5,hypc5,hypcutkN4gN2zA2,hypd3,hyph3,hypp,hypp0,hyps2,hypt,hyptargetBad,hypx]}}}};{rcases hypp0 with hypp0|hypp0;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypB,hypL,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypk8,hypn,hypt,hyptargetBad,hypx]};{rcases hypm1 with hypm1|hypm1;{linarith only[hypA,hypQ,hypS,hypW,hypb2,hypb5,hypc1,hypc4,hypj4,hypm1,hypp,hypp0,hypx,hypy]};{rcases hypparity with hypparity|hypparity|hypparity|hypparity|hypparity;{linarith only[hypa1,hypb1,hypc3,hypc5,hype1,hypn,hypparity,hypt,hypx]};{linarith only[hypa1,hypb0,hypb1,hypc3,hypc5,hype1,hypg1,hypn,hypparity,hypt]};{rcases hyps9 with hyps9|hyps9;{linarith only[hypA,hypB,hypI,hypQ,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc1,hypc4,hypc5,hypd3,hypp,hypparity,hyps9,hyptargetBad,hypx,hypy]};{linarith only[hypA,hypB,hypF,hypI,hypV,hypa1,hypb0,hypc3,hypc5,hypd3,hyph3,hypm1,hypp,hypparity,hyps9,hypt,hyptargetBad]}};{rcases hyps9 with hyps9|hyps9;{rcases hypl0 with hypl0|hypl0;{rcases hypcutkN4gN2zA3 with hypcutkN4gN2zA3|hypcutkN4gN2zA3;{linarith only[hypA,hypB,hypC,hypI,hypL,hypQ,hypV,hypW,hypa3,hypb0,hypc0,hypc4,hypc5,hypcutkN4gN2zA3,hyph,hypl0,hypp,hyps9,hypt,hyptargetBad,hypx,hypy]};{linarith only[hypA,hypB,hypI,hypL,hypQ,hypV,hypa1,hypa3,hypc0,hypc3,hypc5,hypcutkN4gN2zA3,hypd3,hyph,hypl0,hypp,hypt,hyptargetBad,hypy]}};{rcases hypcutkP2iNmA0 with hypcutkP2iNmA0|hypcutkP2iNmA0;{linarith only[hypA,hypB,hypI,hypM,hypQ,hypS,hypb2,hypc1,hypc4,hypcutkP2iNmA0,hypd3,hypg0,hyph3,hypj,hypj3,hypl0,hypp,hypparity,hypq,hyps9,hyptargetBad,hypx,hypy]};{linarith only[hypA,hypB,hypI,hypQ,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc1,hypc4,hypc5,hypcutkP2iNmA0,hypd3,hypp,hyps9,hyptargetBad,hypx,hypy]}}};{linarith only[hypA,hypB,hypF,hypI,hypL,hypV,hypa1,hypc3,hypc5,hypd3,hypm1,hypp,hypparity,hyps9,hypt,hyptargetBad,hypx]}};{linarith only[hypb0,hypd3,hypj4,hypparity]}}}};{linarith only[hypA,hypB,hypF,hypV,hypa1,hypc3,hypc5,hypcutkN4gN2zA1,hypd3,hyph3,hypk7,hypp0,hypt,hyptargetBad]}}

private theorem blockHa63_14_aux1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa8:0≤ -4+k-2*a) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb2:0≤ -g∨0≤ -yy) (hypb5:0≤ a) (hypb6:0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc3:0≤ -rA∨0≤ -2+rA)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:0≤ k-4*g-2*z)
 (hypcutkN4gN2zA2:k-4*g-2*z≤ 0∨4≤ k-4*g-2*z) (hypcutkN4gN2zA3:k-4*g-2*z≤ 4∨8≤ k-4*g-2*z) (hypcutkP2iNmA0:k+2*i-m≤ 0∨1≤ k+2*i-m)
 (hypd3:0≤ i) (hype1:0≤ -1+s) (hypf4:0≤ xr)
 (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg1:0≤ -a+z) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (hypj:0≤ b) (hypj3:0≤ rE)
 (hypj4:0≤ -e) (hypk7:0≤ 1-d∨0≤ -2+d) (hypk8:0≤ -4-3*R-T∨0≤ 3*R+T)
 (hypl0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (hypm1:0≤ 3-d∨0≤ -4+d) (hypn:0≤ -yy+g-rA)
 (hypn0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (hypp:0≤ 1+2*d-o) (hypp0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i) (hypq:0≤ -l+2*s-o) (hyps2:0≤ rA)
 (hyps9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA) (hypt:0≤ yy) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypk8 with hypk8|hypk8;{rcases hypA with hypA|hypA;{rcases hyph3 with hyph3|hyph3;{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypC,hypL,hypV,hypW,hypa1,hypb0,hypc0,hypc1,hypc5,hypj4,hypk8,hypn,hypp,hypt,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypL,hypQ,hypV,hypW,hypa1,hypb0,hypc1,hypc5,hyph3,hypj4,hypk8,hypn,hypp,hypt,hyptargetBad,hypx,hypy]}};{linarith only[hypA,hypB,hypC,hypF,hypI,hypQ,hypV,hypW,hypa1,hypa8,hypb5,hypc4,hypc5,hypd3,hyph,hyph3,hypn,hypp,hypt,hyptargetBad,hypx,hypy]}};{rcases hypc3 with hypc3|hypc3;{rcases hypn0 with hypn0|hypn0;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypB,hypL,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypk8,hypn,hypt,hyptargetBad,hypx]};{rcases hypcutkN4gN2zA2 with hypcutkN4gN2zA2|hypcutkN4gN2zA2;{linarith only[hypA,hypB,hypC,hypI,hypL,hypQ,hypV,hypb0,hypb2,hypc3,hypc4,hypc5,hypcutkN4gN2zA2,hyph,hypj4,hypn0,hypp,hyptargetBad,hypx,hypy]};{rcases hypcutkP2iNmA0 with hypcutkP2iNmA0|hypcutkP2iNmA0;{rcases hypp0 with hypp0|hypp0;{rcases hypparity with hypparity|hypparity|hypparity|hypparity|hypparity;{linarith only[hypa8,hypb5,hypcutkP2iNmA0,hypd3,hypparity]};{linarith only[hypa8,hypb5,hypcutkP2iNmA0,hypd3,hypj4,hypparity]};{linarith only[hypcutkP2iNmA0,hypparity]};{linarith only[hypA,hypB,hypC,hypI,hypQ,hypV,hypW,hypa1,hypb2,hypc3,hypc4,hypc5,hypd3,hyph,hypp,hypp0,hypparity,hyptargetBad,hypx,hypy]};{linarith only[hypb0,hypd3,hypj4,hypparity]}};{linarith only[hypA,hypB,hypF,hypL,hypV,hypW,hypb5,hypc5,hypcutkN4gN2zA2,hypcutkP2iNmA0,hypd3,hypg0,hypg1,hypj,hypp0,hyps2,hypt,hyptargetBad,hypx]}};{linarith only[hypA,hypB,hypI,hypV,hypW,hypa1,hypc3,hypc5,hypcutkN4gN2zA2,hypcutkP2iNmA0,hypd3,hypp,hypt,hyptargetBad,hypx]}}}};{rcases hyph3 with hyph3|hyph3;{linarith only[hypA,hypB,hypF,hypV,hypa1,hypb6,hypc5,hypcutkN4gN2zA1,hypd3,hyph3,hypn0,hyps2,hypt,hyptargetBad]};{linarith only[hypB,hypE,hypF,hypL,hypQ,hypV,hypa2,hypb0,hypb6,hypc4,hypc5,hype1,hypg1,hyph,hyph3,hypn0,hyps2,hypt,hyptargetBad,hypy]}}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypc0,hypc1,hypc3,hypc5,hypcutkN4gN2zA1,hypd3,hypn,hypp,hypt,hyptargetBad]};{rcases hyph3 with hyph3|hyph3;{rcases hypn0 with hypn0|hypn0;{exact blockHa63_14_aux0 hypA hypB hypC hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa3 hypb0 hypb1 hypb2 hypb5 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN4gN2zA1 hypcutkN4gN2zA2 hypcutkN4gN2zA3 hypcutkP2iNmA0 hypd3 hype1 hypg0 hypg1 hyph hyph3 hypj hypj3 hypj4 hypk7 hypk8 hypl0 hypm1 hypn hypn0 hypp hypp0 hypparity hypq hyps2 hyps9 hypt hyptargetBad hypx hypy};{linarith only[hypA,hypB,hypF,hypV,hypa1,hypb6,hypc5,hypcutkN4gN2zA1,hypd3,hyph3,hypn0,hyps2,hypt,hyptargetBad]}};{linarith only[hypA,hypB,hypF,hypQ,hypV,hypa1,hypb6,hypc1,hypc3,hypc4,hypc5,hypcutkN4gN2zA1,hypd3,hyph3,hypn,hypt,hyptargetBad,hypy]}}}}};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypE,hypI,hypM,hypQ,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hypf4,hyph,hypk8,hypn,hypp,hypt,hyptargetBad,hypy]};{linarith only[hypA,hypB,hypE,hypI,hypM,hypQ,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hypf4,hyph,hypk8,hypn,hypp,hypt,hyptargetBad,hypy]}}

private theorem blockHa63_14_aux2 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa8:0≤ -k+2*a∨0≤ -4+k-2*a) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb2:0≤ -g∨0≤ -yy) (hypb5:0≤ a) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc3:0≤ -rA∨0≤ -2+rA)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:0≤ k-4*g-2*z)
 (hypcutkN4gN2zA2:k-4*g-2*z≤ 0∨4≤ k-4*g-2*z) (hypcutkN4gN2zA3:k-4*g-2*z≤ 4∨8≤ k-4*g-2*z) (hypcutkP2iNmA0:k+2*i-m≤ 0∨1≤ k+2*i-m)
 (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d) (hype1:0≤ -1+s)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf4:0≤ xr) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg1:0≤ -a+z) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (hypj:0≤ b) (hypj3:0≤ rE) (hypj4:0≤ -e)
 (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypk7:0≤ 1-d∨0≤ -2+d) (hypk8:0≤ -4-3*R-T∨0≤ 3*R+T)
 (hypl0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (hypm1:0≤ 3-d∨0≤ -4+d) (hypn:0≤ -yy+g-rA)
 (hypn0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA) (hypp:0≤ 1+2*d-o) (hypp0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i) (hypq:0≤ -l+2*s-o) (hyps2:0≤ rA)
 (hyps9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA) (hypt:0≤ yy) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypW with hypW|hypW;{rcases hyph3 with hyph3|hyph3;{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypI,hypM,hypV,hypW,hypa1,hypb0,hypc5,hypcutkN4gN2zA1,hypd3,hype1,hypf4,hypn,hypp,hypt,hyptargetBad]};{rcases hypb6 with hypb6|hypb6;{linarith only[hypa2,hypb5,hypb6,hypj4,hypp,hypx]};{rcases hypA with hypA|hypA;{rcases hypc3 with hypc3|hypc3;{rcases hypd7 with hypd7|hypd7;{rcases hypa8 with hypa8|hypa8;{rcases hypj5 with hypj5|hypj5;{rcases hypf with hypf|hypf|hypf;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypa1,hypb2,hypc5,hypd7,hype1,hypf,hypp,hypx]};{linarith only[hypA,hypa1,hypb2,hypc3,hypc5,hypd7,hype1,hypf,hypj5,hypp,hypx]}};{linarith only[hypA,hypB,hypC,hypE,hypI,hypV,hypa1,hypa2,hypc5,hypd7,hypf,hypn,hypt,hyptargetBad]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypb2,hypf]};{linarith only[hypb2,hypc3,hypf,hypj5]}}};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypa2,hypb0,hypc5,hypd3,hypj5,hypp,hyps2,hypt,hyptargetBad]}};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hypd7,hypn,hypp,hypt,hyptargetBad]}};{linarith only[hypA,hypB,hypI,hypM,hypV,hypW,hypa1,hypb0,hypc3,hypc5,hypcutkN4gN2zA1,hypd3,hypd7,hypf4,hypp,hypt,hyptargetBad]}};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypc3,hypc5,hypcutkN4gN2zA1,hypd3,hypn,hypp,hypt,hyptargetBad]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypV,hypW,hypa1,hypb5,hypb6,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hypg1,hypn,hypp,hypt,hyptargetBad]};{rcases hypn0 with hypn0|hypn0;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypB,hypQ,hypV,hypW,hypa1,hypb2,hypc1,hypc4,hypc5,hypcutkN4gN2zA1,hypd3,hypn,hypn0,hyps2,hyptargetBad,hypy]};{linarith only[hypB,hypI,hypL,hypQ,hypS,hypV,hypW,hypb0,hypb2,hypc4,hypc5,hypcutkN4gN2zA1,hypd3,hyph,hypn0,hypp,hyptargetBad,hypy]}};{linarith only[hypA,hypB,hypF,hypV,hypW,hypa1,hypb6,hypc5,hypcutkN4gN2zA1,hypd3,hyph3,hypn0,hypt,hyptargetBad]}}}}}};{linarith only[hypB,hypF,hypQ,hypV,hypW,hypa2,hypb0,hypc4,hypc5,hypcutkN4gN2zA1,hypd3,hype1,hypg1,hyph,hyph3,hypn,hypp,hypt,hyptargetBad,hypy]}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypa2,hypb5,hypb6,hypj4,hypp,hypx]};{rcases hypa8 with hypa8|hypa8;{rcases hypa1 with hypa1|hypa1;{rcases hypk8 with hypk8|hypk8;{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypL,hypa8,hypb0,hypc0,hypc1,hypg1,hypj4,hypk8,hypx]};{linarith only[hypE,hypL,hypQ,hypa1,hypa8,hypb0,hypc1,hypc5,hype1,hypg1,hypj4,hypk8,hypx,hypy]}};{linarith only[hypE,hypI,hypL,hypM,hypQ,hypV,hypa1,hypa8,hypc5,hypd3,hype1,hypf4,hyph,hypk8,hypn,hypp,hypt,hyptargetBad,hypy]}};{rcases hypk8 with hypk8|hypk8;{linarith only[hypB,hypL,hypV,hypW,hypa1,hypa2,hypa8,hypb0,hypc5,hypcutkN4gN2zA1,hypg0,hypg1,hypj,hypj4,hypk8,hypn,hypt,hyptargetBad,hypx]};{rcases hypd7 with hypd7|hypd7;{rcases hypA with hypA|hypA;{rcases hypj5 with hypj5|hypj5;{rcases hypf with hypf|hypf|hypf;{rcases hypc3 with hypc3|hypc3;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypa1,hypb2,hypc5,hypd7,hype1,hypf,hypp,hypx]};{linarith only[hypA,hypa1,hypb2,hypc3,hypc5,hypd7,hype1,hypf,hypj5,hypp,hypx]}};{linarith only[hypC,hypa1,hypa8,hypb0,hypc3,hypc5,hype1,hypf,hypg1,hypn,hypt,hypx]}};{linarith only[hypA,hypB,hypC,hypE,hypI,hypV,hypa1,hypa2,hypc5,hypd7,hypf,hypn,hypt,hyptargetBad]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypb2,hypf]};{rcases hypc3 with hypc3|hypc3;{linarith only[hypb2,hypc3,hypf,hypj5]};{rcases hypparity with hypparity|hypparity|hypparity|hypparity|hypparity;{linarith only[hypa1,hypb1,hypc3,hypc5,hype1,hypn,hypparity,hypt,hypx]};{linarith only[hypa1,hypb0,hypb1,hypc3,hypc5,hype1,hypg1,hypn,hypparity,hypt]};{linarith only[hypA,hypB,hypI,hypV,hypa1,hypa2,hypb0,hypc3,hypc5,hypd3,hypn,hypp,hypparity,hypt,hyptargetBad]};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypa8,hypc3,hypc5,hype1,hypn,hypp,hypparity,hypt,hyptargetBad,hypx]};{linarith only[hypC,hypa1,hypa8,hypb0,hypb1,hypc3,hypc5,hype1,hypg1,hypn,hypparity,hypt]}}}}};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypa2,hypb0,hypc5,hypd3,hypj5,hypp,hyps2,hypt,hyptargetBad]}};{linarith only[hypA,hypI,hypM,hypQ,hypa1,hypa8,hypc5,hypcutkN4gN2zA1,hypd7,hype1,hypf4,hypg0,hypg1,hyph,hypj,hypj4,hypk8,hypp,hyptargetBad,hypx,hypy]}};{linarith only[hypC,hypE,hypI,hypM,hypQ,hypV,hypa1,hypa8,hypc5,hypd3,hypd7,hype1,hypf4,hyph,hypk8,hypn,hypp,hypt,hyptargetBad,hypy]}}}};{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypE,hypI,hypL,hypQ,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hyph,hypn,hypp,hypt,hyptargetBad,hypy]};{exact blockHa63_14_aux1 hypA hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa3 hypa8 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN4gN2zA1 hypcutkN4gN2zA2 hypcutkN4gN2zA3 hypcutkP2iNmA0 hypd3 hype1 hypf4 hypg0 hypg1 hyph hyph3 hypj hypj3 hypj4 hypk7 hypk8 hypl0 hypm1 hypn hypn0 hypp hypp0 hypparity hypq hyps2 hyps9 hypt hyptargetBad hypx hypy}}}}

theorem blockHa63_14 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA rE:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa3:0≤ 2-rE)
 (hypa8:0≤ -k+2*a∨0≤ -4+k-2*a) (hypb0:0≤ 1-z) (hypb1:0≤ 1-e)
 (hypb2:0≤ -g∨0≤ -yy) (hypb5:0≤ a) (hypb6:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc3:0≤ -rA∨0≤ -2+rA)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:0≤ k-4*g-2*z)
 (hypcutkN4gN2zA2:k-4*g-2*z≤ 0∨4≤ k-4*g-2*z) (hypcutkN4gN2zA3:k-4*g-2*z≤ 4∨8≤ k-4*g-2*z) (hypcutkP2iNmA0:k+2*i-m≤ 0∨1≤ k+2*i-m)
 (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d) (hype1:0≤ -1+s)
 (hype4:0≤ m) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf4:0≤ xr)
 (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg1:0≤ -a+z) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (hypj:0≤ b) (hypj3:0≤ rE)
 (hypj4:0≤ -e) (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA) (hypk7:0≤ 1-d∨0≤ -2+d)
 (hypk8:0≤ -4-3*R-T∨0≤ 3*R+T) (hypl0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE) (hypl2:0≤ -4-k+2*a∨0≤ k-2*a)
 (hypm1:0≤ 3-d∨0≤ -4+d) (hypn:0≤ -yy+g-rA) (hypn0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (hypp:0≤ 1+2*d-o) (hypp0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i)
 (hypq:0≤ -l+2*s-o) (hyps2:0≤ rA) (hyps9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (hypt:0≤ yy) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1) (hypx:0≤ -i+e)
 (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypy with hypy|hypy;{exact blockHa63_14_aux2 hypA hypB hypC hypE hypF hypI hypL hypM hypQ hypS hypV hypW hypa1 hypa2 hypa3 hypa8 hypb0 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc3 hypc4 hypc5 hypcutkN4gN2zA1 hypcutkN4gN2zA2 hypcutkN4gN2zA3 hypcutkP2iNmA0 hypd3 hypd7 hype1 hypf hypf4 hypg0 hypg1 hyph hyph3 hypj hypj3 hypj4 hypj5 hypk7 hypk8 hypl0 hypm1 hypn hypn0 hypp hypp0 hypparity hypq hyps2 hyps9 hypt hyptargetBad hypx hypy};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypE,hypF,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hype1,hypg1,hyph,hypt,hypy]};{rcases hypb6 with hypb6|hypb6;{rcases hypl2 with hypl2|hypl2;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypE,hypF,hypI,hypV,hypa2,hypb5,hypb6,hypc1,hypc5,hyph,hypl2,hypn,hypp,hypt,hyptargetBad,hypy]}};{linarith only[hypB,hypE,hypF,hypV,hypb6,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hyph,hypn,hypt,hyptargetBad,hypy]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
