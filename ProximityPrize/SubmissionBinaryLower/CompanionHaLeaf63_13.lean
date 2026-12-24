import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_13 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa8:0≤ -k+2*a∨0≤ -4+k-2*a)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy)
 (hypb5:0≤ a) (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:0≤ k-4*g-2*z)
 (hypd3:0≤ i) (hypd7:0≤ -d∨0≤ -1+d) (hype1:0≤ -1+s)
 (hype4:0≤ m) (hypf4:0≤ xr) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hypg1:0≤ -a+z) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypj:0≤ b)
 (hypj4:0≤ -e) (hypk8:0≤ -4-3*R-T∨0≤ 3*R+T) (hypn:0≤ -4+yy-g+rA)
 (hypp:0≤ 1+2*d-o) (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypa1 with hypa1|hypa1;{rcases hypd7 with hypd7|hypd7;{linarith only[hypa1,hypc5,hypd7,hype1,hypj4,hypp,hypx]};{rcases hypa8 with hypa8|hypa8;{rcases hypy with hypy|hypy;{rcases hypk8 with hypk8|hypk8;{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypL,hypa8,hypb0,hypc0,hypc1,hypg1,hypj4,hypk8,hypx]};{linarith only[hypE,hypL,hypQ,hypa1,hypa8,hypb0,hypc1,hypc5,hype1,hypg1,hypj4,hypk8,hypx,hypy]}};{linarith only[hypE,hypI,hypL,hypM,hypQ,hypS,hypV,hypa8,hypc5,hypd3,hypd7,hype1,hypf4,hyph,hypk8,hypn,hypp,hyptargetBad,hypy]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypE,hypF,hypS,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hype1,hypg1,hyph,hypn,hypy]};{linarith only[hypB,hypE,hypF,hypI,hypS,hypV,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hypd7,hypg1,hyph,hypn,hyptargetBad,hypy]}}};{linarith only[hypB,hypE,hypI,hypS,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hypg0,hypj,hypn,hypp,hyptargetBad]}}};{rcases hypW with hypW|hypW;{rcases hypA with hypA|hypA;{rcases hypd7 with hypd7|hypd7;{linarith only[hypA,hypB,hypI,hypS,hypV,hypa1,hypc5,hypcutkN4gN2zA1,hypd7,hype1,hypg0,hypj,hypj4,hypn,hypp,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypI,hypM,hypS,hypV,hypW,hypa1,hypb0,hypc5,hypcutkN4gN2zA1,hypd3,hypd7,hypf4,hypn,hypp,hyptargetBad]}};{linarith only[hypA,hypB,hypS,hypV,hypW,hypa1,hypa2,hypb5,hypc5,hypcutkN4gN2zA1,hypd3,hype1,hypn,hypp,hyptargetBad]}};{rcases hypb2 with hypb2|hypb2;{rcases hypy with hypy|hypy;{rcases hypk8 with hypk8|hypk8;{rcases hypA with hypA|hypA;{rcases hypb6 with hypb6|hypb6;{linarith only[hypA,hypb2,hypb6,hype4,hypp]};{rcases hypparity with hypparity|hypparity|hypparity|hypparity|hypparity;{linarith only[hypB,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb1,hypb2,hypb6,hypc5,hypk8,hypn,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypI,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypcutkN4gN2zA1,hypk8,hypn,hypp,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypI,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypcutkN4gN2zA1,hypk8,hypn,hypp,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypL,hypS,hypV,hypW,hypa1,hypb1,hypb2,hypc5,hypk8,hypn,hypp,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb1,hypb2,hypc5,hypk8,hypn,hypp,hypparity,hyptargetBad]}}};{linarith only[hypA,hypB,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypk8,hypn,hyptargetBad,hypx]}};{rcases hypA with hypA|hypA;{rcases hypa8 with hypa8|hypa8;{rcases hypd7 with hypd7|hypd7;{linarith only[hypA,hypB,hypI,hypS,hypV,hypa1,hypc5,hypcutkN4gN2zA1,hypd7,hype1,hypg0,hypj,hypj4,hypn,hypp,hyptargetBad,hypx]};{linarith only[hypE,hypI,hypL,hypM,hypQ,hypS,hypV,hypa8,hypc5,hypd3,hypd7,hype1,hypf4,hyph,hypk8,hypn,hypp,hyptargetBad,hypy]}};{linarith only[hypA,hypB,hypE,hypI,hypM,hypQ,hypS,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hypf4,hyph,hypk8,hypn,hypp,hyptargetBad,hypy]}};{rcases hypa8 with hypa8|hypa8;{linarith only[hypA,hypC,hypE,hypI,hypM,hypQ,hypS,hypV,hypa1,hypa8,hypc5,hypd3,hype1,hypf4,hyph,hypk8,hypn,hypp,hyptargetBad,hypy]};{linarith only[hypA,hypB,hypE,hypI,hypM,hypQ,hypS,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hypf4,hyph,hypk8,hypn,hypp,hyptargetBad,hypy]}}}};{linarith only[hypB,hypC,hypF,hypI,hypS,hypV,hypW,hypa2,hypb0,hypb2,hypc5,hypd3,hype4,hyph,hypn,hypp,hyptargetBad,hypx,hypy]}};{linarith only[hypE,hypS,hypb2,hypn]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
