import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_3 {k l s a d o z i yy R H T v g e m rA:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypI:0≤ a-z) (hypL:0≤ k+3*i+T)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy) (hypb6:0≤ -1-d∨0≤ d)
 (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:k-4*g-2*z≤ -4∨0≤ k-4*g-2*z) (hypd3:0≤ i)
 (hype4:0≤ m) (hypk8:0≤ -4-3*R-T) (hypn:0≤ -4+yy-g+rA)
 (hypp:0≤ 1+2*d-o) (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e):False:=by
 rcases hypb2 with hypb2|hypb2;{rcases hypW with hypW|hypW;{rcases hypcutkN4gN2zA1 with hypcutkN4gN2zA1|hypcutkN4gN2zA1;{rcases hypb6 with hypb6|hypb6;{linarith only[hypC,hypI,hypa2,hypb1,hypb2,hypb6,hypcutkN4gN2zA1,hype4,hypp,hypx]};{linarith only[hypB,hypC,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb1,hypb2,hypb6,hypc5,hypcutkN4gN2zA1,hypk8,hypn,hyptargetBad,hypx]}};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypE,hypL,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypc5,hypcutkN4gN2zA1,hypd3,hypk8,hypn,hypp,hyptargetBad]};{linarith only[hypA,hypB,hypL,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypb2,hypc5,hypcutkN4gN2zA1,hypd3,hypk8,hypn,hypp,hyptargetBad]}}};{rcases hypA with hypA|hypA;{rcases hypb6 with hypb6|hypb6;{linarith only[hypA,hypb2,hypb6,hype4,hypp]};{rcases hypcutkN4gN2zA1 with hypcutkN4gN2zA1|hypcutkN4gN2zA1;{linarith only[hypB,hypC,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb1,hypb2,hypb6,hypc5,hypcutkN4gN2zA1,hypk8,hypn,hyptargetBad,hypx]};{rcases hypparity with hypparity|hypparity|hypparity|hypparity|hypparity;{linarith only[hypB,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb1,hypb2,hypb6,hypc5,hypk8,hypn,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypI,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypcutkN4gN2zA1,hypk8,hypn,hypp,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypI,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypcutkN4gN2zA1,hypk8,hypn,hypp,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypL,hypS,hypV,hypW,hypa1,hypb1,hypb2,hypc5,hypk8,hypn,hypp,hypparity,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb1,hypb2,hypc5,hypk8,hypn,hypp,hypparity,hyptargetBad]}}}};{linarith only[hypA,hypB,hypL,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypk8,hypn,hyptargetBad,hypx]}}};{linarith only[hypE,hypS,hypb2,hypn]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
