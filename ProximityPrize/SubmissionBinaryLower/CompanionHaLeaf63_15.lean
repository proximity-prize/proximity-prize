import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_15 {k l s a d o z i yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z)
 (hypL:0≤ k+3*i+T) (hypM:0≤ k-2*a-4*R+4*H-2*xr) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g)
 (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypa8:0≤ -k+2*a∨0≤ -4+k-2*a)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb2:0≤ -g∨0≤ -yy)
 (hypb5:0≤ a) (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypc1:0≤ -xr∨0≤ -yr) (hypc3:0≤ -rA∨0≤ -2+rA) (hypc4:0≤ -a+o+yy-R+g-zz)
 (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:0≤ k-4*g-2*z) (hypd3:0≤ i)
 (hypd7:0≤ -d∨0≤ -1+d) (hype1:0≤ -1+s) (hype4:0≤ m)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypf4:0≤ xr) (hypg1:0≤ -a+z)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (hypj5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (hypl2:0≤ -4-k+2*a∨0≤ k-2*a) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypn0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (hypp:0≤ 1+2*d-o) (hyps2:0≤ rA) (hypt:0≤ yy)
 (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1) (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypa1 with hypa1|hypa1;{rcases hypn with hypn|hypn;{linarith only[hypB,hypI,hypM,hypS,hypV,hypW,hypa1,hypb0,hypc5,hypcutkN4gN2zA1,hypd3,hype1,hypf4,hypn,hypp,hyptargetBad]};{linarith only[hypB,hypI,hypM,hypV,hypW,hypa1,hypb0,hypc5,hypcutkN4gN2zA1,hypd3,hype1,hypf4,hypn,hypp,hypt,hyptargetBad]}};{rcases hypn with hypn|hypn;{rcases hypA with hypA|hypA;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypM,hypS,hypV,hypW,hypa1,hypb0,hypb2,hypc5,hypd3,hype1,hypf4,hypg1,hypn,hyptargetBad]};{linarith only[hypE,hypS,hypb2,hypn]}};{linarith only[hypA,hypB,hypS,hypV,hypW,hypa1,hypa2,hypb5,hypc5,hypcutkN4gN2zA1,hypd3,hype1,hypn,hypp,hyptargetBad]}};{rcases hyph3 with hyph3|hyph3;{rcases hypA with hypA|hypA;{rcases hypc3 with hypc3|hypc3;{rcases hypd7 with hypd7|hypd7;{rcases hypa8 with hypa8|hypa8;{rcases hypj5 with hypj5|hypj5;{rcases hypf with hypf|hypf|hypf;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypa1,hypb2,hypc5,hypd7,hype1,hypf,hypp,hypx]};{linarith only[hypA,hypa1,hypb2,hypc3,hypc5,hypd7,hype1,hypf,hypj5,hypp,hypx]}};{linarith only[hypA,hypB,hypC,hypE,hypI,hypV,hypa1,hypa2,hypc5,hypd7,hypf,hypn,hypt,hyptargetBad]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypb2,hypf]};{linarith only[hypb2,hypc3,hypf,hypj5]}}};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypa2,hypb0,hypc5,hypd3,hypj5,hypp,hyps2,hypt,hyptargetBad]}};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypa8,hypb5,hypc5,hypd3,hypd7,hypn,hypp,hypt,hyptargetBad]}};{linarith only[hypA,hypB,hypI,hypM,hypV,hypW,hypa1,hypb0,hypc3,hypc5,hypcutkN4gN2zA1,hypd3,hypd7,hypf4,hypp,hypt,hyptargetBad]}};{linarith only[hypA,hypB,hypC,hypI,hypV,hypa1,hypc3,hypc5,hypcutkN4gN2zA1,hypd3,hypn,hypp,hypt,hyptargetBad]}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypA,hypB,hypS,hypV,hypW,hypa1,hypa2,hypb5,hypb6,hypc5,hypcutkN4gN2zA1,hypp,hypt,hyptargetBad]};{rcases hypy with hypy|hypy;{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypV,hypW,hypa1,hypb5,hypb6,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hypg1,hypn,hypp,hypt,hyptargetBad]};{rcases hypn0 with hypn0|hypn0;{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypB,hypQ,hypV,hypW,hypa1,hypb2,hypc1,hypc4,hypc5,hypcutkN4gN2zA1,hypd3,hypn,hypn0,hyps2,hyptargetBad,hypy]};{linarith only[hypB,hypI,hypL,hypQ,hypS,hypV,hypW,hypb0,hypb2,hypc4,hypc5,hypcutkN4gN2zA1,hypd3,hyph,hypn0,hypp,hyptargetBad,hypy]}};{linarith only[hypA,hypB,hypF,hypV,hypW,hypa1,hypb6,hypc5,hypcutkN4gN2zA1,hypd3,hyph3,hypn0,hypt,hyptargetBad]}}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypE,hypF,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hype1,hypg1,hyph,hypt,hypy]};{linarith only[hypB,hypE,hypF,hypV,hypb6,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hyph,hypn,hypt,hyptargetBad,hypy]}}}}};{rcases hypy with hypy|hypy;{linarith only[hypB,hypF,hypQ,hypV,hypW,hypa2,hypb0,hypc4,hypc5,hypcutkN4gN2zA1,hypd3,hype1,hypg1,hyph,hyph3,hypn,hypp,hypt,hyptargetBad,hypy]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypE,hypF,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hype1,hypg1,hyph,hypt,hypy]};{rcases hypb6 with hypb6|hypb6;{rcases hypl2 with hypl2|hypl2;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypE,hypF,hypI,hypV,hypa2,hypb5,hypb6,hypc1,hypc5,hyph,hypl2,hypn,hypp,hypt,hyptargetBad,hypy]}};{linarith only[hypB,hypE,hypF,hypV,hypb6,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hyph,hypn,hypt,hyptargetBad,hypy]}}}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
