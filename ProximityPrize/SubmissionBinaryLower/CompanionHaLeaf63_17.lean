import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_17 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypA:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z)
 (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA)
 (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb5:0≤ a)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:k-4*g-2*z≤ -4∨0≤ k-4*g-2*z)
 (hypcutkP2iNmA0:k+2*i-m≤ 0∨1≤ k+2*i-m) (hypd3:0≤ i) (hype1:0≤ -1+s)
 (hype4:0≤ m) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg1:0≤ -2+a-z)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hyph3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (hypj:0≤ b)
 (hypl2:0≤ -4-k+2*a∨0≤ k-2*a) (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hypq:0≤ -l+2*s-o) (hypt:0≤ yy) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu∨0≤ yr-zz):False:=by
 rcases hypn with hypn|hypn;{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypE,hypS,hypV,hypa1,hypb0,hypc5,hypd3,hype1,hypg0,hypg1,hypj,hypp,hypt,hyptargetBad]};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypC,hypE,hypS,hypV,hypa1,hypa2,hypb0,hypc5,hypd3,hypg1,hypp,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{linarith only[hypA,hypB,hypE,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypc5,hypd3,hypg0,hypg1,hypj,hypn,hypp,hypt,hyptargetBad]};{linarith only[hypA,hypB,hypC,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypc5,hypd3,hypg1,hypp,hypt,hyptargetBad,hypx]}}}};{rcases hypa1 with hypa1|hypa1;{linarith only[hypB,hypE,hypS,hypV,hypa1,hypb0,hypc5,hypd3,hype1,hypg0,hypg1,hypj,hypp,hypt,hyptargetBad]};{rcases hypA with hypA|hypA;{linarith only[hypA,hypB,hypC,hypE,hypV,hypa1,hypb0,hypc5,hypd3,hype4,hypg1,hypn,hypp,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{rcases hypcutkN4gN2zA1 with hypcutkN4gN2zA1|hypcutkN4gN2zA1;{linarith only[hypB,hypC,hypS,hypV,hypa1,hypa2,hypb0,hypb1,hypc5,hypcutkN4gN2zA1,hypg1,hypp,hypt,hyptargetBad,hypx]};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hypg0,hypg1,hypj,hypn,hypp,hypt,hyptargetBad]};{rcases hypcutkP2iNmA0 with hypcutkP2iNmA0|hypcutkP2iNmA0;{rcases hypy with hypy|hypy;{rcases hyph3 with hyph3|hyph3;{linarith only[hypA,hypB,hypQ,hypS,hypV,hypb0,hypc1,hypcutkN4gN2zA1,hypcutkP2iNmA0,hypd3,hypg0,hypg1,hyph3,hypj,hypp,hypq,hypt,hyptargetBad,hypy]};{linarith only[hypA,hypB,hypC,hypE,hypF,hypQ,hypV,hypa2,hypb0,hypc4,hypc5,hypd3,hypg0,hypg1,hyph,hyph3,hypj,hypn,hypp,hypt,hyptargetBad,hypy]}};{rcases hypb6 with hypb6|hypb6;{rcases hypl2 with hypl2|hypl2;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypE,hypF,hypI,hypV,hypa2,hypb5,hypb6,hypc1,hypc5,hyph,hypl2,hypn,hypp,hypt,hyptargetBad,hypy]}};{linarith only[hypB,hypE,hypF,hypV,hypb6,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hyph,hypn,hypt,hyptargetBad,hypy]}}};{linarith only[hypA,hypB,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypc5,hypcutkP2iNmA0,hypd3,hypg1,hypp,hypt,hyptargetBad]}}}};{linarith only[hypA,hypB,hypC,hypS,hypV,hypW,hypa1,hypa2,hypb0,hypc5,hypd3,hypg1,hypp,hypt,hyptargetBad,hypx]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
