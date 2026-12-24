import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_10 {k l s a d o z i b yy R H v g e m xr yr zz rA:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypI:0≤ a-z) (hypM:0≤ k-2*a-4*R+4*H-2*xr)
 (hypS:0≤ 2-rA) (hypV:0≤ yy+v-g+rA) (hypa2:0≤ -a-2*d+3*o+i)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb5:0≤ a)
 (hypb6:0≤ -1-d∨0≤ d) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc5:0≤ l-2*s+o) (hypcutkN4gN2zA1:k-4*g-2*z≤ -4∨0≤ k-4*g-2*z) (hypd3:0≤ i)
 (hype4:0≤ m) (hypf4:0≤ xr-yr) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypj:0≤ b) (hypl2:0≤ -4-k+2*a∨0≤ k-2*a)
 (hypn:0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hypt:0≤ yy)
 (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1) (hypx:0≤ -i+e) (hypy:0≤ yr-zz):False:=by
 rcases hypc1 with hypc1|hypc1;{rcases hypn with hypn|hypn;{linarith only[hypE,hypF,hypI,hypM,hypS,hypV,hypa2,hypb0,hypc1,hypc5,hypd3,hypf4,hyph,hypn,hypp,hyptargetBad,hypy]};{rcases hypl2 with hypl2|hypl2;{rcases hypb6 with hypb6|hypb6;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{rcases hypcutkN4gN2zA1 with hypcutkN4gN2zA1|hypcutkN4gN2zA1;{linarith only[hypB,hypC,hypF,hypM,hypV,hypb0,hypb6,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hype4,hypf4,hypg0,hypj,hypl2,hypn,hypt,hyptargetBad,hypy]};{linarith only[hypB,hypE,hypF,hypV,hypb0,hypb6,hypc0,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hypg0,hyph,hypj,hypl2,hypn,hypp,hypt,hyptargetBad,hypy]}}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypB,hypF,hypI,hypV,hypa2,hypb5,hypb6,hypc0,hypc1,hypc5,hyph,hypl2,hypn,hypp,hypt,hyptargetBad,hypy]};{linarith only[hypB,hypE,hypF,hypI,hypV,hypb6,hypc1,hypc5,hypd3,hypf4,hyph,hypl2,hypn,hypt,hyptargetBad,hypy]}}}};{rcases hypn with hypn|hypn;{linarith only[hypE,hypF,hypI,hypM,hypS,hypV,hypa2,hypb0,hypc1,hypc5,hypd3,hypf4,hyph,hypn,hypp,hyptargetBad,hypy]};{rcases hypb6 with hypb6|hypb6;{rcases hypl2 with hypl2|hypl2;{linarith only[hypC,hypa2,hypb1,hypb6,hype4,hypl2,hypp,hypx]};{linarith only[hypB,hypE,hypF,hypI,hypV,hypa2,hypb5,hypb6,hypc1,hypc5,hyph,hypl2,hypn,hypp,hypt,hyptargetBad,hypy]}};{rcases hypcutkN4gN2zA1 with hypcutkN4gN2zA1|hypcutkN4gN2zA1;{linarith only[hypB,hypC,hypF,hypM,hypV,hypa2,hypb0,hypb6,hypc1,hypc5,hypcutkN4gN2zA1,hype4,hypf4,hypg0,hyph,hypj,hypn,hypt,hyptargetBad,hypy]};{linarith only[hypB,hypE,hypF,hypV,hypb6,hypc1,hypc5,hypcutkN4gN2zA1,hypd3,hyph,hypn,hypt,hyptargetBad,hypy]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
