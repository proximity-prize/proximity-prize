import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_5 {k l s a d o z i b yy R H T v g e m xr yr uu rA:ℤ}
 (hypA:0≤ 2*o+4*g-3*m) (hypB:0≤ H) (hypC:0≤ k+2*i-m)
 (hypE:0≤ g) (hypI:0≤ a-z) (hypQ:0≤ a-o+2*R-T-2*g+uu)
 (hypV:0≤ yy+v-g+rA) (hypW:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m) (hypa1:0≤ -l-o+2*i-2*g+2*m)
 (hypb0:0≤ 1-z) (hypb1:0≤ 1-e) (hypb5:0≤ a)
 (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr) (hypc5:0≤ l-2*s+o)
 (hypcutkN2zNxrA1:0≤ k-2*z-xr) (hypd3:0≤ i) (hypf4:0≤ xr-yr)
 (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hyph3:0≤ l+o+2*T+2*g) (hypj:0≤ b)
 (hypk8:0≤ -4-3*R-T) (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o)
 (hypparity:m≤0∨m≤a+e-i∨m≤k+2*i-1∨z+e-i≤0∨2≤z+e-i) (hypt:0≤ yy) (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1)
 (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypparity with hypparity|hypparity|hypparity|hypparity|hypparity;{linarith only[hypA,hypB,hypC,hypE,hypV,hypa1,hypb5,hypc0,hypc5,hypcutkN2zNxrA1,hypd3,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad]};{rcases hypW with hypW|hypW;{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypC,hypV,hypW,hypa1,hypb0,hypb1,hypc0,hypc1,hypc5,hypcutkN2zNxrA1,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad]};{linarith only[hypA,hypB,hypC,hypQ,hypV,hypW,hypa1,hypb0,hypb1,hypc0,hypc1,hypc5,hypcutkN2zNxrA1,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad,hypy]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypC,hypV,hypW,hypa1,hypb0,hypb1,hypc0,hypc1,hypc5,hypcutkN2zNxrA1,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad]};{linarith only[hypA,hypB,hypC,hypQ,hypV,hypW,hypa1,hypb0,hypb1,hypc0,hypc1,hypc5,hypcutkN2zNxrA1,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad,hypy]}}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypE,hypI,hypV,hypa1,hypb0,hypc0,hypc1,hypc5,hypcutkN2zNxrA1,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad]};{linarith only[hypA,hypB,hypE,hypI,hypQ,hypV,hypa1,hypb0,hypc0,hypc1,hypc5,hypcutkN2zNxrA1,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad,hypy]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypC,hypQ,hypV,hypa1,hypb1,hypc1,hypc5,hypf4,hypg0,hyph3,hypj,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad,hypx,hypy]};{linarith only[hypA,hypB,hypC,hypQ,hypV,hypa1,hypb1,hypc1,hypc5,hypg0,hyph3,hypj,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad,hypx,hypy]}};{rcases hypc1 with hypc1|hypc1;{linarith only[hypA,hypB,hypC,hypE,hypV,hypa1,hypb0,hypb1,hypc0,hypc1,hypc5,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad]};{linarith only[hypA,hypB,hypC,hypE,hypQ,hypV,hypa1,hypb0,hypb1,hypc1,hypc5,hyph3,hypk8,hypn,hypp,hypparity,hypt,hyptargetBad,hypy]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
