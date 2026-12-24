import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHa63_7 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypB:0≤ H) (hypC:0≤ k+2*i-m) (hypE:0≤ g)
 (hypF:0≤ a-o-yy+R-g+zz) (hypQ:0≤ a-o+2*R-T-2*g+uu) (hypV:0≤ yy+v-g+rA)
 (hypa1:0≤ -l-o+2*i-2*g+2*m) (hypa2:0≤ -a-2*d+3*o+i) (hypb0:0≤ 1-z)
 (hypb1:0≤ 1-e) (hypc0:0≤ -k+2*a+4*R-4*H+2*xr) (hypc1:0≤ -xr∨0≤ -yr)
 (hypc4:0≤ -a+o+yy-R+g-zz) (hypc5:0≤ l-2*s+o) (hypcutkN2zNxrA1:0≤ k-2*z-xr)
 (hypd3:0≤ i) (hypg0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hyph:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hyph3:0≤ -2*yy-2*R+2*T+2*g) (hypj:0≤ b) (hypk8:0≤ -4-3*R-T)
 (hypn:0≤ -yy+g-rA) (hypp:0≤ 1+2*d-o) (hypt:0≤ yy)
 (hyptargetBad:2*k-3*s+3*a+8*d-3*o-4*z+8*i+2*yy+8*H+v≤ -1) (hypx:0≤ -i+e) (hypy:0≤ yr-uu):False:=by
 rcases hypc1 with hypc1|hypc1;{linarith only[hypB,hypC,hypV,hypa1,hypa2,hypb0,hypb1,hypc0,hypc1,hypc5,hypcutkN2zNxrA1,hypg0,hyph3,hypj,hypk8,hypn,hypp,hypt,hyptargetBad,hypx]};{linarith only[hypB,hypE,hypF,hypQ,hypV,hypa2,hypc0,hypc1,hypc4,hypc5,hypcutkN2zNxrA1,hypd3,hypg0,hyph,hyph3,hypj,hypk8,hypn,hypp,hypt,hyptargetBad,hypy]}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
