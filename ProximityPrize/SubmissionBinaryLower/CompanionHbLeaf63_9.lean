import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem blockHb63_9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k+l-o+4*H-2*g)
 (hypJ:0≤ 1-z) (hypK:0≤ H) (hypP:0≤ -s∨0≤ l-2*s+o)
 (hypQ:0≤ k-2*a-4*R+4*H-2*xr) (hypU:0≤ -a-2*d+3*o+i) (hypV:0≤ g)
 (hypW:0≤ l+2*a-o+4*R-2*g+2*yr) (hypX:0≤ -1+d) (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypa9:0≤ k+2*i-m) (hypb1:0≤ 2+yy+v-g+xr-yr+zz) (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (hypc1:0≤ a-o-yy+R-g+zz) (hypc4:0≤ a-o+2*R-T-2*g+uu) (hypc9:0≤ 2*a+2*i+4*R+m)
 (hypd3:0≤ -4-yy+g+rA∨0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA) (hypd8:0≤ yr-uu∨0≤ yr-zz)
 (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hypg3:0≤ 2-rA) (hyph:0≤ i-b)
 (hyph8:0≤ z) (hypj:0≤ -m) (hypp:0≤ a-z)
 (hypq:0≤ -i+e) (hypr:0≤ 1-i-H) (hypt:0≤ -l+2*s-o)
 (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1) (hypx:0≤ yy):False:=by
 rcases hypP with hypP|hypP;{linarith only[hypB0,hypE,hypI,hypK,hypP,hypQ,hypU,hypV,hypW,hypX,hypa9,hypb1,hypc9,hyph,hyph8,hypp,hypt,hyptargetBad]};{rcases hypd8 with hypd8|hypd8;{rcases hypb6 with hypb6|hypb6;{linarith only[hypE,hypF,hypG,hypI,hypJ,hypK,hypP,hypQ,hypU,hypV,hypX,hypa3,hypb1,hypb6,hypc4,hypd8,hyph,hypj,hypp,hypr,hyptargetBad]};{linarith only[hypE,hypF,hypG,hypI,hypJ,hypK,hypP,hypQ,hypU,hypV,hypX,hypa3,hypb1,hypb6,hypc4,hypd8,hyph,hyph8,hypj,hypp,hypq,hypr,hyptargetBad]}};{rcases hypd3 with hypd3|hypd3;{linarith only[hypA,hypI,hypJ,hypK,hypP,hypU,hypa3,hypc1,hypc9,hypd3,hypd5,hypd8,hypg3,hyph,hypj,hypp,hypr,hyptargetBad,hypx]};{linarith only[hypI,hypJ,hypK,hypP,hypU,hypV,hypX,hypa3,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hyph,hypj,hypr,hyptargetBad,hypx]}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
