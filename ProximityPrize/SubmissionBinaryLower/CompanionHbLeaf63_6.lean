import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHb63_6_aux0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k+l-o+4*H-2*g)
 (hypJ:0≤ 1-z) (hypK:0≤ H) (hypP:0≤ l-2*s+o)
 (hypQ:0≤ k-2*a-4*R+4*H-2*xr) (hypS:0≤ -k+2*a+4*R-4*H+2*xr) (hypU:0≤ -a-2*d+3*o+i)
 (hypV:0≤ g) (hypX:0≤ -1+d) (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypa9:0≤ k+2*i-m) (hypb0:0≤ a-i+e-m∨0≤ -2-a+i-e+m) (hypb1:0≤ 2+yy+v-g+xr-yr+zz)
 (hypb2:0≤ -xr+yr∨0≤ yr) (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypc1:0≤ a-o-yy+R-g+zz)
 (hypc4:0≤ a-o+2*R-T-2*g+uu) (hypcutaNzA0:a-z≤ 0∨2≤ a-z) (hypcutkP2zA2:k+2*z≤ 4∨8≤ k+2*z)
 (hypd3:0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA) (hypd8:0≤ yr-uu∨0≤ yr-zz)
 (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype6:0≤ yy+v-g+zz+rB) (hype7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg6:0≤ -z∨0≤ -1+z) (hyph:0≤ i-b)
 (hyph3:0≤ 2-rB) (hyph8:0≤ z) (hypj:0≤ -b)
 (hypk6:0≤ -8-xr-rB∨0≤ 4+xr+rB) (hypp:0≤ a-z) (hypq:0≤ -i+e)
 (hypr:0≤ 1-i-H) (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1) (hypx:0≤ yy):False:=by
 rcases hypcutkP2zA2 with hypcutkP2zA2|hypcutkP2zA2;{rcases hypd8 with hypd8|hypd8;{rcases hypb2 with hypb2|hypb2;{rcases hypb6 with hypb6|hypb6;{rcases hypb0 with hypb0|hypb0;{rcases hypf with hypf|hypf|hypf;{linarith only[hypE,hypG,hypJ,hypK,hypP,hypQ,hypV,hypX,hypa3,hypa9,hypb0,hypb1,hypb6,hypc4,hypd3,hypd5,hypd8,hypf,hyph,hypj,hyptargetBad]};{linarith only[hypE,hypG,hypJ,hypK,hypP,hypQ,hypV,hypX,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hypf,hyph,hypj,hypp,hyptargetBad]};{linarith only[hypA,hypE,hypG,hypJ,hypK,hypP,hypQ,hypU,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hypf,hyph,hypj,hypp,hyptargetBad]}};{linarith only[hypA,hypE,hypG,hypK,hypP,hypS,hypV,hypa3,hypa9,hypb0,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hyph,hyph8,hypj,hypp,hypq,hyptargetBad]}};{rcases hypg6 with hypg6|hypg6;{rcases hype7 with hype7|hype7;{rcases hypf with hypf|hypf|hypf;{linarith only[hypE,hypG,hypK,hypP,hypQ,hypV,hypX,hypa3,hypa9,hypb1,hypb6,hypc4,hypd3,hypd5,hypd8,hype7,hypf,hyph8,hypj,hypp,hypq,hyptargetBad]};{linarith only[hypE,hypK,hypP,hypS,hypV,hypX,hypa3,hypb1,hypb2,hypd3,hypd5,hypd9,hypf,hypg6,hyph,hypj,hypp,hyptargetBad]};{linarith only[hypE,hypG,hypK,hypP,hypQ,hypX,hypa3,hypa9,hypb1,hypb6,hypc4,hypd3,hypd5,hypd8,hype7,hypf,hyph8,hypj,hypp,hypq,hypr,hyptargetBad]}};{linarith only[hypA,hypE,hypG,hypK,hypP,hypS,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hypd9,hype7,hypg6,hyph,hypj,hypp,hypq,hyptargetBad]}};{rcases hype7 with hype7|hype7;{linarith only[hypG,hypI,hypK,hypU,hypV,hypX,hypa3,hypa9,hypb6,hypc4,hypd8,hype7,hypg6,hypp,hypq,hypr]};{rcases hypcutaNzA0 with hypcutaNzA0|hypcutaNzA0;{rcases hypf with hypf|hypf|hypf;{rcases hypb0 with hypb0|hypb0;{linarith only[hypB0,hypE,hypG,hypJ,hypK,hypP,hypQ,hypV,hypX,hypa3,hypb0,hypb1,hypb6,hypc4,hypcutaNzA0,hypd3,hypd5,hypd8,hype7,hypf,hyph,hyptargetBad]};{linarith only[hypa9,hypb0,hypcutkP2zA2,hypf,hypg6,hypp,hypq]}};{rcases hypb0 with hypb0|hypb0;{rcases hypk6 with hypk6|hypk6;{linarith only[hypE,hypG,hypJ,hypK,hypP,hypS,hypV,hypa3,hypa9,hypb0,hypb1,hypb2,hypb6,hypc4,hypd8,hype6,hypf,hyph,hypj,hypk6,hypp,hypq,hyptargetBad]};{linarith only[hypB0,hypG,hypJ,hypK,hypP,hypS,hypV,hypa3,hypa9,hypb0,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hype7,hypf,hyph,hyph3,hypk6,hypp,hyptargetBad]}};{linarith only[hypE,hypG,hypK,hypP,hypS,hypV,hypa3,hypa9,hypb0,hypb1,hypb2,hypb6,hypc4,hypcutkP2zA2,hypd3,hypd5,hypd8,hypf,hypg6,hypj,hypp,hypq,hyptargetBad]}};{linarith only[hypA,hypE,hypG,hypK,hypP,hypS,hypX,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypcutkP2zA2,hypd3,hypd5,hypd8,hypf,hypg6,hypj,hypp,hypq,hyptargetBad]}};{linarith only[hypA,hypE,hypG,hypJ,hypK,hypP,hypS,hypV,hypX,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypcutaNzA0,hypd3,hypd5,hypd8,hyph,hypj,hypq,hyptargetBad]}}}}};{linarith only[hypA,hypF,hypJ,hypK,hypP,hypV,hypX,hypa3,hypb2,hypd3,hypd5,hypd9,hyph,hypj,hypp,hyptargetBad]}};{linarith only[hypI,hypJ,hypK,hypP,hypU,hypV,hypX,hypa3,hypc1,hypd3,hypd5,hypd8,hypd9,hyph,hypj,hypp,hyptargetBad,hypx]}};{rcases hypd8 with hypd8|hypd8;{rcases hypb2 with hypb2|hypb2;{rcases hypb6 with hypb6|hypb6;{rcases hypb0 with hypb0|hypb0;{rcases hypf with hypf|hypf|hypf;{linarith only[hypE,hypG,hypJ,hypK,hypP,hypQ,hypV,hypX,hypa3,hypa9,hypb0,hypb1,hypb6,hypc4,hypd3,hypd5,hypd8,hypf,hyph,hypj,hyptargetBad]};{linarith only[hypE,hypG,hypJ,hypK,hypP,hypQ,hypV,hypX,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hypf,hyph,hypj,hypp,hyptargetBad]};{linarith only[hypA,hypE,hypG,hypJ,hypK,hypP,hypQ,hypU,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hypf,hyph,hypj,hypp,hyptargetBad]}};{linarith only[hypA,hypE,hypG,hypK,hypP,hypS,hypV,hypa3,hypa9,hypb0,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hyph,hyph8,hypj,hypp,hypq,hyptargetBad]}};{linarith only[hypA,hypE,hypG,hypJ,hypK,hypP,hypS,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypcutkP2zA2,hypd3,hypd5,hypd8,hypd9,hyph,hypj,hypp,hypq,hyptargetBad]}};{linarith only[hypA,hypF,hypJ,hypK,hypP,hypV,hypX,hypa3,hypb2,hypd3,hypd5,hypd9,hyph,hypj,hypp,hyptargetBad]}};{linarith only[hypI,hypJ,hypK,hypP,hypU,hypV,hypX,hypa3,hypc1,hypd3,hypd5,hypd8,hypd9,hyph,hypj,hypp,hyptargetBad,hypx]}}

theorem blockHb63_6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k+l-o+4*H-2*g)
 (hypJ:0≤ 1-z) (hypK:0≤ H) (hypP:0≤ -s∨0≤ l-2*s+o)
 (hypQ:0≤ k-2*a-4*R+4*H-2*xr) (hypS:0≤ -k+2*a+4*R-4*H+2*xr) (hypU:0≤ -a-2*d+3*o+i)
 (hypV:0≤ g) (hypW:0≤ l+2*a-o+4*R-2*g+2*yr) (hypX:0≤ -1+d)
 (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypa9:0≤ k+2*i-m) (hypb0:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (hypb1:0≤ 2+yy+v-g+xr-yr+zz) (hypb2:0≤ -xr+yr∨0≤ yr) (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (hypc0:0≤ -yy) (hypc1:0≤ a-o-yy+R-g+zz) (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (hypc3:0≤ -a+o-2*R+T+2*g-uu) (hypc4:0≤ a-o+2*R-T-2*g+uu) (hypc6:0≤ 2*o+4*g-m)
 (hypc9:0≤ 2*a+2*i+4*R+m) (hypcutRNTPxrPuuN2zzA3:R-T+xr+uu-2*zz≤ 0∨4≤ R-T+xr+uu-2*zz) (hypcutaNzA0:a-z≤ 0∨2≤ a-z)
 (hypcutkP2zA2:k+2*z≤ 4∨8≤ k+2*z) (hypd3:0≤ -4-yy+g+rA∨0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA)
 (hypd8:0≤ yr-uu∨0≤ yr-zz) (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype6:0≤ yy+v-g+zz+rB)
 (hype7:0≤ -k-2*z∨0≤ -4+k+2*z) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg3:0≤ 2-rA)
 (hypg6:0≤ -z∨0≤ -1+z) (hyph:0≤ i-b) (hyph3:0≤ 2-rB)
 (hyph8:0≤ z) (hypj:0≤ -b) (hypk6:0≤ -8-xr-rB∨0≤ 4+xr+rB)
 (hypp:0≤ a-z) (hypq:0≤ -i+e) (hypr:0≤ 1-i-H)
 (hypt:0≤ -l+2*s-o) (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1) (hypx:0≤ yy):False:=by
 rcases hypP with hypP|hypP;{linarith only[hypB0,hypE,hypI,hypK,hypP,hypQ,hypU,hypV,hypW,hypX,hypa9,hypb1,hypc9,hyph,hyph8,hypp,hypt,hyptargetBad]};{rcases hypd3 with hypd3|hypd3;{rcases hypd8 with hypd8|hypd8;{rcases hypb6 with hypb6|hypb6;{linarith only[hypA,hypE,hypG,hypJ,hypK,hypP,hypQ,hypU,hypa3,hypa9,hypb1,hypb6,hypc4,hypc6,hypd3,hypd5,hypd8,hypg3,hyph,hypj,hypp,hyptargetBad,hypx]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypE,hypG,hypJ,hypK,hypP,hypS,hypX,hypa3,hypa9,hypb1,hypb2,hypb6,hypc4,hypd3,hypd5,hypd8,hypg3,hyph,hypj,hypp,hypq,hyptargetBad,hypx]};{linarith only[hypA,hypF,hypG,hypJ,hypK,hypP,hypX,hypa3,hypa9,hypb2,hypb6,hypc2,hypc4,hypd8,hyph,hypj,hypp,hypq,hyptargetBad]}}};{rcases hypcutRNTPxrPuuN2zzA3 with hypcutRNTPxrPuuN2zzA3|hypcutRNTPxrPuuN2zzA3;{linarith only[hypE,hypI,hypS,hypa3,hypc0,hypc4,hypcutRNTPxrPuuN2zzA3,hypd3,hypd8,hypg3,hypx]};{linarith only[hypA,hypJ,hypK,hypP,hypQ,hypU,hypa3,hypa9,hypc1,hypc3,hypc6,hypc9,hypcutRNTPxrPuuN2zzA3,hypd5,hypd8,hypg3,hyph,hypj,hyptargetBad,hypx]}}};{exact blockHb63_6_aux0 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypX hypa3 hypa9 hypb0 hypb1 hypb2 hypb6 hypc1 hypc4 hypcutaNzA0 hypcutkP2zA2 hypd3 hypd5 hypd8 hypd9 hype6 hype7 hypf hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hyptargetBad hypx}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
