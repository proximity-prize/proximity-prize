import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHb63_2_aux0 {k l s a d o z i b yy R H T v g e m yr uu zz rA:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ k+l-o+4*H-2*g) (hypJ:0≤ 1-z) (hypK:0≤ H)
 (hypN:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (hypP:0≤ -s∨0≤ l-2*s+o) (hypU:0≤ -a-2*d+3*o+i)
 (hypV:0≤ g) (hypX:0≤ -d) (hypa2:0≤ -R+T)
 (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypa9:0≤ k+2*i-m) (hypb5:0≤ -1-d∨0≤ d)
 (hypc0:0≤ -g) (hypc1:0≤ a-o-yy+R-g+zz) (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (hypc4:0≤ a-o+2*R-T-2*g+uu) (hypc6:0≤ 2*o+4*g-m) (hypc9:0≤ 2*a+2*i+4*R+m)
 (hypd3:0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA) (hypd8:0≤ yr-uu∨0≤ yr-zz)
 (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype7:0≤ -k-2*z∨0≤ -4+k+2*z) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hypg6:0≤ -z∨0≤ -1+z) (hyph:0≤ i-b) (hyph8:0≤ z)
 (hypj:0≤ -m) (hypp:0≤ a-z) (hypq:0≤ -i+e)
 (hypr:0≤ 1-i-H) (hypt:0≤ -l+2*s-o) (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1)
 (hypx:0≤ yy):False:=by
 rcases hypP with hypP|hypP;{rcases hypf with hypf|hypf|hypf;{rcases hypb5 with hypb5|hypb5;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{rcases hypd8 with hypd8|hypd8;{linarith only[hypB0,hypI,hypP,hypU,hypV,hypa2,hypa3,hypb5,hypc4,hypd3,hypd5,hypd8,hyph,hypp,hypt,hyptargetBad]};{linarith only[hypB0,hypI,hypP,hypU,hypV,hypa3,hypb5,hypc1,hypd3,hypd5,hypd8,hyph,hypp,hypt,hyptargetBad,hypx]}}};{rcases hypd8 with hypd8|hypd8;{linarith only[hypB0,hypI,hypP,hypU,hypV,hypa2,hypa3,hypc4,hypd3,hypd5,hypd8,hypf,hyph,hyph8,hypp,hypt,hyptargetBad]};{linarith only[hypB0,hypI,hypP,hypU,hypV,hypa3,hypc1,hypd3,hypd5,hypd8,hypf,hyph,hyph8,hypp,hypt,hyptargetBad,hypx]}};{linarith only[hypc0,hypf]}};{rcases hypd8 with hypd8|hypd8;{rcases hypf with hypf|hypf|hypf;{rcases hypb5 with hypb5|hypb5;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{rcases hype7 with hype7|hype7;{linarith only[hypA,hypI,hypK,hypU,hypV,hypa2,hypa3,hypa9,hypb5,hypc2,hypc4,hypc9,hypd8,hype7,hypf,hyph,hypq,hyptargetBad]};{linarith only[hypA,hypB0,hypJ,hypK,hypP,hypU,hypV,hypa2,hypa3,hypb5,hypc4,hypc9,hypd3,hypd5,hypd8,hype7,hyph,hypj,hyptargetBad]}}};{rcases hype7 with hype7|hype7;{rcases hypb5 with hypb5|hypb5;{linarith only[hypK,hypU,hypb5,hypf,hyph8,hypp,hypr]};{rcases hypN with hypN|hypN|hypN|hypN|hypN;{linarith only[hypI,hypK,hypN,hypP,hypU,hypV,hypX,hypa2,hypa3,hypa9,hypc4,hypc9,hypd3,hypd5,hypd8,hypf,hypp,hyptargetBad]};{linarith only[hypI,hypK,hypN,hypP,hypU,hypV,hypa2,hypa3,hypa9,hypb5,hypc4,hypc9,hypd3,hypd5,hypd8,hypf,hyph,hypp,hyptargetBad]};{linarith only[hypK,hypN,hypU,hypX,hypf,hypr]};{rcases hypg6 with hypg6|hypg6;{linarith only[hypK,hypN,hypP,hypV,hypa2,hypa3,hypb5,hypc4,hypc9,hypd3,hypd5,hypd8,hypd9,hypg6,hyph,hypj,hypr,hyptargetBad]};{linarith only[hypN,hype7,hypg6]}};{linarith only[hypI,hypK,hypN,hypP,hypU,hypV,hypX,hypa2,hypa3,hypa9,hypc4,hypc9,hypd3,hypd5,hypd8,hypf,hyph,hypp,hyptargetBad]}}};{linarith only[hypF,hypJ,hypK,hypP,hypU,hypV,hypa2,hypa3,hypc4,hypc6,hypc9,hypd8,hype7,hypf,hyph,hypr,hyptargetBad]}};{linarith only[hypc0,hypf]}};{rcases hypf with hypf|hypf|hypf;{rcases hypb5 with hypb5|hypb5;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{rcases hype7 with hype7|hype7;{linarith only[hypI,hypK,hypP,hypU,hypV,hypa3,hypb5,hypc1,hypd3,hypd5,hypd8,hypd9,hype7,hypf,hyph,hypp,hypq,hyptargetBad,hypx]};{linarith only[hypA,hypB0,hypJ,hypK,hypP,hypU,hypV,hypa3,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hype7,hyph,hypj,hyptargetBad,hypx]}}};{rcases hype7 with hype7|hype7;{rcases hypb5 with hypb5|hypb5;{linarith only[hypK,hypU,hypb5,hypf,hyph8,hypp,hypr]};{rcases hypN with hypN|hypN|hypN|hypN|hypN;{linarith only[hypI,hypK,hypN,hypP,hypU,hypV,hypX,hypa3,hypa9,hypc1,hypc9,hypd3,hypd5,hypd8,hypf,hypp,hyptargetBad,hypx]};{linarith only[hypI,hypK,hypN,hypP,hypU,hypV,hypa3,hypa9,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hypf,hyph,hypp,hyptargetBad,hypx]};{linarith only[hypK,hypN,hypU,hypX,hypf,hypr]};{rcases hypg6 with hypg6|hypg6;{linarith only[hypK,hypN,hypP,hypV,hypa3,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg6,hyph,hypj,hypr,hyptargetBad,hypx]};{linarith only[hypN,hype7,hypg6]}};{linarith only[hypI,hypK,hypN,hypP,hypU,hypV,hypX,hypa3,hypa9,hypc1,hypc9,hypd3,hypd5,hypd8,hypf,hyph,hypp,hyptargetBad,hypx]}}};{linarith only[hypF,hypJ,hypK,hypP,hypU,hypa3,hypc0,hypc1,hypc6,hypc9,hypd8,hype7,hypf,hyph,hypr,hyptargetBad,hypx]}};{linarith only[hypc0,hypf]}}}

private theorem blockHb63_2_aux1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k+l-o+4*H-2*g) (hypJ:0≤ 1-z)
 (hypK:0≤ H) (hypP:0≤ -s∨0≤ l-2*s+o) (hypQ:0≤ k-2*a-4*R+4*H-2*xr)
 (hypS:0≤ -k+2*a+4*R-4*H+2*xr) (hypU:0≤ -a-2*d+3*o+i) (hypV:0≤ g)
 (hypW:0≤ l+2*a-o+4*R-2*g+2*yr) (hypX:0≤ -d) (hypa2:0≤ -4+R-T)
 (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypa9:0≤ k+2*i-m) (hypb1:0≤ 2+yy+v-g+xr-yr+zz)
 (hypb5:0≤ -1-d∨0≤ d) (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypc0:0≤ -g)
 (hypc3:0≤ -a+o-2*R+T+2*g-uu) (hypc4:0≤ a-o+2*R-T-2*g+uu) (hypc6:0≤ 2*o+4*g-m)
 (hypcutRNTA2:R-T≤ 4∨8≤ R-T) (hypcutsA1:s≤ 1∨2≤ s) (hypd8:0≤ yr-uu)
 (hype4:0≤ -yr+uu) (hype6:0≤ yy+v-g+zz+rB) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hypg6:0≤ -z∨0≤ -1+z) (hyph:0≤ i-b) (hyph3:0≤ 2-rB)
 (hyph8:0≤ z) (hypj:0≤ -m) (hypk6:0≤ -8-xr-rB∨0≤ 4+xr+rB)
 (hypp:0≤ a-z) (hypq:0≤ -i+e) (hypr:0≤ 1-i-H)
 (hypt:0≤ -l+2*s-o) (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1):False:=by
 rcases hypk6 with hypk6|hypk6;{rcases hypP with hypP|hypP;{rcases hypb5 with hypb5|hypb5;{rcases hypf with hypf|hypf|hypf;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{linarith only[hypK,hypU,hypb5,hypf,hyph8,hypp,hypr]};{linarith only[hypc0,hypf]}};{linarith only[hypB0,hypE,hypI,hypP,hypQ,hypU,hypV,hypW,hypa2,hypb1,hypb5,hypc3,hype4,hyph,hyph8,hypp,hypt,hyptargetBad]}};{rcases hypb5 with hypb5|hypb5;{rcases hypf with hypf|hypf|hypf;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{linarith only[hypK,hypU,hypb5,hypf,hyph8,hypp,hypr]};{linarith only[hypc0,hypf]}};{rcases hypcutRNTA2 with hypcutRNTA2|hypcutRNTA2;{rcases hypb6 with hypb6|hypb6;{rcases hypg6 with hypg6|hypg6;{linarith only[hypE,hypG,hypI,hypK,hypP,hypS,hypU,hypV,hypa3,hypa9,hypb5,hypb6,hypc4,hypcutRNTA2,hypd8,hype6,hypg6,hyph,hypk6,hypp,hypr,hyptargetBad]};{rcases hypf with hypf|hypf|hypf;{linarith only[hypE,hypG,hypI,hypJ,hypK,hypP,hypS,hypU,hypV,hypa3,hypa9,hypb5,hypb6,hypc4,hypcutRNTA2,hypd8,hype6,hypf,hyph,hypk6,hypp,hypq,hyptargetBad]};{rcases hypcutsA1 with hypcutsA1|hypcutsA1;{linarith only[hypE,hypI,hypS,hypU,hypV,hypX,hypa3,hypc4,hypcutRNTA2,hypcutsA1,hypd8,hype6,hypf,hypg6,hyph,hypk6,hypp,hypt,hyptargetBad]};{linarith only[hypE,hypG,hypJ,hypK,hypP,hypS,hypU,hypV,hypX,hypa3,hypa9,hypb5,hypb6,hypc4,hypcutRNTA2,hypcutsA1,hypd8,hype6,hypf,hypg6,hyph,hypk6,hypr,hyptargetBad]}};{linarith only[hypc0,hypf]}}};{linarith only[hypE,hypG,hypI,hypJ,hypK,hypP,hypS,hypV,hypa3,hypa9,hypb5,hypb6,hypc4,hypcutRNTA2,hypd8,hype6,hyph,hypj,hypk6,hypp,hypq,hypr,hyptargetBad]}};{rcases hypb6 with hypb6|hypb6;{rcases hypcutsA1 with hypcutsA1|hypcutsA1;{rcases hypg6 with hypg6|hypg6;{linarith only[hypE,hypG,hypK,hypP,hypQ,hypV,hypa3,hypa9,hypb1,hypb5,hypb6,hypc4,hypcutRNTA2,hypcutsA1,hypd8,hypg6,hyph,hypj,hypp,hyptargetBad]};{rcases hypf with hypf|hypf|hypf;{linarith only[hypE,hypG,hypJ,hypK,hypP,hypQ,hypV,hypa3,hypa9,hypb1,hypb5,hypb6,hypc4,hypcutRNTA2,hypd8,hypf,hyph,hypj,hypp,hypq,hyptargetBad]};{linarith only[hypE,hypI,hypQ,hypU,hypV,hypW,hypX,hypb1,hypc3,hypcutRNTA2,hypcutsA1,hype4,hypf,hypg6,hyph,hypp,hypt,hyptargetBad]};{linarith only[hypc0,hypf]}}};{linarith only[hypE,hypG,hypJ,hypK,hypP,hypQ,hypV,hypa3,hypa9,hypb1,hypb5,hypb6,hypc4,hypcutRNTA2,hypcutsA1,hypd8,hyph,hypj,hypr,hyptargetBad]}};{linarith only[hypE,hypG,hypK,hypP,hypQ,hypV,hypa3,hypa9,hypb1,hypb5,hypb6,hypc4,hypcutRNTA2,hypd8,hyph,hypj,hypp,hypq,hypr,hyptargetBad]}}}}};{rcases hypP with hypP|hypP;{rcases hypb5 with hypb5|hypb5;{rcases hypf with hypf|hypf|hypf;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{linarith only[hypK,hypU,hypb5,hypf,hyph8,hypp,hypr]};{linarith only[hypc0,hypf]}};{linarith only[hypB0,hypE,hypI,hypP,hypQ,hypU,hypV,hypW,hypa2,hypb1,hypb5,hypc3,hype4,hyph,hyph8,hypp,hypt,hyptargetBad]}};{rcases hypf with hypf|hypf|hypf;{rcases hypb6 with hypb6|hypb6;{linarith only[hypA,hypE,hypG,hypP,hypQ,hypV,hypa2,hypa3,hypb6,hypc4,hypc6,hypd8,hype6,hypf,hyph,hyph3,hyph8,hypj,hypk6,hypp,hypq,hyptargetBad]};{linarith only[hypA,hypE,hypG,hypP,hypQ,hypV,hypa2,hypa3,hypb6,hypc4,hypc6,hypd8,hype6,hypf,hyph,hyph3,hyph8,hypj,hypk6,hypp,hypq,hyptargetBad]}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypE,hypG,hypK,hypP,hypQ,hypV,hypa2,hypa3,hypb6,hypc4,hypc6,hypd8,hype6,hypf,hyph,hyph3,hyph8,hypj,hypk6,hypp,hypr,hyptargetBad]};{linarith only[hypE,hypG,hypK,hypP,hypQ,hypV,hypa2,hypa3,hypb6,hypc4,hypc6,hypd8,hype6,hypf,hyph,hyph3,hyph8,hypj,hypk6,hypp,hypq,hypr,hyptargetBad]}};{linarith only[hypc0,hypf]}}}

theorem blockHb63_2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k+l-o+4*H-2*g)
 (hypJ:0≤ 1-z) (hypK:0≤ H) (hypN:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (hypP:0≤ -s∨0≤ l-2*s+o) (hypQ:0≤ k-2*a-4*R+4*H-2*xr) (hypS:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypU:0≤ -a-2*d+3*o+i) (hypV:0≤ g) (hypW:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypX:0≤ -d∨0≤ -1+d) (hypa2:0≤ -R+T∨0≤ -4+R-T) (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypa9:0≤ k+2*i-m) (hypb1:0≤ 2+yy+v-g+xr-yr+zz) (hypb5:0≤ -1-d∨0≤ d)
 (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypc0:0≤ -g) (hypc1:0≤ a-o-yy+R-g+zz)
 (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypc3:0≤ -a+o-2*R+T+2*g-uu) (hypc4:0≤ a-o+2*R-T-2*g+uu)
 (hypc6:0≤ 2*o+4*g-m) (hypc9:0≤ 2*a+2*i+4*R+m) (hypcutRNTA2:R-T≤ 4∨8≤ R-T)
 (hypcutsA1:s≤ 1∨2≤ s) (hypd3:0≤ -4-yy+g+rA∨0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA)
 (hypd8:0≤ yr-uu∨0≤ yr-zz) (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype4:0≤ uu-zz∨0≤ -yr+uu)
 (hype6:0≤ yy+v-g+zz+rB) (hype7:0≤ -k-2*z∨0≤ -4+k+2*z) (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hypg3:0≤ 2-rA) (hypg6:0≤ -z∨0≤ -1+z) (hyph:0≤ i-b)
 (hyph3:0≤ 2-rB) (hyph8:0≤ z) (hypj:0≤ -m)
 (hypk6:0≤ -8-xr-rB∨0≤ 4+xr+rB) (hypp:0≤ a-z) (hypq:0≤ -i+e)
 (hypr:0≤ 1-i-H) (hypt:0≤ -l+2*s-o) (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1)
 (hypx:0≤ yy):False:=by
 rcases hypX with hypX|hypX;{rcases hypd3 with hypd3|hypd3;{linarith only[hypc0,hypd3,hypg3,hypx]};{rcases hypa2 with hypa2|hypa2;{exact blockHb63_2_aux0 hypA hypB0 hypF hypI hypJ hypK hypN hypP hypU hypV hypX hypa2 hypa3 hypa9 hypb5 hypc0 hypc1 hypc2 hypc4 hypc6 hypc9 hypd3 hypd5 hypd8 hypd9 hype7 hypf hypg6 hyph hyph8 hypj hypp hypq hypr hypt hyptargetBad hypx};{rcases hype4 with hype4|hype4;{linarith only[hypa2,hypc0,hypc1,hypc3,hype4,hypx]};{rcases hypd8 with hypd8|hypd8;{exact blockHb63_2_aux1 hypA hypB0 hypE hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypW hypX hypa2 hypa3 hypa9 hypb1 hypb5 hypb6 hypc0 hypc3 hypc4 hypc6 hypcutRNTA2 hypcutsA1 hypd8 hype4 hype6 hypf hypg6 hyph hyph3 hyph8 hypj hypk6 hypp hypq hypr hypt hyptargetBad};{linarith only[hypa2,hypc0,hypc1,hypc3,hypd8,hype4,hypx]}}}}};{rcases hypP with hypP|hypP;{linarith only[hypB0,hypE,hypI,hypK,hypP,hypQ,hypU,hypV,hypW,hypX,hypa9,hypb1,hypc9,hyph,hyph8,hypp,hypt,hyptargetBad]};{rcases hypd3 with hypd3|hypd3;{linarith only[hypc0,hypd3,hypg3,hypx]};{rcases hypd8 with hypd8|hypd8;{rcases hypb6 with hypb6|hypb6;{linarith only[hypE,hypG,hypI,hypJ,hypK,hypP,hypQ,hypU,hypV,hypX,hypa3,hypb1,hypb6,hypc4,hypd3,hypd5,hypd8,hyph,hypj,hypp,hypr,hyptargetBad]};{linarith only[hypE,hypG,hypI,hypK,hypP,hypQ,hypU,hypV,hypX,hypa3,hypb1,hypb6,hypc4,hypd3,hypd5,hypd8,hyph,hyph8,hypj,hypp,hypq,hypr,hyptargetBad]}};{linarith only[hypI,hypJ,hypK,hypP,hypU,hypV,hypX,hypa3,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hyph,hypj,hypr,hyptargetBad,hypx]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
