import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHb63_11_aux0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k-2*a-4*R+4*H)
 (hypJ:0≤ 1-z) (hypK:0≤ H) (hypP:0≤ l-2*s+o)
 (hypQ:0≤ k-2*a-4*R+4*H-2*xr) (hypS:0≤ -k+2*a+4*R-4*H+2*xr) (hypU:0≤ -a-2*d+3*o+i)
 (hypV:0≤ g) (hypX:0≤ -1+d) (hypa2:0≤ -4+R-T)
 (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypa4:0≤ -xr∨0≤ -yr) (hypa9:0≤ k+2*i-m)
 (hypb1:0≤ 2+yy+v-g+xr-yr+zz) (hypb2:0≤ -xr+yr∨0≤ yr) (hypb5:0≤ -1-d∨0≤ d)
 (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypc0:0≤ -yy) (hypc1:0≤ a-o-yy+R-g+zz)
 (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypc3:0≤ -a+o-2*R+T+2*g-uu) (hypc4:0≤ a-o+2*R-T-2*g+uu)
 (hypc6:0≤ 2*o+4*g-m) (hypc9:0≤ 2*a+2*i+4*R+m) (hypcutRNTPxrPuuN2zzA3:R-T+xr+uu-2*zz≤ 0∨4≤ R-T+xr+uu-2*zz)
 (hypcutkN2zNxrNuuA1:k-2*z-xr-uu≤ -4∨0≤ k-2*z-xr-uu) (hypd3:0≤ -4-yy+g+rA∨0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA)
 (hypd8:0≤ yr-uu∨0≤ yr-zz) (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype4:0≤ uu-zz∨0≤ -yr+uu)
 (hype7:0≤ -k-2*z∨0≤ -4+k+2*z) (hypg3:0≤ 2-rA) (hypg6:0≤ -z∨0≤ -1+z)
 (hyph:0≤ i-b) (hyph8:0≤ z) (hypj:0≤ -1+k+2*i-m)
 (hypp:0≤ a-z) (hypq:0≤ -i+e) (hypr:0≤ 1-i-H)
 (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1) (hypx:0≤ yy):False:=by
 rcases hype4 with hype4|hype4;{rcases hypd8 with hypd8|hypd8;{linarith only[hypA,hypJ,hypK,hypP,hypQ,hypU,hypX,hypa2,hypa3,hypb1,hypc1,hypc3,hypc9,hypd8,hype4,hyph,hypj,hypr,hyptargetBad,hypx]};{rcases hypd3 with hypd3|hypd3;{linarith only[hypJ,hypK,hypP,hypQ,hypX,hypa3,hypb1,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg3,hyph,hypj,hypr,hyptargetBad,hypx]};{rcases hypcutRNTPxrPuuN2zzA3 with hypcutRNTPxrPuuN2zzA3|hypcutRNTPxrPuuN2zzA3;{rcases hype7 with hype7|hype7;{rcases hypb5 with hypb5|hypb5;{linarith only[hypA,hypE,hypI,hypK,hypS,hypa9,hypb5,hypc0,hypc4,hypc9,hypcutRNTPxrPuuN2zzA3,hyph8,hypp,hypr]};{rcases hypg6 with hypg6|hypg6;{linarith only[hypI,hypK,hypP,hypV,hypa3,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg6,hyph,hypj,hypr,hyptargetBad,hypx]};{linarith only[hypI,hypc9,hype7,hypg6,hypj,hypr]}}};{linarith only[hypA,hypB0,hypJ,hypK,hypP,hypS,hypV,hypa3,hypa9,hypc4,hypc6,hypc9,hypcutRNTPxrPuuN2zzA3,hypd3,hypd5,hypd8,hype7,hyph,hypp,hyptargetBad]}};{linarith only[hypA,hypJ,hypK,hypP,hypQ,hypU,hypV,hypa3,hypc1,hypc3,hypc6,hypc9,hypcutRNTPxrPuuN2zzA3,hypd3,hypd5,hypd8,hyph,hypj,hypr,hyptargetBad,hypx]}}}};{rcases hypd8 with hypd8|hypd8;{rcases hypb6 with hypb6|hypb6;{linarith only[hypG,hypI,hypJ,hypK,hypP,hypV,hypX,hypa2,hypa3,hypb6,hypc4,hypd5,hypd8,hypg3,hyph,hypj,hypp,hypr,hyptargetBad,hypx]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypF,hypG,hypI,hypJ,hypK,hypP,hypS,hypa2,hypa3,hypb2,hypb6,hypc4,hypd5,hypd8,hypg3,hyph,hypj,hypp,hypq,hypr,hyptargetBad,hypx]};{rcases hypa4 with hypa4|hypa4;{linarith only[hypA,hypF,hypG,hypJ,hypK,hypP,hypS,hypa2,hypa3,hypa4,hypb2,hypb6,hypc4,hypd5,hypd8,hypg3,hyph,hypj,hypp,hypq,hypr,hyptargetBad,hypx]};{rcases hypcutkN2zNxrNuuA1 with hypcutkN2zNxrNuuA1|hypcutkN2zNxrNuuA1;{linarith only[hypB0,hypG,hypJ,hypQ,hypa4,hypb6,hypc4,hypc6,hypcutkN2zNxrNuuA1,hypd8,hyph,hypj,hypq,hypr]};{rcases hypg6 with hypg6|hypg6;{linarith only[hypA,hypG,hypK,hypP,hypX,hypa3,hypb2,hypb6,hypc2,hypc4,hypd5,hypd8,hypg3,hypg6,hyph,hypj,hypp,hypq,hypr,hyptargetBad,hypx]};{linarith only[hypA,hypF,hypG,hypK,hypP,hypS,hypX,hypa3,hypb2,hypb6,hypc4,hypcutkN2zNxrNuuA1,hypd5,hype4,hypg3,hypg6,hyph,hypj,hypp,hypq,hyptargetBad,hypx]}}}}}};{rcases hypd3 with hypd3|hypd3;{linarith only[hypJ,hypK,hypP,hypQ,hypX,hypa3,hypb1,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg3,hyph,hypj,hypr,hyptargetBad,hypx]};{rcases hypcutRNTPxrPuuN2zzA3 with hypcutRNTPxrPuuN2zzA3|hypcutRNTPxrPuuN2zzA3;{rcases hype7 with hype7|hype7;{rcases hypb5 with hypb5|hypb5;{linarith only[hypA,hypE,hypI,hypK,hypS,hypa9,hypb5,hypc0,hypc4,hypc9,hypcutRNTPxrPuuN2zzA3,hyph8,hypp,hypr]};{rcases hypg6 with hypg6|hypg6;{linarith only[hypI,hypK,hypP,hypV,hypa3,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg6,hyph,hypj,hypr,hyptargetBad,hypx]};{linarith only[hypI,hypc9,hype7,hypg6,hypj,hypr]}}};{linarith only[hypA,hypB0,hypJ,hypK,hypP,hypS,hypV,hypa3,hypa9,hypc4,hypc6,hypc9,hypcutRNTPxrPuuN2zzA3,hypd3,hypd5,hypd8,hype7,hyph,hypp,hyptargetBad]}};{linarith only[hypA,hypJ,hypK,hypP,hypQ,hypU,hypV,hypa3,hypc1,hypc3,hypc6,hypc9,hypcutRNTPxrPuuN2zzA3,hypd3,hypd5,hypd8,hyph,hypj,hypr,hyptargetBad,hypx]}}}}

theorem blockHb63_11 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypE:0≤ -a+o+yy-R+g-zz)
 (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (hypG:0≤ 1+4*T+π₀) (hypI:0≤ k-2*a-4*R+4*H)
 (hypJ:0≤ 1-z) (hypK:0≤ H) (hypP:0≤ -s∨0≤ l-2*s+o)
 (hypQ:0≤ k-2*a-4*R+4*H-2*xr) (hypS:0≤ -k+2*a+4*R-4*H+2*xr) (hypU:0≤ -a-2*d+3*o+i)
 (hypV:0≤ g) (hypX:0≤ -1+d) (hypa2:0≤ -R+T∨0≤ -4+R-T)
 (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypa4:0≤ -xr∨0≤ -yr) (hypa9:0≤ k+2*i-m)
 (hypb1:0≤ 2+yy+v-g+xr-yr+zz) (hypb2:0≤ -xr+yr∨0≤ yr) (hypb5:0≤ -1-d∨0≤ d)
 (hypb6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypc0:0≤ -yy) (hypc1:0≤ a-o-yy+R-g+zz)
 (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypc3:0≤ -a+o-2*R+T+2*g-uu) (hypc4:0≤ a-o+2*R-T-2*g+uu)
 (hypc6:0≤ 2*o+4*g-m) (hypc9:0≤ 2*a+2*i+4*R+m) (hypcutRNTPxrPuuN2zzA3:R-T+xr+uu-2*zz≤ 0∨4≤ R-T+xr+uu-2*zz)
 (hypcutkN2zNxrNuuA1:k-2*z-xr-uu≤ -4∨0≤ k-2*z-xr-uu) (hypd3:0≤ -4-yy+g+rA∨0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA)
 (hypd8:0≤ yr-uu∨0≤ yr-zz) (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype4:0≤ uu-zz∨0≤ -yr+uu)
 (hype7:0≤ -k-2*z∨0≤ -4+k+2*z) (hypg3:0≤ 2-rA) (hypg6:0≤ -z∨0≤ -1+z)
 (hyph:0≤ i-b) (hyph8:0≤ z) (hypj:0≤ -1+k+2*i-m)
 (hypp:0≤ a-z) (hypq:0≤ -i+e) (hypr:0≤ 1-i-H)
 (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1) (hypx:0≤ yy):False:=by
 rcases hypa2 with hypa2|hypa2;{rcases hypP with hypP|hypP;{linarith only[hypI,hypJ,hypK,hypP,hypV,hypX,hypc2,hypd5,hypg3,hyph,hypp,hypr,hyptargetBad,hypx]};{rcases hypd8 with hypd8|hypd8;{rcases hypd3 with hypd3|hypd3;{linarith only[hypE,hypI,hypJ,hypK,hypP,hypV,hypX,hypa2,hypa3,hypc0,hypc1,hypc2,hypc4,hypd3,hypd5,hypd8,hypd9,hypg3,hyph,hypp,hypr,hyptargetBad,hypx]};{linarith only[hypE,hypI,hypJ,hypK,hypP,hypV,hypX,hypa2,hypa3,hypc0,hypc1,hypc2,hypc4,hypd3,hypd5,hypd8,hypd9,hypg3,hyph,hypp,hypr,hyptargetBad,hypx]}};{rcases hypd3 with hypd3|hypd3;{linarith only[hypJ,hypK,hypP,hypQ,hypX,hypa3,hypb1,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg3,hyph,hypj,hypr,hyptargetBad,hypx]};{rcases hypcutRNTPxrPuuN2zzA3 with hypcutRNTPxrPuuN2zzA3|hypcutRNTPxrPuuN2zzA3;{rcases hype7 with hype7|hype7;{rcases hypb5 with hypb5|hypb5;{linarith only[hypA,hypE,hypI,hypK,hypS,hypa9,hypb5,hypc0,hypc4,hypc9,hypcutRNTPxrPuuN2zzA3,hyph8,hypp,hypr]};{rcases hypg6 with hypg6|hypg6;{linarith only[hypI,hypK,hypP,hypV,hypa3,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg6,hyph,hypj,hypr,hyptargetBad,hypx]};{linarith only[hypI,hypc9,hype7,hypg6,hypj,hypr]}}};{linarith only[hypA,hypB0,hypJ,hypK,hypP,hypS,hypV,hypa3,hypa9,hypc4,hypc6,hypc9,hypcutRNTPxrPuuN2zzA3,hypd3,hypd5,hypd8,hype7,hyph,hypp,hyptargetBad]}};{linarith only[hypA,hypJ,hypK,hypP,hypQ,hypU,hypV,hypa3,hypc1,hypc3,hypc6,hypc9,hypcutRNTPxrPuuN2zzA3,hypd3,hypd5,hypd8,hyph,hypj,hypr,hyptargetBad,hypx]}}}}};{rcases hypP with hypP|hypP;{linarith only[hypI,hypJ,hypK,hypP,hypV,hypX,hypc2,hypd5,hypg3,hyph,hypp,hypr,hyptargetBad,hypx]};{exact blockHb63_11_aux0 hypA hypB0 hypE hypF hypG hypI hypJ hypK hypP hypQ hypS hypU hypV hypX hypa2 hypa3 hypa4 hypa9 hypb1 hypb2 hypb5 hypb6 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypcutRNTPxrPuuN2zzA3 hypcutkN2zNxrNuuA1 hypd3 hypd5 hypd8 hypd9 hype4 hype7 hypg3 hypg6 hyph hyph8 hypj hypp hypq hypr hyptargetBad hypx}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
