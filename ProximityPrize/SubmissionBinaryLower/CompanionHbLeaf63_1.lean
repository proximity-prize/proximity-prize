import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockHb63_1_aux0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ k-2*a-4*R+4*H) (hypJ:0≤ 1-z) (hypK:0≤ H)
 (hypN:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (hypP:0≤ -s∨0≤ l-2*s+o) (hypS:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypU:0≤ -a-2*d+3*o+i) (hypV:0≤ g) (hypX:0≤ -d∨0≤ -1+d)
 (hypa2:0≤ -R+T∨0≤ -4+R-T) (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypa9:0≤ k+2*i-m)
 (hypb2:0≤ -xr+yr∨0≤ yr) (hypb5:0≤ -1-d∨0≤ d) (hypc0:0≤ -g)
 (hypc1:0≤ a-o-yy+R-g+zz) (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypc3:0≤ -a+o-2*R+T+2*g-uu)
 (hypc4:0≤ a-o+2*R-T-2*g+uu) (hypc6:0≤ 2*o+4*g-m) (hypc9:0≤ 2*a+2*i+4*R+m)
 (hypd3:0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA) (hypd8:0≤ yr-uu∨0≤ yr-zz)
 (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype4:0≤ uu-zz∨0≤ -yr+uu) (hype7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg6:0≤ -z∨0≤ -1+z) (hyph:0≤ i-b)
 (hyph8:0≤ z) (hypj:0≤ -m) (hypp:0≤ a-z)
 (hypq:0≤ -i+e) (hypr:0≤ 1-i-H) (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1)
 (hypx:0≤ yy):False:=by
 rcases hypX with hypX|hypX;{rcases hypa2 with hypa2|hypa2;{rcases hype7 with hype7|hype7;{rcases hypb5 with hypb5|hypb5;{rcases hypf with hypf|hypf|hypf;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{linarith only[hypK,hypU,hypb5,hypf,hyph8,hypp,hypr]};{linarith only[hypc0,hypf]}};{rcases hypP with hypP|hypP;{linarith only[hypB0,hypI,hypK,hypP,hypV,hypa9,hypb5,hypc9,hypd3,hypd5,hype7,hyph,hypp,hyptargetBad]};{rcases hypf with hypf|hypf|hypf;{linarith only[hypI,hypK,hypP,hypV,hypa9,hypb5,hypc9,hypd3,hypd5,hypd9,hype7,hypf,hyph,hypp,hypq,hyptargetBad]};{rcases hypN with hypN|hypN|hypN|hypN|hypN;{linarith only[hypI,hypJ,hypK,hypN,hypP,hypV,hypb5,hypd3,hypd5,hypd9,hype7,hypp,hypr,hyptargetBad]};{rcases hypd8 with hypd8|hypd8;{linarith only[hypI,hypK,hypN,hypP,hypV,hypa2,hypa3,hypa9,hypb5,hypc4,hypc9,hypd3,hypd5,hypd8,hyph,hypp,hyptargetBad]};{linarith only[hypI,hypK,hypN,hypP,hypV,hypa3,hypa9,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hyph,hypp,hyptargetBad,hypx]}};{linarith only[hypK,hypN,hypU,hypX,hypf,hypr]};{rcases hypg6 with hypg6|hypg6;{rcases hypd8 with hypd8|hypd8;{linarith only[hypK,hypN,hypP,hypV,hypa2,hypa3,hypb5,hypc4,hypc9,hypd3,hypd5,hypd8,hypd9,hypg6,hyph,hypj,hypr,hyptargetBad]};{linarith only[hypK,hypN,hypP,hypV,hypa3,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hypd9,hypg6,hyph,hypj,hypr,hyptargetBad,hypx]}};{linarith only[hypN,hype7,hypg6]}};{rcases hypd8 with hypd8|hypd8;{linarith only[hypB0,hypI,hypN,hypP,hypV,hypa2,hypa3,hypb5,hypc4,hypd3,hypd5,hypd8,hyph,hyph8,hypp,hyptargetBad]};{linarith only[hypB0,hypI,hypN,hypP,hypV,hypa3,hypb5,hypc1,hypd3,hypd5,hypd8,hyph,hyph8,hypp,hyptargetBad,hypx]}}};{linarith only[hypc0,hypf]}}}};{rcases hypP with hypP|hypP;{linarith only[hypA,hypB0,hypI,hypJ,hypK,hypP,hypU,hypV,hypd3,hypd5,hype7,hyph,hypp,hyptargetBad]};{rcases hypf with hypf|hypf|hypf;{rcases hypb5 with hypb5|hypb5;{linarith only[hypA,hypU,hypb5,hypf,hyph8,hypp,hypq]};{rcases hypd8 with hypd8|hypd8;{linarith only[hypA,hypB0,hypJ,hypK,hypP,hypU,hypV,hypa2,hypa3,hypb5,hypc4,hypc9,hypd3,hypd5,hypd8,hype7,hyph,hypj,hyptargetBad]};{linarith only[hypA,hypB0,hypJ,hypK,hypP,hypU,hypV,hypa3,hypb5,hypc1,hypc9,hypd3,hypd5,hypd8,hype7,hyph,hypj,hyptargetBad,hypx]}}};{rcases hypd8 with hypd8|hypd8;{linarith only[hypF,hypJ,hypK,hypP,hypU,hypV,hypa2,hypa3,hypc4,hypc6,hypc9,hypd8,hype7,hypf,hyph,hypr,hyptargetBad]};{linarith only[hypF,hypJ,hypK,hypP,hypU,hypa3,hypc0,hypc1,hypc6,hypc9,hypd8,hype7,hypf,hyph,hypr,hyptargetBad,hypx]}};{linarith only[hypc0,hypf]}}}};{rcases hype4 with hype4|hype4;{linarith only[hypa2,hypc0,hypc1,hypc3,hype4,hypx]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypI,hypK,hypS,hypX,hypa2,hypa9,hypb2,hypc0,hypc3,hypc9,hype4,hyph8,hypp,hypr]};{linarith only[hypA,hypK,hypX,hypa2,hypb2,hypc0,hypc3,hypc6,hypc9,hype4,hyph8,hypp,hypr]}}}};{rcases hypP with hypP|hypP;{linarith only[hypB0,hypI,hypJ,hypK,hypP,hypV,hypX,hypa9,hypc9,hypd3,hypd5,hyph,hypp,hyptargetBad]};{rcases hype7 with hype7|hype7;{linarith only[hypI,hypJ,hypK,hypP,hypV,hypX,hypd3,hypd5,hypd9,hype7,hyph,hypp,hypr,hyptargetBad]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypI,hypJ,hypK,hypP,hypS,hypX,hypa3,hypb2,hypc0,hypc2,hypd3,hypd5,hype7,hyph,hypp,hyptargetBad]};{rcases hypf with hypf|hypf|hypf;{linarith only[hypA,hypJ,hypK,hypP,hypV,hypX,hypa3,hypb2,hypc9,hypd3,hypd5,hypd9,hypf,hyph,hypj,hypp,hypq,hyptargetBad]};{linarith only[hypJ,hypK,hypP,hypX,hypa3,hypb2,hypc0,hypc2,hypc9,hypd3,hypd5,hype7,hypf,hyph,hypj,hypp,hyptargetBad]};{linarith only[hypc0,hypf]}}}}}

theorem blockHb63_1 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA:ℤ}
 (hypA:0≤ 1+2*d-o) (hypB0:0≤b) (hypF:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (hypI:0≤ k-2*a-4*R+4*H) (hypJ:0≤ 1-z) (hypK:0≤ H)
 (hypN:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (hypP:0≤ -s∨0≤ l-2*s+o) (hypS:0≤ -k+2*a+4*R-4*H+2*xr)
 (hypU:0≤ -a-2*d+3*o+i) (hypV:0≤ g) (hypX:0≤ -d∨0≤ -1+d)
 (hypa2:0≤ -R+T∨0≤ -4+R-T) (hypa3:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypa9:0≤ k+2*i-m)
 (hypb2:0≤ -xr+yr∨0≤ yr) (hypb5:0≤ -1-d∨0≤ d) (hypc0:0≤ -g)
 (hypc1:0≤ a-o-yy+R-g+zz) (hypc2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (hypc3:0≤ -a+o-2*R+T+2*g-uu)
 (hypc4:0≤ a-o+2*R-T-2*g+uu) (hypc6:0≤ 2*o+4*g-m) (hypc9:0≤ 2*a+2*i+4*R+m)
 (hypd3:0≤ -4-yy+g+rA∨0≤ yy-g-rA) (hypd5:0≤ yy+v-g+rA) (hypd8:0≤ yr-uu∨0≤ yr-zz)
 (hypd9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (hype4:0≤ uu-zz∨0≤ -yr+uu) (hype7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (hypf:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (hypg3:0≤ 2-rA) (hypg6:0≤ -z∨0≤ -1+z)
 (hyph:0≤ i-b) (hyph8:0≤ z) (hypj:0≤ -m)
 (hypp:0≤ a-z) (hypq:0≤ -i+e) (hypr:0≤ 1-i-H)
 (hyptargetBad:3*k-5*s+a+6*d-3*z+12*i-4*b+4*yy-R+12*H+2*v≤ -1) (hypx:0≤ yy):False:=by
 rcases hypd3 with hypd3|hypd3;{linarith only[hypc0,hypd3,hypg3,hypx]};{exact blockHb63_1_aux0 hypA hypB0 hypF hypI hypJ hypK hypN hypP hypS hypU hypV hypX hypa2 hypa3 hypa9 hypb2 hypb5 hypc0 hypc1 hypc2 hypc3 hypc4 hypc6 hypc9 hypd3 hypd5 hypd8 hypd9 hype4 hype7 hypf hypg6 hyph hyph8 hypj hypp hypq hypr hyptargetBad hypx}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
