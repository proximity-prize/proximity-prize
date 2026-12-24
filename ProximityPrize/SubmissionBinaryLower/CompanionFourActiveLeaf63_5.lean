import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockFourActive63_5_aux0 {k l a d o z i b yy R H T v g e m π₀ xr yr uu zz rA w rU:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypK:0≤ i-b)
 (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypQ:0≤ -yr)
 (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypa0:0≤ k-2*a-4*R+4*H-2*xr) (hypb1:0≤ 1+4*T+π₀)
 (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g) (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i)
 (hypb7:0≤ 1+4*R-e+π₀) (hypc6:0≤ 1-i-H) (hypc9:0≤ uu-zz)
 (hypd9:0≤ -1+i) (hype0:0≤ a) (hype7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (hypextra44s1:0≤ uu-2*yr-rU) (hypf:0≤ yy) (hypf3:0≤ 2*o+4*g-m)
 (hypf6:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (hypf7:0≤ z) (hypg0:0≤ R-T-rA)
 (hypg9:0≤ 1-e) (hyph6:0≤ -2*l+4*i+3*m) (hyphiU:rU≤4)
 (hypj:0≤ H) (hypk6:0≤ a-o-yy+R-g+zz) (hyploU:0≤rU)
 (hypm3:0≤ -xr+yr) (hypp9:0≤ m) (hypr:0≤ 1+2*d-o)
 (hypt:0≤ 1-z) (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1) (hypu:0≤ k+3*i+T)
 (hypul0:-rU≤4*w) (hypx:0≤ g) (hypy:0≤ a-z):False:=by
 rcases hypS with hypS|hypS;{rcases hypf6 with hypf6|hypf6|hypf6;{rcases hype7 with hype7|hype7;{linarith only[hypA,hypC,hypD,hypN,hypQ,hypS,hypa0,hypb1,hypb4,hypb7,hypc6,hypd9,hype7,hypextra44s1,hypf6,hypg0,hypg9,hyph6,hypm3,hypt,hyptargetBad,hypu,hypul0,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypI,hypN,hypb2,hypb4,hypb6,hypd9,hype0,hype7,hypextra44s1,hypf,hypf6,hypf7,hypg0,hypj,hyploU,hypr,hyptargetBad,hypu,hypul0]};{linarith only[hypA,hypC,hypI,hypN,hypS,hypb1,hypb2,hypb4,hypb6,hypc9,hypd9,hype0,hype7,hypextra44s1,hypf,hypf6,hypf7,hypg0,hypj,hypk6,hypr,hyptargetBad,hypu,hypul0]}}};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{rcases hype7 with hype7|hype7;{linarith only[hypA,hypC,hypD,hypN,hypONE,hypS,hypa0,hypb1,hypb4,hypb7,hypc6,hypd9,hype7,hypextra44s1,hypf6,hypg0,hypg9,hyph6,hyptargetBad,hypu,hypul0,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypI,hypN,hypONE,hypS,hypb1,hypb2,hypb4,hypb6,hypd9,hype0,hype7,hypextra44s1,hypf,hypf6,hypf7,hypg0,hypj,hypr,hyptargetBad,hypu,hypul0]};{linarith only[hypA,hypI,hypN,hypONE,hypS,hypb1,hypb2,hypb4,hypb6,hypc9,hypd9,hype0,hype7,hypextra44s1,hypf,hypf6,hypf7,hypg0,hypj,hypk6,hypr,hyptargetBad,hypu,hypul0]}}};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypONE,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypf6,hypg9,hypy]};{rcases hypE with hypE|hypE;{linarith only[hypE,hypI,hypK,hypS,hypb1,hypb4,hypd9,hype0,hype7,hypf6,hypf7,hypg0,hyph6,hyphiU,hypj,hypt,hyptargetBad,hypul0]};{linarith only[hypA,hypE,hypI,hypK,hypN,hypONE,hypb4,hypb6,hypc6,hypc9,hypd9,hype0,hype7,hypextra44s1,hypf,hypf6,hypf7,hypg0,hyph6,hypk6,hypr,hyptargetBad,hypul0,hypx]}}};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypONE,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypf6,hypg9,hypt]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypD,hypI,hypK,hypN,hypONE,hypS,hypb1,hypb2,hypb4,hypb6,hype7,hypextra44s1,hypf,hypf6,hypf7,hypg0,hypg9,hypj,hypr,hyptargetBad,hypu,hypul0]};{linarith only[hypA,hypD,hypI,hypK,hypN,hypONE,hypS,hypb1,hypb2,hypb4,hypb6,hypc9,hype7,hypextra44s1,hypf,hypf6,hypf7,hypg0,hypg9,hypj,hypk6,hypr,hyptargetBad,hypu,hypul0]}}};{linarith only[hypA,hypK,hypN,hypONE,hypS,hypb1,hypb4,hypd9,hype0,hypextra44s1,hypf6,hypg0,hyph6,hypt,hyptargetBad,hypul0]};{rcases hypE with hypE|hypE;{linarith only[hypA,hypE,hypK,hypN,hypONE,hypS,hypb1,hypb4,hypc6,hypd9,hype0,hypextra44s1,hypf6,hypg0,hyph6,hyptargetBad,hypul0,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypE,hypK,hypN,hypONE,hypb2,hypb4,hypb6,hypc6,hypc9,hypd9,hype0,hypextra44s1,hypf,hypf3,hypg0,hypk6,hypp9,hypr,hyptargetBad,hypul0,hypy]};{linarith only[hypA,hypE,hypK,hypN,hypONE,hypb2,hypb4,hypb6,hypc6,hypc9,hypd9,hype0,hypextra44s1,hypf,hypf3,hypg0,hypk6,hypp9,hypr,hyptargetBad,hypul0,hypy]}}}};{linarith only[hypA,hypD,hypK,hypN,hypS,hypb1,hypb4,hypextra44s1,hypf6,hypg0,hypg9,hyph6,hypp9,hypt,hyptargetBad,hypul0,hypy]}};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypm3,hypt,hypy]};{rcases hypb2 with hypb2|hypb2;{rcases hypE with hypE|hypE;{linarith only[hypA,hypC,hypD,hypE,hypI,hypK,hypN,hypQ,hypS,hypb1,hypb2,hypb4,hypb6,hypc9,hypd9,hype7,hypextra44s1,hypf,hypf7,hypg0,hypj,hypk6,hypr,hyptargetBad,hypul0]};{linarith only[hypA,hypC,hypD,hypE,hypI,hypK,hypN,hypQ,hypS,hypb1,hypb2,hypb4,hypb6,hypc9,hypd9,hype7,hypextra44s1,hypf,hypf7,hypg0,hypj,hypk6,hypr,hyptargetBad,hypul0]}};{rcases hypE with hypE|hypE;{linarith only[hypA,hypC,hypD,hypE,hypI,hypK,hypN,hypQ,hypS,hypb1,hypb2,hypb4,hypb6,hypc9,hypd9,hype7,hypextra44s1,hypf,hypf7,hypg0,hypj,hypk6,hypr,hyptargetBad,hypul0]};{linarith only[hypA,hypC,hypD,hypE,hypI,hypK,hypN,hypQ,hypS,hypb1,hypb2,hypb4,hypb6,hypc9,hypd9,hype7,hypextra44s1,hypf,hypf7,hypg0,hypj,hypk6,hypr,hyptargetBad,hypul0]}}}}

theorem blockFourActive63_5 {k l a d o z i b yy R H T v g e m π₀ xr yr uu zz rA w rU:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypK:0≤ i-b)
 (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypQ:0≤ -yr) (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypa0:0≤ k-2*a-4*R+4*H-2*xr)
 (hypb0:0≤ 4-rA) (hypb1:0≤ 1+4*T+π₀) (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i) (hypb7:0≤ 1+4*R-e+π₀)
 (hypc1:0≤ 2*a+2*i+4*R+m) (hypc6:0≤ 1-i-H) (hypc9:0≤ uu-zz)
 (hypd9:0≤ -1+i) (hype0:0≤ a) (hype7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU) (hypf:0≤ yy) (hypf3:0≤ 2*o+4*g-m)
 (hypf6:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (hypf7:0≤ z) (hypg0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (hypg9:0≤ 1-e) (hyph6:0≤ -2*l+4*i+3*m) (hyphiU:rU≤4)
 (hypj:0≤ H) (hypk6:0≤ a-o-yy+R-g+zz) (hyploU:0≤rU)
 (hypm3:0≤ -xr+yr) (hypp9:0≤ m) (hypr:0≤ 1+2*d-o)
 (hypt:0≤ 1-z) (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1) (hypu:0≤ k+3*i+T)
 (hypul0:-rU≤4*w) (hypx:0≤ g) (hypy:0≤ a-z):False:=by
 rcases hypg0 with hypg0|hypg0;{rcases hypS with hypS|hypS;{rcases hypf6 with hypf6|hypf6|hypf6;{linarith only[hypC,hypD,hypS,hypb0,hypb4,hypb7,hypd9,hypf6,hypg0,hyph6,hyphiU,hypp9,hypt,hyptargetBad,hypul0,hypy]};{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypC,hypD,hypONE,hypS,hypb0,hypb4,hypb7,hypd9,hypg0,hyph6,hyphiU,hypp9,hypt,hyptargetBad,hypul0,hypy]};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypONE,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypf6,hypg9,hypy]};{linarith only[hypC,hypI,hypK,hypONE,hypb0,hypb4,hypd9,hype0,hype7,hypf7,hypg0,hyph6,hyphiU,hypj,hypp9,hyptargetBad,hypul0]}};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypONE,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypf6,hypg9,hypt]};{rcases hypE with hypE|hypE;{linarith only[hypC,hypD,hypE,hypI,hypK,hypS,hypb0,hypb4,hypb7,hypd9,hype7,hypf7,hypg0,hyph6,hyphiU,hypj,hyptargetBad,hypul0]};{linarith only[hypC,hypD,hypE,hypI,hypK,hypS,hypb0,hypb4,hypb6,hypb7,hypc6,hypd9,hype7,hypf7,hypg0,hyph6,hyphiU,hypr,hyptargetBad,hypul0,hypx]}}};{linarith only[hypC,hypD,hypK,hypONE,hypS,hypb0,hypb4,hypb7,hypc1,hypd9,hypg0,hyph6,hyphiU,hypt,hyptargetBad,hypul0]};{linarith only[hypC,hypK,hypONE,hypb0,hypb4,hypd9,hype0,hypg0,hyph6,hyphiU,hypp9,hyptargetBad,hypul0,hypy]}};{linarith only[hypD,hypK,hypS,hypb0,hypb4,hypb7,hype0,hypf6,hypg0,hypg9,hyph6,hyphiU,hypp9,hypt,hyptargetBad,hypul0]}};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypm3,hypt,hypy]};{linarith only[hypC,hypD,hypI,hypK,hypS,hypb0,hypb4,hypb7,hypd9,hype0,hype7,hypf7,hypg0,hyph6,hyphiU,hypj,hyptargetBad,hypul0]}}};{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypC,hypD,hypK,hypN,hypP,hypQ,hypb4,hypb6,hypc9,hypextra44s1,hypf,hypg0,hypg9,hyphiU,hypk6,hypp9,hypr,hypt,hyptargetBad,hypu,hypul0,hypx]};{exact blockFourActive63_5_aux0 hypA hypC hypD hypE hypI hypK hypN hypONE hypQ hypS hypa0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc6 hypc9 hypd9 hype0 hype7 hypextra44s1 hypf hypf3 hypf6 hypf7 hypg0 hypg9 hyph6 hyphiU hypj hypk6 hyploU hypm3 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
