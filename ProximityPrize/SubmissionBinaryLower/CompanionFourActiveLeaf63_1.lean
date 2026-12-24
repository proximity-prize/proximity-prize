import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockFourActive63_1_aux0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA w rU:ℤ}
 (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e) (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o) (hypK:0≤ i-b)
 (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypQ:0≤ -xr)
 (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypU:0≤ -4+R-T) (hypa0:0≤ k-2*a-4*R+4*H-2*xr)
 (hypa5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H) (hypb0:0≤ 4-rA) (hypb1:0≤ 1+4*T+π₀)
 (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g) (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i)
 (hypc0:0≤ a-o+2*R-T-2*g+uu) (hypc6:0≤ 1-i-H) (hypd6:0≤ -2*d+o)
 (hypd9:0≤ -1+i) (hype0:0≤ a) (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU)
 (hypextra45s0:-8≤ uu-2*g-rU) (hypextra55s7:k-2*z-xr≤ 4∨8≤ k-2*z-xr) (hypf:0≤ yy)
 (hypf6:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (hypf7:0≤ z) (hypg9:0≤ 1-e)
 (hyph6:0≤ -2*l+4*i+3*m) (hyphiU:rU≤4) (hypj:0≤ H)
 (hypl7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T) (hypm3:0≤ -xr+yr) (hypm7:0≤ -a∨0≤ -1+a)
 (hypn4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr) (hypp9:0≤ m) (hypr:0≤ 1+2*d-o)
 (hypt:0≤ 1-z) (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1) (hypu:0≤ k+3*i+T)
 (hypul0:-rU≤4*w) (hypx:0≤ g) (hypy:0≤ a-z):False:=by
 rcases hypS with hypS|hypS;{rcases hypf6 with hypf6|hypf6|hypf6;{linarith only[hypC,hypJ,hypN,hypS,hypU,hypa5,hypb0,hypb1,hypb4,hypc6,hypd6,hypd9,hypextra45s0,hypf6,hyphiU,hypp9,hypt,hyptargetBad,hypul0,hypy]};{rcases hypE with hypE|hypE;{linarith only[hypD,hypE,hypJ,hypK,hypN,hypS,hypU,hypa5,hypb0,hypb1,hypb4,hypc6,hypd6,hypd9,hype0,hypextra45s0,hypf6,hypg9,hyphiU,hyptargetBad,hypul0,hypy]};{rcases hypextra55s7 with hypextra55s7|hypextra55s7;{rcases hypm7 with hypm7|hypm7;{linarith only[hypC,hypD,hypS,hypU,hypa0,hypb1,hypc6,hypd9,hypextra55s7,hypf6,hypg9,hypm7,hypy]};{rcases hypn4 with hypn4|hypn4;{linarith only[hypD,hypS,hypU,hypa0,hypb1,hypc6,hypd9,hypf6,hypg9,hypm7,hypn4,hypt,hypu]};{linarith only[hypD,hypE,hypI,hypK,hypN,hypS,hypU,hypb0,hypb1,hypb4,hypc6,hypd9,hypextra45s0,hypf6,hypg9,hyph6,hypm7,hypn4,hyptargetBad,hypu,hypul0,hypx]}}};{linarith only[hypC,hypD,hypE,hypI,hypK,hypN,hypS,hypU,hypb0,hypb1,hypb4,hypd9,hype0,hypextra45s0,hypextra55s7,hypf6,hypf7,hypg9,hyph6,hyphiU,hypj,hypp9,hyptargetBad,hypu,hypul0,hypx]}}};{linarith only[hypD,hypJ,hypK,hypN,hypS,hypU,hypa5,hypb0,hypb1,hypb4,hypc6,hypd6,hypd9,hypextra45s0,hypf6,hypg9,hyphiU,hypp9,hypt,hyptargetBad,hypul0,hypy]}};{rcases hypextra55s7 with hypextra55s7|hypextra55s7;{rcases hypf6 with hypf6|hypf6|hypf6;{rcases hypn4 with hypn4|hypn4;{rcases hypl7 with hypl7|hypl7;{linarith only[hypD,hypQ,hypU,hypa0,hypc6,hypd9,hype0,hypg9,hypl7,hypn4,hypu]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypI,hypN,hypQ,hypU,hypb0,hypb2,hypb4,hypd9,hypextra45s0,hypf,hypf6,hypj,hypl7,hypt,hyptargetBad,hypu,hypul0]};{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypI,hypP,hypQ,hypU,hypb0,hypb4,hypc0,hypd9,hypextra44s1,hypf6,hyphiU,hypj,hypl7,hypt,hyptargetBad,hypu,hypul0]};{linarith only[hypI,hypN,hypQ,hypU,hypb0,hypb2,hypb4,hypd9,hypextra44s1,hypf6,hypj,hypl7,hypm3,hypt,hyptargetBad,hypu,hypul0]}}}};{linarith only[hypI,hypJ,hypN,hypU,hypa5,hypb0,hypb4,hypd6,hypd9,hype0,hypextra45s0,hypf6,hypf7,hyphiU,hypj,hypn4,hyptargetBad,hypu,hypul0]}};{rcases hypb2 with hypb2|hypb2;{linarith only[hypD,hypK,hypN,hypS,hypU,hypa0,hypb0,hypb1,hypb2,hypb4,hypc6,hypd9,hypextra45s0,hypextra55s7,hypf,hypf6,hypg9,hyptargetBad,hypu,hypul0,hypy]};{linarith only[hypD,hypK,hypN,hypS,hypU,hypa0,hypb0,hypb1,hypb2,hypb4,hypc6,hypd9,hypextra45s0,hypextra55s7,hypf6,hypg9,hyptargetBad,hypu,hypul0,hypx,hypy]}};{rcases hypb2 with hypb2|hypb2;{linarith only[hypD,hypI,hypK,hypN,hypQ,hypS,hypU,hypb0,hypb1,hypb2,hypb4,hype0,hypextra45s0,hypf,hypf6,hypg9,hypj,hyptargetBad,hypul0,hypy]};{rcases hypl7 with hypl7|hypl7;{linarith only[hypD,hypI,hypK,hypP,hypS,hypU,hypb0,hypb1,hypb2,hypb4,hype0,hypf6,hypf7,hypg9,hyphiU,hypj,hypl7,hypm3,hyptargetBad,hypul0]};{rcases hypn4 with hypn4|hypn4;{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypD,hypI,hypK,hypP,hypQ,hypS,hypU,hypa0,hypb0,hypb1,hypb4,hypc0,hypc6,hypd9,hypextra44s1,hypf6,hypg9,hyphiU,hypj,hypl7,hypn4,hypt,hyptargetBad,hypul0,hypy]};{linarith only[hypD,hypI,hypK,hypN,hypQ,hypS,hypU,hypa0,hypb0,hypb1,hypb2,hypb4,hypc6,hypd9,hypextra44s1,hypf6,hypg9,hypj,hypl7,hypm3,hypn4,hypt,hyptargetBad,hypul0]}};{linarith only[hypI,hypK,hypb0,hypb2,hypb4,hypb6,hypd9,hypf6,hypf7,hyphiU,hypj,hypl7,hypn4,hypp9,hypr,hyptargetBad,hypu,hypul0,hypx]}}}}};{linarith only[hypC,hypD,hypI,hypK,hypS,hypb0,hypb1,hypb4,hypd9,hype0,hypextra55s7,hypf7,hyph6,hyphiU,hypj,hypp9,hyptargetBad,hypul0]}}

theorem blockFourActive63_1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA w rU:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o)
 (hypK:0≤ i-b) (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R)
 (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr) (hypQ:0≤ -xr) (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (hypU:0≤ -R+T∨0≤ -4+R-T) (hypa0:0≤ k-2*a-4*R+4*H-2*xr) (hypa5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (hypb0:0≤ 4-rA) (hypb1:0≤ 1+4*T+π₀) (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i) (hypb7:0≤ 1+4*R-e+π₀)
 (hypc0:0≤ a-o+2*R-T-2*g+uu) (hypc1:0≤ 2*a+2*i+4*R+m) (hypc6:0≤ 1-i-H)
 (hypd6:0≤ -2*d+o) (hypd9:0≤ -1+i) (hype0:0≤ a)
 (hype7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr) (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU) (hypextra45s0:uu-2*g-rU≤ -16∨-8≤ uu-2*g-rU)
 (hypextra55s7:k-2*z-xr≤ 4∨8≤ k-2*z-xr) (hypf:0≤ yy) (hypf6:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (hypf7:0≤ z) (hypg0:0≤ -8-R+T+rA∨0≤ R-T-rA) (hypg9:0≤ 1-e)
 (hyph6:0≤ -2*l+4*i+3*m) (hyphiU:rU≤4) (hypj:0≤ H)
 (hypl7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T) (hypm3:0≤ -xr+yr) (hypm7:0≤ -a∨0≤ -1+a)
 (hypn4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr) (hypp9:0≤ m) (hypr:0≤ 1+2*d-o)
 (hypt:0≤ 1-z) (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1) (hypu:0≤ k+3*i+T)
 (hypul0:-rU≤4*w) (hypx:0≤ g) (hypy:0≤ a-z):False:=by
 rcases hypU with hypU|hypU;{rcases hypg0 with hypg0|hypg0;{rcases hypS with hypS|hypS;{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{linarith only[hypC,hypD,hypONE,hypS,hypb0,hypb4,hypb7,hypd9,hypg0,hyph6,hyphiU,hypp9,hypt,hyptargetBad,hypul0,hypy]};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypONE,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypt,hypy]};{linarith only[hypC,hypI,hypK,hypONE,hypb0,hypb4,hypd9,hype0,hype7,hypf7,hypg0,hyph6,hyphiU,hypj,hypp9,hyptargetBad,hypul0]}};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypONE,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypt]};{rcases hypE with hypE|hypE;{linarith only[hypC,hypD,hypE,hypI,hypK,hypS,hypb0,hypb4,hypb7,hypd9,hype7,hypf7,hypg0,hyph6,hyphiU,hypj,hyptargetBad,hypul0]};{linarith only[hypC,hypD,hypE,hypI,hypK,hypS,hypb0,hypb4,hypb6,hypb7,hypc6,hypd9,hype7,hypf7,hypg0,hyph6,hyphiU,hypr,hyptargetBad,hypul0,hypx]}}};{linarith only[hypC,hypD,hypK,hypONE,hypS,hypb0,hypb4,hypb7,hypc1,hypd9,hypg0,hyph6,hyphiU,hypt,hyptargetBad,hypul0]};{linarith only[hypC,hypK,hypONE,hypb0,hypb4,hypd9,hype0,hypg0,hyph6,hyphiU,hypp9,hyptargetBad,hypul0,hypy]}};{rcases hype7 with hype7|hype7;{linarith only[hypC,hypD,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypt,hypy]};{linarith only[hypC,hypD,hypI,hypK,hypS,hypb0,hypb4,hypb7,hypd9,hype0,hype7,hypf7,hypg0,hyph6,hyphiU,hypj,hyptargetBad,hypul0]}}};{rcases hype7 with hype7|hype7;{rcases hypS with hypS|hypS;{rcases hypONE with hypONE|hypONE|hypONE|hypONE|hypONE;{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypD,hypI,hypONE,hypP,hypQ,hypb4,hypc0,hype7,hypextra44s1,hypg0,hypg9,hyphiU,hypj,hypt,hyptargetBad,hypu,hypul0,hypy]};{linarith only[hypA,hypC,hypD,hypN,hypONE,hypQ,hypb4,hype7,hypextra44s1,hypg0,hypg9,hyph6,hypt,hyptargetBad,hypu,hypul0,hypy]}};{linarith only[hypC,hypD,hypONE,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypt,hypy]};{linarith only[hypC,hypD,hypONE,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypt]};{linarith only[hypONE,hypQ,hype7,hypt]};{linarith only[hypC,hypD,hypONE,hypa0,hypc6,hypd9,hype7,hypg9,hypp9,hypt,hypy]}};{linarith only[hypC,hypD,hypQ,hypS,hypa0,hypb7,hypc6,hypd9,hype7,hypg9,hypt,hypy]}};{linarith only[hypC,hypI,hypK,hypU,hypb4,hypd9,hype7,hypf7,hypg0,hyph6,hyphiU,hypj,hypp9,hyptargetBad,hypu,hypul0]}}};{rcases hypextra45s0 with hypextra45s0|hypextra45s0;{linarith only[hypD,hypI,hypJ,hypK,hypQ,hypa5,hypb0,hypb4,hypb6,hypc0,hypextra45s0,hypg9,hyphiU,hypj,hypr,hypt,hyptargetBad,hypu,hypul0,hypy]};{exact blockFourActive63_1_aux0 hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypU hypa0 hypa5 hypb0 hypb1 hypb2 hypb4 hypb6 hypc0 hypc6 hypd6 hypd9 hype0 hypextra44s1 hypextra45s0 hypextra55s7 hypf hypf6 hypf7 hypg9 hyph6 hyphiU hypj hypl7 hypm3 hypm7 hypn4 hypp9 hypr hypt hyptargetBad hypu hypul0 hypx hypy}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
