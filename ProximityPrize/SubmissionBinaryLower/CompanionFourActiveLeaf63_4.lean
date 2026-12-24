import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem blockFourActive63_4_aux0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA w rU:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o)
 (hypK:0≤ i-b) (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypQ:0≤ -yr) (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypU:0≤ -R+T∨0≤ -4+R-T)
 (hypa0:0≤ k-2*a-4*R+4*H-2*xr) (hypa5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H) (hypa8:0≤ -d+o-z+i)
 (hypb0:0≤ 4-rA) (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g) (hypb4:0≤ -R-T+v+rA)
 (hypb6:0≤ -a-2*d+3*o+i) (hypb7:0≤ 1+4*R-e+π₀) (hypc1:0≤ 2*a+2*i+4*R+m)
 (hypc2:0≤ -a+z∨0≤ -2+a-z) (hypc9:0≤ -yr+uu) (hypd6:0≤ -2*d+o)
 (hypd8:0≤ -H) (hypd9:0≤ -i) (hype0:0≤ a)
 (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU) (hypextra55s7:k-2*z-xr≤ 4∨8≤ k-2*z-xr) (hypextra8s2:g≤ 0∨4≤ g)
 (hypf:0≤ yy) (hypf3:0≤ 2*o+4*g-m) (hypf7:0≤ z)
 (hypg0:0≤ -8-R+T+rA∨0≤ R-T-rA) (hyph1:0≤ -m∨0≤ -1+m) (hyph6:0≤ -2*l+4*i+3*m)
 (hyph9:0≤ -k-2*z+R-T∨0≤ -4+k+2*z-R+T) (hyphiU:rU≤4) (hypj:0≤ H)
 (hypl7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T) (hypm3:0≤ -xr+yr) (hypm7:0≤ -a∨0≤ -1+a)
 (hypp9:0≤ m) (hypr:0≤ 1+2*d-o) (hypt:0≤ 1-z)
 (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1) (hypu:0≤ k+3*i+T) (hypul0:-rU≤4*w)
 (hypw:0≤ i) (hypx:0≤ g) (hypy:0≤ a-z):False:=by
 rcases hypU with hypU|hypU;{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypQ,hypc9,hypextra44s1,hyphiU]};{rcases hypg0 with hypg0|hypg0;{rcases hypS with hypS|hypS;{rcases hyph1 with hyph1|hyph1;{rcases hypc2 with hypc2|hypc2;{rcases hypE with hypE|hypE;{linarith only[hypA,hypE,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypp9,hypr,hyptargetBad,hypul0]};{linarith only[hypA,hypE,hypI,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypm3,hypp9,hypr,hyptargetBad,hypul0]}};{rcases hypE with hypE|hypE;{linarith only[hypA,hypD,hypE,hypK,hypN,hypS,hypb0,hypb4,hypb7,hypc2,hypd8,hypd9,hypextra44s1,hypf7,hypg0,hyph1,hyph6,hyptargetBad,hypul0]};{linarith only[hypA,hypD,hypE,hypK,hypN,hypS,hypb0,hypb4,hypb6,hypb7,hypc2,hypd8,hypd9,hypextra44s1,hypf7,hypg0,hyph1,hyph6,hypr,hyptargetBad,hypul0,hypx]}}};{linarith only[hypA,hypC,hypD,hypI,hypJ,hypK,hypN,hypQ,hypS,hypa5,hypb0,hypb4,hypb6,hypb7,hypd9,hypextra44s1,hypg0,hyph1,hypj,hypm3,hypt,hyptargetBad,hypul0]}};{rcases hypc2 with hypc2|hypc2;{rcases hypE with hypE|hypE;{linarith only[hypA,hypE,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypp9,hypr,hyptargetBad,hypul0]};{linarith only[hypA,hypE,hypI,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypm3,hypp9,hypr,hyptargetBad,hypul0]}};{linarith only[hypA,hypC,hypD,hypJ,hypK,hypN,hypS,hypa5,hypa8,hypb0,hypb4,hypb6,hypb7,hypc1,hypc2,hypd8,hypd9,hypextra44s1,hypg0,hypr,hyptargetBad,hypul0]}}};{linarith only[hypA,hypC,hypI,hypK,hypN,hypQ,hypU,hypb4,hypd9,hypextra44s1,hypg0,hyph6,hypj,hypm3,hypt,hyptargetBad,hypu,hypul0,hypy]}}};{rcases hypl7 with hypl7|hypl7;{linarith only[hypC,hypK,hypU,hypb0,hypb4,hypd9,hype0,hypf7,hyph6,hyphiU,hypl7,hyptargetBad,hypu,hypul0]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypK,hypN,hypQ,hypU,hypa8,hypb0,hypb2,hypb4,hypb6,hypc9,hypd9,hypf,hypf7,hyphiU,hypr,hyptargetBad,hypu,hypul0]};{rcases hypextra8s2 with hypextra8s2|hypextra8s2;{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypQ,hypc9,hypextra44s1,hyphiU]};{rcases hypc2 with hypc2|hypc2;{rcases hypextra55s7 with hypextra55s7|hypextra55s7;{rcases hyph9 with hyph9|hyph9;{rcases hypm7 with hypm7|hypm7;{linarith only[hypA,hypI,hypK,hypN,hypQ,hypU,hypb0,hypb2,hypb4,hypextra44s1,hypf3,hyph6,hypj,hypl7,hypm3,hypm7,hyptargetBad,hypul0,hypw,hypy]};{rcases hypE with hypE|hypE;{linarith only[hypE,hypa0,hypc2,hypd8,hypd9,hypextra55s7,hyph9,hypm7,hypu]};{linarith only[hypA,hypE,hypJ,hypN,hypU,hypa0,hypa5,hypc2,hypc9,hypd6,hypd8,hypd9,hypextra55s7,hypextra8s2,hyph9,hypm7]}}};{linarith only[hypA,hypC,hypI,hypK,hypN,hypQ,hypU,hypb0,hypb4,hypc2,hypextra44s1,hypextra55s7,hyph6,hyph9,hypj,hypm3,hypt,hyptargetBad,hypul0,hypw]}};{linarith only[hypI,hypK,hypP,hypb0,hypb2,hypb4,hypc2,hypextra55s7,hyphiU,hypj,hypl7,hypm3,hypt,hyptargetBad,hypul0,hypw]}};{linarith only[hypI,hypK,hypN,hypQ,hypU,hypb0,hypb2,hypb4,hypc2,hypd9,hypextra44s1,hypf7,hypj,hypm3,hyptargetBad,hypu,hypul0]}}};{linarith only[hypA,hypI,hypK,hypQ,hypb0,hypb2,hypb4,hypb6,hypd9,hypextra8s2,hyphiU,hypj,hypm3,hypr,hypt,hyptargetBad,hypu,hypul0,hypy]}}}}

private theorem blockFourActive63_4_aux1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA w rU:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o)
 (hypK:0≤ i-b) (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypQ:0≤ -yr) (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypU:0≤ -R+T∨0≤ -4+R-T)
 (hypa0:0≤ k-2*a-4*R+4*H-2*xr) (hypa5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H) (hypa8:0≤ -d+o-z+i)
 (hypb0:0≤ 4-rA) (hypb1:0≤ 1+4*T+π₀) (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i) (hypb7:0≤ 1+4*R-e+π₀)
 (hypc1:0≤ 2*a+2*i+4*R+m) (hypc2:0≤ -a+z∨0≤ -2+a-z) (hypc9:0≤ uu-zz∨0≤ -yr+uu)
 (hypd6:0≤ -2*d+o) (hypd8:0≤ -H) (hypd9:0≤ -i)
 (hype0:0≤ a) (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU) (hypextra55s7:k-2*z-xr≤ 4∨8≤ k-2*z-xr)
 (hypextra8s2:g≤ 0∨4≤ g) (hypf:0≤ yy) (hypf3:0≤ 2*o+4*g-m)
 (hypf7:0≤ z) (hypg0:0≤ -8-R+T+rA∨0≤ R-T-rA) (hyph1:0≤ -m∨0≤ -1+m)
 (hyph6:0≤ -2*l+4*i+3*m) (hyph9:0≤ -k-2*z+R-T∨0≤ -4+k+2*z-R+T) (hyphiU:rU≤4)
 (hypj:0≤ H) (hypk6:0≤ a-o-yy+R-g+zz) (hypl7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T)
 (hypm3:0≤ -xr+yr) (hypm7:0≤ -a∨0≤ -1+a) (hypp9:0≤ m)
 (hypr:0≤ 1+2*d-o) (hypt:0≤ 1-z) (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1)
 (hypu:0≤ k+3*i+T) (hypul0:-rU≤4*w) (hypw:0≤ i)
 (hypx:0≤ g) (hypy:0≤ a-z):False:=by
 rcases hypc9 with hypc9|hypc9;{rcases hypextra44s1 with hypextra44s1|hypextra44s1;{linarith only[hypC,hypK,hypP,hypQ,hypb0,hypb4,hypb6,hypc9,hypd9,hypextra44s1,hypf,hyphiU,hypk6,hypp9,hypr,hypt,hyptargetBad,hypu,hypul0,hypw,hypx]};{rcases hypg0 with hypg0|hypg0;{rcases hypS with hypS|hypS;{rcases hyph1 with hyph1|hyph1;{rcases hypc2 with hypc2|hypc2;{rcases hypE with hypE|hypE;{linarith only[hypA,hypE,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypp9,hypr,hyptargetBad,hypul0]};{linarith only[hypA,hypE,hypI,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypm3,hypp9,hypr,hyptargetBad,hypul0]}};{rcases hypE with hypE|hypE;{linarith only[hypA,hypD,hypE,hypK,hypN,hypS,hypb0,hypb4,hypb7,hypc2,hypd8,hypd9,hypextra44s1,hypf7,hypg0,hyph1,hyph6,hyptargetBad,hypul0]};{linarith only[hypA,hypD,hypE,hypK,hypN,hypS,hypb0,hypb4,hypb6,hypb7,hypc2,hypd8,hypd9,hypextra44s1,hypf7,hypg0,hyph1,hyph6,hypr,hyptargetBad,hypul0,hypx]}}};{linarith only[hypA,hypC,hypD,hypI,hypJ,hypK,hypN,hypQ,hypS,hypa5,hypb0,hypb4,hypb6,hypb7,hypd9,hypextra44s1,hypg0,hyph1,hypj,hypm3,hypt,hyptargetBad,hypul0]}};{rcases hypc2 with hypc2|hypc2;{rcases hypE with hypE|hypE;{linarith only[hypA,hypE,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypp9,hypr,hyptargetBad,hypul0]};{linarith only[hypA,hypE,hypI,hypJ,hypK,hypN,hypQ,hypa5,hypa8,hypb0,hypb4,hypb6,hypc2,hypd8,hypd9,hypextra44s1,hypf3,hypg0,hypm3,hypp9,hypr,hyptargetBad,hypul0]}};{linarith only[hypA,hypC,hypD,hypJ,hypK,hypN,hypS,hypa5,hypa8,hypb0,hypb4,hypb6,hypb7,hypc1,hypc2,hypd8,hypd9,hypextra44s1,hypg0,hypr,hyptargetBad,hypul0]}}};{rcases hypS with hypS|hypS;{rcases hyph1 with hyph1|hyph1;{linarith only[hypA,hypK,hypN,hypS,hypb1,hypb4,hypd9,hype0,hypextra44s1,hypg0,hyph1,hyph6,hyptargetBad,hypu,hypul0,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypC,hypI,hypK,hypN,hypQ,hypS,hypa8,hypb1,hypb2,hypb4,hypd9,hypextra44s1,hypf,hypf7,hypg0,hyph1,hypj,hypm3,hypr,hyptargetBad,hypu,hypul0]};{linarith only[hypA,hypC,hypI,hypK,hypN,hypQ,hypS,hypa8,hypb1,hypb2,hypb4,hypc9,hypd9,hypextra44s1,hypf,hypg0,hyph1,hypj,hypk6,hypm3,hypr,hyptargetBad,hypu,hypul0]}}};{rcases hyph1 with hyph1|hyph1;{linarith only[hypA,hypD,hypK,hypN,hypS,hypb1,hypb4,hypd9,hype0,hypextra44s1,hypg0,hyph1,hyph6,hyptargetBad,hypu,hypul0,hypy]};{rcases hypb2 with hypb2|hypb2;{linarith only[hypA,hypC,hypI,hypK,hypN,hypQ,hypa8,hypb2,hypb4,hypb6,hypc9,hypd9,hypextra44s1,hypf,hypg0,hyph1,hypj,hypk6,hypm3,hypr,hyptargetBad,hypu,hypul0]};{linarith only[hypA,hypC,hypI,hypK,hypN,hypQ,hypa8,hypb2,hypb4,hypb6,hypc9,hypd9,hypextra44s1,hypf,hypg0,hyph1,hypj,hypk6,hypm3,hypr,hyptargetBad,hypu,hypul0]}}}}}};{exact blockFourActive63_4_aux0 hypA hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypU hypa0 hypa5 hypa8 hypb0 hypb2 hypb4 hypb6 hypb7 hypc1 hypc2 hypc9 hypd6 hypd8 hypd9 hype0 hypextra44s1 hypextra55s7 hypextra8s2 hypf hypf3 hypf7 hypg0 hyph1 hyph6 hyph9 hyphiU hypj hypl7 hypm3 hypm7 hypp9 hypr hypt hyptargetBad hypu hypul0 hypw hypx hypy}

theorem blockFourActive63_4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA w rU:ℤ}
 (hypA:0≤ l+2*a-o+4*R-2*g+2*yr) (hypC:0≤ k+2*i-m) (hypD:0≤ -i+e)
 (hypE:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (hypI:0≤ -k+2*a+4*R-4*H+2*xr) (hypJ:0≤ -l+2*s-o)
 (hypK:0≤ i-b) (hypN:0≤ -a+o-2*R+T+2*g-uu) (hypP:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (hypQ:0≤ -yr) (hypS:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀) (hypU:0≤ -R+T∨0≤ -4+R-T)
 (hypa0:0≤ k-2*a-4*R+4*H-2*xr) (hypa5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H) (hypa8:0≤ -d+o-z+i)
 (hypb0:0≤ 4-rA) (hypb1:0≤ 1+4*T+π₀) (hypb2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (hypb3:0≤ -H+e) (hypb4:0≤ -R-T+v+rA) (hypb6:0≤ -a-2*d+3*o+i)
 (hypb7:0≤ 1+4*R-e+π₀) (hypc1:0≤ 2*a+2*i+4*R+m) (hypc2:0≤ -a+z∨0≤ -2+a-z)
 (hypc9:0≤ uu-zz∨0≤ -yr+uu) (hypd6:0≤ -2*d+o) (hypd8:0≤ -H∨0≤ -1+H)
 (hypd9:0≤ -i) (hype0:0≤ a) (hypextra44s1:uu-2*yr-rU≤ -8∨0≤ uu-2*yr-rU)
 (hypextra55s7:k-2*z-xr≤ 4∨8≤ k-2*z-xr) (hypextra8s2:g≤ 0∨4≤ g) (hypf:0≤ yy)
 (hypf3:0≤ 2*o+4*g-m) (hypf7:0≤ z) (hypg0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (hypg9:0≤ 1-e) (hyph1:0≤ -m∨0≤ -1+m) (hyph6:0≤ -2*l+4*i+3*m)
 (hyph9:0≤ -k-2*z+R-T∨0≤ -4+k+2*z-R+T) (hyphiU:rU≤4) (hypj:0≤ H)
 (hypk6:0≤ a-o-yy+R-g+zz) (hypl7:0≤ -4-k-2*z+R-T∨0≤ k+2*z-R+T) (hypm3:0≤ -xr+yr)
 (hypm7:0≤ -a∨0≤ -1+a) (hypn4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr) (hypp9:0≤ m)
 (hypr:0≤ 1+2*d-o) (hypt:0≤ 1-z) (hyptargetBad:13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w≤ -1)
 (hypu:0≤ k+3*i+T) (hypul0:-rU≤4*w) (hypw:0≤ i)
 (hypx:0≤ g) (hypy:0≤ a-z):False:=by
 rcases hypd8 with hypd8|hypd8;{exact blockFourActive63_4_aux1 hypA hypC hypD hypE hypI hypJ hypK hypN hypP hypQ hypS hypU hypa0 hypa5 hypa8 hypb0 hypb1 hypb2 hypb4 hypb6 hypb7 hypc1 hypc2 hypc9 hypd6 hypd8 hypd9 hype0 hypextra44s1 hypextra55s7 hypextra8s2 hypf hypf3 hypf7 hypg0 hyph1 hyph6 hyph9 hyphiU hypj hypk6 hypl7 hypm3 hypm7 hypp9 hypr hypt hyptargetBad hypu hypul0 hypw hypx hypy};{rcases hypU with hypU|hypU;{rcases hypg0 with hypg0|hypg0;{rcases hypS with hypS|hypS;{linarith only[hypC,hypI,hypK,hypQ,hypS,hypb0,hypb3,hypb4,hypb7,hypd8,hypd9,hypg0,hyph6,hyphiU,hypm3,hypp9,hypt,hyptargetBad,hypul0]};{linarith only[hypC,hypI,hypK,hypQ,hypS,hypb0,hypb3,hypb4,hypb7,hypd8,hypd9,hypg0,hyph6,hyphiU,hypm3,hypp9,hypt,hyptargetBad,hypul0]}};{linarith only[hypC,hypI,hypK,hypQ,hypU,hypb4,hypd8,hypd9,hypg0,hyph6,hyphiU,hypm3,hypp9,hypt,hyptargetBad,hypu,hypul0]}};{rcases hypn4 with hypn4|hypn4;{linarith only[hypQ,hypU,hypa0,hypb3,hypd9,hypg9,hypm3,hypn4,hypt,hypu,hypy]};{rcases hypl7 with hypl7|hypl7;{linarith only[hypC,hypK,hypU,hypb0,hypb4,hypd9,hype0,hypf7,hyph6,hyphiU,hypl7,hyptargetBad,hypu,hypul0]};{linarith only[hypC,hypI,hypK,hypU,hypb0,hypb4,hypd8,hypf7,hyph6,hyphiU,hypl7,hypn4,hyptargetBad,hypu,hypul0,hypw]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
