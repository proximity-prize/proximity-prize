import ProximityPrize.SubmissionBinaryLower.CpCharge60
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem qbBlock63_0 {k l s a d o z i b yy R H T v g m xr yr zz:ℤ}
 (hypA:0≤ k+3*i+T) (hypB:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (hypG:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypI:0≤ 1+yy+v-g+xr-yr+zz) (hypK:0≤ k-2*a-4*R+4*H-2*xr) (hypOLD:0≤2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (hypP:0≤ a) (hypa3:0≤ g) (hypa5:0≤ yy)
 (hypa8:0≤ a-z) (hypb4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypcaseH:H≤0)
 (hypcaseI:1≤ i) (hypcutJX0:k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v≤0) (hypd2:0≤ 1+yy+v-g)
 (hype1:0≤ 1-z) (hype5:0≤ 2*a+2*i+4*R+m) (hypf:0≤ i-b)
 (hyph:0≤ -a+o+yy-R+g-zz) (hypleadodd:o-a-R≤d+g∨m+2*o-8*g-2*a-4*R-4*d≤2) (hypn:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (hypone:a≤0∨2≤a∨0≤k∨0≤R) (hypp:0≤ -g∧0≤ 2*d-o) (hyppointX10:g-yy≤ -1∨0≤v)
 (hypr:0≤ -2*l+4*i+3*m) (hypsPos:s≤0∨2*s-o≤l) (hypsecond:l≤2*i∨l≤2*m-o-2*g+2*i)
 (hyptargetBad:2*k-2*s+a+2*d-z+9*i-4*b+4*yy+T+2*v≤ -1) (hypx:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m):False:=by
 rcases hypone with hypone|hypone|hypone|hypone;{rcases hypB with hypB|hypB|hypB;{rcases hypsPos with hypsPos|hypsPos;{rcases hypx with hypx|hypx;{linarith only[hypA,hypB,hypG,hypI,hypK,hypOLD,hypP,hypa3,hypa5,hypa8,hypb4,hypcaseH,hypcaseI,hypd2,hype5,hyph,hypp,hypsPos,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypG,hypI,hypK,hypOLD,hypP,hypa3,hypa5,hypa8,hypb4,hypcaseH,hypcaseI,hypd2,hype5,hyph,hypp,hypsPos,hyptargetBad,hypx]}};{rcases hypx with hypx|hypx;{linarith only[hypA,hypB,hypa3,hypa5,hypa8,hypb4,hypcaseI,hypd2,hypone,hypp,hypr,hypsPos,hyptargetBad,hypx]};{rcases hypleadodd with hypleadodd|hypleadodd;{linarith only[hypA,hypB,hypa5,hypa8,hypb4,hypcaseI,hypd2,hype5,hypleadodd,hypone,hypp,hypr,hypsPos,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypa5,hypa8,hypb4,hypcaseI,hypd2,hypleadodd,hypone,hypp,hypr,hypsPos,hyptargetBad,hypx]}}}};{linarith only[hypB,hypone]};{rcases hypsPos with hypsPos|hypsPos;{rcases hypx with hypx|hypx;{linarith only[hypB,hypG,hypI,hypK,hypOLD,hypP,hypa3,hypa5,hypa8,hypcaseH,hypcaseI,hypcutJX0,hypd2,hype5,hypf,hyph,hypp,hypsPos,hypx]};{linarith only[hypB,hypG,hypI,hypK,hypOLD,hypP,hypa3,hypa5,hypa8,hypcaseH,hypcaseI,hypcutJX0,hypd2,hype5,hypf,hyph,hypp,hypsPos,hypx]}};{rcases hypleadodd with hypleadodd|hypleadodd;{rcases hyppointX10 with hyppointX10|hyppointX10;{rcases hypx with hypx|hypx;{linarith only[hypa3,hypa8,hypb4,hypcaseI,hypcutJX0,hypd2,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypB,hypa3,hypa8,hypcaseI,hypcutJX0,hypd2,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}};{rcases hypx with hypx|hypx;{linarith only[hypa5,hypa8,hypb4,hypcaseI,hypcutJX0,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypOLD,hypa5,hypa8,hypb4,hypcaseI,hypcutJX0,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}}};{rcases hyppointX10 with hyppointX10|hyppointX10;{rcases hypx with hypx|hypx;{linarith only[hypa3,hypa8,hypb4,hypcaseI,hypcutJX0,hypd2,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypa3,hypa8,hypb4,hypcaseI,hypcutJX0,hypd2,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}};{rcases hypx with hypx|hypx;{linarith only[hypa5,hypa8,hypb4,hypcaseI,hypcutJX0,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypa5,hypa8,hypb4,hypcaseI,hypcutJX0,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}}}}}};{rcases hypsPos with hypsPos|hypsPos;{rcases hypx with hypx|hypx;{linarith only[hypG,hypI,hypK,hypOLD,hypa3,hypa5,hypb4,hypcaseH,hypcaseI,hypcutJX0,hypd2,hype1,hype5,hypf,hyph,hypone,hypp,hypr,hypsPos,hypx]};{linarith only[hypG,hypI,hypK,hypOLD,hypa3,hypa5,hypb4,hypcaseH,hypcaseI,hypcutJX0,hypd2,hype1,hype5,hypf,hyph,hypone,hypp,hypsPos,hypx]}};{rcases hypleadodd with hypleadodd|hypleadodd;{rcases hyppointX10 with hyppointX10|hyppointX10;{rcases hypx with hypx|hypx;{linarith only[hypa3,hypb4,hypcaseI,hypcutJX0,hypd2,hype1,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypa3,hypb4,hypcaseI,hypcutJX0,hypd2,hype1,hype5,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}};{rcases hypx with hypx|hypx;{linarith only[hypa5,hypb4,hypcaseI,hypcutJX0,hype1,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypOLD,hypa5,hypb4,hypcaseI,hypcutJX0,hype1,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}}};{rcases hyppointX10 with hyppointX10|hyppointX10;{rcases hypx with hypx|hypx;{linarith only[hypa3,hypb4,hypcaseI,hypcutJX0,hypd2,hype1,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypa3,hypb4,hypcaseI,hypcutJX0,hypd2,hype1,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}};{rcases hypx with hypx|hypx;{linarith only[hypa5,hypb4,hypcaseI,hypcutJX0,hype1,hypf,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]};{linarith only[hypa5,hypb4,hypcaseI,hypcutJX0,hype1,hypf,hypleadodd,hypone,hypp,hyppointX10,hypr,hypsPos,hypx]}}}}};{rcases hypsPos with hypsPos|hypsPos;{rcases hypx with hypx|hypx;{linarith only[hypG,hypI,hypK,hypP,hypa3,hypa5,hypa8,hypcaseH,hypcaseI,hypcutJX0,hypd2,hype5,hypf,hyph,hypone,hypp,hypr,hypsPos,hypx]};{linarith only[hypG,hypI,hypK,hypP,hypa3,hypa5,hypa8,hypcaseH,hypcaseI,hypcutJX0,hypd2,hype5,hypf,hyph,hypone,hypp,hypr,hypsPos,hypx]}};{rcases hypn with hypn|hypn|hypn;{rcases hypx with hypx|hypx;{linarith only[hypA,hypa3,hypa5,hypa8,hypb4,hypcaseI,hypd2,hype1,hypn,hypp,hypr,hypsPos,hyptargetBad,hypx]};{rcases hypleadodd with hypleadodd|hypleadodd;{linarith only[hypA,hypa5,hypa8,hypb4,hypcaseI,hypd2,hype1,hype5,hypleadodd,hypn,hypp,hypr,hypsPos,hyptargetBad,hypx]};{linarith only[hypA,hypa5,hypa8,hypb4,hypcaseI,hypd2,hype1,hypleadodd,hypn,hypp,hypr,hypsPos,hyptargetBad,hypx]}}};{rcases hyppointX10 with hyppointX10|hyppointX10;{linarith only[hypa3,hypa8,hypcaseI,hypcutJX0,hypd2,hypf,hypn,hypone,hypp,hyppointX10,hypr,hypsPos]};{linarith only[hypa5,hypa8,hypcaseI,hypcutJX0,hypf,hypn,hypone,hypp,hyppointX10,hypr,hypsPos]}};{rcases hypleadodd with hypleadodd|hypleadodd;{rcases hyppointX10 with hyppointX10|hyppointX10;{rcases hypx with hypx|hypx;{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypa3,hypa8,hypcutJX0,hypd2,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond]};{linarith only[hypa3,hypa8,hypcutJX0,hypd2,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond,hypx]}};{linarith only[hypa3,hypa8,hypcaseI,hypcutJX0,hypd2,hype1,hypf,hypleadodd,hypn,hypp,hyppointX10,hypr,hypsPos,hypx]}};{rcases hypx with hypx|hypx;{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypa5,hypa8,hypcutJX0,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond]};{linarith only[hypa5,hypa8,hypcutJX0,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond,hypx]}};{linarith only[hypa5,hypa8,hypcaseI,hypcutJX0,hype1,hypf,hypleadodd,hypn,hypp,hyppointX10,hypr,hypsPos,hypx]}}};{rcases hyppointX10 with hyppointX10|hyppointX10;{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypa3,hypa8,hypcutJX0,hypd2,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond]};{rcases hypx with hypx|hypx;{linarith only[hypa3,hypa8,hypcutJX0,hypd2,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond,hypx]};{linarith only[hypa3,hypa8,hypcaseI,hypcutJX0,hypd2,hypf,hypleadodd,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond,hypx]}}};{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypa5,hypa8,hypcutJX0,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond]};{rcases hypx with hypx|hypx;{linarith only[hypa5,hypa8,hypcutJX0,hypf,hypn,hypp,hyppointX10,hypr,hypsPos,hypsecond,hypx]};{linarith only[hypa5,hypa8,hypcaseI,hypcutJX0,hypf,hypleadodd,hypn,hypone,hypp,hyppointX10,hypsPos,hypsecond,hypx]}}}}}}};{rcases hypsPos with hypsPos|hypsPos;{linarith only[hypG,hypI,hypK,hypOLD,hypP,hypa3,hypa5,hypa8,hypcaseH,hypcaseI,hypcutJX0,hypd2,hypf,hyph,hypone,hypp,hypsPos]};{rcases hyppointX10 with hyppointX10|hyppointX10;{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypOLD,hypP,hypa3,hypa8,hypb4,hypcaseI,hypcutJX0,hypd2,hypf,hypone,hypp,hyppointX10,hypsPos,hypsecond]};{rcases hypx with hypx|hypx;{linarith only[hypOLD,hypa3,hypa8,hypb4,hypcaseI,hypcutJX0,hypd2,hype1,hypf,hypone,hypp,hyppointX10,hypsPos,hypsecond,hypx]};{linarith only[hypP,hypa3,hypa8,hypb4,hypcaseI,hypcutJX0,hypd2,hypf,hypone,hypp,hyppointX10,hypsPos,hypsecond,hypx]}}};{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypOLD,hypP,hypa5,hypa8,hypb4,hypcaseI,hypcutJX0,hypf,hypone,hypp,hyppointX10,hypsPos,hypsecond]};{rcases hypx with hypx|hypx;{linarith only[hypOLD,hypa5,hypa8,hypb4,hypcaseI,hypcutJX0,hype1,hypf,hypone,hypp,hyppointX10,hypsPos,hypsecond,hypx]};{linarith only[hypP,hypa5,hypa8,hypb4,hypcaseI,hypcutJX0,hypf,hypone,hypp,hyppointX10,hypsPos,hypsecond,hypx]}}}}}

private theorem qbBlock63_1 {k l s a d o z i b yy R T v g e m yr uu zz:ℤ}
 (hypA:0≤ k+3*i+T) (hypG:0≤ l+2*a-o+4*R-2*g+2*yr) (hypOLD:0≤2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (hypP:0≤ a) (hypa4:0≤ uu-zz∨0≤ -yr+uu) (hypa5:0≤ yy)
 (hypa8:0≤ a-z) (hypb1:0≤ -i+e) (hypb4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (hypb6:0≤ -a+z∨0≤ -2+a-z) (hypb9:0≤ 1+2*d-o) (hypc0:0≤ -g∨0≤ -yy)
 (hypcaseI:1≤ i) (hypcutJX0:k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v≤0) (hypd0:0≤ -a+o-2*R+T+2*g-uu)
 (hypd2:0≤ 1+yy+v-g) (hypd3:0≤ k) (hypd4:0≤ 1-e)
 (hypd9:0≤ a-o-yy+R-g+zz) (hype1:0≤ 1-z) (hype5:0≤ 2*a+2*i+4*R+m)
 (hypexkp2:k+2*R+2*d-2*g≤ -6∨ -4≤k+2*R+2*d-2*g) (hypf:0≤ i-b) (hypleadodd:o-a-R≤d+g∨m+2*o-8*g-2*a-4*R-4*d≤2)
 (hypn:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (hypp:0≤ -1+g∧0≤ -1-2*d+o) (hyppvgp2:k+T≤ -3∨g-yy≤v∨R+g-yy≤ -3∨ -1≤R+g-yy)
 (hyppvgp3:k+T≤ -3∨g-yy≤v∨R+g-yy≤ -1∨1≤R+g-yy) (hypr:0≤ -2*l+4*i+3*m) (hypsPos:2*s-o≤l)
 (hypsecond:l≤2*i∨l≤2*m-o-2*g+2*i) (hyptargetBad:2*k-2*s+a+2*d-z+9*i-4*b+4*yy+T+2*v≤ -1) (hypx:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m):False:=by
 rcases hypn with hypn|hypn|hypn;{rcases hypx with hypx|hypx;{linarith only[hypA,hypa5,hypa8,hypb4,hypb9,hypcaseI,hypd2,hype1,hypn,hypp,hypr,hypsPos,hyptargetBad,hypx]};{rcases hypleadodd with hypleadodd|hypleadodd;{linarith only[hypA,hypa5,hypa8,hypb4,hypb9,hypcaseI,hypd2,hype1,hype5,hypleadodd,hypn,hypr,hypsPos,hyptargetBad,hypx]};{linarith only[hypA,hypa5,hypa8,hypb4,hypb9,hypcaseI,hypd2,hype1,hypleadodd,hypn,hypr,hypsPos,hyptargetBad,hypx]}}};{linarith only[hypa5,hypa8,hypb9,hypcaseI,hypcutJX0,hypd2,hypd3,hypf,hypn,hypp,hypr,hypsPos]};{rcases hypa4 with hypa4|hypa4;{rcases hyppvgp3 with hyppvgp3|hyppvgp3|hyppvgp3|hyppvgp3;{linarith only[hypa4,hypa5,hypb1,hypb9,hypcutJX0,hypd0,hypd2,hypd3,hypd4,hypd9,hype1,hype5,hypf,hypn,hyppvgp3,hypr,hypsPos]};{linarith only[hypa4,hypa5,hypa8,hypb1,hypb9,hypcutJX0,hypd0,hypd4,hypd9,hype1,hype5,hypf,hypn,hypp,hyppvgp3,hypr,hypsPos,hyptargetBad]};{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypa4,hypa5,hypb9,hypcaseI,hypd0,hypd2,hypd3,hypd9,hype1,hype5,hypf,hypn,hypp,hyppvgp3,hypsPos,hypsecond,hyptargetBad]};{rcases hypleadodd with hypleadodd|hypleadodd;{linarith only[hypOLD,hypa4,hypa5,hypb1,hypb9,hypd0,hypd2,hypd4,hypd9,hype1,hype5,hypf,hypleadodd,hypn,hypp,hyppvgp3,hypsPos,hypsecond,hyptargetBad]};{linarith only[hypOLD,hypa4,hypa5,hypb1,hypb9,hypd0,hypd2,hypd4,hypd9,hype1,hype5,hypf,hypleadodd,hypn,hypp,hyppvgp3,hypsPos,hypsecond,hyptargetBad]}}};{linarith only[hypa4,hypa5,hypa8,hypb9,hypd0,hypd2,hypd3,hypd9,hypf,hypn,hyppvgp3,hypr,hypsPos,hyptargetBad]}};{rcases hypsecond with hypsecond|hypsecond;{linarith only[hypa5,hypa8,hypb9,hypcaseI,hypcutJX0,hypd2,hypd3,hypf,hypp,hypsPos,hypsecond]};{rcases hypx with hypx|hypx;{linarith only[hypa5,hypa8,hypb9,hypcaseI,hypcutJX0,hypd2,hypd3,hypf,hypn,hypp,hypsPos,hypsecond,hypx]};{rcases hyppvgp3 with hyppvgp3|hyppvgp3|hyppvgp3|hyppvgp3;{linarith only[hypG,hypa4,hypb1,hypd0,hypd4,hypn,hyppvgp3,hypsecond]};{rcases hypleadodd with hypleadodd|hypleadodd;{linarith only[hypa5,hypa8,hypb9,hypcaseI,hypcutJX0,hype1,hypf,hypleadodd,hypn,hyppvgp3,hypr,hypsPos,hypx]};{linarith only[hypa5,hypa8,hypb9,hypcaseI,hypcutJX0,hypf,hypleadodd,hypn,hyppvgp3,hypr,hypsPos,hypsecond,hypx]}};{rcases hypc0 with hypc0|hypc0;{linarith only[hypc0,hypp]};{rcases hyppvgp2 with hyppvgp2|hyppvgp2|hyppvgp2|hyppvgp2;{linarith only[hypG,hypa4,hypb1,hypd0,hypd4,hypn,hyppvgp2,hypsecond]};{rcases hypleadodd with hypleadodd|hypleadodd;{linarith only[hypG,hypa4,hypa5,hypb1,hypb9,hypc0,hypd0,hypd4,hype1,hype5,hypf,hypleadodd,hypn,hypp,hyppvgp2,hyppvgp3,hypr,hypsPos,hypsecond,hyptargetBad,hypx]};{linarith only[hypG,hypa4,hypa5,hypa8,hypb1,hypb9,hypd0,hypd4,hypf,hypleadodd,hypn,hyppvgp2,hypr,hypsPos,hypsecond,hyptargetBad,hypx]}};{rcases hypleadodd with hypleadodd|hypleadodd;{rcases hypexkp2 with hypexkp2|hypexkp2;{linarith only[hypG,hypa4,hypa5,hypb1,hypb9,hypd0,hypd2,hypd4,hype1,hype5,hypexkp2,hypf,hypn,hyppvgp2,hypr,hypsPos,hyptargetBad,hypx]};{linarith only[hypG,hypa4,hypa5,hypcaseI,hypd0,hypd2,hype1,hypexkp2,hypf,hypleadodd,hypn,hypp,hyppvgp2,hypsPos,hypsecond,hyptargetBad,hypx]}};{linarith only[hypA,hypb1,hypd2,hypd4,hype1,hypf,hypleadodd,hypn,hyppvgp2,hypr,hypsPos,hyptargetBad]}};{rcases hypleadodd with hypleadodd|hypleadodd;{rcases hypb6 with hypb6|hypb6;{linarith only[hypb1,hypb6,hypc0,hypd4,hype1,hype5,hypleadodd,hypp,hyppvgp3,hypx]};{linarith only[hypa5,hypb6,hypb9,hypcaseI,hypcutJX0,hypd2,hypf,hypleadodd,hypn,hyppvgp2,hypr,hypsPos,hypsecond,hypx]}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypb1,hypb6,hypc0,hypd4,hype1,hype5,hypleadodd,hypp,hyppvgp3,hypx]};{linarith only[hypG,hypa4,hypa5,hypb1,hypb6,hypb9,hypc0,hypcaseI,hypcutJX0,hypd0,hypd2,hypd4,hype1,hypf,hypleadodd,hypn,hypp,hyppvgp2,hyppvgp3,hypr,hypsPos,hypsecond,hyptargetBad,hypx]}}}}};{linarith only[hypG,hypP,hypa4,hypa5,hypa8,hypb1,hypb9,hypd0,hypd2,hypd4,hypf,hypn,hyppvgp3,hypsPos,hypsecond,hyptargetBad,hypx]}}}}}

private theorem qbTree63 {k l s a d o z i b yy R H T v g e m xr yr uu zz:ℤ}
 (hypA:0≤ k+3*i+T) (hypB:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m) (hypG:0≤ l+2*a-o+4*R-2*g+2*yr)
 (hypI:0≤ 1+yy+v-g+xr-yr+zz) (hypK:0≤ k-2*a-4*R+4*H-2*xr) (hypOLD:0≤2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (hypP:0≤ a) (hypa3:0≤ g) (hypa4:0≤ uu-zz∨0≤ -yr+uu)
 (hypa5:0≤ yy) (hypa8:0≤ a-z) (hypb1:0≤ -i+e)
 (hypb4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (hypb6:0≤ -a+z∨0≤ -2+a-z) (hypb9:0≤ 1+2*d-o)
 (hypc0:0≤ -g∨0≤ -yy) (hypcaseH:H≤0) (hypcaseI:1≤ i)
 (hypcutJX0:k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v≤0∨2≤k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v) (hypd0:0≤ -a+o-2*R+T+2*g-uu) (hypd2:0≤ 1+yy+v-g)
 (hypd3:0≤ -2-k∨0≤ k) (hypd4:0≤ 1-e) (hypd9:0≤ a-o-yy+R-g+zz)
 (hype1:0≤ 1-z) (hype5:0≤ 2*a+2*i+4*R+m) (hypexkp2:k+2*R+2*d-2*g≤ -6∨ -4≤k+2*R+2*d-2*g)
 (hypf:0≤ i-b) (hyph:0≤ -a+o+yy-R+g-zz) (hypleadodd:o-a-R≤d+g∨m+2*o-8*g-2*a-4*R-4*d≤2)
 (hypn:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (hypone:a≤0∨2≤a∨0≤k∨0≤R) (hypp:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (hyppointX10:g-yy≤ -1∨0≤v) (hyppvgp2:k+T≤ -3∨g-yy≤v∨R+g-yy≤ -3∨ -1≤R+g-yy) (hyppvgp3:k+T≤ -3∨g-yy≤v∨R+g-yy≤ -1∨1≤R+g-yy)
 (hypr:0≤ -2*l+4*i+3*m) (hypsPos:s≤0∨2*s-o≤l) (hypsecond:l≤2*i∨l≤2*m-o-2*g+2*i)
 (hypx:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m):0≤2*k-2*s+a+2*d-z+9*i-4*b+4*yy+T+2*v:=by
 by_contra! hneg
 have hyptargetBad:2*k-2*s+a+2*d-z+9*i-4*b+4*yy+T+2*v≤ -1:=by clear * - hneg;omega
 rcases hypcutJX0 with hypcutJX0|hypcutJX0;{rcases hypp with hypp|hypp|hypp;{linarith only[hypb1,hypcaseI,hypp]};{exact qbBlock63_0 hypA hypB hypG hypI hypK hypOLD hypP hypa3 hypa5 hypa8 hypb4 hypcaseH hypcaseI hypcutJX0 hypd2 hype1 hype5 hypf hyph hypleadodd hypn hypone hypp hyppointX10 hypr hypsPos hypsecond hyptargetBad hypx};{rcases hypd3 with hypd3|hypd3;{rcases hypone with hypone|hypone|hypone|hypone;{rcases hypc0 with hypc0|hypc0;{linarith only[hypc0,hypp]};{rcases hypB with hypB|hypB|hypB;{rcases hypx with hypx|hypx;{linarith only[hypA,hypB,hypG,hypI,hypK,hypOLD,hypa5,hypa8,hypb1,hypb4,hypb9,hypc0,hypcaseH,hypd2,hypd3,hypd4,hype5,hyph,hypp,hyptargetBad,hypx]};{linarith only[hypA,hypB,hypG,hypI,hypK,hypOLD,hypa5,hypa8,hypb4,hypb9,hypc0,hypcaseH,hypcaseI,hypd2,hypd3,hype5,hyph,hypone,hypp,hyptargetBad,hypx]}};{linarith only[hypB,hypone]};{rcases hypexkp2 with hypexkp2|hypexkp2;{linarith only[hypB,hypG,hypI,hypK,hypP,hypa8,hypb1,hypb4,hypb9,hypcaseH,hypcutJX0,hypd3,hypd4,hype5,hypexkp2,hypf,hyph,hypp,hypr]};{linarith only[hypB,hypG,hypI,hypK,hypP,hypa5,hypa8,hypb1,hypb4,hypb9,hypc0,hypcaseH,hypcutJX0,hypd2,hypd3,hypd4,hypexkp2,hypf,hyph,hypp,hypr]}}}};{rcases hypb6 with hypb6|hypb6;{linarith only[hypb6,hype1,hypone]};{rcases hypx with hypx|hypx;{linarith only[hypG,hypI,hypK,hypOLD,hypa5,hypb1,hypb4,hypb6,hypb9,hypcaseH,hypcutJX0,hypd2,hypd3,hypd4,hype5,hypf,hyph,hypp,hypx]};{linarith only[hypG,hypI,hypK,hypOLD,hypa5,hypb1,hypb4,hypb6,hypb9,hypcaseH,hypcutJX0,hypd2,hypd3,hypd4,hype1,hype5,hypf,hyph,hypp,hypx]}}};{linarith only[hypd3,hypone]};{rcases hypB with hypB|hypB|hypB;{linarith only[hypB,hypG,hypI,hypK,hypOLD,hypP,hypa5,hypa8,hypb1,hypb4,hypb9,hypcaseH,hypcutJX0,hypd2,hypd3,hypd4,hyph,hypone,hypp]};{linarith only[hypB,hypG,hypI,hypK,hypOLD,hypa5,hypa8,hypb1,hypb4,hypb9,hypcaseH,hypcutJX0,hypd2,hypd3,hypd4,hypf,hyph,hypone,hypp]};{linarith only[hypB,hypG,hypI,hypK,hypP,hypa5,hypa8,hypb1,hypb4,hypb9,hypcaseH,hypcutJX0,hypd2,hypd3,hypd4,hypf,hyph,hypone,hypp,hypr]}}};{rcases hypsPos with hypsPos|hypsPos;{rcases hypx with hypx|hypx;{linarith only[hypG,hypI,hypK,hypP,hypa5,hypa8,hypb9,hypcaseH,hypcaseI,hypcutJX0,hypd2,hypd3,hype5,hypf,hyph,hypp,hypr,hypsPos,hypx]};{linarith only[hypG,hypI,hypK,hypP,hypa5,hypa8,hypb9,hypcaseH,hypcaseI,hypcutJX0,hypd2,hypd3,hype5,hypf,hyph,hypp,hypr,hypsPos,hypx]}};{exact qbBlock63_1 hypA hypG hypOLD hypP hypa4 hypa5 hypa8 hypb1 hypb4 hypb6 hypb9 hypc0 hypcaseI hypcutJX0 hypd0 hypd2 hypd3 hypd4 hypd9 hype1 hype5 hypexkp2 hypf hypleadodd hypn hypp hyppvgp2 hyppvgp3 hypr hypsPos hypsecond hyptargetBad hypx}}}};{linarith only[hypA,hypb1,hypcutJX0,hypd4,hypf,hyptargetBad]}

section
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row63d (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤2*k-2*s+a+2*d-(a%2)+9*i-4*b+4*yy+T+2*v:=by
 have old63:=row_d r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 have j63:0≤k-2*s+a+2*d-(a%2)+6*i-2*b+4*yy+2*v:=by clear * - pa;omega
 by_cases hb63:b=1
 case neg=>clear * - hb63 r0 r3 j63 r38;omega
 by_cases kt63:k+T≤ -2
 case neg=>clear * - hb63 r0 r3 j63 kt63;omega
 have caseOne63:=r40 hb63
 refine qbTree63 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r38;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - ey;omega
 ·clear * - nd;omega
 ·clear * - ex;omega
 ·exact old63
 ·clear * - r5;omega
 ·clear * - r27;omega
 ·clear * - tu;omega
 ·clear * - r17;omega
 ·clear * - r5;omega
 ·clear * - r0;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - red;omega
 ·clear * - hb63 r0 r3 r35;omega
 ·clear * - hb63 r0 r3;omega
 ·clear * - r32;omega
 ·clear * - eu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - r0;omega
 ·clear * - ez;omega
 ·clear * - ;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r32;omega
 ·clear * - r3;omega
 ·clear * - ez;omega
 ·clear * - r22 r8 r19 r43;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - caseOne63 r32 r0 r9 r11;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - op;omega
 ·clear * - op r32 kt63;omega
 ·clear * - op r32 kt63;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r47;omega
 ·clear * - r12 r8;omega
 ·clear * - r20 r8;omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
