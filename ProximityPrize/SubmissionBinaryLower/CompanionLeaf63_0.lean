import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem nqBlock63_0 {k l s a d o z i b R H w g m yr y P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (BOOST:b≤0∨1≤a∧m≤0∨m+1≤k+2*i) (E5:0≤ i-b)
 (hH63:0≤H) (I:0≤ 1-y) (W:0≤ 1-rB)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g) (a9:0≤ 2*o+4*g-m)
 (b63:0≤b) (b2:0≤ a) (c:0≤ -s)
 (c1:0≤ 2*a+2*i+4*R+m) (c3:0≤ 1-i-H) (c6:0≤ w+rA)
 (d2:0≤ 1-rA) (d9:0≤ a-z) (e2:0≤ m)
 (g8:0≤ -1-R∨0≤ R) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m)
 (h3:0≤ 1-z) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr) (q:0≤ -d+P) (targetBad:23*k-9*l-20*s+7*a+5*d+2*o-7*z+89*i-13*b-4*R+5*H+6*w+9*P≤ -1)
 (v:0≤ w+yr+rB):False:=by
 rcases a4 with a4|a4;{rcases j9 with j9|j9;{rcases l8 with l8|l8;{rcases BOOST with BOOST|BOOST|BOOST;{linarith only[A,BOOST,I,Xh,a4,b2,c,c1,c6,d2,d9,e2,gradezero,h,l8,q,targetBad]};{rcases g8 with g8|g8;{linarith only[A,BOOST,E5,hH63,I,Xh,a4,c,c1,c6,d2,d9,e2,g8,gradezero,h,h3,j9,l8,q,targetBad]};{linarith only[A,BOOST,E5,I,c,c3,d2,e2,g8,gradezero,h,h3,j9,l8,targetBad]}};{linarith only[BOOST,E5,c,c1,c3,d9,e2,gradezero,h3,j9,targetBad]}};{linarith only[E5,hH63,Xh,b63,c,c6,d2,d9,e2,gradezero,h,j9,l8,q,targetBad]}};{linarith only[A,E5,hH63,I,Xh,a4,b63,b2,c,c6,d2,d9,e2,h,j9,q,targetBad]}};{rcases j9 with j9|j9;{rcases l8 with l8|l8;{rcases BOOST with BOOST|BOOST|BOOST;{linarith only[A,BOOST,I,c,c1,c3,d2,d9,e2,gradezero,h,h3,j9,l8,targetBad]};{rcases g8 with g8|g8;{linarith only[A,BOOST,E5,hH63,I,Xh,c,c1,c6,d2,e2,g8,gradezero,h,h3,q,targetBad]};{linarith only[A,BOOST,E5,I,c,c3,d2,e2,g8,gradezero,h,h3,j9,l8,targetBad]}};{linarith only[BOOST,E5,c,c1,c3,d9,e2,gradezero,h3,j9,targetBad]}};{linarith only[E5,hH63,Xh,b63,c,c6,d2,d9,e2,gradezero,h,j9,l8,q,targetBad]}};{linarith only[A,E5,I,W,Xh,a4,a9,b63,b2,c,c6,d2,d9,e2,h,j9,n,q,targetBad,v]}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
