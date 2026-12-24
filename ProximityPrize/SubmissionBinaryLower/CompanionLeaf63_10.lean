import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

theorem nqBlock63_10 {k l s a d o z i b yy R H T w g e m π₀ yr zz y g₁ P rA rC:ℤ}
 (A:0≤ -a+2*o+i+y) (BOOST:b≤0∨1≤a∧m≤0∨m+1≤k+2*i) (E:0≤ a-o-yy+R-g+zz)
 (E5:0≤ i-b) (F:0≤ -i+e) (G:0≤ yy)
 (hH63:0≤H) (I:0≤ 1-y) (K:0≤ -l+2*i)
 (ONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (U:0≤ 1-rC) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (a4:0≤ k-2*a-4*R+4*H) (a5:0≤ g₁) (a8:0≤ a+3*i+2*m-π₀)
 (a9:0≤ 2*o+4*g-m) (b63:0≤b) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b2:0≤ a) (b8:0≤ 1+4*T+π₀) (c:0≤ -s-T-g₁)
 (c1:0≤ 2*a+2*i+4*R+m) (c3:0≤ 1-i-H) (c6:0≤ w+rA)
 (d2:0≤ 1-rA) (d3:0≤ 1+4*R-e+π₀) (d9:0≤ a-z)
 (e2:0≤ m) (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m)
 (h3:0≤ 1-z) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (old:0≤12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w) (q:0≤ -d+P) (r:0≤ k+3*i+T)
 (targetBad:23*k-9*l-20*s+7*a+5*d+2*o-7*z+89*i-13*b-4*R+5*H+6*w+9*P≤ -1) (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P) (v:0≤ w+yr-zz+rC):False:=by
 rcases b0 with b0|b0;{rcases BOOST with BOOST|BOOST|BOOST;{rcases u5 with u5|u5;{linarith only[BOOST,Xh,a4,a5,a8,a9,b0,b8,c,c1,c6,d2,d9,e2,gradezero,h,h3,targetBad,u5]};{rcases j9 with j9|j9;{linarith only[BOOST,E5,K,a5,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[BOOST,K,Xh,a4,a5,a8,b2,b8,c,c6,d2,d9,gradezero,h,j9,old,targetBad,u5]}}};{rcases ONE with ONE|ONE|ONE|ONE|ONE;{rcases u5 with u5|u5;{linarith only[BOOST,ONE,Xh,a4,a5,a8,a9,b0,b8,c,c1,c6,d2,e2,gradezero,h,h3,targetBad,u5]};{rcases j9 with j9|j9;{linarith only[E5,K,ONE,a5,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[E5,K,ONE,Xh,a4,a5,a8,b8,c,c6,d2,d9,gradezero,h,j9,old,targetBad,u5]}}};{linarith only[BOOST,ONE]};{linarith only[E5,hH63,K,ONE,Xh,a4,a5,a8,a9,b0,b8,c,c3,c6,d2,e2,h3,r,targetBad]};{rcases u5 with u5|u5;{linarith only[BOOST,E5,hH63,K,ONE,Xh,a5,a8,a9,b63,b0,b8,c,c6,d2,h3,targetBad,u5]};{linarith only[BOOST,E5,K,ONE,a4,a5,a8,b8,c,c6,d2,gradezero,h3,old,r,targetBad,u5]}};{linarith only[A,BOOST,E,E5,G,I,K,ONE,U,a4,a5,a8,a9,b0,b8,c,c3,e2,gradezero,h3,n,old,targetBad,v]}};{linarith only[A,BOOST,E,E5,G,hH63,I,K,U,Xh,a4,a5,a8,a9,b0,b8,c,c3,d9,e2,h3,n,targetBad,v]}};{rcases ONE with ONE|ONE|ONE|ONE|ONE;{rcases u5 with u5|u5;{linarith only[A,hH63,K,ONE,Xh,a5,a8,b0,b8,c,c1,c6,d2,d9,gradezero,h3,r,targetBad,u5]};{rcases j9 with j9|j9;{linarith only[E5,K,ONE,a5,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[E5,K,ONE,Xh,a4,a5,a8,b8,c,c6,d2,d9,gradezero,h,j9,old,targetBad,u5]}}};{rcases BOOST with BOOST|BOOST|BOOST;{rcases u5 with u5|u5;{linarith only[A,BOOST,ONE,Xh,a4,a5,a8,b0,b8,c,c1,c6,d2,d9,e2,gradezero,h,targetBad,u5]};{rcases j9 with j9|j9;{linarith only[BOOST,E5,K,a5,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[BOOST,K,Xh,a4,a5,a8,b2,b8,c,c6,d2,d9,gradezero,h,j9,old,targetBad,u5]}}};{linarith only[BOOST,ONE]};{rcases j9 with j9|j9;{linarith only[A,BOOST,E5,hH63,K,ONE,a5,a8,b0,b8,c,c3,c6,d2,d9,e2,gradezero,j9,targetBad]};{linarith only[A,BOOST,hH63,K,ONE,Xh,a4,a5,a8,b0,b8,c,c3,c6,d2,d9,e2,j9,targetBad]}}};{linarith only[A,E5,hH63,K,ONE,Xh,a5,a8,b0,b8,c,c3,c6,d2,gradezero,h3,old,r,targetBad]};{rcases BOOST with BOOST|BOOST|BOOST;{rcases u5 with u5|u5;{linarith only[A,BOOST,hH63,K,ONE,Xh,a5,a8,b0,b8,c,c6,d2,d9,h,h3,r,targetBad,u5]};{rcases j9 with j9|j9;{linarith only[BOOST,E5,K,a5,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[BOOST,K,Xh,a4,a5,a8,b2,b8,c,c6,d2,d9,gradezero,h,j9,old,targetBad,u5]}}};{rcases u5 with u5|u5;{linarith only[A,BOOST,E5,F,hH63,K,ONE,Xh,a5,a8,b63,b0,b8,c,c6,d2,d3,h3,targetBad,u5]};{linarith only[BOOST,E5,K,ONE,a4,a5,a8,b8,c,c6,d2,gradezero,h3,old,r,targetBad,u5]}};{linarith only[A,BOOST,E5,I,K,ONE,Xh,a4,a5,a8,b0,b8,c,c6,d2,d9,e2,gradezero,q,targetBad]}};{rcases u5 with u5|u5;{linarith only[A,ONE,Xh,a4,a5,a8,b63,b0,b2,b8,c,c3,c6,d2,d9,e2,h,targetBad,u5]};{rcases BOOST with BOOST|BOOST|BOOST;{rcases j9 with j9|j9;{linarith only[BOOST,E5,K,a5,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[BOOST,K,Xh,a4,a5,a8,b2,b8,c,c6,d2,d9,gradezero,h,j9,old,targetBad,u5]}};{linarith only[BOOST,E5,K,ONE,a4,a5,a8,b8,c,c3,c6,d2,d9,gradezero,old,targetBad,u5]};{linarith only[A,BOOST,E5,I,K,Xh,a4,a5,a8,b2,b8,c,c3,c6,d2,d9,e2,q,targetBad,u5]}}}}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
