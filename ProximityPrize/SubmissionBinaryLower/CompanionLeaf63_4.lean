import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000

private theorem nqBlock63_4_aux4 {k l s a d o z i b R H T w g e m π₀ yr y g₁ P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (BOOST:b≤0∨1≤a∧m≤0∨m+1≤k+2*i) (E5:0≤ i-b)
 (F:0≤ -i+e) (hH63:0≤H) (I:0≤ 1-y)
 (K:0≤ -l+2*i) (ONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a4:0≤ k+l-o+4*H-2*g)
 (a5:0≤ g₁) (a8:0≤ a+3*i+2*m-π₀) (a9:0≤ 2*o+4*g-m)
 (b63:0≤b) (b0:0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b2:0≤ a)
 (b8:0≤ 1+4*T+π₀) (c:0≤ -s-T-g₁) (c1:0≤ 2*a+2*i+4*R+m)
 (c3:0≤ 1-i-H) (c6:0≤ w+rA) (d2:0≤ 1-rA)
 (d3:0≤ 1+4*R-e+π₀) (d9:0≤ a-z) (e2:0≤ m)
 (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m) (h3:0≤ 1-z)
 (h9:0≤ y) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (old:0≤12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w) (q:0≤ -d+P) (r:0≤ k+3*i+T)
 (targetBad:23*k-9*l-20*s+7*a+5*d+2*o-7*z+89*i-13*b-4*R+5*H+6*w+9*P≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (v:0≤ w+yr+rB):False:=by
 rcases u with u|u|u;{rcases u5 with u5|u5;{linarith only[A,E5,F,hH63,K,Xh,a5,a8,b0,b8,c,c6,d2,d9,e2,h3,r,targetBad,u,u5]};{rcases j9 with j9|j9;{linarith only[E5,F,K,Xh,a5,c,c6,d2,d9,gradezero,j9,old,r,targetBad,u,u5]};{linarith only[F,hH63,K,W,a4,a5,b63,b2,c,c6,d2,d9,e2,h,j9,n,old,targetBad,u,u5,v]}}};{rcases BOOST with BOOST|BOOST|BOOST;{rcases u5 with u5|u5;{linarith only[A,BOOST,hH63,K,Xh,a5,a8,b0,b8,c,c1,c6,d2,d9,gradezero,h3,r,targetBad,u5]};{rcases j9 with j9|j9;{linarith only[BOOST,E5,K,a5,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[BOOST,E5,W,Xh,a4,a5,a8,b63,b0,b2,b8,c,c6,d2,d9,e2,h,h9,j9,n,q,targetBad,u,u5,v]}}};{rcases ONE with ONE|ONE|ONE|ONE|ONE;{rcases j9 with j9|j9;{linarith only[A,BOOST,E5,K,ONE,a4,a5,a9,c,c6,d2,e2,gradezero,h,h3,j9,q,r,targetBad,u]};{linarith only[A,BOOST,ONE,W,Xh,a4,a5,a8,b0,b8,c,c6,d2,gradezero,h3,h9,j9,n,r,targetBad,u,v]}};{linarith only[BOOST,ONE]};{linarith only[A,E5,hH63,K,ONE,Xh,a5,a8,b0,b8,c,c3,c6,d2,gradezero,h3,old,r,targetBad]};{rcases j9 with j9|j9;{linarith only[A,BOOST,E5,hH63,K,ONE,W,a5,a8,b8,c,c6,d2,h3,j9,n,q,r,targetBad,u,v]};{linarith only[A,BOOST,E5,hH63,ONE,W,Xh,a5,a8,b8,c,c6,d2,h3,j9,n,q,r,targetBad,u,v]}};{rcases Q9 with Q9|Q9;{linarith only[BOOST,E5,K,ONE,Q9,W,a4,a5,a9,c,c3,e2,gradezero,h,h3,n,r,targetBad,v]};{linarith only[A,BOOST,E5,ONE,Q9,W,Xh,a4,a5,a8,b63,b8,c,h3,n,q,r,targetBad,u,v]}}};{linarith only[A,BOOST,E5,hH63,K,W,Xh,a5,a8,b0,b8,c,c1,c3,d9,e2,h3,h9,n,targetBad,u,v]}};{rcases ONE with ONE|ONE|ONE|ONE|ONE;{rcases u5 with u5|u5;{linarith only[A,hH63,K,ONE,Xh,a5,a8,b0,b8,c,c1,c6,d2,d9,gradezero,h3,r,targetBad,u5]};{linarith only[A,I,K,ONE,W,a4,a5,a8,b2,b8,c,c6,d2,d9,e2,gradezero,h,n,old,targetBad,u,u5,v]}};{rcases BOOST with BOOST|BOOST|BOOST;{rcases j9 with j9|j9;{linarith only[A,BOOST,E5,I,K,a4,a5,b0,c,c1,c6,d2,d9,gradezero,j9,old,targetBad,u]};{linarith only[A,BOOST,I,ONE,W,Xh,a4,a5,a8,b0,b8,c,c6,d2,d9,gradezero,h,j9,n,old,targetBad,u,v]}};{linarith only[BOOST,ONE]};{rcases j9 with j9|j9;{linarith only[A,BOOST,E5,hH63,K,ONE,a5,a8,b0,b8,c,c3,c6,d2,d9,e2,gradezero,j9,targetBad]};{linarith only[A,BOOST,hH63,ONE,W,Xh,a4,a5,a8,b63,b0,b8,c,c3,c6,d2,d9,e2,j9,n,targetBad,v]}}};{linarith only[A,E5,hH63,K,ONE,Xh,a5,a8,b0,b8,c,c3,c6,d2,gradezero,h3,old,r,targetBad]};{rcases BOOST with BOOST|BOOST|BOOST;{rcases u5 with u5|u5;{linarith only[A,BOOST,hH63,K,ONE,Xh,a5,a8,b0,b8,c,c6,d2,d9,h,h3,r,targetBad,u5]};{linarith only[A,BOOST,I,K,W,Xh,a4,a5,a8,b2,b8,c,c6,d2,d9,gradezero,h,n,old,targetBad,u,u5,v]}};{rcases u5 with u5|u5;{linarith only[A,BOOST,E5,F,hH63,K,ONE,Xh,a5,a8,b63,b0,b8,c,c6,d2,d3,h3,targetBad,u5]};{linarith only[A,BOOST,E5,I,K,ONE,W,a4,a5,a8,b8,c,c6,d2,d9,gradezero,n,old,targetBad,u,u5,v]}};{linarith only[A,BOOST,E5,I,K,ONE,W,Xh,a4,a5,a8,b2,b8,c,c6,d2,d9,e2,n,q,targetBad,u,v]}};{rcases u5 with u5|u5;{linarith only[A,hH63,I,ONE,W,Xh,a4,a5,a8,a9,b63,b0,b2,b8,c,c3,d9,n,targetBad,u,u5,v]};{rcases BOOST with BOOST|BOOST|BOOST;{linarith only[A,BOOST,I,K,W,Xh,a4,a5,a8,b2,b8,c,c6,d2,d9,gradezero,h,n,old,targetBad,u,u5,v]};{rcases j9 with j9|j9;{rcases Q9 with Q9|Q9;{linarith only[BOOST,E5,K,ONE,Q9,W,a4,a5,a9,c,c3,e2,gradezero,h,h3,n,r,targetBad,v]};{linarith only[A,BOOST,E5,I,K,Q9,a4,a5,a8,b8,c,c3,gradezero,h3,j9,n,old,targetBad,u,u5,v]}};{linarith only[A,BOOST,I,ONE,W,Xh,a4,a5,a8,b63,b8,c,c3,h3,j9,n,old,targetBad,u,u5,v]}};{linarith only[BOOST,E5,K,W,Xh,a4,a5,a8,b2,b8,c,c3,d9,e2,gradezero,n,old,targetBad,u5,v]}}}}

theorem nqBlock63_4 {k l s a d o z i b R H T w g e m π₀ yr y g₁ P rA rB:ℤ}
 (A:0≤ -a+2*o+i+y) (BOOST:b≤0∨1≤a∧m≤0∨m+1≤k+2*i) (E5:0≤ i-b)
 (F:0≤ -i+e) (hH63:0≤H) (I:0≤ 1-y)
 (K:0≤ -l+2*i) (ONE:b≤0∨a≤0∨2≤a∨0≤k∨0≤R) (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (W:0≤ 1-rB) (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P) (a4:0≤ k+l-o+4*H-2*g)
 (a5:0≤ g₁) (a8:0≤ a+3*i+2*m-π₀) (a9:0≤ 2*o+4*g-m)
 (b63:0≤b) (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P) (b2:0≤ a)
 (b8:0≤ 1+4*T+π₀) (c:0≤ -s-T-g₁) (c1:0≤ 2*a+2*i+4*R+m)
 (c3:0≤ 1-i-H) (c6:0≤ w+rA) (d2:0≤ 1-rA)
 (d3:0≤ 1+4*R-e+π₀) (d9:0≤ a-z) (e2:0≤ m)
 (gradezero:0≤ 7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P) (h:0≤ k+2*i-m) (h3:0≤ 1-z)
 (h9:0≤ y) (j9:0≤ 2*d-o∨0≤ -1-2*d+o) (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (old:0≤12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w) (q:0≤ -d+P) (r:0≤ k+3*i+T)
 (targetBad:23*k-9*l-20*s+7*a+5*d+2*o-7*z+89*i-13*b-4*R+5*H+6*w+9*P≤ -1) (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y) (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (v:0≤ w+yr+rB):False:=by
 rcases b0 with b0|b0;{rcases BOOST with BOOST|BOOST|BOOST;{rcases u5 with u5|u5;{linarith only[BOOST,hH63,K,Xh,a5,a8,a9,b0,b8,c,c6,d2,d9,e2,gradezero,h3,r,targetBad,u5]};{rcases j9 with j9|j9;{linarith only[BOOST,E5,K,Xh,a5,a9,b0,c,c6,d2,d9,e2,gradezero,h,j9,old,r,targetBad,u5]};{linarith only[BOOST,W,Xh,a4,a5,a8,a9,b0,b8,c,c6,d2,d9,gradezero,h,j9,n,r,targetBad,u5,v]}}};{rcases u with u|u|u;{linarith only[BOOST,E5,F,hH63,K,W,Xh,a4,a5,a9,b0,c,c1,e2,h3,n,r,targetBad,u,v]};{rcases ONE with ONE|ONE|ONE|ONE|ONE;{linarith only[BOOST,E5,hH63,K,ONE,W,Xh,a4,a5,a9,b0,c,c6,d2,e2,h3,n,r,targetBad,v]};{linarith only[BOOST,ONE]};{linarith only[E5,hH63,K,ONE,W,Xh,a4,a5,a9,b0,c,c3,c6,d2,e2,h3,n,r,targetBad,v]};{rcases j9 with j9|j9;{linarith only[BOOST,E5,hH63,K,ONE,W,a5,a8,a9,b0,b8,c,gradezero,h3,j9,n,r,targetBad,v]};{linarith only[BOOST,E5,F,ONE,W,Xh,a4,a5,a8,a9,b0,b8,c,d3,h3,j9,n,r,targetBad,v]}};{rcases j9 with j9|j9;{rcases Q9 with Q9|Q9;{linarith only[BOOST,E5,K,ONE,Q9,W,a4,a5,a9,c,c3,e2,gradezero,h,h3,n,r,targetBad,v]};{linarith only[A,BOOST,E5,hH63,K,ONE,Q9,a5,a9,c,e2,h3,j9,n,q,r,targetBad,u,v]}};{linarith only[BOOST,E5,ONE,W,Xh,a4,a5,a8,a9,b0,b8,c,c3,h3,j9,n,r,targetBad,v]}}};{rcases ONE with ONE|ONE|ONE|ONE|ONE;{linarith only[BOOST,E5,hH63,K,ONE,W,Xh,a4,a5,a9,b0,c,c6,d2,e2,h3,n,r,targetBad,v]};{linarith only[BOOST,ONE]};{linarith only[E5,hH63,K,ONE,W,Xh,a4,a5,a9,b0,c,c3,c6,d2,e2,h3,n,r,targetBad,v]};{rcases j9 with j9|j9;{linarith only[BOOST,E5,hH63,K,ONE,W,a5,a8,a9,b0,b8,c,gradezero,h3,j9,n,r,targetBad,v]};{linarith only[BOOST,E5,F,ONE,W,Xh,a4,a5,a8,a9,b0,b8,c,d3,h3,j9,n,r,targetBad,v]}};{rcases Q9 with Q9|Q9;{linarith only[BOOST,E5,K,ONE,Q9,W,a4,a5,a9,c,c3,e2,gradezero,h,h3,n,r,targetBad,v]};{linarith only[A,BOOST,I,K,ONE,Q9,W,Xh,a4,a5,a8,b0,b8,c,c3,h3,n,old,targetBad,u,v]}}}};{linarith only[BOOST,E5,hH63,K,W,Xh,a5,a8,a9,b0,b2,b8,c,c3,c6,d2,d9,e2,n,targetBad,v]}};{exact nqBlock63_4_aux4 A BOOST E5 F hH63 I K ONE Q9 W Xh a4 a5 a8 a9 b63 b0 b2 b8 c c1 c3 c6 d2 d3 d9 e2 gradezero h h3 h9 j9 n old q r targetBad u u5 v}

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
