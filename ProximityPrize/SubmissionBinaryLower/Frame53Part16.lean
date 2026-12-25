import Mathlib.Tactic
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_16 {k l s a d o Z i b t R H T v g e m C V:ℤ}
  (a9:0 ≤ i)
  (c:0 ≤ i-b)
  (A:0 ≤ -i+e)
  (a5:0≤1-e)
  (b0:0≤H)
  (b1:0≤1-i-H)
  (b2:0 ≤ -2*d+o)
  (L:0≤1+2*d-o)
  (I:0≤g)
  (B:0 ≤ -a-2*d+3*o+i)
  (E:0≤Z)
  (S:0≤2*o+4*g-m)
  (n:0≤k+2*i-m)
  (x:0≤t)
  (u:0≤k+3*i+T)
  (a0:0≤1+4*R-e+C)
  (P:0≤1+4*T+C)
  (f:0 ≤ -l+2*s-o)
  (M:0≤2*a+2*i+4*R+m)
  (O:0≤k+2*i)
  (b3:0≤1+2*d+i)
  (a7:0≤a+i+2*R+m)
  (N:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (a8:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (y:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (z:0≤1+t+v-g)
  (p:0≤2-R-T+2*V)
  (h:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (Q:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (r:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (F:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (q:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (J:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (j:0 ≤ -2+T-V∨0 ≤ -T+V)
  (w:0 ≤ -i∨0 ≤ -1+i)
  (K:0 ≤ -1-d∨0≤d)
  (a1:0 ≤ -1-o∨0≤o)
  (a6:0 ≤ -v∨0 ≤ -2+v)
  (a2:0 ≤ -o∨0 ≤ -1+o)
  (U:0 ≤ -1-i-R∨0 ≤ i+R)
  (a3:0≤d-o∨0 ≤ -1-d+o)
  (G:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (W:0≤2-R+T∨0 ≤ -6+R-T∨0 ≤ -R-T+2*V)
  (a4:0≤1-s∨0 ≤ -2+s) :
  0≤5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V:=by
 by_contra! hneg
 have hc:5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V ≤ -1:=by clear * - hneg; omega
 rcases w with w|w
 ·rcases K with K|K
  ·linarith only[b3,w,K]
  {rcases j with j|j;{rcases G with G|G|G;{linarith only[hc,c,L,I,B,E,n,u,f,M,O,N,z,p,j,w,G]};{linarith only[hc,c,L,B,E,n,x,u,f,M,O,N,z,p,j,w,G]};{linarith only[hc,c,L,I,B,E,n,x,u,f,M,O,N,p,j,w,G]}};{rcases D with D|D;{linarith only[hc,c,u,f,O,y,D,j]};{rcases a2 with a2|a2;{linarith only[hc,c,B,E,n,u,f,M,N,y,p,j,w,K,a2]};{rcases a3 with a3|a3;{linarith only[b2,a2,a3]};{rcases Q with Q|Q;{linarith only[hc,c,I,n,u,f,y,D,Q,j,K,a3]};{rcases J with J|J;{rcases G with G|G|G;{linarith only[hc,c,S,n,u,z,D,Q,J,j,G]};{rcases a6 with a6|a6;{rcases W with W|W|W;{linarith only[hc,c,L,B,n,x,f,y,p,D,Q,G,W]};{linarith only[hc,c,S,n,u,z,p,D,Q,J,a6,W]};{linarith only[hc,c,L,B,n,x,u,f,y,z,D,Q,J,G,W]}};{linarith only[hc,c,L,S,n,x,u,f,y,p,D,J,a6]}};{linarith only[hc,c,S,n,x,u,p,D,Q,J,j,K,G]}};{linarith only[hc,a9,c,A,E,n,u,f,a8,y,p,D,Q,J,j,a2,a3]}}}}}}}
 ·rcases a1 with a1|a1
  ·linarith only[hc,c,b0,b1,L,B,E,n,u,f,a7,N,y,p,a1]
  ·rcases K with K|K
   ·linarith only[L,K,a1]
   ·rcases r with r|r|r
    ·linarith only[A,r,w]
    {rcases q with q|q|q;{linarith only[hc,c,I,n,x,u,f,O,a7,y,z,p,r,q,w,a1]};{rcases j with j|j;{rcases h with h|h|h;{linarith only[hc,c,A,I,B,x,a0,f,O,y,z,p,h,r,q,j,w]};{linarith only[hc,c,A,I,B,n,x,a0,f,M,y,z,p,h,r,q,j,w]};{linarith only[hc,c,A,I,B,n,x,a0,f,O,y,z,p,h,r,q,j,w]}};{linarith only[hc,c,A,a5,I,B,E,n,x,u,f,M,N,y,z,r,q,j]}};{rcases j with j|j;{linarith only[hc,c,I,B,n,x,u,f,M,O,z,p,r,q,j]};{rcases h with h|h|h;{linarith only[hc,c,A,a5,I,B,E,u,P,f,N,y,h,r,q,j]};{rcases F with F|F|F;{linarith only[hc,A,I,E,S,n,x,P,f,M,N,z,p,h,r,F,q,w]};{linarith only[hc,c,A,I,B,E,n,P,f,N,y,h,F,q,j,w]};{rcases J with J|J;{linarith only[hc,c,A,I,S,x,P,f,y,z,p,h,r,F,q,J,w]};{linarith only[hc,c,A,B,S,P,f,y,p,h,F,q,J,j,w]}}};{linarith only[hc,c,I,B,n,u,P,f,y,h,r,q,j]}}}}
    {rcases U with U|U;{rcases a4 with a4|a4;{linarith only[hc,c,n,x,u,f,M,O,z,p,r,w,K,U,a4]};{rcases h with h|h|h;{linarith only[hc,c,A,L,B,E,x,u,a0,f,N,z,p,h,r,w,U]};{rcases q with q|q|q;{linarith only[q,a4]};{linarith only[hc,c,A,B,n,x,u,a0,f,M,z,p,h,r,q,w,K]};{rcases F with F|F|F;{linarith only[hc,A,L,E,S,n,x,P,f,M,N,z,p,h,r,F,q,w]};{linarith only[A,a5,P,h,r,F,q,a4]};{linarith only[hc,c,A,L,E,S,x,P,f,M,N,z,p,h,r,F,q,w]}}};{rcases D with D|D;{linarith only[hc,c,A,L,n,x,u,a0,O,z,p,h,D,r,w,U]};{linarith only[hc,c,A,a5,L,B,E,n,P,f,M,a8,y,p,h,D,r]}}}};{linarith only[hc,c,A,a5,E,x,u,f,O,N,y,z,p,r,K,U]}}
