import Mathlib.Tactic
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_5 {k l s a d o Z i b R H T v g e m C:ℤ}
  (y:0 ≤ i)
  (B:0≤b)
  (t:0 ≤ i-b)
  (w:0 ≤ -i+e)
  (a3:0≤1-e)
  (c:0≤H)
  (a0:0≤1-i-H)
  (a8:0 ≤ -2*d+o)
  (a9:0≤1+2*d-o)
  (a4:0≤g)
  (W:0 ≤ -a-2*d+3*o+i)
  (a1:0≤Z)
  (h:0≤1-Z)
  (a2:0≤a-Z)
  (a5:0 ≤ m)
  (p:0≤k+2*i-m)
  (u:0≤k+3*i+T)
  (G:0≤1+4*R-e+C)
  (P:0≤1+4*T+C)
  (a6:0 ≤ -l+2*s-o)
  (z:0≤2*a+2*i+4*R+m)
  (a7:0≤k+2*i)
  (b0:0 ≤ -d+o-Z+i)
  (b1:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (x:0≤6*k+3*a-Z+20*i-2*b+4*v)
  (b2:0≤12*k-l-6*s+4*a-o-Z+40*i-3*b+4*v)
  (b3:0≤6*k+4*a+2*d-4*Z+22*i-2*b+4*v)
  (b4:0≤9*k-4*s+3*a+d-Z+30*i-2*b+4*v)
  (q:0≤1-R-T+v)
  (D:0≤k+l-o+4*H-2*g∨0≤k-2*a-4*R+4*H)
  (r:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (J:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (L:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (N:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (I:0 ≤ -2-v∨0≤v)
  (K:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (O:0 ≤ -1-d∨0≤d)
  (n:0 ≤ -2+2*R-v∨0 ≤ -2*R+v)
  (Q:0 ≤ -d+R∨0 ≤ -1+d-R)
  (E:0≤2-k∨0 ≤ -4+k)
  (A:0 ≤ -k∨0 ≤ -2+k)
  (S:0 ≤ -k+a-Z∨0 ≤ -2+k-a+Z)
  (U:0 ≤ -k-2*R∨0 ≤ -2+k+2*R)
  (j:0 ≤ -3-R-T∨0≤1+R+T∨0 ≤ -R-T+v)
  (f:0 ≤ -i∨0 ≤ -1+i)
  (V:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (M:0 ≤ -7-R-T∨0≤5+R+T∨0 ≤ -R-T+v)
  (F:0 ≤ -H∨0 ≤ -1+H) :
  0≤6*k+2*a-Z+20*i-b+3*H+4*v:=by
 by_contra! hneg
 have hc:6*k+2*a-Z+20*i-b+3*H+4*v ≤ -1:=by clear * - hneg; omega
 rcases I with I|I
 ·rcases O with O|O
  ·linarith only[hc,B,w,a3,c,a9,W,x,O]
  ·rcases Q with Q|Q
   ·linarith only[hc,y,B,c,u,x,b3,q,I,O,Q]
   ·rcases n with n|n
    {rcases E with E|E;{rcases j with j|j|j;{rcases N with N|N;{rcases r with r|r|r;{linarith only[hc,t,c,a0,h,u,P,q,r,n,j]};{rcases K with K|K;{rcases f with f|f;{linarith only[B,h,u,x,K,n,E,j,f]};{rcases V with V|V;{linarith only[w,c,a0,p,u,G,r,j,V]};{linarith only[hc,t,a3,c,h,P,z,q,r,N,K,f,V]}}};{rcases f with f|f;{linarith only[hc,t,c,a1,u,q,K,n,E,f]};{rcases L with L|L|L;{linarith only[hc,c,h,p,u,z,q,L,K,n,f]};{linarith only[w,c,a0,P,q,r,L,n,j]};{linarith only[hc,t,w,c,h,P,z,q,r,L,K,n,f]}}}};{linarith only[hc,t,c,W,h,p,u,P,x,q,r,n,j]}};{rcases f with f|f;{linarith only[hc,B,w,c,p,x,N,E,f]};{linarith only[hc,w,c,h,p,u,z,x,q,N,f]}}};{rcases D with D|D;{linarith only[hc,y,B,a8,a4,u,a6,b0,x,b2,q,D,n,Q,j]};{linarith only[hc,y,B,c,a2,x,q,D,n,j]}};{linarith only[hc,c,h,p,u,z,x,n,E,j]}};{rcases S with S|S;{linarith only[hc,t,c,h,p,u,z,q,n,E,S]};{rcases U with U|U;{rcases M with M|M|M;{linarith only[hc,y,t,c,h,p,u,z,q,S,M]};{linarith only[hc,y,t,c,h,p,z,q,E,U,M]};{linarith only[hc,y,t,c,h,p,u,z,E,M]}};{linarith only[hc,y,c,a2,u,x,q,U]}}}}
    {rcases A with A|A;{rcases J with J|J;{rcases f with f|f;{rcases j with j|j|j;{linarith only[hc,t,w,c,h,p,u,G,q,J,A,j,f]};{rcases D with D|D;{rcases F with F|F;{linarith only[B,a4,W,a1,a6,b1,b4,D,I,O,A,f,F]};{linarith only[hc,y,B,h,a7,x,q,j,F]}};{rcases F with F|F;{linarith only[B,w,a1,p,G,x,D,J,I,A,f,F]};{linarith only[hc,y,B,h,a7,x,q,j,F]}}};{linarith only[hc,t,w,c,h,p,u,G,J,I,A,j,f]}};{linarith only[hc,t,w,c,h,a5,p,G,J,n,f]}};{linarith only[hc,t,w,c,h,p,G,z,J,I,n,A]}};{rcases r with r|r|r;{linarith only[hc,y,t,w,c,h,G,r,n,A]};{linarith only[hc,y,t,w,c,h,p,G,z,r,n,A]};{linarith only[hc,y,t,w,c,W,h,p,G,r,n,A]}}}
 ·linarith only[hc,y,c,a2,a5,p,x,I]
