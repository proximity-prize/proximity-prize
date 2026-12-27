import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 39850500 in
theorem companionFrame53_0 {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (I:0 ≤ i)
  (p0:0≤b)
  (A:0 ≤ i-b)
  (p:0 ≤ -i+e)
  (Q:0≤1-e)
  (a0:0≤H)
  (D:0≤1-i-H)
  (d1:0 ≤ -2*d+o)
  (q:0≤1+2*d-o)
  (b6:0≤g)
  (S:0≤a)
  (d4:0 ≤ -a-2*d+3*o+i)
  (d5:0≤Z)
  (M:0≤1-Z)
  (w:0≤a-Z)
  (b7:0 ≤ m)
  (e1:0≤2*o+4*g-m)
  (y:0≤k+2*i-m)
  (j8:0 ≤ s)
  (f:0≤t)
  (z:0≤k+3*i+T)
  (b9:0≤1+4*R-e+C)
  (x:0≤1+4*T+C)
  (h:0 ≤ -l+2*s-o)
  (a7:0≤2*a+2*i+4*R+m)
  (k7:0≤k+2*i)
  (f1:0≤1+2*d+i)
  (p1:0≤a+i+2*R+m)
  (c8:0 ≤ -d+o-Z+i)
  (e4:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (F:0≤l+2*a-o-2*t+2*J)
  (c0:0 ≤ -l-2*a+o+2*t-2*J)
  (N:0 ≤ -k+2*a-4*H+2*W)
  (L:0≤k-2*a+4*H-2*W)
  (d8:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (e0:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c9:0≤9*k-12*s+2*a+4*d-2*Z+30*i+2*H)
  (c5:0≤10*k-2*l-7*s+3*a+5*d-3*o-2*Z+33*i-4*b+2*t+R+2*H+v)
  (r:0≤4-R-T+v)
  (b2:0 ≤ -s∨0≤l-2*s+o)
  (c:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (i1:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (a6:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (a1:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (V:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (K:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (g0:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (j:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (b0:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (a8:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (n:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (G:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (e2:0 ≤ -g∨0≤a+2*d-i+4*g+e-m)
  (c4:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (a5:0≤a-i+e-m∨0≤k-Z+i+e-m)
  (O:0 ≤ -R-T+v∨0 ≤ -4-R+T∨0 ≤ -4+R-T)
  (f3:0 ≤ -R+T∨0 ≤ -4+R-T)
  (b4:0≤t-g∨0 ≤ -4-t+g)
  (d2:0 ≤ -4+2*R-W∨0 ≤ -2*R+W)
  (u:0 ≤ -8+2*T-v∨0 ≤ -2*T+v)
  (a4:0 ≤ -2-W∨0≤W)
  (g1:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (h3:0 ≤ -g∨0 ≤ -1+g)
  (g2:0 ≤ -1-J∨0≤J)
  (b5:0 ≤ -1-d∨0≤d)
  (f4:0 ≤ -o∨0 ≤ -1+o)
  (d6:0 ≤ -4-2*R-W∨0≤2*R+W)
  (g9:0 ≤ -2+2*d-W∨0 ≤ -2*d+W)
  (l9:0 ≤ -2+2*J-W∨0 ≤ -2*J+W)
  (g5:0 ≤ -2*R+W∨0 ≤ -4+2*R-W)
  (m0:0≤1-s∨0 ≤ -2+s)
  (d7:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (d0:0 ≤ -2-k∨0≤k)
  (a9:0 ≤ -i∨0 ≤ -1+i)
  (d3:0 ≤ -b∨0 ≤ -1+b)
  (c3:0 ≤ -e∨0 ≤ -1+e)
  (e3:0 ≤ -k-2*Z∨0 ≤ -4+k+2*Z)
  (b3:0 ≤ -Z∨0 ≤ -1+Z)
  (i6:0≤k-2*d∨0 ≤ -2-k+2*d)
  (k8:0 ≤ -k-2*a∨0 ≤ -4+k+2*a)
  (f6:0≤k-2*Z∨0 ≤ -4-k+2*Z)
  (i3:0 ≤ -4-2*k+4*d-4*Z∨0≤2*k-4*d+4*Z)
  (i4:0 ≤ -2*k-2*R+3*W∨0 ≤ -4+2*k+2*R-3*W)
  (d9:0 ≤ -d∨0 ≤ -1+d)
  (e7:0 ≤ -8+8*d∨0 ≤ -8*d)
  (m1:0 ≤ -1+d-2*J∨0 ≤ -d+2*J)
  (m2:0 ≤ -1-3*d+o∨0≤3*d-o)
  (m3:0≤1-T∨0 ≤ -2+T)
  (k9:0≤8*J-4*W∨0 ≤ -8-8*J+4*W)
  (j9:0 ≤ -1-l-T∨0≤l+T)
  (p2:0 ≤ -T∨0 ≤ -1+T)
  (m4:0 ≤ -k-2*T∨0 ≤ -2+k+2*T)
  (E:0 ≤ -4-2*R+J∨0≤2*R-J)
  (k0:0 ≤ -2-k-2*b∨0≤k+2*b)
  (k1:0 ≤ -1+s-2*T∨0 ≤ -s+2*T)
  (g3:0 ≤ -4-2*R-4*e+J∨0≤2*R+4*e-J)
  (m5:0 ≤ -4*s-2*R+J∨0 ≤ -4+4*s+2*R-J)
  (m6:0 ≤ -4-4*s+J-W∨0≤4*s-J+W)
  (m7:0 ≤ -4+2*k+4*d-3*J+W∨0 ≤ -2*k-4*d+3*J-W)
  (m8:0 ≤ -12-12*s+4*d-8*R-2*J∨0≤8+12*s-4*d+8*R+2*J)
  (b1:0 ≤ -s∨0 ≤ -1+s)
  (l0:0≤k-4*s+2*Z∨0 ≤ -4-k+4*s-2*Z)
  (j2:0 ≤ -2-2*s+2*J-W∨0≤2*s-2*J+W)
  (h7:0 ≤ -s-o∨0 ≤ -1+s+o)
  (k2:0 ≤ -s+2*d-o∨0 ≤ -1+s-2*d+o)
  (m9:0 ≤ -s+o-J∨0 ≤ -1+s-o+J)
  (h4:0 ≤ -4+t-g∨0 ≤ -t+g)
  (n0:0 ≤ -1-l-s∨0≤l+s)
  (a2:0 ≤ -H∨0 ≤ -1+H)
  (f7:0 ≤ -m∨0 ≤ -1+m)
  (l1:0 ≤ -2+d-Z∨0≤1-d+Z)
  (i7:0 ≤ -4+2*k-4*d-8*R+2*J∨0 ≤ -2*k+4*d+8*R-2*J)
  (b8:0≤2*R-W∨0 ≤ -4-2*R+W)
  (f5:0 ≤ -s+g∨0 ≤ -1+s-g)
  (j1:0 ≤ -b+g∨0 ≤ -1+b-g)
  (n1:0 ≤ -k∨0 ≤ -2+k)
  (n2:0 ≤ -l-2*d+o∨0 ≤ -2+l+2*d-o)
  (g6:0≤4*R-2*W∨0 ≤ -8-4*R+2*W)
  (k3:0≤2-k∨0 ≤ -4+k)
  (j3:0 ≤ -J∨0 ≤ -1+J)
  (n3:0 ≤ -4*s+R-T∨0 ≤ -4+4*s-R+T)
  (c6:0≤2*T-v∨0 ≤ -8-2*T+v)
  (n4:0 ≤ -1-m-J∨0 ≤ m+J)
  (e8:0 ≤ -8-2*T+v∨0≤2*T-v)
  (l2:0 ≤ -8*d-2*T-7*v∨0 ≤ -8+8*d+2*T+7*v)
  (e5:0 ≤ -8+4*R+2*W∨0 ≤ -4*R-2*W)
  (n5:0≤4-4*d∨0 ≤ -8+4*d)
  (h8:0 ≤ -4*R+6*W∨0 ≤ -8+4*R-6*W)
  (l3:0 ≤ -8+8*l+8*d∨0 ≤ -8*l-8*d)
  (e6:0 ≤ -t∨0 ≤ -1+t)
  (f9:0 ≤ -4-5*t+g∨0≤5*t-g)
  (e9:0 ≤ -3*t-g∨0 ≤ -4+3*t+g)
  (h0:0 ≤ -4+J-W∨0 ≤ -J+W)
  (j4:0 ≤ -3*J-W∨0 ≤ -4+3*J+W)
  (i8:0 ≤ -2-l-o-2*T∨0≤l+o+2*T)
  (k4:0 ≤ -4-2*k-2*R+J∨0≤2*k+2*R-J)
  (f8:0 ≤ -R∨0 ≤ -1+R)
  (c1:0 ≤ -1-R∨0≤R)
  (P:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (l4:0≤4*d-2*o-W∨0 ≤ -2-4*d+2*o+W)
  (j5:0 ≤ -3*d+o∨0 ≤ -1+3*d-o)
  (n6:0 ≤ -5*d+2*o∨0 ≤ -1+5*d-2*o)
  (h9:0≤4*d-4*o-4*R+2*J∨0 ≤ -4-4*d+4*o+4*R-2*J)
  (l5:0 ≤ -8+J+W∨0≤4-J-W)
  (h5:0 ≤ -4-4*d-4*R+2*J∨0≤4*d+4*R-2*J)
  (i2:0≤2*R+v+2*W∨0 ≤ -8-2*R-v-2*W)
  (g4:0 ≤ -a∨0 ≤ -1+a)
  (j6:0 ≤ -W∨0 ≤ -2+W)
  (i5:0 ≤ -4*R∨0 ≤ -4+4*R)
  (k5:0 ≤ -1-o∨0≤o)
  (n7:0 ≤ -2+2*o-W∨0 ≤ -2*o+W)
  (c7:0 ≤ -4+J+W∨0 ≤ -J-W)
  (n8:0 ≤ -8+4*s-4*d-8*R+2*J∨0≤4-4*s+4*d+8*R-2*J)
  (n9:0 ≤ -k+2*d∨0 ≤ -2+k-2*d)
  (o0:0 ≤ -1-d-i∨0≤d+i)
  (h1:0≤J+W∨0 ≤ -4-J-W)
  (i9:0≤1-R∨0 ≤ -2+R)
  (a3:0 ≤ -8+4*W∨0 ≤ -4*W)
  (g8:0 ≤ -2*k+2*W∨0 ≤ -4+2*k-2*W)
  (g7:0 ≤ -8*s+4*W∨0 ≤ -8+8*s-4*W)
  (j7:0 ≤ -1-H+g∨0≤H-g)
  (f0:0≤10+a-i+e-m∨0 ≤ -12-a+i-e+m)
  (o1:0 ≤ -t-e∨0 ≤ -1+t+e)
  (c2:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (k6:0 ≤ -2-2*s+2*d∨0≤2*s-2*d)
  (h2:0 ≤ -8-8*s-6*T-v∨0≤8*s+6*T+v)
  (o2:0 ≤ -1-Z+g∨0≤Z-g)
  (o3:0 ≤ -1-Z+i∨0≤Z-i)
  (o4:0≤4-4*s+4*d-2*J∨0 ≤ -8+4*s-4*d+2*J)
  (o5:0 ≤ -8-8*g+4*W∨0≤8*g-4*W)
  (o6:0 ≤ -8-8*o+4*W∨0≤8*o-4*W)
  (l6:0 ≤ -1-R-g∨0≤R+g)
  (o7:0 ≤ -1-R-e∨0≤R+e)
  (l7:0 ≤ -1+Z-e∨0 ≤ -Z+e)
  (h6:0≤12+a-i+e-m∨0 ≤ -14-a+i-e+m)
  (f2:0 ≤ -2*R+J∨0 ≤ -4+2*R-J)
  (l8:0≤4*d-2*W∨0 ≤ -4-4*d+2*W)
  (U:0≤4-R+T∨0 ≤ -12+R-T∨0 ≤ -R-T+v)
  (i0:0≤14+a-i+e-m∨0 ≤ -16-a+i-e+m)
  (j0:0 ≤ -d+g∨0 ≤ -1+d-g)
  (o8:0 ≤ -d+Z∨0 ≤ -1+d-Z)
  (o9:0≤2*R+J∨0 ≤ -4-2*R-J) :
    0≤8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v:=by
 by_contra! hneg
 have hc:8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v ≤ -1:=by clear * - hneg; omega
 rcases a4 with a4|a4
 ·rcases b5 with b5|b5
  ·linarith only[p,Q,a0,q,d4,b7,y,N,a4,b5]
  ·rcases u with u|u
   ·rcases G with G|G|G
    {rcases g2 with g2|g2;{rcases e3 with e3|e3;{rcases d0 with d0|d0;{rcases b0 with b0|b0|b0|b0|b0;{linarith only[hc,q,b7,y,f,h,a7,F,r,b0,G,u,g2,b5,d0,e3]};{linarith only[p,Q,a0,b7,y,N,b0,a4]};{rcases c with c|c|c;{rcases d2 with d2|d2;{linarith only[hc,A,p,Q,a0,q,b7,y,f,h,N,r,b0,G,d2,u,e3]};{linarith only[p,D,b7,y,b9,L,c,b0,d2,d0]}};{linarith only[hc,A,p,Q,b7,y,f,b9,h,F,r,c,b0,G,u,g2,b5,e3]};{linarith only[hc,A,p,a0,D,d4,b7,y,f,b9,h,r,c,b0,G,u,b5,e3]}};{linarith only[b0,d0]};{linarith only[hc,A,a0,w,b7,y,f,h,F,N,r,b0,G,u,a4,g2,b5,e3]}};{linarith only[hc,A,q,b7,y,f,h,a7,F,r,G,u,g2,b5,d0,e3]}};{linarith only[hc,I,A,q,M,y,f,h,a7,c8,F,r,G,u,g2,e3]}};{rcases f6 with f6|f6;{linarith only[hc,A,a0,q,b7,y,f,h,a7,N,r,G,u,a4,f6]};{rcases b0 with b0|b0|b0|b0|b0;{linarith only[hc,a0,q,M,b7,y,f,h,a7,N,r,b0,G,u,a4,f6]};{linarith only[p,Q,a0,b7,y,N,b0,a4]};{rcases c with c|c|c;{rcases d2 with d2|d2;{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,h,N,r,b0,G,d2,u]};{linarith only[p,D,M,b7,y,b9,L,c,b0,d2,f6]}};{linarith only[hc,A,p,Q,q,M,b7,y,f,b9,h,r,c,b0,G,u]};{linarith only[hc,A,p,M,b7,y,b9,c8,c0,r,c,b0,G,u,g2,b5]}};{linarith only[M,b0,f6]};{linarith only[hc,A,a0,q,w,b7,y,f,h,N,r,b0,G,u,a4]}}}}
    ·rcases d2 with d2|d2
     {rcases c with c|c|c;{rcases n with n|n|n;{linarith only[hc,A,p,Q,a0,q,M,w,b7,y,f,h,N,r,n,d2,u]};{rcases m3 with m3|m3;{rcases m4 with m4|m4;{rcases k1 with k1|k1;{rcases b2 with b2|b2;{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,h,N,r,b2,d2,u,k1]};{rcases m8 with m8|m8;{linarith only[hc,A,p,Q,q,M,b7,y,f,b9,h,F,r,c,u,k1,m8]};{linarith only[p,Q,q,f,c0,r,b2,c,n,G,u,k1,m8]}}};{linarith only[hc,A,a0,D,q,M,b7,y,f,h,N,r,d2,u,m4,k1]}};{linarith only[hc,A,a0,q,M,b7,y,f,h,N,r,c,G,d2,u,m3,m4]}};{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,h,N,r,c,n,G,d2,m3]}};{linarith only[hc,A,p,Q,a0,q,b6,M,b7,y,f,z,h,N,r,n,d2,u]}};{linarith only[hc,A,p,Q,a0,q,M,w,b7,y,f,h,N,r,c,G,d2,u]};{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,b9,N,c5,r,c,G,d2,u]}}
     ·rcases b1 with b1|b1
      {rcases g2 with g2|g2;{rcases E with E|E;{rcases c with c|c|c;{linarith only[hc,A,p,D,q,M,b7,y,f,b9,h,L,r,c,d2,u,g2,E,b1]};{linarith only[hc,A,p,Q,q,M,y,f,b9,h,a7,r,c,u,g2,E,b1]};{linarith only[hc,A,p,Q,d4,y,b9,c8,c0,r,c,u,g2,b5,E,b1]}};{linarith only[hc,A,b7,y,f,h,c8,F,r,d2,u,a4,b5,E,b1]}};{rcases f6 with f6|f6;{linarith only[hc,A,a0,q,b7,y,f,h,a7,N,r,u,a4,f6,b1]};{rcases b0 with b0|b0|b0|b0|b0;{linarith only[hc,a0,q,M,b7,y,f,h,p1,N,r,b0,u,a4,f6,b1]};{linarith only[p,Q,w,b7,y,b0,f6]};{rcases c with c|c|c;{linarith only[p,D,M,b7,y,b9,L,c,b0,d2,f6]};{linarith only[hc,A,p,D,q,M,y,f,b9,h,L,r,c,b0,d2,u,a4,b1]};{linarith only[hc,A,p,M,b7,y,b9,c8,c0,r,c,b0,u,g2,b5,b1]}};{linarith only[M,b0,f6]};{linarith only[b0,d2,a4]}}}}
      ·rcases b2 with b2|b2
       ·linarith only[b2,b1]
       ·rcases a6 with a6|a6
        ·rcases d3 with d3|d3
         {rcases E with E|E;{rcases n with n|n|n;{linarith only[n,b1]};{rcases c with c|c|c;{rcases b3 with b3|b3;{linarith only[hc,p,a0,q,b7,y,f,b9,h,N,r,c,G,u,a4,d3,b3,b1]};{rcases e3 with e3|e3;{rcases K with K|K|K;{linarith only[p,k7,K,e3,b3]};{linarith only[hc,p,w,b7,y,f,b9,h,r,c,K.2,G,u,d3,e3,b3]};{rcases i7 with i7|i7;{linarith only[hc,p,Q,q,b9,c0,r,b2,c,n,u,d3,e3,b3,b1,i7]};{linarith only[D,b7,y,f,h,F,L,K.2,n,d2,e3,b3,b1,i7]}}};{linarith only[hc,I,p,a0,q,M,f,b9,h,N,r,c,G,u,a4,d3,e3]}}};{linarith only[hc,I,p,a0,q,M,y,f,b9,h,a7,N,r,c,G,u,a4,d3]};{linarith only[hc,p,d1,d4,y,b9,a7,c8,c0,r,b2,c,a6,G,u,d3,E,b1]}};{linarith only[hc,q,b6,M,y,f,z,h,a7,r,n,u,d3,b1]}};{linarith only[hc,I,D,q,d4,M,f,h,F,c5,r,a6,u,d3,E,b1]}}
         {rcases f4 with f4|f4;{linarith only[hc,p,Q,a0,d4,d5,y,h,a7,N,e0,r,u,a4,b5,f4,d3,b1]};{rcases b0 with b0|b0|b0|b0|b0;{linarith only[b0,d3]};{linarith only[p,Q,a0,b7,y,N,b0,a4]};{rcases k8 with k8|k8;{linarith only[p,Q,b7,y,b0,k8]};{rcases c with c|c|c;{linarith only[hc,A,p,D,q,M,f,b9,h,L,r,c,G,d2,u,d3,k8]};{rcases j with j|j|j;{linarith only[j,d3]};{linarith only[p,Q,f,c,j,G,b1]};{linarith only[hc,A,p,Q,q,M,f,h,a7,r,c,j,G,u,k8]}};{rcases j with j|j|j;{linarith only[j,d3]};{linarith only[hc,A,p,D,d1,d4,M,f,b9,L,r,c,a6,j,G,d2,u,f4,d3]};{linarith only[hc,A,p,D,d1,d4,M,f,b9,h,L,r,c,a6,j,G,d2,u,f4]}}}};{rcases f6 with f6|f6;{rcases n with n|n|n;{linarith only[n,b1]};{rcases a1 with a1|a1;{rcases c with c|c|c;{linarith only[hc,A,p,a0,q,d5,f,b9,h,N,r,c,G,u,a4,d3,f6]};{linarith only[hc,A,p,q,d5,y,f,h,r,c,a1,n,G,u,d3,f6]};{linarith only[hc,A,p,d5,y,f,b9,r,b2,c,a6,a1,G,u,b5,d3,f6]}};{linarith only[hc,A,b6,d5,y,f,r,b2,a6,a1,n,u,b5,d3,f6]}};{linarith only[hc,A,p,Q,q,b6,d5,y,f,z,h,a7,r,n,u,f6]}};{linarith only[M,b0,f6]}};{linarith only[b0,d2,a4]}}}
        {rcases g1 with g1|g1;{linarith only[p,Q,d5,b7,y,g1]};{rcases B with B|B;{rcases j with j|j|j;{linarith only[hc,q,b6,M,y,f,a7,N,c5,r,b2,a6,j,B,u,a4,b5,b1]};{rcases b0 with b0|b0|b0|b0|b0;{linarith only[hc,b6,M,y,f,a7,r,b2,a6,j,b0,B,u,b5,b1]};{linarith only[a0,w,N,b0,a4,g1]};{rcases c with c|c|c;{linarith only[hc,A,p,D,b6,M,f,b9,L,r,b2,c,a6,j,b0,B,d2,u,b5,b1]};{linarith only[hc,A,p,D,b6,M,f,b9,L,r,b2,c,a6,j,b0,B,d2,u,b5,b1]};{linarith only[hc,A,p,D,b6,d4,M,f,b9,L,r,b2,c,a6,j,b0,d2,u,b5,b1]}};{linarith only[hc,A,b6,M,f,a7,r,b2,a6,j,b0,B,u,b5,b1]};{linarith only[b0,d2,a4]}};{linarith only[hc,A,p,Q,b6,M,f,a7,r,b2,a6,j,B,u,b5,b1]}};{rcases j with j|j|j;{linarith only[hc,p,a0,M,y,f,a7,k7,N,r,b2,a6,j,B,u,a4,b1]};{rcases b0 with b0|b0|b0|b0|b0;{linarith only[hc,p,a0,M,b7,y,f,a7,N,r,b2,a6,b0,B,u,a4,b1]};{linarith only[a0,w,N,b0,a4,g1]};{rcases c with c|c|c;{linarith only[hc,A,p,D,b6,M,f,b9,L,r,b2,c,a6,j,b0,B,d2,u,b1]};{linarith only[hc,A,p,D,q,M,f,b9,h,L,r,c,j,b0,G,d2,u,b1]};{linarith only[hc,A,p,D,b6,d4,M,f,b9,L,r,b2,c,a6,j,b0,d2,u,b5,b1]}};{linarith only[hc,A,p,a0,b6,M,f,a7,N,r,b2,a6,j,b0,B,u,a4,b1]};{linarith only[b0,d2,a4]}};{linarith only[hc,A,p,Q,a0,M,b7,f,a7,N,r,b2,a6,j,B,u,a4,b1]}}}}
    ·linarith only[hc,A,p,Q,q,M,b7,y,f,z,h,a7,r,G,u]
   ·rcases a9 with a9|a9
    {rcases b1 with b1|b1;{linarith only[hc,A,a0,q,M,b7,y,f,z,h,a7,N,u,a4,a9,b1]};{rcases b2 with b2|b2;{linarith only[b2,b1]};{rcases G with G|G|G;{linarith only[G,b1]};{rcases c with c|c|c;{linarith only[hc,A,p,q,M,b7,y,f,z,b9,h,c,G,u,a9,b1]};{rcases a1 with a1|a1;{linarith only[hc,A,p,a0,q,M,y,f,z,h,N,c,a1,G,u,a4,a9]};{rcases B with B|B;{linarith only[hc,A,a0,q,M,e1,y,f,z,N,c5,r,b2,a1,B,u,a4,a9]};{linarith only[hc,A,p,a0,q,M,y,f,z,h,N,d8,r,c,a1,G,B,u,a4,a9]}}};{linarith only[hc,A,p,M,y,f,z,b9,x,a7,N,c5,b2,c,u,a4,b5,a9,b1]}};{rcases a1 with a1|a1;{linarith only[hc,A,a0,q,M,b7,f,z,h,N,r,a1,G,u,a4,a9]};{rcases B with B|B;{linarith only[hc,A,a0,q,M,e1,y,f,z,N,c5,r,b2,a1,B,u,a4,a9]};{linarith only[hc,A,p,a0,q,M,y,f,z,h,N,c5,r,a1,G,B,u,a4,a9]}}}}}}
    ·rcases b1 with b1|b1
     {rcases b0 with b0|b0|b0|b0|b0;{linarith only[hc,a0,q,w,b7,y,f,z,h,a7,N,b0,u,a4,a9,b1]};{linarith only[p,Q,a0,b7,y,N,b0,a4]};{rcases c with c|c|c;{linarith only[hc,A,p,Q,q,M,b7,y,f,z,b9,h,c,b0,u,b1]};{linarith only[hc,A,p,Q,q,M,b7,y,f,b9,x,h,c,b0,u,b1]};{linarith only[hc,A,p,Q,M,b7,y,f,z,b9,x,h,c,b0,u,b5,b1]}};{linarith only[hc,A,a0,q,M,y,f,z,h,a7,N,b0,u,a4,a9,b1]};{rcases O with O|O|O;{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,z,h,N,b0,O,a4,b1]};{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,h,N,b0,O,u,a4,b1]};{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,z,h,N,O,u,a4,b1]}}}
     ·rcases b2 with b2|b2
      ·linarith only[b2,b1]
      ·rcases g1 with g1|g1
       ·linarith only[p,Q,d5,b7,y,g1]
       ·rcases f4 with f4|f4
        ·linarith only[hc,p,Q,a0,d4,z,N,e0,c5,b2,u,a4,g1,b5,f4,b1]
        ·rcases f7 with f7|f7
         ·rcases K with K|K|K
          ·linarith only[p,K,a9]
          ·rcases e7 with e7|e7
           ·rcases b8 with b8|b8
            ·rcases n with n|n|n
             ·linarith only[n,b1]
             {rcases d3 with d3|d3;{linarith only[hc,M,b7,y,f,z,h,a7,K.2,n,u,a9,d3]};{rcases f3 with f3|f3;{rcases b0 with b0|b0|b0|b0|b0;{linarith only[b0,d3]};{linarith only[a0,w,N,b0,a4,g1]};{rcases c with c|c|c;{rcases g5 with g5|g5;{linarith only[hc,A,p,D,M,f,b9,h,L,c,K.2,b0,n,f3,u,g5,a9]};{linarith only[hc,A,p,Q,a0,M,b7,y,f,z,h,N,K.2,n,u,g5]}};{linarith only[p,Q,f,b9,c,n,b1,f7]};{linarith only[hc,A,p,Q,d1,M,y,f,z,b9,h,c,n,u,e7]}};{rcases c with c|c|c;{linarith only[hc,A,p,a0,M,f,b9,h,N,c,K.2,b0,n,f3,u,a9,b8]};{linarith only[hc,A,p,a0,M,f,b9,x,h,N,c,K.2,b0,n,u,a4,a9,f7]};{linarith only[hc,A,p,d1,M,f,z,b9,h,c,b0,n,u,a9,e7,f7]}};{linarith only[f,b0,n,b1]}};{linarith only[hc,A,p,Q,a0,M,f,z,h,N,r,K.2,n,f3,a4,b8]}}}
             {rcases n3 with n3|n3;{linarith only[hc,A,p,Q,w,b7,y,f,z,h,K.2,u,g1,b1,n3]};{rcases d3 with d3|d3;{linarith only[hc,p,Q,a0,b6,M,f,z,h,N,K.2,n,u,a4,d3,b8]};{rcases d7 with d7|d7;{rcases b0 with b0|b0|b0|b0|b0;{linarith only[b0,d3]};{linarith only[a0,w,N,b0,a4,g1]};{linarith only[M,b0,d7]};{linarith only[a0,M,N,b0,a4,d7]};{linarith only[p,Q,a0,b6,M,z,N,b0,n,a4,d7,n3]}};{rcases c with c|c|c;{rcases g5 with g5|g5;{linarith only[hc,A,p,D,b6,f,b9,x,h,L,c,K.2,n,u,g1,g5,d7,a9]};{linarith only[hc,A,p,Q,a0,b6,f,z,x,h,N,c,K.2,n,u,g1,g5,d7]}};{linarith only[hc,A,p,Q,b6,f,z,b9,x,h,c,K.2,n,u,g1,d7,f7]};{linarith only[hc,A,p,Q,d1,b6,f,z,b9,x,h,c,n,u,d7,e7,f7]}}}}}
            {rcases c with c|c|c;{rcases n with n|n|n;{linarith only[n,b1]};{linarith only[hc,A,p,D,M,f,b9,x,h,L,c,K.2,n,u,a4,a9,b8]};{linarith only[hc,A,D,b6,M,f,x,h,a7,L,c,K.2,n,u,a4,a9,f7,b8]}};{linarith only[p,Q,b9,c,a4,f7,b8]};{linarith only[hc,A,p,D,d1,d4,M,f,b9,x,h,L,e0,c,u,a9,e7,f7,b8]}}
           ·linarith only[K.2,f4,e7]
          ·rcases f3 with f3|f3
           ·rcases j9 with j9|j9
            {rcases e7 with e7|e7;{rcases n with n|n|n;{linarith only[n,b1]};{rcases c with c|c|c;{rcases e6 with e6|e6;{rcases b8 with b8|b8;{rcases k0 with k0|k0;{rcases m0 with m0|m0;{rcases g5 with g5|g5;{rcases i7 with i7|i7;{linarith only[p0,p,Q,q,b9,c0,b2,c,k0,b1,i7,e6]};{linarith only[D,b7,y,f,h,F,L,K.2,n,g5,a9,b1,i7]}};{linarith only[hc,p,Q,a0,q,M,b7,y,f,h,N,n,f3,u,g5,m0,k0]}};{linarith only[hc,p,Q,q,M,b7,y,f,z,b9,h,c,n,u,m0,k0]}};{rcases d0 with d0|d0;{rcases b0 with b0|b0|b0|b0|b0;{linarith only[b0,d0,k0]};{linarith only[w,b0,g1,d0]};{rcases g5 with g5|g5;{linarith only[p,D,b9,L,c,b0,g5,d0,a9]};{linarith only[hc,A,p,Q,a0,q,M,b7,y,f,z,h,N,n,u,g5]}};{linarith only[b0,d0]};{linarith only[f,b0,n,b1]}};{linarith only[hc,A,p,a0,q,M,f,b9,x,h,N,c,n,u,d0,a9,b8]}}};{linarith only[hc,A,p,D,q,M,f,b9,x,h,a7,L,c,n,u,a9,f7,b8]}};{linarith only[hc,A,p,Q,q,M,b7,y,z,b9,h,c,n,u,b1,e6]}};{linarith only[p,Q,f,b9,c,n,b1,f7]};{linarith only[hc,A,p,Q,M,y,f,z,b9,h,c,K.2,n,u,e7]}};{linarith only[hc,A,p,Q,q,M,f,z,h,a7,K.1,n,f3,u,b1,f7]}};{linarith only[hc,A,p,Q,q,M,f,z,a7,b2,f3,u,e7,j9,b1,f7]}}
            {rcases E with E|E;{rcases n with n|n|n;{linarith only[n,b1]};{linarith only[hc,A,p,Q,D,q,y,h,a7,c0,N,e0,n,u,a4,g1,j9,E,f7]};{linarith only[hc,A,p,Q,M,z,h,a7,c0,K.1,n,f3,u,b5,f4,j9,E,f7]}};{rcases h0 with h0|h0;{linarith only[hc,A,p,Q,a0,q,b7,y,h,c0,N,e0,f3,u,a4,g1,j9,E,h0]};{rcases a6 with a6|a6;{rcases d0 with d0|d0;{linarith only[hc,p,Q,D,d4,f,z,h,F,L,e0,u,g1,f4,d0,h0]};{linarith only[hc,A,D,q,M,f,F,L,b2,a6,f3,u,a4,d0,a9,E,h0]}};{linarith only[p,Q,b2,a6,K.1,b1,f7]}}}}
           {rcases n with n|n|n;{linarith only[n,b1]};{linarith only[hc,A,p,Q,a0,q,M,f,z,h,a7,N,n,f3,u,a4,f7]};{rcases c with c|c|c;{linarith only[hc,A,p,Q,q,M,f,z,x,h,c,K.1,n,f3,u,b1]};{linarith only[p,Q,x,c,K.1,n,b1,f7]};{linarith only[hc,A,p,Q,M,f,z,x,h,c,K.1,n,f3,u,f4,b1,f7]}}}
         ·rcases d0 with d0|d0
          ·linarith only[p,Q,y,d0,f7]
          ·rcases j with j|j|j
           {rcases f3 with f3|f3;{rcases n with n|n|n;{linarith only[n,b1]};{linarith only[hc,q,M,y,f,z,h,a7,j,n,u,d0,a9]};{linarith only[hc,q,b6,M,y,f,z,h,a7,j,n,f3,u,d0,a9]}};{rcases n with n|n|n;{linarith only[n,b1]};{linarith only[hc,p,Q,a0,q,M,y,f,z,h,a7,N,r,j,n,f3,a4]};{rcases c with c|c|c;{linarith only[hc,a0,q,b6,M,f,x,h,N,c,j,n,f3,u,a4,d0,a9]};{rcases a8 with a8|a8;{linarith only[hc,Q,q,b6,M,f,z,x,h,c,j,a8,n,f3,u,a9]};{rcases B with B|B;{rcases a5 with a5|a5;{linarith only[a8,a5]};{linarith only[hc,Q,a0,q,f,z,x,h,a7,N,c5,r,c,j,n,B,a5,u,a4]}};{linarith only[hc,p,Q,a0,q,M,y,f,z,h,N,r,j,a8,n,B,f3,a4]}}};{linarith only[hc,a0,d4,M,y,f,x,N,c5,r,b2,c,j,f3,a4,f4,d0,a9]}}}}
           ·linarith only[j,f7]
           {rcases i1 with i1|i1;{rcases G with G|G|G;{linarith only[G,b1]};{linarith only[hc,A,p,Q,a0,q,M,f,x,h,a7,N,i1,j,G,u,a4,d0]};{linarith only[hc,A,p,Q,a0,q,M,f,x,h,a7,N,i1,j,G,u,a4,d0]}};{rcases n with n|n|n;{linarith only[n,b1]};{linarith only[hc,A,p,Q,q,M,f,x,h,a7,i1,j,n,u,d0]};{rcases B with B|B;{rcases O with O|O|O;{linarith only[hc,A,p,Q,b6,M,f,x,h,i1,j,n,B,O,f4]};{linarith only[hc,A,p,Q,q,b6,M,f,b9,h,a7,i1,j,n,O,u,b1]};{rcases V with V|V;{linarith only[hc,A,p,Q,a0,q,b6,M,f,x,h,N,i1,V,j,n,B,O,u,a4]};{rcases P with P|P;{linarith only[hc,A,p,a0,D,q,M,f,x,h,i1,V.2,j,n,B,O,u,P]};{linarith only[hc,A,p,Q,a0,q,M,e1,f,x,h,a7,N,r,i1,j,n,B,a4,P]}}}};{linarith only[hc,A,p,Q,a0,q,b6,M,f,x,h,N,i1,j,n,B,u,a4]}}}}
 ·rcases u with u|u
  ·rcases g3 with g3|g3
   ·rcases m2 with m2|m2
    ·linarith only[hc,I,A,p,D,q,M,w,b7,y,a7,c0,c9,r,u,m2,g3]
    ·rcases d9 with d9|d9
     ·linarith only[hc,A,p,w,b7,y,a7,c8,e4,c0,r,u,d9,m2,g3]
     ·rcases G with G|G|G
      {rcases m9 with m9|m9;{rcases l4 with l4|l4;{rcases a2 with a2|a2;{linarith only[hc,I,A,S,w,y,f,h,a7,L,r,G,u,a4,a2,l4]};{linarith only[hc,A,D,M,b7,y,f,h,a7,N,r,G,u,a2,l4]}};{rcases h9 with h9|h9;{rcases b8 with b8|b8;{linarith only[j8,a4,m9,b8,l4,h9]};{linarith only[hc,I,A,D,M,w,y,a7,c0,L,r,G,u,b8,h9]}};{linarith only[hc,I,A,q,M,w,b7,y,f,h,F,r,G,u,h9]}}};{linarith only[hc,A,D,q,d5,w,b7,y,a7,c0,L,r,G,u,a4,m9]}}
      {rcases c with c|c|c;{rcases k2 with k2|k2;{rcases c1 with c1|c1;{linarith only[hc,A,p,D,d1,M,b7,y,f,b9,h,L,r,c,u,a4,k2,c1]};{linarith only[hc,A,d1,S,w,b7,y,f,h,r,c,G,u,k2,c1]}};{rcases h5 with h5|h5;{rcases c1 with c1|c1;{linarith only[hc,A,p,D,q,M,b7,y,f,b9,c0,L,r,c,G,u,a4,c1,h5]};{linarith only[hc,A,D,q,S,w,b7,y,f,c0,L,r,c,G,u,a4,c1,h5]}};{rcases b1 with b1|b1;{linarith only[hc,I,A,M,w,b7,y,f,h,F,r,u,b1,k2,h5]};{linarith only[hc,A,D,M,w,f,h,F,L,r,c,G,u,a4,b1,k2,h5]}}}};{rcases n5 with n5|n5;{linarith only[hc,I,A,p,q,w,y,f,b9,a7,c0,r,c,G,u,g3,n5]};{rcases d6 with d6|d6;{rcases a1 with a1|a1;{linarith only[hc,I,A,p,D,q,M,f,b9,h,L,r,c,a1,G,u,a4,d6]};{linarith only[hc,I,A,p,D,b6,M,y,a7,c8,c0,N,e0,r,c,a1,G,u,d6,g3,n5]}};{rcases h9 with h9|h9;{rcases g0 with g0|g0|g0;{linarith only[hc,I,p,w,y,f,b9,a7,c0,r,c,g0,G,u,h9]};{linarith only[hc,I,A,p,D,w,y,f,b9,c0,L,r,c,g0,G,u,d6,h9]};{linarith only[hc,A,p,D,S,w,f,b9,a7,c0,L,r,c,g0,G,u,d6,h9]}};{rcases n with n|n|n;{linarith only[hc,I,A,q,M,w,b7,y,f,h,F,r,n,u,h9]};{linarith only[hc,A,p,D,q,M,b7,y,f,h,F,L,r,c,n,G,u,d6,h9]};{linarith only[hc,I,A,D,q,b6,w,y,j8,f,h,a7,L,r,n,u,d6]}}}}};{linarith only[hc,I,A,p,b7,y,f,b9,a7,c8,e4,c0,r,c,G,u,d9,g3]}}
      ·linarith only[hc,I,A,D,d1,M,y,j8,f,h,a7,L,r,G,u,a4]
   ·rcases d0 with d0|d0
    ·linarith only[D,d5,w,b7,y,L,a4,d0]
    ·rcases a9 with a9|a9
     {rcases E with E|E;{rcases K with K|K|K;{linarith only[K,E,g3]};{rcases n with n|n|n;{rcases c with c|c|c;{linarith only[hc,A,S,w,b7,y,f,b9,h,r,c,K.2,n,u,a9,E,g3]};{linarith only[hc,A,S,w,b7,y,f,b9,h,r,c,K.2,n,u,a9,E,g3]};{linarith only[hc,A,w,b7,y,b9,a7,c8,c0,r,c,K.2,n,u,a9,E,g3]}};{rcases c with c|c|c;{rcases b1 with b1|b1;{linarith only[hc,A,w,b7,y,f,b9,h,a7,r,c,K.2,u,a9,E,g3,b1]};{linarith only[hc,A,D,M,f,b9,h,L,r,c,K.2,n,u,a4,a9,E,g3,b1]}};{linarith only[hc,A,M,w,y,f,b9,h,a7,r,c,K.2,n,u,a9,E,g3]};{linarith only[hc,A,w,y,b9,p1,c8,e4,c0,r,c,K.2,u,a9,E,g3]}};{linarith only[hc,I,A,D,b6,M,y,j8,f,h,a7,L,r,K.2,n,u,a4]}};{rcases j5 with j5|j5;{rcases l0 with l0|l0;{rcases c with c|c|c;{linarith only[hc,A,q,M,w,b7,y,b9,c0,r,c,u,a9,E,g3,l0,j5]};{linarith only[hc,A,q,w,y,b9,a7,c0,r,c,u,a9,E,g3,l0,j5]};{linarith only[hc,A,q,w,b7,y,b9,a7,c8,e4,c0,r,c,u,a9,E,g3]}};{linarith only[hc,A,D,q,d5,y,a7,c0,L,c9,r,u,a4,a9,E,l0,j5]}};{rcases n with n|n|n;{linarith only[hc,I,A,Q,M,w,b7,y,f,h,F,r,K.2,n,u,g3,j5]};{rcases b8 with b8|b8;{linarith only[hc,I,A,Q,w,f,h,F,r,K.2,n,u,a4,d0,g3,b8,j5]};{linarith only[hc,I,A,D,q,M,y,f,h,a7,L,r,n,u,a4,b8]}};{linarith only[hc,I,A,D,q,M,y,j8,f,h,a7,L,r,K.1,n,u,a4]}}}};{rcases b8 with b8|b8;{linarith only[hc,A,q,j8,f,h,F,N,d8,c5,r,u,a4,d0,a9,E,b8]};{linarith only[hc,A,D,q,y,f,h,a7,c8,F,L,c5,r,u,a9,E,b8]}}}
     {rcases n with n|n|n;{linarith only[hc,A,D,q,w,y,f,h,a7,L,r,n,u,a4,d0,a9]};{linarith only[hc,A,D,q,w,y,f,h,a7,L,r,n,u,a4,d0,a9]};{linarith only[hc,A,D,q,b6,w,y,f,h,a7,L,r,n,u,a4,d0,a9]}}
  ·rcases E with E|E
   ·rcases f5 with f5|f5
    {rcases b1 with b1|b1;{rcases h5 with h5|h5;{rcases g0 with g0|g0|g0;{linarith only[hc,I,q,d5,w,b7,y,z,a7,c0,g0,u,b1,h5]};{linarith only[hc,A,D,q,w,b7,y,z,a7,c0,L,g0,u,a4,b1,h5]};{linarith only[hc,A,D,q,d5,w,b7,z,a7,c0,L,g0,u,a4,b1,h5]}};{rcases O with O|O|O;{linarith only[hc,A,w,b7,y,f,z,h,F,O,b1,h5]};{linarith only[hc,I,A,M,w,b7,y,f,h,a7,F,O,u,b1,h5]};{linarith only[hc,A,D,q,d5,w,b7,y,f,z,h,L,O,u,a4,b1]}}};{rcases b2 with b2|b2;{linarith only[b2,b1]};{rcases a1 with a1|a1;{rcases n with n|n|n;{linarith only[n,b1]};{rcases c with c|c|c;{linarith only[hc,A,p,D,q,M,f,z,b9,x,h,L,c,n,u,a4,b1]};{linarith only[hc,A,p,D,q,M,y,f,z,b9,h,L,c,a1,n,u,a4,b1]};{linarith only[hc,A,p,D,d1,w,y,b9,x,c8,c0,L,b2,c,a1,n,u,a4,E,b1]}};{rcases c with c|c|c;{linarith only[hc,A,D,q,S,w,f,x,h,a7,L,c,a1,n,u,a4,b1,f5]};{rcases j with j|j|j;{linarith only[hc,I,q,S,w,f,z,h,a7,a1,j,n,u,b1,f5]};{linarith only[hc,A,p,D,q,S,w,f,x,h,L,c,a1,j,n,u,a4,b1,f5]};{linarith only[hc,A,p,D,q,S,w,f,x,h,L,c,a1,j,n,u,a4,b1,f5]}};{linarith only[hc,A,D,S,w,y,z,x,e4,c0,L,c,a1,n,u,a4,E,b1,f5]}}};{linarith only[hc,A,D,q,d5,w,y,z,f1,c0,L,a1,u,a4,E,b1,f5]}}}}
    ·rcases b2 with b2|b2
     ·linarith only[b6,b2,f5]
     ·rcases n with n|n|n
      ·linarith only[b6,n,f5]
      {rcases O with O|O|O;{rcases a1 with a1|a1;{rcases c with c|c|c;{linarith only[hc,A,p,D,q,b6,M,f,z,b9,h,L,c,n,O,u,a4,f5]};{linarith only[hc,A,p,D,q,b6,M,y,f,z,b9,h,L,c,a1,n,u,a4,f5]};{linarith only[hc,A,p,D,d1,b6,M,w,y,b9,x,c0,L,b2,c,a1,n,O,a4,E,f5]}};{linarith only[hc,A,p,Q,D,q,b6,w,y,z,a7,c0,L,b2,a1,n,O,a4,E]}};{linarith only[hc,I,A,D,q,M,y,f,h,a7,k7,L,n,O,u,a4]};{linarith only[hc,A,a0,D,q,M,w,y,f,z,h,a7,n,O,u]}}
      ·rcases c with c|c|c
       ·linarith only[hc,A,p,D,q,b6,S,w,f,b9,x,h,L,c,n,u,a4,f5]
       ·rcases O with O|O|O
        {rcases j with j|j|j;{rcases a1 with a1|a1;{rcases G with G|G|G;{linarith only[b6,G,f5]};{rcases a8 with a8|a8;{rcases c1 with c1|c1;{linarith only[hc,p,D,q,b6,M,y,f,z,h,L,c,a1,j,G,O,a4,f5,c1]};{linarith only[hc,I,q,b6,w,y,f,z,h,c,j,a8,G,O,f5,c1]}};{linarith only[hc,I,p,q,S,w,y,f,z,h,c,a1,j,a8,G,O]}};{linarith only[hc,p,D,q,b6,S,w,f,z,x,h,L,c,a1,j,G,O,a4,f5]}};{linarith only[hc,I,D,q,b6,S,w,y,f,z,h,a7,c0,e0,a1,j,O,E]}};{linarith only[hc,A,p,D,q,b6,S,w,f,x,h,a7,L,c,j,n,O,a4,f5]};{rcases B with B|B;{linarith only[hc,A,p,D,w,x,a7,c8,c0,L,c,j,n,B,O,a4,E,f5]};{linarith only[hc,A,p,Q,D,q,S,w,f,x,h,a7,L,c,j,n,B,O,a4]}}}
        ·linarith only[hc,A,p,D,q,b6,w,y,j8,f,b9,h,a7,L,c,n,O,u,a4]
        ·rcases j with j|j|j
         ·rcases a5 with a5|a5
          ·linarith only[hc,I,Q,q,b6,M,y,f,x,h,c,j,n,a5,O,u]
          ·rcases a8 with a8|a8
           ·linarith only[hc,I,Q,q,b6,y,f,x,h,c,j,a8,n,a5,O,u]
           ·rcases h8 with h8|h8
            ·rcases d2 with d2|d2
             ·linarith only[hc,I,q,b6,S,w,f,z,h,r,j,n,d2,h8]
             ·rcases a3 with a3|a3
              ·rcases G with G|G|G
               ·linarith only[b6,G,f5]
               {rcases P with P|P;{rcases g7 with g7|g7;{linarith only[hc,I,D,q,S,w,f,z,h,L,j,O,d2,u,g7]};{rcases a2 with a2|a2;{linarith only[hc,I,Q,q,S,w,f,x,h,L,c,j,G,O,u,a2,P,a3]};{rcases e9 with e9|e9;{rcases i9 with i9|i9;{rcases a1 with a1|a1;{rcases g6 with g6|g6;{linarith only[hc,D,q,d5,y,f,z,h,N,r,c,j,a8,G,a5,a2,g6,i9]};{linarith only[hc,I,p,D,q,w,f,x,h,L,r,c,a1,j,G,O,g6,g7]}};{linarith only[hc,I,Q,q,b6,M,y,z,c0,b2,a1,j,O,u,E,e9,P]}};{linarith only[hc,I,Q,D,q,w,f,x,h,L,r,c,j,G,d2,P,i9,g7]}};{linarith only[hc,I,Q,q,M,z,h,c,j,n,G,O,u,e9,P]}}}};{rcases B with B|B;{linarith only[hc,I,S,w,y,x,a7,c0,r,c,j,n,B,a5,u,E]};{rcases a1 with a1|a1;{rcases c6 with c6|c6;{linarith only[hc,I,p,q,S,y,f,h,r,a1,j,n,B,a5,c6,P]};{linarith only[hc,I,p,q,S,w,f,z,h,r,c,a1,j,n,G,B,c6]}};{linarith only[hc,I,p,S,y,x,c0,r,b2,c,a1,j,G,B,a5,E,P]}}}}
               {rcases g7 with g7|g7;{linarith only[hc,I,D,q,S,w,f,z,h,L,j,a8,a5,O,u,g7]};{rcases a2 with a2|a2;{rcases P with P|P;{linarith only[hc,I,Q,q,S,w,f,x,h,L,c,j,G,O,u,a2,P,a3]};{rcases B with B|B;{linarith only[hc,I,M,w,y,z,a7,c0,r,j,n,B,u,E]};{rcases c6 with c6|c6;{rcases a1 with a1|a1;{linarith only[hc,I,p,q,S,d5,f,h,r,a1,j,G,a5,c6,P]};{linarith only[hc,I,S,d5,y,z,c0,c9,r,a1,j,B,a5,E,a2,P]}};{rcases a1 with a1|a1;{linarith only[hc,q,S,w,y,f,z,x,h,r,c,a1,j,G,a5,c6]};{linarith only[hc,I,q,S,d5,y,x,h,c0,L,e0,r,c,a1,j,B,a5,d2,E,a2,c6]}}}}};{rcases P with P|P;{rcases h4 with h4|h4;{linarith only[hc,I,Q,q,b6,z,x,h,c,j,G,a5,O,u,h4,P]};{rcases e6 with e6|e6;{rcases i9 with i9|i9;{rcases g6 with g6|g6;{linarith only[hc,D,q,f,z,h,N,r,j,a8,G,a5,u,a2,g6,i9]};{rcases a1 with a1|a1;{linarith only[hc,I,p,D,q,w,f,x,h,L,r,c,a1,j,G,O,g6,g7]};{linarith only[hc,I,Q,q,b6,M,y,z,c0,b2,a1,j,O,u,E,e6,P]}}};{linarith only[hc,I,Q,D,S,w,f,x,h,L,r,c,j,G,d2,P,i9,g7]}};{linarith only[hc,I,Q,q,z,x,h,c,j,n,a5,O,u,h4,e6,P]}}};{rcases B with B|B;{linarith only[hc,I,S,w,y,x,a7,c0,r,c,j,n,B,a5,u,E]};{rcases a1 with a1|a1;{rcases c6 with c6|c6;{linarith only[hc,I,p,q,S,d5,f,h,r,a1,j,G,a5,c6,P]};{linarith only[hc,p,D,q,S,w,f,z,x,h,r,c,a1,j,G,a2,c6]}};{linarith only[hc,I,D,S,d5,y,x,c0,c9,r,c,a1,j,B,a5,E,P]}}}}}}
              ·rcases j2 with j2|j2
               ·rcases B with B|B
                ·linarith only[hc,Q,a0,z,x,c0,N,c,j,a8,n,B,a5,O,u,E,j2,f5,a3]
                ·rcases b3 with b3|b3
                 ·rcases l5 with l5|l5
                  ·rcases b4 with b4|b4
                   ·rcases l3 with l3|l3
                    {rcases P with P|P;{rcases a9 with a9|a9;{rcases c1 with c1|c1;{linarith only[hc,p,z,x,h,c,j,n,B,O,b4,u,a9,b3,c1,P]};{rcases G with G|G|G;{linarith only[b6,G,f5]};{linarith only[hc,a0,y,f,z,h,c0,N,r,c,j,G,B,b4,a9,b3,l3,c1,P,l5,a3]};{linarith only[hc,a0,f,z,h,c0,N,r,j,G,u,a9,b3,l3,c1,l5,a3]}}};{linarith only[hc,Q,D,x,h,L,c,j,n,B,O,b4,u,a9,b3,h8,P,a3]}};{linarith only[hc,a0,D,d5,z,x,h,N,r,c,j,n,B,a5,b4,P,a3]}}
                    {rcases P with P|P;{rcases h3 with h3|h3;{rcases k4 with k4|k4;{rcases a9 with a9|a9;{rcases l2 with l2|l2;{linarith only[hc,p,a0,z,c0,N,r,j,a8,n,B,O,h3,a9,b3,l2,k4,a3]};{rcases h2 with h2|h2;{linarith only[hc,p,a0,q,f,z,x,h,N,c,j,B,u,h3,a9,b3,a3,h2]};{rcases c6 with c6|c6;{rcases m5 with m5|m5;{rcases e6 with e6|e6;{rcases m7 with m7|m7;{rcases a1 with a1|a1;{linarith only[hc,I,p,a0,b6,f,z,h,F,N,r,a1,j,a8,n,u,b3,m5,m7,a3]};{linarith only[d1,b6,d5,y,c0,b2,a1,a8,a5,O,a9,c6,l2,h8,e6,k4,a3,h2]}};{rcases m6 with m6|m6;{rcases n8 with n8|n8;{rcases a1 with a1|a1;{linarith only[hc,p,y,c0,r,b2,a1,j,a8,n,B,h3,a9,b3,c6,e6,n8]};{linarith only[b6,y,c0,b2,a1,O,a9,m6,c6,h8,e6,k4,a3,h2]}};{linarith only[hc,a0,b6,f,z,h,F,N,j,n,O,u,a9,b3,h8,n8,a3]}};{linarith only[a0,q,b6,z,c0,N,b2,n,O,a9,m6,m7,h8,e6,a3]}}};{linarith only[hc,p,a0,q,b6,z,x,h,N,c,j,n,B,u,a9,b3,e6,a3]}};{linarith only[hc,I,d1,b6,f,z,h,F,r,j,n,b3,m5,c6,l2]}};{linarith only[hc,p,a0,q,b6,f,z,x,h,N,c,j,n,B,a9,b3,c6,a3]}}}};{linarith only[hc,Q,D,f,x,h,L,c,j,n,B,O,u,h3,a9,b3,h8,P,a3]}};{linarith only[hc,I,p,f,z,F,b2,j,a8,B,u,h3,b3,h8,l3,k4,a3]}};{linarith only[hc,a0,q,y,z,x,h,N,c,j,n,B,O,b4,u,h3,b3,P,a3]}};{linarith only[hc,a0,D,d5,z,x,h,N,r,c,j,n,B,a5,b4,P,a3]}}
                   ·linarith only[hc,Q,a0,q,f,z,x,h,a7,N,r,c,j,n,a5,b4,a3]
                  ·linarith only[hc,a0,D,q,f,z,h,N,j,O,u,b3,j2,h8,l5,a3]
                 ·linarith only[hc,Q,a0,q,f,z,x,h,N,r,c,j,a8,n,B,a5,u,b3,a3]
               {rcases a1 with a1|a1;{rcases k6 with k6|k6;{linarith only[hc,a0,d1,b6,y,f,z,x,h,F,N,r,c,a1,j,a8,n,a5,j2,a3,k6]};{rcases K with K|K|K;{linarith only[hc,p,a0,q,b6,z,x,c0,N,r,c,a1,K,j,a8,n,a5,E,a3,k6]};{rcases P with P|P;{rcases a9 with a9|a9;{linarith only[hc,a0,b6,z,x,c0,N,r,c,a1,K.2,j,a8,n,a5,u,a9,E,a3,k6]};{linarith only[hc,Q,D,b6,x,c0,L,c,K.2,j,n,a5,O,u,a4,a9,E,j2,P,k6]}};{linarith only[hc,a0,D,b6,d5,f,z,x,h,r,c,a1,K.2,j,n,a5,h8,P,a3]}};{linarith only[hc,a0,D,q,y,f,z,x,h,r,c,a1,K.1,j,n,a5,E,j2,a3]}}};{linarith only[hc,Q,a0,D,q,b6,y,x,a7,c0,N,c9,r,c,a1,j,a5,u,E,a3]}}
            ·linarith only[hc,a0,q,b6,S,y,f,z,x,h,N,r,c,j,a8,n,a5,a4,h8]
         ·linarith only[hc,A,p,D,q,b6,S,w,f,x,h,L,c,j,n,O,u,a4,f5]
         ·rcases a8 with a8|a8
          ·linarith only[hc,A,Q,D,q,b6,M,w,f,x,h,L,c,j,a8,n,O,u,a4]
          ·rcases B with B|B
           ·linarith only[hc,A,p,Q,M,w,x,a7,c0,r,c,j,n,B,O,E]
           ·rcases e3 with e3|e3
            ·linarith only[p,Q,S,d5,j,a8,e3]
            ·rcases G with G|G|G
             ·linarith only[b6,G,f5]
             {rcases a1 with a1|a1;{rcases K with K|K|K;{linarith only[hc,A,p,q,S,w,f,x,h,r,c,a1,K,j,G,u]};{rcases P with P|P;{rcases i8 with i8|i8;{linarith only[hc,A,Q,D,M,w,f,x,L,b2,c,K.2,j,O,u,a4,i8,P]};{rcases f8 with f8|f8;{linarith only[hc,A,Q,D,M,f,h,L,c,K.2,j,G,O,u,a4,i8,f8,P]};{linarith only[hc,A,p,D,w,f,x,h,L,r,c,K.2,j,G,a4,e3,f8,P]}}};{rcases f8 with f8|f8;{linarith only[hc,A,p,Q,M,f,x,h,r,c,a1,K.2,j,G,f8,P]};{linarith only[hc,A,p,Q,S,w,f,x,h,r,c,K.2,j,G,f8]}}};{linarith only[hc,A,p,Q,q,w,f,x,h,r,c,a1,K.1,j,n,u,e3]}};{linarith only[hc,A,p,Q,D,w,x,c0,L,r,b2,c,a1,j,G,B,a4,e3,E]}}
             {rcases a1 with a1|a1;{rcases K with K|K|K;{linarith only[hc,A,p,q,S,w,f,x,h,r,c,a1,K,j,G,u]};{rcases a9 with a9|a9;{linarith only[hc,A,p,b6,S,w,f,x,h,r,c,a1,K.2,j,n,u,a9]};{rcases P with P|P;{rcases h4 with h4|h4;{linarith only[hc,A,D,b6,w,x,h,L,r,c,a1,K.2,j,n,u,a4,e3,h4,P]};{rcases i8 with i8|i8;{linarith only[hc,A,D,w,f,x,L,b2,c,a1,K.1,K.2,j,B,u,a4,e3,i8,P]};{rcases o4 with o4|o4;{linarith only[hc,A,p,d1,M,f,h,F,j,a8,O,u,a9,i8,o4]};{linarith only[Q,x,c0,b2,c,K.2,n,h4,P,o4]}}}};{rcases f8 with f8|f8;{linarith only[hc,A,p,Q,b6,M,f,x,h,r,c,a1,K.2,j,n,f8,P]};{rcases c4 with c4|c4|c4;{linarith only[hc,p,b6,S,w,f,x,h,r,c,a1,K.2,j,n,c4,a9,P]};{linarith only[p,c4,P]};{linarith only[hc,A,p,b6,w,f,x,h,r,c,K.2,j,n,c4,f8]}}}}};{linarith only[hc,A,p,a0,D,q,w,f,x,h,r,c,a1,K.1,j,n,u,e3]}};{linarith only[hc,A,p,Q,w,x,c0,r,c,a1,j,n,G,B,u,e3,E]}}
       ·linarith only[hc,A,D,b6,S,w,e1,y,x,h,a7,c0,L,e0,c,n,u,a4,E,f5]
   ·rcases O with O|O|O
    ·rcases d0 with d0|d0
     ·linarith only[D,d5,w,b7,y,L,a4,d0]
     ·rcases a8 with a8|a8
      {rcases b1 with b1|b1;{rcases b3 with b3|b3;{rcases g0 with g0|g0|g0;{linarith only[hc,q,S,f,z,h,e4,F,g0,O,b3,E]};{linarith only[hc,A,q,y,f,z,h,a7,e4,F,g0,u,d0,b3,E,b1]};{linarith only[hc,A,q,S,b7,f,z,h,a7,g0,O,d0,b3,b1]}};{linarith only[hc,I,A,q,w,f,z,h,c8,F,u,d0,b3,E,b1]}};{rcases b2 with b2|b2;{linarith only[b2,b1]};{rcases d3 with d3|d3;{rcases c with c|c|c;{linarith only[hc,p,D,q,M,w,f,b9,x,h,F,d8,c5,c,O,d3,E,b1]};{rcases a3 with a3|a3;{rcases K with K|K|K;{linarith only[hc,I,D,q,w,f,x,h,e4,F,L,c9,c,K,a8,O,d3,E,b1,a3]};{linarith only[hc,D,w,f,z,h,c8,e4,F,c9,K.2,O,d3,E]};{rcases a6 with a6|a6;{linarith only[hc,D,q,w,f,z,h,F,c9,a6,O,d3,E,b1]};{linarith only[hc,Q,D,q,y,f,x,a7,c8,F,L,b2,c,a6,K.1,a8,O,d3,E,b1,a3]}}};{linarith only[hc,q,M,w,y,f,z,h,a7,F,N,c5,O,d0,d3,E,b1,a3]}};{linarith only[hc,D,q,y,f,z,x,h,a7,c8,e4,F,c5,c,O,d3,E,b1]}};{rcases a6 with a6|a6;{rcases c with c|c|c;{linarith only[hc,A,D,q,w,f,x,h,F,L,e0,c,a6,O,a4,d0,d3,E]};{linarith only[hc,A,Q,D,q,w,f,x,h,F,L,e0,c,a6,a8,O,a4,d0,d3,E]};{linarith only[hc,A,Q,D,q,w,f,b9,x,L,b2,c,a6,a8,O,a4,d0,d3]}};{linarith only[hc,A,Q,D,q,b6,w,e1,f,z,F,L,b2,a6,a8,O,a4,d0,d3,E]}}}}}
      {rcases h7 with h7|h7;{linarith only[hc,A,p,d4,d5,w,y,f,z,h,a7,f1,a8,O,d0,h7]};{rcases n with n|n|n;{linarith only[hc,A,p,q,d5,w,y,f,z,h,F,a8,n,O,E,h7]};{linarith only[hc,A,p,D,q,w,y,f,z,h,a7,F,L,a8,n,O,a4,E,h7]};{rcases j with j|j|j;{rcases B with B|B;{linarith only[hc,p,q,w,y,f,z,h,a7,f1,c8,e4,j,a8,n,B,O]};{linarith only[hc,I,p,q,w,f,z,h,a7,e4,F,j,a8,n,B,O,E]}};{linarith only[p,d5,w,j,a8]};{rcases c with c|c|c;{linarith only[hc,A,p,q,b6,S,w,f,x,h,a7,c,j,a8,n,u,d0]};{rcases B with B|B;{linarith only[hc,A,p,Q,D,q,M,w,e1,f,x,h,a7,L,c,j,n,B,O,a4]};{linarith only[hc,A,p,Q,q,d5,w,f,x,h,a7,c,j,a8,n,B,O]}};{linarith only[hc,A,p,Q,S,d4,w,e1,f,x,h,a7,c,j,a8,n,O,h7]}}}}}
    ·linarith only[hc,A,D,d5,w,b7,y,f,h,a7,f1,F,L,c5,O,u,a4,E]
    ·rcases a8 with a8|a8
     {rcases n with n|n|n;{linarith only[hc,A,D,q,S,w,b7,y,f,z,h,L,r,n,O,a4]};{linarith only[hc,A,p,Q,D,q,w,f,z,h,a7,L,r,a8,n,O,a4]};{rcases c with c|c|c;{rcases K with K|K|K;{linarith only[hc,A,p,q,b6,S,w,f,z,x,h,c,K,n,O,u]};{linarith only[hc,A,D,b6,S,w,f,z,x,h,L,c,K.2,n,O,u,a4]};{linarith only[hc,A,D,q,S,w,f,z,x,h,L,c,K.1,n,O,u,a4]}};{rcases a2 with a2|a2;{linarith only[hc,A,Q,q,b6,w,f,z,x,h,L,r,c,a8,n,O,a4,a2]};{linarith only[hc,A,Q,D,q,b6,M,f,z,x,h,r,c,a8,n,O,a2]}};{linarith only[hc,A,Q,D,S,d4,w,y,f,x,h,f1,e4,L,r,c,a8,O,a4]}}}
     ·rcases G with G|G|G
      ·linarith only[hc,A,p,Q,q,d5,w,y,f,z,h,r,a8,G,O]
      ·rcases a3 with a3|a3
       ·rcases j with j|j|j
        ·rcases a2 with a2|a2
         ·rcases b8 with b8|b8
          {rcases e8 with e8|e8;{linarith only[hc,p,Q,q,S,w,f,z,h,F,N,d8,r,j,E,a2,b8,e8]};{rcases n with n|n|n;{linarith only[hc,I,q,S,w,f,z,h,L,j,n,u,a2,b8,a3]};{linarith only[hc,I,q,S,w,f,z,h,L,j,n,u,a2,b8,a3]};{linarith only[hc,I,q,b6,S,w,f,h,L,r,j,n,a2,b8,e8,a3]}}}
          ·rcases c1 with c1|c1
           ·rcases c2 with c2|c2
            ·rcases c with c|c|c
             ·linarith only[hc,S,w,f,x,h,f1,F,L,c,j,G,O,u,E,a2,b8,a3]
             ·rcases e5 with e5|e5
              ·linarith only[hc,I,Q,q,S,w,f,x,h,L,c,j,G,u,a2,e5,c1,c2]
              ·rcases b5 with b5|b5
               ·linarith only[hc,Q,q,S,w,f,x,f1,e4,L,c5,c,j,O,u,b5,a2,a3,c2]
               ·rcases d7 with d7|d7
                ·rcases h1 with h1|h1
                 ·rcases c3 with c3|c3
                  {rcases b3 with b3|b3;{linarith only[p,a0,z,x,N,c,O,d7,c3,b3,e5,c2]};{rcases c6 with c6|c6;{rcases b2 with b2|b2;{linarith only[hc,I,q,w,f,z,h,F,L,b2,j,u,b5,b3,E,a2,a3]};{rcases g9 with g9|g9;{rcases B with B|B;{rcases a6 with a6|a6;{linarith only[hc,p,w,f,z,F,L,b2,a6,j,u,g9,c3,E,a2,e5,a3]};{linarith only[hc,I,d1,w,f,L,r,b2,a6,j,B,g9,c3,b3,a2,c6,a3,c2]}};{rcases a6 with a6|a6;{linarith only[hc,p,w,f,z,F,L,b2,a6,j,u,g9,c3,E,a2,e5,a3]};{linarith only[hc,I,d1,w,f,F,L,r,b2,a6,j,B,g9,c3,b3,E,a2,c6,a3,c2]}}};{linarith only[hc,I,q,w,c0,L,r,b2,c,j,G,g9,c3,b3,E,a2,c6,h1,a3,c2]}}};{linarith only[hc,p,q,M,w,f,z,x,h,F,N,d8,c,j,c3,E,a2,c6,e5,c2]}}}
                  {rcases P with P|P;{linarith only[hc,I,Q,q,w,f,x,h,L,c,j,G,O,u,a2,b8,P,a3]};{rcases K with K|K|K;{linarith only[K,c3]};{rcases V with V|V;{linarith only[hc,w,f,x,h,F,L,r,c,V,K.1,K.2,j,G,u,c3,E,a2,b8,c2]};{linarith only[f,h,F,c,V.2,K.1,G,c3,E]}};{rcases o6 with o6|o6;{linarith only[hc,I,Q,w,x,a7,c0,L,c9,c,K.2,j,u,b5,a2,e5,h1,c2,o6]};{rcases a9 with a9|a9;{rcases b3 with b3|b3;{linarith only[Q,a0,z,x,N,c,O,d7,a9,b3,e5,c2]};{rcases c6 with c6|c6;{rcases n with n|n|n;{linarith only[hc,I,w,y,f,z,h,F,L,j,n,u,b5,c3,b3,E,a2,b8,P]};{linarith only[hc,a0,M,y,f,z,h,F,N,j,n,u,b5,d7,a9,c3,E,P,o6]};{linarith only[hc,I,q,w,y,f,h,L,r,K.1,j,n,c3,b3,E,a2,c6,P,h1]}};{linarith only[hc,Q,q,M,w,f,z,x,h,F,N,d8,c,j,a9,E,a2,c6,e5,c2]}}};{linarith only[hc,Q,q,S,w,f,x,h,L,r,c,j,G,a9,E,a2,h1,a3,c2]}}}}}
                 ·linarith only[hc,Q,M,f,x,h,c8,F,L,c5,c,j,O,u,b5,d7,a2,h1,a3,c2]
                {rcases n with n|n|n;{linarith only[hc,I,q,S,f,z,h,L,j,n,O,u,d7,a2,a3]};{linarith only[hc,I,y,f,z,h,a7,F,L,j,n,O,u,b5,d7,E,a2,a3]};{rcases B with B|B;{linarith only[hc,I,Q,d5,e1,f,x,h,a7,L,r,c,j,n,B,b5,d7,a2,a3,c2]};{linarith only[hc,I,Q,q,d5,f,x,h,a7,L,r,c,j,n,B,d7,a2,a3,c2]}}}
             ·linarith only[hc,S,d4,y,f,x,h,f1,c8,L,c,j,G,O,u,a2,b8,a3]
            ·rcases e8 with e8|e8
             {rcases j4 with j4|j4;{rcases f0 with f0|f0;{rcases c with c|c|c;{linarith only[hc,q,S,w,f,x,h,L,c,j,G,O,u,a4,a2,b8]};{linarith only[hc,Q,q,M,w,f,z,x,h,F,e0,c9,c,j,E,a2,e8,c1,f0]};{linarith only[hc,p,S,d4,y,f,x,h,a7,f1,c8,L,e0,c,j,a2,e8,a3,c2]}};{rcases a9 with a9|a9;{rcases V with V|V;{rcases a6 with a6|a6;{linarith only[hc,p,a0,q,w,y,f,z,F,N,c9,r,a6,j,a9,E,e8,j4,f0]};{linarith only[hc,p,a0,q,w,y,f,z,F,N,e0,r,a6,V,j,a9,E,e8,j4,f0]}};{rcases B with B|B;{linarith only[hc,w,y,f,z,f1,c8,c9,c5,r,V.1,j,B,a9,a2,e8]};{linarith only[hc,I,p,q,S,w,y,f,z,c9,c5,r,V.1,j,B,a2,e8]}}};{rcases b4 with b4|b4;{rcases B with B|B;{linarith only[hc,p,Q,q,S,w,e1,y,z,h,a7,e0,r,j,B,b4,a2,e8]};{linarith only[hc,p,S,w,z,h,F,N,c9,r,j,B,b4,a9,E,a2,e8,j4,f0]}};{rcases a1 with a1|a1;{linarith only[hc,p,Q,q,M,f,z,h,F,L,d8,r,a1,j,a2,b8,j4,c1,f0]};{linarith only[hc,p,Q,q,S,w,e1,y,f,z,h,e0,c5,r,a1,j,b4,a2]}}}}};{linarith only[hc,I,q,S,w,f,z,h,F,L,e0,r,j,E,a2,j4,c1]}}
             {rcases o0 with o0|o0;{linarith only[I,f1,o0]};{rcases e9 with e9|e9;{rcases B with B|B;{linarith only[hc,I,p,d1,e1,f,h,c8,L,d8,r,j,B,a2,b8,e8,e9,a3,c2]};{linarith only[hc,I,p,d1,w,f,h,F,L,d8,r,j,B,E,a2,b8,e8,e9,c1,c2]}};{rcases n with n|n|n;{linarith only[hc,I,p,S,w,y,f,z,h,f1,F,L,j,n,u,E,a2,b8,c2]};{linarith only[hc,p,d4,w,y,f,z,h,f1,F,j,n,u,E,c2]};{linarith only[hc,I,p,S,w,e1,y,h,a7,F,r,j,n,E,e8,e9,o0,c2]}}}}
           {rcases U with U|U|U;{linarith only[hc,I,q,S,w,f,h,F,L,d8,j,u,E,a2,b8,c1,U]};{rcases i5 with i5|i5;{rcases i2 with i2|i2;{linarith only[hc,I,q,S,w,f,z,h,F,L,c5,j,E,a2,i2,i5,U]};{rcases b3 with b3|b3;{linarith only[hc,p,Q,a0,q,f,z,h,F,N,c9,r,j,b3,E,c1,i2,U]};{linarith only[hc,q,w,f,z,h,F,L,d8,r,j,b3,E,a2,b8,c1,U]}}};{linarith only[hc,I,q,S,w,f,z,h,F,L,e0,r,j,E,a2,b8,i5]}};{linarith only[hc,I,q,S,w,f,z,h,F,L,c5,j,E,a2,b8,c1,U]}}
         ·rcases V with V|V
          ·rcases n with n|n|n
           ·linarith only[hc,I,p,q,S,w,y,f,z,h,j,a8,n,O,u]
           ·linarith only[hc,q,w,y,f,z,h,a7,c8,F,j,n,O,u,E]
           ·rcases c with c|c|c
            ·linarith only[hc,p,D,q,S,w,y,f,z,h,r,c,j,a8,G,O,a2]
            {rcases b4 with b4|b4;{rcases g7 with g7|g7;{linarith only[hc,I,p,D,q,S,w,y,f,z,h,L,j,a8,O,u,g7]};{rcases U with U|U|U;{rcases e8 with e8|e8;{linarith only[hc,I,p,D,q,S,w,y,f,x,h,F,c5,c,V,j,b4,E,e8,U]};{rcases j3 with j3|j3;{rcases o1 with o1|o1;{rcases g6 with g6|g6;{linarith only[p,y,f,h,F,N,c,V,a8,n,G,b4,a2,g6,j3,o1,U]};{linarith only[hc,I,p,D,q,M,f,x,h,F,L,c,V,j,G,b4,u,E,g6,j3]}};{linarith only[hc,D,q,M,z,h,F,r,c,V,j,a8,n,G,b4,E,a2,j3,e8,o1]}};{rcases k9 with k9|k9;{rcases P with P|P;{rcases e6 with e6|e6;{rcases d7 with d7|d7;{rcases a5 with a5|a5;{linarith only[a8,a5]};{rcases K with K|K|K;{linarith only[hc,I,q,f,x,h,N,c,K,j,G,a5,O,u,d7,a2,P,g7]};{rcases g6 with g6|g6;{linarith only[hc,D,y,f,h,N,c,K.2,j,a8,G,a5,u,d7,a2,g6,g7,U]};{linarith only[hc,I,Q,D,w,f,x,h,L,c,K.2,j,G,u,k9,E,g6,P,g7]}};{linarith only[K.1,b4,e6]}}};{linarith only[hc,I,p,q,b6,d5,y,f,h,r,j,a8,n,d7,E,j3,e8]}};{linarith only[hc,I,q,M,w,y,z,h,N,r,c,j,G,u,k9,E,a2,e6,P]}};{linarith only[hc,I,p,q,S,w,y,f,h,F,r,V,j,n,b4,E,e8,P]}};{linarith only[hc,I,p,D,q,w,f,x,h,F,L,r,c,V,j,G,b4,u,k9,E,j3]}}}};{linarith only[hc,I,p,D,q,S,w,f,z,h,F,c9,r,c,V,j,G,b4,E,U]};{linarith only[hc,I,p,D,q,S,w,y,f,x,h,F,c9,c,V,j,O,b4,E,U]}}};{linarith only[hc,I,p,q,S,w,f,z,x,h,F,r,c,V,j,n,b4,u,E]}}
            ·linarith only[hc,p,D,q,w,y,f,z,x,h,e4,c,V,j,a8,n,O,u,a2]
          ·rcases f9 with f9|f9
           {rcases U with U|U|U;{linarith only[hc,D,q,w,y,f,z,h,f1,c8,e4,r,V.1,j,a2,f9,U]};{rcases b5 with b5|b5;{linarith only[D,f1,b5,a2]};{rcases n with n|n|n;{linarith only[hc,I,q,S,w,f,z,h,k7,j,n,u,U]};{linarith only[hc,I,M,w,e1,y,f,z,h,F,V.1,j,n,u,b5,E,U]};{rcases e2 with e2|e2;{linarith only[f,e2,f9]};{rcases b3 with b3|b3;{rcases B with B|B;{linarith only[hc,I,S,y,f,z,h,e4,r,V.1,j,n,B,b5,b3,U]};{linarith only[hc,I,S,f,z,h,r,V.1,j,n,B,e2,b5,b3,f9]}};{rcases l6 with l6|l6;{rcases B with B|B;{linarith only[hc,M,f,z,h,c8,e4,r,j,n,B,b5,l6,U]};{linarith only[hc,p,D,f,z,h,c8,r,V.1,j,n,B,b5,a2,f9,l6]}};{linarith only[hc,I,q,w,f,z,h,r,j,n,b3,f9,l6]}}}}}};{linarith only[hc,I,D,q,S,w,e1,y,f,z,h,d8,V.1,j,f9,U]}}
           ·rcases n with n|n|n
            ·linarith only[hc,I,p,q,S,w,y,f,z,h,j,a8,n,O,u]
            ·linarith only[hc,D,f,z,h,f1,c8,F,r,j,n,O,E,a2]
            ·rcases b4 with b4|b4
             ·rcases n0 with n0|n0
              ·linarith only[hc,I,p,q,b6,S,w,y,f,z,F,r,j,a8,n,E,n0]
              ·rcases c with c|c|c
               ·linarith only[p,D,S,f,x,h,c,V.2,a8,n,G,O,n0,a2]
               ·rcases e3 with e3|e3
                ·linarith only[p,D,S,d5,y,a8,e3,a2]
                {rcases a5 with a5|a5;{linarith only[a8,a5]};{rcases P with P|P;{rcases b8 with b8|b8;{linarith only[hc,I,q,w,f,x,h,F,N,r,c,V.2,j,G,a5,b4,e3,E,a2,b8,P]};{linarith only[hc,I,D,q,x,h,F,L,c,V.2,j,G,a5,O,b4,u,E,b8,f9,P,a3]}};{rcases j7 with j7|j7;{rcases B with B|B;{linarith only[hc,I,w,y,z,h,a7,f1,e4,r,c,V.2,j,G,B,a5,b4,a2,j7]};{linarith only[hc,I,q,w,z,h,f1,e4,F,r,c,V.2,j,G,B,a5,b4,E,a2,j7]}};{rcases U with U|U|U;{rcases m1 with m1|m1;{rcases c1 with c1|c1;{rcases c2 with c2|c2;{rcases g4 with g4|g4;{linarith only[x,h,F,c,V.2,G,O,b4,E,c1,g4,c2]};{rcases e5 with e5|e5;{linarith only[hc,I,D,q,w,f,h,F,L,r,c,V.2,j,n,G,E,e5,c1,g4,c2,U]};{rcases B with B|B;{linarith only[hc,I,D,d1,z,h,c,V.2,j,G,B,a5,O,b4,u,P,j7]};{rcases d9 with d9|d9;{linarith only[I,p,D,z,x,N,c,V.2,B,O,d9,e5,P,j7]};{rcases j0 with j0|j0;{linarith only[hc,I,d1,y,h,F,c,V.2,j,G,a5,b4,u,d9,E,c2,U,j0]};{linarith only[I,p,d1,y,h,F,N,V.2,n,B,b4,E,a2,e5,P,U,j0]}}}}}};{linarith only[I,p,S,e1,h,F,V.2,n,b4,E,c2,U]}};{rcases h3 with h3|h3;{rcases B with B|B;{linarith only[I,p,d1,V.2,B,h3,P]};{linarith only[I,p,d1,S,f,h,F,V.2,n,B,h3,E,P,U]}};{linarith only[hc,I,p,w,z,h,F,r,c,V.2,j,n,G,b4,h3,m1,c1,U]}}};{linarith only[I,p,D,q,S,h,F,V.2,n,b4,m1,E,P,j7,U]}};{linarith only[hc,I,p,D,q,b6,S,w,z,x,h,F,c9,r,c,V.2,j,b4,E,U]};{linarith only[hc,I,p,D,q,S,w,f,z,x,h,F,c9,c,V.2,j,O,b4,E,U]}}}}}
               ·linarith only[hc,p,D,S,d4,y,x,h,f1,c8,c,V.2,j,a8,G,O,b4,u,a2]
             ·linarith only[hc,I,D,q,w,y,z,h,a7,c9,r,V.1,j,b4,f9]
        ·linarith only[p,S,j,a8]
        ·rcases c with c|c|c
         ·linarith only[hc,A,p,D,q,S,w,f,x,h,L,r,c,j,a8,G,O,a3]
         ·rcases n with n|n|n
          ·linarith only[hc,A,p,D,q,S,w,f,x,h,L,r,c,j,a8,n,O,a3]
          ·linarith only[hc,A,p,D,q,S,w,f,x,h,a7,L,c,j,n,O,u,a3]
          ·rcases b2 with b2|b2
           ·linarith only[hc,A,p,D,q,S,w,f,x,h,L,r,b2,c,j,a8,O,a3]
           ·rcases c4 with c4|c4|c4
            {rcases V with V|V;{linarith only[hc,I,p,q,S,w,f,x,h,F,r,c,V,j,n,G,c4,u,E]};{rcases P with P|P;{linarith only[hc,I,Q,q,M,f,x,h,c,j,G,c4,O,u,P]};{rcases f9 with f9|f9;{linarith only[hc,I,p,D,q,w,f,x,h,a7,c9,r,c,V.1,j,c4,f9]};{rcases a6 with a6|a6;{linarith only[hc,I,p,q,S,w,f,x,F,r,c,a6,j,G,c4,E,P]};{rcases B with B|B;{linarith only[hc,I,p,x,f1,c8,r,b2,c,a6,V.2,j,B,c4,u,f9]};{linarith only[hc,I,p,q,S,w,x,r,b2,c,a6,j,B,c4,u,f9]}}}}}}
            ·linarith only[p,a8,c4]
            ·rcases a6 with a6|a6
             {rcases K with K|K|K;{linarith only[hc,A,p,q,S,w,f,x,h,F,r,c,a6,K,j,G,u,E]};{linarith only[hc,A,p,D,S,w,f,x,h,F,L,r,c,a6,K.2,j,G,u,E,a3]};{linarith only[hc,A,p,D,q,S,w,f,x,h,F,L,r,c,a6,K.1,j,n,u,E,a3]}}
             {rcases P with P|P;{rcases K with K|K|K;{linarith only[hc,A,p,q,b6,M,f,x,b2,c,a6,K,j,O,u,P]};{linarith only[hc,A,Q,D,M,w,f,x,h,L,c,K.2,j,G,O,u,P,a3]};{linarith only[hc,A,Q,D,q,M,w,f,x,L,b2,c,a6,K.1,j,O,u,P,a3]}};{rcases k5 with k5|k5;{linarith only[hc,A,p,q,d4,w,e1,f,x,a7,f1,r,b2,c,a6,c4,u,k5]};{rcases V with V|V;{rcases K with K|K|K;{linarith only[hc,A,p,q,b6,S,w,f,x,F,r,b2,c,a6,V,K,j,E,P]};{linarith only[hc,A,p,D,w,f,x,h,F,L,r,c,V,K.1,K.2,j,G,c4,E,P,a3]};{linarith only[hc,A,p,D,q,w,f,x,F,L,r,b2,c,a6,V,K.1,j,c4,E,P,a3]}};{rcases c2 with c2|c2;{rcases b4 with b4|b4;{rcases B with B|B;{linarith only[hc,A,p,D,M,w,x,h,L,c,V.2,j,G,B,O,b4,u,a3,c2]};{linarith only[hc,A,p,w,x,h,F,r,c,V.2,j,G,B,c4,b4,E,P]}};{linarith only[hc,A,Q,D,q,M,w,f,x,h,L,r,c,V.1,j,n,b4,k5,a3,c2]}};{rcases e2 with e2|e2;{rcases B with B|B;{linarith only[p0,A,p,d1,V.2,B,e2,c2]};{linarith only[hc,A,p,w,f,x,h,F,r,c,V.2,j,G,B,e2,c4,E,c2]}};{rcases U with U|U|U;{linarith only[hc,A,p,a0,D,d1,M,w,f,h,a7,r,V.1,j,n,e2,c2,U]};{rcases B with B|B;{linarith only[hc,A,p,d1,M,f,x,h,r,c,V.2,j,n,B,c4,k5,U]};{linarith only[hc,A,p,a0,D,q,w,f,x,r,b2,c,a6,V.1,j,B,c4,k5,U]}};{linarith only[hc,A,Q,D,q,M,w,f,x,h,L,e0,c,a6,V.1,j,e2,c4,a3,U]}}}}}}}
         ·linarith only[hc,A,p,D,S,d4,w,f,x,h,f1,L,r,c,j,a8,G,O,a3]
       ·rcases h7 with h7|h7
        ·linarith only[hc,A,p,D,S,d4,w,y,f,z,h,f1,L,a8,O,u,a4,h7]
        ·rcases j with j|j|j
         ·rcases V with V|V
          {rcases n with n|n|n;{linarith only[hc,I,p,q,S,w,y,f,z,h,j,a8,n,O,u]};{linarith only[hc,a0,q,M,w,y,f,z,h,a7,N,j,n,O,u,a3]};{rcases c with c|c|c;{linarith only[hc,I,p,q,S,w,y,f,x,h,c,j,a8,G,O,u]};{rcases d9 with d9|d9;{linarith only[hc,p,a0,q,S,w,y,f,x,h,N,r,c,V,j,a8,n,O,d9,a3]};{rcases b4 with b4|b4;{rcases h0 with h0|h0;{linarith only[hc,p,a0,q,w,y,f,x,h,N,r,c,j,a8,G,E,h0,a3]};{rcases n1 with n1|n1;{linarith only[p,D,y,h,F,L,c,V,a8,G,b4,n1,h0,a3]};{rcases a9 with a9|a9;{rcases a5 with a5|a5;{linarith only[a8,a5]};{rcases i6 with i6|i6;{linarith only[hc,I,p,a0,q,z,h,F,N,c,V,j,a8,G,a5,O,b4,u,i6,E,a3]};{linarith only[hc,a0,b6,f,z,h,F,N,r,j,a8,n,a5,a9,i6,E,a3]}}};{linarith only[hc,p,D,q,w,f,x,h,F,L,r,c,V,j,G,b4,a9,E,n1,h0]}}}};{linarith only[hc,p,a0,q,M,w,f,z,x,h,F,N,r,c,V,j,n,b4,d9,E,a3]}}};{linarith only[hc,p,S,d4,w,y,f,x,h,N,d8,c,V,j,a8,n,O,u,h7,a3]}}}
          {rcases n with n|n|n;{linarith only[hc,I,q,S,w,f,z,h,k7,j,n,O,u]};{linarith only[hc,q,w,e1,y,f,z,h,c8,F,V.1,j,n,O,u,E]};{rcases b4 with b4|b4;{rcases c with c|c|c;{linarith only[hc,I,p,q,S,w,y,f,x,h,c,j,a8,G,O,u]};{rcases e8 with e8|e8;{linarith only[hc,p,Q,a0,q,M,y,f,x,h,F,N,d8,c5,r,c,j,E,e8,a3]};{rcases n2 with n2|n2;{linarith only[p,a0,q,y,h,F,N,r,c,V.2,a8,n,G,b4,E,n2,e8,a3]};{rcases a5 with a5|a5;{linarith only[a8,a5]};{rcases d6 with d6|d6;{rcases B with B|B;{linarith only[hc,a0,e1,y,z,h,F,N,d8,c,V.2,j,G,B,a5,b4,u,E,a3]};{linarith only[hc,p,a0,D,y,z,h,N,c,j,G,B,a5,b4,u,d6,a3]}};{linarith only[hc,p,a0,y,f,z,h,F,N,r,c,V.2,j,G,a5,b4,u,d6,E,n2,a3]}}}}};{linarith only[hc,d4,w,y,z,x,h,c,V.2,j,n,O,b4,u]}};{linarith only[hc,p,Q,a0,q,d4,M,y,f,z,h,N,c5,r,V.1,j,n,b4,a3]}}}
         ·linarith only[p,S,j,a8]
         {rcases c with c|c|c;{linarith only[hc,A,p,D,q,S,w,f,x,h,L,c,j,a8,G,O,u,a4]};{rcases n with n|n|n;{linarith only[hc,A,p,D,q,S,w,f,x,h,F,L,c,j,a8,n,u,a4,E,h7]};{linarith only[hc,A,p,Q,q,d4,w,f,x,h,F,c,j,n,O,u,E]};{rcases b4 with b4|b4;{rcases c4 with c4|c4|c4;{rcases B with B|B;{linarith only[hc,p,a0,M,w,e1,x,h,N,c5,r,c,j,G,B,c4,b4,u,a3]};{linarith only[hc,p,a0,q,M,w,f,x,h,N,r,c,j,G,B,c4,b4,u,a3]}};{linarith only[p,a8,c4]};{rcases V with V|V;{rcases K with K|K|K;{linarith only[hc,A,p,a0,q,M,f,x,h,F,N,c,V,K,j,n,G,u,E,a3]};{rcases i3 with i3|i3;{linarith only[hc,A,p,M,w,f,x,h,F,r,c,j,G,c4,i3,E]};{linarith only[hc,A,p,a0,M,f,x,h,F,N,c,V,K.1,K.2,j,a8,G,u,i3,E,a3]}};{linarith only[hc,A,p,q,M,w,x,h,F,r,c,V,K.1,j,G,c4,b4,u,E]}};{rcases B with B|B;{linarith only[hc,A,p,a0,M,e1,x,h,F,N,c,V.2,j,G,B,b4,u,E,a3]};{linarith only[hc,A,p,a0,M,x,h,F,N,r,c,V.2,j,a8,G,B,b4,E,a3]}}}};{linarith only[hc,A,p,Q,a0,q,M,f,x,h,a7,N,r,c,j,n,b4,a3]}}};{linarith only[hc,A,p,Q,q,d4,w,f,x,h,c,j,a8,G,O,u,h7]}}
      ·rcases j with j|j|j
       ·rcases P with P|P
        ·rcases c with c|c|c
         ·linarith only[hc,I,p,q,S,w,y,f,x,h,c,j,a8,G,O,u]
         ·rcases a5 with a5|a5
          ·linarith only[a8,a5]
          ·rcases a3 with a3|a3
           ·rcases a2 with a2|a2
            ·linarith only[hc,I,Q,q,S,w,f,x,h,L,r,c,j,G,O,a2,P,a3]
            ·rcases d9 with d9|d9
             {rcases K with K|K|K;{linarith only[hc,I,q,w,f,z,x,h,e4,c,K,j,a5,O,u,d9,P]};{linarith only[p,S,e1,K.1,K.2,a8,d9]};{rcases n with n|n|n;{linarith only[hc,I,q,S,f,z,h,j,a8,n,a5,O,u]};{linarith only[hc,Q,q,f,z,x,h,c8,F,c,j,n,O,u,E,P]};{rcases V with V|V;{linarith only[hc,D,q,S,w,f,z,x,h,c,V,K.1,j,n,a5,O,u,d9,a2]};{linarith only[hc,I,Q,q,f,z,x,h,c,V.2,j,n,a5,O,u,d9,P]}}}}
             ·rcases k3 with k3|k3
              ·linarith only[hc,D,q,S,f,z,h,j,a8,G,a5,O,u,a2,k3]
              ·rcases g4 with g4|g4
               ·linarith only[hc,I,Q,q,w,f,x,h,c,j,G,O,u,k3,P,g4]
               ·rcases g8 with g8|g8
                ·linarith only[I,D,L,k3,g4,g8]
                ·rcases b3 with b3|b3
                 {rcases l8 with l8|l8;{rcases h1 with h1|h1;{rcases c1 with c1|c1;{rcases e5 with e5|e5;{linarith only[hc,I,Q,D,f,x,h,F,L,c,j,G,u,b3,E,e5,c1,P,g8,l8]};{rcases o7 with o7|o7;{linarith only[hc,I,D,q,f,x,h,L,r,c,j,G,O,b3,E,P,h1,a3,o7]};{linarith only[hc,Q,D,q,y,f,z,h,N,r,j,a8,G,b3,a2,e5,o7]}}};{rcases U with U|U|U;{linarith only[hc,I,q,f,z,h,N,j,G,u,b3,a2,c1,g8,U]};{linarith only[hc,I,Q,q,y,f,x,h,r,c,j,G,b3,P,U]};{linarith only[hc,I,q,y,f,x,h,c,j,G,b3,c1,P,g4,a3,g8,U]}}};{rcases n4 with n4|n4;{linarith only[hc,I,Q,D,f,z,x,h,F,L,c5,c,j,O,u,b3,n4,P,a3,l8]};{rcases K with K|K|K;{linarith only[hc,I,D,q,f,x,h,F,L,c5,c,K,j,O,u,b3,n4,P,h1,a3]};{rcases V with V|V;{linarith only[hc,p,D,d1,f,z,x,h,F,L,r,c,V,K.1,j,a8,G,a4,b3,E,h1]};{linarith only[hc,I,Q,D,d1,f,x,h,F,L,c,V.2,K.1,j,G,O,u,b3,P,h1,a3]}};{rcases a6 with a6|a6;{linarith only[hc,D,q,f,z,e4,F,a6,j,a8,a5,u,b3,E,a2,k3,h1,a3]};{linarith only[hc,I,Q,D,f,x,F,L,c9,r,c,a6,K.1,K.2,j,O,b3,d9,P,h1,a3]}}}}};{linarith only[hc,I,Q,D,q,f,x,h,L,r,c,j,G,O,b3,d9,P,g8,l8]}}
                 {rcases K with K|K|K;{linarith only[hc,I,q,f,x,h,r,c,K,j,G,a5,O,b3,P]};{rcases o8 with o8|o8;{linarith only[hc,I,M,e1,f,x,h,N,d8,c,K.1,K.2,j,a8,a5,O,u,a2,g8,o8]};{rcases B with B|B;{linarith only[hc,I,D,d1,y,f,x,h,N,c9,r,c,K.1,j,a8,B,a5,b3,g8,o8]};{rcases U with U|U|U;{linarith only[hc,I,d1,f,x,h,N,c,K.1,j,a8,G,B,a5,u,b3,a2,g8,U]};{linarith only[hc,I,Q,M,y,f,x,h,r,c,K.2,j,G,P,U]};{linarith only[hc,I,f,z,x,h,F,N,d8,c,K.1,j,a8,B,a5,b3,E,a2,g8,U]}}}};{rcases n with n|n|n;{linarith only[hc,I,S,f,z,h,F,r,j,a8,n,a5,b3,d9,E]};{linarith only[hc,I,y,f,x,h,F,c,K.2,j,a8,n,a5,u,b3,d9,E]};{rcases c1 with c1|c1;{rcases o5 with o5|o5;{linarith only[hc,I,Q,D,q,M,f,x,h,L,c,K.1,j,n,O,u,c1,P,o5]};{rcases d6 with d6|d6;{linarith only[hc,I,Q,D,q,M,f,x,h,L,r,c,K.1,j,n,O,d6,P,a3]};{linarith only[hc,Q,q,M,y,f,x,h,N,r,c,j,n,a5,O,d6,a2,P,o5]}}};{linarith only[hc,I,q,M,y,f,x,h,N,r,c,K.1,j,n,a5,a2,c1,P,g8]}}}}
           {rcases d9 with d9|d9;{linarith only[hc,Q,a0,q,S,f,z,x,N,c9,c5,r,c,j,a5,O,d9,P,a3]};{rcases h0 with h0|h0;{linarith only[hc,p,a0,q,S,y,f,x,h,N,r,c,j,a8,G,a5,E,h0,a3]};{rcases d2 with d2|d2;{linarith only[hc,D,S,w,y,f,x,h,F,N,c5,r,c,j,a8,a5,d2,d9,h0,a3]};{rcases o3 with o3|o3;{linarith only[hc,Q,D,q,d5,f,x,h,L,c,j,G,O,d2,u,a4,P,o3]};{rcases a9 with a9|a9;{rcases c1 with c1|c1;{rcases c3 with c3|c3;{rcases a2 with a2|a2;{linarith only[hc,I,q,f,x,h,L,c,j,G,a5,O,u,a4,c3,a2,c1,P]};{rcases b3 with b3|b3;{rcases n6 with n6|n6;{linarith only[hc,q,f,z,x,F,N,c5,c,j,O,u,a9,c3,b3,E,a2,P,n6,a3]};{linarith only[hc,f,z,h,F,N,c5,r,j,G,u,a9,b3,E,a2,n6,a3]}};{linarith only[hc,I,q,f,x,h,r,c,j,G,a5,O,c3,b3,P]}}};{rcases K with K|K|K;{linarith only[K,c3]};{rcases B with B|B;{linarith only[hc,a0,d1,e1,y,f,z,N,d8,c5,r,K.1,j,a8,B,a5,a9,c3,a3]};{linarith only[hc,d1,f,z,h,F,N,d8,r,K.1,j,a8,G,B,a5,a9,c3,E,c1,a3]}};{rcases n with n|n|n;{linarith only[hc,a0,q,d4,y,f,z,h,F,N,j,a8,n,a5,u,a9,c3,E,a3]};{linarith only[hc,a0,q,d4,y,f,z,h,F,N,j,a8,n,a5,u,a9,c3,E,a3]};{rcases b4 with b4|b4;{linarith only[hc,Q,a0,q,z,x,h,F,N,d8,c,K.1,j,n,a5,b4,u,a9,E,P,a3]};{linarith only[hc,I,Q,q,f,z,x,h,F,c,j,n,a5,b4,u,d9,E,P]}}}}};{linarith only[hc,a0,q,f,z,h,N,r,j,a8,G,a5,u,a9,c1,a3]}};{linarith only[hc,Q,q,f,x,h,c,j,G,a5,O,u,a9,P,o3]}}}}}}
         ·linarith only[hc,p,D,d4,w,y,f,x,h,f1,c8,e4,c5,r,c,j,a8,O]
        ·rcases b5 with b5|b5
         {rcases a3 with a3|a3;{rcases d6 with d6|d6;{linarith only[a0,D,q,d4,y,a7,N,b5,d6]};{linarith only[hc,D,q,S,w,f,z,f1,e4,L,c5,r,j,b5,d6,a3]}};{linarith only[p,Q,a0,q,d4,y,N,b5,P,a3]}}
         ·rcases c7 with c7|c7
          ·rcases b2 with b2|b2
           ·linarith only[hc,I,p,q,S,w,y,f,z,h,a7,b2,j,u,P]
           ·rcases U with U|U|U
            {rcases a2 with a2|a2;{linarith only[hc,I,p,q,S,w,y,f,h,L,j,G,u,E,a2,P,c7,U]};{rcases e7 with e7|e7;{rcases h4 with h4|h4;{linarith only[hc,I,p,D,b6,w,y,z,h,e4,F,d8,r,j,e7,E,h4,P,U]};{rcases n with n|n|n;{linarith only[hc,I,p,S,w,y,f,z,h,F,r,j,n,e7,E,P]};{linarith only[hc,I,D,S,w,f,z,h,F,L,j,n,O,u,e7,E,c7]};{rcases c6 with c6|c6;{rcases n7 with n7|n7;{rcases f8 with f8|f8;{rcases a1 with a1|a1;{linarith only[hc,p,D,q,M,y,f,h,L,r,a1,j,G,E,c6,f8,P,c7]};{rcases V with V|V;{linarith only[hc,I,p,D,q,M,f,h,F,L,r,a1,V,j,n,E,c6,f8,P,c7]};{rcases o2 with o2|o2;{linarith only[hc,I,p,q,d5,y,c0,N,r,a1,j,n,a2,c6,f8,P,n7,c7,o2]};{rcases g8 with g8|g8;{linarith only[hc,I,p,D,d1,S,w,f,h,F,L,c5,V.2,E,f8,P,g8,o2]};{linarith only[hc,I,q,M,f,h,N,r,j,G,E,a2,c6,c7,g8]}}}}};{linarith only[hc,I,p,q,S,w,y,f,h,r,j,G,c6,f8,P]}};{linarith only[hc,I,D,S,w,z,c0,L,b2,j,n,u,e7,E,h4,n7,c7,U]}};{linarith only[hc,I,D,q,S,M,f,z,h,F,L,d8,j,E,c6,c7,U]}}}};{linarith only[hc,I,D,q,S,w,z,e4,c0,L,j,u,e7,E,c7,U]}}}
            ·rcases h6 with h6|h6
             ·rcases c with c|c|c
              ·linarith only[hc,I,p,q,w,y,f,x,h,k7,c,j,G,u,P,U]
              ·rcases f0 with f0|f0
               {rcases a2 with a2|a2;{linarith only[hc,Q,q,w,f,z,x,h,F,d8,c9,r,c,j,E,a2,f0,U]};{rcases a5 with a5|a5;{linarith only[a5,P]};{rcases f2 with f2|f2;{rcases e6 with e6|e6;{rcases l7 with l7|l7;{linarith only[hc,I,q,M,f,x,h,r,c,j,G,a5,f0,l7,U]};{rcases b3 with b3|b3;{rcases d7 with d7|d7;{rcases l9 with l9|l9;{linarith only[hc,I,q,S,f,z,h,N,r,j,G,l9,b3,E,a2,U]};{rcases i4 with i4|i4;{linarith only[I,Q,D,S,z,x,L,c,i4,f0,U]};{linarith only[hc,I,q,f,z,h,F,N,c9,r,j,l9,d7,b3,i4,E,a2]}}};{linarith only[hc,I,Q,D,q,f,z,x,h,F,c9,r,c,j,d7,b3,E,f0,U]}};{rcases K with K|K|K;{linarith only[K,b3,l7]};{linarith only[hc,I,Q,D,w,f,z,x,h,F,e0,r,c,K.2,j,b3,E,f0,U]};{rcases a1 with a1|a1;{linarith only[hc,D,q,w,y,f,x,h,r,c,a1,j,G,b3,a2,l7,U]};{linarith only[hc,I,Q,q,M,y,x,c0,r,b2,c,a1,K.1,j,e6,f0,f2,U]}}}}};{linarith only[hc,I,Q,D,q,w,y,x,h,F,d8,c9,r,c,j,E,e6,f0,U]}};{linarith only[hc,I,D,q,S,w,y,f,x,h,F,e0,r,c,j,a5,f0,f2,U]}}}}
               {rcases c1 with c1|c1;{rcases V with V|V;{rcases a6 with a6|a6;{linarith only[hc,p,a0,D,q,S,w,y,f,x,F,r,b2,c,a6,j,E,c1,f0]};{linarith only[hc,p,a0,D,q,S,M,y,f,x,F,r,b2,c,a6,V,j,E,c1,f0]}};{rcases B with B|B;{linarith only[hc,I,p,D,S,w,y,x,c0,L,d8,r,b2,c,V.1,j,B,c1,c7,f0]};{linarith only[hc,I,D,S,w,y,z,c0,L,c9,r,V.1,j,B,c1,c7,h6,U]}}};{rcases o9 with o9|o9;{rcases g2 with g2|g2;{linarith only[hc,I,p,D,q,S,w,y,f,z,h,F,c9,r,j,g2,f0,o9]};{rcases i2 with i2|i2;{rcases f2 with f2|f2;{rcases a2 with a2|a2;{linarith only[hc,I,p,q,S,w,y,f,x,h,F,L,d8,r,c,j,E,a2,i2,f0]};{rcases e6 with e6|e6;{rcases h2 with h2|h2;{linarith only[hc,I,p,q,S,w,y,f,z,h,r,j,c1,f0,h2]};{rcases i5 with i5|i5;{rcases i4 with i4|i4;{rcases n9 with n9|n9;{linarith only[p0,p,D,d1,d5,y,f,h,F,L,e0,i4,E,a2,i5,n9,f0]};{linarith only[hc,I,D,S,d5,f,h,F,L,c9,j,i4,E,c1,n9,h2,U]}};{linarith only[hc,I,Q,q,w,f,x,h,F,N,d8,r,c,j,i4,E,a2,i2,i5,h6]}};{rcases i6 with i6|i6;{linarith only[hc,I,q,S,w,z,c0,r,b2,j,i6,e6,i5,f2]};{linarith only[hc,p,D,S,w,y,f,z,h,F,c9,r,j,i6,E,f0]}}}};{linarith only[hc,I,p,D,q,S,w,y,z,h,F,L,c9,r,j,E,e6,i2,f0]}}};{linarith only[hc,I,p,D,q,S,w,y,f,z,h,F,d8,r,j,g2,f0,f2]}};{linarith only[hc,p,a0,D,q,w,y,f,x,h,F,N,d8,r,c,j,E,c1,i2,f0]}}};{linarith only[hc,I,p,D,q,S,w,y,f,x,h,F,c9,r,c,j,c1,f0,o9]}}}
              ·linarith only[hc,I,p,D,S,w,y,x,c8,c0,L,d8,r,b2,c,j,b5,P,c7,U]
             {rcases V with V|V;{rcases a6 with a6|a6;{linarith only[hc,p,q,S,w,y,f,z,F,r,a6,j,G,E,h6]};{linarith only[hc,p,q,S,w,y,f,z,F,r,a6,V,j,G,E,h6]}};{rcases B with B|B;{linarith only[hc,I,p,D,q,S,w,y,f,z,c0,L,d8,r,V.1,j,B,c7,h6]};{linarith only[hc,I,p,D,q,S,w,y,f,z,h,c0,L,c9,r,V.1,j,B,c7,h6]}}}
            ·linarith only[hc,I,p,D,q,S,w,y,f,z,h,F,L,c9,j,E,P,c7,U]
          ·rcases b8 with b8|b8
           {rcases U with U|U|U;{linarith only[hc,p,a0,q,S,w,y,f,h,F,N,c5,j,G,u,b8,P,c7,U]};{linarith only[hc,p,Q,a0,q,M,f,z,h,F,N,d8,r,j,G,b8,c7,U]};{linarith only[hc,p,a0,D,q,w,y,f,z,h,F,N,c5,j,G,b8,P,c7,U]}}
           ·rcases c2 with c2|c2
            ·rcases c with c|c|c
             ·linarith only[hc,p,S,w,y,f,x,h,c8,F,r,c,j,G,O,b5,b8,P,c7]
             ·rcases c3 with c3|c3
              ·rcases c1 with c1|c1
               ·rcases a5 with a5|a5
                ·linarith only[a5,P]
                ·rcases a2 with a2|a2
                 ·rcases d6 with d6|d6
                  {rcases j6 with j6|j6;{rcases e7 with e7|e7;{rcases U with U|U|U;{rcases b4 with b4|b4;{rcases V with V|V;{linarith only[hc,p,a0,d5,h,F,N,d8,V,j,b4,u,a4,d6,c3,E,P,U]};{linarith only[hc,p,a0,e1,z,h,F,N,c5,V.2,j,a5,b4,u,c3,E,P,j6,U]}};{rcases a6 with a6|a6;{linarith only[hc,p,a0,q,d5,f,z,F,N,c9,a6,j,a5,u,a4,d6,c3,E,P]};{linarith only[hc,I,a0,q,f,z,F,N,c9,a6,j,a5,b4,u,c3,e7,E,j6,c2]}}};{linarith only[hc,I,q,f,x,h,L,r,c,j,G,a5,a4,c3,a2,c1,c2,U]};{linarith only[hc,p,a0,f,z,h,F,N,c5,j,a5,b5,c3,E,P,j6,U]}};{linarith only[p,a0,q,d4,d5,N,a5,c3,e7,P,j6]}};{linarith only[hc,I,q,M,f,x,h,L,c,j,G,O,u,d6,c3,a2,j6,c2]}}
                  {rcases g4 with g4|g4;{linarith only[x,c,O,c3,c1,g4,c2]};{rcases U with U|U|U;{rcases e7 with e7|e7;{rcases f2 with f2|f2;{rcases g9 with g9|g9;{rcases b3 with b3|b3;{linarith only[hc,I,f,h,F,L,j,G,u,d6,g9,b3,E,a2,b8,g4,U]};{rcases c6 with c6|c6;{rcases B with B|B;{rcases a6 with a6|a6;{linarith only[hc,p,f,c8,F,L,e0,r,a6,j,d6,g9,c3,b3,E,a2,b8,c6]};{linarith only[hc,I,a0,d1,f,F,N,e0,r,a6,j,B,a5,d6,g9,c3,b3,E,c6,P]}};{rcases a6 with a6|a6;{linarith only[hc,p,f,c8,F,L,e0,r,a6,j,d6,g9,c3,b3,E,a2,b8,c6]};{linarith only[hc,I,a0,d1,f,F,N,r,a6,j,G,B,a5,g9,c3,b3,E,c6,P,c7]}}};{linarith only[hc,I,q,w,f,h,F,L,c5,j,a5,d6,b3,E,a2,c6,P,U]}}};{rcases h2 with h2|h2;{linarith only[hc,I,f,h,F,L,r,j,a5,d6,e7,E,a2,b8,P,g4,h2,U]};{linarith only[hc,I,w,f,c0,L,d8,c9,j,G,d6,g9,a2,g4,h2,f2,U]}}};{linarith only[hc,p,d4,f,h,c8,F,L,c5,j,u,c3,e7,a2,b8,g4,f2,U]}};{linarith only[hc,I,q,f,h,L,d8,j,a5,u,d6,e7,a2,b8,P,g4,U]}};{linarith only[hc,I,q,f,x,h,F,L,c5,r,c,j,a5,d6,c3,E,a2,b8,c2,U]};{linarith only[hc,I,q,f,z,x,h,F,L,c5,c,j,a5,d6,c3,E,a2,b8,g4,U]}}}
                 {rcases f4 with f4|f4;{linarith only[hc,p,d4,w,f,x,h,a7,e4,F,N,c,j,u,b5,f4,c3,a2,c7,c2]};{rcases e9 with e9|e9;{rcases B with B|B;{linarith only[hc,I,p,D,d1,e1,y,f,z,c9,c5,r,j,B,a5,e9,c1,P]};{linarith only[hc,I,p,D,d1,f,z,h,F,N,c9,r,j,B,a5,b8,e9,c1,P,c7]}};{rcases n with n|n|n;{linarith only[hc,p,d4,f,z,h,F,N,j,n,a5,O,u,b5,c3,a2,c1,P,c7]};{linarith only[hc,I,f,z,h,a7,F,N,j,n,a5,O,u,b5,c3,E,a2,P,c7]};{rcases V with V|V;{linarith only[hc,p,q,z,x,h,F,N,r,c,V,j,n,a5,u,c3,E,a2,e9,P,c7]};{rcases b4 with b4|b4;{rcases a6 with a6|a6;{linarith only[hc,p,q,z,x,e4,F,N,c,a6,V.1,j,a8,a5,u,c3,E,a2,b8,e9,c7]};{rcases d9 with d9|d9;{rcases b2 with b2|b2;{linarith only[hc,f,z,h,F,N,b2,j,a8,a5,O,u,b5,f4,a2,b8,c7]};{linarith only[hc,I,q,z,x,b2,c,a6,V.2,j,a5,O,b4,u,c3,d9,c2]}};{linarith only[hc,I,z,F,r,a6,V.2,j,n,a5,c3,d9,E,e9,c2]}}};{linarith only[hc,I,f,z,x,h,r,c,V.1,j,n,a5,b4,b5,c3,c2]}}}}}}
               ·linarith only[hc,I,D,w,f,x,h,e4,F,L,c9,r,c,j,b5,c3,b8,c1,c7,c2]
              ·rcases K with K|K|K
               ·linarith only[K,c3]
               {rcases B with B|B;{linarith only[hc,D,d1,M,e1,y,f,z,h,F,N,c9,r,K.1,j,B,c3,b8,P,c7]};{linarith only[hc,D,d1,M,e1,f,z,x,h,F,L,d8,r,c,K.1,j,B,c3,b8,P,c7]}}
               {rcases U with U|U|U;{rcases d7 with d7|d7;{rcases b3 with b3|b3;{rcases a9 with a9|a9;{rcases e5 with e5|e5;{linarith only[hc,f,h,F,N,c5,r,K.2,j,b5,d7,a9,b3,b8,e5,c7,U]};{linarith only[Q,a0,z,x,N,c,O,d7,a9,b3,e5,c2]}};{linarith only[hc,Q,D,q,f,x,h,L,r,c,j,G,O,d7,a9,b3,b8,c2]}};{rcases d6 with d6|d6;{linarith only[p,Q,a0,M,y,x,N,c,O,d6,d7,c2]};{rcases e9 with e9|e9;{linarith only[f,K.1,e9]};{rcases n with n|n|n;{linarith only[hc,I,w,y,f,x,h,F,r,c,j,n,b5,c3,b3,E,P]};{linarith only[hc,I,M,y,f,x,h,F,r,c,K.2,j,n,b5,c3,E,P]};{rcases B with B|B;{linarith only[hc,y,h,c8,F,r,K.2,j,n,B,b5,c3,E,e9,P,U]};{linarith only[hc,D,w,y,h,F,L,r,K.2,j,n,B,b5,d6,c3,b3,E,e9,P,U]}}}}}};{rcases f2 with f2|f2;{rcases a1 with a1|a1;{linarith only[hc,D,q,y,f,h,L,a1,j,G,u,d7,c3,b8,P,c7,f2,U]};{rcases B with B|B;{rcases n with n|n|n;{linarith only[hc,I,S,y,f,x,h,F,c,j,a8,n,u,b5,d7,c3,E,b8,c7]};{linarith only[hc,d4,y,f,x,h,F,c,j,n,u,b5,d7,c3,E,P]};{linarith only[hc,y,a7,c0,a1,K.2,j,n,B,u,b5,d7,c3,P,f2,U]}};{linarith only[hc,D,d5,y,c0,c9,a1,K.1,K.2,j,B,u,b5,d7,c3,P,f2,U]}}};{linarith only[hc,I,D,d4,d5,y,f,h,F,c5,r,j,b5,d7,c3,P,f2,U]}}};{linarith only[hc,I,Q,q,M,y,f,x,h,r,c,j,G,c2,U]};{linarith only[hc,D,q,w,y,f,x,h,a7,F,N,e0,c9,c,j,c3,E,P,c7,U]}}
             ·linarith only[hc,p,d4,w,y,f,x,h,c8,e4,c,j,G,O,u,b5,P]
            ·rcases U with U|U|U
             {rcases e9 with e9|e9;{rcases V with V|V;{linarith only[p,d1,S,f,h,F,V,G,E,b8,e9,c7,c2,U]};{linarith only[I,p,d1,S,e1,f,h,F,V.2,G,E,e9,c2,U]}};{rcases n with n|n|n;{linarith only[hc,I,p,S,w,y,f,z,h,F,j,n,u,b5,E,b8,c7,c2]};{linarith only[hc,I,p,a0,y,f,z,h,a7,c8,F,N,j,n,u,b5,E,c7,c2]};{linarith only[hc,I,p,S,w,e1,y,h,a7,F,r,j,n,b5,E,e9,c2,U]}}}
             ·rcases i0 with i0|i0
              ·rcases c with c|c|c
               ·linarith only[hc,I,D,M,f,x,h,c8,F,L,c5,c,j,u,b5,b8,c7,U]
               ·rcases a9 with a9|a9
                {rcases a1 with a1|a1;{linarith only[hc,p,D,q,M,f,z,h,F,N,d8,r,a1,j,a9,b8,c7,c2,U]};{rcases B with B|B;{rcases a6 with a6|a6;{linarith only[hc,p,q,M,y,f,z,F,N,c9,a6,j,u,a9,E,b8,c7,c2,U]};{linarith only[hc,I,D,w,y,f,z,c8,c9,r,a6,a1,j,B,b5,U]}};{rcases n with n|n|n;{linarith only[hc,p,a0,y,f,z,h,c8,F,N,r,j,n,b5,a9,c7,c2,U]};{linarith only[hc,f,z,h,c8,F,r,j,n,b5,E,U]};{rcases a2 with a2|a2;{linarith only[hc,I,p,q,S,w,y,f,z,d8,c5,r,a1,j,B,a2,U,i0]};{rcases b3 with b3|b3;{linarith only[hc,q,S,f,z,x,h,F,N,c9,r,c,j,n,B,a9,b3,a2,c7,U,i0]};{rcases a5 with a5|a5;{linarith only[a5,c2]};{linarith only[hc,I,q,w,f,z,x,h,r,c,a1,j,n,B,a5,b5,b3,U]}}}}}}}
                {rcases K with K|K|K;{linarith only[p,K,a9]};{rcases V with V|V;{linarith only[hc,p,D,d1,M,f,z,x,h,F,L,r,c,V,K.1,j,G,E,b8,c7,U]};{linarith only[hc,p,D,f,z,x,h,F,N,e0,c5,r,c,V.2,K.1,K.2,j,a9,E,c7,U]}};{rcases e2 with e2|e2;{linarith only[K.1,e2]};{rcases h6 with h6|h6;{rcases a5 with a5|a5;{linarith only[a5,c2]};{rcases f2 with f2|f2;{rcases a1 with a1|a1;{linarith only[hc,p,D,q,y,f,x,h,L,r,c,a1,j,G,a5,b8,c7,f2,U]};{linarith only[hc,Q,D,q,y,z,c0,N,c9,r,a1,K.1,j,e2,a5,a9,c7,f2,U]}};{linarith only[hc,Q,D,q,S,y,f,x,h,F,c5,r,c,j,a5,a9,h6,f2,U]}}};{rcases a1 with a1|a1;{linarith only[hc,p,a0,D,q,S,M,y,f,x,h,F,N,c5,r,c,a1,j,c7,h6]};{rcases B with B|B;{linarith only[hc,p,D,M,w,y,f,z,c9,c5,r,a1,K.2,j,B,b5,a9,h6]};{linarith only[hc,p,D,q,S,w,y,f,z,c9,c5,r,a1,j,B,a9,U]}}}}}}
               ·linarith only[hc,D,S,d4,y,f,x,c8,e4,F,N,c5,c,j,u,b5,b8,c7,U]
              {rcases f4 with f4|f4;{linarith only[hc,p,D,w,y,f,z,h,a7,c8,e4,c5,r,j,b5,f4,i0]};{rcases e2 with e2|e2;{rcases B with B|B;{linarith only[hc,p,d1,M,e1,y,f,z,h,e4,F,N,d8,r,j,B,e2,c7,U,i0]};{linarith only[hc,p,d1,w,y,f,z,h,F,N,e0,c9,r,j,B,e2,b8,c7,i0]}};{rcases a1 with a1|a1;{linarith only[hc,p,D,q,M,f,z,h,F,L,d8,r,a1,j,b5,b8,c7,i0]};{rcases n with n|n|n;{linarith only[hc,I,p,S,y,f,z,h,c8,F,j,n,u,b5,E,b8,c7,i0]};{linarith only[hc,I,p,S,d4,y,f,z,h,c8,F,r,j,n,b5,E,i0]};{rcases e5 with e5|e5;{linarith only[hc,I,D,q,S,w,f,z,h,F,L,c9,r,j,n,e2,e5,c7,i0]};{rcases B with B|B;{linarith only[hc,I,p,D,M,y,f,z,h,c8,N,c5,r,j,n,B,f4,e5,i0]};{linarith only[hc,p,D,w,y,f,z,h,N,d8,c9,r,a1,j,B,b5,f4,e5,i0]}}}}}}}
             ·linarith only[hc,p,D,q,M,w,y,f,z,h,a7,F,N,e0,j,E,c7,c2,U]
       ·linarith only[p,S,j,a8]
       ·rcases c with c|c|c
        ·linarith only[hc,A,p,D,q,S,w,f,x,h,L,c,j,a8,G,O,u,a4]
        ·rcases n with n|n|n
         ·linarith only[hc,A,p,Q,q,S,w,f,x,h,r,c,j,a8,n,O]
         ·linarith only[hc,A,p,Q,q,d4,w,f,x,h,F,r,c,j,n,O,E]
         ·rcases c4 with c4|c4|c4
          {rcases P with P|P;{linarith only[hc,I,Q,q,M,f,x,h,r,c,j,G,c4,O,P]};{rcases b5 with b5|b5;{linarith only[hc,p,q,S,w,e1,f,x,h,a7,f1,r,c,j,n,c4,O,b5]};{rcases V with V|V;{linarith only[hc,I,p,q,S,w,f,x,h,F,r,c,V,j,n,G,c4,E,P]};{rcases a6 with a6|a6;{linarith only[hc,I,p,q,S,w,f,x,F,r,c,a6,j,G,c4,E,P]};{rcases B with B|B;{linarith only[hc,I,p,f,x,c8,r,c,a6,V.2,j,n,B,c4,u,b5]};{linarith only[hc,I,p,q,S,w,f,x,r,c,a6,V.1,j,n,B,c4,u,b5]}}}}}}
          ·linarith only[p,a8,c4]
          ·rcases b5 with b5|b5
           ·linarith only[hc,A,p,q,d4,w,e1,f,x,h,a7,f1,r,c,n,c4,O,b5]
           ·rcases a3 with a3|a3
            ·rcases b2 with b2|b2
             ·linarith only[hc,A,p,D,q,S,w,f,x,h,L,r,b2,c,j,a8,O,a3]
             ·rcases e2 with e2|e2
              {rcases K with K|K|K;{rcases B with B|B;{linarith only[hc,A,p,D,w,f,x,h,c8,c9,r,c,K,j,B,e2,u]};{linarith only[hc,A,p,S,w,f,x,h,r,c,K,j,n,G,B,e2,u]}};{rcases P with P|P;{linarith only[hc,A,Q,D,b6,M,w,f,x,h,L,c,K.2,j,n,O,u,P,a3]};{rcases a6 with a6|a6;{linarith only[hc,A,p,D,b6,w,f,x,F,L,r,c,a6,K.2,j,n,c4,E,P,a3]};{rcases B with B|B;{linarith only[hc,A,p,D,d1,w,e1,f,x,h,L,e0,r,c,K.1,j,B,c4,P,a3]};{rcases U with U|U|U;{linarith only[hc,A,p,d1,S,w,f,r,a6,K.1,j,n,B,P,U]};{linarith only[hc,A,p,a0,D,w,f,x,r,b2,c,a6,K.1,K.2,j,B,c4,U]};{linarith only[hc,A,p,D,S,w,f,x,L,b2,c,a6,K.1,j,B,P,a3,U]}}}}};{linarith only[K.1,e2]}}
              {rcases a6 with a6|a6;{rcases K with K|K|K;{linarith only[hc,A,p,q,S,w,f,x,h,F,r,c,a6,K,j,G,u,E]};{linarith only[hc,A,p,D,b6,w,f,x,h,F,L,r,c,a6,K.2,j,n,c4,u,E,a3]};{linarith only[hc,A,p,D,q,S,w,f,x,h,F,L,r,c,a6,K.1,j,n,u,E,a3]}};{rcases V with V|V;{rcases K with K|K|K;{linarith only[hc,A,p,q,b6,S,w,f,x,F,r,b2,c,a6,V,K,j,u,E]};{rcases P with P|P;{linarith only[hc,A,Q,D,b6,w,f,x,F,L,b2,c,a6,V,K.2,j,O,u,E,P,a3]};{rcases U with U|U|U;{linarith only[hc,A,p,S,w,f,h,F,r,a6,V,K.1,K.2,j,n,E,P,U]};{linarith only[hc,A,p,a0,D,b6,w,f,x,h,F,r,c,V,K.2,j,n,c4,E,U]};{linarith only[hc,A,p,D,b6,S,w,f,x,F,L,b2,c,a6,V,K.2,j,c4,E,a3,U]}}};{linarith only[hc,A,p,D,q,w,f,x,F,L,r,b2,c,a6,V,K.1,j,c4,u,E,a3]}};{rcases c2 with c2|c2;{rcases d3 with d3|d3;{rcases B with B|B;{linarith only[hc,I,M,f,x,c8,r,b2,c,a6,j,B,e2,u,b5,d3]};{linarith only[hc,I,p,q,w,f,x,r,b2,c,a6,V.1,j,B,e2,u,d3]}};{linarith only[hc,A,Q,D,d1,w,f,x,h,L,r,c,V.1,n,G,e2,c4,d3,a3,c2]}};{rcases U with U|U|U;{linarith only[hc,A,p,a0,D,d1,M,w,f,h,a7,r,V.1,j,n,e2,c2,U]};{rcases B with B|B;{linarith only[hc,A,p,M,w,e1,f,x,h,r,c,j,n,B,c4,b5,U]};{linarith only[hc,A,p,q,M,w,f,x,h,r,c,V.1,j,n,B,c4,b5,U]}};{linarith only[hc,A,Q,D,q,M,w,f,x,h,L,e0,c,V.1,j,n,e2,c4,a3,U]}}}}}
            {rcases V with V|V;{rcases j0 with j0|j0;{linarith only[hc,A,p,a0,q,M,w,f,x,h,N,c,V,j,n,c4,O,u,a3,j0]};{rcases K with K|K|K;{linarith only[hc,A,p,a0,q,M,f,x,h,F,N,c,V,K,j,n,G,u,E,a3]};{rcases i3 with i3|i3;{rcases U with U|U|U;{linarith only[hc,A,p,a0,d1,b6,w,f,h,F,N,j,a8,n,c4,u,i3,E,a3,U]};{linarith only[hc,A,p,a0,b6,M,f,x,h,F,N,r,c,V,K.2,j,n,c4,E,a3,U]};{linarith only[hc,A,p,b6,M,w,f,x,h,F,c,j,n,c4,i3,E,U]}};{linarith only[hc,A,p,a0,M,f,x,h,F,N,r,c,V,K.1,K.2,j,a8,n,i3,E,a3]}};{linarith only[hc,A,p,a0,q,M,f,x,h,F,N,r,c,V,K.1,j,n,c4,E,a3,j0]}}};{rcases f9 with f9|f9;{linarith only[hc,A,p,Q,a0,q,M,f,x,h,a7,N,r,c,j,n,f9,a3]};{rcases b4 with b4|b4;{rcases j1 with j1|j1;{rcases P with P|P;{linarith only[hc,A,Q,q,M,x,h,c,j,n,G,O,b4,u,j1,P]};{rcases U with U|U|U;{linarith only[p,a0,e1,h,F,N,V.2,j,n,b4,E,P,a3,U]};{linarith only[hc,A,p,a0,q,M,x,h,F,N,e0,r,c,V.2,j,c4,b4,E,j1,a3,U]};{linarith only[hc,A,p,a0,q,M,x,h,N,e0,c,V.1,j,c4,b4,b5,j1,P,a3,U]}}};{rcases c6 with c6|c6;{rcases l1 with l1|l1;{linarith only[hc,A,p,d1,f,x,h,F,r,c,V.2,a8,G,c4,E,l1,j1,c6]};{rcases B with B|B;{linarith only[A,p,Q,M,x,c,V.2,B,O,l1,j1]};{linarith only[A,p,Q,M,w,f,x,h,F,c,V.2,G,B,O,E,l1,j1]}}};{linarith only[hc,A,p,a0,D,q,M,f,x,h,F,N,e0,r,c,V.2,j,b4,E,c6,a3]}}};{linarith only[hc,A,p,Q,a0,q,d4,M,x,h,N,e0,r,c,V.1,j,n,b4,f9,a3]}}}}
        ·linarith only[hc,A,p,Q,S,d4,w,f,x,h,f1,r,c,j,a8,G,O]
