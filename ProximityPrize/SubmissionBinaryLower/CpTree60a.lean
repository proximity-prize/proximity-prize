import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 178750000 in
theorem tree_a {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE:ℤ}
 (a4:0≤ i)
 (q3:0≤ b)
 (f:0≤ i-b)
 (a2:0≤ -i+e)
 (l2:0≤ 1-e)
 (t:0≤ H)
 (b0:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (c7:0≤ k+2*i)
 (U:0≤ -2*d+o)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (f1:0≤ g)
 (d1:0≤ s)
 (I:0≤ yy)
 (g4:0≤ yy)
 (J:0≤ -g∨0≤ -yy)
 (c1:0≤ -l+2*s-o)
 (b8:0≤ -s∨0≤ l-2*s+o)
 (l3:0≤ 1+2*o+i)
 (c6:0≤ 1+2*d+i)
 (B:0≤ -d+o-z+i)
 (n:0≤ k+3*i+T)
 (j1:0≤ 1+4*R-e+π₀)
 (V:0≤ 1+4*T+π₀)
 (D:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (g8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (f5:0≤ -2*l+4*i+3*m)
 (g0:0≤ 2*a+2*i+4*R+m)
 (e5:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (h:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (a7:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (C:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (b9:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (d9:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (f0:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (m4:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d5:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (u:0≤ -a+o-2*R+T+2*g-uu)
 (K:0≤ a-o-yy+R-g+zz)
 (a5:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (e3:0≤ -xr+yr∨0≤ yr)
 (A:0≤ -xr∨0≤ -yr)
 (N:0≤ uu-zz∨0≤ -yr+uu)
 (X:0≤ -uu+zz∨0≤ -yr+zz)
 (e4:0≤ yr-uu∨0≤ yr-zz)
 (k5:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g)
 (a0:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (j:0≤ 1-R-T+v)
 (p:0≤ 1+w)
 (g5:0≤ 1+w-xr+uu∨0≤ 1+w+uu-zz)
 (j8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d6:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (h6:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (c9:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (g9:0≤ 9*k-4*s+3*a+d-z+30*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (q0:0≤ rA)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (l4:0≤ rB)
 (b3:0≤ 1-rB)
 (M:0≤ w+rB)
 (f7:0≤ rC)
 (e9:0≤ 1-rC)
 (q1:0≤ rD)
 (b6:0≤ 1-rD)
 (b2:0≤ w-xr+uu+rC∨0≤ w+uu-zz+rD)
 (q2:0≤ rE)
 (f8:0≤ 1-rE)
 (a6:0≤ w-yr+uu+rE∨0≤ w+uu-zz+rD)
 (L:0≤ -2-k∨0≤ k)
 (h1:0≤ -yr-rE∨0≤ -2+yr+rE)
 (g1:0≤ -yr+rE∨0≤ -2+yr-rE)
 (m5:0≤ -2-zz+rD∨0≤ zz-rD)
 (b1:0≤ -a+z∨0≤ -2+a-z)
 (l5:0≤ -a-z∨0≤ -2+a+z)
 (k6:0≤ -l-o∨0≤ -2+l+o)
 (c0:0≤ -2-uu+rB∨0≤ uu-rB)
 (b7:0≤ -uu-rB∨0≤ -2+uu+rB)
 (j2:0≤ -xr+rC∨0≤ -2+xr-rC)
 (d3:0≤ -xr-rC∨0≤ -2+xr+rC)
 (j3:0≤ -l∨0≤ -1+l)
 (e7:0≤ -s∨0≤ -1+s)
 (g6:0≤ -a∨0≤ -1+a)
 (x:0≤ -1-d∨0≤ d)
 (d4:0≤ -1-o∨0≤ o)
 (G:0≤ -i∨0≤ -1+i)
 (k0:0≤ -b∨0≤ -1+b)
 (a9:0≤ -1-R∨0≤ R)
 (a1:0≤ -H∨0≤ -1+H)
 (e6:0≤ -1-T∨0≤ T)
 (l8:0≤ -1-v∨0≤ v)
 (b4:0≤ -g∨0≤ -1+g)
 (F:0≤ -yr∨0≤ -1+yr)
 (d0:0≤ -1-zz∨0≤ zz)
 (h7:0≤ -2-uu-rB∨0≤ uu+rB)
 (j9:0≤ -2-xr+rC∨0≤ xr-rC)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (j6:0≤ -1-l∨0≤ l)
 (e2:0≤ -o∨0≤ -1+o)
 (m7:0≤ -2-R∨0≤ 1+R)
 (l6:0≤ -2-T∨0≤ 1+T)
 (f6:0≤ -rA∨0≤ -1+rA)
 (g2:0≤ -yy∨0≤ -1+yy)
 (l9:0≤ -2-k-l-o∨0≤ k+l+o)
 (l7:0≤ -k+uu-rB∨0≤ -2+k-uu+rB)
 (c8:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (Q:0≤ -d∨0≤ -1+d)
 (f3:0≤ -1-w∨0≤ w)
 (a3:0≤ -k∨0≤ -2+k)
 (m8:0≤ 1-a∨0≤ -2+a)
 (d7:0≤ -z∨0≤ -1+z)
 (m9:0≤ -4-k+2*z+2*rC∨0≤ k-2*z-2*rC)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (e0:0≤ -zz-rD∨0≤ -2+zz+rD)
 (h2:0≤ -zz+rD∨0≤ -2+zz-rD)
 (k4:0≤ -zz∨0≤ -1+zz)
 (h3:0≤ -4-k+2*z-2*rC∨0≤ k-2*z+2*rC)
 (n0:0≤ -k-uu-rB∨0≤ -2+k+uu+rB)
 (j4:0≤ -k-2*a+2*xr∨0≤ -4+k+2*a-2*xr)
 (e8:0≤ -l+o∨0≤ -2+l-o)
 (j7:0≤ -m∨0≤ -1+m)
 (n1:0≤ -k-a-z∨0≤ -2+k+a+z)
 (k1:0≤ -k-zz-rD∨0≤ -2+k+zz+rD)
 (m3:0≤ -k+zz-rD∨0≤ -2+k-zz+rD)
 (c5:0≤ -uu+rB∨0≤ -2+uu-rB)
 (k9:0≤ -k+zz+rD∨0≤ -2+k-zz-rD)
 (k2:0≤ -2-o-z-T+rB∨0≤ o+z+T-rB)
 (d2:0≤ -R∨0≤ -1+R)
 (n2:0≤ -T∨0≤ -1+T)
 (k7:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (n3:0≤ -k+yr-rE∨0≤ -2+k-yr+rE)
 (n4:0≤ -rD∨0≤ -1+rD)
 (n5:0≤ -2-k-l+o∨0≤ k+l-o)
 (n6:0≤ -k+l-o∨0≤ -2+k-l+o)
 (n7:0≤ -2-R-T+rA∨0≤ R+T-rA)
 (n8:0≤ -k-xr+rC∨0≤ -2+k+xr-rC)
 (n9:0≤ -2-k+a-z∨0≤ k-a+z)
 (p0:0≤ -2-yr+uu+rB+rE∨0≤ yr-uu-rB-rE)
 (p1:0≤ -l+a+T+rB∨0≤ -2+l-a-T-rB)
 (h8:0≤ 2-k∨0≤ -4+k)
 (h4:0≤ -k+2*z+2*rC∨0≤ -4+k-2*z-2*rC)
 (m0:0≤ -xr-uu-rB-rC∨0≤ -2+xr+uu+rB+rC)
 (h5:0≤ 1-R∨0≤ -2+R)
 (p2:0≤ -k+2*a+2*xr∨0≤ -4+k-2*a-2*xr)
 (l0:0≤ -2-l+a+T+rB∨0≤ l-a-T-rB)
 (p3:0≤ 2-zz-rD∨0≤ -4+zz+rD)
 (h9:0≤ -k-R-T+rA∨0≤ -2+k+R+T-rA)
 (m1:0≤ 1-zz∨0≤ -2+zz)
 (p4:0≤ 2+a-i+e-m∨0≤ -4-a+i-e+m)
 (p5:0≤ -2-uu+zz-rB+rD∨0≤ uu-zz+rB-rD)
 (p6:0≤ -l-o+xr+rC∨0≤ -2+l+o-xr-rC)
 (l1:0≤ -4-R-T+rA∨0≤ 2+R+T-rA)
 (p7:0≤ 4-k+R+T-rA∨0≤ -6+k-R-T+rA)
 (k3:0≤ -2-k-R-T-rA∨0≤ k+R+T+rA)
 (p8:0≤ 2-yr-rE∨0≤ -4+yr+rE)
 (p9:0≤ -4-l+o∨0≤ 2+l-o)
 (j0:0≤ -2-l-a-T-rB∨0≤ l+a+T+rB)
 (m2:0≤ -l-a+T-rB∨0≤ -2+l+a-T+rB)
 (j5:0≤ -4-a-o-T-rB∨0≤ 2+a+o+T+rB):0≤6*k+2*a-2*d+3*o-z+24*i-4*b+3*T+3*v+3*w:=by
 by_contra! he
 have c:6*k+2*a-2*d+3*o-z+24*i-4*b+3*T+3*v+3*w≤ -1:=by clear * - he;omega
 rcases F with F|F
 ·rcases N with N|N
  ·rcases x with x|x
   {rcases h with h|h|h;{linarith only[a2,c6,h,x]};{linarith only[g7,h,h0,x]};{rcases a7 with a7|a7|a7;{rcases a9 with a9|a9;{linarith only[E,F,I,K,N,W,a7,a9,b0,c,c3,f5,h,j,p,q,t,u,x,y]};{rcases c0 with c0|c0;{linarith only[I,K,N,a7,b3,c,c0,c6,c7,c9,h,j,n,p,q,u,x]};{rcases f0 with f0|f0|f0<;>linarith only[E,F,I,K,M,N,a7,a9,c,c0,c1,c6,c7,c9,f0,f2,j,n,p,q,u,x,y]}}};{linarith only[a7,b0,c3,q,t,x]};{rcases D with D|D|D<;>linarith only[D,E,F,I,K,N,V,a2,a7,c,c3,c6,f,f5,h,h0,j,p,q,u,x,y]}}}
   ·rcases P with P|P
    {rcases a1 with a1|a1;{rcases d0 with d0|d0;{linarith only[K,N,P,a1,a4,a8,c,c2,d0,f,f1,g4,n,p,q,u,x]};{rcases c0 with c0|c0;{linarith only[N,b3,c0,d0]};{rcases f0 with f0|f0|f0<;>linarith only[B,E,F,I,K,M,N,P,S,W,a1,a4,a8,c,c0,c1,d6,f,f0,f5,n,p,q,u,x,y]}}};{rcases h with h|h|h;{linarith only[a1,d8,h]};{rcases b2 with b2|b2;{linarith only[B,F,U,a1,b2,c,c1,c7,d6,e9,f,g9,h,j,n,p,r,u,y]};{rcases m5 with m5|m5<;>linarith only[B,F,I,K,N,U,b2,b6,c,c1,c7,f,f1,g0,g4,g7,g9,h,h6,j,m5,n,p,q,u,y]}};{rcases a3 with a3|a3;{linarith only[B,F,a1,a3,b0,c,c1,c9,f,g9,h,j,n,p,x,y]};{rcases b5 with b5|b5;{linarith only[B,F,I,K,N,a3,a4,b5,c,f,h,j,n,p,q,u,x,y]};{rcases c0 with c0|c0<;>linarith only[B,F,I,K,M,N,W,a3,a4,b3,b5,c,c0,c3,f,h,j,n,p,q,u,x,y]}}}}}
    ·rcases b2 with b2|b2
     {rcases a6 with a6|a6;{rcases L with L|L;{rcases b9 with b9|b9|b9|b9|b9<;>linarith only[E,F,I,K,L,N,P,S,U,W,a8,b0,b9,c,c1,c7,f,f1,f2,f5,g0,g4,g7,h0,h6,j,j8,n,p,q,t,u,x,y]};{rcases h1 with h1|h1;{rcases e4 with e4|e4;{rcases a1 with a1|a1<;>linarith only[B,I,K,N,P,a1,a6,a8,b2,c,c7,d5,d6,e4,e9,f,f1,h1,j,n,p,q,r,u,x]};{rcases e2 with e2|e2;{linarith only[I,K,L,a6,c,c9,d1,d6,e2,e4,f,g9,h1,q,u,x]};{rcases k6 with k6|k6;{linarith only[B,I,K,U,a4,a6,c,c7,e2,e4,f,h1,j,k6,n,p,u,y]};{rcases b5 with b5|b5<;>linarith only[B,I,K,L,U,W,a6,a8,b2,b5,c,c2,e2,e4,e9,f,h1,j,k6,n,p,q,r,u,y]}}}};{linarith only[F,f8,h1]}}};{rcases b7 with b7|b7;{rcases e2 with e2|e2<;>linarith only[B,I,K,M,N,a6,a8,b2,b6,b7,c,c7,c9,d6,e2,e9,f,f1,j,n,q,r,u,x]};{rcases b5 with b5|b5;{rcases h with h|h|h<;>linarith only[F,P,S,U,W,a2,a8,b3,b5,b7,c,c1,c9,d6,d8,f,g0,h,h6,j,n,p,q,u,x,y]};{linarith only[E,F,U,W,b2,b3,b5,b7,c,e9,f,g0,j,p,q,r,t,u,x,y]}}}}
     {rcases a0 with a0|a0;{rcases e0 with e0|e0;{rcases a1 with a1|a1;{linarith only[B,K,P,W,a1,a8,b2,c,e0,f,f1,f5,g4,n,p,q,u,x]};{rcases a3 with a3|a3;{rcases h with h|h|h;{linarith only[a1,d8,h]};{rcases d0 with d0|d0<;>linarith only[B,F,I,K,N,b2,c,c1,c7,c9,d0,d6,e0,f,f1,g9,h,j,n,p,q,u,y]};{linarith only[B,F,a1,a3,b0,c,c1,c9,f,g9,h,j,n,p,x,y]}};{linarith only[F,I,K,N,a3,a4,b2,c,c1,c2,c3,e0,f,f1,g9,j,n,q,u,y]}}};{linarith only[F,a0,a5,b6,e0,y]}};{rcases e0 with e0|e0;{rcases h with h|h|h;{linarith only[B,K,P,a0,a8,b2,c,d8,e0,f,f1,g4,h,n,p,q,u,x]};{rcases n4 with n4|n4<;>linarith only[B,F,I,K,N,a0,b2,c,c7,d6,e0,f,f1,h,j,n,n4,p,q,u,y]};{linarith only[B,F,I,K,a0,b2,c,e0,f,h,j,n,p,q,u,x,y]}};{linarith only[F,N,a0,b6,e0,u,y]}}}
  ·rcases a0 with a0|a0
   ·rcases X with X|X
    ·rcases e8 with e8|e8
     ·rcases a3 with a3|a3
      ·rcases J with J|J
       {rcases x with x|x;{linarith only[J,c3,g7,h0,x]};{rcases G with G|G;{rcases d7 with d7|d7;{rcases b7 with b7|b7;{rcases j6 with j6|j6<;>linarith only[G,J,M,N,a0,a3,b7,c,c1,c4,c7,d6,d7,f,f1,g4,g9,j,j6,n,q,u,x,y]};{linarith only[F,X,a0,a5,b3,b7,y]}};{rcases D with D|D|D<;>linarith only[B,D,G,W,a3,a8,c,c9,d7,d8,f,j,j1,n,p,x]}};{linarith only[F,G,I,J,N,U,a0,a8,b0,c,c2,c7,e8,f,p,u,y]}}}
       ·rcases b2 with b2|b2
        {rcases P with P|P;{rcases d0 with d0|d0;{linarith only[I,K,N,P,X,a3,b2,c,c6,c9,d0,d6,e8,e9,f,j,n,q,r,u,y]};{rcases G with G|G;{rcases c0 with c0|c0<;>linarith only[F,G,I,M,N,X,a0,a3,a5,b3,c,c0,c9,d0,d6,f,f2,n,q,u,y]};{linarith only[F,G,I,N,P,U,a0,a8,b0,c,c2,e8,f,f1,p,u,y]}}};{rcases a1 with a1|a1;{rcases G with G|G;{rcases m9 with m9|m9<;>linarith only[B,F,G,P,S,X,a0,a1,a3,a5,a8,b2,c,c1,c3,e8,e9,f,f1,f2,g4,j8,m9,n,p,q,r,u,y]};{linarith only[F,G,I,N,P,U,a0,a1,c,c2,e8,f,f1,j,n,p,u,y]}};{rcases h with h|h|h<;>linarith only[B,F,J,P,U,X,a0,a1,a3,a5,b0,b2,c,c4,c7,d1,d6,d8,e9,f,h,j,j8,n,p,r,u,y]}}}
        {rcases f4 with f4|f4;{rcases G with G|G;{rcases d7 with d7|d7;{rcases k1 with k1|k1;{rcases e3 with e3|e3;{rcases l8 with l8|l8;{rcases h with h|h|h<;>linarith only[G,I,J,K,N,X,a0,a3,a5,a8,b2,c,c3,c4,c7,d7,d8,e3,f,f1,f2,f4,f9,h,j,k1,l8,n,q,q3,r,u,y]};{linarith only[G,I,K,b2,c,c7,d1,d7,f,j8,k1,l8,q,u]}};{linarith only[G,I,K,N,X,b2,c,c7,c9,d1,d6,e3,f,g9,k1,n,q,u]}};{linarith only[F,a0,a3,a5,b6,k1,y]}};{linarith only[B,G,J,X,a3,a5,c,c4,c9,d7,f,f1,j,n,p]}};{linarith only[F,G,I,K,N,U,a8,b0,b2,b6,c,c2,e8,f,f1,f4,f9,p,u,y]}};{rcases G with G|G;{rcases k1 with k1|k1;{rcases e3 with e3|e3<;>linarith only[G,I,K,N,X,b2,c,c7,c9,d1,d6,e3,f,f4,g9,k1,n,q,u]};{linarith only[F,a0,a3,a5,b6,k1,y]}};{linarith only[F,G,K,N,U,a8,b0,b2,b6,c,c2,e8,f,f1,f4,f9,g4,p,u,y]}}}
      {rcases b5 with b5|b5;{linarith only[B,F,I,N,a0,a3,a4,b5,c,c3,f,j,n,p,q,u,y]};{rcases c0 with c0|c0<;>linarith only[B,F,I,M,N,W,a0,a3,a4,b3,b5,c,c0,e8,f,j,n,p,q,u,y]}}
     {rcases c0 with c0|c0;{rcases h with h|h|h<;>linarith only[I,N,a0,a2,b0,b3,c0,c3,e8,f1,g4,h,q,t,y]};{linarith only[F,I,M,X,a0,a5,a8,b0,c,c0,c1,c3,c9,d6,e8,f,g9,n,q,u,y]}}
    ·rcases e8 with e8|e8
     ·rcases a3 with a3|a3
      ·rcases J with J|J
       {rcases G with G|G;{rcases x with x|x;{linarith only[G,c6,x]};{rcases d7 with d7|d7;{rcases b7 with b7|b7;{rcases j6 with j6|j6<;>linarith only[G,J,M,N,a0,a3,b7,c,c1,c4,c7,d6,d7,f,f1,g4,g9,j,j6,n,q,u,x,y]};{linarith only[B,F,I,J,S,a0,a3,b3,b7,c,c1,d6,e8,f,h6,p,q,u,y]}};{rcases D with D|D|D<;>linarith only[B,D,G,W,a3,a8,c,c9,d7,d8,f,j,j1,n,p,x]}}};{linarith only[F,G,I,J,N,U,a0,a8,b0,c,c2,c7,e8,f,p,u,y]}}
       {rcases b2 with b2|b2;{rcases Q with Q|Q;{rcases e6 with e6|e6;{rcases h with h|h|h;{linarith only[a2,a3,e6,h,n]};{linarith only[N,Q,e6,e8,h,u,y]};{rcases G with G|G;{linarith only[G,a3,e6,n]};{rcases P with P|P<;>linarith only[F,G,I,N,P,Q,a0,b0,b2,c,c2,c3,e8,e9,f,h,j,n,p,r,u,y]}}};{rcases G with G|G;{rcases b1 with b1|b1;{rcases b7 with b7|b7<;>linarith only[B,F,G,I,M,N,a0,a3,b1,b3,b7,c,c7,c9,d1,f,g9,j8,p,q,u,y]};{linarith only[J,Q,X,a3,a5,b1,c,c1,e6,f,f2,g9,j,n,p,q,y]}};{linarith only[E,F,G,J,N,U,X,a5,c,c7,e6,e8,f,j,p,u,y]}}};{linarith only[B,F,I,Q,U,a0,a3,a8,b2,c,c1,c2,e9,f,h6,j,n,p,r,u,y]}};{rcases Q with Q|Q;{rcases e6 with e6|e6;{rcases h with h|h|h;{linarith only[a2,a3,e6,h,n]};{linarith only[N,Q,e6,e8,h,u,y]};{rcases a1 with a1|a1;{rcases P with P|P<;>linarith only[F,P,a1,a3,e8,h,y]};{linarith only[a1,a3,b0,e6,n]}}};{rcases G with G|G;{rcases b1 with b1|b1;{rcases e0 with e0|e0<;>linarith only[B,F,G,I,K,a0,a5,b1,b2,b6,c,c9,d1,e0,f,g9,j8,q,u,y]};{linarith only[J,Q,X,a3,a5,b1,c,c1,e6,f,f2,g9,j,n,p,q,y]}};{linarith only[E,F,G,J,S,U,X,a5,c,c7,e6,e8,f,g7,h0,j,p,y]}}};{linarith only[F,I,Q,U,a0,a3,a8,b0,c,c2,f,f1,j,n,p,y]}}}
      {rcases b5 with b5|b5;{linarith only[B,F,N,a0,a3,a4,b5,c,c3,f,g4,j,n,p,q,u,y]};{rcases c0 with c0|c0<;>linarith only[B,F,I,M,N,W,a0,a3,a4,b3,b5,c,c0,e8,f,g4,j,n,p,q,u,y]}}
     {rcases P with P|P;{rcases b4 with b4|b4;{rcases x with x|x;{linarith only[b4,c3,g7,h0,x]};{rcases d0 with d0|d0;{linarith only[I,K,N,P,a0,b0,c,c2,d0,e8,f,f1,j,n,p,q,u,x,y]};{rcases c0 with c0|c0<;>linarith only[B,F,I,M,N,a0,a5,b3,b4,c,c0,c1,d0,d6,f,g0,g7,g9,q,u,y]}}};{linarith only[F,I,N,P,a0,b0,b4,c,c2,c3,e8,f,j,n,p,q,u,y]}};{rcases Q with Q|Q;{rcases b1 with b1|b1;{rcases h with h|h|h;{linarith only[B,F,a0,a2,b1,c3,e8,g0,g4,g7,h,q,y]};{rcases b9 with b9|b9|b9|b9|b9<;>linarith only[B,F,I,N,a0,a8,b0,b1,b9,c,c2,e8,f,f5,g0,g7,h,h0,j,n,p,u,y]};{linarith only[F,I,N,P,a0,b0,b1,c,c2,c3,e8,f,h,j,p,q,u,y]}};{rcases h with h|h|h;{rcases c0 with c0|c0<;>linarith only[F,I,M,N,W,a0,a2,a8,b1,b3,c,c0,c3,d8,e8,f,f1,f2,f5,h,q,u,y]};{linarith only[Q,b0,b1,f2,h,q,t]};{linarith only[F,I,N,P,a0,b0,c,c2,c3,e8,f,h,j,n,p,q,u,y]}}};{linarith only[F,I,N,Q,a0,a8,b0,c,c2,e8,f,f1,j,n,p,q,u,y]}}}
   ·rcases d0 with d0|d0
    ·rcases a7 with a7|a7|a7
     {rcases x with x|x;{linarith only[E,I,K,a7,c,c3,c6,d0,g7,h0,j,n,p,q,x]};{rcases h with h|h|h;{rcases h7 with h7|h7;{rcases h5 with h5|h5;{rcases e5 with e5|e5<;>linarith only[B,I,K,M,N,a4,a7,c,d0,e5,f,f5,h0,h5,h7,j,n,p,q,x,y]};{linarith only[B,S,a4,c,f,h5,j,n,p,q,x]}};{linarith only[B,I,K,a8,b3,c,c7,d0,d8,f,h,h7,n,p,q,u,x]}};{rcases b2 with b2|b2;{rcases h7 with h7|h7;{rcases h5 with h5|h5<;>linarith only[B,E,M,N,S,U,a4,a7,b2,c,c4,e9,f,f5,g7,h,h5,h7,j,n,p,q,r,t,y]};{linarith only[B,I,K,M,b3,c,c7,d0,f,f1,h,h7,j,n,q,u]}};{linarith only[B,I,K,b2,b6,c,c7,d0,f,f1,h,j,n,p,q,u]}};{linarith only[B,I,K,c,d0,f,h,j,n,p,q,x]}}}
     {rcases d4 with d4|d4;{linarith only[a7,b0,c6,d4,q,t]};{rcases h with h|h|h;{rcases P with P|P;{rcases e5 with e5|e5<;>linarith only[B,I,K,N,P,a4,a8,c,c2,c3,d0,d8,e5,f,f1,f5,h,n,p,q,u,y]};{rcases b1 with b1|b1;{linarith only[B,I,K,N,a2,a7,b1,c,c1,c3,c9,d0,f,h,j,j8,n,p,u,y]};{rcases e3 with e3|e3<;>linarith only[I,K,N,P,a2,a8,b1,c,c3,d0,d5,d8,e3,f,f1,f2,h,j,n,p,q,r,u]}}};{rcases g5 with g5|g5;{rcases h7 with h7|h7;{rcases d2 with d2|d2<;>linarith only[B,M,N,U,a0,a7,b0,c,c2,c4,d2,f,f1,f5,g5,g7,h,h7,j,n,p,q,r,t,y]};{linarith only[B,I,K,b3,c,c7,d0,f,f1,h,h7,j,n,p,q,u]}};{linarith only[B,I,K,c,c7,d0,f,f1,g5,h,j,n,p,q,u]}};{linarith only[B,I,K,c,c3,d0,d4,f,h,j,n,p,q]}}}
     ·linarith only[B,E,I,K,N,a7,c,c3,d0,f,f5,h0,j,n,p,q,u,y]
    ·rcases J with J|J
     ·rcases x with x|x
      ·linarith only[J,c3,g7,h0,x]
      ·rcases b7 with b7|b7
       {rcases f3 with f3|f3;{rcases e3 with e3|e3;{rcases f4 with f4|f4;{rcases a6 with a6|a6;{rcases b2 with b2|b2;{rcases a1 with a1|a1;{rcases C with C|C|C;{rcases a3 with a3|a3;{rcases G with G|G;{rcases k8 with k8|k8<;>linarith only[B,G,a0,a1,a3,b2,c7,e9,f1,f2,f3,f4,f9,k8,n,u,x,y]};{linarith only[C,E,G,J,M,S,U,a8,b2,b3,c,c7,e9,g7,h0,n,r,u]}};{linarith only[B,C,E,J,M,N,U,a3,a4,b2,b7,c,e3,e9,j,n,r,t,u]}};{rcases b1 with b1|b1;{rcases a7 with a7|a7|a7;{rcases n1 with n1|n1;{rcases G with G|G;{rcases k8 with k8|k8<;>linarith only[E,G,S,a0,b1,b2,c7,e9,f3,f4,k8,n1,u,y]};{linarith only[E,G,J,U,a6,a7,a8,b2,c,d6,e9,f5,f8,g7,h0,n,p,r,u,y]}};{linarith only[B,C,J,M,N,a1,b1,b7,c,c9,f,f4,f5,f9,j,n1,p,u,y]}};{rcases a9 with a9|a9;{linarith only[B,C,M,N,a9,b0,b1,b7,c2,f1,f3,f5,t,x,y]};{rcases h3 with h3|h3<;>linarith only[B,C,J,N,a0,a1,a6,a7,a9,b0,b1,b2,c,c2,c7,c9,e9,f,f3,f4,f5,f8,f9,h3,j,t,u,y]}};{linarith only[B,C,E,J,M,N,U,a1,a6,a7,b7,c,f,f4,f5,f8,f9,j,u,y]}};{linarith only[C,M,N,a1,a6,b0,b1,b7,c,f,f1,f2,f4,f5,f8,f9,j,q,u,x,y]}};{linarith only[B,C,E,J,M,N,U,a1,b7,c,f,f4,f5,f9,j,n,p,u,y]}};{linarith only[B,E,J,M,N,U,a1,a6,b7,c,c7,e3,f,f8,j,n,r,u]}};{linarith only[M,b2,b6,b7,d0,f3]}};{linarith only[M,a6,b6,b7,d0,f3]}};{linarith only[M,N,b7,e3,f3,f4]}};{linarith only[M,N,b7,e3,f3]}};{linarith only[B,J,N,U,c,c1,f,f3,f5,g0,g7,g9,h6,j,q,u,y]}}
       ·linarith only[F,a0,b3,b7,u,y]
     ·rcases d3 with d3|d3
      ·rcases b4 with b4|b4
       {rcases h with h|h|h;{rcases a3 with a3|a3;{rcases c0 with c0|c0;{rcases P with P|P<;>linarith only[J,N,P,S,W,a0,a2,a3,a5,b3,c0,c4,d0,d8,f1,f5,h,n,y]};{linarith only[B,F,M,U,W,a8,b4,c,c0,c1,d3,d6,f,f7,g0,h6,q,r,u,y]}};{rcases e5 with e5|e5<;>linarith only[B,N,U,a3,a4,b4,c,c1,d3,e5,f,f5,f7,h6,j,n,p,r,t,u,y]}};{rcases Q with Q|Q;{rcases n0 with n0|n0;{rcases f3 with f3|f3;{rcases L with L|L;{rcases a7 with a7|a7|a7;{linarith only[E,L,N,U,a7,a8,b0,b4,c,c1,c7,g7,g9,h0,n,p,u,y]};{rcases b9 with b9|b9|b9|b9|b9<;>linarith only[E,J,L,M,Q,a5,a7,a8,b0,b3,b4,b9,c,c7,d0,h,n,q,t]};{linarith only[L,a7,b0,h0,t]}};{linarith only[E,J,L,M,N,Q,S,a5,c,d0,f,f3,f5,g7,h,j,n0,u,y]}};{linarith only[E,J,N,Q,a5,a8,b4,c,c1,d0,d3,d6,f,f3,f5,f7,g7,h6,n,r,u,y]}};{linarith only[B,E,F,Q,a0,a4,b3,c,d3,f,f7,h,j,n0,p,r,t,u,y]}};{linarith only[B,N,Q,U,a8,b4,c,c1,d3,f,f7,h6,j,n,p,r,t,u,y]}};{linarith only[b4,h]}}
       ·rcases P with P|P
        {rcases h with h|h|h;{rcases d4 with d4|d4;{linarith only[S,a2,c6,d4,h,q]};{rcases j3 with j3|j3;{linarith only[E,F,N,P,a4,b4,c,d4,d8,f,f2,h,j,j3,p,q,u,y]};{rcases e7 with e7|e7;{linarith only[c1,d4,e7,j3]};{rcases b5 with b5|b5;{linarith only[a2,b5,h,j3]};{rcases m0 with m0|m0;{rcases f0 with f0|f0|f0;{linarith only[e7,f0]};{linarith only[B,M,N,W,a2,a5,b4,b5,c,c1,d0,e7,f,f0,f7,g4,h,j,m0,n,q,r,t,y]};{rcases e5 with e5|e5<;>linarith only[B,E,M,N,P,U,a2,b5,c,d8,e5,e7,f,f0,f7,h,j,m0,n,q,r,t,u,y]}};{linarith only[F,a0,b3,d3,m0,u,y]}}}}}};{linarith only[b4,h]};{rcases L with L|L;{linarith only[F,L,P,a0,b0,b4,l3,n,t,y]};{rcases G with G|G;{rcases x with x|x;{linarith only[G,c6,x]};{rcases b2 with b2|b2;{linarith only[F,P,a0,b2,c,c9,d3,f,h,j,n,r,t,u,x,y]};{rcases c0 with c0|c0<;>linarith only[B,F,I,K,M,a0,b2,b3,b4,b6,c,c0,c4,c9,d0,d3,f,f7,h,j,n,r,t,u,x,y]}}};{rcases D with D|D|D;{linarith only[D,E,G,L,V,a2,c,c2,f,j,j1,p,q]};{rcases C with C|C|C;{rcases b2 with b2|b2<;>linarith only[C,E,F,G,I,K,L,P,S,a0,b2,b6,c,c2,c6,d3,f7,j,n,q,r,t,u,y]};{linarith only[C,D,E,F,G,L,S,V,a0,a2,b4,c,c6,f,j,p,q,y]};{linarith only[C,D,E,G,L,S,V,a2,c,d3,f,f7,j,p,q,r,t]}};{linarith only[D,G,L,V,W,c,c2,d3,f,f7,j,p,q,r,t]}}}}}
        ·rcases g8 with g8|g8
         {rcases Q with Q|Q;{rcases c0 with c0|c0<;>linarith only[E,F,J,M,P,Q,S,U,V,W,a0,a5,b0,b3,b4,c,c0,c4,c9,d0,d6,f,g8,j,n,p,q,u,y]};{linarith only[B,F,Q,U,V,W,a0,b4,c,f,g8,j,n,p,q,y]}}
         ·rcases L with L|L
          ·linarith only[L,P,a0,b0,b4,l3,n,t]
          ·rcases b7 with b7|b7
           ·rcases C with C|C|C
            ·rcases h with h|h|h
             {rcases b5 with b5|b5;{linarith only[C,E,J,M,N,P,S,a5,b4,b5,b7,c,c6,d0,d8,f,h,j,q,u,y]};{rcases d4 with d4|d4;{linarith only[S,a2,c6,d4,h,q]};{rcases d9 with d9|d9;{linarith only[B,J,M,N,W,a5,b4,b5,b7,c,d0,d3,d9,f,f7,h,j,n,p,q,r,t,y]};{rcases e7 with e7|e7;{linarith only[C,E,M,N,P,S,W,a4,b7,c,c1,d4,d8,d9,e7,h,j,p,q,u,y]};{rcases h5 with h5|h5;{rcases f0 with f0|f0|f0;{linarith only[e7,f0]};{linarith only[B,C,F,I,M,N,W,a2,b7,c,c1,c6,d3,d4,d9,e7,f0,f7,j,q,r,t,u,y]};{rcases x with x|x;{linarith only[a2,c6,h,x]};{rcases a6 with a6|a6;{rcases e5 with e5|e5;{rcases b2 with b2|b2;{rcases p5 with p5|p5;{rcases g6 with g6|g6;{rcases Q with Q|Q<;>linarith only[E,P,Q,U,a2,a4,a6,b2,b4,b5,c,c1,d3,e5,e7,f,f0,f8,g6,h,h5,j,n,r,t,u,y]};{linarith only[B,C,J,M,P,U,a4,a5,b2,b5,b6,c,d3,e5,e9,g6,j,n,p5,q,r]}};{linarith only[B,C,I,K,M,W,a2,b3,b7,c,d9,e5,e7,f0,h,j,p5,q,q1,u,x]}};{linarith only[B,C,I,K,N,U,a2,b2,b5,b6,c,d3,d9,e5,e7,f0,f7,h,j,n,q,r,t,u,y]}};{linarith only[B,C,M,N,S,U,b5,b7,c,d3,e5,e7,f,f0,f7,j,n,r,t,u,y]}};{linarith only[C,E,I,K,S,W,a2,a6,b6,c,d3,d9,e7,f,f0,f7,j,n,q,r,t,u]}}}};{linarith only[B,S,a4,c,d4,f,h5,j,n,p,q]}}}}}}
             ·linarith only[b4,h]
             {rcases e3 with e3|e3;{rcases G with G|G;{rcases x with x|x<;>linarith only[B,E,G,M,N,a0,b7,c,c6,e3,f,h,j,n,p,r,t,x,y]};{linarith only[C,E,G,L,M,N,S,b7,c,e3,j,n,p,q,r,t]}};{linarith only[C,M,N,b7,c,c6,c9,d3,e3,f,f7,h,j,n,r,t]}}
            ·linarith only[C,E,J,L,M,N,P,S,V,a0,a5,b4,b7,c,c9,d0,d8,f,g8,j,n,q,y]
            ·linarith only[C,E,M,N,S,V,a0,a2,a4,b4,b7,c,c6,d3,f,f7,g8,j,p,q,r,t,y]
           ·linarith only[F,a0,b3,b7,u,y]
      ·rcases L with L|L
       ·linarith only[L,W,b0,d3,e9,f9,g0]
       ·rcases b4 with b4|b4
        {rcases c0 with c0|c0;{rcases e3 with e3|e3<;>linarith only[F,N,b3,c0,d3,e3,e9]};{linarith only[B,F,M,N,U,b4,c,c0,c1,f,g0,g7,g9,h6,j,q,u,y]}}
        ·rcases D with D|D|D
         ·linarith only[D,E,F,J,S,V,a0,a4,a5,b0,b4,c,d0,d3,e9,f,f9,j,p,q,y]
         ·rcases C with C|C|C
          ·rcases j7 with j7|j7
           ·linarith only[D,E,F,J,S,V,a0,a5,b0,b4,c,d0,d3,d8,e9,f,f9,j,j7,l2,p,q,y]
           ·rcases b7 with b7|b7
            ·rcases e3 with e3|e3
             ·linarith only[F,d3,e3,e9]
             ·rcases e0 with e0|e0
              ·linarith only[C,I,K,M,N,W,b4,b7,c,c6,c9,e0,e3,f,j,j7,n,q,q1,u]
              ·rcases d2 with d2|d2
               ·rcases n8 with n8|n8
                ·linarith only[C,E,J,M,N,S,a5,b4,b6,b7,c,c4,d3,e0,e3,e9,j,n,n8,q,r,t]
                ·rcases l1 with l1|l1
                 ·rcases p7 with p7|p7
                  ·linarith only[C,J,M,S,a5,b0,b4,b6,b7,c,c4,c9,d3,e0,e1,f2,f9,l1,n,n8,p7,q]
                  ·rcases g6 with g6|g6
                   {rcases h with h|h|h;{rcases m1 with m1|m1;{linarith only[I,K,N,a2,b4,c6,e3,g3,g6,h,l1,m1,q,u]};{rcases m4 with m4|m4;{linarith only[b4,m4]};{rcases e5 with e5|e5;{linarith only[D,F,V,a0,a2,d2,e5,g3,g6,h,l1,y]};{rcases d4 with d4|d4;{linarith only[S,a2,c6,d4,h,q]};{rcases j2 with j2|j2;{linarith only[J,W,a2,a5,b4,d2,e5,e9,g6,h,j2,m1,r,t]};{rcases p6 with p6|p6;{linarith only[C,E,F,J,M,N,S,a4,a5,b4,b7,c,d4,d8,e9,f9,h,j,m1,p6,q,u,y]};{rcases h8 with h8|h8;{linarith only[J,S,W,a2,a5,b4,d3,d8,e5,f9,h,h8,j2,m1]};{rcases b2 with b2|b2;{linarith only[B,C,S,U,W,a0,a4,b2,c,e5,j,j2,n,p6,r,t,u]};{rcases k9 with k9|k9;{linarith only[C,E,J,S,U,W,a2,a5,b2,b6,b7,c,e5,h,h8,j,k9,l4,m4,n]};{rcases m7 with m7|m7<;>linarith only[B,C,I,K,W,a4,b2,b6,c,d4,e5,f,g0,g6,j,k9,m7,n,q,u]}}}}}}}}}};{linarith only[b4,h]};{rcases b2 with b2|b2;{linarith only[C,E,F,M,a0,b2,b7,c,c6,d2,e9,g3,g6,h,j,l1,n,r,t,u,y]};{rcases h2 with h2|h2<;>linarith only[C,E,F,I,K,N,b2,b4,b6,b7,c,c1,c6,e3,f,g3,g6,h,h2,j,j8,l1,l4,n,p7,u,y]}}}
                   ·rcases l5 with l5|l5
                    ·linarith only[f2,g6,l5]
                    {rcases x with x|x;{linarith only[a2,c3,g6,l2,q,x]};{rcases j2 with j2|j2;{linarith only[B,C,J,M,N,a0,a5,b6,b7,c,e0,e3,e9,f,j,j2,l5,n,r,t,x,y]};{rcases k7 with k7|k7;{rcases g5 with g5|g5;{linarith only[B,C,F,a0,a8,b4,b7,c,c9,d3,g5,j,j2,k7,l4,l5,n,q,r,y]};{rcases e2 with e2|e2;{linarith only[B,C,I,K,b4,b7,c,e2,g5,g6,j,l4,n,q,x]};{rcases j4 with j4|j4;{rcases b5 with b5|b5;{linarith only[B,F,M,N,b0,b4,b5,b7,c,e2,f,f7,f9,g3,j,j2,j4,l1,q,u,y]};{rcases k3 with k3|k3;{rcases p4 with p4|p4;{rcases h2 with h2|h2;{linarith only[C,F,I,K,W,b4,b5,b6,c,c2,c3,e1,e2,g5,h2,j,k3,n,q,u,y]};{rcases b2 with b2|b2<;>linarith only[B,C,F,U,W,a4,a8,b2,b5,c,e1,e2,e9,g0,h2,j,j2,k3,k7,l2,l5,n,p4,q,r,u,y]}};{linarith only[B,C,F,I,K,a2,b7,c,e1,e2,f,f5,g5,g7,j,k3,l4,n,p4,q,y]}};{linarith only[B,F,I,K,M,U,W,a4,b4,b5,b7,c,e2,f,g3,g5,j,k3,n,u,y]}}};{linarith only[C,I,K,M,b4,b7,c,c2,c3,c4,f,f7,g5,j,j4,k7,n,q]}}}};{rcases e5 with e5|e5;{linarith only[B,D,F,M,V,W,a0,a4,b7,c,c4,d2,d3,d8,e5,f,f9,j,j2,k7,q,x,y]};{rcases n6 with n6|n6;{rcases m6 with m6|m6;{linarith only[e9,f2,j2,k7,m6]};{rcases g5 with g5|g5;{linarith only[B,C,W,c,d3,e5,f,g5,j,j2,k7,l5,n,q,r,t,u,x]};{rcases k3 with k3|k3<;>linarith only[B,C,I,K,W,a4,b4,c,c2,c3,d5,e1,e3,e5,e9,f,g3,g5,j,k3,k7,m6,n,n6,q,r,t,u,x]}}};{linarith only[B,M,N,U,a4,b7,c,e3,f,g6,j,n,n6,u,y]}}}}}}
                 ·linarith only[C,E,J,M,S,a4,a5,b4,b6,b7,c,c4,d2,e0,e1,l1,n,q]
               ·linarith only[E,M,N,S,a4,b7,c,d2,e3,f,j,n,q]
            ·linarith only[F,a0,b3,b7,u,y]
          ·linarith only[C,D,E,F,J,S,V,a0,a5,b0,b4,c,d0,d3,d8,e9,f,f9,j,l2,p,q,y]
          ·rcases g5 with g5|g5<;>linarith only[C,D,E,F,I,K,V,a0,a2,a4,b4,c,c6,d3,d8,e9,f,f2,g5,j,q,r,t,u,y]
         {rcases C with C|C|C;{rcases h with h|h|h;{linarith only[B,C,D,F,V,W,a0,b4,c,c3,c6,d3,d8,e9,f,f9,h,j,p,q,y]};{linarith only[b4,h]};{rcases b2 with b2|b2;{linarith only[C,D,F,V,W,a0,b2,b4,c,c6,c9,d3,e9,f,h,j,n,q,u,y]};{rcases x with x|x;{linarith only[C,D,E,F,I,K,L,V,W,a0,b2,b6,c,c3,c6,h,j,q,u,x,y]};{rcases c0 with c0|c0<;>linarith only[B,D,F,M,N,V,W,a0,b2,b3,b4,b6,c,c0,d0,f,h,j,n,q,u,x,y]}}}};{linarith only[C,D,E,F,J,S,V,a0,a4,a5,b0,b4,c,d0,d3,e9,f,f9,j,p,q,y]};{linarith only[B,C,D,F,J,V,a0,a5,b0,b4,c,c6,d0,d3,e9,f,f9,h0,j,p,q,y]}}
 ·rcases b8 with b8|b8
  ·rcases a6 with a6|a6
   ·rcases A with A|A
    ·rcases a9 with a9|a9
     {rcases x with x|x;{linarith only[A,W,a9,b0,c3,g0,q,r,t,x]};{rcases a1 with a1|a1;{rcases k4 with k4|k4;{linarith only[B,K,a1,a6,a8,a9,b8,c,c1,c7,f,f8,g4,k4,n,p,q,u,x,y]};{rcases h with h|h|h;{rcases a3 with a3|a3;{linarith only[A,B,a2,a3,a8,a9,c,f,h,n,p,q,r,t,x]};{rcases g1 with g1|g1;{linarith only[A,a3,a4,a6,a9,b8,c,c1,c2,f,f8,g1,j,n,q,r,t,u,x,y]};{rcases J with J|J;{linarith only[A,J,U,a3,a4,a6,a8,a9,b8,c,c1,c2,f,f8,g1,r,t,u,y]};{rcases X with X|X<;>linarith only[A,J,U,X,a2,a5,a6,a9,b8,c,c1,c2,c4,f,g1,h,j,n,p,r,t,y]}}}};{linarith only[A,B,F,U,a6,a8,a9,b8,c,c1,c7,f,f8,h,n,p,r,t,u,y]};{rcases L with L|L;{linarith only[L,a8,b0,c,c9,d6,f,h,n,p,t,x]};{rcases D with D|D|D;{linarith only[D,L,V,a1,a2,a8,a9,c,c2,f,h,j1,n,p,x]};{rcases C with C|C|C;{rcases g1 with g1|g1;{linarith only[C,a1,a6,a8,a9,b8,c,c1,c2,f,f8,g1,h,n,p,q,u,x,y]};{rcases k5 with k5|k5<;>rcases J with J|J<;>linarith only[A,C,J,a6,a9,b8,c,c1,c2,g1,h,j,k5,n,p,r,t,u]}};{linarith only[A,C,D,L,V,a2,a8,a9,c,c2,f,h,j,j1,p,r,x]};{linarith only[A,B,C,D,V,a2,a9,c,f,h,j,j1,p,r,t,x]}};{rcases C with C|C|C;{rcases J with J|J;{linarith only[J,h]};{rcases X with X|X<;>linarith only[A,B,C,D,J,V,W,X,a5,a6,a8,a9,b8,c,c1,c4,f8,h,j,k4,q,r,t,y]}};{linarith only[B,C,D,V,a1,a8,c,f,h,n,p,q,x]};{linarith only[B,C,D,V,a1,a8,c,f,h,p,q,x]}}}}}};{linarith only[A,a1,a9,b0,c,c2,c7,f,j,n,p,q,r]}}}
     ·rcases f4 with f4|f4
      ·linarith only[A,F,f4]
      ·rcases L with L|L
       ·linarith only[L,S,a9,b0,c7,f4,f9]
       ·rcases Q with Q|Q
        ·rcases h with h|h|h
         {rcases d4 with d4|d4;{linarith only[a2,d4,h,l3]};{rcases k2 with k2|k2;{rcases D with D|D|D;{linarith only[D,V,a2,a9,b3,c,d4,d8,f,f2,f4,f9,h,j,k2,p,q]};{rcases d9 with d9|d9;{linarith only[D,V,a4,a9,b3,c,d4,d8,d9,f,f2,f4,f9,h,j,k2,p,q]};{rcases d2 with d2|d2;{linarith only[A,B,W,a2,c,c3,d2,d9,f,h,j,n,p,q,r,t]};{rcases h9 with h9|h9;{rcases b1 with b1|b1;{rcases f3 with f3|f3;{rcases x with x|x;{linarith only[a2,c6,h,x]};{rcases e2 with e2|e2;{rcases j5 with j5|j5<;>linarith only[A,B,M,S,a2,b1,b3,d2,d8,e2,f3,f4,f9,g3,h,h9,j5,n,r,t,x]};{linarith only[E,Q,S,a4,c,d2,e2,f,j,n,p]}}};{linarith only[E,S,a4,c,d2,f,f3,j,n,q]}};{linarith only[a4,b1,c,d2,f,f2,j,n,p,q]}};{linarith only[E,S,a4,c,e1,f,h9,n,p,q]}}}};{rcases d9 with d9|d9<;>linarith only[A,B,D,S,V,W,a2,a4,a9,b3,c,d4,d8,d9,f,f2,f4,f9,h,j,k2,p,q,r,t]}};{linarith only[E,L,M,Q,a4,a9,c,c9,d8,f,f4,f9,h,k2]}}}
         ·linarith only[A,E,F,L,Q,W,a6,a8,c,d1,d6,f,f8,g0,g9,h,r,u]
         {rcases G with G|G;{rcases b1 with b1|b1;{rcases e6 with e6|e6;{rcases D with D|D|D;{linarith only[B,D,G,V,b1,c,c9,e6,f,h,n,p]};{rcases j7 with j7|j7;{linarith only[D,G,V,a2,e6,j7]};{rcases a3 with a3|a3;{linarith only[G,W,a3,j7]};{rcases x with x|x;{linarith only[G,c6,x]};{rcases c8 with c8|c8;{rcases d2 with d2|d2<;>linarith only[A,B,E,G,a4,b1,c,c2,c8,d2,e1,f,h,j,n,p,r,t,x]};{linarith only[E,S,a3,a4,c,c8,f,g3,h,j,n,p,x]}}}}};{rcases g6 with g6|g6<;>linarith only[A,B,D,E,G,V,W,a9,b1,c,c3,c6,e6,f,g6,h,j,p,r,t]}};{linarith only[G,b1,c,c6,c9,d1,e6,f,f2,h,j8,p]}};{linarith only[a4,a9,b1,c,f,f2,j,n,p,q]}};{rcases D with D|D|D;{linarith only[A,D,E,G,L,V,a9,c,f,j,p,q,r,t]};{rcases C with C|C|C;{rcases j5 with j5|j5<;>linarith only[A,C,D,E,G,L,M,S,V,W,a2,a9,b0,b3,c,f4,f9,h,j,j5,l3,p,q,r,t]};{linarith only[C,D,E,G,L,S,V,a2,a9,c,f,h,j,l3,p]};{linarith only[C,D,E,G,S,V,a2,a9,c,f,j,p,q]}};{linarith only[A,D,E,G,L,V,W,a9,c,f,j,p,q,r,t]}}}
        {rcases D with D|D|D;{linarith only[B,D,Q,U,V,a4,a9,c,d6,f,j,n,p]};{rcases h with h|h|h;{rcases d9 with d9|d9<;>linarith only[A,D,E,Q,S,U,V,W,a2,a4,a8,a9,c,d8,d9,f,f4,f9,h,j,n,p,r,t]};{linarith only[E,F,Q,U,a4,a6,a9,b8,c,c1,d6,f,f8,h,n,p,u,y]};{linarith only[A,E,Q,a4,a8,a9,c,f,h,j,n,p,r,t]}};{linarith only[B,D,Q,U,V,W,a4,a9,c,d6,f,j,n,p]}}
    ·linarith only[A,F]
   ·rcases A with A|A
    ·rcases L with L|L
     {rcases e6 with e6|e6;{rcases a7 with a7|a7|a7;{rcases h with h|h|h;{linarith only[L,a2,c7,h]};{linarith only[A,E,I,K,L,W,a6,a7,a8,b6,c,c7,g0,h,n,p,q,r,u]};{rcases a9 with a9|a9;{linarith only[A,L,a7,a8,a9,b0,c,c9,h,n,p,q,r,t]};{rcases P with P|P<;>linarith only[L,P,S,a9,b0,b8,c1,e6,h,l3,n]}}};{rcases d4 with d4|d4;{linarith only[a7,b0,c6,d4,q,t]};{rcases x with x|x;{linarith only[c3,d4,x]};{rcases e0 with e0|e0;{linarith only[I,K,L,a6,a8,b0,c,c2,e0,e6,f,n,p,q,u,x]};{rcases h with h|h|h;{linarith only[L,a2,c7,h]};{rcases b9 with b9|b9|b9|b9|b9<;>linarith only[A,B,E,I,K,L,U,W,a6,a7,a8,b0,b6,b9,c,c2,c7,d6,e0,f,g0,h,n,p,q,r,u]};{linarith only[L,a8,b0,c,c9,d6,f,h,n,p,t,x]}}}}};{linarith only[L,a7,b0,h0,t]}};{linarith only[E,L,S,c,c7,d6,e6,f,p,q]}}
     ·rcases j3 with j3|j3
      ·rcases G with G|G
       ·rcases x with x|x
        ·linarith only[G,c6,x]
        ·rcases e2 with e2|e2
         {rcases k2 with k2|k2;{rcases b4 with b4|b4;{linarith only[A,G,I,K,S,a6,a8,b3,b4,b6,c,f,f2,k2,n,q,r,t,u,x]};{rcases d2 with d2|d2;{linarith only[A,G,b3,d2,e2,f2,k2,n,q,r,t,x]};{rcases h with h|h|h;{rcases P with P|P;{rcases c8 with c8|c8;{rcases f6 with f6|f6;{linarith only[E,S,a4,c,d2,e1,f,f6,n,p,q]};{rcases j5 with j5|j5;{rcases h5 with h5|h5<;>linarith only[A,B,G,M,S,a4,c,e1,f,g3,h5,j5,n,p,q,r,t,x]};{linarith only[B,P,a4,b3,c,c8,d2,d8,e1,e2,f,f6,h,j5,p,q]}}};{linarith only[E,P,S,a4,c,c8,d2,d8,e1,f,g3,h,p,q]}};{linarith only[A,F,P,d5,r]}};{linarith only[b4,h]};{linarith only[e2,h,x]}}}};{linarith only[B,M,c,c7,c9,d6,e2,f,k2,q]}}
         ·rcases f6 with f6|f6
          {rcases a9 with a9|a9;{linarith only[A,B,G,a8,a9,c,e1,e2,f,f6,n,p,q,r,t]};{rcases Q with Q|Q<;>linarith only[A,E,Q,U,a4,a9,c,c9,d6,e1,e2,f,f6,n,p,r,t]}}
          ·rcases a1 with a1|a1
           ·rcases b7 with b7|b7
            ·linarith only[A,B,I,K,M,U,a1,a6,a8,b6,b7,c,e2,f,j,n,q,r,u]
            {rcases k4 with k4|k4;{linarith only[B,I,K,a1,a8,b3,b7,c,e2,f,k4,n,p,q,u,x]};{rcases e6 with e6|e6;{rcases J with J|J;{linarith only[A,G,I,J,K,U,a6,a8,b6,c,c2,e6,f,k4,n,r,t,u]};{rcases a3 with a3|a3;{linarith only[G,a3,e6,n]};{rcases n9 with n9|n9;{linarith only[A,a3,a4,c,f,f2,j,n,n9,p,q,r,t]};{rcases D with D|D|D;{linarith only[A,B,D,V,a2,a3,a4,c,e2,f,j,j1,p,q,r,t]};{rcases j4 with j4|j4;{linarith only[A,S,a3,j4]};{rcases h2 with h2|h2;{rcases a9 with a9|a9;{rcases X with X|X<;>linarith only[A,B,G,J,X,a5,a9,b8,c,c1,c4,f,j,k4,n,n9,p,r,t,y]};{linarith only[B,I,K,U,a3,a4,a6,a9,b6,c,e2,f,h2,j,n,p,u]}};{rcases Q with Q|Q;{rcases d2 with d2|d2;{rcases k5 with k5|k5;{rcases d9 with d9|d9;{rcases b1 with b1|b1;{rcases c8 with c8|c8<;>linarith only[B,D,J,Q,V,a3,a4,b1,b8,c,c1,c2,c8,d2,d9,e2,f,f6,g3,j,j4,k5,l2,p,r,t]};{linarith only[J,Q,a4,b1,b8,c,c1,e2,f,f2,j,k5,n,p]}};{linarith only[A,B,G,Q,W,a2,c,d2,d9,e2,f,j,n,p,r,t]}};{linarith only[A,B,G,J,Q,a6,c,d2,f,h2,j,k5,n,p,r,t,u]}};{linarith only[E,Q,S,a4,c,d2,e2,f,j,n,p]}};{rcases c8 with c8|c8<;>linarith only[A,B,E,G,Q,S,U,a3,a4,c,c8,e1,f,g3,j,n,p,r,t]}}}};{rcases X with X|X<;>linarith only[A,B,D,J,U,V,W,X,a3,a4,a5,b8,c,c1,c4,e2,f,j,k4,p,q,r,t,y]}}}}};{rcases Q with Q|Q<;>linarith only[E,Q,U,a1,a4,a8,c,c9,d6,e2,e6,f,n,p]}}}
           ·rcases h with h|h|h<;>linarith only[A,B,I,K,U,a1,a6,b6,c,c7,c9,d8,e2,f,h,j,n,p,r,u]
       {rcases D with D|D|D;{linarith only[A,D,G,L,V,c,c2,f,j,p,q,r,t]};{rcases C with C|C|C;{rcases c5 with c5|c5;{linarith only[A,C,E,G,I,K,L,a6,b3,b6,c,c2,c3,c5,j,n,q,r,t,u]};{rcases l9 with l9|l9;{rcases h with h|h|h;{linarith only[G,a2,h]};{linarith only[A,D,G,I,K,L,M,U,V,W,a2,a6,b6,c,c2,c5,f,h,j,r,t,u]};{rcases p1 with p1|p1;{rcases n5 with n5|n5;{rcases p3 with p3|p3;{linarith only[A,C,G,I,K,L,a6,c,c2,c3,j,n,p3,q,r,t,u]};{rcases m2 with m2|m2;{rcases p9 with p9|p9;{rcases X with X|X<;>rcases J with J|J<;>linarith only[A,C,E,G,J,L,M,S,U,X,a5,a6,a8,b6,c,c4,c5,h,j,l9,m2,n,p,p3,p9,q,r,t,u,y]};{linarith only[A,C,D,E,G,L,M,S,V,W,a2,c,j,l3,m2,p9,q,r,t]}};{linarith only[A,C,D,E,G,L,V,W,a2,b3,c,h,j,m2,n5,p,q,r,t]}}};{linarith only[A,C,E,G,L,b3,c,c6,j,l9,n5,p,p1,q,r,t]}};{linarith only[A,C,D,E,L,M,S,V,W,a2,b0,c,c6,j,l9,p1,q,r,t]}}};{linarith only[A,C,E,G,S,U,c,j,j3,l9,n,p,q,r,t]}}};{linarith only[A,C,D,E,G,L,S,V,a2,c,f,j,p,q,r,t]};{linarith only[A,C,D,E,G,L,S,V,a2,c,f,j,p,q,r,t]}};{linarith only[A,D,G,L,V,W,c,c2,f,j,p,q,r,t]}}
      {rcases D with D|D|D;{linarith only[A,D,E,L,S,V,b8,c,c1,c6,f,j,j3,p,q,r,t]};{rcases a7 with a7|a7|a7;{rcases j0 with j0|j0<;>linarith only[A,E,L,M,S,a7,b3,b8,c,c1,c3,c6,j,j0,j3,n,p,q,r,t]};{linarith only[a7,b0,b8,c1,c3,j3,q,t]};{linarith only[A,D,E,L,S,V,a2,a7,b8,c,c1,c6,f,j,j3,p,q,r,t]}};{linarith only[A,D,E,L,V,W,b8,c,c1,c6,f,f2,j,j3,p,q,r,t]}}
    ·linarith only[A,F]
  ·rcases d0 with d0|d0
   ·linarith only[F,I,K,b0,b8,c,c2,c3,d0,d1,d5,f,f1,j,n,p,q,t]
   ·rcases A with A|A
    ·rcases a6 with a6|a6
     ·rcases f6 with f6|f6
      {rcases b1 with b1|b1;{rcases f3 with f3|f3;{rcases a9 with a9|a9;{rcases b9 with b9|b9|b9|b9|b9<;>linarith only[A,B,W,a9,b0,b1,b9,c,c2,c9,e1,f6,g0,n,p,q,r,t]};{rcases a7 with a7|a7|a7;{rcases G with G|G;{rcases d7 with d7|d7;{rcases Q with Q|Q;{rcases j4 with j4|j4;{rcases l0 with l0|l0<;>linarith only[A,G,M,Q,S,b1,b3,b8,c,c1,c7,c9,d1,f,f3,g9,j4,j8,l0,n,p,q,q3]};{linarith only[a4,c,d7,e1,f,f6,j4,n,p,q,r,t]}};{linarith only[A,E,Q,U,a4,a8,c,d7,e1,f,f6,n,p,r,t]}};{linarith only[B,E,G,a9,c,c3,d7,e1,f,f6,n,p]}};{linarith only[E,G,S,a7,a9,c,e1,f6,n,p,q]}};{linarith only[B,a7,a9,b1,c,c3,e1,f,f6,n,p,q]};{rcases D with D|D|D<;>linarith only[A,B,D,E,S,U,V,a2,a4,a7,a9,b8,c,d1,e1,f,f5,f6,h0,p,q,r,t]}}};{linarith only[A,E,S,W,b0,c,e1,f,f3,f6,g0,n,q,r,t]}};{linarith only[A,W,b0,b1,c,e1,f,f2,f6,g0,n,p,q,r,t]}}
      ·rcases L with L|L
       {rcases e6 with e6|e6;{rcases h with h|h|h;{linarith only[L,a2,c7,h]};{rcases b9 with b9|b9|b9|b9|b9<;>linarith only[E,F,L,S,U,W,a6,a8,b0,b9,c,c1,c2,c7,d6,e6,f,f8,g0,h,h6,n,p,u,y]};{rcases f4 with f4|f4;{linarith only[A,F,f4]};{rcases a9 with a9|a9;{rcases x with x|x<;>linarith only[A,L,W,a8,a9,b0,c,c3,c9,d6,f,g0,h,n,p,q,r,t,x]};{linarith only[L,S,a9,b0,e6,f4,f9,n]}}}};{linarith only[E,L,S,c,c7,d6,e6,f,p,q]}}
       ·rcases a1 with a1|a1
        ·rcases x with x|x
         {rcases D with D|D|D;{linarith only[A,D,L,V,c,c3,c6,c9,f,j,p,q,r,t,x]};{rcases a7 with a7|a7|a7;{rcases p8 with p8|p8;{rcases e7 with e7|e7;{linarith only[E,L,S,a6,a7,c,c1,c6,e7,j,n,p,p8,q,u,x,y]};{rcases b5 with b5|b5<;>linarith only[A,E,F,W,a7,b0,b5,b8,c,c3,c6,d5,e7,j,n,p,q,r,t,x]}};{rcases j0 with j0|j0;{linarith only[A,D,E,M,S,V,W,a2,a7,b8,c,c6,d1,j,j0,p,q,r,t,x]};{rcases f0 with f0|f0|f0<;>linarith only[A,D,E,I,L,M,V,W,a2,a7,b3,c,c1,c2,c3,c6,d5,f0,f8,j,j0,p,p8,q,r,t,x]}}};{linarith only[a7,b0,c3,q,t,x]};{linarith only[A,D,E,L,S,V,a2,a7,c,c6,f,j,p,q,r,t,x]}};{linarith only[A,D,E,L,V,W,c,c3,c6,f,j,p,q,r,t,x]}}
         ·rcases k0 with k0|k0
          ·rcases G with G|G
           ·rcases a9 with a9|a9
            {rcases l6 with l6|l6;{rcases J with J|J;{linarith only[A,F,G,J,U,a6,a8,a9,c,c2,f,f8,l6,n,p,r,t,u]};{rcases X with X|X;{linarith only[A,B,F,G,J,U,X,a5,a6,a9,c,c4,f,f8,j,l6,n,p,r,t]};{rcases b5 with b5|b5<;>linarith only[A,B,F,G,J,U,W,X,a5,a9,b5,c,f,j,l6,n,p,r,t,y]}}};{linarith only[A,B,G,a8,a9,c,f,l6,n,p,q,r,t,x]}}
            {rcases P with P|P;{rcases b1 with b1|b1;{rcases n2 with n2|n2;{rcases d7 with d7|d7;{rcases h4 with h4|h4;{rcases j9 with j9|j9;{linarith only[P,e9,j9,r]};{rcases n7 with n7|n7<;>linarith only[A,E,G,a1,a9,d7,f6,f9,g3,h4,j9,n,n2,n7]}};{rcases h9 with h9|h9;{rcases f3 with f3|f3;{rcases k9 with k9|k9;{rcases J with J|J;{linarith only[A,F,J,S,U,a4,a6,b1,c,c1,f7,f8,h4,h6,j,k0,n,r,t,u,y]};{rcases c5 with c5|c5;{rcases Q with Q|Q<;>linarith only[A,G,J,Q,S,U,a4,a5,b1,b3,b6,c,c4,c5,f,f7,h4,j,k9,n,p,r,t]};{rcases a0 with a0|a0;{linarith only[A,I,a0,b1,b8,d1,f7,h4,r,t]};{rcases Q with Q|Q<;>linarith only[A,G,M,Q,S,U,a0,a4,b1,b8,c,c5,d1,d7,f,f7,g3,h4,h9,j,n,p,r,t,u]}}}};{linarith only[A,B,F,G,I,K,a6,b1,d7,f3,f8,g3,h9,k9,n,q1,r,t,u,x]}};{linarith only[A,B,S,b1,c,f,f3,f7,h4,j,n,q,r,t,x]}};{linarith only[E,S,a4,c,e1,f,h9,n,p,q]}}};{rcases p2 with p2|p2;{rcases c8 with c8|c8<;>linarith only[A,B,E,G,P,a1,a4,a9,b1,c,c2,c8,d7,f6,g3,j,k0,n,p,p2,r,t,x]};{linarith only[B,E,G,c,d7,f,j,n,p,p2,r,t,x]}}};{linarith only[S,U,a1,a4,a8,b8,c,c9,d1,f,h6,n2,p,q]}};{linarith only[a4,a9,b1,c,f,f2,j,n,p,q]}};{linarith only[A,F,P,d5,r]}}
           ·linarith only[A,E,G,L,U,c,j,k0,n,p,q,r,t,x]
          {rcases h with h|h|h;{linarith only[a2,f,h,k0]};{linarith only[A,E,F,L,U,a6,a8,c,c1,f,f8,h,h6,k0,r,t,u,y]};{rcases D with D|D|D;{linarith only[D,L,V,a2,c,c2,f,h,j,j1,k0,p,q,x]};{rcases C with C|C|C<;>linarith only[A,B,C,D,E,L,V,a2,c,c9,f,h,j,k0,p,r,t,x]};{linarith only[A,D,L,V,W,c,c2,f,j,k0,p,q,r,t]}}}
        ·rcases e4 with e4|e4<;>linarith only[A,B,E,F,I,K,L,U,a1,b0,b8,c,c3,c4,c7,d1,d5,e4,f,j,n,p,q,r]
     ·rcases X with X|X
      ·rcases g2 with g2|g2
       ·rcases e0 with e0|e0
        ·linarith only[A,F,I,K,X,a6,a8,b0,b8,c,c3,c9,d0,d1,d5,e0,f,n,q,r,t,u]
        ·rcases c5 with c5|c5
         ·rcases h1 with h1|h1
          ·linarith only[F,h1,q2]
          ·rcases Q with Q|Q
           ·rcases h3 with h3|h3
            ·linarith only[E,Q,X,a5,a8,b0,b6,c,c2,c4,e0,f,f7,g2,h3,n,p,t]
            ·rcases b4 with b4|b4
             ·linarith only[A,E,Q,a5,a6,b4,b6,c,c7,d6,e0,f,g2,n,p,r,t,u]
             ·rcases d3 with d3|d3
              ·rcases h with h|h|h
               {rcases h8 with h8|h8;{rcases P with P|P;{rcases b1 with b1|b1;{rcases j6 with j6|j6;{linarith only[B,K,Q,a6,b1,b3,b6,b8,c,c5,c9,d1,f,g4,j6,n,u]};{rcases d2 with d2|d2<;>linarith only[A,B,F,I,K,P,S,a2,a6,b1,b3,b6,c,c3,c4,c5,c9,d2,d5,d8,f,h,h8,j6,n,r,t]}};{linarith only[A,Q,X,a2,a5,b1,b6,c,c4,e0,f,f2,g2,h,h8,j,n,p,r,t]}};{linarith only[A,F,P,d5,r]}};{linarith only[A,B,E,I,K,a4,a6,b3,b6,c,c5,c6,f,h8,j,n,q,r,t,u]}}
               ·linarith only[b4,h]
               ·rcases D with D|D|D
                ·rcases a7 with a7|a7|a7<;>linarith only[D,F,M,S,V,X,a5,a7,a8,b0,b3,b4,b6,b8,c,c4,c5,d1,d3,d5,d6,e0,e9,f,f2,g2,h,h0,h3,j,n,r,t]
                ·rcases d2 with d2|d2
                 ·rcases a7 with a7|a7|a7
                  {rcases d9 with d9|d9;{rcases h8 with h8|h8;{rcases g1 with g1|g1;{rcases a1 with a1|a1;{rcases P with P|P;{rcases k6 with k6|k6;{rcases x with x|x<;>linarith only[D,P,V,X,a1,a4,a5,a6,a7,b4,b6,c,c3,c4,c9,d9,e0,f8,g1,g2,h,j,k6,l2,n,u,x,y]};{linarith only[A,F,I,K,M,a6,a7,b3,b6,c,c4,c5,d3,d5,h,h3,h8,j,k6,n,r,t]}};{linarith only[A,F,P,d5,r]}};{linarith only[A,B,D,F,V,W,X,a1,a5,a7,b8,c,c4,d1,d2,d3,d5,d8,f,g2,h,h3,j,p,r]}};{linarith only[A,I,K,M,a6,a7,b3,b6,b8,c,c4,c5,d1,d3,d5,g1,h,h1,h3,h8,j,n,r,t]}};{linarith only[A,D,I,K,V,a4,a6,b3,b6,c,c2,c3,c5,d9,f,h8,j,l2,n,q,r,t,u]}};{linarith only[A,B,E,K,W,a2,a6,a7,b3,b6,c,c3,c5,d2,d9,g4,j,n,q,r,t,u]}}
                  {rcases C with C|C|C;{rcases f3 with f3|f3;{rcases d9 with d9|d9;{rcases g1 with g1|g1;{rcases a1 with a1|a1;{rcases e7 with e7|e7;{rcases m8 with m8|m8;{rcases P with P|P;{rcases x with x|x<;>linarith only[C,D,I,K,P,V,X,a1,a4,a5,a6,b4,b6,c,c1,c3,c4,d3,d9,e0,e7,f3,f8,g1,g2,h,h3,j,l2,m8,r,u,x,y]};{linarith only[A,F,P,d5,r]}};{linarith only[B,a4,a5,b6,c,c1,c3,e0,e7,f,f8,g1,g2,j,m8,n,p,q,y]}};{linarith only[A,C,F,I,K,a6,b3,b6,b8,c,c2,c4,c5,d5,e7,h,j,n,p,r,t]}};{linarith only[A,B,C,D,F,M,V,W,X,a1,a5,b3,b8,c,c4,d1,d2,d3,d5,d8,f,g2,h,h3,j,r]}};{linarith only[A,C,K,a6,b3,b6,b8,c,c2,c4,c5,d1,d5,g1,g4,h,h1,j,n,p,r,t]}};{linarith only[A,C,I,K,W,a2,a6,a7,b3,b6,c,c3,c5,d2,d3,d9,f3,h3,j,q,r,t,u]}};{linarith only[A,B,C,F,a7,b3,b8,c,c4,c5,d1,d5,f,f3,h,j,n,r,t]}};{linarith only[C,D,F,M,V,W,X,a2,a5,a7,b3,b6,b8,c,c4,d1,d5,e0,e9,f,g2,h,h3,j]};{linarith only[A,B,C,D,F,V,X,a2,a5,a7,b6,b8,c,c4,d1,d5,e0,f,g2,h,j,p,q,r,t]}}
                  ·linarith only[A,D,E,F,V,X,a2,a5,a7,b6,b8,c,c4,c6,d1,d5,e0,f,f2,g2,h,j,p,r,t]
                 ·linarith only[E,F,I,K,S,a6,b3,b6,b8,c,c5,c6,d1,d2,d5,f,h,j,n]
                ·linarith only[D,F,V,W,X,a5,b6,b8,c,c4,c6,d1,d3,d5,e0,f,f2,g2,h,h3,j,p,r,t]
              ·linarith only[A,d3,e9]
           ·linarith only[A,B,I,K,Q,U,a6,a8,b3,b6,c,c5,f,j,n,p,r,t,u]
         {rcases D with D|D|D;{linarith only[D,E,M,S,U,V,X,a5,b0,c,c4,c5,d6,f,g2,n,p,t]};{rcases C with C|C|C;{rcases h9 with h9|h9;{rcases f6 with f6|f6;{linarith only[A,C,E,M,S,U,X,a5,c,c4,c5,e1,f6,g2,h9,n,p,q,r,t]};{rcases d4 with d4|d4;{linarith only[A,C,E,M,S,X,a5,c,c4,c5,c6,d4,g2,j,n,p,q,r,t]};{rcases a3 with a3|a3;{linarith only[A,C,E,M,S,U,X,a3,a5,c,c4,c5,g2,j,n,p,r,t]};{rcases h1 with h1|h1;{linarith only[F,h1,q2]};{rcases b1 with b1|b1;{rcases x with x|x;{linarith only[c3,d4,x]};{rcases m3 with m3|m3;{rcases p0 with p0|p0;{rcases l7 with l7|l7;{rcases e4 with e4|e4<;>rcases c8 with c8|c8<;>linarith only[A,B,C,E,I,K,M,S,U,X,a3,a4,a6,b1,b6,b8,c,c4,c8,d1,d5,e4,f,f6,f8,g3,j,l7,n,p,p0,r,t]};{linarith only[A,C,E,U,a4,a5,a6,b3,c,c4,c5,d4,g2,j,l7,m3,n,q1,r,t]}};{linarith only[A,B,C,E,M,U,a3,a4,a6,b8,c,c4,d1,d5,e1,g3,h1,m3,n,p0,q2,r,t]}};{linarith only[A,B,I,K,M,a4,a6,b1,b6,c,c5,d4,f,j,m3,n,r,t,u,x]}}};{linarith only[A,C,M,U,X,a5,b1,c,c4,c5,f,f2,g2,j,n,p,q,r,t]}}}}}};{linarith only[E,S,a4,c,e1,f,h9,n,p,q]}};{linarith only[C,D,E,M,S,U,V,X,a2,a5,b0,c,c4,c5,d6,f,g2,n,p,t]};{linarith only[A,C,D,E,M,S,U,V,X,a2,a4,a5,c,c4,c5,f,g2,j,p,q,r,t]}};{linarith only[A,D,E,M,S,U,V,W,X,a5,b0,c,c4,c5,f,g2,j,l4,q,r,t]}}
       ·rcases J with J|J<;>linarith only[A,B,F,J,K,a6,a8,b6,b8,c,c2,c7,d1,d5,f,g2,n,p,q,r,t,u]
      ·rcases J with J|J
       ·rcases Q with Q|Q<;>linarith only[A,B,E,F,I,J,K,Q,U,X,a6,a8,b6,c,c7,d6,f,n,p,r,t,u]
       ·rcases P with P|P
        ·rcases c5 with c5|c5
         {rcases Q with Q|Q;{rcases b4 with b4|b4;{linarith only[A,E,F,J,Q,W,X,a5,a6,b4,b6,c,d6,f,g0,n,p,r,t,u]};{rcases L with L|L;{linarith only[F,J,L,P,S,X,a5,b0,b3,b4,c4,c5,n,t]};{rcases D with D|D|D;{linarith only[D,F,J,L,Q,V,X,a5,b3,b4,b8,c,c4,c5,c9,d1,d5,f,j,n,p]};{rcases C with C|C|C;{rcases G with G|G;{rcases j7 with j7|j7;{linarith only[D,F,G,V,a2,b3,b4,b8,c4,c5,d1,d5,j7]};{rcases d2 with d2|d2;{rcases d9 with d9|d9;{rcases a1 with a1|a1;{rcases e7 with e7|e7;{rcases h with h|h|h;{linarith only[B,D,F,J,P,Q,V,X,a1,a4,a5,b3,c,c1,c4,c5,d9,e7,f,h,j,j7,p,y]};{linarith only[b4,h]};{rcases x with x|x<;>linarith only[G,I,K,P,X,a1,a4,a6,a8,b3,b6,c,c1,c5,c6,c9,e7,f,h,j,n,u,x,y]}};{linarith only[A,B,F,G,I,K,Q,a6,b3,b6,b8,c,c4,c5,d5,e7,f,j,n,p,r,t]}};{linarith only[A,F,G,Q,a1,b3,b8,c,c2,c4,c5,d1,d2,d5,f,j,n,p,q,r]}};{linarith only[A,B,C,G,I,K,W,a2,a6,b3,b6,c,c3,c5,d2,d9,j,n,q,r,t,u]}};{linarith only[E,F,I,K,S,a4,a6,b3,b6,b8,c,c5,d1,d2,d5,f,j,n,q]}}};{linarith only[A,C,E,G,K,L,a6,b3,b6,c,c2,c3,c5,g4,j,n,q,r,t,u]}};{linarith only[C,D,E,F,J,L,S,U,V,X,a2,a5,b3,b4,b8,c,c4,c5,d1,d5,f,j,p]};{linarith only[A,C,D,E,F,J,S,U,V,X,a2,a5,b3,b8,c,c4,c5,d1,d5,f,j,p,q,r,t]}};{rcases h with h|h|h<;>linarith only[A,B,D,E,F,J,L,Q,V,W,X,a2,a5,a6,b3,b4,b6,b8,c,c4,c5,d1,d5,f,h,j,p,q,r,t]}}}};{linarith only[A,B,I,K,Q,U,a6,a8,b3,b6,c,c5,f,j,n,p,r,t,u]}}
         ·rcases h with h|h|h
          {rcases d4 with d4|d4;{linarith only[S,a2,c6,d4,h,q]};{rcases h2 with h2|h2;{linarith only[K,M,P,X,a8,b6,c,c1,c3,c5,c9,d4,d8,f,g4,h,h2,j8,q,u,y]};{rcases h4 with h4|h4;{rcases j9 with j9|j9;{linarith only[P,e9,j9,r]};{rcases x with x|x;{linarith only[a2,c6,h,x]};{rcases b5 with b5|b5;{rcases a9 with a9|a9;{linarith only[A,J,U,X,a2,a5,a8,a9,b5,c,c2,f,h,j,n,p,r,t,y]};{rcases d7 with d7|d7;{rcases l0 with l0|l0;{rcases Q with Q|Q<;>linarith only[A,E,P,Q,U,a2,a4,a8,a9,b3,b8,c,d1,d6,d7,d8,f,h,h4,j9,l0,n,p]};{linarith only[A,E,M,a2,b5,c,d6,d7,f,h,h4,j9,l0,n,q]}};{rcases c8 with c8|c8<;>linarith only[A,B,E,P,a2,a4,a9,c,c2,c8,d7,d8,e1,f,g3,h,h4,j9,n,p,r,t,x]}}};{rcases d9 with d9|d9<;>linarith only[A,B,E,J,U,W,X,a2,a5,a6,a8,b5,c,c2,d9,f,h,h2,h4,j,j9,n,p,r,t,u,y]}}}};{rcases e4 with e4|e4<;>linarith only[A,K,a4,a6,b6,b8,c,d1,d5,e4,f,f2,f7,g4,h4,j,n,p,q,r,t]}}}}
          ·linarith only[A,E,M,U,W,a8,c,c5,c7,d6,f,g0,h,n,p,r,u]
          ·rcases g1 with g1|g1
           {rcases e4 with e4|e4;{linarith only[c5,e4,f8,g1,l4]};{rcases a1 with a1|a1;{rcases b5 with b5|b5<;>linarith only[A,E,I,J,K,M,P,S,W,X,a1,a5,b0,b5,c,c1,c5,c9,d6,e4,f,f8,g1,h,j,j8,l3,l4,q,r,t,u,y]};{linarith only[A,B,I,K,a1,b0,b8,c,c3,c7,d1,d5,e4,f,j,n,p,q,r]}}}
           ·rcases a1 with a1|a1
            ·rcases c8 with c8|c8
             {rcases g8 with g8|g8;{rcases d4 with d4|d4;{linarith only[A,E,V,W,b0,c,c6,c8,d4,e1,f,g8,p,q,q0,r,t]};{rcases b5 with b5|b5;{rcases C with C|C|C;{linarith only[A,C,J,V,W,X,a5,a8,b5,c,c2,c8,d4,e1,g8,h,n,p,r,t,y]};{rcases b9 with b9|b9|b9|b9|b9<;>linarith only[A,C,E,J,P,U,V,X,a1,a2,a5,a8,b0,b5,b9,c,c2,c8,d4,e1,f,f5,g0,g8,h,j1,n,p,q0,r,t,y]};{linarith only[C,J,P,V,X,a2,a5,b0,b5,c,c2,c8,e1,f,g8,h,j,j1,p,t,y]}};{linarith only[A,J,M,V,W,X,a5,a8,b0,b5,c,c2,c5,c8,e1,f,g8,h,j,p,r,t,u,y]}}};{rcases C with C|C|C;{rcases e4 with e4|e4;{linarith only[A,C,I,K,M,a6,b6,b8,c,c2,c4,c5,d1,d5,e4,h,j,n,r,t]};{rcases n3 with n3|n3;{rcases d7 with d7|d7;{rcases x with x|x;{rcases j0 with j0|j0<;>linarith only[A,C,I,K,M,V,W,a2,b3,b8,c,c6,c8,d1,d5,d7,e1,e4,g8,j,j0,n,p,q,r,t,x]};{linarith only[A,C,c,c8,d7,e1,f,h,j,n,p,r,t,x]}};{rcases x with x|x;{linarith only[E,b0,c3,d7,q,t,x]};{rcases b1 with b1|b1;{linarith only[A,C,I,K,b1,b8,c,c2,c8,d1,d5,e1,e4,h,j,n,p,r,t,x]};{rcases b5 with b5|b5<;>linarith only[A,C,J,M,W,X,a5,b1,b3,b5,c,c5,d7,f,h,j,n,n3,q,q2,r,t,u,y]}}}};{linarith only[A,B,K,a4,b8,c,c3,d1,d5,e4,f,g1,g4,j,n,n3,p,q,r,t]}}};{linarith only[C,V,a2,b0,c8,g8,j1,q0,t]};{linarith only[A,C,E,V,a2,b0,c,c8,e1,f,g8,j,p,q,r,t]}}}
             {rcases b5 with b5|b5;{rcases e7 with e7|e7;{rcases x with x|x;{linarith only[E,J,P,S,X,a1,a5,c,c1,c6,c8,e1,e7,f,g3,p,q,x,y]};{rcases a3 with a3|a3<;>linarith only[E,J,P,S,X,a1,a3,a4,a5,c,c1,c8,d6,e7,f,g3,h,j,n,p,x,y]}};{linarith only[E,P,S,a1,b5,b8,c,c8,d6,e7,f,g3,h,h6,n,p]}};{linarith only[A,E,J,M,S,W,X,a5,b5,b8,c,c5,c8,d1,d6,f,g3,h,j,p,r,t,u,y]}}
            ·rcases e4 with e4|e4<;>linarith only[A,B,I,K,M,U,a1,a6,b0,b6,b8,c,c2,c3,c4,c5,c7,d1,d5,e4,f,j,n,p,q,r]
        ·linarith only[A,F,P,d5,r]
    ·linarith only[A,F]
