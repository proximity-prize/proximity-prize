import ProximityPrize.SubmissionBinaryLower.CpTree60iPart2
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 143550000 in
theorem case_i4 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rE rF:ℤ}
 (c:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w≤ -1)
 (d9:0≤ i)
 (f:0≤ b)
 (E:0≤ -i+e)
 (b7:0≤ 1-e)
 (u:0≤ H)
 (S:0≤ 1-i-H)
 (f8:0≤ -H+e)
 (b8:0≤ a)
 (B:0≤ a-z)
 (d5:0≤ z)
 (b9:0≤ 1-z)
 (c4:0≤ m)
 (d4:0≤ 2*o+4*g-m)
 (A:0≤ k+2*i-m)
 (a6:0≤ k+2*i)
 (h8:0≤ -2*d+o)
 (D:0≤ 1+2*d-o)
 (c0:0≤ -a-2*d+3*o+i)
 (r:0≤ g)
 (d3:0≤ s)
 (F:0≤ yy)
 (d6:0≤ yy)
 (b0:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (c8:0≤ -s∨0≤ l-2*s+o)
 (g5:0≤ 1+2*d+i)
 (h6:0≤ -d+o-z+i)
 (K:0≤ k+3*i+T)
 (j2:0≤ 1+4*R-e+π₀)
 (N:0≤ 1+4*T+π₀)
 (I:0≤ a+3*i+2*m-π₀)
 (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (d0:0≤ -2*l+4*i+3*m)
 (m6:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c5:0≤ 2*a+2*i+4*R+m)
 (Q:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (j:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (a4:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (d7:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (g2:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (a2:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (m7:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (t:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a9:0≤ -k+2*a+4*R-4*H+2*xr)
 (b1:0≤ k-2*a-4*R+4*H-2*xr)
 (e0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (x:0≤ a-o+2*R-T-2*g+uu)
 (c7:0≤ -a+o-2*R+T+2*g-uu)
 (J:0≤ a-o-yy+R-g+zz)
 (a0:0≤ -a+o+yy-R+g-zz)
 (k1:0≤ xr-yr∨0≤ xr)
 (c1:0≤ -xr+yr∨0≤ yr)
 (e4:0≤ -xr∨0≤ -yr)
 (e9:0≤ uu-zz∨0≤ -yr+uu)
 (p:0≤ yr-uu∨0≤ yr-zz)
 (b4:0≤ 2*yy+2*R-2*T-2*g)
 (l0:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (C:0≤ 2+yy+v-g)
 (a3:0≤ 2+2*w)
 (e5:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (f2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (W:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (a5:0≤ 2-rA)
 (b2:0≤ yy+v-g+rA)
 (p0:0≤ rB)
 (h7:0≤ 2-rB)
 (d2:0≤ 2*w+rB)
 (j6:0≤ rE)
 (a7:0≤ 2-rE)
 (y:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (m9:0≤ rF)
 (h5:0≤ 2-rF)
 (g1:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rA)
 (a1:0≤ 2+yy+v-g)
 (e1:0≤ 1+w)
 (e6:0≤ -zz∨0≤ -2+zz)
 (b5:0≤ -uu∨0≤ -2+uu)
 (a8:0≤ -yr∨0≤ -2+yr)
 (f5:0≤ -4-4*R∨0≤ 4*R)
 (X:0≤ -k∨0≤ -2+k)
 (c3:0≤ -xr∨0≤ -2+xr)
 (b6:0≤ -k+2*a)
 (l2:0≤ -l+o∨0≤ -2+l-o)
 (e7:0≤ yy-g∨0≤ -2-yy+g)
 (j7:0≤ -a∨0≤ -1+a)
 (c6:0≤ -1-d∨0≤ d)
 (m0:0≤ -1-o∨0≤ o)
 (m1:0≤ -1-R∨0≤ R)
 (m2:0≤ -1-T∨0≤ T)
 (g8:0≤ -g∨0≤ -1+g)
 (b3:0≤ -2-uu∨0≤ uu)
 (P:0≤ -2-zz∨0≤ zz)
 (l6:0≤ -xr+rE∨0≤ -4+xr-rE)
 (f9:0≤ -4-k+2*z∨0≤ k-2*z)
 (j3:0≤ -m∨0≤ -1+m)
 (c2:0≤ -k+2*z∨0≤ -4+k-2*z)
 (n1:0≤ -yr+rF∨0≤ -4+yr-rF)
 (e2:0≤ -2-l+o∨0≤ l-o)
 (d8:0≤ -s∨0≤ -1+s)
 (e3:0≤ -o∨0≤ -1+o)
 (n2:0≤ -yy∨0≤ -1+yy)
 (h9:0≤ -yr∨0≤ -1+yr)
 (q:0≤ -R+T∨0≤ -4+R-T)
 (n4:0≤ -4-5*R+T∨0≤ 5*R-T)
 (j0:0≤ -2+yy-g∨0≤ -yy+g)
 (h3:0≤ -a+z∨0≤ -2+a-z)
 (m3:0≤ -4-k+2*a∨0≤ k-2*a)
 (n5:0≤ -1-v∨0≤ v)
 (d1:0≤ -k-2*z∨0≤ -4+k+2*z)
 (f1:0≤ -R-3*T∨0≤ -4+R+3*T)
 (g4:0≤ -2-xr∨0≤ xr)
 (h1:0≤ -4*R∨0≤ -4+4*R)
 (V:0≤ -4-xr+rE∨0≤ xr-rE)
 (g6:0≤ -4-yr+rF∨0≤ yr-rF)
 (j4:0≤ -3*R-T∨0≤ -4+3*R+T)
 (f4:0≤ -d∨0≤ -1+d)
 (j1:0≤ -1-l∨0≤ l)
 (h4:0≤ -5*R+T∨0≤ -4+5*R-T)
 (l7:0≤ -6*R+2*T∨0≤ -4+6*R-2*T)
 (f6:0≤ -4-5*R-3*T∨0≤ 5*R+3*T)
 (k4:0≤ -4-R-3*T∨0≤ R+3*T)
 (c9:0≤ -rA∨0≤ -2+rA)
 (j8:0≤ -2-k∨0≤ k)
 (g0:0≤ -4-k-2*z∨0≤ k+2*z)
 (h2:0≤ -4-k-2*a∨0≤ k+2*a)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (L:0≤ -i∨0≤ -1+i)
 (f0:0≤ -H∨0≤ -1+H)
 (k6:0≤ -4*T∨0≤ -4+4*T)
 (g9:0≤ R-5*T∨0≤ -4-R+5*T)
 (f3:0≤ -rB∨0≤ -2+rB)
 (n7:0≤ -5*R-3*T∨0≤ -4+5*R+3*T)
 (k7:0≤ -1-w∨0≤ w)
 (n8:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k8:0≤ xr-yr-rE+rF∨0≤ -4-xr+yr+rE-rF)
 (n9:0≤ -4+yy-g-2*zz+rA∨0≤ -yy+g+2*zz-rA)
 (m5:0≤ -R+T-2*zz∨0≤ -4+R-T+2*zz)
 (f7:0≤ -4-R+T-xr+rE∨0≤ R-T+xr-rE)
 (l4:0≤ -2-yr∨0≤ yr)
 (j5:0≤ -rE∨0≤ -2+rE)
 (g7:0≤ -4-R+T∨0≤ R-T)
 (e8:0≤ -4-xr-uu+rB∨0≤ xr+uu-rB)
 (k3:0≤ -4-R+T-uu+rB-rE∨0≤ R-T+uu-rB+rE)
 (k9:0≤ -4+2*R-2*T-uu+rB-rE∨0≤ -2*R+2*T+uu-rB+rE)
 (l1:0≤ -4-4*R+4*T-xr-uu+rB∨0≤ 4*R-4*T+xr+uu-rB)
 (j9:0≤ -4+yy-g-4*zz+rA∨0≤ -yy+g+4*zz-rA)
 (m4:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (l8:0≤ -yy-R+T+g+2*zz-rA∨0≤ -4+yy+R-T-g-2*zz+rA)
 (l9:0≤ 2*R-6*T∨0≤ -4-2*R+6*T)
 (n6:0≤ -4+R-T-uu+rB-rE∨0≤ -R+T+uu-rB+rE)
 (k2:0≤ -xr-uu+rB∨0≤ -4+xr+uu-rB)
 (m8:0≤ -4+3*yy-3*g-2*zz+3*rA∨0≤ -3*yy+3*g+2*zz-3*rA)
 (l3:0≤ 5*R+7*T∨0≤ -4-5*R-7*T)
 (k0:0≤ 7*R+9*T∨0≤ -4-7*R-9*T)
 (n0:0≤ -4-xr+3*yr+rE-3*rF∨0≤ xr-3*yr-rE+3*rF)
 (n3:0≤ -4+4*xr-yr-4*rE+rF∨0≤ -4*xr+yr+4*rE-rF)
 (k5:0≤ 3*yy-3*g-2*zz+3*rA∨0≤ -4-3*yy+3*g+2*zz-3*rA)
 (l5:0≤ yy-R+T-g-2*zz+rA∨0≤ -4-yy+R-T+g+2*zz-rA):False:=by
 rcases Q with Q|Q
 ·rcases P with P|P
  ·rcases c1 with c1|c1
   ·rcases y with y|y
    {rcases p with p|p;{rcases e9 with e9|e9;{rcases n with n|n<;>linarith only[A,D,F,G,J,P,W,a1,a5,a6,a7,b2,b9,c,c0,c4,c7,d4,e5,e9,f,h,h6,n,p,r,u,y]};{rcases t with t|t;{linarith only[J,P,a9,b4,c1,c7,e9,t]};{rcases h2 with h2|h2;{linarith only[A,S,b8,d0,d4,h2,t]};{rcases q with q|q;{rcases j with j|j|j<;>linarith only[C,D,E,F,G,J,K,M,P,S,a1,a6,a7,b4,b9,c,c0,d6,f,f8,h,j,p,q,r,t,x,y]};{rcases g0 with g0|g0;{linarith only[A,S,d0,d4,d5,g0,t]};{rcases c6 with c6|c6;{linarith only[B,D,I,N,Q,S,W,a1,a7,a9,c,c0,c1,c6,d6,f,h,h2,p,q,u,x,y]};{rcases j with j|j|j;{rcases c2 with c2|c2<;>linarith only[A,C,D,E,G,I,J,K,M,N,P,Q,W,a7,a9,b6,c,c1,c2,c6,c7,d5,d6,d9,e9,f,f8,h,j,p,q,r,t,u,x,y]};{rcases d7 with d7|d7|d7;{linarith only[C,G,M,a7,b6,b8,c,c4,c7,d4,d6,d7,e0,e9,f,g0,j,q,t,y]};{linarith only[M,c7,d6,d7,e0,e9,j,q]};{rcases n with n|n<;>linarith only[B,F,I,J,K,M,N,P,Q,a1,a5,a7,a9,b2,c,c1,d0,d7,h,h2,j,n,q,r,t,u,y]}};{linarith only[A,B,C,G,I,J,K,N,P,S,a7,b6,c,c6,d6,f,h,j,p,t,x,y]}}}}}}}};{rcases n with n|n<;>linarith only[D,F,G,J,K,P,W,a1,a5,a6,a7,b2,b9,c,c0,c4,d4,f,f2,h,h6,n,p,r,u,y]}}
    {rcases f9 with f9|f9;{rcases t with t|t;{linarith only[D,J,K,P,S,b4,b9,c0,d6,f9,h6,r,t]};{rcases j with j|j|j;{linarith only[E,a6,b9,f9,j]};{rcases n with n|n<;>linarith only[A,B,F,J,K,S,a1,a5,b2,b9,c,d0,e5,f,f9,h,j,n,r,t,u,y]};{linarith only[A,B,D,E,S,b7,b9,c0,d0,f9,j,t]}}};{rcases n8 with n8|n8;{rcases t with t|t;{linarith only[D,F,J,K,P,W,a1,a3,a9,b4,c,c0,c1,d3,d5,f,f9,h,r,t]};{rcases m0 with m0|m0;{linarith only[A,F,I,J,N,a1,a5,a9,b8,c,c0,c1,d5,f,f2,f9,g5,h,m0,n8,u,y]};{rcases c6 with c6|c6;{linarith only[D,c6,m0]};{rcases g6 with g6|g6;{rcases l0 with l0|l0;{rcases j with j|j|j<;>linarith only[C,D,F,J,K,P,W,a1,a5,a6,b4,c,c0,c6,d3,d9,e1,f,f2,f8,f9,g6,h5,j,l0,r,t,y]};{rcases c9 with c9|c9;{rcases j with j|j|j<;>linarith only[A,E,F,G,I,J,K,M,N,Q,W,b2,b6,b8,c,c6,c9,d0,f,f9,h,h0,j,l0,r,t,u,y]};{rcases n with n|n;{rcases j with j|j|j<;>linarith only[A,C,E,G,I,J,K,M,N,Q,W,a1,a5,b6,b8,c,c6,d0,d5,f,f9,h,h0,j,l0,n,r,t,u,y]};{linarith only[A,F,G,I,J,K,N,W,b2,b6,c,c6,c9,f,f9,h,l0,m0,n,t,y]}}}};{linarith only[C,J,K,P,W,a3,b4,c,c0,c6,d6,d9,f,f9,g6,h,m9,r,t]}}}}};{linarith only[A,D,E,F,I,J,M,N,a1,a9,b2,b6,b7,c,c0,c1,e5,f,f9,h,n8,u,y]}}}
   ·linarith only[C,D,F,G,J,K,P,W,a3,a6,b9,c,c0,c1,c4,d4,f,h,r,u]
  ·rcases c1 with c1|c1
   ·rcases U with U|U
    ·rcases t with t|t
     ·rcases c2 with c2|c2
      {rcases c3 with c3|c3;{rcases g9 with g9|g9;{rcases b3 with b3|b3;{linarith only[A,D,F,G,I,N,P,Q,S,W,a0,a1,a3,a9,b3,c,c1,d3,f,h,r,t,x]};{rcases X with X|X;{rcases q with q|q;{rcases e8 with e8|e8;{linarith only[a9,b3,e8,h7,t]};{rcases L with L|L;{rcases f3 with f3|f3<;>rcases n with n|n<;>linarith only[B,C,D,E,F,K,L,M,W,X,a2,a5,b1,b2,b4,b6,b8,c,c3,c4,c5,c7,d2,d3,e8,f,f2,f3,g3,g9,h0,n,q,r,t,u]};{rcases n9 with n9|n9;{linarith only[C,D,E,G,J,L,P,S,a2,a5,a9,b9,c,c0,c1,c4,c7,d2,e8,f,h,n9,t]};{rcases h2 with h2|h2;{linarith only[A,S,b8,c5,h2,t]};{rcases j with j|j|j;{linarith only[E,L,j]};{rcases b5 with b5|b5;{linarith only[B,K,L,S,U,a0,b1,b2,b5,c,d2,e5,e8,f,h2,j,n9,q,r,t,x]};{rcases n with n|n<;>linarith only[B,C,E,M,S,U,a3,a5,a9,b2,b4,b5,b7,c,c3,c7,d2,d6,e8,f,g9,h0,h2,j,n,q,r,u]}};{rcases b0 with b0|b0<;>linarith only[b0,b4,j,q]}}}}}};{linarith only[A,E,I,N,S,X,b6,b7,q,t]}};{rcases d7 with d7|d7|d7;{linarith only[C,D,F,G,M,X,a3,a9,b3,b6,c,c2,c3,c7,d7,d9,f,h6,u]};{linarith only[C,D,F,G,M,U,X,a3,a9,b3,c,c2,c3,c7,d7,d9,f,r,u]};{rcases q with q|q<;>linarith only[A,C,D,F,G,I,M,N,Q,S,U,X,a1,a3,a9,b6,b9,c,c1,c2,c3,d6,d7,d9,e1,f,h,q,r,t,u]}}}};{rcases p with p|p<;>linarith only[B,C,D,E,J,W,a2,a3,a6,b4,b8,c,c4,d3,d4,e1,f,g9,h,p,r,t,x]}};{rcases e4 with e4|e4<;>linarith only[c1,c3,e4]}}
      ·linarith only[C,D,F,I,M,N,U,W,a2,b6,c,c2,d5,d9,e1,f,f8,r,t]
     ·rcases p with p|p
      ·rcases e2 with e2|e2
       {rcases c6 with c6|c6;{linarith only[B,C,D,F,I,N,P,Q,S,W,a0,a2,a3,b8,c,c6,d3,e2,f,f8,t]};{rcases a4 with a4|a4;{rcases j with j|j|j;{rcases b5 with b5|b5;{rcases q with q|q<;>linarith only[B,C,D,F,G,I,M,N,P,U,W,a0,a3,a4,b5,c,d9,e2,f,f8,h,j,p,q,r,t,x]};{linarith only[C,F,G,I,M,N,U,a2,a3,a4,b5,c,c5,d9,e2,f,f8,h,j,p,t,x]}};{rcases l7 with l7|l7;{rcases d1 with d1|d1;{rcases q with q|q;{rcases n with n|n<;>linarith only[A,B,F,K,a1,a3,a5,a6,b2,b6,c,c5,d1,d9,e2,f,f2,h,h0,j,l7,n,p,q,r,t,x]};{linarith only[A,C,F,I,N,S,a3,c,d1,d5,e2,f,f2,h,j,l7,p,q,r,t,x]}};{linarith only[A,C,F,G,I,M,N,U,a2,a4,b9,c,d1,e1,f,h,j,l7,p,r,t,x]}};{rcases c2 with c2|c2;{rcases f0 with f0|f0;{linarith only[C,G,I,M,N,P,U,a0,a3,a4,b7,c,c2,d6,e2,f,f0,h,j,p,r,t,x]};{rcases X with X|X;{rcases q with q|q<;>linarith only[B,C,G,K,P,S,X,a0,a3,a6,b8,c,d3,d5,f,f0,f2,h,j,l7,p,q,r,t,x]};{linarith only[A,C,F,G,I,M,N,P,X,a0,a3,a4,a9,b7,c,c1,c2,f,f0,h,j,p,r,x]}}};{linarith only[F,I,N,P,U,W,a0,a1,a3,a4,b6,b7,c,c2,d5,d9,f,h,j,p,r,t,x]}}};{linarith only[A,B,C,D,F,G,I,N,P,S,W,a0,c,c6,e1,e2,f,h,j,p,t,x]}};{linarith only[C,D,E,F,I,N,P,Q,S,W,a0,a3,a4,b6,b9,c,f,f8,h,p,r,t,x]}}}
       ·rcases e9 with e9|e9
        {rcases q with q|q;{rcases b5 with b5|b5;{rcases c6 with c6|c6;{linarith only[B,C,D,J,S,W,b4,b5,c,c0,c4,c6,d4,e1,e9,f,g5,h,p,q,t]};{rcases k9 with k9|k9;{linarith only[P,e9,h7,j6,k9,q]};{rcases X with X|X;{rcases f0 with f0|f0;{rcases V with V|V;{linarith only[P,V,a7,a9,e9,h,p,t]};{rcases j with j|j|j;{linarith only[E,G,K,M,U,V,W,b1,b5,c,c0,c6,d2,d5,e2,f,j,k9,r,x]};{rcases L with L|L;{linarith only[G,L,M,V,X,b1,b5,c,c0,c5,d2,d4,d5,e2,f,g3,h,j,k9,p,x]};{rcases n with n|n<;>linarith only[B,E,F,G,J,L,S,U,V,a1,a2,a3,a5,a6,b1,b2,b5,b9,c,c0,c4,c6,d2,e5,e9,f,h,j,k9,n,p,r,t,x]}};{linarith only[C,U,V,b1,b4,b5,b9,c,c0,c6,d2,e2,f,f0,f2,h,j,k9,p,q,t,x]}}};{linarith only[J,K,S,a6,a9,b4,b5,c0,c1,c6,e2,e9,f0,h,p,q]}};{linarith only[G,M,U,X,a1,a3,a9,b4,b5,b6,c,c1,c6,e2,f,h,p,q,u,x]}}}};{linarith only[A,C,D,E,G,S,a2,a3,b4,b5,b9,c,c5,e2,f,h,p,q,t,x]}};{linarith only[A,B,C,D,F,I,J,N,P,Q,S,W,a3,c,c7,e9,f,g5,h,p,q,t]}}
        ·rcases f0 with f0|f0
         ·rcases l9 with l9|l9
          ·rcases a4 with a4|a4
           ·rcases j4 with j4|j4
            ·rcases j1 with j1|j1
             ·linarith only[B,W,a1,b4,b8,c,c0,c4,c7,d4,e0,e1,e2,e9,f,f0,g5,j1,j4,t]
             ·rcases y with y|y
              {rcases b5 with b5|b5;{rcases h4 with h4|h4;{rcases L with L|L;{rcases V with V|V;{linarith only[D,L,U,V,a7,a9,c0,e2,h4,l9,r,t]};{rcases b0 with b0|b0<;>linarith only[G,L,M,P,U,V,W,a0,a9,b0,b4,b5,c,c1,c7,d5,e0,e2,e9,f,g3,h,h4,l9,u,y]}};{rcases f4 with f4|f4;{rcases e7 with e7|e7;{rcases j with j|j|j;{linarith only[E,L,j]};{rcases f5 with f5|f5;{rcases c8 with c8|c8;{linarith only[B,C,L,M,a3,b4,b5,c,c0,c7,c8,e0,e9,f0,f5,j,r,t]};{rcases l8 with l8|l8;{rcases V with V|V<;>linarith only[A,B,E,S,U,V,a0,a2,a6,a7,a9,b1,b2,b5,b7,b9,c,c5,c8,e5,e9,f,f4,f5,h,j,l8,p,r,t,x,y]};{linarith only[J,P,S,U,a5,c0,c7,e0,e9,f4,f5,j,l8,r,u]}}};{linarith only[B,C,L,S,W,a7,b8,c,c4,d4,e7,f,f5,h,h4,j,p,r,t,x,y]}};{linarith only[B,C,D,I,L,N,S,U,a3,a4,a7,b7,c,c0,e7,f,f2,h,j,p,t,x,y]}};{linarith only[C,D,G,I,L,N,S,U,a4,a7,b4,b7,c,c0,d6,e7,f,h,h4,h6,t,y]}};{rcases q with q|q<;>linarith only[E,F,G,I,L,N,P,Q,S,U,a0,a1,a7,b5,b7,b9,c,c7,d6,e2,e9,f,f4,h,h4,h8,p,q,r,t,x,y]}}};{rcases j with j|j|j;{linarith only[C,D,E,G,I,N,P,U,a0,a4,a7,c,c7,e0,e2,e9,f,f0,h4,h6,j,j4,t,y]};{rcases h1 with h1|h1<;>linarith only[E,F,G,I,N,P,Q,S,U,a0,a1,a4,a7,b7,b9,c,c7,e0,e2,e9,f,h1,h4,j,j4,t,y]};{linarith only[B,C,D,I,N,P,U,W,a0,a4,a7,b7,c,c0,f,f0,h,h4,j,j4,p,t,x,y]}}};{linarith only[D,G,I,N,U,W,a1,a2,a3,a4,b4,b5,b7,b9,c,c5,f,f0,h,p,t,x]}}
              {rcases c3 with c3|c3;{rcases l5 with l5|l5;{rcases j with j|j|j;{rcases d1 with d1|d1;{rcases n with n|n<;>linarith only[C,E,F,J,P,W,a5,b2,b4,b6,c,c4,c7,d1,d3,d4,d5,e0,e2,e9,f,g3,j,j1,l5,n,t,y]};{linarith only[D,E,F,G,I,J,N,U,a1,a4,a5,a9,b6,c,c1,d1,e2,f,h,h6,j,u,y]}};{rcases e6 with e6|e6;{rcases n with n|n<;>linarith only[B,F,J,K,P,S,U,a1,a5,a6,b2,b4,b9,c,c0,c7,d0,d4,e0,e5,e6,e9,f,h,j,j4,l5,n,p,r,t,x,y]};{linarith only[A,B,C,E,U,a0,a2,a5,a9,c,c3,c5,d0,e5,e6,f,h,j,l5,p,r,t,x,y]}};{linarith only[D,F,G,J,P,S,a1,a5,b9,c,c0,f,f0,h,j,l5,p,t,x,y]}};{linarith only[B,D,I,N,S,U,a0,a2,a4,a9,b2,b7,c,c3,e2,f,f0,h,h0,l5,p,t,x,y]}};{linarith only[C,D,G,I,N,U,W,a2,a3,a4,b1,b4,b7,b9,c,c3,c5,f,f0,h,p,t,x]}}
            {rcases b0 with b0|b0;{rcases f1 with f1|f1;{rcases g2 with g2|g2|g2;{linarith only[M,b0,c7,e0,e9,f1,g2,j4]};{linarith only[B,D,I,M,P,Q,a0,a1,a3,a4,b0,b7,b8,c,e2,f0,g2,h,j4,p,t,x]};{rcases j7 with j7|j7;{rcases L with L|L;{linarith only[I,L,N,Q,U,b0,e2,f1,j4,j7]};{rcases h2 with h2|h2<;>linarith only[B,D,I,L,M,N,P,S,a0,a1,a4,a6,b7,b8,c,d0,d4,e1,e2,g2,h2,j4,j7,r,t]}};{linarith only[B,C,K,M,P,S,U,a0,a3,b0,c,c7,e0,e9,f0,g2,j4,j7,t]}}};{linarith only[B,C,D,P,a0,a3,b8,c,c4,d3,d4,e2,e5,f,f1,g5,h,p,r,t,x]}};{linarith only[I,N,P,S,a0,a4,b0,b6,b7,b8,e2,h,j4,p,r,t,x]}}
           ·linarith only[B,D,E,F,I,N,P,Q,S,W,a0,a1,a4,b6,c,e1,e2,f,f0,h,p,t,x]
          ·linarith only[C,D,G,b4,c,c0,c4,c5,d3,d4,e1,e2,f,f0,g5,h,l9,p,t,x]
         ·linarith only[B,C,F,K,P,S,W,a0,a3,a9,b8,c,c1,d3,e2,f,f0,g5,h,p,x]
      {rcases k6 with k6|k6;{rcases a8 with a8|a8;{rcases b3 with b3|b3;{linarith only[D,G,I,K,N,P,Q,S,W,a0,a1,a3,b3,c,d3,d6,f,h,p,r,t,x]};{rcases g7 with g7|g7;{linarith only[D,G,J,W,a1,a3,a6,a8,b4,b9,c,c0,f,g7,h,k6,p,r,t]};{rcases X with X|X;{rcases q with q|q;{rcases j with j|j|j;{rcases e8 with e8|e8<;>linarith only[E,G,P,W,X,a8,a9,b1,b3,c,c0,c7,d2,d3,d5,e0,e8,f,f8,g3,g7,h,h7,j,p,t]};{rcases e8 with e8|e8;{linarith only[P,a9,b3,e8,h,h7,p,t]};{rcases n with n|n<;>linarith only[A,B,F,J,S,U,a5,a8,b1,b2,b3,c,c5,c7,d0,d2,d4,e5,e8,f,g7,h,j,n,p,t]}};{linarith only[C,D,G,J,K,S,a3,a6,a8,b4,c,c0,d3,f,h,j,p,q,t]}};{linarith only[A,B,C,D,F,I,J,N,Q,S,W,a3,a8,b3,c,c7,f,g5,h,p,q,t]}};{linarith only[C,D,F,G,J,M,U,X,a3,a8,a9,b3,c,c1,c7,d9,f,h,p,r,u]}}}};{rcases e4 with e4|e4<;>linarith only[a8,a9,e4,h,t]}};{linarith only[B,D,J,P,S,W,a1,a3,b4,b8,c,c4,d3,d4,f,h,k6,p,r,t]}}
    ·rcases p with p|p
     ·rcases a4 with a4|a4
      ·rcases y with y|y
       ·rcases t with t|t
        ·rcases d8 with d8|d8
         {rcases a8 with a8|a8;{rcases X with X|X;{rcases f1 with f1|f1;{rcases b3 with b3|b3;{linarith only[A,C,D,G,I,N,P,Q,S,W,X,a0,a7,a9,b3,c,c1,d3,f,h,r,t,x,y]};{rcases L with L|L;{rcases j with j|j|j;{rcases V with V|V<;>linarith only[G,K,L,V,W,X,a7,a8,a9,b1,c,c0,d3,d5,e0,f,f8,g3,j,r,t,y]};{rcases V with V|V<;>linarith only[A,G,K,L,M,U,V,X,a7,a8,a9,b1,c,c0,d5,e0,f,g3,j,r,t,y]};{linarith only[A,C,K,L,U,W,X,a8,b4,c,d3,d5,e0,e1,f,f1,j,t]}};{rcases b0 with b0|b0<;>linarith only[B,D,F,L,M,P,S,a0,a1,a2,a3,a4,a8,b0,b3,b8,c,c4,c7,d4,d8,e0,t]}}};{linarith only[B,D,S,W,a1,a7,a9,b4,b6,b8,c,c1,d3,f,f1,h,p,r,t,x,y]}};{linarith only[C,D,G,I,M,N,P,Q,X,a0,a3,a8,a9,b6,c,c1,d6,d8,d9,f,r,u]}};{rcases n with n|n<;>linarith only[A,B,C,D,E,F,K,U,a2,a3,a4,a5,a6,a8,b2,b4,b6,b8,c,c5,d8,d9,h,n,t,u]}}
         {rcases e7 with e7|e7;{rcases q with q|q;{rcases d1 with d1|d1;{rcases j with j|j|j;{linarith only[A,E,F,K,U,W,a1,a3,c,d1,d5,d8,f,j,r,t,u]};{rcases c8 with c8|c8;{linarith only[c8,d8]};{rcases j9 with j9|j9;{linarith only[A,J,K,P,S,U,a1,a5,a7,a9,c,c0,c1,c8,d1,d8,h,j,j9,r,t,y]};{rcases a8 with a8|a8;{rcases V with V|V;{linarith only[V,a7,a9,t]};{rcases e6 with e6|e6<;>linarith only[A,B,C,F,J,Q,U,V,a0,a8,b1,b2,c,c5,c8,d4,e6,h,j,j9,p,q,r,x,y]}};{rcases m6 with m6|m6;{rcases n with n|n<;>linarith only[A,B,C,E,F,U,a2,a3,a4,a5,a6,a8,b2,c,c5,c8,d8,h,j,m6,n,p,q,r,t,u,x]};{linarith only[A,C,E,F,Q,a2,a3,a4,a8,b7,c,c8,d1,d8,h,j,m6,q,t]}}}}};{linarith only[A,C,D,E,U,a3,b7,c,c0,c5,d1,d8,e5,e7,f,h,j,p,q,u,x]}};{linarith only[D,E,G,M,Q,U,a1,a2,a3,a7,b9,c,d1,d9,e7,f,h,p,q,u,x,y]}};{linarith only[A,C,D,G,I,M,N,S,a4,a7,a9,b7,c,c1,d9,e7,f,h,p,q,r,t,x,y]}};{linarith only[A,B,C,D,G,I,N,S,a4,a7,b4,b7,c,c0,d6,e7,f,g5,h,p,t,x,y]}}
        ·rcases c2 with c2|c2
         ·rcases f6 with f6|f6
          {rcases X with X|X;{rcases q with q|q;{rcases j with j|j|j;{linarith only[A,D,E,I,K,U,X,c0,f6,f8,j,j2,r,t]};{rcases b5 with b5|b5;{rcases L with L|L;{linarith only[A,C,G,K,L,M,U,X,a3,b4,b5,c,c0,f,f6,j,r,t,x]};{rcases l4 with l4|l4;{linarith only[G,L,P,S,a0,a1,a7,b9,c,c0,f,h,j,l4,p,q,r,t,x,y]};{rcases c3 with c3|c3;{rcases j9 with j9|j9;{linarith only[C,G,J,L,P,S,a5,a7,b9,c,c0,f,h,j,j9,l4,q,r,t,y]};{rcases c8 with c8|c8;{linarith only[B,C,L,M,S,a0,a3,a9,b2,c,c3,c4,c8,d4,f6,j,j9,q,t]};{rcases n2 with n2|n2;{rcases V with V|V<;>linarith only[A,B,E,L,S,U,V,a0,a2,a6,a7,a9,b2,b5,c,c3,c8,h,h8,j9,l4,n2,p,q,t,x,y]};{rcases e6 with e6|e6;{linarith only[A,J,a6,a7,b2,c,c0,c8,d0,d4,e6,h,h6,j,j9,l4,n2,q,t,y]};{rcases V with V|V<;>linarith only[A,B,E,L,U,V,a0,a1,a2,a6,a7,a9,b1,b5,c,c8,d4,e6,h,j,l4,p,q,t,x,y]}}}}};{linarith only[E,F,G,I,L,Q,S,a1,a2,a3,b1,b5,b9,c,c1,c3,c5,f,h,j,j2,q,x]}}}};{linarith only[I,S,U,X,a2,b5,c5,c7,f6,f8,h,h8,j,j2,p,t]}};{linarith only[A,B,C,D,S,U,W,a3,b4,c,c0,c5,f,g5,h,j,p,q,t,x]}};{linarith only[A,D,I,N,P,Q,S,X,a0,a1,a7,b9,c,f,f2,f6,h,p,q,r,t,x,y]}};{rcases j with j|j|j;{rcases q with q|q<;>linarith only[A,C,D,E,F,G,I,M,N,P,Q,U,X,a0,a1,a2,a3,a7,b9,c,c2,d9,f,f6,h,j,p,q,r,t,u,x,y]};{linarith only[A,C,G,I,M,N,Q,U,X,a3,a7,c,c2,d6,f,h,j,p,r,t,x,y]};{linarith only[A,C,D,G,I,M,N,Q,X,a3,a7,c,c2,d6,d9,f,h,j,p,t,x,y]}}}
          ·rcases e6 with e6|e6
           ·rcases a8 with a8|a8
            ·rcases e3 with e3|e3
             ·rcases h3 with h3|h3
              ·rcases X with X|X
               ·rcases e7 with e7|e7
                {rcases m7 with m7|m7;{rcases q with q|q;{rcases n0 with n0|n0;{linarith only[a7,a8,a9,h,m9,n0,t]};{rcases L with L|L;{rcases g6 with g6|g6<;>linarith only[D,G,L,W,X,a7,a8,b1,c,c2,d3,e3,f,f2,f6,g3,g5,g6,h,h3,h5,h6,n0,p,q,r,t,x,y]};{linarith only[B,C,L,P,S,W,a0,a2,a4,a7,b8,c,c4,d4,f,f6,h,m7,p,q,t,x,y]}}};{linarith only[B,C,D,I,M,N,P,S,U,a0,a4,a7,b7,b8,c,e3,e5,f,h,q,u,y]}};{rcases g0 with g0|g0;{linarith only[Q,S,a6,d0,d5,g0,t]};{rcases e2 with e2|e2;{linarith only[B,C,D,I,N,P,S,W,a0,a3,a8,b7,c,c4,d3,e0,e2,e3,f,g0,m7,t]};{rcases j1 with j1|j1;{linarith only[B,P,W,a0,a1,a8,b8,c,c0,c4,d4,e0,e1,e2,f,f6,g0,g5,j1,t]};{rcases f0 with f0|f0;{rcases j3 with j3|j3;{rcases c6 with c6|c6;{linarith only[B,C,D,P,U,W,a0,a7,a9,c,c0,c1,c6,f,f6,g0,g5,h,j3,p,u,x,y]};{rcases q with q|q;{rcases b3 with b3|b3;{linarith only[C,G,P,a0,a7,b3,c,c4,c6,d4,e3,f,f0,f6,h,h3,h6,p,q,t,x,y]};{rcases V with V|V;{linarith only[V,a7,a9,b3,h,p,t]};{rcases L with L|L<;>linarith only[B,C,F,G,J,L,M,P,S,V,a0,a8,b1,b3,c,c2,c4,c6,c7,d4,e2,e3,e6,f,f6,g0,g3,h,p,t,x,y]}}};{linarith only[B,E,I,K,N,P,a0,a1,a7,b7,c,c6,d0,e3,e5,f,g0,h,j3,q,t,y]}}};{linarith only[B,D,I,N,P,Q,W,X,a0,a1,a4,a7,b7,c,e3,f,f0,f6,h,j3,p,t,x,y]}};{linarith only[A,B,C,D,J,K,S,U,W,a7,a9,c,c1,e2,e6,e7,f,f0,g0,h,j1,y]}}}}}}
                ·linarith only[A,B,P,S,U,W,X,a0,a1,a4,a7,b7,c,d6,e7,f,f6,g5,h,p,t,x,y]
               ·linarith only[C,G,I,N,P,Q,X,a0,a7,a9,b6,c,c1,c2,e3,f,f6,g5,h,h6,p,u,x,y]
              ·linarith only[A,C,D,P,a0,a6,a7,c,c0,d0,d4,d5,e3,e5,f,f6,h,h3,p,t,x,y]
             {rcases j with j|j|j;{rcases X with X|X<;>linarith only[A,D,E,G,I,M,N,U,X,a4,a7,c,c2,e3,f,f6,f8,h,j,p,r,t,x,y]};{rcases X with X|X;{rcases f1 with f1|f1;{rcases g0 with g0|g0;{linarith only[A,E,S,U,b7,d5,e3,g0,r,t]};{rcases j0 with j0|j0;{linarith only[A,B,E,I,J,N,Q,U,a1,a7,b7,c,e3,e6,f,h,h0,j,j0,p,r,t,x,y]};{rcases V with V|V;{rcases d7 with d7|d7|d7;{linarith only[K,M,P,S,V,X,a0,a7,a9,b6,d7,f1,j,j0,t]};{linarith only[M,P,V,a0,a7,a9,d7,t]};{rcases L with L|L;{linarith only[A,K,L,P,U,V,X,a0,a7,a9,f1,j0,t]};{rcases j8 with j8|j8<;>linarith only[A,B,C,F,I,L,M,N,P,S,U,a0,a4,a7,b7,c,d7,f6,g0,h,j,j0,j8,r,t,y]}}};{linarith only[F,G,J,M,V,X,a1,b1,c,c1,e3,e6,f,f6,g0,h,j,j6,p,r,x,y]}}}};{linarith only[G,P,S,a0,a1,a6,a7,b8,c,c2,d3,d5,f,f1,h,j,p,r,t,x,y]}};{linarith only[C,F,G,I,J,M,N,Q,X,a7,c,c2,e6,f,f6,h,j,p,r,t,u,x,y]}};{linarith only[A,B,D,F,G,I,J,N,S,U,W,a1,a7,c,e3,e6,f,h,j,p,t,x,y]}}
            ·linarith only[B,C,D,F,J,S,W,a2,a3,a4,a8,b4,b8,c,c4,d3,e6,f,f6,h,t]
           {rcases X with X|X;{rcases j0 with j0|j0;{rcases c6 with c6|c6;{linarith only[A,B,C,D,a0,a6,a7,b8,c,c6,d0,d4,e5,e6,f,f6,g5,h,p,t,x,y]};{rcases L with L|L;{rcases g1 with g1|g1;{rcases f1 with f1|f1;{rcases b5 with b5|b5;{rcases g6 with g6|g6<;>linarith only[A,B,C,G,K,L,M,U,W,X,a0,a1,a7,b1,b5,b6,c,c6,d3,e0,e6,f,f1,g1,g3,g6,h,h0,h5,j0,r,t,x,y]};{linarith only[A,B,C,D,L,U,X,a2,a3,b5,b6,c,c5,c7,f,f2,f8,h,j0,p,t]}};{linarith only[B,D,a0,a1,a6,b1,b8,c,d3,d9,e6,f,f1,f2,g1,h,h5,j0,p,r,x]}};{linarith only[C,G,J,K,L,X,a5,b6,c,c2,c6,d3,f,g1,g3,h,j0,r,t]}};{linarith only[B,I,L,M,N,S,U,a0,a1,a4,a7,b7,c,c6,e5,e6,f,f6,h,p,r,t,x,y]}}};{linarith only[A,G,S,U,W,X,a0,a2,b6,c,c2,d3,e1,e6,f,f6,f8,h,j0,p,t,x]}};{linarith only[A,D,G,I,M,N,X,a0,a1,a4,a7,b7,c,c2,d6,e6,f,f6,h,p,r,t,x,y]}}
         ·linarith only[D,F,I,N,Q,W,a1,a2,a4,a7,a9,b6,c,c1,c2,d5,d9,f,h,p,r,u,x,y]
       ·rcases k0 with k0|k0
        {rcases c2 with c2|c2;{rcases f4 with f4|f4;{rcases l3 with l3|l3;{rcases f1 with f1|f1;{rcases d1 with d1|d1;{rcases h3 with h3|h3;{rcases L with L|L;{rcases n with n|n<;>linarith only[A,C,F,J,K,L,U,W,a5,b2,c,c2,d1,d3,f,g3,h,h3,n,r,u,y]};{rcases k4 with k4|k4;{linarith only[C,D,E,I,K,N,P,Q,U,a0,a4,a5,b7,c,d1,f,f4,h,h0,k4,l3,u,y]};{rcases t with t|t<;>linarith only[B,C,D,J,L,P,S,W,a0,a2,a4,a5,b4,b8,c,c4,d4,e5,f,f1,f2,h,k4,l3,p,r,t,x,y]}}};{linarith only[A,C,D,P,U,W,a0,a5,a6,c,c2,d5,f,f4,h,h3,l3,p,r,u,x,y]}};{linarith only[B,C,D,G,M,P,a0,a5,b6,c,d1,d6,f,f4,h,l3,p,r,u,x,y]}};{linarith only[B,C,D,F,P,W,a0,a5,a6,b8,c,d3,f,f1,f4,h,p,r,u,x,y]}};{linarith only[A,B,C,D,E,I,N,P,Q,a0,a4,a5,b7,c,f,f2,f4,h,k0,l3,p,u,x,y]}};{rcases n with n|n<;>linarith only[A,B,C,D,F,I,J,N,P,U,W,a5,b2,b9,c,f,f2,f4,h,h0,k0,n,p,r,u,x,y]}};{linarith only[D,F,I,N,P,W,a0,a1,a4,a5,b6,b7,c,c2,d5,d9,f,h,k0,p,r,u,x,y]}}
        ·rcases f4 with f4|f4
         {rcases e7 with e7|e7;{rcases n7 with n7|n7;{rcases q with q|q;{rcases X with X|X;{rcases g8 with g8|g8;{rcases f5 with f5|f5;{rcases j with j|j|j;{linarith only[A,D,E,G,I,K,M,P,U,X,a0,a1,a3,b4,c,f,f5,j,j2,r,u]};{rcases n with n|n<;>linarith only[A,B,E,F,J,U,a1,a2,a5,a6,b2,b9,c,d0,d4,e5,f,f5,g8,h,j,n,p,q,r,u,x,y]};{linarith only[g8,j]}};{linarith only[f5,k0,q]}};{linarith only[A,B,C,D,E,J,U,a5,b7,c,c0,c4,c5,e5,e7,f,g8,h,p,q,u,x,y]}};{linarith only[C,D,F,G,M,X,a9,b6,c,c1,d9,e1,e7,f,f4,h,q,u]}};{linarith only[A,D,I,N,P,Q,S,a0,a1,a4,a5,b7,b9,c,f,f2,f4,h,n7,p,q,u,x,y]}};{linarith only[A,C,D,I,N,P,Q,S,a0,a4,a5,b7,b9,c,f,f2,f4,h,k0,n7,p,u,x,y]}};{linarith only[A,B,C,D,F,I,J,N,S,U,W,a4,a5,b7,c,c0,e7,f,g5,h,u,y]}}
         {rcases e7 with e7|e7;{rcases g8 with g8|g8;{rcases c2 with c2|c2;{rcases t with t|t;{rcases q with q|q;{rcases b5 with b5|b5;{linarith only[A,G,J,Q,U,W,a1,a5,b5,b9,c,e7,f,f4,h,h8,p,q,r,t,x,y]};{rcases f5 with f5|f5;{rcases m3 with m3|m3;{rcases n with n|n<;>linarith only[A,B,C,E,J,K,S,U,a2,a5,b2,b5,c,d6,e7,f,f2,f4,h,h0,h8,m3,n,p,q,r,t,y]};{linarith only[G,J,M,U,a1,a2,a4,a5,b5,c,c2,c5,c7,e7,f,f4,f5,g8,h,h8,m3,u,y]}};{linarith only[f5,k0,q]}}};{linarith only[A,D,F,G,I,J,M,N,S,a1,a4,a5,a9,b7,c,c1,c2,f,h,p,q,r,t,x,y]}};{rcases c8 with c8|c8;{linarith only[C,F,G,J,K,M,S,a5,c,c2,c8,e1,f,f4,h,h8,k0,r,t,y]};{rcases q with q|q;{rcases e4 with e4|e4<;>linarith only[A,C,F,G,J,Q,U,a5,a9,b9,c,c8,e4,f,f4,h,h8,p,q,r,t,x,y]};{rcases j with j|j|j<;>linarith only[A,C,D,E,G,I,M,N,P,S,a0,a1,a4,a5,b7,c,c2,d6,f,f8,g8,h,j,k0,p,q,r,t,x,y]}}}};{linarith only[C,D,F,I,J,N,Q,W,a5,a9,b6,c,c1,c2,d5,d9,f,h,p,r,u,x,y]}};{linarith only[A,B,C,I,J,N,U,W,a4,a5,b7,b9,c,e7,f,f4,g8,h,p,u,x,y]}};{linarith only[A,B,C,D,F,G,I,J,N,S,U,a4,a5,b7,c,e7,f,f4,h,p,u,x,y]}}
      {rcases d7 with d7|d7|d7;{linarith only[A,B,C,D,E,I,M,N,P,Q,a0,a4,b6,b8,c,d6,d7,e1,g5,u]};{linarith only[A,B,C,D,E,I,M,N,Q,a3,a4,b4,b6,b8,c,c5,d6,d7,u]};{rcases j with j|j|j;{linarith only[A,D,E,F,I,M,N,P,Q,a0,a1,a4,b6,b9,c,d7,e1,j,r,u]};{rcases n with n|n<;>linarith only[A,B,E,I,M,N,P,Q,a0,a1,a3,a4,a5,b2,b6,b8,c,d6,d7,e1,j,n,r,u]};{linarith only[A,B,D,E,F,I,M,N,P,Q,a0,a1,a3,a4,b6,b8,c,d7,j,u]}}}
     {rcases k3 with k3|k3;{linarith only[D,G,K,P,W,a0,a1,a6,b9,c,c0,c4,d2,d4,f,h,h7,j6,k3,p,r,u,x]};{rcases n with n|n;{linarith only[D,E,G,I,J,K,W,a1,a2,a5,a6,a7,c,c0,c4,c7,d2,d3,f,h,j2,k3,n,p,r,u]};{rcases k8 with k8|k8;{rcases a8 with a8|a8;{rcases d1 with d1|d1;{rcases h4 with h4|h4;{rcases b3 with b3|b3;{linarith only[B,D,E,F,I,K,N,P,Q,S,a0,a2,b1,b2,b3,c,d2,f,f2,h,h4,h5,k3,k8,n,p,u,x]};{rcases j1 with j1|j1;{linarith only[D,P,W,a0,a6,a8,b1,b2,b4,c,c7,d1,d2,d6,d9,e0,f,h4,h5,j1,k3,k8,n,r]};{rcases c9 with c9|c9;{rcases j with j|j|j;{rcases V with V|V<;>linarith only[E,F,P,V,W,a8,b1,b2,b3,b6,c,c5,c7,c9,d1,d2,d3,d4,d5,e0,f,g3,h5,j,j1,k3,k8,p]};{rcases V with V|V<;>linarith only[A,B,E,F,J,K,P,Q,V,a2,b1,b2,c,c5,c7,c9,d0,d2,d4,e5,f,h,h5,j,k3,k8,n,p]};{linarith only[A,B,D,E,F,I,J,N,U,a8,b2,b7,c,c0,c9,e1,e5,f,g5,h,j,p,u]}};{linarith only[A,D,E,F,J,U,a8,b2,b4,b7,c,c0,c9,d1,d2,f,f2,h,h4,h7,n,p,u]}}}};{linarith only[A,B,D,F,J,K,P,U,W,b1,b2,b8,c,c7,d2,d3,f,g5,h,h4,h5,k3,k8,n,p]}};{linarith only[D,F,G,I,J,N,Q,U,a8,b1,b2,b9,c,c7,d1,d2,d9,f,h,h5,h6,k3,k8,n,p]}};{linarith only[A,B,D,E,F,I,J,N,U,a3,a8,b2,b4,b7,b8,c,c5,e5,f,h,n,p,u]}};{linarith only[A,B,D,E,F,J,K,U,a6,a7,a9,b2,b7,b8,c,c5,d2,e5,f,h,h7,k8,m9,n,p,u]}}}}
   ·rcases b0 with b0|b0
    ·rcases j with j|j|j
     ·rcases p with p|p
      ·rcases b3 with b3|b3
       ·linarith only[A,D,E,F,G,I,N,P,Q,W,a0,a1,b3,c,c1,d3,e1,f,h,j,r,u,x]
       {rcases k5 with k5|k5;{rcases g9 with g9|g9;{rcases n1 with n1|n1;{rcases a4 with a4|a4;{rcases g7 with g7|g7;{linarith only[A,D,E,G,I,a1,a2,a3,b4,b9,c,c0,f,g7,g9,h,j,j2,p,r,u,x]};{rcases c2 with c2|c2;{rcases c3 with c3|c3;{rcases X with X|X;{rcases l1 with l1|l1;{rcases t with t|t<;>linarith only[a9,b3,c1,g7,h,h7,l1,t]};{rcases c9 with c9|c9;{linarith only[B,E,J,K,W,X,a4,b1,b2,b3,c,c3,c4,c7,c9,d2,d3,f,g3,j,k5,l1,r,u]};{rcases k1 with k1|k1;{linarith only[E,G,K,M,X,b0,b1,b3,b8,c,c2,c3,c7,d2,e0,f,f8,g3,j,k1,l1]};{rcases c6 with c6|c6;{linarith only[E,c6,g5,j]};{rcases m8 with m8|m8;{rcases b5 with b5|b5<;>linarith only[B,C,D,E,G,J,K,M,W,X,a2,a5,a6,b1,b5,b8,c,c2,c5,c6,c7,d2,d9,f,f8,g7,h,j,k1,l1,m8,p,r,x]};{linarith only[E,F,K,X,a0,b0,b1,b6,c9,f8,h5,j,k1,m8,n1,p,x]}}}}}};{rcases q with q|q<;>linarith only[A,C,D,F,G,I,N,X,a3,a4,a9,b3,b9,c,c1,c3,d9,e1,f,f2,h,j,p,q,r,u,x]}};{linarith only[E,G,I,M,N,a2,b0,b1,c,c2,c3,c5,e1,f,f8,h,h8,j,j2,p,x]}};{linarith only[C,D,E,F,I,N,W,a2,a4,b0,b6,c,c1,c2,d5,d9,e1,f,h,p,u,x]}}};{linarith only[A,C,D,E,F,G,I,N,Q,a3,a4,b6,b9,c,c1,f,h,j,p,r,u,x]}};{linarith only[B,C,D,E,J,K,W,a2,a5,b4,c,c4,c5,d3,e1,f,g9,h,j,k5,m9,n1,u]}};{linarith only[C,D,E,G,W,a3,b4,b6,c,c1,c4,d3,d4,f,g9,h,j,p,r,u,x]}};{linarith only[A,B,C,D,E,I,K,N,W,a0,a2,b0,b2,b6,c,d6,e1,f,h,j,k5,p,u,x]}}
      {rcases n with n|n;{linarith only[A,C,D,E,G,I,J,K,W,a2,a3,a5,c,c0,d3,f,h,j,j2,n,p,r,u]};{rcases c3 with c3|c3;{rcases d8 with d8|d8;{rcases j7 with j7|j7;{rcases g1 with g1|g1;{rcases n3 with n3|n3;{linarith only[c1,c3,h5,j6,n3]};{rcases m5 with m5|m5;{rcases V with V|V<;>linarith only[A,B,D,E,J,P,V,W,a7,a9,b0,b2,b6,c,c3,c4,d3,d6,f,g1,g3,h,h5,j,j7,m5,n,n3,p,u]};{linarith only[A,B,D,F,K,M,a0,b0,b1,b2,b6,c,c4,c5,d8,d9,g1,h5,m5,n]}}};{linarith only[B,E,F,J,K,W,b0,b2,b6,c,d3,f,g1,g3,h,j,j7,n,u]}};{linarith only[D,G,K,M,P,a0,a3,a6,b2,b4,c,c1,d6,d8,d9,f,h,j7,n,u]}};{linarith only[D,E,G,J,K,P,a2,a3,a9,b2,b4,c,c3,d0,d6,d8,f,f2,h,j,n,p,u]}};{linarith only[E,F,G,J,K,M,Q,a2,b0,b1,b2,b4,c,c3,c5,d0,e1,f,f8,h,j,n,p]}}}
     ·rcases y with y|y
      ·rcases U with U|U
       ·rcases l6 with l6|l6
        ·rcases f3 with f3|f3
         ·rcases p with p|p
          {rcases a8 with a8|a8;{rcases c8 with c8|c8;{rcases f5 with f5|f5;{linarith only[C,K,M,P,a0,a6,a8,b9,c,c0,c8,d2,e0,f3,f5,h6,j,r,u]};{rcases b3 with b3|b3;{linarith only[A,B,C,E,I,K,N,P,Q,a0,b3,b7,b8,c,c1,c8,d2,f3,h,j,r,u,x]};{rcases c9 with c9|c9;{linarith only[F,G,K,M,a6,b2,b3,b8,c,c5,c7,c8,c9,d0,d2,d4,f,f3,g3,j,u]};{rcases n with n|n<;>linarith only[C,F,G,M,a5,a6,b0,b3,b8,c,c4,c7,c8,c9,d2,d4,d5,f,f3,f5,j,n,r,u]}}}};{rcases L with L|L;{rcases d1 with d1|d1;{rcases t with t|t<;>linarith only[G,K,L,M,U,a8,c,c1,d1,d2,d5,f,f3,h,j,p,r,t,x]};{linarith only[A,C,F,G,I,L,M,N,U,b6,c,c1,d1,d2,f,f3,h,j,p,r,u,x]}};{rcases q with q|q;{rcases n with n|n<;>linarith only[A,B,C,E,F,L,a2,a5,a6,b2,c,c4,c5,c8,d0,d2,f3,h,j,n,p,q,r,u,x]};{linarith only[A,B,C,E,F,I,N,b6,b7,b8,c,c1,c8,d2,f3,h,j,p,q,r,u,x]}}}};{rcases e4 with e4|e4;{rcases q with q|q;{rcases L with L|L;{linarith only[C,F,G,K,L,M,a8,c,d2,d5,f,f3,h,j,p,q,r,u,x]};{rcases c8 with c8|c8;{linarith only[A,B,E,F,L,M,a1,a2,a6,a8,b8,c,c5,c8,d2,f3,h,j,q,u]};{rcases k2 with k2|k2<;>linarith only[A,B,C,E,F,K,L,a2,a6,a8,a9,b1,b9,c,c5,c8,d2,d6,e4,f3,h,j,k2,p,p0,q,r,u,x]}}};{linarith only[A,B,C,E,F,I,N,a8,b6,b7,b8,c,d2,f,f2,f3,h,j,p,q,r,u,x]}};{linarith only[a8,e4]}}}
          {rcases c9 with c9|c9;{linarith only[A,B,E,F,J,K,a2,b2,c,c4,c5,c9,d0,d2,d4,e5,f,f3,h,j,p,r,u]};{rcases e4 with e4|e4;{rcases m2 with m2|m2;{rcases L with L|L;{linarith only[C,F,G,J,K,L,M,U,a9,c,d2,d5,e4,f,f3,h,j,m2,p,r,u]};{rcases n with n|n<;>linarith only[E,F,G,J,K,L,a1,a2,a5,a6,b0,c,c0,c4,c9,d2,d4,f,f3,h,h6,j,n,p,r,u]}};{rcases k4 with k4|k4;{linarith only[A,E,G,I,J,S,a1,a2,b4,b9,c,c0,d2,f,f3,h,j,j2,k4,m2,p,r,u]};{rcases k6 with k6|k6;{rcases g4 with g4|g4;{linarith only[B,C,F,G,J,P,a6,a9,c,d2,f,f3,g4,h,j,m2,p,r,u]};{rcases L with L|L<;>linarith only[B,F,G,J,L,M,S,W,a1,a6,b1,b4,b8,c,c4,d2,d4,d5,f,f3,g4,h,j,k4,k6,p,r,u]}};{linarith only[G,J,P,a1,a6,b4,b8,c,d2,d3,d5,f,f3,h,j,k6,p,r,u]}}}};{rcases b3 with b3|b3;{linarith only[A,B,E,I,K,N,P,Q,W,a0,a1,b3,b7,b8,c,c1,d2,f,f3,h,j,r,u,x]};{rcases n with n|n<;>linarith only[E,F,G,J,a1,a5,a6,b0,b3,b7,b9,c,c0,c7,c9,d2,e4,f,f3,h,j,n,p,r,u]}}}}
         ·rcases p with p|p
          ·rcases a4 with a4|a4
           ·rcases f7 with f7|f7
            ·rcases c8 with c8|c8<;>linarith only[B,C,G,K,M,a3,a6,a7,a9,b9,c,c1,c8,d6,f,f7,h,j,p,r,u,x,y]
            ·rcases g1 with g1|g1
             ·rcases h9 with h9|h9
              {rcases c8 with c8|c8;{rcases b3 with b3|b3;{linarith only[A,B,C,I,K,N,P,Q,a0,a4,b1,b3,b7,b8,c,c1,c8,f7,h,j,r,x,y]};{rcases L with L|L<;>linarith only[B,C,F,G,K,L,M,S,b0,b1,b3,b6,b8,c,c4,c7,c8,d4,d5,e0,f,f7,h9,j,j6,y]}};{rcases b3 with b3|b3;{linarith only[B,I,K,N,P,Q,S,a0,a1,b1,b3,c,c1,c8,d3,d6,f7,h,j,r,u,x,y]};{rcases c3 with c3|c3;{rcases j5 with j5|j5;{rcases m1 with m1|m1;{rcases d1 with d1|d1;{rcases e8 with e8|e8<;>linarith only[E,F,K,a1,a9,b3,b7,c,c1,c3,c8,d1,e8,f3,f7,h,h7,h9,j,j6,m1,p,r,u,x,y]};{linarith only[A,C,F,G,I,M,N,U,b9,c,d1,e0,f,h9,j,j5,m1,p,r,u,x,y]}};{rcases g4 with g4|g4;{rcases t with t|t<;>linarith only[a9,c1,g4,h,t]};{rcases L with L|L;{rcases f0 with f0|f0<;>linarith only[A,C,F,G,I,K,L,M,N,U,b1,b3,c,c7,d5,e0,f,f0,g4,h,h9,j,j5,p,r,x,y]};{linarith only[B,F,I,L,N,S,a1,a4,b1,b7,b8,c,c1,c8,g4,h,j,j5,m1,p,r,x,y]}}}};{rcases L with L|L<;>linarith only[A,C,F,G,I,L,M,N,Q,S,U,a1,a4,b1,b3,b6,b7,b9,c,c3,c8,e0,f,f7,h,h9,j,j5,p,r,x,y]}};{rcases n4 with n4|n4<;>linarith only[C,F,G,K,M,P,S,U,a0,a1,a7,b1,b3,b6,c,c3,c7,d5,e0,f,f7,h9,j,l6,n4,r,y]}}}}
              {rcases e4 with e4|e4;{rcases j5 with j5|j5;{rcases k5 with k5|k5;{rcases e8 with e8|e8;{linarith only[A,B,C,E,I,K,N,W,a9,b7,b8,c,d6,e8,f,f7,h,h7,h9,j,j6,r,u,x,y]};{rcases n with n|n<;>linarith only[B,E,I,J,K,N,a1,a2,a4,a5,b1,b4,b8,c,c5,c7,e4,e8,f,f3,h,h0,j,j5,k5,n,p,r,x,y]}};{linarith only[A,B,C,I,K,N,S,a0,a9,b2,b8,c,d6,e1,e4,f,f2,h,j,k5,p,r,u,x]}};{linarith only[A,B,C,G,I,N,S,a4,b1,b6,b7,c,d6,e4,f,f7,g1,h,h5,h9,j,j5,p,r,x]}};{linarith only[e4,h9]}}
             {rcases g0 with g0|g0;{linarith only[E,a6,b7,d5,g0]};{rcases q with q|q;{rcases d8 with d8|d8;{rcases h3 with h3|h3;{rcases c9 with c9|c9;{linarith only[A,F,G,M,Q,a6,b1,b2,b8,c,c5,c9,d8,f,f7,g0,h,j,q,r,y]};{rcases f5 with f5|f5;{rcases a8 with a8|a8<;>linarith only[A,B,C,K,M,P,S,a0,a8,b1,b4,b9,c,c0,c5,d6,d8,e0,f5,f7,h,h3,j,j6,q,r,y]};{rcases n with n|n<;>linarith only[A,F,G,M,a1,a5,b0,b1,b8,c,c5,c9,d4,d8,f,f5,f7,g0,h,j,n,q,r,y]}}};{linarith only[G,K,M,P,a0,a1,b1,b4,c,d5,d8,d9,f,f7,h,h3,j,l6,r,y]}};{rcases c8 with c8|c8;{linarith only[c8,d8]};{rcases n with n|n<;>linarith only[A,B,F,J,K,U,a1,a5,a6,b1,b2,c,c5,c8,d0,f7,g1,h,j,j6,n,p,q,r,u,x,y]}}};{linarith only[A,B,C,F,I,J,N,S,W,a4,a5,b1,b7,c,c1,f,f7,g0,g1,h,j,j6,p,q,r,x]}}}
           {rcases g2 with g2|g2|g2;{linarith only[A,B,C,E,F,I,M,N,Q,a4,a7,b0,b6,b8,c,e1,g2,h,j,u,y]};{linarith only[A,B,C,E,F,I,M,N,Q,a3,a4,a7,b0,b6,b8,c,g2,h,j,u,y]};{rcases V with V|V<;>linarith only[A,B,E,F,I,M,N,Q,V,a1,a2,a4,a7,a9,b0,b1,b6,b8,c,c1,g2,h,j,r,u,y]}}
          {rcases f7 with f7|f7;{linarith only[C,E,G,J,P,a6,a7,a9,b4,b7,b9,c,d6,f,f7,h,j,p,r,u,y]};{rcases b3 with b3|b3;{linarith only[A,B,C,E,I,K,N,P,Q,W,a0,b1,b3,b7,b8,c,c1,f,f7,h,j,r,x,y]};{rcases n with n|n<;>linarith only[A,B,C,E,F,G,J,K,S,U,W,a2,a5,a6,b0,b1,b2,b3,c,c5,c7,d0,d3,d4,e5,f,f7,h,j,l6,n,p,u,y]}}}
        ·linarith only[G,I,M,N,S,U,W,a1,a2,b0,b1,b6,c,c5,d6,e1,f,f8,h8,j2,j6,l6]
       {rcases p with p|p;{rcases k7 with k7|k7;{rcases q with q|q;{rcases a8 with a8|a8;{rcases V with V|V;{linarith only[E,G,V,a1,a6,a7,a9,b7,b9,c,c1,d6,f,h,j,p,q,r,u,x,y]};{rcases X with X|X<;>linarith only[C,F,G,M,Q,S,U,V,X,a8,b1,b6,c,c0,c5,d5,d9,e0,f,j,k7,p,q,r,x,y]}};{rcases n with n|n<;>linarith only[A,B,C,E,F,U,a2,a3,a5,a6,a8,b2,c,c5,e5,f,h,h0,j,n,p,q,r,u,x]}};{linarith only[A,B,E,I,N,a1,a3,b6,b7,b8,c,c1,d6,f,f2,h,j,p,q,r,u,x]}};{rcases q with q|q;{rcases c9 with c9|c9;{linarith only[A,B,E,F,U,a2,a6,b2,c,c5,c9,d4,e5,f,h,j,k7,p,q,r,u,x]};{rcases L with L|L;{rcases V with V|V;{linarith only[A,G,L,U,V,a1,a6,a7,a9,c,c1,d3,d6,f,h,j,k7,p,q,r,u,x]};{rcases d1 with d1|d1<;>linarith only[A,C,E,F,G,K,L,M,Q,U,V,a2,b1,c,d1,d5,f,h,j,j6,k7,p,q,r,u,x]}};{rcases V with V|V;{linarith only[A,E,F,G,V,a1,a7,a9,b7,b9,c,c1,c4,f,h,j,k7,p,q,r,u,x]};{rcases n with n|n<;>linarith only[A,B,C,E,F,L,U,V,a2,a5,a6,b0,b1,c,c9,d0,e5,f,h,j,n,p,q,r,x,y]}}}};{linarith only[A,B,C,E,F,I,N,b6,b7,b8,c,c1,f,f2,h,j,k7,p,q,r,u,x]}}};{rcases V with V|V;{rcases t with t|t<;>linarith only[V,a7,a9,c1,h,t]};{rcases n with n|n<;>linarith only[A,B,C,E,F,G,J,K,Q,V,a2,a5,a6,b0,b1,b2,c,c0,c5,d0,d4,e5,f,h,h6,j,n,p,r,y]}}}
      {rcases q with q|q;{rcases d8 with d8|d8;{rcases n with n|n<;>linarith only[C,F,G,J,M,P,a5,a6,b0,b2,b8,c,c4,c5,d0,d4,d5,d8,f,g3,h,j,n,q,r,u,y]};{rcases g7 with g7|g7;{linarith only[A,B,E,G,J,M,a1,a2,a5,b4,b8,c,c0,c1,c4,f,g7,h,h0,j,u,y]};{rcases e4 with e4|e4;{rcases d7 with d7|d7|d7;{linarith only[d7,d8]};{rcases n with n|n<;>linarith only[A,B,C,E,F,I,J,K,M,S,a2,a3,a5,a6,b2,b4,b9,c,c0,c5,d0,d7,d8,g7,h,j,j2,n,q,r,u,y]};{rcases n with n|n<;>linarith only[A,B,E,F,J,K,M,Q,a1,a2,a5,a6,a9,b2,c,c5,d0,d7,d8,e4,h,j,n,q,r,u,y]}};{rcases c2 with c2|c2;{rcases g2 with g2|g2|g2;{linarith only[d8,g2]};{rcases b5 with b5|b5;{rcases n with n|n<;>linarith only[A,B,C,E,F,I,J,M,Q,a3,a5,a6,b2,b4,b5,b7,b9,c,c0,c1,d0,d4,d8,g2,h,j,n,q,r,u,x,y]};{linarith only[A,B,E,I,J,M,Q,a1,a5,b4,b5,b7,b8,c,c7,d6,e0,e4,g2,j,r,u,y]}};{rcases L with L|L;{linarith only[C,F,G,J,K,L,M,P,a5,c,c2,d8,f,g2,g7,h,j,r,u,y]};{rcases n with n|n<;>linarith only[A,B,C,E,F,J,K,L,M,a2,a5,a6,b0,b2,c,c1,c5,d0,g2,h,j,n,q,u,y]}}};{linarith only[C,E,F,G,J,M,W,a2,a5,b0,b6,c,c1,c2,d0,d5,f,h,j,q,u,y]}}}}};{linarith only[A,B,C,E,F,I,J,M,N,a5,b6,b7,b9,c,c1,f,h,h0,j,q,r,u,y]}}
     ·linarith only[b0,j]
    ·rcases p with p|p
     {rcases q with q|q;{rcases j3 with j3|j3;{rcases k2 with k2|k2;{rcases d1 with d1|d1;{rcases c3 with c3|c3;{rcases m4 with m4|m4;{rcases t with t|t;{rcases n with n|n<;>linarith only[A,B,D,E,K,M,a0,a2,a3,a5,b0,b2,b8,c,c5,d6,f,h,h0,m4,n,p,q,r,t,x]};{linarith only[a0,a9,b0,c3,h,m4,p,q,r,t,x]}};{rcases c6 with c6|c6;{linarith only[D,Q,b0,b4,c4,c6,q]};{rcases n6 with n6|n6;{linarith only[P,a0,b0,h7,j6,n6,q,r,x]};{rcases V with V|V;{rcases t with t|t<;>linarith only[V,a7,a9,c1,h,t]};{rcases c9 with c9|c9;{linarith only[A,B,E,F,J,K,V,a2,b1,b2,c,c1,c6,c7,c9,d0,d1,d2,e5,f,h,j3,m4,n6,r]};{rcases n with n|n<;>linarith only[a5,b0,b4,c9,n,q,r]}}}}}};{linarith only[G,I,M,S,a2,b0,b1,b4,c,c3,c5,d0,d1,d5,e1,f,f8,h7,j2,j3,k2,q,x]}};{linarith only[C,D,E,F,G,I,M,N,a2,b9,c,d0,d1,d2,f,h,h7,j3,p,q,r,u,x]}};{rcases e4 with e4|e4<;>linarith only[A,B,C,D,E,F,G,K,M,S,W,a2,b0,b1,b4,b6,c,c4,c5,d0,d2,d5,d9,e0,e4,f,f8,h,j3,k2,p,p0,q,x]}};{rcases d1 with d1|d1;{rcases n with n|n<;>linarith only[A,D,E,K,Q,a2,a3,a5,b0,b2,b4,c,d1,d5,f,h,h0,j3,n,p,q,r,u,x]};{linarith only[C,D,E,G,I,M,N,a2,a3,b0,b4,b9,c,c1,d1,d9,f,h,p,q,u,x]}}};{linarith only[A,B,C,D,E,F,I,N,W,a3,b6,b7,b8,c,c1,f,h,p,q,r,u,x]}}
     {rcases a4 with a4|a4;{rcases n with n|n;{linarith only[a5,b0,n,r]};{rcases b5 with b5|b5;{rcases e7 with e7|e7;{rcases g4 with g4|g4;{linarith only[B,D,G,J,K,W,a6,a9,b2,b9,c,c1,e1,e7,f,g4,h,n,p,r,u]};{rcases c3 with c3|c3;{rcases a8 with a8|a8;{rcases X with X|X;{rcases b3 with b3|b3;{linarith only[B,D,F,I,K,N,P,Q,S,a0,a2,a3,a4,b1,b2,b3,b8,c,f,f2,g4,h,n,p,x]};{rcases e8 with e8|e8;{linarith only[b3,e8,g4,h7]};{rcases L with L|L<;>linarith only[A,B,E,G,J,K,L,S,X,a2,a6,a8,b0,b1,b2,b4,c,c3,c7,d0,d2,d3,d5,d6,e0,e5,e7,e8,f,f2,g3,g4,h,h0,n,p]}}};{linarith only[D,F,G,I,J,M,N,Q,X,a9,b2,c,c3,d0,d9,e1,e7,f,h,n,p,u]}};{linarith only[B,D,E,I,K,N,W,a2,a3,a8,b1,b2,b5,b8,c,c4,d3,e7,f,g4,h,n,u,x]}};{linarith only[B,G,J,K,Q,S,a2,b0,b1,b2,b5,b8,c,c3,d0,e1,e7,f,f8,g3,h,n,p,x]}}};{linarith only[A,B,D,E,F,I,J,K,N,W,a3,b2,b4,b7,c,c1,e7,f,g5,h,n,p,u]}};{linarith only[A,B,D,F,I,J,K,N,S,a6,b2,b4,b5,c,c5,c7,e1,e5,f,h,n,p,u]}}};{linarith only[A,B,C,D,E,F,I,J,N,Q,a3,a4,b4,b6,b8,c,c5,f,f2,h,p,u]}}
 ·rcases p with p|p
  ·rcases b5 with b5|b5
   ·rcases a4 with a4|a4
    ·rcases f1 with f1|f1
     ·rcases h1 with h1|h1
      ·rcases c2 with c2|c2
       ·rcases P with P|P
        ·linarith only[D,E,F,G,I,J,K,P,Q,a1,b4,b9,c,c0,c4,d0,e1,f,j2,r,u]
        ·rcases b0 with b0|b0
         ·rcases X with X|X
          ·rcases c3 with c3|c3
           ·rcases a8 with a8|a8
            {rcases y with y|y;{rcases q with q|q;{rcases e3 with e3|e3;{rcases j8 with j8|j8;{rcases f9 with f9|f9;{rcases e6 with e6|e6;{rcases n5 with n5|n5;{linarith only[E,G,J,M,Q,a2,a8,b0,c0,c4,e0,e3,e6,f,f9,h8,j8,n5]};{rcases V with V|V<;>linarith only[A,B,E,F,Q,V,a2,a6,a7,a9,b0,b1,c,c4,d0,e3,e5,f,f9,h,j8,n5,q,u,y]}};{rcases V with V|V<;>linarith only[A,B,E,Q,V,a0,a1,a2,a6,a7,a9,b0,b7,c,c3,c4,d0,e3,e5,e6,f,f9,h,q,u,y]}};{linarith only[d5,f9,j8]}};{rcases g9 with g9|g9;{rcases V with V|V<;>linarith only[K,M,Q,V,W,a7,a8,a9,b0,c,c0,c2,c3,c4,e0,e3,f,f1,g9,j8,u,y]};{linarith only[D,E,Q,a2,b5,c0,c4,e3,f1,g9,x]}}};{rcases n with n|n<;>linarith only[A,D,F,G,K,Q,a1,a5,a6,a7,b2,b9,c,e3,f,f2,h,n,p,q,r,u,x,y]}};{linarith only[A,C,D,F,I,N,Q,S,a7,b5,b9,c,f,f2,h,h1,p,q,r,u,x,y]}};{rcases q with q|q;{rcases L with L|L;{rcases d8 with d8|d8;{rcases g9 with g9|g9;{rcases c9 with c9|c9;{linarith only[D,F,J,K,L,M,P,W,X,b2,b4,c,c9,d3,f,g3,h,r,u,y]};{rcases n with n|n<;>linarith only[D,F,J,K,L,M,Q,W,X,a1,a5,a8,b0,c,c4,c9,d3,e0,f,g3,g9,n,u,y]}};{linarith only[A,C,D,J,Q,a5,a6,b4,b5,c,c0,d8,f1,g9,h,h6,p,r,u,x,y]}};{linarith only[A,C,D,K,L,P,Q,W,X,a0,a5,c,c2,d8,f,h,p,q,r,u,x,y]}};{rcases n with n|n<;>linarith only[B,E,F,J,L,Q,a1,a2,a5,a6,b0,b2,b9,c,c4,d0,e5,f,h,n,p,q,u,x,y]}};{linarith only[A,D,F,I,J,N,Q,S,a1,a4,a5,b7,b9,c,f,f2,h,h1,p,q,r,u,x,y]}}}
            ·linarith only[A,B,C,D,E,F,K,Q,W,a2,a3,a4,a6,a8,b0,c,d3,f,h,u]
           ·linarith only[G,K,M,Q,S,X,a2,a3,b0,b1,c,c2,c3,c5,d0,f,f8,h8]
          ·rcases q with q|q<;>linarith only[A,C,D,E,F,G,I,M,N,P,Q,W,X,a0,a2,a3,b0,b5,b9,c,c2,d0,d9,f,h,h1,p,q,r,u,x]
         {rcases q with q|q;{rcases a8 with a8|a8;{rcases g1 with g1|g1;{rcases l2 with l2|l2;{rcases c3 with c3|c3;{rcases g6 with g6|g6;{linarith only[P,a0,b0,g6,h5,p,q,r,x]};{rcases e3 with e3|e3;{linarith only[G,P,Q,W,a0,a8,a9,b0,b4,c,c2,c3,c4,d3,e0,e3,f,g1,g6,l2,q,u]};{rcases n with n|n<;>linarith only[A,D,E,F,G,M,Q,a2,a5,b0,b1,b2,b9,c,e3,f,g1,g6,h,m9,n,p,q,r,x]}}};{linarith only[A,G,M,P,Q,S,a0,a2,a3,a8,b0,b1,b4,c,c2,c3,e0,f,f8,l2,q]}};{rcases n with n|n;{linarith only[E,Q,S,a2,a5,b0,d0,h8,l2,n,u]};{rcases g6 with g6|g6<;>linarith only[A,B,E,P,Q,S,a0,a2,a3,a6,b0,b1,b2,b4,b9,c,d0,d4,e0,e5,f,g1,g6,h,h5,l2,n,p,q,u,x]}}};{rcases j with j|j|j;{rcases c6 with c6|c6;{linarith only[E,c6,g5,j]};{rcases c9 with c9|c9;{linarith only[E,F,G,J,M,Q,a4,a8,b2,c,c6,c9,f,g1,g3,h,h0,h1,j,q,r,u]};{rcases n with n|n<;>linarith only[a5,b0,b4,c9,n,q,r]}}};{rcases c9 with c9|c9;{linarith only[A,B,E,F,J,Q,a2,b2,b5,c,c4,c9,d0,d4,e5,f,g1,h,j,q,r,u,x]};{rcases n with n|n<;>linarith only[F,a5,b0,c9,j,n,r]}};{linarith only[b0,b4,j,q]}}};{linarith only[A,C,E,G,Q,W,a2,a3,a6,a8,b0,b4,b5,c,d3,d4,f,h,q,u,x]}};{linarith only[A,D,E,F,I,N,Q,W,a1,a3,a4,b7,b9,c,f,h,h1,p,q,r,u,x]}}
       ·linarith only[C,D,E,F,I,N,Q,W,a2,a4,c,c0,c2,d0,d5,d9,e1,f,h,p,u,x]
      {rcases e6 with e6|e6;{linarith only[B,C,D,G,I,J,K,N,Q,W,a3,c,c4,d3,d6,e6,f,h,h1,p,u,x]};{rcases d7 with d7|d7|d7;{rcases k1 with k1|k1;{linarith only[B,D,I,K,M,N,Q,S,a0,a1,a3,b1,b6,c,d7,e0,e6,f1,h1,k1,r]};{rcases e9 with e9|e9<;>linarith only[A,B,D,K,M,Q,S,a0,a1,b1,b5,b6,c,c7,d7,e0,e1,e6,e9,f1,h1,k1]}};{linarith only[d3,d6,d7,h1]};{rcases X with X|X;{rcases t with t|t;{linarith only[K,S,X,b8,f1,h1,t]};{rcases g4 with g4|g4<;>linarith only[I,K,M,N,Q,S,X,a9,b1,b6,c4,d7,f1,g4,h1,t]}};{linarith only[B,D,F,I,M,N,Q,X,a1,b5,b6,c,d7,d9,e1,h1,r,u,x]}}}}
     ·linarith only[B,D,Q,W,a1,a6,b5,b6,c,c4,d6,d9,e1,f,f1,h,p,r,u,x]
    ·linarith only[A,E,I,N,Q,a4,b5,b6,b8,x]
   ·linarith only[A,B,C,D,E,F,Q,W,a2,b4,b5,b6,b7,b8,c,c7,e1,f,h,p,u]
  {rcases c2 with c2|c2;{rcases g7 with g7|g7;{linarith only[D,E,G,I,J,a1,a2,a3,a6,b4,c,c0,c4,d3,d9,f,g7,h,j2,p,r,u]};{rcases b3 with b3|b3;{linarith only[C,D,G,I,J,K,N,Q,W,a3,b3,b9,c,c4,d0,d6,f,h,p,r,u,x]};{rcases g8 with g8|g8;{rcases a8 with a8|a8;{rcases e3 with e3|e3;{rcases X with X|X;{rcases c3 with c3|c3;{rcases c6 with c6|c6;{linarith only[E,Q,a2,c4,c6,g5,g8]};{rcases e8 with e8|e8;{linarith only[K,Q,a9,b3,c4,e3,e8,g8,h7,u,x]};{rcases n with n|n<;>linarith only[A,B,E,F,J,Q,a2,a5,a8,b2,c,c0,c3,c4,c5,c6,c7,d0,d2,e3,e5,e8,f,g8,h,n,p,r,u]}}};{linarith only[G,M,S,X,a2,a3,b1,b3,c,c2,c3,c5,c7,d0,d4,e3,f,f8,g8]}};{linarith only[C,D,E,G,M,Q,X,a2,b3,b4,b6,c,c2,c7,d0,e1,e3,f,g8,u]}};{rcases c9 with c9|c9;{linarith only[A,D,G,J,K,Q,a3,a6,b2,b4,b9,c,c9,d6,e3,f,f2,h,p,r,u]};{rcases n with n|n<;>linarith only[F,J,a5,a8,b3,c7,c9,g7,g8,n,p]}}};{linarith only[A,B,C,D,E,K,Q,W,a2,a8,c,c4,d3,d5,d6,e1,f,g8,h,u]}};{rcases q with q|q<;>linarith only[A,B,C,D,E,I,J,K,N,Q,W,a1,a3,a6,b4,b7,b8,c,c0,d6,e1,f,f2,g5,g8,h,p,q,u]}}}};{linarith only[A,C,D,E,F,I,J,N,W,a2,a3,b4,b6,c,c0,c2,d5,d9,f,h,p,u]}}
set_option maxHeartbeats 98175000 in
theorem case_i5 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rE rF:ℤ}
 (c:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w≤ -1)
 (d2:0≤ i)
 (B:0≤ b)
 (x:0≤ -i+e)
 (a4:0≤ 1-e)
 (t:0≤ H)
 (a6:0≤ 1-i-H)
 (f6:0≤ -H+e)
 (c6:0≤ a)
 (U:0≤ a-z)
 (d7:0≤ z)
 (W:0≤ 1-z)
 (c7:0≤ m)
 (a8:0≤ 2*o+4*g-m)
 (K:0≤ k+2*i-m)
 (f9:0≤ k+2*i)
 (e5:0≤ -2*d+o)
 (q:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (S:0≤ g)
 (d9:0≤ s)
 (u:0≤ yy)
 (d4:0≤ yy)
 (g0:0≤ -g∨0≤ -yy)
 (f:0≤ -l+2*s-o)
 (f3:0≤ -s∨0≤ l-2*s+o)
 (m2:0≤ 1+2*o+i)
 (e9:0≤ 1+2*d+i)
 (e1:0≤ -d+o-z+i)
 (C:0≤ k+3*i+T)
 (c1:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (n:0≤ 4*i-e+4*m-π₀)
 (f4:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (f8:0≤ -2*l+4*i+3*m)
 (c8:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (k8:0≤ 2*a+2*i+4*R+m)
 (D:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (r:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (J:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (Q:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (G:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (a5:0≤ a+d-o+R+g)
 (k4:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (A:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (c9:0≤ -k+2*a+4*R-4*H+2*xr)
 (d8:0≤ k-2*a-4*R+4*H-2*xr)
 (b1:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (f2:0≤ a-o+2*R-T-2*g+uu)
 (P:0≤ -a+o-2*R+T+2*g-uu)
 (y:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (b5:0≤ -xr+yr∨0≤ yr)
 (l4:0≤ -xr∨0≤ -yr)
 (I:0≤ uu-zz∨0≤ -yr+uu)
 (c5:0≤ yr-uu∨0≤ yr-zz)
 (l5:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (b7:0≤ 2*yy+2*R-2*T-2*g)
 (M:0≤ 2+yy+v-g)
 (a9:0≤ 2+2*w)
 (b2:0≤ 2+2*w+yr∨0≤ 2+2*w+yr-zz)
 (m4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h7:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g2:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (N:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (m3:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (e2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (X:0≤ 2-rA)
 (a0:0≤ yy+v-g+rA)
 (m5:0≤ rB)
 (j2:0≤ 2-rB)
 (f0:0≤ 2*w+rB)
 (k9:0≤ rE)
 (b6:0≤ 2-rE)
 (F:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (g3:0≤ rF)
 (g9:0≤ 2-rF)
 (h8:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rA)
 (a1:0≤ 2+yy+v-g)
 (e7:0≤ 1+w)
 (e6:0≤ -zz∨0≤ -2+zz)
 (h9:0≤ -uu∨0≤ -2+uu)
 (b9:0≤ -yr∨0≤ -2+yr)
 (k0:0≤ -4-4*T∨0≤ 4*T)
 (e8:0≤ -4-4*R∨0≤ 4*R)
 (c0:0≤ -k∨0≤ -2+k)
 (j7:0≤ -xr∨0≤ -2+xr)
 (c2:0≤ -k+2*a)
 (b3:0≤ yy-g∨0≤ -2-yy+g)
 (h0:0≤ -l∨0≤ -1+l)
 (l0:0≤ -a∨0≤ -1+a)
 (a7:0≤ -1-d∨0≤ d)
 (e3:0≤ -1-o∨0≤ o)
 (k2:0≤ -1-R∨0≤ R)
 (j3:0≤ -1-T∨0≤ T)
 (b0:0≤ -g∨0≤ -1+g)
 (d5:0≤ -2-uu∨0≤ uu)
 (b8:0≤ -2-zz∨0≤ zz)
 (l1:0≤ -4-k+2*z∨0≤ k-2*z)
 (g7:0≤ -z∨0≤ -1+z)
 (l2:0≤ -v∨0≤ -1+v)
 (k1:0≤ -m∨0≤ -1+m)
 (c4:0≤ -k+2*z∨0≤ -4+k-2*z)
 (l7:0≤ -yr+rF∨0≤ -4+yr-rF)
 (h:0≤ -s∨0≤ -1+s)
 (h1:0≤ -o∨0≤ -1+o)
 (g4:0≤ -yy∨0≤ -1+yy)
 (E:0≤ -R+T∨0≤ -4+R-T)
 (h4:0≤ -4-5*R+T∨0≤ 5*R-T)
 (j4:0≤ -k-2*a∨0≤ -4+k+2*a)
 (j8:0≤ -2+yy-g∨0≤ -yy+g)
 (g5:0≤ -a+z∨0≤ -2+a-z)
 (j6:0≤ -4-k+2*a∨0≤ k-2*a)
 (V:0≤ -k-2*z∨0≤ -4+k+2*z)
 (b4:0≤ -R-3*T∨0≤ -4+R+3*T)
 (j0:0≤ -2-xr∨0≤ xr)
 (f1:0≤ -4*R∨0≤ -4+4*R)
 (e0:0≤ -4-xr+rE∨0≤ xr-rE)
 (d0:0≤ -4-yr+rF∨0≤ yr-rF)
 (h2:0≤ -3*R-T∨0≤ -4+3*R+T)
 (c3:0≤ -d∨0≤ -1+d)
 (f5:0≤ -1-l∨0≤ l)
 (g8:0≤ -4-R-3*T∨0≤ R+3*T)
 (d1:0≤ -rA∨0≤ -2+rA)
 (f7:0≤ -2-k∨0≤ k)
 (g1:0≤ -4-k-2*z∨0≤ k+2*z)
 (j:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (a3:0≤ -i∨0≤ -1+i)
 (d6:0≤ -H∨0≤ -1+H)
 (l8:0≤ -e∨0≤ -1+e)
 (k7:0≤ -4*T∨0≤ -4+4*T)
 (l3:0≤ R-5*T∨0≤ -4-R+5*T)
 (h5:0≤ -1-w∨0≤ w)
 (l9:0≤ -8-k+2*a∨0≤ 4+k-2*a)
 (j1:0≤ -4+l-2*a-o-2*g∨0≤ -l+2*a+o+2*g)
 (m0:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (h3:0≤ xr-yr-rE+rF∨0≤ -4-xr+yr+rE-rF)
 (g6:0≤ -2-yr∨0≤ yr)
 (m1:0≤ 1-d∨0≤ -2+d)
 (d3:0≤ -4-xr-uu+rB∨0≤ xr+uu-rB)
 (k5:0≤ -R+T+uu-rB+rE∨0≤ -4+R-T-uu+rB-rE)
 (l6:0≤ -4-3*R+3*T-uu+rB-rE∨0≤ 3*R-3*T+uu-rB+rE)
 (k6:0≤ -4-2*R+2*T-uu+rB-rE∨0≤ 2*R-2*T+uu-rB+rE)
 (j9:0≤ -4+2*R-2*T-uu+rB-rE∨0≤ -2*R+2*T+uu-rB+rE)
 (h6:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (k3:0≤ -4+R-T-uu+rB-rE∨0≤ -R+T+uu-rB+rE)
 (j5:0≤ 2*yy-2*g-2*zz+2*rA∨0≤ -4-2*yy+2*g+2*zz-2*rA):False:=by
 rcases h with h|h
 ·rcases j5 with j5|j5
  ·rcases b4 with b4|b4
   ·rcases J with J|J
    ·rcases D with D|D
     ·rcases b9 with b9|b9
      ·rcases f4 with f4|f4
       ·rcases A with A|A
        ·rcases f1 with f1|f1
         {rcases d0 with d0|d0;{linarith only[A,B,D,L,M,N,S,a2,a6,a9,b1,c,d0,d2,f,f1,f6,g9,h,n,q,u]};{rcases k2 with k2|k2;{linarith only[A,C,D,W,a1,a2,a6,b1,b7,b9,c,c1,e7,f,h,k2,n,q,u,x]};{rcases b8 with b8|b8;{linarith only[A,B,L,M,N,a2,a6,a8,a9,b8,c,c7,d0,d9,e2,f6,g3,k2,n,p,q,u,y]};{rcases f5 with f5|f5;{rcases d5 with d5|d5;{linarith only[A,C,D,L,S,W,a1,a6,a9,b8,c,d0,d5,e4,f,f1,f2,f6,g3,h,n,p,q]};{rcases r with r|r|r;{linarith only[A,B,N,P,a1,a5,a9,b1,b4,b8,b9,c,d2,d5,d9,e4,f1,f5,f6,q,r]};{rcases j with j|j<;>linarith only[A,B,C,M,N,P,S,X,a0,a9,b1,b4,b9,c,d2,d4,d5,d9,e7,f1,f5,f9,j,m3,r]};{linarith only[A,B,C,N,a1,a6,a9,b1,b7,b8,b9,c,d9,e2,e4,f1,f5,q,r]}}};{rcases E with E|E;{rcases d3 with d3|d3;{linarith only[A,E,a8,c7,c9,d0,d3,f2,f5,g3,j2,k2,p]};{rcases h9 with h9|h9;{rcases a3 with a3|a3<;>linarith only[A,B,E,N,P,U,a1,a3,a5,a6,b7,c,c2,c6,d0,d3,d7,d8,d9,e2,f,f0,f2,f5,g3,h,h9,k2,p,q]};{linarith only[K,M,P,a2,b1,b4,b7,b9,c,d3,d8,e1,e9,f,f0,f1,f8,f9,h,h9]}}};{linarith only[A,C,D,E,J,L,M,U,a4,a9,c,d0,e1,f,f1,g3,h,n,p,q,u]}}}}}}
         {rcases c5 with c5|c5;{rcases g8 with g8|g8;{linarith only[A,C,D,J,L,U,a1,a6,a9,c,c2,e1,f,f1,g8,h,n,q,u]};{rcases r with r|r|r;{linarith only[A,c2,f1,f6,r]};{rcases I with I|I<;>linarith only[I,P,b1,b4,f,f1,h,r,u,y]};{linarith only[A,B,M,N,a6,a9,c,c2,c5,d9,e2,e9,f1,f2,g8,p,q,r,u]}}};{linarith only[A,B,D,L,M,N,S,a6,c,c2,c5,d7,d9,e2,e7,f1,f6,n,p,q,u,y]}}
        ·rcases c4 with c4|c4
         ·rcases I with I|I
          ·rcases c5 with c5|c5
           {rcases f1 with f1|f1;{rcases c0 with c0|c0;{rcases d6 with d6|d6;{rcases k5 with k5|k5;{rcases j0 with j0|j0;{linarith only[A,M,P,S,W,a2,b4,b6,c,c0,c9,d6,f,f0,f1,h,j0,k5,q,u]};{rcases E with E|E;{rcases d3 with d3|d3;{linarith only[I,M,S,W,a2,a8,a9,b6,b7,c,c0,c1,d3,d6,d8,f,h,j0,j2,k5,n,q,x,y]};{rcases a3 with a3|a3<;>linarith only[A,B,C,E,M,N,S,U,a2,a3,a6,a8,b1,b7,b9,c,c0,c4,c5,c7,d3,d6,d8,d9,e2,f,f0,f2,g2,h,p,q]}};{linarith only[A,C,D,E,I,J,L,P,U,a1,a2,a4,b6,c,f,f0,f1,h,k5,n,q,u,y]}}};{linarith only[A,I,M,P,S,W,a2,c,c0,d6,f,f0,f1,h,j2,k5,k9,q,u,y]}};{linarith only[K,a6,c0,c1,d6,f1,f6,n]}};{linarith only[B,I,N,P,S,a1,a9,c,c0,c2,c4,e1,f,h,q,t,u,y]}};{linarith only[A,B,I,P,U,a1,a2,a6,b4,c,c5,c6,d9,e2,e7,e9,f1,p,u,y]}}
           {rcases j with j|j;{linarith only[A,B,D,I,K,M,N,P,S,W,X,a8,a9,b4,b9,c,c1,c5,j,n,p,q,x,y]};{rcases j9 with j9|j9;{linarith only[A,C,I,P,U,a0,a2,a6,c,c5,d4,e7,e9,f9,h,j,j2,j9,k9,p,q,y]};{rcases d1 with d1|d1;{rcases l2 with l2|l2;{rcases d5 with d5|d5;{linarith only[A,C,S,a0,a2,b4,b6,c,d5,e1,f,f0,f2,f9,h,j,j9,m5,q,u]};{rcases e3 with e3|e3;{linarith only[A,P,U,a0,a2,a8,b6,b7,c,c6,c7,d1,e3,e9,f,f0,f9,h,j5,j9,l2,y]};{rcases e0 with e0|e0<;>linarith only[A,B,C,P,U,a0,a5,b6,b7,c,c5,c9,d1,d5,d8,e0,e3,f,f0,g2,h,j9,l2,p,q,y]}}};{linarith only[A,B,P,U,a5,b6,b7,c,c5,d1,e9,f,f0,f4,f9,h,j5,j9,l2,m4,p,u,y]}};{linarith only[A,C,P,U,a0,a2,a6,b6,b7,b9,c,c5,d1,e9,f,f0,h,j,j9,p,u,y]}}}}
          {rcases j with j|j;{rcases c5 with c5|c5;{rcases g0 with g0|g0;{rcases f5 with f5|f5;{linarith only[A,B,C,I,N,P,S,X,a0,a5,a9,b1,b4,c,d2,f,f5,h,j,q]};{rcases d6 with d6|d6;{rcases d3 with d3|d3;{rcases d0 with d0|d0<;>linarith only[A,I,M,P,X,a2,b1,b4,c,c9,d0,d3,d6,e1,e7,f,f5,g0,g3,g9,h,j,j2,p,q]};{linarith only[A,B,D,M,N,P,X,a5,c,c1,c5,c7,d3,d6,d8,f,f0,g0,g2,h,j,m5,n,p,x]}};{linarith only[D,I,P,a6,b1,b4,c1,d6,f,f5,f6,g0,h,n]}}};{linarith only[S,X,g0,j]}};{linarith only[A,B,D,I,K,M,N,P,S,X,a8,a9,b4,b9,c,c1,c5,d9,j,n,p,q,x,y]}};{rcases c0 with c0|c0;{rcases g7 with g7|g7;{rcases j4 with j4|j4;{rcases a3 with a3|a3;{rcases d3 with d3|d3<;>linarith only[B,C,N,P,a0,a3,a5,a8,b4,b7,c,c0,c4,c7,c9,d3,d8,d9,e2,f0,f2,g2,j,j2,j4,j5,t,u,y]};{linarith only[A,I,P,U,a0,a2,a3,a6,a8,b1,b4,c,c6,c7,e7,e9,f,h,j,u]}};{linarith only[A,C,S,a0,a2,a9,b4,b7,c,c0,d4,f,g7,h,j,j4,q]}};{linarith only[A,C,I,P,U,a0,a6,a9,b1,b4,c,e1,f,f9,g7,h,j,q,u]}};{linarith only[A,D,J,K,L,U,a0,a9,b4,c,c0,c2,d2,f,f4,h,j,n,q,u]}}}
         ·linarith only[D,L,S,a1,a9,b4,c,c2,c4,d2,d4,d7,f,f4,h,n,q,t,x]
       ·rcases A with A|A
        {rcases b8 with b8|b8;{linarith only[A,B,D,L,M,N,S,a2,a6,a9,b4,b8,c,d2,f,f6,h,n,q,u,y]};{rcases k6 with k6|k6;{linarith only[A,D,K,M,S,W,a6,b4,b8,c,c1,e4,e7,f,f2,f6,h,j2,k6,k9,n,q,x]};{rcases E with E|E;{rcases g6 with g6|g6;{linarith only[A,B,E,K,N,P,S,a1,a2,a6,b1,b4,b6,b8,c,c1,e4,f,f0,f6,g6,h,k6,n,q]};{rcases h0 with h0|h0;{rcases e3 with e3|e3;{linarith only[A,E,M,U,a2,a6,a8,a9,b1,b7,b9,c,c6,c7,e3,e9,h,h0]};{rcases e0 with e0|e0;{linarith only[A,b6,c9,e0]};{rcases d1 with d1|d1;{linarith only[B,E,K,P,U,a0,a5,b1,b8,b9,c,d1,d8,e0,e3,e4,f0,f4,g2,h,h0,j5,k6,q]};{rcases j with j|j<;>linarith only[B,C,E,K,N,P,U,X,a0,a5,b7,c,d1,d8,d9,e0,e3,f0,f4,g2,g6,h0,j,k6,p,q]}}}};{linarith only[A,E,M,U,a2,a6,a8,a9,b1,b7,b9,c,c6,c7,e9,f,h,h0]}}};{linarith only[A,C,D,E,J,L,M,U,a6,b8,c,c2,d2,e4,e7,f,h,n,q,u]}}}}
        ·rcases c4 with c4|c4
         ·rcases b2 with b2|b2
          {rcases j6 with j6|j6;{rcases r with r|r|r;{linarith only[A,B,D,L,N,S,a1,a2,b2,c,c1,f,f6,h,j6,n,p,q,r,u,x]};{rcases d6 with d6|d6<;>linarith only[A,B,C,D,K,L,N,S,a1,a2,a6,b2,b4,b9,c,c1,d6,e1,f,f6,h,j6,n,p,r,u,x]};{linarith only[A,C,K,M,a2,a6,b2,b7,c,e1,f,f4,h,j6,p,q,r,u]}};{rcases g7 with g7|g7;{rcases a3 with a3|a3;{rcases d3 with d3|d3<;>linarith only[A,B,C,K,N,P,a3,a5,a8,b1,b4,b9,c,c4,c9,d3,d8,d9,e2,f0,f2,f4,g2,g7,j2,j6]};{linarith only[J,L,U,a1,a3,a8,a9,b2,c,c6,c7,e9,f,h,j6,n,p,q,t,u]}};{linarith only[A,B,D,L,N,U,a1,b2,c,d4,e1,e7,f,g7,h,j6,n,p,q,t,x]}}}
          ·rcases I with I|I
           {rcases j3 with j3|j3;{rcases h1 with h1|h1;{rcases E with E|E<;>linarith only[A,C,D,E,I,J,K,P,U,W,a1,a2,a4,a6,a9,b1,b2,b9,c,c1,e9,f,f4,h,h1,j3,n,p,q,u,x,y]};{linarith only[A,B,C,D,I,L,N,P,S,a1,a9,b1,b9,c,f,f6,h,h1,j3,n,q,u,y]}};{rcases h9 with h9|h9;{rcases h0 with h0|h0;{rcases e3 with e3|e3;{linarith only[A,I,M,P,U,a2,a6,a8,a9,c,c6,c7,e3,e9,h,h0,u,y]};{rcases r with r|r|r;{rcases f5 with f5|f5;{linarith only[A,B,I,N,P,S,a1,a2,a9,c,c4,d9,f5,f6,q,r,u,x,y]};{rcases g6 with g6|g6;{linarith only[I,P,a2,b1,b4,f,f5,g6,h,j3,q,r,u,x,y]};{rcases d3 with d3|d3;{linarith only[A,a8,c7,c9,d3,f2,f5,g6,j2,j3,p]};{rcases j7 with j7|j7<;>linarith only[B,D,I,N,a1,a2,a5,a9,b7,c,c1,c4,c9,d3,d8,d9,e2,e3,f,f0,f5,f6,g2,g6,h0,h9,j3,j7,n,p,q,r,t,x,y]}}}};{rcases k3 with k3|k3;{linarith only[A,B,I,M,N,P,a2,a6,b2,b4,c,d4,f,f9,h,j2,k3,k9,p,r,y]};{rcases e0 with e0|e0;{linarith only[A,B,I,N,P,S,a1,a2,a6,b4,b6,c,c9,d4,e0,f,f0,f9,h,k3,r,y]};{rcases a3 with a3|a3<;>linarith only[A,B,K,M,N,P,S,U,a2,a3,a5,a6,a8,b1,b7,b9,c,c4,c7,d8,d9,e0,f,f0,f4,h,h0,h9,k3,k9,r,u]}}};{linarith only[A,K,a1,b2,b4,b7,c,d2,e1,e3,f2,f4,h,h0,h9,j3,p,q,r,y]}}};{linarith only[A,M,U,a2,a6,a8,b2,b4,b7,c,c6,c7,e9,f,h,h0,j3,p,y]}};{linarith only[A,J,K,M,P,U,a4,b1,b2,b4,b7,b9,c,c6,e9,f,f4,h,h9,q,y]}}}
           {rcases c0 with c0|c0;{rcases V with V|V;{rcases k1 with k1|k1;{rcases d6 with d6|d6;{rcases k0 with k0|k0;{linarith only[A,I,J,L,P,U,a1,a2,b1,b2,c,c6,d6,e9,f,h,k0,k1,n,u,y]};{rcases k4 with k4|k4;{rcases j0 with j0|j0;{linarith only[A,I,M,P,S,V,a2,a8,b2,b4,c,c7,c9,d6,f,h,j0,k0,q,u,y]};{rcases l6 with l6|l6;{linarith only[V,a1,a5,a8,b2,b4,b7,c,c0,c1,d6,d8,f,f2,h,j0,j2,k1,k4,k9,l6,n,p,x,y]};{rcases a3 with a3|a3;{rcases e0 with e0|e0<;>linarith only[A,B,I,N,P,a3,a5,b1,b6,c,c0,c4,d6,d8,e0,f,f0,g2,j0,k0,k4,l6]};{linarith only[A,I,P,U,a1,a3,a5,a6,a8,a9,b1,b7,c,c7,d4,d8,f,h,j0,k4]}}}};{rcases g6 with g6|g6;{linarith only[A,I,M,P,V,a2,a8,b1,b2,b4,c,c7,d6,f,g6,h,k0,q,u,y]};{rcases l3 with l3|l3;{rcases e6 with e6|e6;{rcases a3 with a3|a3;{rcases d3 with d3|d3<;>linarith only[A,B,I,N,P,a2,a3,b1,b9,c,c0,c4,c9,d3,d6,d8,d9,e2,f0,g2,g6,j2,l3,p]};{linarith only[A,J,M,U,a3,a4,a8,b7,c,c7,d6,e6,e7,f,g6,h,k0,k4,p,y]}};{linarith only[A,B,K,U,a1,a5,b2,c,c6,d6,d9,e4,e6,f4,g6,k0,k1,l3,m4,p]}};{linarith only[A,D,V,a1,a2,b1,b2,b4,b7,b9,c,c1,d6,f,h,k1,l3,n,q,x,y]}}}}};{linarith only[L,a6,b4,c1,d6,f6,k1,n]}};{linarith only[A,D,I,J,K,M,P,V,a4,b2,c,c0,e9,f,h,k1,q,u,y]}};{linarith only[V,W,c0]}};{linarith only[B,I,N,P,S,a1,b2,c,c0,c2,c4,e1,f,h,q,t,u,y]}}
         ·linarith only[D,L,M,S,a9,b4,c,c2,c4,d2,d7,f,f8,h,n,q,t,u,x]
      ·linarith only[B,C,K,N,U,X,a1,a5,a9,b7,b9,c,c2,h,j5,k8,p,q,t,y]
     {rcases b9 with b9|b9;{rcases d0 with d0|d0;{linarith only[C,D,L,U,X,a1,a2,a9,b1,b4,b7,c,d0,e1,e9,f,g9,h,j5,n,t,x,y]};{rcases d5 with d5|d5;{linarith only[D,L,d2,d5,f2,n,x]};{rcases e8 with e8|e8;{linarith only[C,D,K,M,a2,a9,b1,b7,b9,c,c1,d2,e1,e8,f,h,n,q,t,x]};{rcases c0 with c0|c0;{rcases h8 with h8|h8;{rcases g0 with g0|g0;{rcases c3 with c3|c3<;>linarith only[B,C,D,N,P,a1,b1,b4,b9,c,c0,c3,c7,d0,d5,d7,d8,e2,e8,f,g0,h,h8,q,u]};{rcases V with V|V;{rcases E with E|E;{rcases c3 with c3|c3<;>linarith only[B,D,E,K,M,N,S,b1,b4,b7,b9,c,c0,c3,c7,d0,d2,d4,d7,d8,e2,e5,e8,f,g0,h,h8,p,q]};{linarith only[C,D,E,J,L,M,U,V,b4,c,c6,d0,d8,f,g3,h,h8,n,p,q,u]}};{linarith only[V,W,c0]}}};{rcases d1 with d1|d1;{linarith only[B,C,D,P,U,a0,a5,b7,c,c7,d0,d1,d5,d9,e8,g2,g3,h8,j5,m3,p,t,y]};{rcases A with A|A;{rcases a3 with a3|a3;{rcases j with j|j<;>linarith only[A,B,D,K,L,M,N,P,X,a0,a3,a5,b7,c,c0,c2,c7,d0,d1,d4,d5,d7,d9,e2,e8,f6,g2,g3,h8,j,m3,n,p,y]};{linarith only[A,D,M,P,U,a3,a6,b1,b9,c,c6,c7,d5,e7,e8,e9,f,h,u]}};{rcases a3 with a3|a3;{rcases j with j|j<;>linarith only[A,B,C,D,K,N,P,X,a0,a3,a5,b7,c,c0,c2,c7,d0,d1,d4,d5,d7,d9,e2,e8,g2,g3,h8,j,m3,p,y]};{linarith only[A,D,M,P,U,a3,a6,a9,c,c6,c7,d5,e8,e9,f,h,m2,u]}}}}};{linarith only[B,D,L,M,N,a5,c,c0,c2,d0,d2,d4,e7,e8,f,g3,h,n,p,q,t,x]}}}}};{linarith only[B,C,D,K,M,U,a5,a9,b7,b9,c,e2,h,k8,p,q,t,u]}}
    ·linarith only[J,K,L,M,U,a8,b4,c,c2,c6,e7,f,h,m2,n,q,t,u,x]
   ·rcases b2 with b2|b2
    {rcases c5 with c5|c5;{rcases A with A|A;{linarith only[A,B,M,N,S,a6,b2,b4,b7,c,c5,c6,d7,d9,e2,f2,p,q]};{rcases g1 with g1|g1;{linarith only[A,a6,a8,c7,d7,f,f9,g1,h,m2]};{rcases r with r|r|r<;>linarith only[A,B,M,N,S,a1,a8,b2,b4,c,c2,c5,c6,c7,d7,d9,e2,e9,f,f2,f6,g1,h,p,q,r,u,x]}}};{linarith only[B,S,U,a1,a8,b2,b4,b7,c,c5,c6,c7,d4,d9,e2,f9,p,q,t,y]}}
    {rcases c5 with c5|c5;{rcases c4 with c4|c4;{rcases d0 with d0|d0;{rcases A with A|A;{linarith only[A,B,N,S,a6,a8,b2,b4,c,c2,c4,c5,c7,d0,d9,e2,f2,g9,p,q,u,y]};{rcases k7 with k7|k7;{rcases J with J|J;{rcases I with I|I;{linarith only[A,B,I,M,P,U,a6,a8,b2,b4,c,c5,c6,c7,d9,e2,e9,k7,p,u,y]};{rcases b3 with b3|b3;{rcases F with F|F;{rcases j with j|j<;>linarith only[A,B,F,M,S,U,X,a0,a8,b3,b4,b6,c,c5,c6,c7,d4,f,f2,f9,g2,h,j,k7,p,q]};{rcases a7 with a7|a7;{linarith only[A,I,M,P,U,a2,a6,a7,a8,b2,b3,c,c6,c7,e9,f,h,y]};{rcases j with j|j<;>linarith only[A,B,C,F,I,N,P,S,X,a0,a2,a7,a8,c,c6,c7,f,f9,g2,h,j,p,u,y]}}};{linarith only[A,C,J,L,M,U,a2,a4,a6,b2,b3,c,c5,e9,f,f2,h,n,p,u,y]}}};{linarith only[A,C,J,K,U,a1,a8,b2,c,c2,c6,f,h,m2,p,q,u,x,y]}};{linarith only[A,B,M,S,U,a6,a8,b2,c,c5,c6,c7,d9,e2,f2,k7,p,q,u,y]}}};{linarith only[B,S,U,a1,b2,b4,b7,c,c5,c6,d0,d4,d9,e2,f2,f9,g3,p,q,t,y]}};{linarith only[L,M,S,a8,b2,c,c2,c4,d2,d7,e9,f,h,n,p,q,t,u,x,y]}};{rcases A with A|A<;>linarith only[A,B,N,S,U,a1,a6,a8,b2,b4,b7,c,c2,c5,c6,c7,d9,e2,p,q,u,y]}}
  ·linarith only[C,U,a0,a1,a5,b7,c,c2,d2,e4,e7,f,f9,h,j5,q,t,u]
 ·rcases J with J|J
  ·rcases l7 with l7|l7
   ·rcases f3 with f3|f3
    ·linarith only[f3,h]
    ·rcases c8 with c8|c8
     ·rcases F with F|F
      ·rcases Q with Q|Q|Q
       ·linarith only[Q,h]
       {rcases a7 with a7|a7;{linarith only[L,Q,a2,a6,a7,a8,b7,c8,h,n,q,t,u,x]};{rcases V with V|V;{rcases r with r|r|r;{linarith only[C,Q,S,V,b7,d7,h,r,x]};{rcases E with E|E;{rcases d5 with d5|d5;{linarith only[E,F,K,M,Q,S,V,a2,a4,b6,c,c1,d4,d5,f,f2,h,n,p,r,t,x]};{rcases j with j|j<;>linarith only[E,K,P,Q,S,V,X,a0,a2,a4,a5,a8,a9,c,c1,c8,d4,d5,f,h,j,n,r,t,x]}};{linarith only[E,F,J,K,L,M,Q,V,a4,a8,b6,c,d9,f,n,p,r,t,u,x]}};{linarith only[C,L,M,Q,V,a4,a7,b7,c,c8,e7,f,h,n,r,t,u,x]}};{linarith only[B,C,F,L,N,Q,S,V,W,a1,a2,b6,c,c1,c8,d4,f,n,p,q,t,x]}}}
       ·rcases j1 with j1|j1
        ·linarith only[J,a4,a8,c6,f8,j1,x]
        ·rcases a7 with a7|a7
         ·linarith only[J,L,Q,a2,a4,a7,f3,h,j1,n,q,x]
         ·rcases G with G|G|G
          ·linarith only[G,h]
          {rcases f7 with f7|f7;{linarith only[G,K,a4,f7,h,n,u,x]};{rcases j with j|j;{linarith only[B,C,F,G,J,K,N,S,W,X,a0,a4,a5,a8,b6,c,f,h,j,n,p,q,t]};{rcases j4 with j4|j4;{linarith only[G,J,a4,d4,f7,h,j4,n]};{rcases b5 with b5|b5<;>linarith only[B,C,F,G,K,L,N,Q,W,a0,a5,b5,b6,c,c8,c9,f,j,j4,n,p,q,t,u,x]}}}}
          ·rcases I with I|I
           {rcases d0 with d0|d0;{linarith only[C,F,G,I,P,Q,W,a1,a2,a4,a7,b1,b6,c,d0,f,g9,h,t,u,x,y]};{rcases c4 with c4|c4;{rcases h1 with h1|h1;{linarith only[I,P,Q,a2,a6,a7,c1,c8,d4,h,h1,n,t,x,y]};{rcases b0 with b0|b0;{rcases c0 with c0|c0;{rcases a3 with a3|a3;{linarith only[C,G,a3,c0,e5,h]};{rcases f7 with f7|f7<;>linarith only[F,G,I,K,M,P,W,a3,a6,a7,b0,b6,c,c1,c8,d0,d4,e5,f,f7,g3,h,h1,n,p,t,x,y]}};{linarith only[B,F,G,I,L,N,P,a1,b0,b6,c,c0,c4,c8,d0,d2,f,g3,n,p,q,t,u,x,y]}};{linarith only[C,I,L,P,Q,W,a1,a4,a7,a9,b0,c,c8,d4,f,h,n,t,x,y]}}};{linarith only[F,G,I,L,M,P,Q,a7,b6,c,c2,c4,c8,d0,d2,d7,f,g3,n,p,t,u,x,y]}}}
           ·rcases b3 with b3|b3
            ·rcases b0 with b0|b0
             ·rcases h3 with h3|h3
              ·rcases b8 with b8|b8
               {rcases E with E|E;{linarith only[E,F,G,K,S,W,a1,a2,a7,b3,b8,c,c1,d8,f,g9,h,h3,n,q,x,y]};{rcases a3 with a3|a3;{linarith only[B,C,E,F,G,I,M,N,P,a3,b0,b1,b3,b6,b8,c,d7,f,t,y]};{rcases D with D|D;{rcases j with j|j<;>linarith only[C,D,E,F,G,I,J,L,M,P,S,U,X,a0,a3,a7,b0,b1,b3,b6,b8,c,d8,f,g9,h3,j,j1,n,t,x,y]};{linarith only[D,E,L,a3,b0,b8,n,u,x,y]}}}}
               {rcases b5 with b5|b5;{rcases c4 with c4|c4;{rcases l8 with l8|l8;{linarith only[B,C,F,G,I,N,P,a9,b0,b1,c,c4,d8,f,g9,h,h3,l8,t,x]};{rcases E with E|E;{rcases a3 with a3|a3;{linarith only[B,E,F,G,I,K,N,P,a3,b0,b1,c,c1,c4,c8,d8,f,g9,h,h3,l8,n]};{rcases c3 with c3|c3<;>linarith only[E,F,G,I,K,M,P,S,W,a3,a4,a5,a8,b0,b1,c,c1,c3,c8,d8,e5,f,g9,h,h3,n,u,x]}};{rcases l9 with l9|l9;{linarith only[C,E,F,G,I,M,P,W,a4,b3,b5,b6,b8,c,c9,e4,f,l9,q,t,u,x]};{rcases a3 with a3|a3;{linarith only[B,C,E,F,G,I,N,P,a3,b0,b1,c,c2,c4,d8,f,g9,h,h3]};{rcases c0 with c0|c0;{rcases V with V|V;{rcases j with j|j<;>linarith only[C,E,F,G,I,J,L,P,U,V,X,a0,a4,b0,b1,b8,c,d8,e4,f,g9,h3,j,n,q,u]};{linarith only[V,W,c0]}};{linarith only[E,F,G,I,J,L,M,P,W,a3,a4,b5,b6,c,c0,c9,f,l9,n,p,q,t,u]}}}}}};{linarith only[C,F,G,I,J,L,M,P,a4,a5,b0,b5,b6,c,c4,c9,d2,d7,f,n,q,t,u]}};{rcases E with E|E;{rcases j with j|j<;>linarith only[E,F,G,K,Q,S,U,W,X,a0,a8,b0,b5,b6,c,c1,c8,d4,d8,f,g9,h,h3,j,n,p,t,x]};{linarith only[B,C,E,I,M,N,P,Q,W,a5,a9,b0,b3,b5,c,e5,p,t]}}}
              ·rcases A with A|A<;>linarith only[A,b6,c9,g3,h3,l7,p]
             ·linarith only[B,C,F,J,L,N,Q,U,W,a1,a4,a7,b0,b3,b6,c,c8,f,n,p,q,t]
            ·linarith only[C,F,J,L,M,Q,W,a4,a7,b3,b6,c,d2,d4,e7,f,n,p,q,t]
      ·rcases g1 with g1|g1
       ·linarith only[K,a4,c7,d7,g1,x]
       ·rcases Q with Q|Q|Q
        ·linarith only[Q,h]
        {rcases a7 with a7|a7;{linarith only[Q,a2,a4,a7,c8,f3,f8,h,q,u,x]};{rcases g4 with g4|g4;{rcases j with j|j<;>linarith only[C,F,K,Q,S,W,X,a0,a7,b7,c,c1,c8,f,g4,h,j,n,p,t,u,x,y]};{linarith only[C,F,K,M,Q,S,W,X,a7,c,c1,c8,d2,f,g4,h,n,p,t,x,y]}}}
        ·rcases e3 with e3|e3
         ·linarith only[J,a2,a4,a6,e3,f3,f8,h,q,t]
         ·rcases a7 with a7|a7
          ·linarith only[a7,e3,q]
          ·rcases b3 with b3|b3
           ·rcases b8 with b8|b8
            {rcases D with D|D;{rcases b5 with b5|b5;{rcases r with r|r|r;{rcases b0 with b0|b0;{rcases j with j|j<;>linarith only[B,C,F,J,L,N,Q,S,X,a0,b0,b5,c,c9,e2,f,h,h7,j,n,p,q,r,t,u,x,y]};{linarith only[B,C,F,J,L,N,Q,X,a1,a7,b0,b3,c,f,n,p,q,r,t,x,y]}};{rcases j with j|j<;>linarith only[C,D,F,K,Q,S,U,X,a0,b5,c,c9,f,f8,g1,j,p,r,t,u,y]};{linarith only[B,F,J,K,L,N,Q,W,X,a1,a4,a7,b3,c,f,n,p,q,r,t,y]}};{linarith only[C,D,K,M,W,a7,a9,b5,b7,b8,c,c1,d4,f3,h,n,p,q,t,x,y]}};{linarith only[D,b3,b8,c1,d2,n,x,y]}}
            ·rcases G with G|G|G
             ·linarith only[G,h]
             {rcases r with r|r|r;{rcases V with V|V;{linarith only[G,K,V,d7,h,n,r,u,x]};{rcases I with I|I;{linarith only[B,F,G,I,M,N,P,Q,V,W,X,b3,b8,c,c8,d2,f,n,p,q,t,u,x,y]};{rcases E with E|E;{linarith only[B,E,F,G,M,N,Q,S,V,W,X,b8,c,c8,d2,e4,f,n,p,q,t,u,x]};{rcases j with j|j<;>linarith only[B,C,E,F,G,I,J,K,N,P,S,V,W,X,a0,b1,b3,b8,c,d4,e4,f,h7,j,n,p,q,r,t]}}}};{rcases g4 with g4|g4;{rcases E with E|E<;>rcases j with j|j<;>linarith only[B,E,F,G,J,K,L,N,Q,S,W,X,a0,a4,a5,a8,b3,b8,c,e1,e4,f,g4,h,j,n,p,r,t,u,x,y]};{linarith only[C,F,G,J,K,U,W,X,a1,a8,c,e1,f,g4,h,n,p,r,t,y]}};{linarith only[B,C,F,G,J,K,M,N,W,X,a4,a7,b3,c,f,n,p,q,r,t,y]}}
             ·rcases r with r|r|r
              {rcases V with V|V;{linarith only[C,G,V,d7,e5,h,r,x]};{rcases j7 with j7|j7;{rcases g7 with g7|g7;{rcases D with D|D<;>linarith only[C,D,F,G,J,L,V,X,a1,a5,b3,c,c8,d2,f,g7,n,p,q,r,t,u,y]};{linarith only[B,C,F,G,M,N,S,V,X,b8,c,c9,f,g7,j7,p,q,r,t,u,x,y]}};{linarith only[B,F,G,L,M,N,S,X,a7,b8,c,c2,c8,d8,e4,f,f6,j7,n,p,q,r,u,x]}}}
              {rcases h4 with h4|h4;{rcases j8 with j8|j8;{linarith only[C,F,G,K,M,S,W,X,a4,c,c1,c8,f8,h4,j8,n,p,r,t,x,y]};{rcases j with j|j<;>linarith only[C,F,G,K,W,X,a0,a4,b3,c,c1,c8,f8,h4,j,j8,n,p,r,t,u,x,y]}};{rcases A with A|A;{rcases I with I|I;{linarith only[G,I,P,b3,e5,h,h4,y]};{rcases h5 with h5|h5;{linarith only[F,I,P,X,b3,f3,h,h4,h5,p,u,y]};{rcases g5 with g5|g5<;>rcases b5 with b5|b5<;>linarith only[A,B,C,G,I,M,N,P,a1,a5,a6,b3,b5,c,c9,d2,d7,e5,f,g5,h,h4,h5,p,r,u]}}};{rcases l5 with l5|l5;{rcases e8 with e8|e8;{rcases D with D|D<;>linarith only[B,C,D,F,G,J,L,M,N,Q,W,X,a1,a4,a5,c,e5,e8,f,h4,n,p,r,t,u,x,y]};{rcases h5 with h5|h5;{linarith only[F,X,e8,f3,h,h5,p,u,y]};{rcases d6 with d6|d6;{rcases b5 with b5|b5;{rcases V with V|V;{rcases d1 with d1|d1;{linarith only[C,F,G,S,U,a0,b5,b8,c,c9,d1,e8,f,g1,h,p,r,t,u,y]};{rcases g8 with g8|g8;{rcases E with E|E;{linarith only[E,e8,g8]};{rcases j with j|j<;>linarith only[C,E,F,G,J,L,M,S,V,X,a4,b5,c,c9,d1,d4,f,g8,j,n,p,r,t,x,y]}};{linarith only[A,B,F,G,M,S,V,X,b8,c,c2,c6,d6,e4,e5,f,g8,h,h7,p]}}};{linarith only[B,C,F,G,J,L,N,S,V,W,X,a1,a4,b5,c,c9,f,n,p,r,t,u,y]}};{linarith only[A,B,M,N,a5,b5,c,d6,d7,e5,e8,f,h,h5,l5,p,r,u]}};{linarith only[B,C,F,G,N,S,X,a1,a6,b3,b8,c,d6,d7,f,h5,p,r,y]}}}};{linarith only[G,b3,e5,h,h4,l5]}}}}
              ·linarith only[B,C,F,J,L,M,N,Q,W,X,a4,a7,b3,c,f,n,p,q,r,t,y]
           ·linarith only[F,J,K,L,M,Q,X,a4,a7,b3,c,e1,f,n,p,q,t,u,y]
     ·rcases Q with Q|Q|Q
      ·linarith only[Q,h]
      {rcases E with E|E;{rcases g4 with g4|g4;{rcases c3 with c3|c3;{rcases G with G|G|G;{linarith only[G,h]};{rcases b8 with b8|b8;{rcases A with A|A<;>linarith only[A,E,M,Q,S,W,a1,a2,a6,b8,c,c3,e7,f,h,q,u,y]};{rcases h1 with h1|h1;{linarith only[E,G,a6,a8,b7,g4,h,h1,n,t,x]};{rcases j with j|j<;>linarith only[B,E,G,K,N,Q,S,X,a0,a5,a9,b8,c,c8,e4,f,g4,h1,j,n,q,t,u,x]}}};{rcases b8 with b8|b8;{linarith only[E,G,K,M,S,W,a2,a4,b8,c,c1,d4,e7,f,h,n,q,t,x,y]};{rcases b9 with b9|b9<;>linarith only[B,E,G,K,M,N,W,a5,a6,a8,b1,b7,b8,b9,c,c1,c3,c8,e4,e7,f,f3,g4,h,k8,n,p,q,t,u,x]}}};{linarith only[B,C,K,M,N,Q,S,W,b7,c,c3,c8,e5,e7,f,t,u]}};{linarith only[C,K,Q,S,W,a1,a2,a5,a9,c,c1,f,g4,h,k8,n,q,t,x]}};{linarith only[E,J,K,L,Q,W,a1,a2,a4,a8,c,e1,e7,f,h,n,q,t,u]}}
      ·rcases b9 with b9|b9
       ·rcases e3 with e3|e3
        ·linarith only[J,a2,a4,a6,e3,f3,f8,h,q,t]
        ·rcases F with F|F
         ·rcases g1 with g1|g1
          ·linarith only[a4,d7,f9,g1,x]
          ·rcases a7 with a7|a7
           ·linarith only[a7,e3,q]
           ·rcases j1 with j1|j1
            ·linarith only[F,J,L,Q,S,U,a1,a4,a5,a7,a8,b6,c,f8,g1,j1,n,p,t,u]
            ·rcases I with I|I
             {rcases b3 with b3|b3;{rcases j with j|j;{linarith only[B,I,K,N,P,Q,S,X,a0,a2,a7,a9,b1,b9,c,c1,d2,f,h,j,n,t,x,y]};{rcases e0 with e0|e0<;>linarith only[C,F,I,K,P,Q,S,W,a0,a5,a7,b3,b6,c,c9,d8,e0,e1,f,f8,f9,h,j,p,q,t,u,y]}};{linarith only[C,F,I,K,M,P,Q,a7,b3,b6,c,c8,e1,e3,f,p,t,u,y]}}
             ·rcases G with G|G|G
              ·linarith only[G,h]
              {rcases f7 with f7|f7;{linarith only[G,K,a4,f7,h,n,u,x]};{rcases j with j|j;{linarith only[B,F,G,I,J,K,N,P,S,W,X,a0,a4,a5,a8,b6,c,f,h,j,n,q,t]};{rcases d1 with d1|d1;{rcases b0 with b0|b0;{rcases l0 with l0|l0;{linarith only[G,J,a4,h,l0,n,u]};{rcases g8 with g8|g8;{rcases e6 with e6|e6;{rcases c3 with c3|c3;{rcases r with r|r|r;{rcases D with D|D;{linarith only[C,D,F,G,I,L,P,W,a0,b0,b6,c,c3,e6,f,g8,j,n,q,r,t,u,x,y]};{rcases e0 with e0|e0<;>linarith only[B,C,D,F,G,K,N,W,a0,a5,a7,a8,a9,b0,b6,c,c3,c9,d8,e0,e6,f,f8,g2,g8,h,j,n,p,q,r,t,u,x,y]}};{linarith only[F,G,I,P,a0,a2,a8,b0,b1,b6,c,c3,e1,e7,f7,f8,j,l0,n,r,t,u,x]};{linarith only[b0,r]}};{linarith only[B,C,F,G,J,K,N,W,a0,a4,b6,c,c3,e6,f,j,n,p,q,t,u,y]}};{linarith only[C,F,G,J,K,W,a0,a4,a5,b0,b6,c,d2,e4,e6,f,j,n,p,t,u]}};{linarith only[B,F,G,K,N,Q,S,a0,a7,b6,c,f,g8,h,h7,j,l0,n,p,q,t,u,x]}}};{linarith only[F,J,K,L,Q,a0,a4,a7,b0,b6,c,c8,d1,d4,e1,f,n,p,q,t]}};{linarith only[F,J,K,L,Q,a0,a4,a7,b6,c,c8,d1,e1,f,j,n,p,q,t,u]}}}}
              {rcases b3 with b3|b3;{rcases b0 with b0|b0;{rcases D with D|D;{rcases d1 with d1|d1;{rcases h2 with h2|h2;{rcases E with E|E<;>linarith only[C,D,E,F,G,I,J,K,L,P,Q,W,a0,a4,a5,a9,b0,b1,b6,b9,c,c1,d1,d4,e1,f,h,h2,n,q,t,u,x]};{linarith only[C,D,F,G,I,J,L,P,U,a0,b0,b1,b3,b6,c,d1,f,h,h2,j1,n,t,x]}};{rcases j with j|j;{rcases h2 with h2|h2;{rcases g5 with g5|g5;{rcases e8 with e8|e8;{linarith only[D,W,a4,a5,b0,c1,e5,e8,g5,n,x]};{rcases E with E|E<;>linarith only[E,G,J,L,W,a4,e5,e8,g5,h,h2,n]}};{linarith only[C,D,F,G,I,L,P,X,a1,a5,a7,b1,b6,c,d7,f,g1,g5,h,j,n,t,x]}};{linarith only[C,D,F,G,I,J,L,M,P,U,X,b0,b1,b6,c,f,h,h2,j,j1,n,t,x]}};{linarith only[b3,d1,j]}}};{rcases c3 with c3|c3;{linarith only[D,G,I,P,a5,a8,b0,b1,c1,c3,f,f8,h,n,x]};{rcases d5 with d5|d5;{linarith only[D,G,I,L,b0,b1,d2,d5,e5,f,n,x]};{rcases E with E|E<;>linarith only[B,C,E,F,K,M,N,P,Q,S,W,a1,a5,b0,b6,c,c3,c8,d5,e5,e7,f,p,t,u]}}}};{linarith only[B,F,J,K,L,M,N,Q,W,a4,a7,b0,b3,b6,c,c8,f,n,p,q,t]}};{linarith only[C,F,J,L,Q,a1,a4,a7,b3,b6,c,c8,d4,e1,f,n,p,q,t]}}
         ·rcases b3 with b3|b3
          ·rcases r with r|r|r
           {rcases b0 with b0|b0;{rcases G with G|G|G;{linarith only[G,h]};{rcases e6 with e6|e6;{rcases d1 with d1|d1;{linarith only[B,F,J,L,N,S,a0,a8,c,d1,e2,f,f8,h,n,p,q,r,t,u,x,y]};{rcases c4 with c4|c4;{rcases g5 with g5|g5;{linarith only[B,C,F,G,J,K,N,X,c,f,g5,h,n,p,q,r,t,u,x,y]};{rcases j8 with j8|j8;{linarith only[B,C,F,G,J,K,M,N,S,X,a8,c,c4,f,g5,j8,n,p,q,t,x,y]};{rcases j with j|j<;>linarith only[X,b0,d1,j,j8,u]}}};{rcases D with D|D<;>linarith only[C,D,F,G,J,L,M,Q,S,X,a1,a2,b0,c,c4,d2,d7,e6,f,f8,n,p,q,r,t,u,x,y]}}};{linarith only[B,C,F,G,J,K,N,X,a1,a5,b0,b3,c,e4,e6,f,n,p,q,r,t,x]}};{rcases e6 with e6|e6;{rcases D with D|D;{rcases c3 with c3|c3;{linarith only[D,G,L,b0,c3,h,n,q,r,x]};{rcases V with V|V;{linarith only[C,G,V,d7,e5,h,r,x]};{rcases I with I|I<;>linarith only[B,C,D,F,G,I,J,L,N,P,S,V,W,X,a1,b0,b1,c,c3,c8,f,n,p,r,t,u,x,y]}}};{rcases V with V|V;{linarith only[C,G,V,d7,e5,h,r,x]};{rcases d5 with d5|d5<;>linarith only[B,C,D,G,L,M,N,P,V,a2,a9,b0,b1,b3,b9,c,d2,d5,e6,f,f2,n,r,t,x,y]}}};{linarith only[B,C,F,G,J,L,M,N,Q,X,a5,b0,c,e2,e4,e6,f,h,n,p,r,t,x]}}};{linarith only[C,F,J,L,M,Q,X,a2,b0,b3,c,e1,f,h,n,p,q,r,t,x,y]}}
           {rcases E with E|E;{rcases c3 with c3|c3<;>linarith only[B,C,E,F,K,M,N,Q,S,W,X,a6,a8,c,c1,c3,c8,d4,e5,f,h,n,p,r,t,x,y]};{rcases b5 with b5|b5;{rcases V with V|V;{rcases f7 with f7|f7;{rcases l1 with l1|l1;{rcases j with j|j<;>linarith only[C,F,K,Q,S,U,X,a0,a4,b5,c,c9,f,f8,j,l1,p,r,t,u,x,y]};{linarith only[d7,f7,l1]}};{rcases j with j|j<;>linarith only[B,F,J,L,S,U,V,X,a0,a4,b5,c,c6,c9,f,f7,h,h7,j,n,p,r,t,u,y]}};{linarith only[B,C,F,J,L,M,N,Q,S,V,W,X,a4,b5,c,c9,f,n,p,r,t,u,y]}};{linarith only[B,C,E,F,J,K,L,N,W,X,a1,a5,b3,b5,c,e5,f3,n,p,r,t,y]}}}
           ·linarith only[F,J,K,L,M,Q,X,a4,b3,c,e1,e3,f,n,p,q,r,t,y]
          ·linarith only[F,J,K,L,Q,X,a1,a4,b3,c,e1,e3,f,n,p,q,t,u,y]
       ·linarith only[J,K,L,W,a1,a4,a5,a9,b9,c,c8,e1,f3,h,k8,n,p,q,t,u]
   ·linarith only[B,J,K,L,M,U,W,a4,a5,a9,b7,c,d2,d4,f,g3,h7,l7,n,p,q,t]
  ·rcases f3 with f3|f3
   ·linarith only[f3,h]
   ·rcases Q with Q|Q|Q
    ·linarith only[Q,h]
    ·rcases l4 with l4|l4<;>linarith only[C,J,K,M,Q,U,a2,a4,a8,a9,b1,c,c2,c9,d4,e1,f,h,l4,q,t,x]
    ·rcases E with E|E
     ·linarith only[E,J,K,M,Q,a5,a8,a9,b7,c,c2,e1,f,h,k8,q,t,x]
     ·rcases h6 with h6|h6
      {rcases D with D|D;{linarith only[C,D,E,J,L,Q,U,W,a1,a5,a9,c,c2,e4,f,h6,n,q,t,x]};{rcases g0 with g0|g0;{linarith only[D,J,a5,d2,e5,g0,x]};{rcases r with r|r|r;{linarith only[B,C,D,K,M,Q,W,a5,a9,c,c2,e2,e4,f,g0,h6,r,t,x]};{linarith only[D,J,a5,d2,e5,r,x]};{rcases m0 with m0|m0<;>linarith only[B,C,D,K,Q,W,X,a0,a5,a6,a9,c,c2,e2,e4,e7,f,f8,g0,h6,h7,m0,q,r,t,u]}}}}
      {rcases D with D|D;{rcases b5 with b5|b5;{rcases V with V|V;{rcases r with r|r|r;{linarith only[J,K,V,c2,d7,r,x]};{rcases h2 with h2|h2;{linarith only[D,J,K,L,V,a5,a6,d7,e5,h2,n,r,t,x]};{rcases A with A|A;{linarith only[A,E,J,K,V,a1,a5,a6,a9,b5,c,c2,c9,f3,f6,h2,h6,p,r,u,y]};{rcases m1 with m1|m1<;>linarith only[A,D,J,K,L,Q,S,V,a4,a6,c6,d7,e5,f,m1,n,r,x]}}};{rcases b2 with b2|b2;{rcases j with j|j;{linarith only[C,D,J,L,Q,U,X,a0,a6,b2,c,c6,f,h6,j,n,p,q,r,t,x,y]};{rcases e6 with e6|e6<;>linarith only[C,D,E,J,K,L,Q,U,V,a0,a4,b2,c,c2,c6,d7,e4,e6,f,j,n,p,q,r,t,u,x,y]}};{rcases j with j|j<;>linarith only[B,D,J,K,L,Q,U,X,a0,b2,c,c2,c6,f,h7,j,n,p,q,r,t,u,x,y]}}};{rcases j with j|j<;>rcases b2 with b2|b2<;>linarith only[B,C,D,J,L,M,Q,S,U,V,W,X,a0,a5,b2,b5,c,c2,c9,f,h6,h7,j,n,p,q,t,u,x,y]}};{linarith only[D,E,K,L,Q,U,a1,a6,a9,b5,c,c2,d4,f3,h6,n,p,q,t,x,y]}};{rcases f4 with f4|f4;{linarith only[C,D,E,L,Q,U,a1,a4,a9,c,c6,f,f4,h6,n,q,t,u,x,y]};{rcases a7 with a7|a7<;>linarith only[B,C,D,E,K,L,M,N,U,W,a2,a4,a7,a9,c,c2,d4,f3,f4,h6,n,q,t,u,x,y]}}}
