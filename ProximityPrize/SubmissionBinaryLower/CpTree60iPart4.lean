import ProximityPrize.SubmissionBinaryLower.CpTree60iPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 161700000 in
theorem case_i6 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF:ℤ}
 (c:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w≤ -1)
 (e7:0≤ i)
 (n:0≤ b)
 (r:0≤ -i+e)
 (c1:0≤ 1-e)
 (X:0≤ H)
 (L:0≤ 1-i-H)
 (b0:0≤ -H+e)
 (d6:0≤ a)
 (G:0≤ a-z)
 (e6:0≤ z)
 (d4:0≤ 1-z)
 (e5:0≤ m)
 (f1:0≤ 2*o+4*g-m)
 (B:0≤ k+2*i-m)
 (e0:0≤ k+2*i)
 (h9:0≤ -2*d+o)
 (x:0≤ 1+2*d-o)
 (b1:0≤ -a-2*d+3*o+i)
 (u:0≤ g)
 (c8:0≤ s)
 (J:0≤ yy)
 (d5:0≤ yy)
 (g7:0≤ -g∨0≤ -yy)
 (E:0≤ -l+2*s-o)
 (S:0≤ -s∨0≤ l-2*s+o)
 (m0:0≤ 1+2*o+i)
 (g0:0≤ 1+2*d+i)
 (h7:0≤ -d+o-z+i)
 (Q:0≤ k+3*i+T)
 (a8:0≤ 1+4*R-e+π₀)
 (a0:0≤ 1+4*T+π₀)
 (D:0≤ 4*i-e+4*m-π₀)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h1:0≤ -2*l+4*i+3*m)
 (k8:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (d7:0≤ 2*a+2*i+4*R+m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (P:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (h8:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (e3:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (a3:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (d8:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (j:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (b7:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (b5:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (W:0≤ a-o+2*R-T-2*g+uu)
 (a6:0≤ -a+o-2*R+T+2*g-uu)
 (a7:0≤ a-o-yy+R-g+zz)
 (h2:0≤ -a+o+yy-R+g-zz)
 (f8:0≤ xr-yr∨0≤ xr)
 (g3:0≤ -xr+yr∨0≤ yr)
 (c2:0≤ -xr∨0≤ -yr)
 (c5:0≤ uu-zz∨0≤ -yr+uu)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (b6:0≤ 2*yy+2*R-2*T-2*g)
 (g9:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (N:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g4:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g5:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (I:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (l8:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (b8:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (n2:0≤ rA)
 (d2:0≤ 2-rA)
 (a9:0≤ yy+v-g+rA)
 (n4:0≤ rB)
 (n3:0≤ 2-rB)
 (e1:0≤ 2*w+rB)
 (j9:0≤ rE)
 (F:0≤ 2-rE)
 (p:0≤ 2*w+yr+rE)
 (k0:0≤ rF)
 (g6:0≤ 2-rF)
 (h3:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rA)
 (a5:0≤ 2+yy+v-g)
 (f4:0≤ 1+w)
 (n5:0≤ rB-rD)
 (f6:0≤ -rB+rD)
 (e2:0≤ -zz∨0≤ -2+zz)
 (d0:0≤ -uu∨0≤ -2+uu)
 (c6:0≤ -yr∨0≤ -2+yr)
 (b3:0≤ -4-4*T∨0≤ 4*T)
 (f5:0≤ -4-4*R∨0≤ 4*R)
 (a4:0≤ -k∨0≤ -2+k)
 (e8:0≤ -xr∨0≤ -2+xr)
 (a2:0≤ -k+2*a)
 (m4:0≤ -l+o∨0≤ -2+l-o)
 (c0:0≤ yy-g∨0≤ -2-yy+g)
 (j4:0≤ -a∨0≤ -1+a)
 (a1:0≤ -1-d∨0≤ d)
 (m5:0≤ -1-o∨0≤ o)
 (l2:0≤ -1-T∨0≤ T)
 (d9:0≤ -g∨0≤ -1+g)
 (b4:0≤ -2-uu∨0≤ uu)
 (f3:0≤ -2-zz∨0≤ zz)
 (m6:0≤ -xr+rE∨0≤ -4+xr-rE)
 (l3:0≤ -4-k+2*z∨0≤ k-2*z)
 (d3:0≤ -z∨0≤ -1+z)
 (l4:0≤ -v∨0≤ -1+v)
 (k1:0≤ -m∨0≤ -1+m)
 (k9:0≤ -1-uu∨0≤ uu)
 (V:0≤ -k+2*z∨0≤ -4+k-2*z)
 (m8:0≤ -yr+rF∨0≤ -4+yr-rF)
 (j6:0≤ -2-l+o∨0≤ l-o)
 (l0:0≤ -s∨0≤ -1+s)
 (k2:0≤ -o∨0≤ -1+o)
 (h4:0≤ -yy∨0≤ -1+yy)
 (l5:0≤ -yr∨0≤ -1+yr)
 (q:0≤ -R+T∨0≤ -4+R-T)
 (m7:0≤ -2+yy-g∨0≤ -yy+g)
 (k3:0≤ -a+z∨0≤ -2+a-z)
 (c3:0≤ -k-2*z∨0≤ -4+k+2*z)
 (f9:0≤ -R-3*T∨0≤ -4+R+3*T)
 (j7:0≤ -2-xr∨0≤ xr)
 (g1:0≤ -4*R∨0≤ -4+4*R)
 (j8:0≤ -4+R-5*T∨0≤ -R+5*T)
 (C:0≤ -4-xr+rE∨0≤ xr-rE)
 (e9:0≤ -4-yr+rF∨0≤ yr-rF)
 (j5:0≤ -3*R-T∨0≤ -4+3*R+T)
 (m1:0≤ 4-R+T∨0≤ -8+R-T)
 (d1:0≤ -d∨0≤ -1+d)
 (j1:0≤ -4-3*R-T∨0≤ 3*R+T)
 (j0:0≤ -5*R+T∨0≤ -4+5*R-T)
 (l7:0≤ -4-5*R-3*T∨0≤ 5*R+3*T)
 (j2:0≤ -4-R-3*T∨0≤ R+3*T)
 (e4:0≤ -rA∨0≤ -2+rA)
 (f0:0≤ -2-k∨0≤ k)
 (b2:0≤ -4-k-2*z∨0≤ k+2*z)
 (k6:0≤ -4-k-2*a∨0≤ k+2*a)
 (t:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (U:0≤ -i∨0≤ -1+i)
 (c7:0≤ -H∨0≤ -1+H)
 (h5:0≤ -e∨0≤ -1+e)
 (h6:0≤ -4*T∨0≤ -4+4*T)
 (m9:0≤ R-5*T∨0≤ -4-R+5*T)
 (n0:0≤ 4-4*R∨0≤ -8+4*R)
 (f2:0≤ -rD∨0≤ -2+rD)
 (k7:0≤ -1-w∨0≤ w)
 (g2:0≤ -4-2*R+2*T-xr+rE∨0≤ 2*R-2*T+xr-rE)
 (f7:0≤ xr-yr-rE+rF∨0≤ -4-xr+yr+rE-rF)
 (l9:0≤ -4+4*yy-R+T-4*g+4*rA∨0≤ -4*yy+R-T+4*g-4*rA)
 (c4:0≤ -2-yr∨0≤ yr)
 (m2:0≤ -rE∨0≤ -2+rE)
 (c9:0≤ -4-R+T∨0≤ R-T)
 (h0:0≤ -4-xr-uu+rB∨0≤ xr+uu-rB)
 (l1:0≤ -4-3*R+3*T-xr+rE∨0≤ 3*R-3*T+xr-rE)
 (j3:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (m3:0≤ -xr-uu+rB∨0≤ -4+xr+uu-rB)
 (l6:0≤ 4*yy-4*g-2*zz+4*rA∨0≤ -4-4*yy+4*g+2*zz-4*rA)
 (k4:0≤ -4+3*yy-R+T-3*g+3*rA∨0≤ -3*yy+R-T+3*g-3*rA)
 (k5:0≤ -3*yy-R+T+3*g-2*zz-3*rA∨0≤ -4+3*yy+R-T-3*g+2*zz+3*rA)
 (n1:0≤ -4+yy-g+3*xr+rA-3*rE∨0≤ -yy+g-3*xr-rA+3*rE):False:=by
 rcases A with A|A
 ·rcases K with K|K
  ·rcases b2 with b2|b2
   ·linarith only[b2,c1,e0,e6,r]
   ·rcases V with V|V
    ·rcases d8 with d8|d8
     ·rcases f with f|f|f
      ·rcases e8 with e8|e8
       ·rcases c5 with c5|c5
        {rcases e2 with e2|e2;{rcases j with j|j;{rcases a4 with a4|a4;{rcases c9 with c9|c9;{linarith only[B,I,K,L,N,a7,b1,b6,b9,c,c9,e2,g0,h1,h7,j,n,u,x]};{rcases C with C|C<;>linarith only[C,E,F,I,M,Q,a4,a7,b0,b2,b7,b8,c,c8,c9,d5,e2,f,h,j,n,p,r,u]}};{linarith only[E,F,I,J,K,N,V,X,a4,a6,a7,b7,b9,c,c5,e2,e8,h,n,p,u,x]}};{rcases a1 with a1|a1;{linarith only[a1,f,g0,r]};{rcases b4 with b4|b4;{linarith only[E,F,I,K,V,a1,a6,a7,b0,b1,b4,c,c5,d5,f,h,j,n,p,r,u,x]};{rcases c4 with c4|c4;{linarith only[E,F,I,K,V,a1,a6,b0,b4,b5,c,c4,f,j,n,p,r,u]};{rcases C with C|C<;>linarith only[C,E,F,I,K,V,a1,a6,b0,b4,b7,c,c4,e8,f,h,j,n,p,r,u]}}}}};{rcases t with t|t;{rcases y with y|y<;>linarith only[B,D,I,N,X,a3,a6,a7,a8,b8,c,c5,c8,d2,d7,e2,f,f4,h,n,r,t,u,y]};{linarith only[E,G,J,X,a2,a3,a6,a9,b7,b9,c,c5,d8,e2,e5,e8,f,g4,h2,n,r,t,x]}}}
        ·rcases P with P|P
         ·rcases d0 with d0|d0
          ·rcases j0 with j0|j0
           {rcases c9 with c9|c9;{linarith only[E,F,I,N,W,X,b1,b6,c,c9,d0,e0,f,g0,g4,h,j0,n,p,r,u]};{rcases f3 with f3|f3;{rcases j with j|j<;>linarith only[E,F,I,J,K,V,a5,a6,a7,b0,b1,b5,b6,c,c5,d5,f,f3,h,j,j0,n,p,r,u,x]};{rcases h3 with h3|h3;{rcases c4 with c4|c4;{linarith only[I,K,M,a5,b1,b5,b8,c,c4,c9,f,f3,g5,g6,h2,h3,j0,n,r,u,x]};{rcases d3 with d3|d3;{rcases j7 with j7|j7;{rcases j with j|j<;>linarith only[b7,c4,h,j,j7]};{rcases C with C|C<;>linarith only[C,E,F,I,M,V,a6,b0,b5,b8,c,c5,c9,d0,d3,d8,f,j0,j7,n,p,r]}};{rcases j with j|j<;>linarith only[E,I,K,a6,b0,b5,c,c4,c5,d0,d3,f,f4,h7,j,n,r,u,x]}}};{rcases j with j|j;{rcases a4 with a4|a4;{rcases C with C|C<;>linarith only[C,E,F,I,M,a4,a6,b0,b2,b5,b7,b8,c,c5,c8,c9,d0,d8,f,j,n,p,r]};{linarith only[E,I,J,K,N,V,a4,a6,a7,b0,b5,c,c5,d0,d2,f,h3,j,n,r,u,x]}};{rcases c4 with c4|c4;{linarith only[E,F,I,K,a5,b0,b1,b5,c,c4,c9,f,f3,h2,j,j0,n,p,r,u,x]};{rcases f5 with f5|f5;{linarith only[E,I,K,N,a6,b0,b5,b7,b9,c,c5,c9,e8,f,f3,f5,h2,j,n,r,u,x]};{rcases k2 with k2|k2;{rcases C with C|C<;>linarith only[C,F,I,M,V,a2,a6,b7,b8,c,c4,c5,c8,c9,d8,f,f5,g5,h,j,k2,n,p,r]};{linarith only[E,I,J,V,W,a7,b0,c,c4,d0,d2,f,f5,h,h3,j,j0,k2,n,r,u,x]}}}}}}}}
           {rcases y with y|y;{rcases a1 with a1|a1;{linarith only[a1,d8,e5,f1,x]};{rcases q with q|q;{linarith only[F,I,N,V,W,X,b8,c,c8,d0,d5,f,h,j0,n,p,q,r,u,x,y]};{rcases j with j|j<;>linarith only[D,E,F,I,P,V,a0,a1,a2,a6,b0,b5,b8,c,c5,d4,d8,f,j,j0,n,p,q,r,x]}}};{linarith only[F,I,N,V,X,a6,a7,b8,b9,c,c5,c8,d5,d8,f,h,j0,n,p,r,x,y]}}
          {rcases g9 with g9|g9;{rcases t with t|t<;>linarith only[B,D,G,I,Q,X,a3,a5,a6,a8,a9,b6,b8,b9,c,c8,d0,d2,d5,d7,d8,e0,f,g9,l8,n,r,t,u,x]};{rcases j5 with j5|j5;{rcases q with q|q;{rcases t with t|t<;>linarith only[B,G,N,Q,X,a3,a6,a9,b9,c,d0,d2,d5,d7,d8,e0,e5,e7,g9,l8,n,q,r,t,x]};{linarith only[D,P,Q,X,a0,a5,a6,b8,b9,c,d0,d4,d5,e7,f,g9,j5,n,q,u,x]}};{linarith only[G,J,N,Q,X,a2,a6,b8,b9,c,d0,d6,e0,g9,j5,n,u,x]}}}
         ·linarith only[B,P,V,a2,d4,f,r]
       ·linarith only[D,E,I,J,M,N,V,a0,a3,b0,b9,c,d7,d8,e8,f,h9,l8,n,r]
      ·rcases c2 with c2|c2
       ·rcases g9 with g9|g9
        {rcases a4 with a4|a4;{rcases j5 with j5|j5;{rcases q with q|q;{rcases C with C|C;{rcases j with j|j<;>linarith only[C,E,F,I,J,L,N,Q,b1,b7,c,e0,f,g9,h,j,n,p,q,u]};{rcases d0 with d0|d0;{rcases U with U|U;{linarith only[B,C,E,I,M,Q,U,W,a4,b2,c,d0,d7,f,h,n,p,u]};{rcases b3 with b3|b3;{rcases d1 with d1|d1<;>linarith only[A,B,C,D,I,K,M,N,U,W,a8,b3,c,c1,d0,d1,d4,d5,d8,f,g9,h,h9,n,p,q,r,u]};{linarith only[C,G,I,L,M,N,U,W,b2,b3,b6,c,d0,e5,f,f1,g9,h,j9,n,p,u]}}};{rcases t with t|t<;>linarith only[B,C,D,G,I,M,Q,a5,a6,a8,a9,b2,b6,c,c2,c8,d0,d2,d4,d5,d7,d8,f,f1,g4,g9,h,n,p,r,t,u]}}};{linarith only[A,D,F,G,J,N,Q,X,a0,b2,b8,b9,c,d8,f,g9,h,j5,n,p,q,r]}};{linarith only[F,G,I,X,a5,b2,b6,c,c8,d5,d6,f,f4,g9,h,j5,n,p,u]}};{linarith only[A,D,E,I,J,K,V,X,a0,a3,a4,a5,b7,b9,c,c2,e7,f,g9,n,r]}}
        {rcases d0 with d0|d0;{rcases h3 with h3|h3;{rcases q with q|q;{rcases e9 with e9|e9;{linarith only[I,J,M,a5,b1,b2,b5,c,d4,e0,e9,f,g6,g9,h3,n,q,u]};{rcases t with t|t<;>linarith only[A,B,D,G,J,K,M,N,W,a8,a9,b2,c,d0,d2,d7,e0,e9,f,g8,g9,h,h3,n,q,r,t,u]}};{rcases t with t|t<;>linarith only[B,D,G,K,M,Q,a0,a5,a9,b2,c,d2,d5,e0,f,g6,g8,g9,h1,h3,n,q,r,t,u]}};{rcases t with t|t<;>linarith only[B,D,G,J,K,Q,X,a0,a5,a7,a9,b2,c,d2,f,g8,g9,h,h1,h3,n,r,t,u]}};{rcases t with t|t<;>linarith only[B,D,G,Q,X,a0,a3,a5,a6,a9,b2,b7,b9,c,c2,d0,d2,d5,d7,f,f4,g4,g9,l8,n,r,t,u]}}
       ·rcases j with j|j
        {rcases g1 with g1|g1;{rcases q with q|q;{rcases a4 with a4|a4;{rcases C with C|C;{linarith only[C,F,b7,j]};{rcases c7 with c7|c7;{rcases U with U|U;{linarith only[C,E,I,M,Q,U,a4,b1,b2,b5,c,c2,c7,f,g5,j,n,p,u]};{rcases f0 with f0|f0;{linarith only[A,B,D,G,K,L,a8,b2,b5,c2,f0,j,r]};{rcases y with y|y<;>linarith only[A,C,D,G,I,J,M,N,U,W,a3,a5,a7,a8,b6,c,c2,d7,f,f0,f1,h,n,p,q,r,y]}}};{linarith only[B,D,L,a4,a8,b0,c7,g1]}}};{linarith only[E,F,I,J,K,N,V,a2,a4,b5,c,c2,f,g1,j,n,p,q,u]}};{linarith only[A,B,D,F,I,K,L,N,a0,b5,c,c2,d4,d5,f,g1,j,n,p,q,r,u]}};{rcases q with q|q<;>linarith only[B,D,E,F,I,K,L,V,a0,a2,b0,b2,b5,b8,c,c2,d6,f,f4,g1,j,n,p,q,u]}}
        {rcases k9 with k9|k9;{rcases c5 with c5|c5;{rcases c7 with c7|c7;{rcases y with y|y<;>linarith only[F,I,J,L,a5,a6,a7,b1,c,c5,c7,d4,f,h,j,k9,n,p,u,y]};{linarith only[B,D,E,F,I,J,L,V,a5,a6,a7,a8,b0,b2,b8,c,c5,c7,d8,f,h,k9,n,p]}};{rcases y with y|y;{rcases e9 with e9|e9;{rcases c7 with c7|c7;{rcases t with t|t;{rcases e2 with e2|e2<;>linarith only[B,F,G,K,L,N,Q,W,a5,a7,b2,b5,c,c7,d2,e2,e9,f,g6,g8,h,h1,h2,j,n,p,t,u,y]};{rcases q with q|q<;>linarith only[B,D,F,G,J,K,L,Q,W,a0,a9,b1,b2,c,e0,e5,e9,f,f1,g6,g8,h,h1,h7,j,n,p,q,r,t,u,y]}};{linarith only[E,F,I,L,Q,V,W,b2,c,c7,e9,f,g6,h,j,n,p,u,y]}};{linarith only[c5,e9,k0,k9]}};{rcases e9 with e9|e9<;>linarith only[E,F,I,L,Q,a5,a6,a7,b1,c,c5,d5,e0,e9,f,g6,h,j,k0,k9,n,p,u,y]}}};{rcases f7 with f7|f7;{rcases e9 with e9|e9;{rcases y with y|y<;>linarith only[a6,a7,b6,e9,g6,k9,y]};{rcases e4 with e4|e4;{linarith only[B,D,E,G,J,K,L,M,Q,a8,a9,b2,c,c2,e4,e9,f,f7,g8,h,j,n,p,r,u]};{rcases U with U|U;{linarith only[B,D,E,I,M,Q,U,V,a8,b0,b1,b2,b5,c,c2,e9,f,f7,g5,j,n,p,u]};{rcases f0 with f0|f0;{linarith only[A,B,D,G,K,L,M,a8,b2,e9,f0,f7,j,j9,r]};{rcases t with t|t<;>linarith only[G,J,K,L,M,U,a2,a5,a6,b5,c,c2,d2,e4,e9,f,f0,f7,j,k9,l8,n,p,t,u]}}}}};{linarith only[F,b7,f7,h,j,k0]}}}
      ·linarith only[d8,f]
     ·rcases c9 with c9|c9
      ·linarith only[E,F,G,L,N,X,a3,b6,c,c9,d4,d8,e0,g8,h,h1,n,p,r,u,x]
      ·rcases j with j|j
       ·rcases d9 with d9|d9
        ·rcases f with f|f|f
         {rcases e8 with e8|e8;{rcases c4 with c4|c4;{linarith only[D,E,F,I,K,V,a0,b0,b5,c,c4,f,f1,h1,j,n,p,r,u,x]};{rcases C with C|C;{linarith only[C,F,b7,j]};{rcases b4 with b4|b4;{linarith only[A,C,D,E,I,J,M,V,W,a0,a5,b0,b4,c,c4,d8,f,h,j,n,p,r,u,x]};{rcases c6 with c6|c6;{rcases a1 with a1|a1<;>linarith only[C,E,I,K,M,V,a1,a6,b0,b4,b5,c,c6,f,g0,j,n,p,r,u]};{rcases t with t|t<;>linarith only[B,C,E,G,J,M,N,Q,X,a2,a3,a9,b0,c,c6,d2,d6,d7,d9,e0,e5,e8,f,g4,h,n,p,r,t,x]}}}}};{linarith only[D,E,I,J,M,N,V,a0,a3,b0,b9,c,d7,d9,e8,f,h9,l8,n,r]}}
         ·rcases b4 with b4|b4
          ·linarith only[A,D,E,F,I,L,V,W,a0,b0,b4,c,f,f1,h,j,n,p,r,u]
          ·rcases C with C|C
           ·linarith only[C,F,b7,j]
           {rcases P with P|P;{rcases q with q|q;{rcases c2 with c2|c2;{rcases k7 with k7|k7;{rcases t with t|t<;>linarith only[B,C,D,E,G,J,N,X,a3,a8,a9,b2,b7,c,c2,d2,d7,d9,f,g4,h,k7,n,p,q,r,t,u]};{rcases U with U|U;{linarith only[E,I,N,Q,U,V,X,b2,b8,c,d5,f,j,k7,n,u]};{rcases f0 with f0|f0;{linarith only[B,D,G,L,a3,a8,b2,d9,f0,h9,j,r]};{rcases y with y|y<;>linarith only[C,I,J,N,U,W,X,a5,a6,a7,b4,b6,b7,c,c2,d4,d5,f,f0,h,k7,n,p,q,u,y]}}}};{rcases U with U|U;{linarith only[C,E,I,M,Q,U,V,b1,b2,b5,c,c2,c9,f,g5,n,p,u]};{rcases c4 with c4|c4;{linarith only[A,C,G,I,K,L,M,U,a2,a5,a6,b4,b5,b6,c,c4,f,h1,j,n,p,u]};{rcases e3 with e3|e3|e3;{linarith only[C,E,G,J,L,M,N,U,a6,b2,b4,b5,c,c2,d9,e3,e5,f,f1,j,p]};{rcases f0 with f0|f0<;>linarith only[A,C,D,E,G,J,K,L,M,N,P,U,a8,b2,b5,c,c1,c2,d4,d9,e3,f,f0,j,p,q,r,u]};{rcases e8 with e8|e8;{rcases f0 with f0|f0<;>linarith only[A,B,C,D,E,G,L,U,X,a5,a8,b2,b5,b7,c,c2,c4,d4,d5,d9,e3,e8,f,f0,h,h9,j,p,q,r,u]};{linarith only[A,C,G,J,K,L,M,P,U,a3,a5,b5,c,c2,d7,e3,e8,f,p,q,r]}}}}}};{linarith only[C,D,E,I,J,K,L,M,N,P,Q,V,a0,c,c1,f,g4,h,j,n,p,q,u]}};{rcases h8 with h8|h8|h8;{linarith only[A,B,E,G,J,N,P,Q,a2,a3,b9,c,d6,d8,d9,h8,j,r]};{linarith only[A,B,E,G,J,N,P,Q,X,a2,a3,b2,b9,c,d9,h8,h9,r]};{rcases t with t|t<;>linarith only[B,C,D,E,G,J,K,M,N,P,Q,a0,a2,a3,a9,b2,c,d2,d6,d9,f,h,h8,p,r,t,u]}}}
         ·linarith only[d9,f]
        {rcases k8 with k8|k8;{rcases g7 with g7|g7;{linarith only[d9,g7]};{rcases e2 with e2|e2;{rcases q with q|q<;>linarith only[A,D,E,F,I,J,K,L,N,Q,a0,a2,a7,b0,b6,c,d9,e2,g7,h,j,n,p,q,x]};{rcases q with q|q;{linarith only[b6,d9,g7,q]};{rcases h8 with h8|h8|h8<;>linarith only[A,B,D,E,G,J,K,L,N,Q,a0,a2,a5,b9,c,d5,d6,d9,e2,e7,f4,h2,h8,j,k8,q,r,x]}}}};{rcases q with q|q;{rcases g7 with g7|g7<;>linarith only[b6,d9,g7,q]};{linarith only[A,B,D,G,K,L,N,a0,a2,b8,b9,c,d5,d9,j,k8,n,q,r,x]}}}
       ·rcases P with P|P
        ·rcases c2 with c2|c2
         ·rcases g3 with g3|g3
          ·rcases l4 with l4|l4
           ·rcases e4 with e4|e4
            {rcases h6 with h6|h6;{rcases f with f|f|f;{rcases l2 with l2|l2;{linarith only[D,F,G,J,K,P,Q,a0,a9,b0,b8,b9,c,e4,f,h,j,l2,n,p,r,u,x]};{rcases a1 with a1|a1;{linarith only[a1,f,g0,r]};{rcases l1 with l1|l1<;>linarith only[E,F,G,I,J,K,M,a1,a2,a9,b0,b6,b7,b8,c,e4,f,g4,g5,h,h6,j,l1,l2,n,p,r,u]}}};{rcases h3 with h3|h3;{rcases C with C|C;{rcases q with q|q<;>linarith only[B,C,E,F,G,J,K,L,Q,a9,b2,b7,c,e0,e4,f,g6,g8,h,h1,h3,h6,j,n,p,q,u]};{linarith only[B,C,D,E,G,J,K,L,M,Q,a8,a9,b2,c,c2,e4,f,g8,h,j,n,p,r,u]}};{linarith only[B,E,G,J,K,L,Q,a7,a9,b2,c,e4,f,g8,h,h1,h3,j,n,u]}};{linarith only[B,E,F,G,K,L,Q,a9,b2,c,e4,f,f4,g8,h,h1,j,l4,n,p,x]}};{rcases y with y|y<;>linarith only[F,G,J,W,a7,a9,b6,b8,c,c1,c8,c9,d8,e0,e4,e5,f1,h,h6,j,n,p,u,x,y]}}
            ·rcases y with y|y
             ·rcases c0 with c0|c0
              ·rcases g7 with g7|g7
               ·rcases a4 with a4|a4
                {rcases f with f|f|f;{rcases j8 with j8|j8;{linarith only[E,F,I,Q,V,a4,b0,b1,b8,c,c8,f,h,j,j8,n,p,r,u]};{rcases C with C|C<;>linarith only[C,E,F,I,M,W,a4,b0,b1,b2,b7,c,c9,d8,e5,f,g5,g7,h,j,j8,j9,n,p,r,u,x,y]}};{rcases g2 with g2|g2;{linarith only[E,F,I,J,L,Q,W,a5,b1,b7,c,c9,e0,f,g2,h,j,n,p,u,y]};{rcases h5 with h5|h5;{linarith only[E,I,M,P,Q,a4,b0,b2,b8,c,c2,e5,f,g2,h,h5,j,n,p,r,u]};{rcases f9 with f9|f9;{rcases U with U|U;{linarith only[B,D,U,a0,a4,a8,f9,h5]};{rcases b4 with b4|b4;{rcases c5 with c5|c5;{linarith only[I,J,L,M,N,U,a6,a7,b1,b4,c,c5,d4,f,g2,g3,g7,h,j9,n,p]};{rcases k3 with k3|k3;{rcases d3 with d3|d3;{linarith only[D,P,U,W,X,a0,a5,b2,b4,b7,b8,c,c0,c1,d3,f,g2,g3,h,k3,n,p,u,y]};{rcases q with q|q;{linarith only[E,I,J,L,M,N,U,W,b1,b4,c,f,g2,g3,h,j9,k3,n,p,q,u]};{rcases c3 with c3|c3<;>linarith only[A,D,E,G,I,K,L,a0,a4,a6,c,c1,c3,c5,d3,d4,f,g2,g3,j,n,p,q,r,u]}}};{linarith only[J,K,L,M,U,a5,a6,b2,b4,b5,b8,c,c5,f,g2,j,j9,k3,n,p,u]}}};{rcases f0 with f0|f0;{linarith only[A,B,D,G,K,L,a8,b2,b4,f0,h,j,r,y]};{rcases q with q|q<;>linarith only[D,I,J,K,L,N,P,Q,U,W,X,a0,a4,a6,b4,b7,c,c1,c2,d4,f,f0,g2,g3,h,j,n,p,q,u,y]}}}};{linarith only[D,E,F,I,M,N,P,V,W,a0,b2,c,c0,c1,d6,f,f9,g2,h,j,n,p,u,y]}}}};{linarith only[f,g7]}}
                ·rcases f with f|f|f<;>linarith only[A,D,E,F,I,J,K,N,P,Q,V,W,a0,a4,b0,b9,c,c1,f,f4,g7,h,j,n,p,r,u,x,y]
               ·rcases t with t|t<;>linarith only[c0,d2,e4,g7,t,u]
              ·linarith only[B,D,F,G,J,K,L,P,W,a0,a5,b1,b7,b8,c,c0,c1,c2,h,j,n,p,x,y]
             {rcases h4 with h4|h4;{rcases j1 with j1|j1;{rcases c0 with c0|c0;{rcases c7 with c7|c7;{rcases j6 with j6|j6;{linarith only[A,D,E,I,a0,a5,a7,b7,c,c0,c2,c7,e7,f4,h,j,j1,j6,n,r,u,x,y]};{rcases f with f|f|f;{linarith only[A,D,K,a0,a8,c0,f,h4,j1,j6,r]};{rcases f3 with f3|f3;{linarith only[A,D,F,I,J,L,a0,a5,a7,b1,c,c7,d4,f,f3,h,j,j1,n,p,r,u,y]};{rcases b4 with b4|b4;{linarith only[A,D,F,I,J,L,N,W,a0,b4,c,c7,d4,f,f3,h,h2,j,j1,n,p,r,u,y]};{rcases d1 with d1|d1<;>linarith only[A,D,F,I,J,K,L,N,a6,a7,a8,b4,b7,c,c0,c1,c2,c7,d1,d4,f,h,h9,j,j1,n,p,r,u,y]}}};{linarith only[c0,f,h4]}}};{linarith only[F,I,L,N,Q,a7,b6,b7,c,c0,c2,c7,d4,g3,h,j1,n,p,u,x,y]}};{linarith only[B,D,J,K,L,P,a0,a5,a7,b1,b7,b8,c,c0,c2,d4,f4,h,j,j1,n,x,y]}};{rcases l7 with l7|l7;{linarith only[A,D,F,G,I,J,L,N,P,Q,a0,a7,b1,c,c1,h,j,j1,l7,n,p,x,y]};{rcases g1 with g1|g1;{rcases t with t|t<;>linarith only[b6,d2,e4,g1,h4,l7,t,u]};{linarith only[A,D,F,G,I,J,N,a0,a7,b2,b8,c,c8,d8,f1,g0,g1,h,j,n,p,x,y]}}}};{linarith only[A,D,F,I,N,Q,a7,a8,b1,b7,c,c2,c8,c9,e0,f1,h,h4,j,n,p,r,x,y]}}
           ·linarith only[B,D,E,F,G,K,L,Q,a3,a8,b2,c,d5,g8,h,h1,j,l4,n,p,r,x]
          ·rcases b4 with b4|b4
           ·linarith only[A,B,D,F,I,J,L,N,W,a0,a2,b0,b4,c,c8,d8,g3,h,j,n,p,u,x]
           {rcases a1 with a1|a1;{linarith only[D,G,P,X,a0,a1,a5,b1,b2,b6,b7,b8,b9,c,c1,c2,d5,g3,h,n,r,x]};{rcases c7 with c7|c7;{rcases j0 with j0|j0;{rcases f5 with f5|f5;{rcases f with f|f|f;{linarith only[E,I,K,a5,a6,b4,b6,b7,c,c2,c7,c9,f,f4,f5,j,n,r,u,x]};{rcases d1 with d1|d1;{linarith only[A,D,L,X,a8,d1,f,f5,r]};{rcases S with S|S<;>linarith only[E,I,J,K,L,N,S,a5,a6,b1,b4,b7,b9,c,c2,c7,d1,d4,e7,f5,h9,j,n,u]}};{linarith only[K,L,a1,a5,a6,b4,b7,b8,b9,c,c2,c7,d4,d5,f,f5,j,n]}};{rcases f with f|f|f;{rcases C with C|C<;>linarith only[C,E,F,I,K,V,a1,b7,b8,c,c2,c7,f,f5,g3,h,j,j0,n,p,r,u]};{rcases d3 with d3|d3;{rcases d1 with d1|d1;{rcases C with C|C;{linarith only[C,F,b7,g3,h,j]};{rcases U with U|U<;>linarith only[B,C,E,I,J,N,Q,U,V,X,a6,b2,b4,b7,c,c2,d1,d3,d6,d7,f,f5,g3,g5,h,j,n,p,u]}};{rcases y with y|y<;>linarith only[J,V,W,a7,c7,d1,d3,f5,h,h9,j,j0,u,y]}};{linarith only[E,G,I,J,K,N,b9,c,c7,d3,f,f5,g3,h,j,j0,n,u]}};{linarith only[G,K,L,N,a1,b6,b7,b8,b9,c,c2,c7,f,f5,j,j0,n]}}};{linarith only[D,P,V,a0,a2,c1,c7,d4,g3,h,j,j0]}};{rcases q with q|q;{rcases f with f|f|f;{linarith only[b0,c7,f]};{rcases y with y|y<;>linarith only[B,D,F,I,J,L,N,W,a5,a6,a7,a8,b0,b4,b7,b9,c,c2,c7,c8,e0,f,g3,h,n,p,q,u,y]};{linarith only[E,G,L,N,a1,b6,b7,b8,c,c2,c7,f,f4,g3,g5,h,n,q,x]}};{linarith only[D,L,P,Q,V,a0,c1,c7,d4,g3,h,j,q]}}}}
         ·rcases g3 with g3|g3
          ·rcases l4 with l4|l4
           ·rcases e4 with e4|e4
            {rcases h6 with h6|h6;{rcases f with f|f|f;{rcases l2 with l2|l2;{linarith only[D,F,G,J,K,P,Q,a0,a9,b0,b8,c,c2,e4,f,h,j,l2,n,p,r,u,x]};{rcases a1 with a1|a1;{linarith only[a1,f,g0,r]};{rcases l1 with l1|l1<;>linarith only[E,F,G,I,J,K,M,a1,a2,a9,b0,b6,b7,b8,c,e4,f,g4,g5,h,h6,j,l1,l2,n,p,r,u]}}};{rcases h3 with h3|h3;{rcases C with C|C;{rcases q with q|q<;>linarith only[B,C,E,F,G,J,K,L,Q,a9,b2,b7,c,e0,e4,f,g6,g8,h,h1,h3,h6,j,n,p,q,u]};{linarith only[B,C,D,E,G,J,K,L,M,Q,a8,a9,b2,c,c2,e4,f,g8,h,j9,n,p,r,u]}};{linarith only[B,E,G,J,K,L,Q,a7,a9,b2,c,e4,f,g8,h,h1,h3,j,n,u]}};{linarith only[B,E,F,G,K,L,Q,a9,b2,c,e4,f,f4,g8,h,h1,j,l4,n,p,x]}};{rcases y with y|y<;>linarith only[F,G,J,W,a7,a9,b6,b8,c,c1,c8,c9,d8,e0,e4,e5,f1,h,h6,j,n,p,u,x,y]}}
            ·rcases y with y|y
             {rcases c0 with c0|c0;{rcases g7 with g7|g7;{rcases a4 with a4|a4;{rcases f with f|f|f;{rcases q with q|q;{rcases C with C|C<;>linarith only[C,E,F,I,M,Q,W,a4,b0,b1,b2,b7,b8,c,c2,c8,c9,f,h,j,n,p,q,r,u,x,y]};{linarith only[E,F,I,Q,a4,b0,b1,b2,b8,c,c8,f,h,j,n,p,q,r,u]}};{rcases g2 with g2|g2;{linarith only[E,F,I,J,L,Q,W,a5,b1,b7,c,c9,e0,f,g2,h,j,n,p,u,y]};{rcases h5 with h5|h5;{linarith only[E,I,M,P,Q,a4,b0,b2,b8,c,c2,e5,f,g2,h,h5,j,n,p,r,u]};{rcases f9 with f9|f9;{rcases U with U|U;{linarith only[B,D,U,a0,a4,a8,f9,h5]};{rcases e9 with e9|e9;{rcases t with t|t<;>linarith only[B,D,G,K,M,N,Q,W,a0,b2,c,c0,d2,e0,e4,e9,f,g2,g6,g8,h,n,p,r,t,u,y]};{rcases f0 with f0|f0;{linarith only[A,B,D,G,K,L,a8,b2,e9,f0,h,j,k0,r]};{rcases q with q|q<;>linarith only[A,B,D,I,K,L,N,P,U,W,X,a0,a4,b7,c,c0,c1,c2,d4,e9,f,f0,g2,g3,h,j,k0,n,p,q,u,y]}}}};{linarith only[D,E,F,I,M,N,P,V,W,a0,b2,c,c0,c1,d6,f,f9,g2,h,j,n,p,u,y]}}}};{linarith only[f,g7]}};{rcases f with f|f|f<;>linarith only[A,D,E,F,I,J,K,N,P,Q,V,W,a0,a4,b0,b9,c,c1,f,f4,g7,h,j,n,p,r,u,x,y]}};{rcases t with t|t<;>linarith only[c0,d2,e4,g7,t,u]}};{linarith only[B,D,F,G,J,K,L,P,W,a0,a5,b1,b8,c,c0,c1,c2,h,j,n,p,x,y]}}
             {rcases h4 with h4|h4;{rcases j1 with j1|j1;{rcases d1 with d1|d1;{rcases f3 with f3|f3;{linarith only[B,D,F,J,L,N,a0,a7,b1,b8,c,d1,d4,f3,h,j,j1,n,p,r,u,x,y]};{rcases q with q|q<;>linarith only[A,B,D,F,I,J,K,L,P,a0,a3,a5,a7,a8,b6,c,c1,d1,d4,f3,h,h2,h4,j,j1,n,p,q,r,x,y]}};{linarith only[B,D,F,I,J,K,Q,a5,a7,a8,b6,c,c2,d1,d4,h,h9,j,n,p,r,u,y]}};{rcases l7 with l7|l7;{linarith only[A,D,F,G,I,J,L,N,P,Q,a0,a7,b1,c,c1,h,j,j1,l7,n,p,x,y]};{rcases g1 with g1|g1;{rcases t with t|t<;>linarith only[b6,d2,e4,g1,h4,l7,t,u]};{linarith only[A,D,F,G,I,J,N,a0,a7,b2,b8,c,c8,d8,f1,g0,g1,h,j,n,p,x,y]}}}};{linarith only[A,D,F,I,N,Q,a7,a8,b1,c,c2,c8,c9,e0,f1,h,h4,j,n,p,r,x,y]}}
           ·linarith only[B,D,E,F,G,K,L,Q,a3,a8,b2,c,d5,g8,h,h1,j,l4,n,p,r,x]
          {rcases b4 with b4|b4;{linarith only[A,D,F,I,J,L,P,Q,V,W,a0,a5,b4,c,c8,d8,g3,h,j,n,p,u,x]};{rcases q with q|q;{rcases m5 with m5|m5;{linarith only[G,K,X,a5,b1,b2,b6,b8,b9,c,c1,e5,f1,m5,n,q,r,x]};{rcases g1 with g1|g1;{rcases b3 with b3|b3;{rcases t with t|t<;>linarith only[B,D,F,K,L,N,a3,a8,a9,b3,b6,b9,c,d2,d4,f4,g3,g8,h,j,m5,n,p,q,r,t,x]};{rcases d0 with d0|d0;{rcases a4 with a4|a4;{rcases U with U|U;{rcases c7 with c7|c7;{rcases C with C|C<;>linarith only[C,F,I,M,U,a4,a6,b2,b3,b4,b5,b7,b8,c,c2,c7,c8,c9,g3,g5,h,j,n,p]};{linarith only[B,D,U,a4,a8,b0,c7,g1]}};{linarith only[F,G,L,U,W,a5,b2,b3,b6,b8,c,c1,c9,d0,d8,e5,g3,h,j,n,p,u]}};{linarith only[E,I,J,N,V,W,X,a2,a4,b3,b9,c,c9,d0,g3,h,n,u,x]}};{rcases y with y|y<;>linarith only[a6,a7,b6,c2,d0,y]}}};{rcases y with y|y<;>linarith only[F,I,J,L,W,a2,a5,a7,b8,c,c8,g1,g3,h,j,n,p,q,u,x,y]}}};{linarith only[D,K,L,P,Q,V,a0,a6,b4,c1,d4,g3,h,j,q]}}}
        {rcases h8 with h8|h8|h8;{linarith only[A,B,D,E,F,G,P,V,a0,a5,b2,b9,c,d5,h,h8,j,m0,p,r,x]};{linarith only[A,B,E,G,K,P,Q,a2,a5,b2,b9,c,d5,d7,h8,j,r,x]};{rcases c7 with c7|c7<;>linarith only[A,B,D,F,G,K,L,N,P,V,a0,a2,a3,b0,c,c7,d4,d5,h,h8,j,p,r,u,x]}}
    ·linarith only[E,F,J,K,N,Q,V,X,a2,b9,c,e6,e7,g4,h,n,p,u,x]
  ·rcases S with S|S
   ·rcases P with P|P
    ·rcases f8 with f8|f8
     ·rcases k6 with k6|k6
      ·linarith only[c1,d6,e0,k6,r]
      ·rcases h6 with h6|h6
       ·rcases c9 with c9|c9
        ·linarith only[A,B,D,E,M,S,a3,a5,a8,b5,b6,b9,c,c9,d4,d7,f8,h6,h7,r,x]
        ·rcases f9 with f9|f9
         ·rcases m4 with m4|m4
          ·rcases d8 with d8|d8
           {rcases d0 with d0|d0;{rcases c6 with c6|c6;{rcases V with V|V;{rcases f with f|f|f;{rcases d3 with d3|d3;{rcases C with C|C<;>linarith only[C,E,F,I,M,Q,S,V,b0,b1,b5,b8,c,c6,c8,c9,d3,f,f8,f9,j9,n,p,r,u,x]};{linarith only[A,D,E,F,I,M,S,a0,b0,b5,c,d3,f,f4,f8,h7,n,p,r,u,x]}};{rcases d3 with d3|d3;{rcases q with q|q;{rcases c7 with c7|c7;{rcases U with U|U;{rcases C with C|C<;>linarith only[C,E,F,I,M,Q,S,U,V,b1,b5,c,c6,c7,c8,c9,d3,e6,f,f8,f9,g5,n,p,q,u]};{linarith only[E,J,L,M,N,S,U,b5,b9,c,d3,f,f8,k6,m4,q,u]}};{linarith only[B,D,L,V,a8,b0,c7,d3,f9,q]}};{linarith only[A,D,E,F,G,M,N,P,Q,S,a0,c,d3,d5,d8,f,f8,f9,k6,p,q]}};{linarith only[E,F,G,I,L,M,N,Q,S,b5,c,d3,d5,f,f4,f8,h7,n,p,u]}};{linarith only[d8,f]}};{linarith only[A,D,E,F,J,N,S,V,X,a0,a2,a8,c,e6,e7,h,h1,p,r,u,x]}};{linarith only[A,B,D,I,L,M,N,P,W,a0,a3,b0,b9,c,c6,c8,d0,d5,d8,e6,f8,h,n]}};{linarith only[D,E,I,L,M,N,S,a2,a3,a6,a8,b0,b5,b6,b9,c,c9,d0,d8,e6,f8,f9,n]}}
           {rcases c3 with c3|c3;{rcases U with U|U;{rcases e8 with e8|e8;{rcases a1 with a1|a1;{linarith only[U,a1,g0]};{rcases f7 with f7|f7;{rcases C with C|C<;>rcases f with f|f|f<;>linarith only[B,C,D,E,I,J,K,M,N,Q,S,U,X,a0,a1,a5,b0,b1,b5,b8,c,c3,c8,d5,d7,e6,e8,f,f7,f8,f9,g6,n,p,u]};{linarith only[F,f7,f8,k0]}}};{linarith only[B,D,L,M,U,a2,a8,b0,c3,e6,e8]}};{linarith only[D,E,F,J,L,M,N,S,U,a0,b5,b9,c,c1,c3,d8,e5,f8,m4,p,u]}};{linarith only[A,D,E,F,G,I,J,M,N,S,X,a0,a2,b5,c,c3,f4,f8,h7,n,p,r,x]}}
          ·linarith only[D,E,F,G,J,S,X,a0,a5,b1,b9,c,e5,f1,g0,h,k6,m4,p,r,x]
         {rcases c0 with c0|c0;{rcases t with t|t<;>linarith only[E,F,G,M,N,S,a9,c,c0,d2,d5,e0,e5,f1,f8,f9,g5,h6,k6,n,p,t,u,x]};{linarith only[B,E,F,G,K,M,N,P,S,c,c0,c1,d5,f8,f9,g0,h6,k6,p]}}
       ·rcases y with y|y<;>linarith only[F,I,L,M,N,W,a7,b6,b8,c,c8,d5,e5,f1,f8,h,h6,k6,n,p,u,x,y]
     {rcases e8 with e8|e8;{rcases q with q|q;{rcases b4 with b4|b4;{linarith only[E,F,I,J,L,M,S,W,a5,b1,b4,c,e6,e7,f8,h,n,p,q,u,x]};{rcases a4 with a4|a4;{rcases l6 with l6|l6;{rcases c9 with c9|c9;{linarith only[E,F,G,K,M,N,S,a3,b6,c,c9,e5,f1,f8,g4,g8,h,n,p,r,u,x]};{rcases l5 with l5|l5;{rcases a1 with a1|a1;{linarith only[E,F,G,L,M,N,S,a1,b1,b5,b6,c,d6,e5,f1,f8,g0,l5,p,q]};{rcases U with U|U;{rcases h0 with h0|h0;{linarith only[b4,f8,h0,n3]};{rcases f with f|f|f<;>linarith only[B,E,I,K,M,Q,U,a1,a2,a4,a5,a6,b0,b5,b6,b8,c,c8,c9,e1,e6,f,f8,g5,h0,l5,n,q,u]}};{linarith only[E,G,J,L,M,S,U,a1,a5,b5,b9,c,d6,e5,f1,f8,h9,l5,q]}}};{rcases C with C|C;{linarith only[C,F,f8]};{rcases t with t|t;{rcases k7 with k7|k7<;>linarith only[B,C,E,G,K,M,P,Q,S,X,a3,a5,b0,c,d2,d7,e0,e5,e7,e8,g5,h,k7,l5,n,p,q,r,t,x]};{linarith only[B,C,G,J,M,Q,a3,a7,a9,b6,b8,c,d7,e0,h,l5,l6,n,p,q,r,t,x]}}}}};{linarith only[B,E,G,J,K,M,S,a2,a9,b9,c,d6,d7,f8,h2,l6,n2,q,x]}};{linarith only[E,I,J,N,S,X,a2,a4,a6,b4,b6,b7,c,e7,e8,f4,n,u,x]}}};{linarith only[A,B,D,E,F,I,L,M,N,P,S,a0,a2,b0,c,d5,f8,g0,h,n,p,q,x]}};{rcases V with V|V;{rcases a4 with a4|a4;{rcases k8 with k8|k8<;>linarith only[A,B,D,L,M,a2,a4,a8,b0,d6,e8,k8]};{linarith only[A,D,E,I,M,P,S,V,a0,a2,a4,a5,c,d5,d7,e7,e8,f4,h7,n,x]}};{linarith only[A,D,E,F,J,K,M,N,S,V,a0,a2,a8,b0,b6,c,e6,e7,e8,h,p,x]}}}
    ·linarith only[A,B,D,E,F,G,J,P,S,X,a0,a2,a5,b9,c,d6,g0,h,p,r,x]
   ·rcases y with y|y
    ·rcases c5 with c5|c5
     ·rcases d3 with d3|d3
      {rcases t with t|t;{linarith only[A,B,D,S,X,a3,a5,a6,a7,a8,b9,c,c5,c8,d2,d3,e7,h,r,t,u,x,y]};{rcases b4 with b4|b4;{linarith only[F,J,S,X,a6,a7,a9,b1,b4,c,c5,c8,d3,e0,e7,h,p,t,u,x,y]};{rcases d1 with d1|d1;{rcases a4 with a4|a4;{rcases P with P|P;{rcases e2 with e2|e2;{rcases c6 with c6|c6;{rcases C with C|C;{linarith only[B,C,F,J,K,S,X,a6,a7,a9,b4,b7,c,c1,c5,c8,d3,e0,h,p,r,t,x,y]};{rcases f with f|f|f<;>linarith only[B,C,E,J,K,L,M,P,S,a4,a6,a7,a9,b1,b4,b5,b6,b8,c,c6,c8,d3,d5,e0,e2,f,f1,g0,g5,h,h1,j9,l8,n,p,r,t,x,y]}};{linarith only[B,D,J,P,S,X,a0,a7,a9,b6,b9,c,c1,c6,c8,d3,d7,e2,h,r,t,x]}};{linarith only[B,G,J,K,P,S,X,a6,a7,a9,b9,c,c1,c5,d7,e0,e2,h,t,x,y]}};{linarith only[A,B,G,J,K,L,P,S,X,a6,a7,a9,c,c5,d6,d7,f4,h,r,t,x,y]}};{linarith only[A,B,K,S,X,a2,a4,a6,a7,a9,b9,c,c5,d1,d3,d5,e7,t,x]}};{linarith only[B,G,J,K,S,X,a2,a6,a7,a9,c,c5,d1,d3,d7,f4,h,t,u,y]}}}}
      {rcases q with q|q;{rcases a1 with a1|a1;{linarith only[G,a1,b1,c1,d3,r,x]};{rcases h4 with h4|h4;{rcases a4 with a4|a4;{rcases f with f|f|f;{rcases j with j|j<;>linarith only[B,G,K,Q,a1,a4,b0,b6,d3,f,h4,h7,j,r,u]};{rcases U with U|U;{linarith only[B,E,F,I,J,K,N,Q,U,X,b9,c,d3,f,h,n,p,q,u]};{rcases c3 with c3|c3;{rcases j with j|j<;>linarith only[A,B,D,G,L,U,W,a3,a8,b1,c3,d3,f,h,h9,j,q,r,u,y]};{linarith only[a4,c3,d4]}}};{linarith only[b6,f,h4,q]}};{linarith only[A,E,F,I,K,N,X,a3,a4,a7,b6,c,c5,d3,e7,f4,h,n,p,q,r,x,y]}};{linarith only[B,D,I,N,S,X,a1,a3,a6,a7,a8,b9,c,c5,c8,d3,d7,h,h4,n,r,x,y]}}};{linarith only[A,B,F,G,J,K,N,Q,S,X,a6,a7,b1,c,c1,c5,d3,h,p,q,r,x]}}
     ·rcases f2 with f2|f2
      ·rcases j with j|j
       ·rcases m8 with m8|m8
        ·rcases P with P|P
         {rcases d9 with d9|d9;{rcases c9 with c9|c9;{linarith only[A,B,D,I,N,S,W,a3,a8,b6,c,c8,c9,e1,f1,f2,f6,h,j,n,r,u,x,y]};{rcases b3 with b3|b3;{rcases j2 with j2|j2;{rcases C with C|C;{linarith only[C,F,b7,j]};{rcases q with q|q;{rcases t with t|t<;>linarith only[A,B,C,D,J,K,M,N,S,W,X,a3,a8,a9,c,d2,d4,d9,e1,f2,f6,h,j2,p,q,r,t,y]};{linarith only[A,B,C,D,E,I,K,L,M,P,a0,a5,b8,c,c1,d5,h,j,n,p,q,u,x]}}};{linarith only[L,a2,b3,e7,j,j2]}};{rcases f3 with f3|f3;{linarith only[E,F,I,J,L,N,W,a7,b1,b3,c,e6,f3,h,j,n,p,u,x,y]};{rcases m3 with m3|m3;{rcases j8 with j8|j8;{linarith only[L,a2,b3,e7,j,j8]};{rcases c4 with c4|c4;{linarith only[F,I,L,N,S,W,b8,c,c4,c8,e5,f1,f3,h,h2,j,j8,n,p,u,x,y]};{rcases c7 with c7|c7;{rcases j4 with j4|j4;{rcases U with U|U<;>linarith only[G,I,L,N,P,S,U,W,a2,a3,b3,b5,b6,b7,b8,c,c5,c7,c8,c9,d6,d9,e1,e5,e6,f1,f2,f6,g5,h,j,j4,j8,m3,n,u,y]};{linarith only[E,I,N,W,b6,c,c4,c7,c9,e1,e7,f2,f6,h,j,j4,j8,n,u,x,y]}};{linarith only[B,D,I,J,L,N,S,W,a8,b0,b7,c,c4,c7,c8,e1,f2,f6,h,j8,m3,n,u,x,y]}}}};{linarith only[D,E,I,L,M,N,W,a3,a8,b0,b3,b6,c,c9,d6,d9,e1,e6,g6,h,m3,m8,n,n4,y]}}}}};{rcases q with q|q<;>linarith only[A,B,D,E,F,G,I,K,L,N,P,S,W,X,a0,a8,b1,b6,c,c1,c8,d5,d7,d9,e1,e7,f2,f6,h,j,n,p,q,r,x,y]}}
         {rcases q with q|q;{linarith only[A,B,G,P,S,W,X,a2,a3,a5,b6,c,d6,d7,e1,f2,f6,h,q,r,x,y]};{rcases C with C|C;{linarith only[C,F,b7,j]};{rcases e9 with e9|e9;{linarith only[A,C,D,E,J,K,L,M,P,a0,a2,a5,b0,b5,b8,c,d4,e9,g6,j,n,p,u,x]};{rcases t with t|t<;>linarith only[A,B,C,D,G,J,K,L,M,Q,S,X,a0,a2,a3,a5,a9,c,d2,e9,h,j,k0,p,q,r,t,x]}}}}
        ·linarith only[B,G,J,K,N,Q,S,X,a2,a3,c,d6,d7,e0,e1,f2,f6,h,k0,m8,r,x]
       ·rcases b3 with b3|b3
        ·rcases f7 with f7|f7
         ·rcases b2 with b2|b2
          ·linarith only[B,L,b2,e6,f1,h1,j]
          ·rcases P with P|P
           ·rcases k5 with k5|k5
            {rcases t with t|t;{linarith only[A,B,E,F,I,L,N,a7,b2,c,d2,g4,h,h1,j,k5,n,p,t,u,x]};{rcases f with f|f|f;{linarith only[A,E,F,I,J,K,P,Q,a6,a7,a9,b3,b5,b8,c,c5,f,j,k5,n,p,r,t,x]};{rcases f3 with f3|f3<;>linarith only[A,B,D,F,G,J,K,Q,S,W,a7,a8,a9,b2,b3,c,d5,e1,f,f2,f3,f6,h,h1,j,k5,n2,p,r,t,u,y]};{linarith only[A,B,G,K,M,P,S,a7,a9,b1,c,c1,d5,f,f7,g6,k5,p,t,x]}}}
            ·rcases l9 with l9|l9
             {rcases k4 with k4|k4;{rcases a1 with a1|a1;{linarith only[A,G,K,N,S,X,a1,b1,b2,c,d2,d5,e1,f2,f6,h1,k4,x]};{rcases f with f|f|f;{rcases c3 with c3|c3;{linarith only[Q,b3,c3,e6,f,r]};{rcases q with q|q<;>linarith only[A,B,E,F,I,J,K,M,N,P,W,X,a3,a6,b5,b8,c,c3,c5,d2,d4,e1,f,f2,f6,f7,g6,h,k4,n,p,q,r,u,x,y]}};{rcases e4 with e4|e4;{linarith only[A,B,D,E,G,K,W,a8,a9,b2,c,e0,e1,e4,f,f2,f6,g8,h,j,k4,n,r,u,y]};{rcases V with V|V;{rcases U with U|U;{linarith only[A,B,E,F,I,K,Q,U,V,b3,c,e1,f,f2,f6,h,j,n,p,u]};{rcases d3 with d3|d3;{rcases f5 with f5|f5<;>rcases q with q|q<;>linarith only[A,B,D,F,J,K,L,N,P,S,U,V,W,X,a0,a3,b2,b3,c,c1,d2,d3,e1,f,f2,f5,f6,h,j,k4,p,q,r,u,y]};{rcases c3 with c3|c3;{rcases t with t|t;{rcases e2 with e2|e2<;>linarith only[A,B,D,F,G,K,L,N,Q,S,a0,a7,a8,b2,c,c3,d2,d3,e1,e2,f,f2,f6,h,h1,h2,j,p,r,t,u]};{linarith only[b6,e4,k4,t]}};{linarith only[A,K,N,P,S,U,W,X,a3,c,c1,c3,d2,d4,e1,f,f2,f6,h,k4,u,y]}}}};{linarith only[A,J,K,P,S,V,W,a3,a5,c,c1,d2,e1,e6,e7,f,f2,f6,h,j,k4,u,y]}}};{linarith only[A,B,I,K,N,P,S,W,a1,c,c1,d2,d4,d7,e1,f,f2,f6,h,j,k4,n,x,y]}}};{linarith only[A,D,E,F,G,K,N,P,a0,b2,c,c1,d2,g4,h,j,k4,l9,n,p,r,u,x]}}
             {rcases f0 with f0|f0;{linarith only[A,B,D,E,G,K,L,M,a0,a9,b2,c,f0,f7,g6,g8,h2,j,k5,l9,n,n2,p,r,u]};{rcases m7 with m7|m7;{linarith only[A,D,E,F,I,K,P,a0,a2,a9,c,c1,f0,g4,g5,h,j,l9,m7,n,p,u,x]};{rcases e3 with e3|e3|e3;{linarith only[B,D,E,F,G,J,K,L,N,P,Q,a0,a2,a9,c,e3,h,h2,j,k5,l9,p,x]};{rcases c0 with c0|c0;{rcases t with t|t<;>linarith only[A,B,D,E,G,P,a3,a6,a9,b5,c,c0,c1,c5,d2,d5,e1,e3,f2,f6,h2,j,k5,m7,t,x]};{linarith only[B,G,K,N,P,Q,S,b1,c,c0,c1,d2,d5,e1,f2,f6,h2,h7,j,k5,x]}};{rcases e2 with e2|e2;{rcases t with t|t<;>linarith only[A,B,D,E,F,G,J,K,P,a0,a6,a9,c,c1,c5,d2,e2,e3,h2,j,k5,m7,p,t,x]};{linarith only[B,E,G,I,J,K,P,Q,a3,a9,c,c1,d4,e1,e2,e3,f2,f6,h2,j,l9,n,x]}}}}}
           {rcases c3 with c3|c3;{rcases e3 with e3|e3|e3;{linarith only[A,B,E,F,G,J,P,a2,a5,a6,b5,c,c5,d6,e1,e3,f2,f6,g0,j,p,r,x]};{rcases q with q|q;{linarith only[A,B,G,N,P,S,W,a2,a3,b6,c,d6,d7,e1,f2,f6,h,j,q,r,x,y]};{rcases c0 with c0|c0<;>linarith only[A,B,D,E,F,G,K,L,N,P,S,a0,a2,c,c0,c3,d5,d6,e3,e6,h,j,p,q,r,x]}};{rcases c0 with c0|c0;{rcases t with t|t<;>linarith only[A,D,E,F,G,L,M,N,P,Q,a0,a2,a6,a9,b2,b5,c,c0,c3,c5,d2,d6,e1,e3,f2,f6,f7,g6,j,p,r,t,x]};{linarith only[A,G,J,K,L,M,Q,S,W,X,a5,c,c0,d6,e1,f2,f6,f7,g6,h,m0,p,x,y]}}};{rcases t with t|t<;>linarith only[A,B,E,G,J,K,M,P,Q,a2,a5,a9,c,c3,d2,d4,e1,f2,f6,f7,g4,g6,j,n,p,r,t,u,x]}}
         ·linarith only[F,b7,f7,h,j,k0]
        {rcases c6 with c6|c6;{rcases d1 with d1|d1;{rcases a4 with a4|a4;{rcases a1 with a1|a1;{linarith only[S,W,a1,b3,c8,e5,f1,h,x,y]};{rcases q with q|q;{rcases f with f|f|f;{linarith only[E,I,W,a1,a4,b0,b1,b3,c,e1,e6,f,f2,f6,h,j,n,q,r,u,y]};{rcases U with U|U<;>linarith only[G,I,L,N,S,U,W,a4,b1,b3,c,c8,d1,d5,d6,e1,e5,e6,f,f1,f2,f6,g5,h,j,n,q,u,y]};{linarith only[B,E,I,K,W,a1,a4,a5,b3,b6,c,c6,e1,f,f2,f6,h,j,n,q,y]}};{rcases t with t|t<;>linarith only[B,F,G,J,K,N,W,a1,a9,b3,b8,c,d2,d6,e0,g5,h,j,l8,n,p,q,t,u,y]}}};{linarith only[A,E,F,I,J,K,N,W,X,a2,a4,b3,c,e1,e7,f2,f6,h,n,p,u,x,y]}};{linarith only[E,F,I,J,L,W,a2,a5,b3,c,d1,e1,e6,e7,f2,f6,h,j,n,p,u,y]}};{linarith only[D,I,L,S,W,a2,a3,a5,a8,b0,b3,b6,c,c6,c8,d7,e1,e6,f2,f6,h,j,n,y]}}
      ·rcases j with j|j
       ·rcases C with C|C
        ·linarith only[C,F,b7,j]
        ·rcases P with P|P
         ·rcases b3 with b3|b3
          {rcases V with V|V;{rcases c3 with c3|c3;{rcases q with q|q;{rcases f with f|f|f;{linarith only[Q,V,b3,c3,f,r]};{rcases d1 with d1|d1;{linarith only[A,D,L,X,a8,b3,d1,f,q,r]};{rcases U with U|U;{linarith only[Q,U,V,b3,c3]};{rcases k1 with k1|k1<;>linarith only[B,C,D,J,L,M,S,U,W,X,a3,a5,a8,b3,c,c3,d1,f,h,h9,k1,p,q,r,y]}}};{linarith only[B,C,D,G,K,M,N,S,W,a8,b1,b3,b6,c,d7,f,h,p,q,r,x,y]}};{linarith only[B,D,L,P,V,X,a0,c1,c3,j,q]}};{rcases q with q|q<;>linarith only[A,B,C,D,E,I,J,K,L,M,N,P,S,V,W,X,a0,a3,a5,a6,b6,c,c1,c3,c5,d4,e7,f4,h,j,n,p,q,r,x,y]}};{linarith only[A,C,D,E,J,K,M,N,P,V,a0,a3,b8,c,c1,e6,e7,h,n,p,u,x]}}
          {rcases m9 with m9|m9;{rcases l6 with l6|l6;{rcases a4 with a4|a4;{rcases U with U|U;{rcases a1 with a1|a1;{linarith only[U,a1,g0]};{rcases k2 with k2|k2;{linarith only[B,C,I,K,M,U,a1,a4,b1,b3,c,c8,d7,e6,g5,h,k2,n,p]};{rcases t with t|t;{rcases h0 with h0|h0<;>linarith only[B,C,G,K,L,M,N,S,U,a1,a2,a3,a4,a5,b0,b3,b5,b7,b8,c,c5,d2,d7,f2,g5,h,h0,j,k2,n,n3,n5,p,t,u,y]};{linarith only[C,G,I,J,M,Q,U,a1,a4,a7,a9,b8,c,g5,h,k2,l6,n,p,t,u]}}}};{linarith only[C,G,L,M,N,P,S,U,W,a3,b3,b6,c,d6,e5,f1,h,j,m9,p,x,y]}};{linarith only[A,C,E,I,J,K,M,W,a2,a4,a5,b3,b6,c,e7,h,n,p,u,x,y]}};{linarith only[B,C,G,J,K,M,P,S,W,a2,a3,a9,b3,b6,c,d6,h,h2,l6,n2,p,x,y]}};{linarith only[A,B,C,D,I,M,S,W,a3,a5,a8,b6,c,c8,d7,e7,h,m9,n,p,r,u,y]}}
         {rcases t with t|t;{linarith only[A,B,C,E,G,K,L,M,N,P,Q,a2,a3,c,d2,g4,h,j,n,p,r,t,x]};{rcases c0 with c0|c0<;>linarith only[A,B,C,E,G,J,K,L,M,P,Q,S,X,a2,a3,a9,b9,c,c0,d6,g4,h,j,m0,n,p,r,t,x]}}
       ·rcases b3 with b3|b3
        ·rcases f7 with f7|f7
         ·rcases g2 with g2|g2
          ·linarith only[B,D,F,K,L,S,W,a5,a8,b1,b3,c,d4,d5,f7,g2,g6,h,j,p,r,u,x,y]
          ·rcases t with t|t
           {rcases e3 with e3|e3|e3;{linarith only[B,D,E,G,M,N,Q,a0,a6,b3,b5,c,c5,d2,d6,d7,e3,g0,g2,p,r,t,x]};{linarith only[A,B,D,E,F,G,L,a2,a5,a6,b3,b5,c,c5,d2,e3,f4,j,p,r,t,u,x]};{rcases f with f|f|f;{linarith only[A,E,F,G,K,N,Q,a2,a6,b3,b5,c,c5,d2,e3,f,f4,j,p,r,t,x]};{rcases j2 with j2|j2;{rcases j4 with j4|j4;{rcases P with P|P<;>linarith only[A,B,D,F,G,K,L,P,Q,X,a0,a3,a5,c,c1,d2,d6,e3,f,h,h9,j,j2,j4,p,r,t,u]};{linarith only[A,E,G,K,M,Q,a3,a5,b9,c,c1,d2,e3,f,g2,h,j,j4,p,r,t,u]}};{linarith only[A,D,E,G,L,M,a0,a5,b3,c,d2,d6,f,f1,g2,g4,h,h1,j2,n,p,r,t,u]}};{linarith only[A,B,D,G,K,L,M,N,S,a0,b9,c,d2,d6,f,f7,g6,j,m0,p,r,t,x]}}}
           {rcases e4 with e4|e4;{rcases c0 with c0|c0;{rcases f with f|f|f;{rcases e3 with e3|e3|e3;{linarith only[A,E,G,M,Q,a2,a6,a9,b3,b5,c,c0,c5,d7,e3,f,g0,g2,p,r,t,x]};{rcases d1 with d1|d1;{linarith only[A,D,G,K,M,Q,X,a2,a6,a9,b3,b5,b9,c,c0,c5,d1,e3,f,g2,p,r,t,x]};{rcases P with P|P<;>linarith only[A,B,D,E,F,I,J,K,P,Q,a2,a3,a6,a9,c,c0,c5,d1,d4,d5,e3,f,g4,h,j,n,p,r,t,u,x]}};{linarith only[A,E,G,K,M,Q,a2,a6,a9,b3,b5,b9,c,c0,c5,e3,f,g2,j,p,r,t,x]}};{rcases P with P|P;{rcases q with q|q<;>linarith only[A,B,D,E,G,J,K,L,M,P,S,W,a0,a3,a8,a9,b3,c,c0,c1,d7,e0,f,g2,g4,h,h7,j,n,p,q,r,t,y]};{linarith only[A,B,D,G,J,K,M,P,S,a0,a3,a9,c,c1,d6,f,f7,g6,p,r,t,u]}};{linarith only[A,B,D,G,K,L,M,S,a0,a9,b9,c,c0,d6,f,f7,g0,g6,j,p,r,t,x]}};{linarith only[A,B,G,J,K,L,M,Q,S,a2,a9,b9,c,c0,e4,f7,g6,j,m0,p,x]}};{linarith only[A,B,F,G,J,K,L,Q,S,a6,a9,c,c5,d6,e4,f4,g0,j,p,t,x]}}
         ·linarith only[F,b7,f7,h,j,k0]
        {rcases f with f|f|f;{rcases c6 with c6|c6;{rcases V with V|V;{rcases j6 with j6|j6;{linarith only[E,F,I,V,W,b0,b3,b9,c,f,h,j,j6,n,p,r,u,x,y]};{rcases e8 with e8|e8;{rcases c3 with c3|c3;{rcases n0 with n0|n0;{rcases k3 with k3|k3;{rcases f9 with f9|f9;{rcases C with C|C<;>linarith only[A,C,E,F,I,K,Q,V,X,a6,b3,b5,b7,b8,c,c3,c5,c6,c8,e8,f,f9,h,j,j6,k3,n,p,r]};{linarith only[S,W,c8,e5,f1,f9,h,j6,n0,y]}};{linarith only[B,K,V,W,b1,b3,f,h,j6,k3,r,u,x,y]}};{linarith only[E,F,I,V,b1,b3,b8,c,c3,c8,f,h,j,j6,n,n0,p,r]}};{linarith only[E,F,I,V,W,X,b3,b7,c,c3,e8,f,h,j6,n,p,r,x,y]}};{linarith only[A,D,E,F,I,K,M,V,a2,a3,a8,b0,b3,b5,c,c6,e8,f,g0,n,p,r]}}};{linarith only[A,F,K,S,V,W,X,a2,a5,b3,b6,c,d5,e6,e7,h,p,u,x,y]}};{linarith only[A,B,E,I,N,W,a2,a3,b0,b3,b6,c,c6,d7,f,f4,h,j,n,x,y]}};{rcases c3 with c3|c3;{rcases q with q|q;{rcases e9 with e9|e9;{linarith only[B,F,J,L,N,S,W,b1,c,c3,c8,e5,e9,f,g6,h,j,p,q,u,y]};{rcases U with U|U;{rcases C with C|C;{linarith only[C,F,b7,e9,h,j,k0]};{rcases c2 with c2|c2<;>linarith only[C,E,I,M,U,W,b1,b3,b5,b7,c,c2,e6,f,g5,h,j,n,p,u,y]}};{linarith only[G,L,S,U,W,a5,b3,b6,b9,c,d6,e5,e9,f,f1,h,j,k0,u,y]}}};{rcases l3 with l3|l3<;>linarith only[A,E,F,G,I,J,L,W,a5,b1,b3,c,c3,d6,e0,e5,e6,f,h,j,l3,n,p,q,u,y]}};{linarith only[E,F,G,I,J,W,X,a2,a5,b3,b9,c,c3,f,h,h7,n,p,u,y]}};{linarith only[S,W,b3,c8,f,h,y]}}
    {rcases P with P|P;{rcases c0 with c0|c0;{rcases t with t|t;{linarith only[A,B,D,I,Q,S,X,a3,a5,a7,a8,b9,c,c8,d2,h,h7,n,r,t,u,x,y]};{rcases q with q|q;{rcases c6 with c6|c6;{rcases j7 with j7|j7;{linarith only[B,F,J,K,S,X,a7,a9,b1,b7,c,c0,e0,h,h7,j7,p,q,t,x,y]};{rcases f5 with f5|f5;{linarith only[A,B,D,F,K,M,S,a3,a7,a8,a9,c,c0,c6,d4,f5,h,j7,p,q,r,t,x,y]};{rcases a1 with a1|a1;{linarith only[F,G,M,S,a1,a7,a9,c,c0,d6,e0,e5,f1,f5,g0,h,j7,p,q,t,x,y]};{rcases C with C|C<;>linarith only[C,F,G,I,J,M,a1,a7,a9,c,c6,d6,e0,f5,g5,h,j7,n,p,q,t,u,y]}}}};{linarith only[B,G,J,K,P,Q,S,X,a3,a9,b9,c,c0,c6,d7,e0,h,t,x]}};{linarith only[A,B,D,F,G,P,Q,S,X,a0,a7,a9,c,c0,e0,h,p,q,t,u,x,y]}}};{linarith only[B,D,G,J,K,P,S,X,a0,a5,a7,b1,c,c0,c1,f4,h,h7,x,y]}};{linarith only[A,B,G,J,K,P,Q,S,X,a2,a5,a7,b9,c,d6,d7,h,r,x,y]}}
 ·rcases y with y|y
  ·rcases S with S|S
   {rcases P with P|P;{rcases f9 with f9|f9;{rcases c6 with c6|c6;{rcases f3 with f3|f3;{linarith only[A,D,a0,a7,b6,e7,f3,r]};{rcases q with q|q;{rcases k1 with k1|k1;{rcases e8 with e8|e8;{rcases a4 with a4|a4;{rcases d9 with d9|d9;{rcases j2 with j2|j2;{linarith only[A,D,E,S,a0,a8,b5,c6,d9,j2,k1,r]};{rcases a1 with a1|a1;{linarith only[A,a1,a3,d9,e5,g0,r]};{rcases C with C|C;{rcases j with j|j<;>linarith only[A,C,E,F,S,b7,d9,e5,e7,j]};{rcases f with f|f|f<;>linarith only[A,C,E,I,M,S,a1,a4,b0,b5,c,c6,d6,d9,e0,e5,e6,f,j2,j9,n,p,q,r,u]}}}};{linarith only[A,F,N,S,W,X,b1,b6,b8,c,c6,d9,e0,e5,h,h7,n,p,q,x,y]}};{linarith only[A,E,I,N,S,X,a2,a4,b7,c,e7,e8,f3,f4,h2,k1,n,q,u,x]}};{linarith only[A,D,E,G,L,M,N,S,a2,a8,b0,b1,b5,b6,b9,c,c6,e8,g0,k1,q]}};{linarith only[A,B,E,S,W,X,a5,b1,b5,b6,c,c6,e7,f4,h7,k1,q,x,y]}};{linarith only[A,B,D,E,F,G,P,S,W,X,a0,a2,a5,c,d5,d6,f9,h,p,q,x,y]}}};{linarith only[A,B,G,J,N,P,Q,S,X,a3,b8,c,c6,e0,f1,f4,h,n,r,x]}};{linarith only[A,G,N,W,X,b8,b9,c,c8,d5,d6,e0,e5,e7,f9,h,n,u,x,y]}};{linarith only[A,B,D,E,G,J,P,S,X,a0,a2,a5,b9,c,d6,f1,g0,r,x]}}
   ·rcases d0 with d0|d0
    ·rcases c4 with c4|c4
     ·linarith only[A,D,W,a0,c4,e7,r,y]
     ·rcases j with j|j
      ·rcases P with P|P
       {rcases c6 with c6|c6;{rcases c0 with c0|c0;{rcases V with V|V;{rcases q with q|q;{rcases b4 with b4|b4;{linarith only[A,D,W,a8,b4,e7,q,r]};{rcases d9 with d9|d9;{rcases b3 with b3|b3;{rcases d1 with d1|d1<;>linarith only[A,B,D,F,I,J,S,W,X,a3,a5,a6,a8,b3,b4,c,c4,d1,d4,d9,h,h9,n,p,q,r,u,y]};{rcases c9 with c9|c9;{linarith only[A,B,D,F,I,N,W,a8,b0,b1,b6,c,c8,c9,d0,h,j,n,p,r,u,x,y]};{rcases a4 with a4|a4;{rcases h5 with h5|h5;{rcases C with C|C<;>linarith only[A,C,F,I,M,V,a4,b0,b3,b5,b7,c,c6,c8,c9,d9,e5,g5,h5,j,n,p,r]};{linarith only[A,D,W,a8,d0,h5,q]}};{linarith only[E,F,I,J,V,W,X,a2,a4,a5,b3,c,c9,f4,h,n,p,u,x,y]}}}};{linarith only[A,B,F,L,N,S,W,b1,c,c0,c8,d0,d9,h,h7,j,p,q,x,y]}}};{linarith only[A,B,D,F,L,P,S,V,a0,a3,a5,c,c0,c1,c4,d4,h,j,p,q,x]}};{linarith only[A,D,F,N,P,Q,S,V,W,X,a0,a3,c,c0,c4,e6,e7,h,p,x,y]}};{linarith only[A,B,F,G,J,N,P,Q,S,b1,c,c0,c1,c4,h,h7,j,p,x]}};{linarith only[A,B,G,J,P,Q,S,X,a3,a5,b9,c,c1,c6,c8,d7,h,r,x]}}
       {rcases c5 with c5|c5;{linarith only[A,B,P,a2,a7,b1,c5,d0,d5,m0,r,x]};{rcases V with V|V;{rcases e2 with e2|e2;{linarith only[A,B,J,P,a2,a7,b1,e2,g0,m0,r]};{rcases q with q|q;{linarith only[A,B,P,W,a2,d0,f1,q,r]};{rcases a1 with a1|a1;{linarith only[B,D,F,G,N,S,W,X,a0,a1,a2,b1,c,c1,c4,e2,h,h2,p,q,r,x,y]};{rcases c3 with c3|c3;{linarith only[B,D,L,V,X,a0,c3,d6,j,q,r]};{rcases m6 with m6|m6;{rcases n1 with n1|n1;{linarith only[A,B,G,L,M,Q,a2,a3,a5,c,c3,c4,d2,g4,h,m6,n,n1,p,q,r,u,x]};{rcases e4 with e4|e4;{linarith only[A,B,D,F,G,J,S,X,a0,a2,a3,a9,b7,c,c3,c4,e4,h,m6,p,q,r,x]};{rcases C with C|C<;>linarith only[A,B,C,D,F,J,M,S,V,X,a0,a1,a2,a9,b7,c,c1,c4,d4,e4,h,j,n1,p,r]}}};{linarith only[B,D,G,L,M,V,X,a0,d4,j9,m6,q,r]}}}}}};{rcases a1 with a1|a1;{linarith only[L,V,X,a1,a2,b1,e6,x]};{rcases j3 with j3|j3;{rcases t with t|t<;>linarith only[A,B,J,N,P,Q,S,V,W,X,a2,a3,a9,b9,c,c1,c4,d0,d2,d4,e6,g4,h,h2,j3,n,r,t,x,y]};{linarith only[A,F,J,P,Q,S,V,X,a1,a2,a5,a6,a7,b1,c,c4,c5,e7,h,j3,p,r]}}}}}
      ·rcases d8 with d8|d8
       {rcases c6 with c6|c6;{rcases C with C|C;{linarith only[C,F,b7,c4,h,j]};{rcases b4 with b4|b4;{linarith only[A,D,W,a0,b4,e7,r]};{rcases c9 with c9|c9;{linarith only[A,D,W,a8,c9,d0,e7,r]};{rcases m2 with m2|m2;{rcases a1 with a1|a1;{linarith only[A,a1,a3,d8,e5,g0,r]};{rcases q with q|q;{rcases j4 with j4|j4;{linarith only[A,C,E,I,M,W,a1,b5,c,c6,d0,e5,e6,f1,g4,j4,m2,n,p,q,u]};{rcases c3 with c3|c3;{rcases h5 with h5|h5<;>linarith only[A,D,Q,W,a8,b0,c3,c4,c9,d0,e6,h,h5,j,j4,q,r]};{linarith only[A,B,C,E,I,J,M,N,W,a3,c,c3,c4,d4,d8,h,n,p,q,r,x,y]}}};{rcases t with t|t<;>linarith only[A,C,D,E,G,J,L,M,Q,a0,a2,a3,a5,a9,c,c4,d2,d8,g4,h,j,j9,n,p,q,r,t,x]}}};{rcases a4 with a4|a4;{linarith only[C,D,L,M,a2,a3,a4,a8,b0,d7,d8,h9,m2]};{rcases V with V|V<;>linarith only[A,B,C,E,I,J,L,M,N,Q,S,V,a2,a3,a4,a6,b0,b4,c,c4,d8,e6,e7,h,h9,m2,n,p,r]}}}}}};{linarith only[A,B,G,N,Q,S,a2,a3,c,c6,c8,d5,d6,d8,f4,h,h9,j,r]}}
       ·rcases c6 with c6|c6
        ·rcases m1 with m1|m1
         ·rcases j5 with j5|j5
          ·rcases g1 with g1|g1
           ·rcases b4 with b4|b4
            ·linarith only[A,D,W,a0,b4,e7,r]
            ·rcases h0 with h0|h0
             ·linarith only[b4,b7,c4,h,h0,j,n3]
             ·rcases V with V|V
              {rcases e2 with e2|e2;{rcases l0 with l0|l0;{rcases a4 with a4|a4;{rcases c7 with c7|c7;{rcases U with U|U<;>linarith only[A,E,G,I,J,L,M,N,U,V,a4,a6,b1,b5,b8,c,c6,c7,c8,d6,e1,e5,g0,g5,h0,j,l0,n,u]};{linarith only[B,D,L,a4,a8,b0,c7,g1]}};{linarith only[A,D,E,I,M,V,a2,a4,a5,a6,a8,b4,b5,b6,c,c6,d8,e1,g0,h0,l0,n,x]}};{rcases f with f|f|f;{rcases d9 with d9|d9;{rcases e3 with e3|e3|e3;{linarith only[e3,l0]};{rcases d1 with d1|d1<;>linarith only[A,B,D,E,I,J,M,N,Q,V,a3,a7,c,d1,d9,e1,e2,e3,f,h,h0,l0,n,r,u,y]};{linarith only[A,E,I,M,Q,V,a3,a6,b4,b5,c,c6,d9,e1,e3,f,h0,l0,n,r]}};{linarith only[A,B,I,J,M,N,Q,V,a7,b1,c,c4,d9,e1,e2,f,h,h0,l0,n,r,x,y]}};{rcases U with U|U<;>linarith only[A,B,D,E,I,J,M,Q,U,V,a7,a8,b1,c,c4,e1,e2,f,h,h0,l0,n,r,u,y]};{linarith only[A,B,J,L,M,Q,S,a5,a7,b1,c,c4,d4,e1,e2,f,h,h0,j,l0,x,y]}}};{rcases a1 with a1|a1;{rcases g7 with g7|g7<;>linarith only[A,B,D,L,X,a1,a2,a8,b1,d8,e2,g7,h2,x]};{rcases j3 with j3|j3;{rcases q with q|q;{linarith only[A,B,M,N,S,W,a1,c,d0,e1,h,h0,h1,h2,h7,j3,q,u,y]};{rcases t with t|t<;>linarith only[A,B,G,L,M,N,Q,S,W,a2,a3,a9,c,c1,c4,d2,e1,g1,g4,h,h0,h2,j3,m1,n,q,r,t,x,y]}};{linarith only[A,D,F,J,Q,S,V,X,a0,a1,a2,a5,a7,b1,c,c4,e2,h,h7,j3,p,r]}}}}
              {rcases q with q|q;{linarith only[N,S,V,W,X,a2,a3,b1,b6,c,c4,e6,e7,f4,h,h1,q,r,x,y]};{rcases j3 with j3|j3;{rcases t with t|t<;>linarith only[A,B,E,F,J,M,N,Q,V,W,X,a2,a3,a9,b0,c,c4,d0,d2,e1,e6,g4,h,h0,h2,j3,m1,n,p,q,r,t,x,y]};{linarith only[F,Q,S,V,X,a2,a5,a6,a7,b1,b4,c,c4,d5,e6,h,j3,p,q,x]}}}
           ·rcases P with P|P<;>linarith only[A,B,D,E,F,I,J,L,N,P,W,a0,a2,b0,c,c1,c4,e7,g1,h,j,j5,m1,n,p,u,x,y]
          ·linarith only[A,L,W,a2,c4,e5,e7,h,j,j5,y]
         ·linarith only[A,B,F,J,Q,S,X,a2,a3,a5,c,c1,c4,d4,h,j,m1,p,r,x]
        ·linarith only[A,B,G,J,N,Q,S,X,a3,b9,c,c1,c6,d7,d8,h,x]
    ·linarith only[A,B,G,N,S,X,a2,a3,a6,b6,b9,c,c1,d0,d5,d6,h,r,x,y]
  {rcases V with V|V;{rcases d0 with d0|d0;{rcases c6 with c6|c6;{rcases h4 with h4|h4;{rcases f3 with f3|f3;{linarith only[A,D,a0,a7,b6,e7,f3,r]};{rcases q with q|q;{rcases l3 with l3|l3;{linarith only[A,D,W,a8,d0,d4,e0,l3,q,r]};{rcases f5 with f5|f5;{rcases d1 with d1|d1<;>linarith only[A,B,D,E,F,I,J,Q,X,a3,a5,a7,a8,b6,c,d1,f3,f5,h,h2,h4,h9,l3,n,p,q,r,u,y]};{rcases a1 with a1|a1;{linarith only[A,a1,b6,d6,e5,f5,g0,h4,q,x]};{rcases h5 with h5|h5;{rcases C with C|C;{rcases j with j|j<;>linarith only[C,F,b7,f3,h,j,y]};{linarith only[C,E,I,J,M,V,a1,a7,b0,b8,c,c6,e6,f5,h5,j9,n,p,q,r,u,y]}};{linarith only[A,D,W,a8,d0,h5,q]}}}}};{linarith only[A,D,F,G,J,N,Q,X,a0,a7,b1,b8,c,c1,c6,g0,h,n,p,q,r,x,y]}}};{linarith only[A,B,D,I,X,a0,a5,a7,a8,b1,b8,b9,c,c6,c8,e0,h,h4,n,r,x,y]}};{linarith only[A,B,D,G,J,N,X,a0,a3,b8,c,c1,c6,d6,d7,f4,h,n,r,x]}};{linarith only[A,B,G,J,N,X,a2,a3,a6,a7,b6,b8,b9,c,c1,d0,d6,h,n,r,x,y]}};{linarith only[A,B,J,N,Q,V,X,a2,a3,a7,b1,b8,c,e6,e7,f4,h,n,r,x,y]}}
