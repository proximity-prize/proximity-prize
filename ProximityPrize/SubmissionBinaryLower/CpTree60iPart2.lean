import ProximityPrize.SubmissionBinaryLower.CpTree60iPart1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 114950000 in
theorem case_i3 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rE rF:ℤ}
 (c:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w≤ -1)
 (e1:0≤ i)
 (h:0≤ b)
 (K:0≤ -i+e)
 (b7:0≤ 1-e)
 (P:0≤ H)
 (S:0≤ 1-i-H)
 (e2:0≤ -H+e)
 (g4:0≤ a)
 (a3:0≤ a-z)
 (b8:0≤ z)
 (a6:0≤ 1-z)
 (f9:0≤ m)
 (a7:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (c3:0≤ k+2*i)
 (e5:0≤ -2*d+o)
 (E:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (u:0≤ g)
 (e0:0≤ s)
 (C:0≤ yy)
 (c6:0≤ yy)
 (M:0≤ -g∨0≤ -yy)
 (x:0≤ -l+2*s-o)
 (j3:0≤ -s∨0≤ l-2*s+o)
 (l1:0≤ 1+2*o+i)
 (g0:0≤ 1+2*d+i)
 (f7:0≤ -d+o-z+i)
 (B:0≤ k+3*i+T)
 (e3:0≤ 1+4*R-e+π₀)
 (Q:0≤ 1+4*T+π₀)
 (F:0≤ a+3*i+2*m-π₀)
 (c7:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c1:0≤ -2*l+4*i+3*m)
 (l2:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (e4:0≤ 2*a+2*i+4*R+m)
 (X:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (b2:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (a9:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (f2:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (N:0≤ a+d-o+R+g)
 (b9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (g1:0≤ -k+2*a+4*R-4*H+2*xr)
 (q:0≤ k-2*a-4*R+4*H-2*xr)
 (d3:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o-2*R+T+2*g-uu)
 (I:0≤ a-o-yy+R-g+zz)
 (b4:0≤ -a+o+yy-R+g-zz)
 (G:0≤ xr-yr∨0≤ xr)
 (c0:0≤ -xr+yr∨0≤ yr)
 (c8:0≤ -xr∨0≤ -yr)
 (e6:0≤ uu-zz∨0≤ -yr+uu)
 (t:0≤ yr-uu∨0≤ yr-zz)
 (h0:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (a0:0≤ 2*yy+2*R-2*T-2*g)
 (f8:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (J:0≤ 2+yy+v-g)
 (c9:0≤ 2+2*w)
 (d5:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (j2:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (e9:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (r:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (h5:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (b1:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (W:0≤ 2-rA)
 (b5:0≤ yy+v-g+rA)
 (m0:0≤ 2-rB)
 (l9:0≤ 2*w+rB)
 (k7:0≤ rE)
 (a4:0≤ 2-rE)
 (n:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (j4:0≤ rF)
 (g6:0≤ 2-rF)
 (d6:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rA)
 (a5:0≤ 2+yy+v-g)
 (k1:0≤ 1+w)
 (a2:0≤ -zz∨0≤ -2+zz)
 (d4:0≤ -uu∨0≤ -2+uu)
 (b3:0≤ -yr∨0≤ -2+yr)
 (e7:0≤ -4-4*T∨0≤ 4*T)
 (h2:0≤ -4-4*R∨0≤ 4*R)
 (c4:0≤ -k∨0≤ -2+k)
 (g3:0≤ -xr∨0≤ -2+xr)
 (c2:0≤ -k+2*a)
 (f3:0≤ -l+o∨0≤ -2+l-o)
 (e8:0≤ yy-g∨0≤ -2-yy+g)
 (j5:0≤ -l∨0≤ -1+l)
 (d7:0≤ -1-d∨0≤ d)
 (h8:0≤ -1-o∨0≤ o)
 (d9:0≤ -g∨0≤ -1+g)
 (b0:0≤ -2-uu∨0≤ uu)
 (a8:0≤ -2-zz∨0≤ zz)
 (l5:0≤ -4-k+2*z∨0≤ k-2*z)
 (g2:0≤ -z∨0≤ -1+z)
 (k8:0≤ -v∨0≤ -1+v)
 (g7:0≤ -m∨0≤ -1+m)
 (b6:0≤ -k+2*z∨0≤ -4+k-2*z)
 (j6:0≤ -o∨0≤ -1+o)
 (j9:0≤ -yy∨0≤ -1+yy)
 (p:0≤ -R+T∨0≤ -4+R-T)
 (h9:0≤ -4-6*R+2*T∨0≤ 6*R-2*T)
 (h1:0≤ -4-k+2*a∨0≤ k-2*a)
 (V:0≤ -k-2*z∨0≤ -4+k+2*z)
 (f4:0≤ -R-3*T∨0≤ -4+R+3*T)
 (f0:0≤ -2-xr∨0≤ xr)
 (g8:0≤ -4*R∨0≤ -4+4*R)
 (h6:0≤ -R∨0≤ -1+R)
 (A:0≤ -4-xr+rE∨0≤ xr-rE)
 (d8:0≤ -4-yr+rF∨0≤ yr-rF)
 (l6:0≤ -4+3*R+5*T∨0≤ -3*R-5*T)
 (l7:0≤ -3*R-T∨0≤ -4+3*R+T)
 (d0:0≤ -d∨0≤ -1+d)
 (j0:0≤ -1-l∨0≤ l)
 (g9:0≤ -6*R+2*T∨0≤ -4+6*R-2*T)
 (j7:0≤ -4-R-3*T∨0≤ R+3*T)
 (d2:0≤ -rA∨0≤ -2+rA)
 (g5:0≤ -2-k∨0≤ k)
 (c5:0≤ -4-k-2*z∨0≤ k+2*z)
 (D:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (a1:0≤ -i∨0≤ -1+i)
 (k0:0≤ -H∨0≤ -1+H)
 (k9:0≤ -e∨0≤ -1+e)
 (h3:0≤ -1-w∨0≤ w)
 (l8:0≤ -4+5*R+7*T∨0≤ -5*R-7*T)
 (l0:0≤ -4-2*R+2*T-xr+rE∨0≤ 2*R-2*T+xr-rE)
 (j8:0≤ -4+2*R-2*T-yr+rF∨0≤ -2*R+2*T+yr-rF)
 (h7:0≤ xr-yr-rE+rF∨0≤ -4-xr+yr+rE-rF)
 (f6:0≤ -4+yy-g-2*zz+rA∨0≤ -yy+g+2*zz-rA)
 (k2:0≤ -R+T-2*zz∨0≤ -4+R-T+2*zz)
 (k6:0≤ -4-R+T-xr+rE∨0≤ R-T+xr-rE)
 (f1:0≤ -2-yr∨0≤ yr)
 (k3:0≤ -rE∨0≤ -2+rE)
 (h4:0≤ -4-R+T∨0≤ R-T)
 (j1:0≤ -4-xr-uu+rB∨0≤ xr+uu-rB)
 (k5:0≤ -4+yy-g-6*zz+rA∨0≤ -yy+g+6*zz-rA)
 (f5:0≤ -4+yy-g-8*zz+rA∨0≤ -yy+g+8*zz-rA)
 (l3:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (l4:0≤ -4-xr+4*yr+rE-4*rF∨0≤ xr-4*yr-rE+4*rF)
 (k4:0≤ yy-g-8*zz+rA∨0≤ -4-yy+g+8*zz-rA):False:=by
 rcases n with n|n
 ·rcases G with G|G
  ·rcases b2 with b2|b2
   ·rcases t with t|t
    ·rcases c5 with c5|c5
     ·linarith only[K,b7,b8,c3,c5]
     ·rcases X with X|X
      ·rcases e6 with e6|e6
       ·rcases a2 with a2|a2
        ·rcases p with p|p
         ·rcases b6 with b6|b6
          ·rcases h7 with h7|h7
           ·rcases e7 with e7|e7
            {rcases d9 with d9|d9;{rcases d8 with d8|d8;{linarith only[B,E,G,I,J,S,U,a4,a6,b1,c,c6,d8,e6,e7,g6,h,j,n,p,q,t,u]};{rcases b3 with b3|b3;{rcases a8 with a8|a8;{linarith only[B,C,E,G,I,J,S,U,a6,a8,c,d8,e7,h,h7,j,j4,n,p,q,r,u]};{rcases c7 with c7|c7;{rcases j3 with j3|j3;{linarith only[a8,b3,d1,d3,d9,e6,e7,j3,x]};{rcases h4 with h4|h4;{linarith only[E,F,G,J,K,L,S,U,X,a0,a4,a6,c,e3,e7,h4,j,j3,n,q,t,u,y]};{rcases D with D|D<;>linarith only[B,C,D,I,L,N,W,a6,a8,b4,b5,c,c3,c7,d1,d8,d9,e6,e7,h4,h7,j,j3,n,p,q,t]}}};{rcases j9 with j9|j9;{rcases h1 with h1|h1;{rcases D with D|D<;>linarith only[D,N,W,X,a6,a8,b4,b5,c,c3,c6,c7,d5,d8,d9,e6,h,h1,h7,j,j9,n,p,q,t,u,y]};{linarith only[I,N,X,a2,a5,b6,c,c6,c7,d8,d9,e4,e7,h,h1,h7,j,n,p,q,r,x]}};{linarith only[E,F,I,J,K,S,U,X,a2,a6,c,d1,d8,e3,e6,e7,h,h5,h7,j,j9,k7,n,q,t,y]}}}};{linarith only[B,C,F,G,I,K,N,S,X,a0,a2,a5,b3,c,c9,d9,e0,e3,e4,h,j,q,r]}}};{linarith only[B,E,G,I,J,L,S,U,a0,a2,a4,a6,c,d9,e7,h,j,n,p,q,r,t]}}
            {rcases b0 with b0|b0;{rcases f with f|f|f<;>linarith only[C,E,G,I,J,K,L,S,U,a4,a5,b0,c,c3,c6,e0,e2,e6,e7,f,h,j,n,p,q,r,t,u,x]};{rcases d9 with d9|d9;{rcases A with A|A;{linarith only[A,G,a4,b0,t]};{rcases h4 with h4|h4;{linarith only[A,E,F,I,K,U,a0,a2,a5,a7,b0,c,c3,e3,h,h4,j,n,q,r,t,u,x,y]};{rcases f with f|f|f;{linarith only[A,G,K,N,b0,b6,c,c5,d1,d3,d9,e2,e7,e9,f,h,h4,n,q,r,x]};{rcases a1 with a1|a1<;>linarith only[A,G,I,J,L,S,a0,a1,a2,a3,b0,b6,c,c5,e4,e7,f,h,h4,j,n,q,r,t,u,x,y]};{linarith only[d9,f]}}}};{linarith only[G,I,J,S,U,a0,a2,a4,b0,c,c3,d9,e0,e7,g0,h,j,n,p,q,r,t]}}}
           ·linarith only[G,a4,h7,j4]
          ·linarith only[E,I,N,P,X,a2,a4,a5,b1,b6,b8,c,c1,c2,c6,e1,e6,h,j,n,p,t]
         ·linarith only[C,E,F,G,I,Q,S,U,a3,a4,a5,b2,b7,c,d1,e6,g0,h,j,n,p,q,r,t,y]
        ·linarith only[B,E,F,G,J,L,N,Q,S,a2,a3,b1,b4,c,c9,e4,e6,h,j,q,r,t,y]
       ·rcases f3 with f3|f3
        ·rcases d6 with d6|d6
         ·rcases d7 with d7|d7
          ·linarith only[C,E,G,S,a0,a3,a5,a7,c,c5,d1,d3,d6,d7,e6,f3,f9,g0,g6,h,q,r]
          {rcases g5 with g5|g5;{linarith only[G,S,c3,d3,f3,g5,q,u]};{rcases f with f|f|f;{rcases f4 with f4|f4;{rcases b6 with b6|b6;{rcases c4 with c4|c4;{rcases A with A|A<;>linarith only[A,B,G,K,L,U,a4,b6,c,c4,d3,d7,e2,e4,e9,f,f4,h,n,q,r,t,u,x,y]};{rcases p with p|p;{rcases g3 with g3|g3<;>linarith only[B,C,E,F,J,L,N,P,Q,X,a0,a4,b6,c,c4,c9,e2,e3,f,f3,g1,g3,h,j,n,p,q,r,t,u,x]};{linarith only[B,E,F,K,L,Q,b6,c,c4,d6,f,g6,h,j,p,q,r,t,u,x,y]}}};{linarith only[C,E,F,J,L,N,P,Q,X,a4,b1,b6,b8,c,c1,c2,e1,h,j,n,t,u]}};{linarith only[E,G,K,L,a4,b1,b8,c,c2,d7,e2,f,f4,h,j,n,q,r,t,u,x]}};{rcases f4 with f4|f4;{rcases V with V|V;{rcases g7 with g7|g7;{rcases a1 with a1|a1;{rcases f0 with f0|f0;{linarith only[B,C,G,J,L,U,V,a1,a4,b8,c,f,f0,f4,h,j,n,q,r,t,u]};{rcases l0 with l0|l0;{linarith only[G,L,U,V,a0,a4,a5,b1,c,c3,f,f0,f4,g5,h,j,k1,l0,q,t,u]};{rcases c8 with c8|c8<;>linarith only[B,G,L,N,V,a1,b8,c,c8,f,f4,h,j,l0,n,q,r,t,x]}}};{linarith only[C,F,G,L,N,Q,V,a1,a4,a5,b1,c,f,f3,g4,g5,g7,h,j,n,q,t,u]}};{rcases D with D|D<;>linarith only[C,D,F,G,L,N,Q,V,W,X,a4,b2,b5,b7,c,d6,f,f3,g5,g6,g7,h,j,j2,n,q,t,u,y]}};{linarith only[C,F,G,L,P,Q,V,X,a4,a5,a6,c,c9,f,h,j,n,q,r,t,u,x,y]}};{linarith only[C,L,a5,a7,c,c2,c5,d6,f,f3,f4,f9,g5,g6,h,j,q,r,t,u,x]}};{linarith only[B,C,F,G,J,L,Q,S,a3,b1,c,c9,d6,d7,f,g6,h,j,q,r,t,y]}}}
         ·rcases g5 with g5|g5
          ·linarith only[G,S,c3,d3,f3,g5,q,u]
          ·rcases d7 with d7|d7
           ·linarith only[E,G,J,a0,a3,a4,a7,b1,c,c2,c6,d1,d3,d7,e6,f3,f9,g0,g5,h,n,q]
           ·rcases h7 with h7|h7
            ·rcases f with f|f|f
             {rcases b6 with b6|b6;{rcases p with p|p;{rcases A with A|A;{linarith only[A,B,E,G,J,K,L,U,a4,c,c6,e2,f,h,j,n,p,q,r,t,u,x]};{rcases g2 with g2|g2;{linarith only[A,G,K,U,b1,b6,c,d1,d3,d7,e2,e4,e6,f,g2,h,n,q,r,u,x,y]};{rcases l2 with l2|l2<;>linarith only[A,B,C,E,F,G,J,K,L,X,a0,a5,c,e2,e3,f,g2,h,j,l2,n,p,q,r,t,u,x,y]}}};{linarith only[B,E,F,G,K,Q,a4,b1,b2,b6,c,d1,d3,d7,e2,e6,f,h,n,p,q,r,x]}};{linarith only[C,E,F,I,L,P,Q,W,X,a5,b1,b6,b8,c,c2,d6,e1,f3,h,j,t,u]}}
             {rcases j7 with j7|j7;{rcases b3 with b3|b3;{rcases j3 with j3|j3;{linarith only[B,C,G,J,U,b3,c,c9,d1,d3,e6,f,f7,g5,j3,j7,q,x]};{rcases A with A|A;{rcases p with p|p;{linarith only[A,B,C,G,J,L,U,a4,c,f,g5,h,j,j7,n,p,q,r,t,u,x]};{rcases a1 with a1|a1<;>linarith only[B,F,G,J,L,P,Q,X,a1,a4,a6,b2,b7,c,c6,f,f3,g5,h,j,j3,j7,n,p,q,r,t,u,x,y]}};{rcases p with p|p;{rcases d0 with d0|d0<;>linarith only[A,B,F,J,L,Q,U,X,a5,b3,c,c6,d0,d1,d3,e5,e6,f,f3,g5,h,j,j7,n,p,q,r,t,u,x]};{linarith only[A,C,F,J,L,Q,S,X,b2,b7,c,c2,f,h,j,k7,n,p,q,r,t,u,x,y]}}}};{linarith only[B,C,F,G,K,N,P,a0,a5,a6,b3,c,c9,d1,e3,e5,e6,f,h,j,q,r,y]}};{rcases a8 with a8|a8;{rcases a1 with a1|a1<;>linarith only[B,C,F,G,I,L,P,Q,U,a1,a3,a4,a5,a8,b2,b7,b8,c,f,f3,g5,g6,h,h7,j,j7,n,q,r,t,u,x]};{rcases j5 with j5|j5;{rcases e7 with e7|e7;{linarith only[F,G,J,L,Q,S,a3,a4,a8,b2,b4,b7,c,c2,e7,f,h,j,j7,n,q,r,t,u,y]};{rcases a1 with a1|a1;{rcases D with D|D<;>linarith only[C,D,G,I,W,a1,b5,b8,c,c2,c5,d6,e0,e7,e9,f,f3,h,j5,q,r,u,x]};{linarith only[C,G,I,L,W,a1,a3,a5,c,c2,d6,e7,f,g5,h,j,j5,q,r,t,u]}}};{linarith only[F,J,L,Q,X,a3,a8,b2,b4,b7,c,f,f3,g5,g6,h,h5,h7,j,j5,j7,n,q,t,u]}}}}
             ·linarith only[B,C,F,G,I,J,L,Q,S,W,a3,c,c2,d6,d7,f,h,j,q,r,t,y]
            ·linarith only[G,a4,h7,j4]
        {rcases f with f|f|f;{linarith only[E,F,K,L,Q,U,X,b2,c1,f,f3,j,t]};{rcases d0 with d0|d0;{rcases p with p|p;{rcases l4 with l4|l4;{linarith only[G,K,X,a4,b7,d0,e4,f,f3,j,j4,l4]};{rcases d8 with d8|d8;{linarith only[K,L,U,b7,d8,f,f3,g6,j,p,t,u]};{rcases f6 with f6|f6<;>linarith only[C,I,K,L,N,U,W,a3,a6,b4,b5,b7,c,c1,d0,d5,d8,f,f3,f6,f7,h,j,j4,l4,n,p,q,t,u,y]}}};{rcases a9 with a9|a9|a9;{linarith only[a7,a9,f,f3,f9,x]};{linarith only[C,F,G,Q,S,U,X,a4,a5,a6,a7,a9,c,d3,f,f3,n,p,q,x]};{rcases D with D|D<;>linarith only[B,C,D,G,W,X,a3,a4,a9,b5,c,c1,c5,d0,f,n,p,q,u,y]}}};{linarith only[B,C,F,K,L,P,Q,X,a4,a5,a6,b7,c,d0,e3,e5,f3,h,h5,j,n,t,u]}};{rcases p with p|p;{linarith only[E,G,J,L,S,U,X,a0,a6,b1,c,e4,f,f3,h,j,k1,p,q,t,y]};{rcases k0 with k0|k0<;>linarith only[C,E,F,G,L,Q,S,U,X,a3,a4,a5,b2,b7,c,f,f3,g0,h,j,k0,n,p,q,r,t]}}}
      ·rcases b3 with b3|b3
       ·rcases a8 with a8|a8
        ·linarith only[B,C,E,F,G,I,K,U,X,a0,a4,a5,a8,c,c1,e1,e3,f9,h,n,q,r,x]
        ·rcases f0 with f0|f0
         ·linarith only[B,E,F,G,L,Q,X,a4,a5,a6,a8,b1,b4,c,c1,f0,f9,h,j,n,q,r,t,u]
         ·rcases p with p|p
          ·rcases b6 with b6|b6
           ·rcases c4 with c4|c4
            {rcases g7 with g7|g7;{rcases g3 with g3|g3;{rcases b0 with b0|b0;{linarith only[B,E,L,U,X,a5,a6,a8,b0,b1,b4,c,c1,c4,c9,f0,f9,h,p,q,u]};{rcases h2 with h2|h2;{rcases g2 with g2|g2;{linarith only[E,F,J,K,P,X,a4,a8,b0,b1,b4,c,c5,d1,e3,g1,g2,g3,g7,h,h2,j,n,t,u]};{rcases f with f|f|f;{linarith only[F,K,c4,e2,e3,f,f0,g7,h2,q]};{rcases j5 with j5|j5;{linarith only[B,J,X,a8,b3,b4,c,c3,d3,f,f0,f7,g2,h,h2,j5,k1,q,r,u,y]};{rcases A with A|A;{linarith only[A,a4,f0]};{rcases f6 with f6|f6<;>linarith only[A,B,F,I,J,K,N,S,W,X,a3,a6,a8,b0,b4,b5,c,c1,d5,e3,e5,f,f0,f6,g7,h,h2,h5,j,j5,n,q,t,u,y]}}};{linarith only[E,J,L,S,U,X,a0,a3,b1,c,c9,f,f0,g2,g7,h,h2,j,p,q,t]}}};{rcases A with A|A;{linarith only[A,a4,f0]};{rcases f with f|f|f<;>linarith only[A,J,K,L,N,S,U,X,a0,b1,b3,b6,c,c3,c4,c5,e0,e2,f,f0,f9,g0,h,h2,j,n,p,q,r,t,x]}}}};{linarith only[F,N,S,X,b1,b6,c,c1,c4,c9,e0,e2,e3,e4,g3,g7,h,p,q,r]}};{rcases f with f|f|f;{linarith only[K,c4,f,g7,y]};{rcases D with D|D<;>linarith only[C,D,J,L,N,P,U,W,a4,a6,a7,b3,b5,c,c1,c9,d5,f,f7,g7,h,j,n,p,t,u,y]};{linarith only[E,J,L,U,X,a0,a6,b1,b3,c,c9,f,f0,g7,h,j,p,q,r,t,y]}}}
            {rcases f with f|f|f;{rcases A with A|A<;>linarith only[A,B,E,K,L,P,X,a4,b6,c,c4,f,f0,h,j,k1,n,q,r,t,u,x,y]};{linarith only[C,J,L,P,U,X,a4,b3,b6,c,c4,f,h,j,n,p,r,t,u,x,y]};{linarith only[E,J,L,P,U,X,a0,b3,c,c4,e1,f,h,j,k1,p,r,t,x,y]}}
           ·linarith only[C,E,F,L,P,Q,U,a5,a7,b1,b3,b6,b8,c,c9,e1,h,j,p,t,u]
          ·linarith only[C,E,F,J,L,N,Q,S,X,b2,b7,c,c2,c9,f0,h,j,p,q,r,t,x,y]
       ·linarith only[E,F,G,J,N,Q,S,X,a3,b2,b3,b7,c,c6,c9,e4,h,j,q,r,y]
    ·rcases h8 with h8|h8
     ·rcases f with f|f|f<;>linarith only[C,F,G,I,J,K,Q,S,U,a0,a3,a7,b1,b2,b7,c,c9,f,f9,g0,h,h8,j,l1,q,t]
     ·rcases b6 with b6|b6
      {rcases h1 with h1|h1;{rcases b3 with b3|b3;{rcases p with p|p;{rcases d0 with d0|d0;{rcases b0 with b0|b0;{rcases f with f|f|f<;>linarith only[C,E,G,I,J,K,L,S,U,a0,a4,a5,a6,b0,c,c3,c6,d0,e2,f,h,h1,j,n,p,q,r,t,u,x]};{rcases d7 with d7|d7;{linarith only[E,d7,h8]};{rcases d9 with d9|d9;{rcases f with f|f|f;{rcases j9 with j9|j9<;>linarith only[B,E,F,G,I,J,K,P,U,a0,b0,b3,b6,c,c9,d0,d1,d7,d9,e2,e3,e9,f,h,h1,j,j9,q,r,t,u,x,y]};{rcases D with D|D;{linarith only[D,G,I,S,U,W,a4,b0,b3,b5,c,c3,d0,d1,e0,f,h,j,n,q,r,t,u]};{rcases A with A|A<;>linarith only[A,C,D,G,I,a0,a3,a4,a6,b0,b5,c,c1,d1,d5,d9,e4,f,h,h1,h8,j,n,p,q,t,y]}};{linarith only[d9,f]}};{linarith only[B,G,I,S,U,a0,a5,a6,b3,c,c9,d7,d9,h,j,p,q,r,t]}}}};{linarith only[B,G,I,P,a0,a4,a5,a6,b1,b3,c,c6,d0,e5,h,j,n,q,r,t,u]}};{linarith only[B,E,F,G,I,J,Q,S,a4,a6,a7,c,c6,h,h1,h8,j,n,p,q,r,t,y]}};{linarith only[B,E,F,G,I,J,N,Q,S,a0,a6,b1,b3,c,e4,h,h1,j,k1,q,t,y]}};{rcases p with p|p;{rcases j1 with j1|j1;{linarith only[C,E,G,I,J,L,P,a4,a7,b6,c,e0,f9,h,h1,h8,j,j1,m0,n,p,q,r,t]};{rcases a1 with a1|a1;{rcases M with M|M<;>linarith only[C,I,M,N,a0,a1,b6,c,d1,e0,e9,h,h1,h8,j,j1,l9,p,q,r,t,x]};{linarith only[C,I,N,a0,a1,a3,a5,c,d1,e5,g4,h,h1,h8,j,j1,l9,p,q,r,t]}}};{linarith only[C,E,F,G,I,Q,a4,a5,a7,b1,b2,b7,c,e0,h,h1,h8,j,n,p,q,r,t,y]}}}
      ·rcases c8 with c8|c8<;>linarith only[C,E,F,I,J,P,Q,U,a4,a5,a7,b1,b6,b8,c,c1,c6,c8,c9,e1,e4,g1,h,j,n,t,u]
   {rcases a9 with a9|a9|a9;{linarith only[E,F,G,K,Q,S,a3,a4,a5,a7,a9,b2,c,c2,c6,c9,d3,l1,n,q,x,y]};{rcases c8 with c8|c8<;>linarith only[C,E,F,J,K,P,Q,U,a3,a7,a9,b2,c,c2,c8,c9,d3,g0,g1,g4,l1,x,y]};{rcases p with p|p;{linarith only[E,J,K,N,P,a0,a3,a7,a9,b2,c,c2,c9,e4,f7,p,x,y]};{rcases X with X|X<;>linarith only[E,F,G,J,K,N,Q,S,X,a3,a4,a5,a9,b2,c,c2,c6,c9,d3,n,p,q,u,x,y]}}}
  ·rcases b2 with b2|b2
   ·rcases d6 with d6|d6
    ·rcases c7 with c7|c7
     ·rcases p with p|p
      ·rcases c0 with c0|c0
       ·rcases c5 with c5|c5
        ·linarith only[G,S,b8,c5,e4,q,y]
        ·rcases V with V|V
         ·rcases f8 with f8|f8
          {rcases g3 with g3|g3;{rcases b0 with b0|b0;{linarith only[B,C,E,G,L,S,U,V,a5,b0,b1,c,c0,c9,e0,h,j,p,q,u]};{rcases d9 with d9|d9;{rcases j8 with j8|j8;{linarith only[G,c0,g6,j8,p]};{rcases g2 with g2|g2;{rcases a1 with a1|a1;{rcases j0 with j0|j0;{rcases d4 with d4|d4;{rcases a2 with a2|a2;{rcases f with f|f|f<;>linarith only[B,F,G,I,J,U,V,a0,a1,a2,b1,b8,c,d6,d9,e0,e2,e3,f,h,j,j0,j8,q,r,u,x,y]};{linarith only[B,J,L,N,a1,a2,b4,c,c5,d4,d6,d9,e0,e4,f8,h,j,j0,j8,q,r,y]}};{linarith only[B,F,G,K,N,V,a0,a5,b1,c,c3,c9,d1,d4,d9,e3,e5,f8,g2,h,q,y]}};{linarith only[B,F,K,P,U,V,a0,a1,b8,c,d5,d6,e3,e9,f8,g1,g3,h,j,j0,j8,u,y]}};{linarith only[C,E,J,N,P,a0,a1,b1,c,c0,c5,d6,d9,f8,g1,g2,g3,h,j,j8]}};{rcases D with D|D<;>linarith only[C,D,E,F,G,K,N,S,V,W,a0,a7,b0,b1,b5,c,c0,c1,c3,d1,d5,d6,d9,e3,f8,g2,g6,h,j,j8,q,u,y]}}};{linarith only[B,E,J,K,P,U,a0,a3,b7,c,c5,d5,d6,d9,f8,g1,g3,g6,h,p]}}};{linarith only[B,E,J,N,S,V,a0,b1,c,c0,c9,e0,e4,f8,g3,h,j,p,q,y]}}
          {rcases f with f|f|f;{rcases h4 with h4|h4;{linarith only[E,F,J,K,N,V,a0,a7,b1,c,d6,e0,e3,f,f8,g6,h,h4,q,u,y]};{rcases d9 with d9|d9;{rcases A with A|A<;>linarith only[A,B,G,K,N,V,a4,b1,b8,c,d9,e0,e2,f,h,h4,j,n,q,r,x]};{linarith only[B,J,K,P,V,a0,b1,b2,c,c9,d9,e0,e4,f,f8,g0,h,p]}}};{rcases k6 with k6|k6;{linarith only[F,G,J,K,N,U,V,a0,a4,c,c3,d6,e3,e4,f,f8,g6,h,k6,q,r,u,y]};{rcases b3 with b3|b3;{rcases D with D|D<;>linarith only[C,D,N,W,a3,a6,a7,b3,b5,c,c1,c3,c5,c7,d5,f,f8,h,j,k6,n,p,q,u,y]};{linarith only[B,F,J,K,N,V,a0,b3,c,e3,e4,e5,f,h,j,k6,n,p,q,r,y]}}};{linarith only[B,E,J,P,S,U,a0,a3,c,c5,d5,d6,e4,f,f8,g6,h,p,q,y]}}
         ·linarith only[C,E,G,N,P,V,a5,a6,c,c7,c9,e1,h,p,q,r,u,x]
       {rcases c5 with c5|c5;{linarith only[G,S,b8,c5,e4,q,y]};{rcases a8 with a8|a8;{linarith only[B,E,G,I,J,S,U,a0,a4,a8,b1,c,c0,c6,e0,h,j,n,q,r,u]};{rcases A with A|A;{linarith only[A,G,a4]};{rcases M with M|M;{rcases b3 with b3|b3;{rcases b0 with b0|b0;{linarith only[A,B,E,G,J,L,S,U,a6,a7,a8,b0,b4,c,c0,f9,h,j,n,p,q,r,u]};{rcases c4 with c4|c4;{rcases k9 with k9|k9;{linarith only[A,G,K,U,b0,b1,b3,c,c4,c5,d1,d3,e0,e2,h,k9,n,q,u,x]};{rcases f with f|f|f;{linarith only[f,k9]};{rcases a1 with a1|a1;{linarith only[A,B,F,U,a1,b3,c,c4,c5,d3,e3,e9,f,h,k9,n,q,r,u,x,y]};{rcases f6 with f6|f6<;>linarith only[A,G,I,J,M,N,S,U,W,a1,a6,a8,b0,b3,b4,b5,c,c0,c1,c7,d1,d3,d5,e5,f,f6,h,j,n,p,q,r,u,y]}};{linarith only[M,f]}}};{linarith only[A,E,J,M,N,a8,b0,b4,c,c0,c4,c6,c7,d1,e1,h,j,n,q,r,x]}}};{linarith only[B,F,G,J,K,M,N,P,a0,a6,b3,c,c9,e3,e4,e5,h,j,p,q,r,y]}};{rcases d2 with d2|d2;{linarith only[A,B,M,N,a0,a3,a6,a8,b4,b5,c,c0,c3,c7,d2,d5,h,j,n,p,q]};{rcases D with D|D<;>linarith only[D,M,W,a0,d2,p,u]}}}}}}
      ·linarith only[E,F,G,J,N,Q,S,a4,b2,b7,c,c6,c7,e1,h,j,n,p,q,r,u,x,y]
     ·rcases e8 with e8|e8
      ·rcases M with M|M
       {rcases A with A|A;{linarith only[A,G,a4]};{rcases c0 with c0|c0;{rcases d2 with d2|d2;{linarith only[A,B,C,G,M,N,a0,a6,a7,b5,c,c0,c3,c7,d2,d5,f7,h,j,n,q,y]};{rcases d7 with d7|d7;{linarith only[E,M,a7,d7,f9]};{rcases D with D|D<;>linarith only[A,B,D,G,N,W,a6,b5,c,c0,c1,c3,c7,d2,d5,d7,e8,f7,h,j,n,q,u,y]}}};{rcases D with D|D;{rcases a1 with a1|a1<;>linarith only[A,B,D,E,G,M,N,S,W,a1,a6,a7,b1,b5,c,c0,c1,c7,d5,e0,e9,h,j,n,q,r,y]};{linarith only[A,B,C,D,M,N,a0,a3,a6,a7,b5,c,c0,c1,d5,f7,h,j,n,q,y]}}}}
       {rcases t with t|t;{rcases l7 with l7|l7;{rcases g8 with g8|g8;{rcases A with A|A;{linarith only[A,G,a4]};{rcases c0 with c0|c0;{rcases d2 with d2|d2;{linarith only[A,B,G,M,N,a0,a6,a7,b5,c,c0,c1,c3,d2,d5,e8,f7,h,j,n,q,y]};{rcases D with D|D<;>linarith only[D,M,W,d2,e8,u]}};{rcases b0 with b0|b0;{linarith only[A,B,C,E,F,G,L,Q,S,a5,a7,b0,c,c0,e0,g8,h,j,n,q,r,u,y]};{rcases d2 with d2|d2;{linarith only[A,M,N,a0,a6,b0,b5,c,c0,c1,c3,c7,d1,d2,d5,e8,f7,h,j,n,q,y]};{rcases D with D|D<;>linarith only[D,M,W,d2,e8,u]}}}}};{linarith only[C,E,F,G,L,Q,S,a4,a5,b2,b7,b8,c,e1,g8,h,j,l7,n,q,r,t,u,x]}};{linarith only[C,E,G,L,N,S,a4,a5,b1,c,c2,e0,e1,h,j,l7,n,q,r,t,u]}};{rcases p with p|p;{rcases b0 with b0|b0;{linarith only[B,C,E,G,I,J,L,S,U,a4,b0,c,e1,h,j,n,p,q,r,t,u,x]};{rcases A with A|A;{linarith only[A,G,a4]};{rcases d2 with d2|d2;{linarith only[A,I,M,N,a0,a3,a6,b0,b5,c,c1,c7,d1,d2,d5,e8,f7,h,j,n,q,t,y]};{rcases D with D|D<;>linarith only[D,M,W,d2,e8,u]}}}};{linarith only[C,E,F,G,I,J,Q,S,a4,a7,b2,b7,c,c2,e0,e8,h,j,n,p,q,r,t,y]}}}
      ·linarith only[C,E,F,G,J,Q,S,U,a0,a3,a4,b2,b7,c,c7,e8,h,j,n,q,r,y]
    ·rcases h6 with h6|h6
     ·rcases A with A|A
      ·linarith only[A,G,a4]
      ·rcases M with M|M
       ·rcases f with f|f|f
        ·rcases a8 with a8|a8
         ·linarith only[A,E,F,G,I,J,K,Q,U,a7,a8,b1,c,c1,c6,e2,e9,f,h,j,n,q,r,u]
         ·rcases f8 with f8|f8
          {rcases d7 with d7|d7;{linarith only[K,d7,f,g0]};{rcases a2 with a2|a2;{rcases V with V|V;{linarith only[A,B,G,I,K,V,a0,a2,b8,c,d7,e2,f,h,j,n,q,r,u,x]};{rcases b6 with b6|b6<;>linarith only[A,B,C,E,F,I,J,K,P,Q,U,V,a2,a7,b1,b6,c,c9,e1,e3,f,f8,h,j,n,q,r,u,x,y]}};{linarith only[A,B,F,J,K,M,N,P,W,a0,a2,b4,c,d6,e3,e5,f,f8,h,j,n,q,r,x,y]}}}
          {rcases b3 with b3|b3;{rcases g9 with g9|g9;{rcases j6 with j6|j6;{rcases h2 with h2|h2;{linarith only[E,K,M,U,a7,e4,f,h2,j6]};{rcases c0 with c0|c0<;>linarith only[A,B,G,K,M,N,b8,c,c0,e0,f,h,h2,j,j6,n,q,r,x]}};{rcases a2 with a2|a2;{rcases f2 with f2|f2|f2;{linarith only[A,C,G,J,N,a8,b3,b4,c,d3,e1,e2,f,f2,g9,h,j6,n,q,r,u,x]};{rcases p with p|p;{rcases V with V|V;{linarith only[B,G,K,V,b3,b8,d3,e2,f,f8,j6,q,u]};{rcases b6 with b6|b6<;>linarith only[A,B,C,E,F,I,K,P,U,V,a2,a4,a5,a7,a8,b3,b4,b6,c,d3,e1,f,f2,f8,h,j,n,p,q,r,x,y]}};{linarith only[A,C,E,F,K,Q,a5,a8,b2,b4,c,f,f2,g9,h,j,n,p,q,r,u,x,y]}};{rcases d8 with d8|d8;{linarith only[A,E,F,G,K,M,Q,a5,a7,a8,b4,c,d3,d8,e2,f,f2,g6,g9,h,n,q,r,x,y]};{rcases p with p|p;{rcases b0 with b0|b0;{linarith only[A,B,E,J,K,L,U,a8,b0,b4,c,d8,f,h,j,j4,j6,n,p,q,r,u,x]};{rcases V with V|V<;>linarith only[A,B,C,G,J,K,M,U,V,b0,b3,b8,c,d1,d3,e2,e5,f,f2,h,j6,n,p,q,r,u,x]}};{linarith only[A,C,E,F,I,K,Q,a2,a5,b2,c,d8,f,g9,h,j,j4,n,p,q,r,u,x,y]}}}};{linarith only[B,F,K,M,N,P,Q,W,a2,a5,b1,b2,b4,c,d6,f,f8,g9,h,j,j6,r,x]}}};{linarith only[A,E,F,G,J,Q,a8,b2,b4,c,c6,e1,e2,f,f8,g9,h,h6,j,n,q,r,u,x]}};{linarith only[A,B,F,J,K,M,N,P,a0,b3,c,c9,e3,e4,e5,f,h,j,n,q,r,x,y]}}
        {rcases p with p|p;{rcases c7 with c7|c7;{rcases d4 with d4|d4;{rcases b3 with b3|b3;{rcases f1 with f1|f1;{linarith only[A,C,G,S,U,a5,b8,c,c7,d3,f,f1,h,h6,n,p,q,r,u,x]};{rcases a1 with a1|a1;{linarith only[A,B,C,J,L,a1,b3,b8,c,c7,d3,d4,f,h,n,p,q,r,u,x]};{rcases f6 with f6|f6<;>linarith only[A,B,G,I,J,L,M,N,S,U,W,a1,a3,a6,b3,b4,b5,c,c3,c6,c7,d4,d5,f,f1,f6,h,j,n,p,q,r,u]}}};{linarith only[A,B,C,J,K,L,M,N,a3,b3,b7,c,c3,d4,e4,f,h,j,n,q,r,y]}};{rcases t with t|t<;>linarith only[A,B,F,I,J,K,M,N,P,W,a0,a6,c,d1,d4,d6,e3,e5,h,h5,j,n,q,r,t,y]}};{rcases f1 with f1|f1;{rcases X with X|X<;>linarith only[A,G,J,S,U,X,b8,c,c6,c7,d3,f,f1,h,h6,n,p,q,r,u,x]};{rcases d4 with d4|d4;{rcases b3 with b3|b3;{rcases V with V|V;{rcases a1 with a1|a1;{linarith only[A,B,L,U,V,a1,b3,b8,c,d3,d4,e9,f,h,n,q,r,u,x]};{rcases d0 with d0|d0;{rcases f6 with f6|f6<;>linarith only[A,G,I,K,M,N,S,U,V,W,a1,a3,b4,b5,b7,c,c1,c6,c7,d0,d5,f,f1,f6,h,j,n,p,q,r,u,y]};{linarith only[A,G,J,K,L,S,V,b7,c,c6,c7,d0,d4,e5,f1,h,h5,j,n,p,q,u,y]}}};{linarith only[C,I,J,L,P,U,V,W,a6,c,c7,d4,d6,f,f1,h,j,p,r,u,x,y]}};{linarith only[A,B,J,K,L,M,N,a3,b3,b7,c,c3,c6,d4,e4,f,h,j,n,q,r,y]}};{linarith only[A,I,J,M,N,P,W,a0,a6,c,c1,c7,d1,d4,d5,d6,e5,f1,h,j,n,q,r,y]}}}};{linarith only[A,C,F,G,J,P,Q,S,a7,b2,b7,c,c1,f,h,j,j2,n,p,q,r,u,x]}}
        ·linarith only[M,f]
       ·rcases t with t|t
        ·rcases e8 with e8|e8
         ·rcases f with f|f|f
          {rcases g9 with g9|g9;{rcases a8 with a8|a8;{linarith only[A,E,F,G,I,J,K,L,Q,U,a7,a8,c,e2,e8,f,h,j,n,q,r,t,u,x,y]};{rcases d8 with d8|d8;{linarith only[A,E,F,J,K,L,M,Q,a8,b2,b4,c,d8,f,g6,g9,h,j,n,q,r,t,u,x,y]};{rcases h3 with h3|h3;{rcases c8 with c8|c8;{linarith only[A,B,K,M,N,P,a0,a5,c,c8,e0,e5,e8,f,g1,h,h3,j,n,r,x]};{rcases b6 with b6|b6<;>linarith only[A,B,C,E,F,I,J,K,L,M,P,Q,U,W,a7,a8,b1,b4,b6,b8,c,c8,d3,d6,e1,e2,e8,e9,f,h,h3,j,n,q,r,t,u,x]}};{rcases V with V|V;{linarith only[B,G,K,M,N,V,a0,a8,b4,b8,c,e2,e8,e9,f,h,h3,q,r,x]};{rcases g2 with g2|g2<;>linarith only[A,B,C,E,F,J,K,L,N,P,Q,V,a7,b1,c,d8,e1,f,g2,h,h3,j,j4,n,q,r,t,u,x,y]}}}}};{linarith only[A,C,E,F,G,J,L,Q,b2,b8,c,e2,f,g9,h,h6,j,n,q,r,t,u,x]}}
          {rcases a2 with a2|a2;{rcases a8 with a8|a8;{linarith only[A,C,F,G,I,J,L,Q,S,U,a7,a8,b8,c,f,h,j,n,q,r,t,u,x,y]};{rcases k3 with k3|k3;{rcases k0 with k0|k0;{rcases g9 with g9|g9;{rcases a1 with a1|a1;{rcases V with V|V<;>linarith only[A,B,C,F,I,L,P,Q,U,V,a0,a1,a2,a5,a7,b8,c,f,h,j,k3,n,q,r,t,u,x,y]};{rcases V with V|V;{rcases d0 with d0|d0;{rcases d8 with d8|d8;{linarith only[K,L,M,a7,a8,b4,b7,c1,d0,d3,d8,f,g6,g9,t]};{rcases D with D|D<;>linarith only[A,B,C,D,G,M,N,S,V,W,a3,a7,b5,c,c1,d5,d8,f,h,j,j4,n,q,u,y]}};{linarith only[A,B,F,G,I,J,L,Q,S,V,a1,a2,c,d0,e5,e8,h,h5,j,n,q,t,u,y]}};{linarith only[C,F,I,J,L,P,Q,V,a1,a2,a6,a7,b2,b7,c,f,h,j,k3,n,r,t,u,y]}}};{linarith only[A,C,F,G,J,L,Q,b2,b7,b8,c,f,g9,h,h6,j,k0,n,q,r,t,u,x]}};{linarith only[B,C,I,L,S,a0,a2,a5,b8,c,f,h,j,k0,k3,n,r,t,u,x]}};{rcases p with p|p;{rcases V with V|V<;>linarith only[A,B,C,I,L,S,U,V,a0,a2,a5,a6,b8,c,c6,f,h,j,k3,n,p,q,r,t,u,x]};{linarith only[A,C,F,J,L,Q,S,a8,b2,b4,b7,c,f,h,h6,j,k3,n,p,q,r,t,u,x,y]}}}};{linarith only[A,B,F,G,J,L,M,N,Q,S,a2,a6,b4,c,e5,f,h,j,n,q,r,t,x,y]}}
          ·linarith only[M,e8,f]
         ·linarith only[A,C,E,F,G,L,Q,S,a0,a5,b2,b7,c,e8,f7,g0,h,h6,j,n,q,r,t,y]
        {rcases a8 with a8|a8;{linarith only[A,B,C,E,G,I,J,S,U,a8,b8,c,e1,h,j,n,q,r,t,u,x]};{rcases p with p|p;{rcases d2 with d2|d2;{linarith only[B,G,M,N,a0,a3,a6,a8,b4,b5,c,c1,d2,d5,d6,f7,h,j,p,q,t,y]};{rcases D with D|D<;>linarith only[D,M,W,a0,d2,p,u]}};{linarith only[A,C,E,F,G,I,J,Q,S,a6,a8,b2,b7,c,h,h6,j,n,p,q,r,t,u,y]}}}
     {rcases f with f|f|f;{linarith only[G,c2,e2,f,h6,q]};{linarith only[B,C,G,I,S,W,b8,c,c2,d6,f,g4,h,h6,j,q,r,x]};{rcases p with p|p<;>linarith only[C,E,F,G,I,J,Q,S,W,a0,a4,b1,b2,b7,c,c1,c2,d6,e0,e9,f,g0,h,h6,j,n,p,q,r,x]}}
   {rcases f2 with f2|f2|f2;{linarith only[E,F,G,J,K,P,Q,a3,a7,b2,c,c2,c6,f2,g0,g4,k1,q,x,y]};{rcases a9 with a9|a9|a9;{linarith only[C,E,F,K,P,Q,a3,a4,a5,a7,a9,b2,c,c2,c9,g4,j,l1,n,x,y]};{rcases c8 with c8|c8<;>linarith only[C,E,F,J,K,P,Q,U,a3,a4,a7,a9,b2,c,c2,c8,d3,g0,g1,g4,k1,n,x,y]};{rcases p with p|p<;>linarith only[E,F,G,J,K,N,P,Q,S,U,a0,a3,a4,a5,a6,a7,a9,b2,c,c2,c6,c9,f2,f7,g0,h,j,n,p,q,r,x,y]}};{rcases p with p|p;{linarith only[E,J,K,N,P,a0,a3,a7,b2,c,c2,c9,e4,f2,f7,p,x,y]};{rcases X with X|X<;>linarith only[C,E,F,G,J,K,Q,S,U,X,a3,a4,a5,a6,b7,c,c2,f2,f7,h,j,n,p,q,r,x,y]}}}
 ·rcases M with M|M
  ·rcases k8 with k8|k8
   ·rcases f5 with f5|f5
    ·rcases p with p|p
     {rcases c5 with c5|c5;{linarith only[K,b7,b8,c3,c5]};{rcases f with f|f|f;{rcases c4 with c4|c4;{rcases D with D|D<;>linarith only[B,C,D,E,I,K,M,P,U,W,a5,b1,b5,c,c4,e0,e9,f,f5,f7,h,j,n,p,r,u]};{rcases V with V|V;{linarith only[V,b8,c4]};{rcases c0 with c0|c0;{linarith only[C,E,I,J,P,V,W,b1,c,c0,c4,e1,f5,g1,h,j,n,p,r,u,x]};{rcases d0 with d0|d0<;>linarith only[B,C,E,I,J,K,P,U,V,W,a0,c,c0,c9,d0,f,f5,h,j,p,r,u,x]}}}};{rcases D with D|D<;>linarith only[C,D,I,K,P,W,a0,a3,a5,a7,b5,b7,c,c1,c5,f,f5,h,j,j2,n,p,u,x,y]};{linarith only[M,f]}}}
     ·rcases t with t|t
      {rcases b9 with b9|b9;{rcases X with X|X<;>linarith only[B,C,E,F,I,L,M,Q,S,W,X,a5,b9,c,c2,e1,f5,h,j,n,p,r,t,u,x]};{rcases X with X|X;{rcases b2 with b2|b2;{rcases b6 with b6|b6;{rcases h0 with h0|h0;{rcases f with f|f|f;{rcases f4 with f4|f4;{rcases f2 with f2|f2|f2;{linarith only[M,f2,f4,h0,p,x]};{rcases D with D|D<;>linarith only[B,C,D,E,F,I,K,M,P,W,X,a5,a6,b5,b9,c,f,f2,f4,h,h0,j,n,p,r,u,x,y]};{linarith only[B,C,I,K,M,U,W,b6,b9,c,f,f2,f4,h,h0,j,n,p,r,x]}};{rcases j0 with j0|j0;{linarith only[E,I,K,U,W,a5,b6,b9,c,c6,e0,e2,f,h,h0,j,j0,n,r,u]};{rcases c0 with c0|c0;{rcases D with D|D<;>linarith only[D,E,I,K,M,P,W,a5,b1,b5,c,c0,c6,e9,f,g1,h,h0,j,j0,n,x]};{linarith only[C,I,M,W,c0,f4,f5,g4,j,j0,p]}}}};{rcases a8 with a8|a8;{rcases c0 with c0|c0;{rcases c5 with c5|c5;{linarith only[B,K,L,S,a7,b7,b8,b9,c5,f9,j,t]};{rcases D with D|D<;>linarith only[B,C,D,I,K,L,P,W,X,a3,a5,b5,b7,c,c0,c1,c5,d5,f,g1,h,j,n,t,u,y]}};{linarith only[C,I,M,a8,c0,h0,j,p]}};{linarith only[F,L,Q,S,W,a3,a5,a8,b2,b4,b7,b9,c,f,f5,g4,h,j,j2,n,p,t,u,y]}};{linarith only[M,f]}};{linarith only[C,M,h0,p]}};{linarith only[C,E,F,I,J,L,P,Q,W,X,b1,b6,b8,c,c1,c2,e1,h,j,n,t,u]}};{linarith only[C,E,F,I,K,L,Q,S,W,X,a3,a5,b2,b9,c,c2,h,j,n,r,t,u,y]}};{linarith only[C,E,F,I,L,M,Q,S,W,X,a5,a6,b9,c,e1,f5,f9,h,h5,j,n,p,t]}}}
      ·linarith only[B,C,E,F,I,J,K,M,P,Q,W,a3,a7,b1,b7,c,c3,h,j,n,p,t,y]
    ·rcases b9 with b9|b9
     ·rcases f with f|f|f
      ·rcases a2 with a2|a2<;>linarith only[B,F,J,K,M,N,P,Q,W,a2,b1,b4,b5,b8,b9,c,c2,c6,e5,e9,f,f5,h,j,n,r,x,y]
      ·rcases d4 with d4|d4
       ·rcases k5 with k5|k5
        ·linarith only[B,I,S,W,a5,a7,b9,c,c1,c3,e9,f,f5,h,j,k5,n,r,u,x,y]
        ·rcases f4 with f4|f4
         {rcases l6 with l6|l6;{linarith only[S,b9,c2,e1,f4,l6]};{rcases l8 with l8|l8;{linarith only[B,C,I,S,W,b8,b9,c,c2,f,h,j,l6,l8,n,r,x]};{rcases g8 with g8|g8;{rcases X with X|X;{rcases k2 with k2|k2;{linarith only[L,X,a0,a3,a6,b4,b5,b9,c,c1,c3,d4,d5,f,h,j,k2,k5,n,u,y]};{rcases e6 with e6|e6;{linarith only[C,I,M,d1,d4,e6,k2]};{rcases a9 with a9|a9|a9;{linarith only[B,J,M,N,W,a9,b4,b8,b9,c,c3,d1,e6,f,g4,g8,h,k2,n,r,x]};{linarith only[C,a9,b4,d1,d3,d4,e6,f,k2,x]};{rcases b0 with b0|b0;{linarith only[B,F,J,L,Q,S,W,X,a9,b0,b4,b9,c,c1,f,g8,h,j,k2,n,r,u,x]};{rcases p with p|p<;>linarith only[B,F,I,J,L,M,N,Q,S,W,a9,b0,b4,b9,c,c1,c6,d1,d4,e5,f,f7,g8,h,j,k2,n,p,r,x,y]}}}}};{rcases k4 with k4|k4;{linarith only[B,I,M,N,X,a3,a6,b5,b9,c,c1,c6,d5,f,f7,h,j,k4,k5,n,y]};{rcases c7 with c7|c7;{rcases e6 with e6|e6;{linarith only[B,C,M,N,S,X,a3,b4,b5,b9,c,c7,d4,e6,f,h,j,j2,k4,n,x,y]};{rcases t with t|t;{rcases l3 with l3|l3<;>linarith only[B,C,F,I,L,M,N,Q,S,W,X,a3,a5,b4,b5,b9,c,c3,c7,d5,f,g8,h,h5,j,k4,l3,n,r,t,u,y]};{linarith only[C,K,M,N,P,X,a6,b4,b5,b7,c,d1,d4,e5,e6,h,j,k4,n,r,t,y]}}};{rcases a1 with a1|a1<;>rcases a2 with a2|a2<;>linarith only[B,M,N,P,W,X,a1,a2,a3,a5,a6,b4,b5,b8,c,c1,c7,d5,e5,f,h,j,k4,k8,n,r,x,y]}}}};{linarith only[C,F,I,Q,S,W,b8,b9,c,c2,f,g8,h,j,l8,n,r,x,y]}}}}
         ·linarith only[L,S,W,a7,b4,b8,b9,c,d4,f,f4,f9,g4,h,j,k5,n,r,u,x]
       ·rcases t with t|t<;>linarith only[B,F,I,J,K,M,N,P,W,a0,a5,a6,b9,c,d1,d4,e3,e5,f,h,h5,j,n,r,t,y]
      ·linarith only[M,f]
     {rcases V with V|V;{rcases f with f|f|f;{rcases a2 with a2|a2<;>linarith only[B,C,K,M,N,P,V,W,a2,a5,b1,b4,b5,b8,b9,c,c2,e9,f,f5,h,j,j2,n,r,x]};{rcases a2 with a2|a2;{rcases a9 with a9|a9|a9;{linarith only[B,C,M,N,a2,a7,a9,b5,b9,c,c3,e9,f,f5,f9,g4,h,j,n,r,x]};{linarith only[B,C,M,N,P,V,a2,a3,a9,b4,b5,b9,c,c1,f,f5,j,n,y]};{rcases f1 with f1|f1<;>linarith only[B,C,F,K,N,P,Q,V,a2,a3,a7,a9,b4,b5,b7,c,c1,d3,f,f1,f5,g4,j,n,u,x,y]}};{rcases a9 with a9|a9|a9;{linarith only[B,J,M,N,W,a2,a9,b4,b9,c,c3,e4,e9,f,g4,h,j,n,r,x,y]};{linarith only[B,F,J,M,N,V,W,a0,a2,a9,b4,b9,c,c3,e2,e3,e5,j,n,x,y]};{rcases a1 with a1|a1;{linarith only[B,J,M,N,P,V,W,a1,a2,b4,b8,b9,c,c2,e9,h,j,n,r,x]};{rcases d8 with d8|d8<;>linarith only[B,F,J,K,M,N,P,Q,S,V,W,a1,a2,a3,a7,a9,b4,b7,b9,c,c1,d3,d5,d8,e5,f,g4,g6,h,j,j4,n,u,x,y]}}}};{linarith only[M,f]}};{rcases a9 with a9|a9|a9;{linarith only[E,F,M,N,P,Q,V,W,a3,a5,a9,b4,b9,c,e1,f5,h,j,n,r,x,y]};{rcases c8 with c8|c8<;>linarith only[B,C,E,F,K,M,P,Q,V,a6,a7,a9,b4,b5,b9,c,c8,d3,e1,e3,f5,g1,h,k1,n,r,x,y]};{rcases a2 with a2|a2<;>linarith only[E,F,M,N,P,Q,V,W,a2,a3,a5,a6,a7,a9,b4,b5,c,c6,f5,h,j,n,r,u,x,y]}}}
   ·linarith only[E,F,I,K,M,P,Q,W,a3,a7,b7,c,c1,c6,d5,g4,h,j,j2,k8,n,x]
  ·rcases t with t|t
   {rcases p with p|p;{rcases A with A|A;{rcases b9 with b9|b9;{linarith only[A,a4,b9,g1]};{rcases f with f|f|f<;>linarith only[A,B,C,E,I,J,K,L,M,S,U,W,a0,a4,a6,b9,c,c3,e2,f,g1,h,j,n,p,r,t,u,x]}};{rcases b0 with b0|b0;{linarith only[A,B,C,E,I,J,L,S,U,W,b0,c,e1,h,j,k7,n,p,q,r,t,u,x]};{rcases d2 with d2|d2;{linarith only[A,B,I,M,N,a0,a3,a6,b0,b5,c,c1,d1,d2,d5,f7,h,j,k7,n,p,q,t,y]};{rcases D with D|D<;>linarith only[D,M,W,a0,d2,p,u]}}}};{rcases h0 with h0|h0;{rcases X with X|X;{rcases e8 with e8|e8;{rcases d7 with d7|d7;{linarith only[E,M,a7,d7,e8,f9]};{rcases e7 with e7|e7;{rcases a9 with a9|a9|a9;{linarith only[M,a9,e7,e8,h0,x]};{linarith only[a9,e8,h0,p,x]};{rcases D with D|D;{linarith only[D,M,W,u]};{rcases d0 with d0|d0;{rcases l5 with l5|l5<;>linarith only[B,D,E,F,I,K,P,Q,X,a3,a6,a9,b5,b7,b8,c,c6,d0,d7,e7,e8,h,j,j2,l5,n,u,x]};{linarith only[C,D,F,I,K,L,P,Q,a3,a6,b5,b7,c,d0,h,j,j2,n,t,u,x,y]}}}};{rcases d2 with d2|d2;{linarith only[C,I,L,P,a3,b5,c,c3,d2,d7,e7,h,j,j2,n,t,u,x]};{rcases D with D|D<;>linarith only[D,M,W,d2,e8,u]}}}};{linarith only[B,E,F,I,J,K,L,P,Q,U,W,a3,b1,b7,c,c6,e8,g0,h,j,n,t,y]}};{linarith only[B,C,E,F,I,J,K,L,N,P,Q,W,X,a3,b7,c,f9,g4,h,h5,j,n,p,t]}};{linarith only[B,C,E,F,I,J,K,L,P,Q,U,W,a3,b1,b7,c,g0,h,h0,j,n,p,t,y]}}}
   ·rcases b2 with b2|b2
    ·rcases c4 with c4|c4
     ·rcases f1 with f1|f1
      ·rcases D with D|D<;>linarith only[B,C,D,E,I,M,P,U,W,a6,a7,b5,c,c3,d5,f1,f7,f9,h,j,n,t,u]
      ·rcases a8 with a8|a8
       ·linarith only[B,C,E,I,P,U,a5,a6,a7,a8,b1,c,c3,c9,f1,f9,h,j,r,u]
       ·rcases g8 with g8|g8
        {rcases h9 with h9|h9;{rcases a2 with a2|a2;{rcases f with f|f|f;{linarith only[B,K,M,a0,c4,f,h9,u]};{rcases D with D|D<;>linarith only[C,D,I,K,M,P,U,W,a3,b5,b7,c,c1,d5,e4,f,f7,h,h9,j,n,t,u,y]};{linarith only[C,E,F,I,J,K,P,Q,U,a0,a2,a6,b7,c,c9,f,h,h5,h9,j,t,y]}};{linarith only[B,F,I,K,M,N,P,Q,W,a0,a2,a5,a6,b7,c,e5,h,h5,h9,j,n,t,y]}};{rcases h3 with h3|h3;{rcases p with p|p;{rcases f with f|f|f;{rcases D with D|D<;>linarith only[B,D,I,M,N,P,W,a0,a3,a8,b1,b2,b5,c,e4,f,g0,h,h3,h9,j,n,p,r,u]};{rcases A with A|A;{linarith only[A,C,I,J,P,W,a3,a4,a8,c,c3,f,g1,h,h9,j,n,p,r,t,u]};{rcases d4 with d4|d4;{rcases j1 with j1|j1<;>linarith only[A,C,I,L,M,N,S,a7,a8,b4,b8,c,d4,f,f9,h,h3,h9,j,j1,k7,l9,m0,p,q,r,t,u,x]};{linarith only[A,B,I,J,N,W,a0,c,c3,d1,d4,e1,e5,f,h,h9,j,k7,n,q,r,t,x]}}};{linarith only[M,a0,f,p]}};{linarith only[C,E,F,I,J,P,Q,S,W,a6,b1,b2,b7,c,f1,g8,h,j,n,p,t,u,y]}};{rcases p with p|p;{rcases f0 with f0|f0;{rcases b9 with b9|b9<;>linarith only[b9,f0,f1,g1,j]};{rcases f with f|f|f;{linarith only[K,M,N,a0,a8,b4,b8,c,c4,e2,e9,f,f0,h,h3,h9,p,q,r,x]};{rcases a1 with a1|a1<;>linarith only[B,C,I,J,N,S,a1,a3,a7,b8,c,c4,e0,e5,e9,f,f0,f9,h,h3,h9,j,p,q,r,t,x]};{linarith only[M,a0,f,p]}}};{linarith only[C,E,F,I,J,P,Q,S,a6,b1,b2,b7,c,c9,f1,g8,h,j,p,t,u,y]}}}}
        ·linarith only[B,C,E,I,N,P,W,a3,a5,b1,c,c3,e0,f1,g4,g8,h,j,n,t]
     {rcases p with p|p;{rcases b0 with b0|b0;{linarith only[C,E,I,L,P,U,W,a5,a6,b0,c,c4,e1,h,j,n,p,r,t,u]};{rcases g3 with g3|g3;{linarith only[C,E,I,J,P,W,a0,a6,b0,c,c4,d1,e1,g1,g3,h,j,n,r,t,u]};{rcases V with V|V;{linarith only[V,b8,c4]};{rcases c8 with c8|c8;{linarith only[c8,g3]};{rcases D with D|D<;>linarith only[C,D,E,I,M,P,U,V,W,a7,b5,c,c4,c8,e4,e9,h,j,n,p,r,t,u,x]}}}}};{linarith only[C,E,F,I,J,P,Q,W,a7,c,c2,c4,e1,f7,g0,h,j,n,p,r,t,y]}}
    ·rcases c8 with c8|c8<;>linarith only[C,E,F,I,K,P,Q,U,W,a3,a5,a7,b1,b2,c,c2,c8,g0,g1,g4,h,j,l1,n,t,y]
