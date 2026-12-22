import ProximityPrize.SubmissionBinaryLower.CpTree60iPart0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 151250000 in
theorem case_i2 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF:ℤ}
 (c:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w≤ -1)
 (f0:0≤ i)
 (p:0≤ b)
 (p3:0≤ i-b)
 (t:0≤ -i+e)
 (a1:0≤ 1-e)
 (C:0≤ H)
 (U:0≤ 1-i-H)
 (c4:0≤ -H+e)
 (b6:0≤ a)
 (I:0≤ a-z)
 (d3:0≤ z)
 (a6:0≤ 1-z)
 (g6:0≤ m)
 (e0:0≤ 2*o+4*g-m)
 (D:0≤ k+2*i-m)
 (d0:0≤ k+2*i)
 (h8:0≤ -2*d+o)
 (n:0≤ 1+2*d-o)
 (a3:0≤ -a-2*d+3*o+i)
 (F:0≤ g)
 (f7:0≤ s)
 (q:0≤ yy)
 (e3:0≤ yy)
 (a8:0≤ -g∨0≤ -yy)
 (A:0≤ -l+2*s-o)
 (b0:0≤ -s∨0≤ l-2*s+o)
 (m8:0≤ 1+2*o+i)
 (f5:0≤ 1+2*d+i)
 (h2:0≤ -d+o-z+i)
 (J:0≤ k+3*i+T)
 (c2:0≤ 1+4*R-e+π₀)
 (W:0≤ 1+4*T+π₀)
 (y:0≤ 4*i-e+4*m-π₀)
 (a7:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (g1:0≤ -2*l+4*i+3*m)
 (c6:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (d7:0≤ 2*a+2*i+4*R+m)
 (E:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (V:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (c1:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b7:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (d8:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (m9:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (G:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (d1:0≤ -k+2*a+4*R-4*H+2*xr)
 (P:0≤ k-2*a-4*R+4*H-2*xr)
 (e9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (S:0≤ a-o+2*R-T-2*g+uu)
 (a2:0≤ -a+o-2*R+T+2*g-uu)
 (B:0≤ a-o-yy+R-g+zz)
 (g8:0≤ -a+o+yy-R+g-zz)
 (n0:0≤ xr-yr∨0≤ xr)
 (e8:0≤ -xr+yr∨0≤ yr)
 (a4:0≤ -xr∨0≤ -yr)
 (a5:0≤ uu-zz∨0≤ -yr+uu)
 (r:0≤ yr-uu∨0≤ yr-zz)
 (k0:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (d6:0≤ l+o+2*yy+2*R)
 (N:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g9:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (e4:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g5:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (K:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (k5:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (X:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (m0:0≤ rA)
 (a0:0≤ 2-rA)
 (L:0≤ yy+v-g+rA)
 (p2:0≤ rB)
 (k6:0≤ 2-rB)
 (b4:0≤ 2*w+rB)
 (m2:0≤ rE)
 (a9:0≤ 2-rE)
 (u:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (j6:0≤ rF)
 (h3:0≤ 2-rF)
 (f1:0≤ 2*w+xr+rF∨0≤ 2*w+yr-zz+rA)
 (b5:0≤ 2+yy+v-g)
 (g0:0≤ 1+w)
 (k1:0≤ rB-rD)
 (j1:0≤ -rB+rD)
 (c0:0≤ -zz∨0≤ -2+zz)
 (k3:0≤ -uu∨0≤ -2+uu)
 (d4:0≤ -yr∨0≤ -2+yr)
 (b2:0≤ -4-4*T∨0≤ 4*T)
 (f8:0≤ -4-4*R∨0≤ 4*R)
 (c7:0≤ -k∨0≤ -2+k)
 (c5:0≤ -xr∨0≤ -2+xr)
 (M:0≤ -k+2*a)
 (c8:0≤ yy-g∨0≤ -2-yy+g)
 (h4:0≤ -l∨0≤ -1+l)
 (m3:0≤ -a∨0≤ -1+a)
 (b3:0≤ -1-d∨0≤ d)
 (e1:0≤ -1-o∨0≤ o)
 (n1:0≤ -1-R∨0≤ R)
 (l4:0≤ -1-T∨0≤ T)
 (g7:0≤ -g∨0≤ -1+g)
 (d2:0≤ -2-uu∨0≤ uu)
 (h7:0≤ -2-zz∨0≤ zz)
 (j7:0≤ -xr+rE∨0≤ -4+xr-rE)
 (e6:0≤ -4-k+2*z∨0≤ k-2*z)
 (h9:0≤ -z∨0≤ -1+z)
 (k4:0≤ -v∨0≤ -1+v)
 (j8:0≤ -m∨0≤ -1+m)
 (b8:0≤ -k+2*z∨0≤ -4+k-2*z)
 (h6:0≤ -yr+rF∨0≤ -4+yr-rF)
 (k7:0≤ -2-l+o∨0≤ l-o)
 (j2:0≤ -s∨0≤ -1+s)
 (j4:0≤ -o∨0≤ -1+o)
 (f3:0≤ -yy∨0≤ -1+yy)
 (l6:0≤ -yr∨0≤ -1+yr)
 (x:0≤ -R+T∨0≤ -4+R-T)
 (n2:0≤ -4-6*R+2*T∨0≤ 6*R-2*T)
 (n4:0≤ -k-2*a∨0≤ -4+k+2*a)
 (f6:0≤ -a+z∨0≤ -2+a-z)
 (l5:0≤ -4-k+2*a∨0≤ k-2*a)
 (k2:0≤ -1-v∨0≤ v)
 (e5:0≤ -k-2*z∨0≤ -4+k+2*z)
 (m5:0≤ -R-3*T∨0≤ -4+R+3*T)
 (l7:0≤ -2-xr∨0≤ xr)
 (h0:0≤ -4*R∨0≤ -4+4*R)
 (j0:0≤ -4-xr+rE∨0≤ xr-rE)
 (f9:0≤ -4-yr+rF∨0≤ yr-rF)
 (n5:0≤ -4+2*a-2*o-2*T∨0≤ -2*a+2*o+2*T)
 (e2:0≤ -d∨0≤ -1+d)
 (k8:0≤ -1-l∨0≤ l)
 (f2:0≤ -4-3*R-T∨0≤ 3*R+T)
 (m6:0≤ -6*R+2*T∨0≤ -4+6*R-2*T)
 (n6:0≤ -4-R-3*T∨0≤ R+3*T)
 (c9:0≤ -rA∨0≤ -2+rA)
 (j5:0≤ -2-k∨0≤ k)
 (d5:0≤ -4-k-2*z∨0≤ k+2*z)
 (j3:0≤ -4-k-2*a∨0≤ k+2*a)
 (j:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (Q:0≤ -i∨0≤ -1+i)
 (k9:0≤ -H∨0≤ -1+H)
 (e7:0≤ -e∨0≤ -1+e)
 (l8:0≤ -4*T∨0≤ -4+4*T)
 (g2:0≤ -rB∨0≤ -2+rB)
 (f4:0≤ -rD∨0≤ -2+rD)
 (n7:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (l0:0≤ 2*yy-R+T-2*g+2*rA∨0≤ -4-2*yy+R-T+2*g-2*rA)
 (d9:0≤ -4-2*R+2*T-xr+rE∨0≤ 2*R-2*T+xr-rE)
 (p0:0≤ -4+l-2*a-o-2*g∨0≤ -l+2*a+o+2*g)
 (h1:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (l1:0≤ 2+a-i+e-m∨0≤ -4-a+i-e+m)
 (p1:0≤ -R+T+2*zz∨0≤ -4+R-T-2*zz)
 (l9:0≤ xr-yr-rE+rF∨0≤ -4-xr+yr+rE-rF)
 (h5:0≤ 4-k-2*z∨0≤ -8+k+2*z)
 (g4:0≤ -2-yr∨0≤ yr)
 (m1:0≤ -rF∨0≤ -2+rF)
 (b1:0≤ -4-R+T∨0≤ R-T)
 (c3:0≤ -4-xr-uu+rB∨0≤ xr+uu-rB)
 (l3:0≤ -R+T+uu-rB+rE∨0≤ -4+R-T-uu+rB-rE)
 (m4:0≤ -4-3*R+3*T-xr+rE∨0≤ 3*R-3*T+xr-rE)
 (g3:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (m7:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (l2:0≤ -xr-uu+rB∨0≤ -4+xr+uu-rB)
 (n3:0≤ 4*yy-4*g-2*zz+4*rA∨0≤ -4-4*yy+4*g+2*zz-4*rA)
 (j9:0≤ 3*yy-R+T-3*g+3*rA∨0≤ -4-3*yy+R-T+3*g-3*rA)
 (n8:0≤ -4+2*R-2*T-xr-uu+rB∨0≤ -2*R+2*T+xr+uu-rB)
 (n9:0≤ -8-R+T+xr-rE∨0≤ 4+R-T-xr+rE):False:=by
 rcases r with r|r
 ·rcases u with u|u
  ·rcases E with E|E
   ·rcases G with G|G
    ·rcases b0 with b0|b0
     {rcases V with V|V;{rcases f8 with f8|f8;{linarith only[A,C,D,E,I,J,a3,a6,b0,b5,b9,c,c2,d6,d7,f8,n,t,y]};{rcases j0 with j0|j0;{linarith only[G,a9,d1,j0]};{rcases h4 with h4|h4;{rcases x with x|x;{rcases e5 with e5|e5;{rcases Q with Q|Q;{rcases d4 with d4|d4;{rcases f with f|f|f<;>linarith only[A,E,F,G,K,P,Q,S,X,a3,b5,c,c4,d3,d4,d6,d7,e5,e9,f,f7,f8,g5,h,j0,p,r,u,x]};{rcases j with j|j<;>linarith only[A,D,F,I,J,L,P,S,a0,b0,b5,b6,c,d0,d4,d7,e5,f0,h,j,j0,n,q,r,u,x]}};{linarith only[A,G,I,P,Q,U,b0,b5,b6,c,d6,e0,f8,g6,h,h4,j0,n,u,x]}};{linarith only[A,F,I,K,M,P,b0,b5,c,d6,e5,f0,f8,h,j0,n,p,u,x]}};{linarith only[A,D,E,G,J,K,M,N,P,U,V,W,b0,c,h,h4,j0,n,p,q,u,x,y]}};{linarith only[A,E,G,I,N,P,U,V,W,a3,b0,b6,c,d6,f5,f8,g6,h,h4,j0,u,y]}}}};{linarith only[A,C,D,E,G,I,J,M,N,V,b0,b6,b9,c,m8,n,q,t]}}
     ·rcases d2 with d2|d2
      ·rcases e8 with e8|e8<;>linarith only[D,E,F,G,I,M,N,S,U,W,a9,b0,c,c4,d1,d2,e8,f7,h,n,q,u,y]
      ·rcases c3 with c3|c3
       ·linarith only[G,c3,d1,d2,k6]
       ·rcases h5 with h5|h5
        ·rcases h6 with h6|h6
         ·rcases a8 with a8|a8
          ·rcases j9 with j9|j9
           ·rcases g2 with g2|g2
            ·rcases b1 with b1|b1
             ·linarith only[D,E,F,G,I,K,N,S,b0,b1,b4,c,c2,d6,d7,f7,g2,h,n,p,r,t,y]
             {rcases m1 with m1|m1;{rcases f with f|f|f;{rcases c7 with c7|c7;{linarith only[A,G,K,X,a2,a8,b1,b4,c,c4,c7,d2,d3,e9,f,f7,g2,h6,m1,p,t]};{rcases j with j|j<;>linarith only[A,C,E,F,K,L,M,S,W,X,a0,b4,c,c7,d2,f,f0,g1,g2,h,h6,j,j9,m1,n,p,q,r,t,y]}};{rcases c0 with c0|c0;{rcases c9 with c9|c9;{linarith only[B,D,E,F,G,I,L,a2,b0,b4,c,c0,c9,d2,e0,f,g1,g2,h,q,r]};{rcases j with j|j<;>linarith only[B,a0,a2,a8,b1,c0,c9,d2,j,q]}};{rcases x with x|x;{linarith only[C,D,F,I,S,b0,b4,b5,c,c0,d7,f,g1,g2,g6,g8,h,h6,m1,r,x]};{rcases j with j|j<;>linarith only[A,E,F,G,I,M,S,U,W,a0,a1,b4,b5,c,e4,f,g2,h,j,j9,p,r,t,x,y]}}};{linarith only[a8,f]}};{rcases f with f|f|f;{rcases d4 with d4|d4;{rcases f9 with f9|f9<;>linarith only[d2,d4,f9,h3,m1,r]};{rcases j with j|j<;>linarith only[A,C,D,F,I,J,L,M,N,S,X,a0,a8,b4,c,d4,d7,e4,f,g2,h,j,j9,n,p,q,r,t]}};{rcases c5 with c5|c5;{rcases b2 with b2|b2;{rcases j with j|j;{rcases n1 with n1|n1<;>linarith only[A,C,E,F,I,J,L,M,N,P,S,W,a0,a1,a6,b0,b2,b4,b6,c,c2,c3,c5,d1,d2,e4,f,g2,h,j,n1,p,r,t,y]};{linarith only[C,D,E,F,I,L,S,b0,b2,b4,c,c2,c5,d1,f,g2,h,h2,j,j9,q,r,t,y]}};{rcases Q with Q|Q<;>linarith only[A,C,F,G,I,K,Q,S,U,b0,b1,b2,b4,b5,b6,c,d0,d3,e0,f,g2,g6,h,p,q,r]}};{rcases c6 with c6|c6<;>linarith only[A,E,F,K,M,N,P,S,U,W,X,a2,b4,c,c4,c5,c6,d2,d3,f,g2,h,p,q,r,y]}};{linarith only[a8,f]}}}
            {rcases e5 with e5|e5;{rcases a4 with a4|a4;{rcases j with j|j<;>linarith only[C,D,F,I,J,L,P,S,a0,a1,a4,b0,b4,b6,c,c3,d1,d7,e3,g2,h,j,j9,n,r,t]};{linarith only[A,E,M,P,S,U,W,a4,a8,b4,c,c2,c3,c4,d3,e5,e9,g2,h8,k5,p,r,y]}};{rcases b7 with b7|b7|b7;{linarith only[A,E,I,K,M,N,P,a2,a8,b4,b7,c,c3,d6,d7,e5,f0,n,p]};{rcases x with x|x;{rcases c6 with c6|c6<;>linarith only[A,E,F,I,K,N,P,S,a6,b5,b7,b9,c,c3,c6,e5,g0,g2,h,n,p,q,r,t,x,y]};{rcases f with f|f|f;{linarith only[A,D,J,M,P,a2,a8,b5,b7,c,c3,c4,d3,f,g0,g2,h5,n,q,t,x,y]};{rcases c6 with c6|c6<;>linarith only[A,D,E,F,I,J,M,P,U,a2,a8,b4,b5,b7,c,c3,c4,c6,f,g2,h,h5,q,r,t,x,y]};{linarith only[a8,f]}}};{rcases x with x|x;{linarith only[A,C,E,J,K,N,W,a6,a8,b4,b7,c,d6,d7,e5,k6,n,p,t,x,y]};{rcases a4 with a4|a4<;>linarith only[A,C,E,I,J,M,N,P,U,W,a2,a4,a8,b4,b7,c,c3,c4,d1,e5,e9,g2,h3,h5,h6,h8,q,x,y]}}}}
           ·linarith only[A,E,F,I,J,L,M,P,S,U,W,a1,b4,c,c3,e4,h,j9,m0,n,p,q,r,t,y]
          {rcases j9 with j9|j9;{rcases c0 with c0|c0;{rcases V with V|V;{rcases f8 with f8|f8;{rcases e5 with e5|e5;{rcases f with f|f|f;{linarith only[D,c2,d3,e5,f,f8,t,y]};{rcases e2 with e2|e2<;>linarith only[B,D,E,F,G,J,N,P,S,a1,b0,b4,c,c0,c2,c3,c4,d2,e2,e3,e5,f,f8,h,h8,r,t,y]};{linarith only[B,G,J,N,P,S,U,a3,b0,b4,c,c0,c3,d2,e5,f,f8,h,n,q,r]}};{linarith only[A,B,E,J,K,P,S,W,a6,b4,b5,c,c0,c2,c3,d2,e5,h,n,p,q,r,t,y]}};{rcases x with x|x;{rcases Q with Q|Q;{rcases j4 with j4|j4;{linarith only[K,M,P,Q,S,X,a8,b4,c,c3,d2,d3,d6,f7,f8,h,j4,p,r,x]};{rcases f with f|f|f<;>linarith only[A,B,F,G,J,K,N,P,Q,S,a8,b4,c,c0,c3,c4,d2,d3,d6,e3,f,f0,f8,h,j4,n,p,q,r,x]}};{linarith only[B,G,I,N,P,Q,U,b0,b4,b6,c,c0,c3,d2,e0,f8,g6,h,n,q,r,x]}};{linarith only[B,D,P,V,W,a1,a2,a3,b0,b4,b5,c,c0,c3,d2,h,h2,n,q,r,x,y]}}};{linarith only[B,D,E,I,L,M,P,V,a0,b0,b4,b6,c,c0,c3,d2,f5,h,j9,m8,q,r,t]}};{rcases j with j|j<;>linarith only[C,D,F,I,J,L,P,S,a0,a8,b0,b4,c,c0,c3,d7,g0,g8,h,j,j9,n,q,r]}};{linarith only[A,C,E,F,I,J,L,M,P,S,U,W,b4,c,c3,e4,h,j9,m0,n,p,q,r,t,y]}}
         {rcases a4 with a4|a4;{rcases j with j|j<;>linarith only[A,C,D,F,I,J,L,S,a0,a1,a4,b0,b6,c,d1,d7,e4,g0,h,h6,j,j6,n,p,q,r,t]};{linarith only[a4,h6,j6]}}
        ·linarith only[C,E,F,J,M,N,P,S,W,a6,b0,b4,c,c3,e3,g0,h,h5,n,p,p3,r,t,y]
    ·rcases b2 with b2|b2
     ·rcases a7 with a7|a7
      ·rcases d9 with d9|d9
       ·linarith only[D,F,G,J,S,U,X,a3,a6,a9,b2,b5,c,c2,d1,d9,h,n,p,q,r,t,u,y]
       ·rcases V with V|V
        ·rcases a4 with a4|a4
         ·rcases d5 with d5|d5
          ·linarith only[G,U,a7,d0,d3,d5,e0,g1]
          ·rcases a5 with a5|a5
           {rcases e7 with e7|e7;{linarith only[B,G,K,N,a2,a4,a5,a7,b2,c,c4,d1,d6,d9,e7,f5,h,h2,n,p,q,t,u]};{rcases k9 with k9|k9;{rcases f with f|f|f;{linarith only[e7,f]};{rcases j5 with j5|j5<;>linarith only[A,B,D,E,G,K,U,a2,a4,a5,b2,b5,c,c2,d1,d9,e7,f,h,j5,k9,p,q,r,t,u,y]};{linarith only[B,G,K,N,U,a2,a3,a4,a5,a6,b9,c,d1,f,h,k9,n,p,q,r]}};{linarith only[A,B,D,K,N,U,W,a2,a3,a4,a5,a7,b2,c,d1,d9,e7,h,k9,n,p,q,r,u,y]}}}
           ·rcases f2 with f2|f2
            {rcases x with x|x;{rcases f with f|f|f;{linarith only[A,F,G,K,N,a2,a4,a5,a7,b2,c,c4,d1,d6,d9,e9,f,f2,n,p,t,u]};{rcases e7 with e7|e7;{linarith only[A,F,G,J,K,a2,a4,a5,a7,b5,c,c4,d1,d6,d9,e7,f,f2,p,q,t,u]};{rcases e2 with e2|e2<;>linarith only[D,E,F,G,K,N,S,U,a1,a4,a6,a7,c,c2,d1,d9,e2,e7,f,f2,h,h8,p,q,r,t,u,x,y]}};{linarith only[G,J,K,N,S,U,a3,a4,a6,c,d1,d6,d9,f,f2,h,n,p,r,u,x]}};{linarith only[F,G,J,N,U,V,W,X,a1,a2,a5,a6,a7,a9,c,e9,f2,n,p,q,u,x,y]}}
            {rcases Q with Q|Q;{rcases h9 with h9|h9;{rcases f1 with f1|f1;{rcases g4 with g4|g4;{rcases b8 with b8|b8<;>linarith only[F,J,M,N,P,Q,S,V,W,X,a1,a7,b2,b8,c,d3,f0,f1,g4,h,h3,h9,n,p,q,r,y]};{rcases f6 with f6|f6<;>linarith only[F,J,M,P,Q,S,X,b2,b5,c,d3,f0,f1,f2,f6,g4,h,h3,h9,n,p,q,r]}};{rcases b8 with b8|b8<;>linarith only[B,F,G,J,M,N,Q,S,V,W,X,a0,a1,a7,b2,b8,c,d3,e3,f0,f1,h,h9,n,p,r,y]}};{rcases f with f|f|f<;>linarith only[A,F,G,I,J,K,M,N,P,Q,S,V,W,a1,a2,a5,a7,a9,c,c4,d9,f,f2,h,h9,n,p,q,r,u,y]}};{rcases c8 with c8|c8;{rcases f with f|f|f;{linarith only[Q,f,t]};{rcases c1 with c1|c1|c1;{linarith only[A,a2,a5,b2,c1,e9,f]};{linarith only[A,a2,a5,b2,c1,c8,e9,f2]};{rcases h0 with h0|h0;{linarith only[b2,f2,h0]};{rcases e6 with e6|e6;{rcases x with x|x<;>linarith only[A,D,E,F,G,I,K,P,U,W,a7,b2,c,d5,d9,e6,f,h,h0,p,t,u,x,y]};{linarith only[C,F,Q,S,V,W,a1,a7,a9,b5,b6,c,c1,d5,e3,e6,f,h,h0,r,u,y]}}}};{linarith only[G,I,N,Q,S,U,V,W,a1,a3,a7,a9,c,c8,f,f2,h,k5,n,p,r,u,y]}};{linarith only[G,I,N,Q,S,U,V,W,X,a1,a3,a7,a9,c,c8,f2,h,n,p,q,r,u,y]}}}
         ·rcases d5 with d5|d5
          ·linarith only[G,U,a7,d0,d3,d5,e0,g1]
          ·rcases a5 with a5|a5
           {rcases e7 with e7|e7;{linarith only[B,G,K,N,P,a2,a4,a5,a7,b2,c,c4,d6,d9,e7,e9,f5,h2,n,p,q,t,u]};{rcases f with f|f|f;{linarith only[e7,f]};{rcases e6 with e6|e6<;>linarith only[B,D,E,G,P,U,X,a2,a4,a5,a6,b2,b5,c,c2,d5,d9,e6,e7,f,h,p,q,r,t,u,y]};{rcases x with x|x<;>linarith only[B,D,G,I,J,K,N,P,S,U,V,W,a1,a2,a3,a4,a5,a6,a7,a9,b2,c,d6,d9,e7,f,h,n,p,q,r,u,x,y]}}}
           ·rcases f2 with f2|f2
            {rcases x with x|x;{rcases f with f|f|f;{linarith only[A,F,G,K,N,P,a2,a4,a5,a7,b2,c,c4,d6,d9,e9,f,f2,n,p,t,u]};{rcases k7 with k7|k7;{linarith only[A,F,J,K,P,S,a4,a7,b5,c,d9,e3,f,f2,h,k7,p,r,u,x]};{rcases e2 with e2|e2<;>linarith only[E,F,G,K,N,P,S,U,a1,a4,a6,a7,c,c2,d9,e2,f,f2,h,h8,k7,p,q,r,t,u,x,y]}};{linarith only[G,J,K,N,P,S,U,a3,a4,a6,c,d6,d9,f,f2,h,n,p,r,u,x]}};{linarith only[F,G,J,N,U,V,W,X,a1,a2,a5,a6,a7,a9,c,e9,f2,n,p,q,u,x,y]}}
            {rcases Q with Q|Q;{rcases h9 with h9|h9;{rcases f1 with f1|f1;{rcases g4 with g4|g4;{rcases b8 with b8|b8<;>linarith only[F,J,M,N,P,Q,S,V,W,X,a1,a7,b2,b8,c,d3,f0,f1,g4,h,h3,h9,n,p,q,r,y]};{rcases f6 with f6|f6<;>linarith only[F,J,M,P,Q,S,X,b2,b5,c,d3,f0,f1,f2,f6,g4,h,h3,h9,n,p,q,r]}};{rcases b8 with b8|b8<;>linarith only[B,F,G,J,M,N,Q,S,V,W,X,a0,a1,a7,b2,b8,c,d3,e3,f0,f1,h,h9,n,p,r,y]}};{rcases f with f|f|f<;>linarith only[A,F,G,I,J,K,M,N,P,Q,S,V,W,a1,a2,a5,a7,a9,c,c4,d9,f,f2,h,h9,n,p,q,r,u,y]}};{rcases c8 with c8|c8;{rcases f with f|f|f;{linarith only[Q,f,t]};{rcases c1 with c1|c1|c1;{linarith only[A,a2,a5,b2,c1,e9,f]};{linarith only[A,a2,a5,b2,c1,c8,e9,f2]};{rcases h0 with h0|h0;{linarith only[b2,f2,h0]};{rcases e6 with e6|e6;{rcases x with x|x<;>linarith only[A,D,E,F,G,I,K,P,U,W,a7,b2,c,d5,d9,e6,f,h,h0,p,t,u,x,y]};{linarith only[C,F,Q,S,V,W,a1,a7,a9,b5,b6,c,c1,d5,e3,e6,f,h,h0,r,u,y]}}}};{linarith only[G,I,N,Q,S,U,V,W,a1,a3,a7,a9,c,c8,f,f2,h,k5,n,p,r,u,y]}};{linarith only[G,I,N,Q,S,U,V,W,X,a1,a3,a7,a9,c,c8,f2,h,n,p,q,r,u,y]}}}
        ·rcases k9 with k9|k9<;>linarith only[D,E,F,G,I,M,N,U,V,W,X,a6,a7,a9,b5,b9,c,c4,e3,h,k9,n,p,t,u,y]
      ·rcases d9 with d9|d9
       ·linarith only[D,F,G,N,S,U,X,a3,a6,a7,a9,b2,c,c2,d1,d9,h,n,p,q,r,t,u,y]
       ·rcases c6 with c6|c6
        ·rcases h5 with h5|h5
         ·rcases l9 with l9|l9
          ·rcases b0 with b0|b0
           ·rcases j with j|j<;>linarith only[A,E,F,G,I,J,L,P,U,W,a0,b0,b2,b6,b9,c,d6,d9,f5,g0,h,j,n,q,t,u,y]
           ·rcases j with j|j
            {rcases a5 with a5|a5;{linarith only[B,D,E,F,G,L,P,U,a0,a2,a5,a6,b0,b2,c,c2,c6,d9,h,j,n,r,t,u,y]};{rcases b7 with b7|b7|b7;{linarith only[A,E,I,J,L,P,W,a0,a2,a5,b2,b6,b7,c,d0,d7,d9,e9,j,n,t,u,y]};{linarith only[A,D,E,F,G,I,L,M,a0,a2,a5,a9,b2,b6,b7,c,e9,g0,j,n,t,u,y]};{rcases f with f|f|f;{linarith only[A,E,I,J,L,M,P,a0,a2,a5,a7,b2,b7,c,c6,d9,e9,f,j,n,t,u]};{rcases V with V|V;{rcases n6 with n6|n6;{rcases e2 with e2|e2<;>linarith only[A,E,F,G,I,J,N,V,W,a0,a1,a2,a5,a7,a9,b7,c,c2,c6,e2,f,j,n6,t,u,y]};{linarith only[A,E,F,I,L,P,U,V,W,a0,b2,b6,b7,c,d9,e4,f,g6,h,j,n6,p,u,y]}};{linarith only[A,E,F,G,I,J,L,U,V,W,a0,a9,b6,b7,c,c6,f,h,j,t,u,y]}};{linarith only[D,E,G,I,J,N,P,a0,a1,a7,a9,b0,b6,c,c6,d9,f,h,j,n,t,u]}}}}
            {rcases V with V|V;{rcases d4 with d4|d4;{rcases c9 with c9|c9;{rcases k4 with k4|k4;{rcases x with x|x;{linarith only[D,E,F,L,P,S,a6,b0,b2,c,c2,c6,d4,d9,e3,h,j,n,r,t,u,x,y]};{rcases f with f|f|f<;>linarith only[A,D,E,F,G,I,J,K,L,P,U,V,W,a1,a7,b0,b2,c,c9,d9,e4,f,f5,g1,g5,h,j,k4,n,p,q,t,u,x,y]}};{linarith only[A,D,E,G,I,J,P,U,V,a1,a7,c,c6,d9,g1,g9,h,k4,n,p,q,u]}};{linarith only[D,G,I,L,P,V,W,a1,a3,a7,b0,b9,c,c9,h2,h3,j,l9,n,q,u,y]}};{linarith only[D,F,G,I,L,U,V,W,a7,b0,b2,b6,c,c6,d4,g0,h,j,n,q,y]}};{rcases j4 with j4|j4;{linarith only[D,E,G,I,L,P,U,V,W,a7,b0,b6,c,c6,h3,j,j4,l9,n,q,t,u,y]};{rcases f with f|f|f;{linarith only[D,E,F,L,M,P,V,W,a7,a9,c,c6,e4,f,h,h3,h5,j,l9,n,p,q,t,u,y]};{linarith only[D,E,F,I,L,P,V,W,a1,a7,b0,b6,c,c6,f,h3,j,l9,q,t,u,y]};{rcases c9 with c9|c9<;>linarith only[D,E,G,I,J,L,M,V,a1,a7,a9,b0,b6,c,c6,c9,f,h,j,j4,n,q,t,u]}}}}
          ·linarith only[G,a9,d1,h,j6,l9]
         ·linarith only[D,E,F,G,J,M,N,X,a6,a7,a9,b9,c,f0,h,h5,n,p,q,u]
        ·rcases h5 with h5|h5
         ·rcases a8 with a8|a8
          ·rcases b3 with b3|b3
           ·linarith only[a8,b3,e0,g6,n]
           ·rcases c5 with c5|c5
            ·rcases l0 with l0|l0
             {rcases h4 with h4|h4;{rcases V with V|V;{rcases b8 with b8|b8;{rcases Q with Q|Q;{rcases e2 with e2|e2;{linarith only[E,Q,W,a8,b2,e2,n,t,y]};{rcases f with f|f|f<;>linarith only[A,D,F,G,J,K,Q,a7,a8,a9,b2,b8,b9,c,c4,e2,f,g0,h,h4,h5,p,u]}};{linarith only[E,F,G,I,N,P,Q,U,V,W,X,b2,b3,b6,b9,c,d9,h,h4,p,q,u,y]}};{linarith only[F,G,M,N,V,W,X,a1,a7,a9,b8,b9,c,d3,f0,h,h4,n,p,q,u,y]}};{linarith only[D,E,F,G,M,N,U,V,X,a0,a9,c,c4,c5,d1,e3,h,h4,h5,l0,n,p,u]}};{rcases d5 with d5|d5;{linarith only[D,G,U,d3,d5,e0,g1]};{rcases b8 with b8|b8;{rcases x with x|x;{rcases Q with Q|Q;{linarith only[A,D,E,F,K,N,P,Q,a7,b8,c,c6,d9,e3,h,h4,n,p,u,x]};{rcases h7 with h7|h7;{linarith only[B,E,F,P,Q,U,W,X,a3,a6,a7,b3,b5,c,d9,h,h7,m2,p,q,t,u,x,y]};{rcases j5 with j5|j5<;>linarith only[C,D,E,F,G,K,N,Q,S,U,a6,b2,c,c2,c5,d1,d9,g8,h,h7,j5,n,p,q,r,t,u,x,y]}}};{rcases k0 with k0|k0;{rcases j with j|j;{rcases f with f|f|f<;>linarith only[A,C,D,E,F,G,I,J,K,L,N,a0,a1,a7,a8,a9,b6,b8,c,d5,e4,f,h,h4,j,k0,n,p,t,u,x]};{linarith only[j,l0,x]}};{linarith only[a8,k0,q,x]}}};{rcases j with j|j<;>linarith only[C,D,E,F,J,L,M,P,S,X,a0,a7,a9,b8,b9,c,c6,d3,d9,e4,f0,h,j,l0,n,p,q,r,u]}}}}
             {rcases f with f|f|f;{linarith only[A,E,G,K,L,M,W,X,a8,a9,b5,c,c4,d3,e3,f,h,l0,n,p,t,u,y]};{rcases e8 with e8|e8;{rcases j with j|j;{linarith only[A,C,E,F,I,N,W,a0,a1,a9,c,d1,d3,d9,e4,e8,f,h,j,l0,p,t,u,y]};{rcases V with V|V<;>linarith only[A,C,E,G,I,J,L,S,U,V,W,a1,a8,a9,b6,c,d9,e3,e4,e8,f,h,j,l0,p,q,r,t,u,y]}};{linarith only[D,E,F,G,I,J,L,M,a1,a7,a9,c,e4,e8,f,h,h5,l0,p,q,t,u]}};{linarith only[a8,f]}}
            {rcases f with f|f|f;{linarith only[A,E,F,K,M,N,P,W,a7,b3,b9,c,c4,c5,c6,f,n,p,q,t,y]};{rcases x with x|x<;>linarith only[A,D,E,F,K,M,P,S,U,W,X,a7,b2,b5,b9,c,c2,c4,c5,c6,d9,f,h,h5,p,q,r,u,x,y]};{linarith only[a8,f]}}
          {rcases j with j|j;{linarith only[F,a0,a8,j]};{rcases j2 with j2|j2;{linarith only[A,G,I,J,L,P,U,b2,b6,c,d6,d9,f5,g0,h,j,j2,q,u]};{rcases b0 with b0|b0;{linarith only[b0,j2]};{rcases x with x|x;{linarith only[D,E,F,G,L,P,S,U,a6,b0,b2,c,c2,c6,d9,h,j,n,q,r,t,u,x,y]};{rcases k0 with k0|k0;{rcases e1 with e1|e1;{linarith only[D,E,G,I,L,a1,a7,a9,b0,b6,c,e1,h,j,j2,k0,n,q,t,u,x]};{rcases e6 with e6|e6;{linarith only[A,G,I,L,P,U,a1,a6,c,d9,e1,e4,e6,h,j,j2,k0,p,q,t,u,x]};{rcases f with f|f|f;{linarith only[A,D,E,G,K,L,M,X,a7,a9,c,f,h,j,j2,k0,n,p,q,t,u,x]};{linarith only[D,E,F,G,L,M,W,a1,a7,a9,b0,b6,c,e6,f,h,j,q,t,u,x,y]};{rcases b3 with b3|b3;{linarith only[b3,e1,n]};{rcases f1 with f1|f1;{rcases c0 with c0|c0<;>linarith only[B,D,E,L,M,P,a1,a7,b0,b3,b6,c,c0,e6,f,f1,g8,h3,j,k0,n,q,t,x]};{linarith only[B,D,E,G,L,M,W,a7,b0,b3,b6,c,e6,f,f1,h,j,n,q,t,y]}}}}}};{linarith only[D,G,I,L,S,a1,a3,a7,a9,b0,c,c6,f5,h,j,k0,n,q,r,t,u,x]}}}}}}
         ·linarith only[C,D,E,F,J,M,N,X,a6,a7,a9,b9,c,e3,f0,h,h5,n,p,u]
     {rcases c7 with c7|c7;{rcases Q with Q|Q;{rcases m5 with m5|m5;{rcases c5 with c5|c5;{rcases e7 with e7|e7;{rcases j0 with j0|j0<;>linarith only[F,G,J,K,Q,S,X,a3,a9,b2,c,c4,c5,c7,d1,d3,e7,f7,g5,h,j0,m5,n,p,r,u]};{linarith only[D,Q,b2,c2,c7,e7,m5,y]}};{linarith only[D,M,P,Q,U,c2,c4,c5,c7,y]}};{linarith only[A,F,G,K,Q,S,U,X,a9,b5,c,c7,d3,f7,h,m5,p,q,r,u]}};{linarith only[E,F,G,I,N,Q,S,U,X,a9,b2,b6,b9,c,g6,h,n,p,q,r,u]}};{linarith only[A,C,E,F,K,M,N,S,a9,b2,c,c7,d6,f0,g1,h,n,p,q,r,u]}}
   ·rcases d2 with d2|d2
    ·linarith only[E,S,W,d2,f0,t,y]
    ·rcases V with V|V
     ·rcases d4 with d4|d4
      ·rcases c3 with c3|c3
       ·rcases G with G|G<;>linarith only[G,c3,d1,d2,h,k6,r]
       ·rcases c0 with c0|c0
        {rcases f3 with f3|f3;{rcases f8 with f8|f8;{rcases j with j|j;{linarith only[F,a0,f3,j]};{rcases b3 with b3|b3<;>linarith only[B,D,E,F,J,L,P,S,a1,a3,b3,b4,c,c0,c2,c3,d2,d7,f8,g1,g9,h,h2,j,n,p,q,r,t,y]}};{rcases x with x|x;{rcases m3 with m3|m3;{linarith only[A,B,E,K,M,P,S,X,b4,c,c0,c3,d3,d4,d6,f3,f8,g6,m3,p,r,x]};{rcases f with f|f|f<;>linarith only[A,B,E,F,K,P,S,a2,b4,b5,c,c0,c3,c4,d0,d3,d6,f,f0,f3,f8,g6,h,m3,n,p,p2,q,r,x]}};{linarith only[B,D,E,K,P,U,V,W,a3,b4,b5,c,c0,c3,d2,f5,h,h2,n,p,p2,q,r,x,y]}}};{linarith only[B,D,E,K,P,a2,a3,b4,b5,c,c0,c2,c3,c4,d0,d2,f3,f7,h,n,p,p2,r,t,y]}}
        {rcases g7 with g7|g7;{rcases f4 with f4|f4;{rcases Q with Q|Q;{rcases e5 with e5|e5;{linarith only[A,M,N,P,Q,X,a2,b4,c,c0,c3,d3,d4,e5,e9,f7,g8,p]};{rcases x with x|x<;>linarith only[A,C,D,F,K,N,P,Q,S,V,W,X,a1,a6,b4,c,c0,c3,d2,d4,d7,e0,e5,f0,f4,g5,g8,h,j1,n,p,q,r,x,y]}};{rcases x with x|x<;>linarith only[C,D,E,F,P,Q,S,V,W,a1,a6,b4,b5,c,c2,c3,d2,d4,e3,f4,h,j1,k5,n,p,r,t,x,y]}};{rcases c1 with c1|c1|c1;{linarith only[A,E,M,P,U,c1,c2,c3,c4,d4,e9,f0,f4,g7,k1,r,y]};{linarith only[A,c0,c1,d4,e9,g8]};{rcases j4 with j4|j4;{linarith only[I,M,N,P,U,a2,b4,c,c0,c1,c2,c3,c4,d4,d7,e0,f4,g7,g8,h,j4,k1,n,r,y]};{rcases x with x|x<;>linarith only[A,C,D,E,F,J,K,N,P,V,W,a1,a2,a6,a9,b4,b5,b9,c,c0,c1,c3,d2,d4,e3,e4,e9,f0,g8,h,j4,n,p,r,u,x,y]}}}};{linarith only[C,E,J,K,P,S,V,X,a1,a6,a9,b4,b5,c,c0,c3,d2,g7,g8,h,h2,n,p,r,u]}}
      ·linarith only[C,D,E,F,I,K,N,V,W,X,a1,a6,b9,c,d4,d6,d7,h,n,p,y]
     ·rcases b0 with b0|b0
      ·linarith only[A,C,D,E,I,J,M,N,V,b0,b6,c,d6,e3,f5,g0,n,t]
      ·rcases b7 with b7|b7|b7
       ·linarith only[A,C,D,E,I,J,M,V,b5,b6,b7,c,d6,e3,f5,g0,n,t]
       ·rcases d8 with d8|d8
        {rcases x with x|x;{linarith only[C,D,I,M,N,S,V,b0,b9,c,d6,d7,d8,e0,h,h2,n,r,t,x]};{rcases c7 with c7|c7;{linarith only[C,D,I,S,U,W,a9,b0,b5,b6,c,c7,d2,d8,e3,h,n,r,t,u,x,y]};{rcases b3 with b3|b3;{linarith only[C,M,U,a3,b3,c7,n]};{rcases j with j|j;{linarith only[A,C,D,E,J,M,a0,a6,a9,b5,b7,c,d8,e0,f0,h,j,n,t,u,x,y]};{rcases h1 with h1|h1;{rcases c8 with c8|c8;{linarith only[A,C,D,E,J,L,M,a6,b3,b7,b9,c,c8,d8,g1,g9,j,p,t,x,y]};{rcases a8 with a8|a8;{linarith only[a8,c8,q]};{rcases g3 with g3|g3;{rcases f with f|f|f<;>linarith only[A,C,D,E,J,M,N,S,X,a0,a6,a8,a9,b9,c,c8,d2,d8,f,g3,g8,h,h1,p,q,r,t,u]};{linarith only[B,C,E,J,L,M,S,W,a3,a6,a9,b0,b3,c,c8,d2,g3,h,j,q,r,t,u,y]}}}};{linarith only[C,D,E,J,L,M,S,a1,a6,a9,c,d8,g1,g9,h,h1,m0,n,p,q,r,t,u]}}}}}}
        {rcases f6 with f6|f6;{rcases d4 with d4|d4;{rcases f with f|f|f;{linarith only[D,M,V,a6,f,f6,t]};{linarith only[A,D,E,M,V,a6,b7,d4,e3,e9,f,f6,t,y]};{rcases n2 with n2|n2;{linarith only[S,a1,a3,a6,d4,d8,e9,f,f6,g1,n,n2,r,t]};{rcases x with x|x;{linarith only[D,E,M,S,V,d4,f,m8,n2,r,t,x]};{rcases l1 with l1|l1;{rcases j with j|j<;>linarith only[A,C,D,E,L,M,N,S,W,a0,a1,a6,a9,b0,b7,b9,c,d2,d4,e3,e9,f,f6,h,j,l1,n,r,u,x,y]};{linarith only[C,D,M,U,a6,f6,l1,t]}}}}};{linarith only[C,D,E,I,M,N,W,a1,b0,b6,b9,c,d4,d6,d8,e3,h,n,t,y]}};{rcases j7 with j7|j7;{rcases c8 with c8|c8;{rcases j with j|j<;>linarith only[A,C,D,E,J,L,M,V,W,a0,a9,b5,b7,b9,c,c8,d2,d3,d8,e4,f6,h,j,n,p,r,t,u,y]};{linarith only[C,D,N,S,W,a1,a3,a9,b0,c,c8,d1,d2,d3,e3,f6,h,j7,n,r,t,u,y]}};{rcases j with j|j;{linarith only[A,D,E,J,M,N,P,a0,a3,b7,c,c4,d3,d8,f5,f6,h,j,j7,m2,t,u,y]};{rcases g3 with g3|g3<;>linarith only[B,C,D,E,J,L,M,P,S,U,V,W,a2,a3,a6,a9,b0,c,d2,d3,d8,e3,f6,g3,g8,h,j,j7,n,r,t,u,y]}}}}
       ·rcases d8 with d8|d8
        {rcases a8 with a8|a8;{linarith only[E,V,a8,d8,f0,h8,t]};{rcases h1 with h1|h1;{rcases f with f|f|f;{rcases c8 with c8|c8;{linarith only[E,V,a8,c8,d8,f0,h8,t]};{rcases n7 with n7|n7<;>linarith only[A,C,D,E,J,L,M,S,X,a0,a2,a3,a6,a9,b0,c,c8,d2,d3,d8,e0,f,g0,g1,g5,h,n,n7,p,q,r,t,u]}};{linarith only[E,V,d8,f,f0,h8,t]};{rcases c8 with c8|c8;{linarith only[E,V,a8,c8,d8,f,f0,t]};{rcases g3 with g3|g3;{linarith only[A,C,D,E,J,M,N,S,X,a0,a6,a8,a9,c,d8,f,g3,g8,h,h1,p,r,u]};{rcases p1 with p1|p1;{rcases b3 with b3|b3<;>linarith only[B,C,D,E,I,J,M,N,S,U,a3,a6,a9,b0,b3,b9,c,c8,d2,f,g3,g8,h,n,p1,q,r,u]};{linarith only[B,C,E,I,J,L,M,S,V,W,a0,a3,a9,b0,c,d2,f5,h,p1,q,r,t,u,y]}}}}};{linarith only[C,D,E,L,M,S,U,W,a6,a9,c,d8,g1,g9,h,h1,m0,n,p,q,r,t,u,y]}}}
        {rcases k2 with k2|k2;{rcases c8 with c8|c8;{rcases a8 with a8|a8;{rcases c5 with c5|c5;{rcases j with j|j<;>linarith only[A,C,E,I,J,L,M,N,V,W,a0,a8,b6,b7,b9,c,c5,d1,d8,j,k2,t,y]};{linarith only[E,M,P,U,V,a2,a6,a8,a9,b0,b5,c,c4,c5,c8,d2,d8,h,h8,r,t,u]}};{rcases j with j|j<;>linarith only[F,L,a0,a8,j,k2]}};{linarith only[N,c8,k2]}};{rcases k7 with k7|k7;{linarith only[A,C,D,E,I,J,M,V,a9,b6,b7,c,h,k2,k7,n,q,t,u]};{rcases m9 with m9|m9;{linarith only[A,C,E,I,J,M,V,W,a9,b6,b7,c,d8,h,h8,k2,m9,q,t,u,y]};{rcases x with x|x;{linarith only[A,C,D,I,M,S,V,a3,b7,c,d7,e3,g0,h,k2,m9,n,r,t,x]};{rcases h1 with h1|h1;{rcases c9 with c9|c9;{linarith only[A,C,D,E,I,L,M,S,W,a9,b7,c,c9,d2,d8,h,h1,n,r,t,u,x,y]};{rcases a8 with a8|a8;{linarith only[A,C,E,J,M,U,W,a8,b7,d8,h8,k7,t,x,y]};{rcases j with j|j;{linarith only[A,C,E,I,M,U,W,a0,a8,b9,c,d2,d8,e4,h,j,k2,k7,p,r,t,x,y]};{rcases a4 with a4|a4;{linarith only[C,E,I,J,M,S,W,a1,a4,a9,b0,c,c9,d1,h,j,k2,n,q,r,t,u,x,y]};{rcases p0 with p0|p0;{linarith only[C,E,J,M,S,U,W,a3,c9,d8,h,j,n,p0,q,r,t,y]};{rcases l1 with l1|l1;{linarith only[C,D,M,S,W,a1,a3,a6,a9,b0,c,c9,d2,h,j,k2,l1,n,q,r,u,x,y]};{rcases g3 with g3|g3<;>linarith only[B,C,D,E,J,M,S,U,W,a0,a3,a4,a6,a9,b0,c,c9,d8,e9,g3,g8,h,h1,j,k2,l1,n,p0,q,r,t,u,y]}}}}}}};{linarith only[C,D,E,L,M,S,W,a1,a6,a9,c,d8,g1,g9,h,h1,m0,n,p,q,r,t,u,y]}}}}}}
  ·rcases c5 with c5|c5
   ·rcases x with x|x
    {rcases h7 with h7|h7;{rcases h0 with h0|h0;{rcases f with f|f|f;{rcases G with G|G<;>linarith only[B,F,G,K,N,S,a0,a3,a6,b5,c,c4,f,h,h7,n,p,q,r,t,u,x]};{linarith only[B,C,F,K,S,a0,a1,a3,a6,b5,c,d0,f,h,h7,p,q,r,t,u,x]};{linarith only[B,C,K,N,S,X,a3,a6,c,d0,f,g0,h,h0,h7,n,p,q,r,x]}};{linarith only[B,C,F,K,N,S,X,a0,c,d0,e0,f7,g6,h,h0,h7,n,p,q,r,u,x]}};{rcases b2 with b2|b2;{rcases d2 with d2|d2;{linarith only[C,D,F,S,a0,a1,a3,a6,b2,b5,c,c2,d2,g8,g9,h,h7,n,p,r,t,u,x,y]};{rcases c7 with c7|c7;{rcases Q with Q|Q;{linarith only[J,Q,b2,c7]};{rcases j8 with j8|j8;{linarith only[C,U,b2,c2,j8,t,x,y]};{rcases e6 with e6|e6<;>linarith only[B,C,D,F,N,Q,S,X,a0,a1,a6,b2,c,c5,d1,d2,d3,e6,h,j8,n,p,q,r,t,u,x]}}};{linarith only[B,C,F,K,N,S,a0,a6,c,c5,c7,d1,d2,f0,h,n,p,q,r,u,x]}}};{rcases g7 with g7|g7;{rcases b3 with b3|b3;{linarith only[b3,e0,g6,g7,n]};{rcases j with j|j<;>linarith only[A,B,C,F,I,L,S,X,a0,b2,b3,b6,c,d0,e4,g5,h,j,p,q,r,u]}};{linarith only[C,I,N,S,X,b2,b6,c,d0,d6,f5,f7,g0,g7,h,p,r,x]}}}}
    ·rcases a5 with a5|a5
     ·linarith only[B,C,I,J,N,X,a0,a1,a2,a3,a5,c,c5,d1,f5,h,n,p,q,r,t,u,x]
     ·rcases E with E|E
      ·rcases a7 with a7|a7
       {rcases a8 with a8|a8;{rcases j2 with j2|j2;{rcases b3 with b3|b3;{linarith only[a8,b3,e0,g6,n]};{rcases d5 with d5|d5;{linarith only[a1,d0,d3,d5,t]};{rcases e7 with e7|e7<;>rcases j with j|j<;>linarith only[A,B,C,D,F,I,J,L,M,W,X,a0,a2,a5,a8,b3,c,d0,d5,e7,g5,h,j,j2,p,q,t,u,y]}}};{rcases c1 with c1|c1|c1;{linarith only[c1,j2]};{linarith only[A,a2,a5,a8,c1,e3,e9,x]};{rcases d5 with d5|d5;{linarith only[C,U,d0,d3,d5]};{rcases Q with Q|Q;{rcases j with j|j<;>linarith only[A,B,C,F,I,J,L,M,Q,X,a0,a2,a5,a7,a8,c,h,j,j2,k5,n,p,q,u]};{rcases f with f|f|f;{linarith only[Q,f,t]};{rcases j with j|j<;>linarith only[B,C,F,I,J,L,a0,a7,c,c1,d0,d5,f,h,j,q,u]};{linarith only[a8,f]}}}}}};{rcases j with j|j;{linarith only[F,a0,a8,j]};{rcases c9 with c9|c9;{rcases V with V|V;{rcases g7 with g7|g7;{rcases b3 with b3|b3;{linarith only[b3,e0,g6,g7,n]};{rcases b2 with b2|b2;{rcases n5 with n5|n5;{linarith only[B,C,F,J,L,S,a1,a6,a7,b3,c,e4,g9,h,j,n5,p,q,r,t,u]};{rcases f with f|f|f<;>linarith only[A,B,C,F,I,J,K,L,S,V,W,X,a2,a5,a7,b2,b6,c,c9,e4,f,g7,h,j,n,n5,p,q,r,t,u,y]}};{linarith only[A,B,C,I,L,S,b2,b3,c,d0,e4,h,j,p,q,r,u]}}};{linarith only[B,C,I,J,L,S,U,V,W,a1,a3,a7,c,c9,g7,g9,h,n,p,q,r,u,y]}};{linarith only[A,B,C,D,I,L,U,V,a2,a5,a7,b6,c,c9,e4,j,n,p,q,t,u]}};{linarith only[B,C,D,I,L,S,U,W,X,a7,b6,c,c9,f5,h,j,n,p,q,r,t,u,y]}}}}
       ·rcases b8 with b8|b8
        ·rcases c1 with c1|c1|c1
         {rcases G with G|G;{linarith only[A,B,G,J,M,N,U,a0,a2,a5,b8,c,c1,e9,f5,h2,n,q,u,x]};{rcases V with V|V;{rcases e8 with e8|e8;{rcases j5 with j5|j5;{linarith only[A,G,U,a3,b6,c1,d0,e0,f5,g6,j5]};{rcases c7 with c7|c7;{rcases h4 with h4|h4;{rcases Q with Q|Q;{rcases j with j|j<;>linarith only[B,F,G,J,K,L,Q,X,a0,a2,a3,a5,c,c7,f7,g5,h,j,n,p,q,u]};{linarith only[B,F,G,I,M,N,Q,a0,a2,a5,c,c1,h4,j5,n,q,u]}};{linarith only[A,B,C,I,N,a0,a2,a3,a5,b6,c,c1,d1,e8,f5,h,h4,j5,q,u]}};{linarith only[A,B,C,K,M,a0,a2,a5,b5,b8,c,c1,c7,d1,e3,e8,h,h2,n,p,u]}}};{linarith only[A,B,G,I,J,M,U,V,W,a0,a1,a2,a5,b5,c,c1,e3,e8,h,n,u,x,y]}};{linarith only[A,B,D,E,G,I,M,V,W,a0,b5,b6,c,c1,h,m8,n,q,t,u,y]}}}
         ·linarith only[A,B,C,D,E,I,N,W,a0,a1,a2,a5,c,c1,c5,d1,e3,e9,f5,n,t,u,x,y]
         ·rcases G with G|G
          {rcases f9 with f9|f9;{linarith only[A,B,E,G,J,K,M,U,a0,a2,a5,a7,b8,c,e9,f9,h3,n,p,q,u,x]};{rcases j with j|j<;>linarith only[A,B,D,E,F,G,I,J,L,M,U,W,a0,a1,a2,a5,a7,c,c1,e4,f9,h,j,j6,n,p,q,t,u,x,y]}}
          {rcases k4 with k4|k4;{rcases j with j|j;{rcases a8 with a8|a8;{rcases e8 with e8|e8;{rcases k8 with k8|k8;{linarith only[B,F,G,I,N,X,a0,a2,a5,b6,c,d0,f7,g5,j,k8,n,p,u]};{rcases f with f|f|f;{linarith only[A,B,C,N,X,a0,a2,a5,c,d1,e8,f,g5,h,j,k8,n,p,t,u]};{rcases j3 with j3|j3<;>linarith only[B,D,E,F,G,I,J,N,U,a0,a7,b6,c,c1,e0,f,g1,h,j,j3,u]};{linarith only[a8,f]}}};{linarith only[A,B,E,F,G,I,M,N,U,W,a0,a1,c,e4,e8,h,j,n,p,t,u,x,y]}};{linarith only[F,a0,a8,j]}};{rcases c9 with c9|c9;{rcases e8 with e8|e8;{rcases b3 with b3|b3;{linarith only[B,D,G,I,L,W,a1,a2,a5,a7,b3,b6,c,c1,c9,d0,e0,k4,n,t,u,y]};{rcases b2 with b2|b2;{rcases f with f|f|f;{linarith only[A,B,C,K,L,X,a2,a5,b2,b8,c,c9,d1,e3,e8,e9,f,k4,n,p,t,u]};{rcases l5 with l5|l5<;>linarith only[A,B,D,E,F,G,I,J,L,a1,a2,a5,a7,b2,b6,c,c1,d0,e4,f,j,l5,p,q,t,u]};{linarith only[B,D,E,G,I,J,L,a1,a2,a5,a7,b3,b6,c,c1,c9,f,k4,n,t,u]}};{linarith only[A,B,D,F,G,I,K,L,S,b2,b3,b6,c,e4,g1,h,j,p,q,r,u]}}};{linarith only[A,B,E,G,I,J,L,a1,a7,b6,c,c9,e4,e8,h,j,n,p,q,t,u,x]}};{linarith only[B,D,E,G,I,J,L,a1,a2,a5,a7,b6,c,c1,c9,f5,j,n,q,t,u]}}};{linarith only[A,B,D,E,G,I,J,a0,a1,a7,b6,c,e3,g1,g9,h,k4,n,p,t,u]}}
        ·linarith only[A,B,C,D,E,F,J,M,N,X,a0,a7,b8,c,d3,e3,h,n,p,u]
      ·rcases j with j|j<;>linarith only[A,B,C,D,E,F,I,L,M,S,U,W,a0,a1,c,c5,d1,e4,h,j,k5,n,p,q,r,t,u,x,y]
   ·rcases h1 with h1|h1
    ·rcases e8 with e8|e8
     ·rcases a4 with a4|a4<;>linarith only[a4,c5,e8]
     ·rcases a4 with a4|a4
      ·linarith only[a4,c5]
      ·rcases a8 with a8|a8
       {rcases f with f|f|f;{rcases j with j|j<;>linarith only[A,B,F,K,L,M,P,W,X,a0,a4,a8,c,c4,c5,d7,e0,f,g5,h,j,n,p,q,t,u,y]};{rcases e2 with e2|e2;{linarith only[A,B,K,M,P,U,W,a0,a8,b5,c,c2,c4,c5,d7,e0,e2,e8,f,h,p,q,u,y]};{rcases f8 with f8|f8;{rcases x with x|x;{linarith only[B,D,F,J,K,N,P,S,a0,a3,a4,a6,c,c2,c5,e2,h,h8,p,q,r,t,u,x,y]};{rcases d8 with d8|d8<;>linarith only[A,B,C,D,J,K,N,P,S,U,W,a0,a6,a8,c,c5,d8,e2,e8,f8,h,h8,p,q,r,t,u,x,y]}};{linarith only[A,B,F,J,K,M,P,U,X,a0,a4,c,c5,d3,e2,f,f8,h,p,q,u]}}};{linarith only[a8,f]}}
       ·rcases E with E|E
        {rcases V with V|V;{rcases x with x|x;{rcases e5 with e5|e5<;>linarith only[A,B,D,E,F,K,M,P,S,U,a0,a4,a6,b5,c,c2,c4,c5,d3,e5,h,n,p,q,r,t,u,x,y]};{linarith only[A,B,D,E,F,K,N,P,S,U,V,W,a0,a1,c,c5,e8,h,n,p,q,r,u,x,y]}};{linarith only[A,B,E,F,K,M,N,P,S,U,V,W,X,a0,a4,c,c4,c5,h,n,p,q,r,u,y]}}
        ·rcases f2 with f2|f2
         ·rcases c0 with c0|c0
          {rcases f with f|f|f;{rcases j with j|j<;>linarith only[B,E,F,J,K,L,P,X,a0,a3,a8,c,c0,c4,c5,e0,f,g1,g5,h,j,n,p,q,t,u]};{linarith only[A,B,E,J,K,N,P,U,W,a0,a3,c,c0,c2,c4,c5,e8,f,h,p,q,u,y]};{linarith only[A,B,J,K,P,S,U,a0,a3,b5,c,c0,c5,e8,f,f2,h,n,p,q,r,u]}}
          {rcases x with x|x;{linarith only[F,S,a4,a8,c0,g8,r,x]};{rcases a5 with a5|a5;{linarith only[B,J,K,M,N,P,U,a0,a2,a3,a4,a5,c,c5,h,h2,n,p,q,r,u,x]};{rcases j with j|j;{linarith only[F,a0,a8,j]};{rcases c9 with c9|c9;{linarith only[A,B,C,E,L,M,W,a1,a4,a6,c,c9,e0,e4,e9,h1,n,p,q,t,u,x,y]};{rcases e7 with e7|e7;{linarith only[A,B,C,D,E,J,K,L,M,a3,c,c9,e7,e8,g5,h,j,n,p,q,t,u]};{rcases n9 with n9|n9;{linarith only[A,B,L,M,P,S,U,X,a0,a4,a6,c,d7,e0,e4,g1,j,m2,n,n9,p,q,r,u]};{rcases c1 with c1|c1|c1;{linarith only[A,D,I,L,P,W,b6,b9,c,c1,c5,e7,f2,f5,j,q,t,x,y]};{linarith only[A,B,I,J,L,P,U,a2,a3,a4,a5,c,c1,c5,e9,f5,j,n,q,u,x]};{rcases n8 with n8|n8;{rcases f with f|f|f;{linarith only[e7,f]};{linarith only[c9,f,j,q]};{rcases Q with Q|Q;{linarith only[A,B,C,D,K,L,M,Q,W,a3,a5,c,c1,c9,d1,e7,e8,h,j,k6,n,n8,p,q,u,y]};{rcases g3 with g3|g3;{rcases d8 with d8|d8<;>linarith only[A,C,D,E,L,M,N,Q,W,a0,a1,a6,a8,c,c1,c9,d8,e8,f,g3,g8,h,h1,j,n,q,t,u,y]};{rcases e1 with e1|e1<;>linarith only[B,C,D,E,L,M,P,Q,U,W,a1,a3,a6,c,c1,c5,c9,e1,e8,g3,h,j,n,q,t,u,x,y]}}}};{linarith only[A,B,K,L,M,P,U,X,a3,a4,a9,c,c1,c9,e9,j,n,n8,n9,p,p2,q,r,u]}}}}}}}}}
         ·linarith only[E,M,P,S,U,a4,c2,c4,c5,f0,f2,r,y]
    ·linarith only[B,C,D,J,L,M,S,a1,a3,a6,c,g1,g9,h,h1,m0,n,p,q,r,t,u]
 ·rcases b1 with b1|b1
  ·rcases f9 with f9|f9
   ·rcases G with G|G<;>linarith only[A,B,D,F,G,K,N,U,X,a3,b1,b5,b9,c,c2,d3,f9,g6,h,h3,n,p,q,r,t,y]
   ·rcases h6 with h6|h6
    ·rcases j7 with j7|j7
     ·rcases f3 with f3|f3
      ·rcases b8 with b8|b8
       ·rcases u with u|u
        ·rcases b7 with b7|b7|b7
         {rcases d5 with d5|d5;{linarith only[a1,d0,d3,d5,t]};{rcases Q with Q|Q;{rcases G with G|G<;>linarith only[A,D,F,G,K,Q,X,a9,b1,b5,b8,b9,c,c2,c4,d6,e9,f3,f7,g0,h,h3,h6,n,p,u,y]};{linarith only[A,C,F,I,Q,a9,b1,b5,b7,c,d0,d5,d6,f3,f9,h,j6,n,u]}}}
         ·rcases f1 with f1|f1
          {rcases f with f|f|f;{linarith only[A,F,K,N,P,X,b1,b8,c,d6,e9,f,f1,f3,f7,h3,h6,n,p,t]};{rcases c0 with c0|c0;{rcases j with j|j<;>linarith only[A,B,D,F,I,K,L,P,U,a0,b1,b7,c,c0,e0,e4,f,f1,f3,f9,g1,h,j,p,q,t,y]};{rcases e6 with e6|e6<;>linarith only[A,B,C,D,F,I,K,N,P,a1,a6,b1,b5,b7,b9,c,c0,c2,d3,d7,e3,e6,f,f1,f9,g8,h,p,q,r,t,y]}};{rcases c7 with c7|c7;{rcases l7 with l7|l7;{linarith only[B,C,K,N,a1,a6,b1,c,d0,d1,f,f1,f9,h,j6,l7,n,p,q,r,t]};{rcases V with V|V;{rcases d4 with d4|d4;{rcases f6 with f6|f6<;>linarith only[A,B,D,K,N,P,U,a3,b1,b5,b7,c,d3,d4,f,f1,f5,f6,f9,g5,h,l7,n,p,q,r,t,y]};{rcases a4 with a4|a4;{rcases Q with Q|Q;{linarith only[A,D,P,Q,X,b1,b7,b8,c,c4,c7,d6,e9,f,f1,f7,h3,h6,l7,p,q,y]};{rcases c1 with c1|c1|c1;{linarith only[A,I,P,Q,U,b1,b5,b6,c,c1,d4,d6,f,f1,f3,f9,h,l7,n]};{rcases e6 with e6|e6<;>linarith only[A,C,D,I,P,Q,U,V,a1,a4,a6,b1,b5,c,c1,c2,d1,d3,d4,d7,e6,f,f1,f9,h,l7,n,q,t,y]};{linarith only[A,b1,c1,d6,f,f3]}}};{linarith only[a4,d4]}}};{rcases b0 with b0|b0<;>linarith only[A,B,C,D,I,M,P,V,b0,b1,b5,b6,c,d6,d7,e0,f1,f5,f9,g0,h,n,q,r,t]}}};{linarith only[A,B,C,D,K,a3,a9,b1,b5,b7,b8,b9,c,c7,d1,f,h,j7,n,p,q,r,t,y]}}}
          {rcases j3 with j3|j3;{linarith only[a1,b6,d0,j3,t]};{rcases E with E|E;{rcases b3 with b3|b3;{linarith only[B,C,E,I,N,a0,a3,b1,b3,b7,c,d7,f1,f5,g1,h,j3,n,q,r,t,y]};{rcases c5 with c5|c5;{rcases g7 with g7|g7;{rcases j with j|j<;>linarith only[A,B,C,D,F,I,K,L,a0,b1,b3,b7,c,c5,d1,e4,f1,f3,g7,h,j,n,p,q,r,t,y]};{rcases f with f|f|f;{linarith only[A,C,K,N,X,b1,b3,b8,b9,c,f,f7,g7,n,p,q,t]};{linarith only[f,g7]};{rcases Q with Q|Q;{linarith only[A,C,K,N,Q,X,b1,b3,b8,b9,c,f,f7,n,p,q]};{rcases c8 with c8|c8<;>linarith only[A,B,C,D,Q,a6,b1,b3,b5,b7,b9,c,c8,f,f3,g7,h,h3,h6,q,r,t,y]}}}};{rcases c6 with c6|c6<;>linarith only[A,E,F,K,M,P,U,X,b1,b3,b7,b8,b9,c,c4,c5,c6,d6,g0,n,p,q,y]}}};{rcases c7 with c7|c7;{rcases d4 with d4|d4;{rcases c8 with c8|c8;{rcases G with G|G<;>linarith only[A,B,E,G,K,X,a0,b1,b7,b8,c,c4,c7,c8,d4,d6,e9,f1,f3,g6,p,t,y]};{linarith only[B,C,D,E,I,X,a0,a1,a3,b1,b5,c,c8,f1,f9,h,j3,j6,n,p,q,r,t]}};{linarith only[B,C,D,E,F,I,N,X,a0,a1,b1,c,d4,d7,f1,h,j3,n,p,q,r,t]}};{linarith only[A,B,C,D,E,K,a0,a9,b1,b5,b7,b8,c,c7,d1,f1,f9,h,j6,j7,n,p,q,r,t,y]}}}}
         ·linarith only[A,b1,b7,d6,f3,h8]
        ·rcases b7 with b7|b7|b7
         {rcases f6 with f6|f6;{rcases d5 with d5|d5;{linarith only[C,U,d0,d3,d5]};{rcases f with f|f|f;{linarith only[A,B,C,F,K,X,b1,b8,c,e3,f,f6,f7,g0,h,h3,h6,n,p,r,t]};{linarith only[A,C,I,K,N,b1,b7,b9,c,d5,d6,e0,f,f9,g6,h,j6,p,q]};{rcases n4 with n4|n4;{rcases Q with Q|Q<;>linarith only[A,B,C,I,M,N,Q,X,a0,b1,b7,b8,b9,c,d0,d5,d6,f,f3,f7,f9,g5,h,h3,h6,j6,n,n4,p,q,r,u]};{linarith only[A,C,K,a3,b1,b5,b7,b9,c,f,f6,n,n4,p,q]}}}};{linarith only[A,C,F,b1,b5,b7,b8,b9,c,d0,d6,f0,f3,f6,f9,h,j6,n]}}
         {rcases l6 with l6|l6;{rcases V with V|V;{rcases d5 with d5|d5;{linarith only[C,U,d0,d3,d5]};{rcases e1 with e1|e1;{linarith only[B,C,I,N,V,a0,a1,a3,b1,b7,c,d5,d7,e0,e1,h,n,q,r,u,y]};{rcases c8 with c8|c8;{rcases e2 with e2|e2;{rcases f with f|f|f;{linarith only[A,C,K,X,b1,b8,b9,c,c8,d6,e2,f,f3,f7,f9,h,j6,n,p,t]};{rcases l5 with l5|l5<;>linarith only[A,B,C,D,K,a0,a1,b1,b5,b8,c,c2,d5,d6,e0,e2,f,f3,f9,g6,h,j6,l5,l6,p,q,r,t,u,y]};{linarith only[c8,f,f3]}};{linarith only[A,B,C,D,F,K,a0,b1,b5,b7,b8,c,d0,e2,h,h8,l6,p,q,r,t,u,y]}};{linarith only[B,C,D,K,N,a0,a3,a6,b1,b7,c,c8,d0,e1,h,l6,n,p,q,r,t,u,y]}}}};{linarith only[B,C,D,I,M,N,V,X,a0,b1,b6,c,e0,f5,h,l6,m8,p,q,r,t,u]}};{rcases d5 with d5|d5;{linarith only[a1,d0,d3,d5,t]};{rcases a4 with a4|a4;{rcases j with j|j;{linarith only[F,a0,f3,j]};{rcases e6 with e6|e6;{rcases G with G|G<;>linarith only[C,D,G,I,U,a4,a6,c2,d1,e6,h,l6,t,y]};{linarith only[B,C,L,M,X,a4,b1,b5,c,d1,d5,e6,f5,g5,h,j,p,q,r,u]}}};{linarith only[a4,l6]}}}}
         ·linarith only[A,b1,b7,d6,f3,h8]
       ·linarith only[B,C,F,N,X,a3,a9,b1,b8,b9,c,d1,d3,e0,f0,g1,h,j7,n,p,q,r]
      ·linarith only[B,C,D,K,N,X,a3,b1,b9,c,c2,d0,d7,e0,f3,f7,h,n,p,r,t,y]
     ·rcases a4 with a4|a4<;>linarith only[A,B,F,K,N,P,U,X,a3,a4,b1,b9,c,c2,c4,e0,h,j7,m2,n,p,q,r,y]
    ·linarith only[B,C,D,F,I,K,N,X,b1,b9,c,c2,d0,d7,h,h6,j6,n,p,q,r,t,y]
  ·rcases e1 with e1|e1
   {rcases f with f|f|f;{linarith only[a3,b6,e1,f,f5,t]};{linarith only[e0,e1,f,g6]};{rcases x with x|x;{rcases k3 with k3|k3;{linarith only[B,C,I,N,S,X,a1,a3,b9,c,d0,e1,f,h,k3,n,p,q,r,t,x]};{rcases j with j|j;{linarith only[B,C,D,I,L,a0,a2,b1,c,c2,d0,d7,e1,f,g0,h,j,k3,k5,n,p,r,t,y]};{rcases j3 with j3|j3<;>linarith only[B,C,D,I,L,a1,a3,b6,b9,c,d0,d7,e1,h,j,j3,k5,n,p,q,r,t,x]}}};{linarith only[B,C,I,J,M,W,X,a1,a3,b5,b9,c,e0,e1,h,n,p,q,r,t,x,y]}}}
   ·rcases f4 with f4|f4
    ·rcases a5 with a5|a5
     {rcases j with j|j;{linarith only[B,a0,a2,a5,b1,j]};{rcases c7 with c7|c7;{rcases k8 with k8|k8;{linarith only[B,C,I,J,L,b4,b6,c,d0,e4,f4,f7,g5,h,j,j1,k8,n,p,q,r]};{rcases f with f|f|f;{linarith only[B,C,J,K,L,X,a3,b4,c,c7,e1,f,f4,g5,h,j,j1,k8,p,q,r,t]};{linarith only[B,C,D,I,J,L,a2,a5,b4,c,c2,d7,e1,f,f4,g1,g9,h,j,j1,p,q,r,t,y]};{rcases Q with Q|Q;{linarith only[B,C,J,Q,a3,b4,c,c7,d3,e1,e3,e4,f,f4,g5,h,j1,k8,p,r]};{rcases b3 with b3|b3<;>linarith only[B,C,D,I,L,Q,W,a6,b3,b4,c,c2,d7,e1,f4,g9,h,j,j1,n,p,q,r,t,y]}}}};{linarith only[A,B,C,D,J,K,L,a3,b4,c,c7,d7,f0,f4,f5,h,j,j1,n,p,q,r]}}}
     {rcases b8 with b8|b8;{rcases e5 with e5|e5;{rcases l4 with l4|l4;{rcases e7 with e7|e7;{linarith only[J,b8,e5,e7,l4,t]};{rcases x with x|x;{rcases Q with Q|Q;{linarith only[D,Q,W,b8,e5,e7,l4,y]};{rcases a4 with a4|a4;{rcases j with j|j;{linarith only[B,a0,a2,a5,b1,j,r]};{rcases j8 with j8|j8<;>linarith only[B,C,D,L,U,a1,a3,a4,b4,c,c2,d1,e1,e5,f4,g9,h,j,j1,j8,l4,n,p,q,r,t,x,y]}};{rcases b3 with b3|b3;{linarith only[b3,e1,n]};{rcases j with j|j<;>linarith only[B,C,D,F,L,N,Q,X,a0,a2,a4,a5,b3,b4,c,c2,e0,e1,e5,f4,g9,h,j,j1,l4,p,q,r,t,x,y]}}}};{linarith only[B,C,J,M,N,X,a1,a2,a5,b8,c,e1,e5,g0,h,n,p,q,r,t,x]}}};{rcases j with j|j;{linarith only[B,a0,a2,a5,b1,j,r]};{rcases Q with Q|Q<;>linarith only[B,C,D,I,L,Q,X,b1,b4,b6,b8,c,e1,e5,f4,f5,f7,g5,g6,h,j,j1,k5,l4,n,p,q,r]}}};{rcases Q with Q|Q<;>linarith only[A,B,C,D,F,J,K,Q,X,a2,a3,a5,a6,b1,b4,b5,b8,c,d7,e0,e5,f4,h,j1,n,p,q,r]}};{linarith only[B,C,D,F,X,a2,a3,a5,b4,b5,b8,c,d3,d7,e0,e3,f0,f4,h,j1,n,p,r]}}
    ·rcases a5 with a5|a5
     {rcases j with j|j;{linarith only[B,a0,a2,a5,b1,j]};{rcases c7 with c7|c7;{rcases c9 with c9|c9;{rcases h7 with h7|h7;{linarith only[B,C,F,L,a2,a3,a5,a6,b9,c,d0,e0,g6,g9,h,h2,h7,j,n,p,q,r]};{rcases c3 with c3|c3;{linarith only[B,C,I,K,L,X,a2,a5,a6,b4,c,c3,c9,d0,d1,h,h7,j,k6,n,p,q,r]};{rcases f with f|f|f<;>linarith only[A,B,C,D,I,J,K,L,P,U,a2,a6,b1,b4,b9,c,c2,c3,c4,c7,c9,d7,e0,e1,e3,e4,f,f4,g9,h,k1,n,p,q,r,t,y]}}};{rcases m6 with m6|m6;{rcases a4 with a4|a4;{rcases n0 with n0|n0;{linarith only[B,D,K,L,P,U,a3,a4,b1,c,c2,c4,c9,g0,h,h2,j,m6,n,n0,p,q,r,y]};{rcases l2 with l2|l2<;>linarith only[A,B,C,D,I,J,L,N,P,S,X,a2,a3,a4,a6,b1,b4,b9,c,c2,c9,d7,e1,e3,e4,f4,g9,h,h2,j,k1,k5,k6,l2,n,n0,p,q,r,t,y]}};{linarith only[B,C,J,L,a3,a4,a6,b9,c,c9,d0,g9,h,h2,j,m6,n,p,q,r]}};{linarith only[B,C,I,J,L,X,b6,b9,c,d0,e1,f7,h,j,m6,n,p,q,r]}}};{rcases b0 with b0|b0<;>linarith only[A,B,C,D,I,J,L,M,a3,b0,b9,c,c7,d7,f0,f5,g0,h,h2,j,n,q,r]}}}
     ·rcases l8 with l8|l8
      ·rcases g4 with g4|g4
       {rcases G with G|G;{linarith only[A,B,D,F,G,K,U,a2,a3,a5,b5,b9,c,c2,c4,f0,g4,h,n,p,q,r,y]};{rcases f with f|f|f<;>linarith only[A,B,F,G,J,K,N,U,X,a2,a3,a5,a6,b9,c,c4,d0,f,f7,g4,h,n,p,q,r,t]}}
       ·rcases c6 with c6|c6
        {rcases a8 with a8|a8;{rcases n3 with n3|n3;{rcases b3 with b3|b3;{linarith only[b3,e1,n]};{rcases j with j|j;{linarith only[B,a0,a2,a5,b1,j,r]};{rcases c3 with c3|c3<;>linarith only[B,C,D,I,K,L,P,U,X,a2,a5,a6,a8,b1,b3,b4,c,c2,c3,c4,c6,d0,d1,f4,g0,g4,h,j,k1,k6,n,n3,p,q,r,y]}}};{linarith only[B,C,I,J,L,a8,b1,b9,c,c2,c6,d0,d7,e4,h,m0,n,n3,p,q,r,t,y]}};{rcases j with j|j;{linarith only[F,a0,a8,j]};{rcases e2 with e2|e2;{rcases V with V|V;{rcases c3 with c3|c3;{linarith only[B,C,D,I,J,L,S,W,a5,b4,c,c3,d0,d1,e1,g4,g9,h,j,k6,n,p,q,r,t,y]};{rcases x with x|x;{rcases c7 with c7|c7;{rcases j8 with j8|j8;{rcases c0 with c0|c0;{linarith only[B,P,U,a2,b1,c0,c2,c3,c4,c7,e1,f4,j8,k1,l8,q,y]};{rcases l2 with l2|l2;{linarith only[C,I,L,S,a1,b4,c,c0,c6,d0,d1,d7,e2,g8,g9,h,j,k6,l2,n,p,q,r,t,x]};{rcases a4 with a4|a4<;>linarith only[A,B,I,N,P,a2,a4,b1,b4,c,c0,c2,c6,d0,d7,e4,f4,g9,h,k1,l2,n,p,q,r,t,y]}}};{linarith only[B,C,D,L,X,a3,a6,c,c6,e1,g0,h,h2,j,j8,n,p,q,r,x]}};{linarith only[B,C,K,L,a3,b9,c,c6,c7,f0,f5,g1,h,h2,j,n,p,q,r,x]}};{linarith only[B,J,K,L,N,P,V,W,X,a1,a2,a6,b4,c,c3,c6,e1,h,j,n,p,q,r,x,y]}}};{linarith only[B,C,D,I,L,M,V,a2,a5,b5,b6,b9,c,c6,e1,h,j,k5,n,p,q,r,t]}};{linarith only[B,C,I,J,L,a6,b1,c,c2,c6,e2,e4,f0,g0,h,j,p,q,r,t,y]}}}}
        {rcases c0 with c0|c0;{rcases h0 with h0|h0;{rcases f3 with f3|f3;{rcases l3 with l3|l3;{rcases k3 with k3|k3;{rcases f with f|f|f;{rcases m7 with m7|m7;{rcases G with G|G<;>linarith only[B,D,G,K,N,a2,a3,a9,b4,c,c0,c4,c6,d1,f,f4,g4,h,h2,k1,l3,m7,n,p,q,r,t]};{rcases j with j|j<;>linarith only[F,K,L,P,S,X,a0,a3,b4,c,c4,d6,d7,e0,f,f3,f4,g1,g5,j,k1,k3,l3,m7,n,p,q,t]}};{rcases m4 with m4|m4;{linarith only[C,F,K,S,a1,a6,a9,b1,b5,b9,c,d0,d1,f,g4,h,k3,m4,p,q,t]};{rcases e2 with e2|e2<;>linarith only[A,B,D,F,J,K,M,N,P,U,a2,a3,a6,a9,b4,b5,c,c0,c2,c4,c6,e0,e2,e3,f,f4,g4,h,h8,k1,l3,m4,p,q,r,t,y]}};{linarith only[S,a9,d6,f,f3,f4,g4,h,k1,k3,l3]}};{linarith only[B,C,D,K,N,X,a2,a6,b1,b9,c,c0,c6,e1,g4,h,k3,l8,n,p,q]}};{linarith only[B,C,J,K,X,a2,a5,a6,b5,b9,c,e1,g4,h,h0,k6,l3,m2,n,p,q,r]}};{linarith only[B,C,K,N,X,a2,a3,a5,a6,b1,b9,c,c0,d0,e1,f3,g4,h,n,p]}};{linarith only[B,C,I,N,X,a2,a5,b6,b9,c,d0,f7,g4,h,h0,l8,n,p,q,r]}};{rcases d8 with d8|d8<;>linarith only[C,D,I,K,M,N,X,a1,a2,a5,a6,b6,b9,c,c0,c6,d8,e1,e3,g0,g8,h,n,p,r,t]}}
      ·rcases G with G|G<;>linarith only[B,F,G,I,K,M,N,U,X,b1,b5,b6,b9,c,d3,e0,e1,f7,g0,g6,h,l8,n,p,q,r]
