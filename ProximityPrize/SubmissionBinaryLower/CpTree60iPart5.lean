import ProximityPrize.SubmissionBinaryLower.CpTree60iPart4
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 101750000 in
theorem case_i7 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rE rF:ℤ}
 (f:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w≤ -1)
 (f6:0≤ i)
 (q:0≤ b)
 (u:0≤ -i+e)
 (b0:0≤ 1-e)
 (r:0≤ H)
 (a1:0≤ 1-i-H)
 (f3:0≤ -H+e)
 (b9:0≤ a)
 (F:0≤ a-z)
 (d9:0≤ z)
 (c8:0≤ 1-z)
 (c5:0≤ m)
 (d0:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (b2:0≤ k+2*i)
 (f4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (b3:0≤ -a-2*d+3*o+i)
 (D:0≤ g)
 (c3:0≤ s)
 (y:0≤ yy)
 (c1:0≤ yy)
 (d6:0≤ -g∨0≤ -yy)
 (C:0≤ -l+2*s-o)
 (d3:0≤ -s∨0≤ l-2*s+o)
 (l0:0≤ 1+2*o+i)
 (e0:0≤ 1+2*d+i)
 (f5:0≤ -d+o-z+i)
 (Q:0≤ k+3*i+T)
 (b6:0≤ 1+4*R-e+π₀)
 (b4:0≤ 1+4*T+π₀)
 (J:0≤ 4*i-e+4*m-π₀)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e7:0≤ -2*l+4*i+3*m)
 (f9:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (e3:0≤ 2*a+2*i+4*R+m)
 (N:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (h:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (b8:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (a6:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (c2:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (b5:0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (e4:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (B:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (f2:0≤ -k+2*a+4*R-4*H+2*xr)
 (e5:0≤ k-2*a-4*R+4*H-2*xr)
 (e1:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (e2:0≤ -a+o-2*R+T+2*g-uu)
 (p:0≤ a-o-yy+R-g+zz)
 (e8:0≤ -a+o+yy-R+g-zz)
 (j1:0≤ xr-yr∨0≤ xr)
 (d7:0≤ -xr+yr∨0≤ yr)
 (h6:0≤ -xr∨0≤ -yr)
 (h7:0≤ uu-zz∨0≤ -yr+uu)
 (G:0≤ yr-uu∨0≤ yr-zz)
 (U:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (W:0≤ 2*yy+2*R-2*T-2*g)
 (g0:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (I:0≤ 2+yy+v-g)
 (g1:0≤ 2+2*w)
 (g6:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d1:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (d2:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (L:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (h2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (X:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (t:0≤ 2-rA)
 (a2:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (j7:0≤ 2-rE)
 (n:0≤ 2*w+yr-zz+rA)
 (h8:0≤ rF)
 (g2:0≤ 2-rF)
 (V:0≤ 2+yy+v-g)
 (h3:0≤ 1+w)
 (b7:0≤ -zz∨0≤ -2+zz)
 (g7:0≤ -uu∨0≤ -2+uu)
 (c9:0≤ -yr∨0≤ -2+yr)
 (a0:0≤ -4-4*T∨0≤ 4*T)
 (a9:0≤ -4-4*R∨0≤ 4*R)
 (M:0≤ -k∨0≤ -2+k)
 (k0:0≤ -xr∨0≤ -2+xr)
 (b1:0≤ -k+2*a)
 (h4:0≤ -l+o∨0≤ -2+l-o)
 (d4:0≤ yy-g∨0≤ -2-yy+g)
 (g9:0≤ -l∨0≤ -1+l)
 (j4:0≤ -a∨0≤ -1+a)
 (a7:0≤ -1-d∨0≤ d)
 (j5:0≤ -1-R∨0≤ R)
 (e6:0≤ -g∨0≤ -1+g)
 (c4:0≤ -2-uu∨0≤ uu)
 (k1:0≤ -2-zz∨0≤ zz)
 (k2:0≤ -4-k+2*z∨0≤ k-2*z)
 (h0:0≤ -z∨0≤ -1+z)
 (h5:0≤ -v∨0≤ -1+v)
 (k3:0≤ -m∨0≤ -1+m)
 (a3:0≤ -k+2*z∨0≤ -4+k-2*z)
 (f7:0≤ -yr+rF∨0≤ -4+yr-rF)
 (k4:0≤ -2-l+o∨0≤ l-o)
 (a4:0≤ -s∨0≤ -1+s)
 (g8:0≤ -o∨0≤ -1+o)
 (e9:0≤ -yy∨0≤ -1+yy)
 (x:0≤ -R+T∨0≤ -4+R-T)
 (h9:0≤ -4-5*R+T∨0≤ 5*R-T)
 (j0:0≤ -k-2*a∨0≤ -4+k+2*a)
 (k5:0≤ -2+yy-g∨0≤ -yy+g)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (k6:0≤ -4-k+2*a∨0≤ k-2*a)
 (d5:0≤ -k-2*z∨0≤ -4+k+2*z)
 (h1:0≤ -R-3*T∨0≤ -4+R+3*T)
 (f0:0≤ -2-xr∨0≤ xr)
 (k7:0≤ -4*R∨0≤ -4+4*R)
 (j2:0≤ -4+R-5*T∨0≤ -R+5*T)
 (f1:0≤ -4-xr+rE∨0≤ xr-rE)
 (d8:0≤ -4-yr+rF∨0≤ yr-rF)
 (c6:0≤ -d∨0≤ -1+d)
 (g3:0≤ -4-3*R-T∨0≤ 3*R+T)
 (k8:0≤ -6*R+2*T∨0≤ -4+6*R-2*T)
 (S:0≤ -rA∨0≤ -2+rA)
 (f8:0≤ -2-k∨0≤ k)
 (a5:0≤ -4-k-2*z∨0≤ k+2*z)
 (c:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (g5:0≤ -H∨0≤ -1+H)
 (j8:0≤ -e∨0≤ -1+e)
 (k9:0≤ -4*T∨0≤ -4+4*T)
 (j6:0≤ -1-w∨0≤ w)
 (c0:0≤ -2-yr∨0≤ yr)
 (c7:0≤ -4-R+T∨0≤ R-T)
 (j9:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz):False:=by
 rcases N with N|N
 ·rcases K with K|K
  ·rcases h5 with h5|h5
   ·rcases U with U|U
    ·rcases b8 with b8|b8
     ·rcases G with G|G
      ·rcases a3 with a3|a3
       ·rcases f9 with f9|f9
        ·rcases B with B|B
         {rcases x with x|x;{rcases e6 with e6|e6;{rcases c7 with c7|c7;{linarith only[A,B,D,E,G,I,J,L,W,X,a8,b2,b5,b6,c3,c7,d0,f,j,n,p,q,t,u]};{rcases a5 with a5|a5;{linarith only[B,a1,a5,b2,b5,c5,d9,e6,f4,u]};{rcases a0 with a0|a0;{rcases M with M|M;{rcases P with P|P;{linarith only[M,P,Q,a0]};{rcases h with h|h|h;{linarith only[P,h,u]};{rcases c6 with c6|c6;{linarith only[J,N,a0,b0,b6,c6,e6,h,u,x]};{rcases c with c|c<;>linarith only[B,C,D,E,F,G,I,J,P,a2,a8,b2,b4,b5,c,c6,c8,d1,f,f4,f9,j,n,p,q,t,u,x,y]}};{linarith only[e6,h]}}};{linarith only[A,C,G,I,J,K,L,M,a3,a8,b4,b5,f,f6,g1,j,n,p,q,r,t,u,x,y]}};{rcases c0 with c0|c0;{linarith only[A,B,C,D,G,I,L,a0,a1,a8,b3,c0,f,f6,j,n,p,q,t,x,y]};{rcases M with M|M;{rcases P with P|P;{rcases c with c|c<;>linarith only[B,D,F,I,M,P,U,X,a2,c,c3,c5,c7,d2,e6,f,f9,h2,j,n,p,q,r,t,y]};{linarith only[A,B,F,G,I,P,W,X,a0,a1,a5,a8,b5,c0,c5,c7,f,j,n,p,q,t,u]}};{linarith only[A,C,D,G,I,L,M,W,a0,a3,a8,b1,c0,f,j,n,p,q,r,t,y]}}}}}};{linarith only[A,B,E,F,G,J,Q,V,W,X,a8,b3,b6,c5,e6,f,f9,j,n,p,q,t,u,x]}};{linarith only[A,B,C,D,E,G,I,J,K,L,a1,a3,a8,b0,b4,b8,f,j,n,p,q,t,x,y]}}
         {rcases a0 with a0|a0;{rcases h with h|h|h;{linarith only[A,B,C,D,K,L,U,V,a0,a3,f,f3,h,j,n,p,q,t,u,y]};{rcases a5 with a5|a5;{linarith only[B,K,a1,a5,b2,d0,d9,e7]};{rcases c with c|c<;>linarith only[B,D,E,F,G,I,K,Q,a2,a5,a8,c,c8,e7,f,g6,h,j,n,p,q,t,y]}};{rcases a7 with a7|a7;{linarith only[A,B,F,G,I,J,X,a1,a7,a8,b0,b3,b4,b8,e0,f,h,j,n,p,q,t,y]};{rcases P with P|P<;>linarith only[A,B,C,G,I,J,K,L,P,Q,a1,a3,a7,a8,b0,b1,b4,b8,c8,f,h,j,n,p,q,t,y]}}};{rcases P with P|P;{rcases M with M|M;{rcases c with c|c<;>linarith only[A,B,D,I,L,M,P,X,a0,a2,b3,c,c3,d2,f,j,n,p,q,t,y]};{linarith only[A,C,D,G,L,M,P,V,a0,a3,a8,f,f5,j,n,p,q,r,t,y]}};{linarith only[A,B,D,F,G,I,P,X,a0,a1,a8,b9,c5,d0,f,j,n,p,q,t,y]}}}
        ·rcases a4 with a4|a4
         ·rcases h1 with h1|h1
          ·rcases c7 with c7|c7
           ·linarith only[D,E,G,J,K,N,V,W,a4,a8,b5,b6,c7,e0,f,f5,h1,j,n,p,r,t,u]
           ·rcases g7 with g7|g7
            ·rcases a9 with a9|a9
             ·linarith only[A,C,E,I,J,U,W,a4,a8,a9,b2,b3,b6,c7,c8,f,g7,h3,r,u]
             ·rcases g3 with g3|g3
              ·linarith only[A,C,E,U,V,a4,a8,a9,b0,b3,c8,f,f9,g3,g7,h3,r,u,y]
              ·rcases c0 with c0|c0
               {rcases M with M|M;{rcases d7 with d7|d7;{rcases g5 with g5|g5;{rcases d4 with d4|d4;{rcases h with h|h|h;{rcases B with B|B<;>linarith only[A,B,C,K,M,U,a4,b3,c0,d7,e1,f2,g5,h,h1,u]};{linarith only[C,I,L,U,a4,b2,b3,c0,e1,f,f5,h,h1,n,p,q,r,t,y]};{linarith only[C,F,G,I,Q,a4,a8,b2,b9,d4,e0,f,h,j,n,p,r,t]}};{linarith only[A,E,F,G,J,Q,V,a1,a4,a8,b3,b4,b8,d4,e0,f,j,n,p,r,t,y]}};{linarith only[A,C,L,M,Q,U,V,a1,a4,c0,d7,f,f2,g5,h1,j,n,p,q,t,y]}};{linarith only[c0,d7]}};{linarith only[A,C,L,M,U,V,a3,a4,b1,c0,f,f5,h1,j,n,p,q,r,t,y]}}
               {rcases a0 with a0|a0;{rcases b7 with b7|b7;{rcases B with B|B<;>linarith only[B,F,I,Q,U,a0,a1,a4,b3,b7,c0,e0,f,g1,g3,j,n,p,t,y]};{linarith only[A,C,E,F,I,J,U,a0,a4,b1,b4,b7,b8,b9,e8,f,f9,g3,j,n,r,t]}};{rcases M with M|M;{rcases h with h|h|h;{rcases S with S|S;{linarith only[A,C,D,M,S,U,X,a2,c0,c1,c3,d2,f,g3,h,j,n,p,q,r,u]};{rcases a7 with a7|a7;{linarith only[a7,e0,h,u]};{rcases e6 with e6|e6;{rcases f1 with f1|f1;{rcases B with B|B<;>linarith only[B,c0,f1,f2,j,j7]};{rcases c with c|c<;>linarith only[C,D,I,L,S,U,a4,a7,a8,b9,c,d2,d9,e5,e6,f,f1,g7,h,j,j3,n,p,q,t,u,y]}};{linarith only[G,I,M,W,X,a0,a7,a8,b3,b8,c3,e6,f,f9,h,h1,j,n,p,q,r,t,u]}}}};{rcases c with c|c<;>linarith only[C,D,L,V,W,a0,a2,a3,a4,b2,b3,b9,c,c0,c5,d0,f,g3,h,j,n,p,q,r,t,y]};{linarith only[F,G,I,W,X,a0,a8,b2,c3,e0,f,g7,h,h1,j,n,p,q,r,t]}};{linarith only[A,C,D,L,M,V,a0,a3,a4,b1,c0,c1,f,g3,j,n,p,q,r,t]}}}
            ·linarith only[A,D,E,F,G,V,W,a4,b0,b5,b8,c1,e2,f,f9,g1,g7,h1,j,r]
          {rcases d8 with d8|d8;{rcases B with B|B;{linarith only[A,B,D,G,L,W,X,a1,a3,a8,b1,c3,c5,d0,d8,f,g2,h1,j,n,p,q,t]};{rcases a5 with a5|a5;{linarith only[B,C,a1,a4,a5,b2,b3,b9,c5,d0,d9,e0]};{rcases P with P|P;{rcases M with M|M;{rcases c with c|c<;>linarith only[A,B,D,L,M,P,Q,U,V,X,a2,b3,c,c3,d2,f,j,n,p,q,t,y]};{linarith only[A,B,C,L,M,P,U,V,a3,a4,f,f5,j,n,p,q,r,t,y]}};{linarith only[A,B,C,F,I,P,U,a1,a4,a5,b3,c5,d0,f,j,n,p,t,y]}}}};{linarith only[A,D,F,G,V,W,X,a8,b2,b9,c1,c3,d8,f,h1,h8,j,n,p,q,r,t]}}
         ·rcases c9 with c9|c9
          ·rcases c2 with c2|c2|c2
           ·linarith only[a4,c2]
           {rcases f0 with f0|f0;{rcases B with B|B;{linarith only[B,f0,f2]};{rcases g5 with g5|g5;{rcases P with P|P;{linarith only[A,B,D,I,J,K,L,N,P,U,a3,a4,c2,f,g5,j,n,p,q,t,u,y]};{rcases f8 with f8|f8;{linarith only[B,E,J,K,N,a1,a4,c2,f8,u,y]};{rcases h with h|h|h;{linarith only[P,h,u]};{rcases k2 with k2|k2<;>linarith only[C,D,I,J,K,N,P,U,b0,b8,c2,c8,f,f8,h,j,k2,n,p,r,t,y]};{linarith only[A,B,F,J,K,P,U,V,b0,b8,c2,c8,f,f8,h,j,n,p,t,y]}}}};{linarith only[A,C,E,J,K,L,U,V,a1,a3,a4,b4,c2,f,f3,g5,j,n,p,q,t,y]}}};{rcases x with x|x;{rcases h with h|h|h;{linarith only[A,D,K,L,U,W,a3,a4,c9,e1,e5,f,f0,f3,h,n,p,q,t,u]};{rcases c6 with c6|c6<;>linarith only[C,D,E,G,I,J,K,L,N,a1,a4,a8,c2,c6,c9,e5,f,f0,f3,f4,h,j,n,p,q,r,t,u,x,y]};{linarith only[A,E,G,I,J,N,W,a1,a4,a8,b3,c2,c8,c9,e5,f,f0,h,j,n,p,t,u,x]}};{linarith only[A,C,E,I,J,K,L,U,a1,a3,b0,b4,b8,c2,e5,f,f0,j,n,p,q,t,x,y]}}}
           {rcases g4 with g4|g4;{rcases g3 with g3|g3;{linarith only[J,K,N,U,a1,b6,c8,c9,e1,g3,g4,r,u]};{rcases d4 with d4|d4;{rcases M with M|M;{rcases d5 with d5|d5;{rcases a6 with a6|a6|a6;{linarith only[a4,a6]};{linarith only[a4,a6,c2,f4,g3,y]};{rcases h with h|h|h;{linarith only[J,Q,a4,b4,b8,c2,d5,f4,g4,h,u]};{rcases k7 with k7|k7;{linarith only[D,a4,a6,g3,k7]};{rcases x with x|x;{linarith only[a4,c2,f4,k7,x]};{rcases B with B|B;{linarith only[B,J,M,Q,a1,b0,b4,b8,g3,x]};{rcases a5 with a5|a5;{linarith only[B,K,a1,a5,b2,c5,d0,d9]};{rcases c with c|c<;>linarith only[B,C,D,F,I,K,Q,U,a2,a5,b2,c,c2,d0,e7,f,h,j,n,p,t,y]}}}}};{linarith only[J,Q,a4,a6,b0,b4,b8,d5,g4,h,u]}}};{linarith only[M,c8,d5]}};{linarith only[A,C,J,K,L,M,U,V,a3,b0,b4,b8,c2,d4,f,g4,j,n,p,q,r,t]}};{linarith only[A,E,F,G,I,J,X,a1,a8,b0,b3,b4,b8,c8,d4,f,j,n,p,q,r,t,y]}}};{rcases d3 with d3|d3;{linarith only[a4,d3]};{rcases d4 with d4|d4;{rcases h with h|h|h;{rcases d6 with d6|d6<;>linarith only[C,K,L,Q,U,V,a3,a4,c2,d4,d6,f,h,j,n,p,q,r,t,u,y]};{rcases e9 with e9|e9;{rcases c with c|c<;>linarith only[D,E,J,K,a2,b0,b2,b4,c,c2,d4,d9,e9,f,g4,h,j,n,p,r,t,u,y]};{linarith only[C,D,I,K,Q,b0,b3,c2,d9,e9,f,g4,h,j,n,p,r,t,u]}};{linarith only[A,G,K,Q,V,a4,a8,b0,d3,d4,d9,f,g4,h,j,n,p,r,t,u]}};{linarith only[A,G,I,K,Q,a1,a8,b3,d3,d4,d9,f,g4,j,n,p,r,t,y]}}}}
          ·linarith only[A,D,E,F,I,U,W,X,a1,b0,b5,b8,c9,f,f9,g1,j,q,r,y]
       ·linarith only[A,D,G,I,J,K,X,a3,a8,b0,b1,b4,b8,d9,f,f6,j,n,p,q,r,t,y]
      {rcases e6 with e6|e6;{rcases a9 with a9|a9;{rcases c7 with c7|c7;{linarith only[A,D,E,G,I,J,L,N,W,a9,b5,b6,c3,c7,d0,f,j,n,p,q,r,t,u]};{rcases f8 with f8|f8;{linarith only[E,J,a1,a9,b6,f8,r,u]};{rcases k6 with k6|k6;{rcases c with c|c<;>linarith only[A,C,E,G,J,K,Q,U,W,a2,a9,b6,c,c7,c8,d1,f,f8,j,k6,n,p,q,r,t,u,y]};{linarith only[C,G,I,K,L,U,a9,b5,b8,e3,e6,f,f6,g1,j,k6,p,q,r,u,y]}}}};{rcases e9 with e9|e9;{rcases h with h|h|h;{rcases f1 with f1|f1;{rcases B with B|B<;>linarith only[A,B,C,D,G,I,L,U,a9,b3,f,f1,f2,f3,h,j,j7,n,p,q,t,u,y]};{rcases c with c|c;{linarith only[D,c,e9,t]};{rcases M with M|M<;>linarith only[A,C,F,G,K,L,M,U,W,X,a2,a9,b1,b8,c,c1,c3,c5,d2,e5,e6,f,f1,f6,h,j,j3,n,p,q,u]}}};{rcases S with S|S;{linarith only[C,E,G,L,S,U,a2,a9,b2,b9,d0,d2,e7,f,h,j,n,p,q,r,y]};{rcases c with c|c<;>linarith only[D,S,c,e6,e9,t,y]}};{linarith only[e6,h]}};{linarith only[A,E,F,G,N,U,V,X,a9,b5,b8,c3,c5,e6,e9,f,j,n,p,q,r,t]}}};{rcases x with x|x<;>linarith only[A,E,F,G,I,J,Q,U,V,W,X,a1,b0,b2,b3,b4,b6,b8,c8,e3,e6,f,j,n,p,q,r,t,u,x,y]}}
     ·rcases c with c|c<;>linarith only[A,C,D,E,F,I,K,Q,U,V,a1,a2,b0,b8,b9,c,c1,d1,f,j,n,p,q,r,t,u]
    ·rcases G with G|G
     {rcases f7 with f7|f7;{rcases a3 with a3|a3;{rcases M with M|M;{rcases a4 with a4|a4;{rcases c with c|c;{linarith only[A,D,G,I,J,L,N,U,X,a8,b2,b5,b6,c,c3,f,j,n,p,q,r,t,u]};{rcases P with P|P<;>linarith only[A,C,E,F,G,L,M,P,Q,X,a2,a4,a8,b9,c,c3,c5,d2,e0,f,f5,j,n,p,q,r,y]}};{rcases x with x|x;{rcases h with h|h|h;{linarith only[A,D,G,I,M,Q,X,a3,a4,a8,b3,f,h,j,n,p,q,r,t,u,y]};{rcases P with P|P;{linarith only[D,G,M,P,Q,V,X,a3,a4,a8,b3,f,h,j,n,p,q,r,t,y]};{rcases d3 with d3|d3;{linarith only[a4,d3]};{rcases c6 with c6|c6;{linarith only[G,J,N,U,a1,a4,a8,b6,c6,d3,h,j,r,u,y]};{rcases j0 with j0|j0<;>linarith only[E,G,J,P,U,V,a1,a4,a8,b5,b6,c1,c6,c8,d3,f,f4,h,j,j0,n,p,r,t,u,y]}}}};{linarith only[A,E,F,G,J,V,W,a4,a8,b0,b3,b6,e3,f,h,h2,j,n,p,q,r,t,u,x]}};{linarith only[I,U,h5,x]}}};{linarith only[A,C,G,I,J,K,L,M,U,a3,a8,b4,b5,f,f6,f7,g1,g2,j,q,r,u,y]}};{linarith only[A,D,G,I,J,K,U,X,a3,a8,b1,b4,b5,d9,f,f6,h3,j,q,r,u,y]}};{rcases h6 with h6|h6;{rcases c with c|c<;>linarith only[A,E,F,G,J,U,V,W,X,a2,a8,b0,b2,b4,b5,b6,b9,c,c1,d1,e3,f,f2,f6,f7,g1,h6,h8,j,n,p,q,r,t,u]};{linarith only[f7,h6,h8]}}}
     ·rcases f7 with f7|f7
      ·rcases a0 with a0|a0
       {rcases c6 with c6|c6;{rcases x with x|x;{rcases e9 with e9|e9;{rcases h with h|h|h<;>linarith only[A,J,N,U,W,a0,a1,b4,b6,c6,e9,h,r,u,x,y]};{linarith only[A,E,G,J,N,U,V,X,a0,b0,b3,b6,c8,e3,e9,f,j,n,p,q,r,t,u]}};{linarith only[I,U,h5,x]}};{rcases f9 with f9|f9;{rcases g7 with g7|g7;{linarith only[D,E,G,J,L,Q,V,W,a8,b6,c6,c8,f,f4,g7,j,n,p,q,r,t,u,y]};{rcases d3 with d3|d3;{linarith only[C,F,J,L,Q,U,V,a0,b4,c6,d3,e1,e2,f,f7,f9,g2,g7,h3,q,r,u,y]};{rcases c with c|c<;>linarith only[C,E,G,I,J,L,Q,U,W,a0,a2,b4,b5,b6,c,c1,c6,c8,d1,d3,e2,e3,f,f9,g7,j,n,p,q,r,t,u]}}};{linarith only[D,E,G,I,J,L,Q,W,b6,c6,c8,f,f4,f9,j,n,p,q,r,t,u,y]}}}
       {rcases c9 with c9|c9;{rcases c7 with c7|c7;{linarith only[A,D,E,G,I,J,L,W,b2,b6,c3,c7,c9,d0,f,h2,j,n,p,q,r,t,u]};{rcases h4 with h4|h4;{rcases j2 with j2|j2;{linarith only[F,G,U,V,X,a0,b2,b9,c3,e0,f,j,j2,n,p,q,r,t,y]};{rcases c0 with c0|c0;{rcases c with c|c<;>linarith only[A,D,G,L,U,a2,b2,b3,c,c0,c7,f,f5,h4,j,j2,n,p,q,r,t,y]};{rcases d5 with d5|d5;{rcases c4 with c4|c4;{linarith only[A,D,E,I,U,X,a8,c0,c3,c4,c5,d0,d5,f,h3,j,j2,q,r,y]};{rcases a7 with a7|a7;{linarith only[A,F,I,W,X,a7,b2,b9,c4,c7,c9,e0,e1,e2,f,g1,h4,q,r]};{rcases S with S|S;{linarith only[C,D,G,L,S,W,a2,a7,b2,c1,c9,d1,f,h4,j,j2,n,p,q,r]};{rcases c with c|c<;>linarith only[F,G,S,U,W,X,a2,a7,b1,b2,c,c3,c7,f,j,j2,n,p,q,r,t,y]}}}};{linarith only[A,C,D,F,G,I,L,W,b1,c0,c7,d5,f,j,j2,n,p,q,r,t]}}}};{linarith only[G,W,a0,a1,b3,b9,c5,d0,e0,h4,j,p,r]}}};{rcases c7 with c7|c7;{linarith only[D,E,F,G,I,J,N,W,b5,b6,c3,c7,c9,f,f5,h2,j,n,p,q,r,t,u]};{rcases c with c|c<;>linarith only[A,C,E,F,Q,U,W,a0,a2,b2,b9,c,c7,c9,d1,e3,f,j,n,p,q,r,t,y]}}}
      ·rcases c with c|c<;>linarith only[A,E,F,G,K,L,Q,U,V,W,X,a2,b0,b2,b5,b9,c,c8,e3,f,f6,f7,h8,j,n,p,q,r,t,u,y]
   ·linarith only[A,C,E,F,J,K,b0,b2,b4,b9,f,g6,h5,j,n,p,q,r,t,u,y]
  ·rcases e4 with e4|e4
   ·rcases a7 with a7|a7
    ·linarith only[A,a7,c5,d0,e4]
    ·rcases a3 with a3|a3
     ·rcases b7 with b7|b7
      ·rcases h with h|h|h
       {rcases M with M|M;{rcases c with c|c<;>linarith only[D,F,M,Q,V,X,a2,a7,b9,c,d1,d2,e4,f,h,j,n,p,q,r,t,u,y]};{rcases c2 with c2|c2|c2;{linarith only[A,C,J,L,M,N,V,a3,a7,b1,b4,c2,e4,f,j,n,p,q,r,t,u,y]};{rcases c with c|c<;>linarith only[A,C,D,E,I,J,K,L,M,N,Q,a2,b1,b4,c,c1,c2,d1,e4,f,f3,f6,j,n,p,q,r,t,u]};{linarith only[A,C,J,K,L,M,N,Q,V,a3,b4,c2,f,h,j,n,p,q,r,t,u,y]}}}
       ·rcases B with B|B
        {rcases c0 with c0|c0;{linarith only[B,C,D,J,K,L,N,a1,a3,b3,b4,c0,d9,e1,e7,f,f3,h,n,p,q,t,y]};{rcases S with S|S;{linarith only[B,D,E,F,J,N,Q,S,a2,b6,b7,c0,d0,e7,f,g6,h,j,n,p,q,u,y]};{rcases c4 with c4|c4;{linarith only[B,D,I,J,L,N,Q,a1,a8,b4,b9,c0,c1,c3,c4,d9,f,f3,h,h3,j,q]};{rcases k5 with k5|k5;{linarith only[B,D,E,J,L,V,b2,b3,b6,b7,c0,c4,d0,e2,f,f5,h,j,k5,n,p,q,t,u]};{rcases c with c|c<;>linarith only[S,c,e4,k5,t,y]}}}}}
        {rcases G with G|G;{rcases d3 with d3|d3;{rcases x with x|x;{rcases S with S|S;{linarith only[B,C,L,Q,S,W,a2,b2,b9,c5,d0,d2,d3,f,h,j,n,p,q,x,y]};{rcases k9 with k9|k9;{rcases c4 with c4|c4;{linarith only[B,C,D,G,L,V,a1,a8,b2,b3,c4,d3,f,h,j,n,p,q,t,x,y]};{rcases c with c|c<;>linarith only[B,C,D,E,I,J,S,W,b2,b3,b6,b7,c,c4,d3,e2,f,f3,f5,g1,h,k9,p,t,x]}};{linarith only[B,D,G,I,L,a1,a8,b3,c1,c3,c5,d0,d9,f,h,j,k9,n,p,q,t]}}};{rcases U with U|U;{rcases S with S|S;{linarith only[B,C,L,N,S,U,a2,b2,b9,d0,d3,d9,e7,f,h,j,n,p,q,y]};{rcases c with c|c<;>linarith only[B,C,D,I,L,S,U,b2,b9,c,c1,c5,d0,d2,d3,e4,f,h,j,n,p,q,t]}};{linarith only[U,c1,e4,x]}}};{rcases j4 with j4|j4;{rcases a5 with a5|a5;{linarith only[B,D,E,N,a1,a5,a7,d9,e7,f4]};{rcases S with S|S;{linarith only[B,C,D,F,N,Q,S,a2,a5,c1,d1,d2,e7,f,h,j,j4,n,p,q]};{rcases c with c|c<;>linarith only[B,C,D,F,I,K,L,N,Q,S,a5,c,d1,e4,f,h,j,j4,n,p,q,t,y]}}};{rcases S with S|S;{linarith only[B,D,E,F,K,N,Q,S,a2,b0,d0,d3,f,h,j,j4,n,p,u,y]};{rcases c with c|c<;>linarith only[B,D,E,F,K,N,Q,S,V,b0,c,d3,e4,e7,f,h,j,j4,n,p,t,u,y]}}}};{rcases x with x|x;{rcases S with S|S;{linarith only[B,D,E,F,G,J,N,S,a2,b6,c1,d0,e3,e7,f,g6,h,j,n,p,q,u,x]};{rcases c with c|c<;>linarith only[B,D,E,G,I,J,L,S,a1,b2,b3,b6,b7,c,e4,f,f5,h,j,n,p,q,t,u,x,y]}};{linarith only[B,G,J,L,N,Q,V,X,a1,b4,b9,c3,e4,f,f3,h,j,n,p,q,t,x,y]}}}
       ·linarith only[e4,h]
      ·rcases h with h|h|h
       {rcases x with x|x;{rcases g9 with g9|g9;{rcases b8 with b8|b8;{rcases j6 with j6|j6<;>rcases c with c|c<;>linarith only[A,C,D,E,F,I,J,K,L,Q,W,X,a2,a7,b2,b5,b6,b7,b8,b9,c,c3,d1,d2,e3,e4,e8,f,h,j,j6,n,p,q,r,t,u,x,y]};{linarith only[A,C,E,I,L,X,a3,b1,b5,b8,c1,f,g9,h,j,n,p,q,r,t,u,x]}};{linarith only[C,E,K,L,N,V,X,a3,b5,b7,e4,e8,f,g9,h,j,n,q,r,t,u,x]}};{rcases b8 with b8|b8<;>linarith only[A,D,E,I,J,K,L,a3,b1,b4,b7,b8,c8,e8,f,h,j,n,q,r,t,u,x,y]}}
       {rcases U with U|U;{rcases h0 with h0|h0;{rcases G with G|G;{rcases k0 with k0|k0;{rcases j5 with j5|j5;{rcases c with c|c<;>linarith only[E,I,J,K,N,Q,U,a2,b0,b5,b6,b7,c,c1,d1,e3,e4,e8,f,f2,g6,h,h0,j,j5,k0,n,q,r,t,u]};{rcases c with c|c;{rcases x with x|x<;>linarith only[C,D,G,J,K,L,N,V,a1,a8,b2,b4,b7,b9,c,d1,d9,e8,f,h,h0,j,j5,n,q,r,t,u,x]};{linarith only[E,F,K,N,Q,a2,b0,b5,b7,b9,c,c1,d1,e8,f,h,j,j5,n,q,r,u]}}};{linarith only[J,a1,a3,b1,b5,b6,e3,e4,e5,f3,f4,h0,k0]}};{rcases c with c|c<;>linarith only[D,E,F,G,K,L,U,V,X,a2,b2,b7,c,d1,e3,f,h,h0,j,n,p,q,r,t,y]}};{rcases a6 with a6|a6|a6;{linarith only[C,E,F,I,L,U,W,a6,b7,c5,e8,f,g1,h,h0,q,r]};{rcases h6 with h6|h6;{rcases d5 with d5|d5;{rcases B with B|B<;>linarith only[B,C,E,F,J,a1,a6,b6,b7,d5,e8,f2,h0,h6,r,u]};{linarith only[C,D,E,I,K,L,Q,a6,b7,c1,c8,d5,e8,f,f2,h,h6,j,n,q,r,t]}};{linarith only[C,a6,b7,e1,e8,h6]}};{rcases c with c|c<;>linarith only[D,E,F,I,J,K,N,Q,a1,a2,a6,b4,b5,b6,b7,c,e4,e8,f,h,h0,j,n,r,t,u,y]}}};{rcases c with c|c<;>linarith only[C,D,E,F,I,K,U,a2,b0,b5,b7,b9,c,c5,d0,d1,e8,f,h,j,n,p,q,r,t,u,y]}}
       ·linarith only[e4,h]
     ·linarith only[A,C,D,E,I,K,N,Q,X,a3,b1,d9,f,j,n,p,q,r,t,y]
   ·rcases a3 with a3|a3
    ·rcases a9 with a9|a9
     {rcases M with M|M;{rcases x with x|x;{rcases f7 with f7|f7;{rcases h with h|h|h;{linarith only[E,J,M,a9,b6,h,u]};{rcases P with P|P;{linarith only[E,J,M,P,a9,b6,u]};{rcases c6 with c6|c6;{linarith only[J,N,a1,a9,b6,c6,h,r,u]};{rcases a6 with a6|a6|a6;{linarith only[C,D,I,P,a6,a9,b2,c6,c8,e1,f,f4,f7,g1,g2,r,x,y]};{rcases j0 with j0|j0<;>linarith only[C,E,J,P,V,a1,a6,a9,b5,b6,c1,c6,c8,f,f4,h,j,j0,n,p,r,t,u,x]};{rcases k3 with k3|k3<;>linarith only[C,D,E,I,J,P,a1,a6,a9,b5,b6,c1,c6,c8,f,f4,j,k3,n,p,r,t,u,x]}}}};{rcases d6 with d6|d6<;>linarith only[W,d6,h,x]}};{linarith only[A,E,F,I,J,K,W,a9,b5,b6,c8,e3,f,f7,h2,h8,j,n,p,q,r,t,u,x]}};{linarith only[E,J,M,a9,b0,b4,u,x]}};{rcases h4 with h4|h4;{rcases e9 with e9|e9;{rcases c6 with c6|c6;{linarith only[A,C,J,L,M,N,Q,V,a3,a9,b1,b4,c6,f,h3,h4,q,r,u,y]};{rcases c with c|c<;>linarith only[A,D,E,K,M,N,Q,X,a2,a9,b1,b5,c,c6,c8,e9,f,j,n,p,q,r,t,u,y]}};{linarith only[A,C,E,K,L,M,N,Q,V,a3,a9,b1,b5,e9,f,j,n,p,q,r,t,u]}};{linarith only[A,E,F,I,K,L,M,N,Q,b1,f,f5,h4,j,n,p,q,r,t,y]}}}
     ·rcases x with x|x
      ·rcases a5 with a5|a5
       ·linarith only[a5,b0,b2,d9,u]
       ·rcases d7 with d7|d7
        ·rcases M with M|M
         ·rcases d8 with d8|d8
          {rcases c2 with c2|c2|c2;{rcases a7 with a7|a7;{linarith only[A,C,F,I,N,W,a5,a7,b3,c2,c5,d8,e0,f,g2,j,n,p,r,t,x]};{rcases B with B|B;{linarith only[B,d7,d8,f2,g2]};{rcases P with P|P;{rcases c with c|c<;>linarith only[B,C,D,K,L,M,N,P,V,a2,a5,a7,b3,b9,c,c1,c3,d1,d2,d8,f,g2,j,n,p,q,r,t,x]};{linarith only[B,C,F,P,V,a1,a5,a7,c1,c2,c5,d0,d8,f,f4,g2,j,n,p,t,x]}}}};{rcases a7 with a7|a7;{linarith only[A,F,J,N,V,W,a5,a7,b3,c2,d0,d7,d8,e4,f,f2,g2,j,n,p,r,t,x]};{rcases B with B|B;{linarith only[B,d7,d8,f2,g2]};{rcases g5 with g5|g5;{rcases G with G|G<;>linarith only[B,D,G,I,L,M,a7,a8,a9,b3,d8,f,f5,g2,g5,j,n,p,q,t,x,y]};{linarith only[E,J,M,a1,c2,c3,f3,g5,y]}}}};{linarith only[C,D,Q,V,a9,b2,b3,c2,c3,d8,e1,f,f5,g2,h3,r,x,y]}}
          {rcases c4 with c4|c4;{linarith only[A,D,I,L,a5,a8,a9,b2,c3,c4,c5,d0,d8,f,h3,h8,j,q,r,x,y]};{rcases f0 with f0|f0;{rcases B with B|B<;>linarith only[B,d8,f0,f2,h8,j]};{rcases d3 with d3|d3;{rcases P with P|P;{rcases c with c|c<;>linarith only[D,F,M,P,V,W,X,a2,a9,b1,c,c1,c3,d2,e5,f,f0,j,n,p,q,r,t,x]};{linarith only[A,C,F,I,P,W,a1,a5,a9,b0,c1,c4,c5,d3,e2,e4,e5,f,f0,g1]}};{rcases h with h|h|h;{rcases c with c|c<;>linarith only[C,D,F,I,K,W,X,a2,a9,c,c3,c5,d2,d3,e4,e5,f,f0,f3,h,j,n,p,q,t,u,x,y]};{rcases S with S|S;{linarith only[C,D,E,F,K,L,N,S,a2,a5,a9,b1,e5,f,f0,h,j,n,p,q,x,y]};{rcases h9 with h9|h9;{linarith only[C,D,F,I,N,W,a5,a9,b2,d1,e3,e5,e7,f,f0,h,h9,j,n,p,q,t]};{rcases c with c|c<;>linarith only[C,D,F,I,L,S,a5,b9,c,d1,d7,e5,f,f0,h,h9,j,n,p,q,t,x,y]}}};{linarith only[A,E,F,I,K,N,W,a5,a9,d3,e0,e5,f,f0,h,j,n,p,r,t,x]}}}}}
         ·rcases G with G|G<;>linarith only[A,C,D,G,I,L,M,a3,a8,a9,b1,d7,f,f2,j,n,p,q,r,t,x,y]
        {rcases g8 with g8|g8;{rcases P with P|P;{rcases S with S|S;{linarith only[F,P,S,W,X,a2,a9,b1,c3,d2,d7,e0,f,g8,j,n,p,q,r,x]};{rcases k1 with k1|k1;{linarith only[L,P,X,a3,a9,b3,c3,d7,e0,f,g1,g8,j,k1,p,q,r,x,y]};{rcases k4 with k4|k4;{linarith only[I,L,P,X,a3,a9,c3,e0,e8,f,g1,g8,k1,k4,q,r,x]};{rcases M with M|M;{rcases c with c|c<;>linarith only[I,L,M,P,S,W,a5,a9,c,c3,d2,d7,f,h2,j,k4,n,p,q,r,t,x]};{linarith only[M,P,a3,e0,f5,g8]}}}}};{linarith only[A,E,F,I,L,P,W,a5,a9,c1,c5,d7,f,g8,h3,j,q,r,x]}};{rcases h with h|h|h;{rcases S with S|S;{linarith only[A,D,E,F,K,Q,S,a2,a9,d1,d2,f,g8,h,j,n,p,q,r,u,x,y]};{rcases h9 with h9|h9;{linarith only[A,C,D,E,K,L,V,W,X,a9,b5,f,g8,h,h9,j,n,p,q,r,t,u]};{rcases c with c|c<;>linarith only[A,C,D,F,I,S,W,X,c,c3,d2,f,g8,h,h9,j,n,p,q,r,t,u,x]}}};{rcases c with c|c<;>linarith only[C,D,E,F,I,K,N,a2,a5,a9,b1,c,d1,d7,f,g8,h,j,n,p,q,r,t,x,y]};{linarith only[A,E,F,I,K,N,W,a5,a9,b9,f,g8,h,h2,j,n,p,q,r,t,x]}}}
      ·rcases h7 with h7|h7
       ·linarith only[A,E,F,I,K,N,X,a9,b0,b9,e2,f,h7,j,l0,n,p,q,r,t,u,x,y]
       ·rcases f1 with f1|f1
        {rcases a5 with a5|a5;{linarith only[a5,b0,b2,d9,u]};{rcases h5 with h5|h5;{rcases a0 with a0|a0;{rcases S with S|S;{rcases h with h|h|h<;>linarith only[A,C,D,E,F,J,K,N,Q,S,X,a0,a2,a5,b0,b3,b4,c1,e1,e2,e4,e7,f,g6,h,h5,h7,j,n,p,q,r,u]};{rcases j1 with j1|j1;{rcases d7 with d7|d7;{rcases j8 with j8|j8;{rcases c with c|c<;>linarith only[A,C,D,E,F,K,L,N,Q,S,V,X,a0,a2,b1,c,d7,e0,e1,e2,e5,f,f2,f5,h7,j1,j8,n,p,q,r,t,u,y]};{rcases c with c|c;{rcases h with h|h|h<;>linarith only[A,D,E,F,I,J,K,N,Q,a5,b0,b3,b4,c,e5,e7,f,g6,h,j1,j8,n,p,q,t,u]};{linarith only[A,E,F,J,K,N,S,a2,a5,b0,b3,b4,c,e5,f,h2,j1,n,p,q,u,y]}}};{linarith only[d7,f1,j1,j7]}};{linarith only[f1,j1,j7]}}};{rcases d7 with d7|d7;{rcases g0 with g0|g0;{linarith only[F,I,X,a0,a5,b2,c1,c3,e0,e1,e2,f,g0,h3,h7,q,r,x]};{rcases M with M|M;{rcases a7 with a7|a7;{linarith only[A,F,I,X,a0,a5,a7,b3,c5,d0,e0,f,g0,j,n,p,q,r,t,y]};{rcases B with B|B;{linarith only[B,E,J,M,a0,a1,b1,b4,f3,x]};{rcases P with P|P;{rcases c with c|c<;>linarith only[B,C,D,L,P,V,a0,a2,a3,a5,a7,b1,b9,c,c1,d1,d2,f,g0,j,n,p,q,t]};{linarith only[B,D,F,L,P,V,a0,a1,a5,a7,c5,d0,f,g0,j,n,p,q,t,y]}}}};{linarith only[A,C,D,L,M,V,a0,a3,b1,c1,d7,f,f2,g0,j,n,p,q,r,t]}}};{linarith only[A,D,E,F,K,V,a0,b1,b2,b9,d7,f,h2,j,n,p,q,r,t,x,y]}}};{linarith only[A,C,E,F,K,N,Q,a5,b0,c1,e7,f,g6,h5,j,n,p,q,r,t,u]}}}
        {rcases a6 with a6|a6|a6;{linarith only[A,C,I,Q,a1,a3,a6,b1,e0,e1,e2,e5,f,f1,f5,h7,j3,n,p,t,x,y]};{linarith only[C,E,F,I,J,a6,a9,b1,b4,b9,e0,e1,e2,f,h7,n,p,r,t,u,x,y]};{rcases d8 with d8|d8;{linarith only[A,C,K,L,N,Q,a1,a3,b1,c1,d8,e1,e2,e5,f,f1,g2,h7,j3,n,p,q,t,x]};{rcases c with c|c<;>linarith only[A,E,F,I,J,K,N,Q,a1,a2,a6,b0,b1,b4,b5,c,d1,d8,e2,e5,f,f1,h7,h8,j,j3,n,p,q,t,u,x,y]}}}
    ·linarith only[A,C,D,E,I,K,N,Q,X,a3,b1,d9,f,j,n,p,q,r,t,y]
 ·rcases c7 with c7|c7
  ·linarith only[A,C,F,J,N,V,W,b5,b6,c5,c7,d0,d1,d2,e7,f,j,n,p,q,r,t,u]
  ·rcases c9 with c9|c9
   ·rcases c4 with c4|c4
    ·linarith only[J,N,a8,b4,c4,f6,u]
    ·rcases d6 with d6|d6
     {rcases h with h|h|h;{rcases d5 with d5|d5;{rcases S with S|S;{linarith only[N,S,X,a2,b1,c4,c5,c9,d2,d5,d6,d9,e1,e2,f,h,n,p,q,r,u,y]};{rcases a4 with a4|a4;{rcases a7 with a7|a7;{linarith only[a7,e0,h,u]};{rcases c with c|c<;>linarith only[C,D,F,I,S,X,a4,a7,c,c4,c9,d2,d6,e2,f,h,n,p,q,r,t,u,y]}};{rcases B with B|B<;>linarith only[B,C,D,E,N,Q,W,a4,c4,c7,d1,d5,d9,e2,f,f3,f4,h,h2,j,n,p,q,t,u]}}};{rcases a6 with a6|a6|a6;{linarith only[A,C,I,L,a6,b1,c4,c9,d5,d6,e1,e2,f,g1,h,n,p,q,r,t,u,y]};{linarith only[A,C,I,L,N,W,a6,b5,c4,c8,d5,d6,e2,f,f6,j,n,p,q,r,t,u,y]};{rcases g4 with g4|g4;{linarith only[A,C,L,Q,b1,d5,f,g4,h,j,n,p,q,r,t,u,y]};{rcases x with x|x<;>linarith only[A,C,L,N,V,X,a6,b5,c4,c8,c9,d5,d6,e2,f,f6,g4,h,j,n,p,q,r,t,u,x,y]}}}};{rcases g0 with g0|g0;{rcases c with c|c<;>linarith only[E,F,J,N,Q,a2,b2,b6,c,c9,d0,d6,e1,e3,e7,f,f6,g0,g6,h,j,n,p,q,r,t,u,y]};{rcases x with x|x<;>rcases c with c|c<;>linarith only[C,D,E,F,I,J,N,Q,a2,b0,b1,b2,b4,b5,b6,b9,c,c5,d0,d1,d6,e3,e7,f,g0,g6,h,j,n,p,q,r,t,u,x,y]}};{linarith only[d6,h]}}
     ·rcases K with K|K
      ·rcases b8 with b8|b8
       ·rcases a0 with a0|a0
        {rcases d8 with d8|d8;{rcases G with G|G<;>linarith only[G,W,c4,d8,e2,g2,p]};{rcases b7 with b7|b7;{rcases a3 with a3|a3;{rcases M with M|M;{rcases x with x|x;{rcases P with P|P<;>linarith only[J,M,N,P,Q,W,a0,b6,b7,p,u,x]};{linarith only[A,F,J,N,Q,V,b0,b3,b4,b7,b8,c1,c8,d8,f,h2,h8,j,n,p,q,r,t,x]}};{linarith only[A,C,D,J,K,L,M,N,V,a0,a3,b4,b7,f,h3,j,n,p,q,r,t,u,y]}};{linarith only[A,K,N,V,X,a0,a3,b1,b5,b7,c4,d9,e2,f,f6,g1,p,q,r,u,y]}};{rcases a6 with a6|a6|a6;{linarith only[A,C,F,I,Q,a0,a6,b1,b7,b9,c4,c9,d6,e1,e2,e8,f,n,r,t]};{linarith only[C,a6,b7,c9,e1,e8]};{rcases d4 with d4|d4;{rcases x with x|x<;>linarith only[A,C,D,J,L,Q,V,a6,b0,b4,b7,b8,c4,c8,c9,d4,d6,e1,e2,e8,f,j,n,p,q,r,t,x]};{linarith only[A,C,E,I,J,N,a6,b0,b4,b7,b8,c1,d4,e8,f,f5,j,n,r,t]}}}}}
        {rcases c0 with c0|c0;{rcases G with G|G<;>linarith only[G,N,W,a0,c0,c4,c5,f6,p]};{rcases d5 with d5|d5;{rcases g9 with g9|g9;{rcases x with x|x;{rcases h with h|h|h;{rcases a4 with a4|a4;{rcases c with c|c<;>linarith only[D,N,W,a0,a2,a4,b1,c,c5,c9,d2,d5,d6,d9,e1,f,h,n,p,q,r,t,u,x]};{linarith only[A,D,E,N,V,X,a0,a4,c0,c7,d5,d9,f,h,j,n,p,q,r,t,u,y]}};{rcases f8 with f8|f8;{rcases B with B|B<;>linarith only[B,N,a1,b2,c5,c9,e1,f8,g9]};{rcases S with S|S;{linarith only[C,D,L,S,a2,b1,d0,d2,d9,e3,f,f8,g9,h,j,n,p,q,r,x,y]};{rcases c with c|c<;>linarith only[D,S,c,d6,h,t,y]}}};{linarith only[W,d6,h,x]}};{linarith only[A,D,E,F,I,N,Q,a0,b9,c0,f,f6,h2,j,n,p,q,r,t,x,y]}};{rcases G with G|G<;>linarith only[D,G,N,W,a0,a8,b9,c5,d0,d6,e7,g9,j,p]}};{linarith only[A,C,D,E,I,K,L,N,a0,b0,b8,c0,c1,c8,d5,f,j,n,p,q,r,t]}}}
       ·rcases B with B|B<;>linarith only[B,K,N,a1,b1,b8,c9,e1,f3,u]
      {rcases d4 with d4|d4;{rcases h with h|h|h;{rcases a7 with a7|a7;{linarith only[a7,e0,h,u]};{rcases S with S|S;{linarith only[C,D,F,S,X,a2,a7,b1,c4,c9,d2,e2,f,h,n,p,q,r,u,y]};{rcases c with c|c<;>linarith only[D,S,c,d4,d6,t]}}};{rcases c with c|c;{linarith only[D,c,d6,t]};{rcases b7 with b7|b7<;>linarith only[C,D,E,F,J,K,N,Q,a2,b2,b5,b6,b7,b9,c,c1,d1,d4,e3,e7,e8,f,g6,h,j,n,p,q,r,u]}};{linarith only[d4,d6,h]}};{rcases a6 with a6|a6|a6;{linarith only[C,E,F,J,K,V,a6,b0,b4,b9,d4,e0,f,j,n,p,r,t,u,y]};{linarith only[A,C,E,F,I,K,Q,a6,b0,b3,c9,d4,e0,e1,f,n,p,r,t,u,y]};{rcases j9 with j9|j9;{linarith only[A,C,E,K,N,V,a6,b0,b1,b5,c8,c9,d4,e8,f,j9,n,r,t,u,y]};{rcases k8 with k8|k8<;>linarith only[A,E,F,I,K,N,Q,a1,a6,b0,b1,b3,c4,c8,d4,e2,f,j,j9,k8,n,p,r,t,u,y]}}}}
   ·linarith only[A,E,F,J,N,V,X,b0,b4,b5,b9,c9,e3,f,g1,j,q,r,u,y]
set_option maxHeartbeats 122100000 in
theorem case_i8 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF:ℤ}
 (c:21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w≤ -1)
 (Q:0≤ i)
 (C:0≤ b)
 (t2:0≤ i-b)
 (r:0≤ -i+e)
 (c0:0≤ 1-e)
 (p:0≤ H)
 (c1:0≤ 1-i-H)
 (b6:0≤ -H+e)
 (A:0≤ a)
 (u:0≤ a-z)
 (d8:0≤ z)
 (c8:0≤ 1-z)
 (s9:0≤ m)
 (j8:0≤ 2*o+4*g-m)
 (U:0≤ k+2*i-m)
 (b9:0≤ -2*d+o)
 (q:0≤ 1+2*d-o)
 (j9:0≤ -a-2*d+3*o+i)
 (k0:0≤ g)
 (t:0≤ yy)
 (g2:0≤ yy)
 (D:0≤ -g∨0≤ -yy)
 (f:0≤ -l+2*s-o)
 (p7:0≤ -s∨0≤ l-2*s+o)
 (s7:0≤ 1+2*o+i)
 (h1:0≤ 1+2*d+i)
 (k3:0≤ -d+o-z+i)
 (L:0≤ k+3*i+T)
 (a9:0≤ 1+4*T+π₀)
 (a2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (m8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (l5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h2:0≤ -2*l+4*i+3*m)
 (j1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (x:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (h:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (y:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (g3:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (J:0≤ k-2*a-4*R+4*H-2*xr)
 (a6:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a7:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (b3:0≤ a-o-yy+R-g+zz)
 (K:0≤ -a+o+yy-R+g-zz)
 (a5:0≤ -xr+yr∨0≤ yr)
 (E:0≤ -xr∨0≤ -yr)
 (M:0≤ yr-uu∨0≤ yr-zz)
 (b7:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (N:0≤ 2+yy+v-g)
 (f0:0≤ 2+2*w)
 (f7:0≤ 2+2*w+yr∨0≤ 2+2*w+yr-zz)
 (s8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (t0:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (b2:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (k5:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (d7:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (k9:0≤ rA)
 (G:0≤ 2-rA)
 (B:0≤ yy+v-g+rA)
 (c7:0≤ rB)
 (d0:0≤ 2-rB)
 (F:0≤ 2*w+rB)
 (e0:0≤ rE)
 (a8:0≤ 2-rE)
 (I:0≤ 2*w+yr+rE∨0≤ 2*w+yr-zz+rA)
 (j2:0≤ rF)
 (p9:0≤ 2-rF)
 (c4:0≤ 2+yy+v-g)
 (g1:0≤ 1+w)
 (t3:0≤ rB-rD)
 (t1:0≤ -rB+rD)
 (c6:0≤ -4+k-2*a)
 (d2:0≤ yy-g∨0≤ -2-yy+g)
 (h3:0≤ -a∨0≤ -1+a)
 (f3:0≤ -1-d∨0≤ d)
 (b5:0≤ -2-uu∨0≤ uu)
 (d5:0≤ -z∨0≤ -1+z)
 (f9:0≤ -R+T∨0≤ -4+R-T)
 (f4:0≤ -4-5*R+T∨0≤ 5*R-T)
 (b1:0≤ 3-d∨0≤ -4+d)
 (n1:0≤ -2+yy-g∨0≤ -yy+g)
 (V:0≤ -a+z∨0≤ -2+a-z)
 (m3:0≤ -4*R∨0≤ -4+4*R)
 (g0:0≤ -4-yr+rF∨0≤ yr-rF)
 (d4:0≤ -d∨0≤ -1+d)
 (q4:0≤ -4-3*R-T∨0≤ 3*R+T)
 (e6:0≤ -5*R+T∨0≤ -4+5*R-T)
 (P:0≤ -rA∨0≤ -2+rA)
 (c2:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (c5:0≤ -i∨0≤ -1+i)
 (d1:0≤ -H∨0≤ -1+H)
 (g5:0≤ -e∨0≤ -1+e)
 (b0:0≤ -rB∨0≤ -2+rB)
 (n3:0≤ -rD∨0≤ -2+rD)
 (g6:0≤ -1-w∨0≤ w)
 (q7:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (q8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (q9:0≤ 2-a+z∨0≤ -4+a-z)
 (r0:0≤ 2-l+o∨0≤ -4+l-o)
 (a4:0≤ -4+2*a-2*o-2*R∨0≤ -2*a+2*o+2*R)
 (j6:0≤ -4+l-2*a-o-2*g∨0≤ -l+2*a+o+2*g)
 (W:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (m7:0≤ -8+xr-yr-rE+rF∨0≤ 4-xr+yr+rE-rF)
 (r9:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (p2:0≤ 4-k-2*z∨0≤ -8+k+2*z)
 (p3:0≤ -4*yy+4*g-2*zz-4*rA∨0≤ -4+4*yy-4*g+2*zz+4*rA)
 (p5:0≤ 2-d∨0≤ -3+d)
 (j0:0≤ 2*a-2*o-2*T∨0≤ -4-2*a+2*o+2*T)
 (X:0≤ -2-yr∨0≤ yr)
 (a0:0≤ 1-d∨0≤ -2+d)
 (p6:0≤ 2-o∨0≤ -3+o)
 (a3:0≤ -rE∨0≤ -2+rE)
 (s5:0≤ -rF∨0≤ -2+rF)
 (k1:0≤ -8-4*R∨0≤ 4+4*R)
 (e4:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (h7:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (g9:0≤ -xr-uu+rB∨0≤ -4+xr+uu-rB)
 (d3:0≤ R-T-xr-uu+rB∨0≤ -4-R+T+xr+uu-rB)
 (e7:0≤ 4-xr-uu+rB∨0≤ -8+xr+uu-rB)
 (f2:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R)
 (q0:0≤ -xr+4*yr+rE-4*rF∨0≤ -4+xr-4*yr-rE+4*rF)
 (j5:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (l7:0≤ 4-5*R+T∨0≤ -8+5*R-T)
 (m4:0≤ 6+a-i+e-m∨0≤ -8-a+i-e+m)
 (k7:0≤ 8-5*R+T∨0≤ -12+5*R-T)
 (h4:0≤ R-T-xr+rE∨0≤ -4-R+T+xr-rE)
 (e3:0≤ -R+T+xr-rE∨0≤ -4+R-T-xr+rE)
 (r3:0≤ -4-xr-3*yr+rE+3*rF∨0≤ xr+3*yr-rE-3*rF)
 (r6:0≤ -4-R+T+3*xr-3*rE∨0≤ R-T-3*xr+3*rE)
 (e2:0≤ 5-d∨0≤ -6+d)
 (e8:0≤ -4-R+T+xr-rE∨0≤ R-T-xr+rE)
 (h9:0≤ 8-k+2*z∨0≤ -12+k-2*z)
 (m5:0≤ 4+R-T-xr+rE∨0≤ -8-R+T+xr-rE)
 (m6:0≤ 8+a-i+e-m∨0≤ -10-a+i-e+m)
 (j7:0≤ 4+R-T-xr-uu+rB∨0≤ -8-R+T+xr+uu-rB)
 (l1:0≤ -4-R+T+2*xr-2*rE∨0≤ R-T-2*xr+2*rE)
 (m0:0≤ -R+T+2*xr-2*rE∨0≤ -4+R-T-2*xr+2*rE)
 (m1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (s1:0≤ 8-m∨0≤ -9+m)
 (e9:0≤ -4+2*yy-R+T-2*g+2*zz+2*rA∨0≤ -2*yy+R-T+2*g-2*zz-2*rA)
 (h6:0≤ yy-g+4*yr+rA-4*rF∨0≤ -4-yy+g-4*yr-rA+4*rF)
 (s6:0≤ yy-g-4*yr+rA+4*rF∨0≤ -4-yy+g+4*yr-rA-4*rF)
 (k4:0≤ 4-k+2*a∨0≤ -8+k-2*a)
 (m2:0≤ 10+a-i+e-m∨0≤ -12-a+i-e+m)
 (e5:0≤ -4*yy-R+T+4*g-4*rA∨0≤ -4+4*yy+R-T-4*g+4*rA)
 (k8:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (d9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l3:0≤ yy-R+T-g+2*zz+rA∨0≤ -4-yy+R-T+g-2*zz-rA)
 (m9:0≤ yy-g-2*uu+rA+2*rB-2*rE∨0≤ -4-yy+g+2*uu-rA-2*rB+2*rE)
 (g4:0≤ -3*yy-R+T+3*g-3*rA∨0≤ -4+3*yy+R-T-3*g+3*rA)
 (n0:0≤ -4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ 4*yy-4*g+xr+uu+4*rA-rB)
 (l0:0≤ -4*yy+4*g-xr-uu-4*rA+rB∨0≤ -4+4*yy-4*g+xr+uu+4*rA-rB)
 (c3:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (j4:0≤ 2*yy-R+T-2*g+2*zz+2*rA∨0≤ -4-2*yy+R-T+2*g-2*zz-2*rA)
 (a1:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (q1:0≤ -12-R+T+xr-rE∨0≤ 8+R-T-xr+rE)
 (q2:0≤ -8-4*yy-R+T+4*g-4*rA∨0≤ 4+4*yy+R-T-4*g+4*rA)
 (k6:0≤ -4+yy-R+T-g+xr+rA-rE∨0≤ -yy+R-T+g-xr-rA+rE)
 (h8:0≤ 16-6*R+2*T∨0≤ -20+6*R-2*T)
 (k2:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (q3:0≤ 4-3*yy+3*g-xr-uu-3*rA+rB∨0≤ -8+3*yy-3*g+xr+uu+3*rA-rB)
 (d6:0≤ yy-R+T-g+xr+rA-rE∨0≤ -4-yy+R-T+g-xr-rA+rE)
 (l6:0≤ -16-5*R+T∨0≤ 12+5*R-T)
 (f1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (b8:0≤ 4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ -8+4*yy-4*g+xr+uu+4*rA-rB)
 (f5:0≤ -4+R-T-xr-uu+rB∨0≤ -R+T+xr+uu-rB)
 (f8:0≤ 8-4*yy+4*g-xr-4*rA+rE∨0≤ -12+4*yy-4*g+xr+4*rA-rE)
 (q5:0≤ -4+yy-g+4*uu+rA-4*rB+4*rE∨0≤ -yy+g-4*uu-rA+4*rB-4*rE)
 (q6:0≤ -4+yy-g+3*uu+rA-3*rB+3*rE∨0≤ -yy+g-3*uu-rA+3*rB-3*rE)
 (n5:0≤ 4+yy-g+3*yr+rA-3*rF∨0≤ -8-yy+g-3*yr-rA+3*rF)
 (e1:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (n6:0≤ 8-3*yy-R+T+3*g-3*rA∨0≤ -12+3*yy+R-T-3*g+3*rA)
 (r2:0≤ -4*yy-R+T+4*g-uu-4*rA+rB-rE∨0≤ -4+4*yy+R-T-4*g+uu+4*rA-rB+rE)
 (l4:0≤ 40-k-2*z∨0≤ -44+k+2*z)
 (p0:0≤ 52-k+2*a∨0≤ -56+k-2*a)
 (p1:0≤ 56-k+2*z∨0≤ -60+k-2*z)
 (s0:0≤ 12+yy-g+rA∨0≤ -16-yy+g-rA)
 (s4:0≤ 8-3*yy-R+T+3*g+uu-3*rA-rB+rE∨0≤ -12+3*yy+R-T-3*g-uu+3*rA+rB-rE)
 (g7:0≤ 4+yy-R+T-g+xr+rA-rE∨0≤ -8-yy+R-T+g-xr-rA+rE)
 (h0:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (g8:0≤ 8+yy-R+T-g+xr+rA-rE∨0≤ -12-yy+R-T+g-xr-rA+rE)
 (p8:0≤ -16+yy-R+T-g+2*zz+rA∨0≤ 12-yy+R-T+g-2*zz-rA)
 (n2:0≤ 72-k-2*z∨0≤ -76+k+2*z)
 (r5:0≤ 4-3*yy-R+T+3*g+uu-3*rA-rB+rE∨0≤ -8+3*yy+R-T-3*g-uu+3*rA+rB-rE)
 (p4:0≤ -12-yy-R+T+g+xr-rA-rE∨0≤ 8+yy+R-T-g-xr+rA+rE)
 (h5:0≤ 3*yy-R+T-3*g+2*zz+3*rA∨0≤ -4-3*yy+R-T+3*g-2*zz-3*rA)
 (s2:0≤ 4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -8-4*yy+R-T+4*g-2*zz-4*rA)
 (s3:0≤ -36+l-2*a-o-2*g∨0≤ 32-l+2*a+o+2*g)
 (f6:0≤ yy-g-uu+rA+rB-rE∨0≤ -4-yy+g+uu-rA-rB+rE)
 (l8:0≤ -R+T-3*uu+3*rB-3*rE∨0≤ -4+R-T+3*uu-3*rB+3*rE)
 (n4:0≤ -R+T+2*xr+2*uu-2*rB∨0≤ -4+R-T-2*xr-2*uu+2*rB)
 (l9:0≤ 4-R+T+xr-rE∨0≤ -8+R-T-xr+rE)
 (n7:0≤ -8+R-T-xr+rE∨0≤ 4-R+T+xr-rE)
 (r1:0≤ -R+T+3*xr+3*uu-3*rB∨0≤ -4+R-T-3*xr-3*uu+3*rB)
 (r4:0≤ -4-R+T+2*xr+2*uu-2*rB∨0≤ R-T-2*xr-2*uu+2*rB)
 (j3:0≤ 4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4-4*yy+R-T+4*g-2*zz-4*rA)
 (r7:0≤ 12-5*R+T∨0≤ -16+5*R-T)
 (n8:0≤ -4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4*yy+R-T+4*g-2*zz-4*rA)
 (r8:0≤ 32-k-2*z∨0≤ -36+k+2*z)
 (n9:0≤ -32+l-2*a-o-2*g∨0≤ 28-l+2*a+o+2*g)
 (l2:0≤ 4+3*yy-R+T-3*g+2*zz+3*rA∨0≤ -8-3*yy+R-T+3*g-2*zz-3*rA):False:=by
 rcases M with M|M
 ·rcases f9 with f9|f9
  ·linarith only[A,C,M,N,Q,U,a7,b2,c,c6,f9,g1,g2,j,j1,j8,k0,p,q,u]
  ·rcases a4 with a4|a4
   ·rcases a5 with a5|a5
    ·linarith only[A,C,L,M,N,S,U,a4,a5,a7,c,c6,d7,f0,f9,h1,j,j1,p,t,u]
    ·rcases E with E|E
     ·linarith only[C,E,L,M,N,S,a4,a5,a7,c,c6,d7,f0,h1,j,j9,k5,p,t,u]
     ·rcases a2 with a2|a2|a2
      ·linarith only[C,M,N,a2,a4,a7,a9,c,c6,f0,f9,h1,h2,j,j8,k5,p,q,s7,t,u]
      ·rcases n with n|n
       ·linarith only[C,E,M,N,a2,a4,a7,a9,b2,c,c6,d7,g1,h1,h2,j,j9,n,p,r,t,u]
       ·rcases b5 with b5|b5
        ·linarith only[Q,a2,a7,a9,b5,n,r]
        ·rcases d4 with d4|d4
         ·rcases c2 with c2|c2
          ·linarith only[C,G,a4,b4,b5,c,c0,c2,c4,c6,c9,d4,f,f0,h2,j1,j8,p,q,r,u]
          ·rcases d2 with d2|d2
           ·linarith only[B,C,a4,b4,b5,c,c0,c2,c6,c9,d2,d4,f,f0,h2,j1,j8,p,q,r,u]
           ·rcases e6 with e6|e6
            ·rcases e4 with e4|e4
             ·rcases D with D|D
              ·linarith only[D,d2,g2]
              ·rcases d3 with d3|d3
               {rcases W with W|W;{linarith only[C,D,E,F,G,K,S,W,a4,a6,a7,b5,c,c0,c9,d0,d3,d4,d8,e4,f,p,q,r]};{rcases I with I|I;{rcases j5 with j5|j5;{linarith only[A,C,D,I,K,N,S,U,a2,a5,a8,a9,b5,c,c0,d0,d3,d4,j,j5,k5,n,p,q,r,u]};{rcases f3 with f3|f3;{rcases p7 with p7|p7<;>linarith only[A,B,D,E,I,K,L,N,Q,S,U,W,a4,a5,a6,a7,a8,c,c0,c6,d0,d3,e4,f,f3,g1,j,k9,n,p,p7,q,r,s7,t,u]};{linarith only[B,C,I,L,S,W,a5,a8,b3,b4,b5,c,c0,c8,d0,d3,f3,j,j5,k5,p,r,s8,t,u]}}};{linarith only[A,B,C,I,L,N,S,U,W,a5,a7,b3,c,c0,d0,d3,d4,d7,j,n,p,q,r,t,u]}}}
               ·rcases d9 with d9|d9
                {rcases g3 with g3|g3;{linarith only[d2,g3,t]};{rcases p3 with p3|p3;{rcases f3 with f3|f3<;>linarith only[B,C,D,E,F,J,K,L,M,U,a5,a7,b3,c,c0,c8,d3,d9,e4,f3,g3,h2,j,k3,k9,n,p3,q,s8,t,u]};{rcases h with h|h|h;{linarith only[A,E,F,J,K,M,N,U,a6,c,d2,d3,e4,e6,f,f9,h,k3,n,q,s7]};{linarith only[E,K,a6,e4,f,f9,h]};{rcases W with W|W;{linarith only[D,E,G,K,W,a6,c0,d4,e4,f,g3,h,n,q]};{rcases P with P|P;{linarith only[D,K,P,c0,d4,g3,n,p3,q]};{rcases e5 with e5|e5;{rcases f3 with f3|f3<;>linarith only[B,E,F,J,L,M,P,U,a6,c,c1,c7,d3,d9,e5,f,f3,g2,h,h1,j,j9,k3,n,q,t,u]};{linarith only[D,G,W,a2,a9,c0,d4,e5,g3,n,q]}}}}}}}
                {rcases l3 with l3|l3;{rcases I with I|I;{rcases g3 with g3|g3;{linarith only[d9,g3,k9,t]};{rcases h with h|h|h;{linarith only[B,E,F,J,K,U,a4,a6,b4,c,c6,d3,d9,f,f9,h,h1,j1,j9,l3,n,u]};{linarith only[B,E,F,J,K,M,U,c,c0,c8,d3,d9,f,f9,g3,h,h1,j1,l3,n,t,u]};{rcases P with P|P;{rcases f3 with f3|f3;{linarith only[D,E,K,P,a6,c0,f,f3,g3,h,l3,n,q]};{rcases q3 with q3|q3;{linarith only[B,I,L,S,U,a8,b5,c,d0,d3,d9,f,f3,h,j,k9,n,p,q,q3,t,u]};{rcases x with x|x|x;{rcases n0 with n0|n0;{linarith only[A,B,F,L,S,a5,a7,c,d0,f,f3,g2,h,j,k9,n0,p,q,r,u,x]};{rcases y with y|y<;>linarith only[B,C,D,F,J,P,b2,b4,b6,c,c9,d4,d7,f,f3,g3,h2,j1,j8,n,n0,r,t0,x,y]}};{linarith only[A,B,C,F,J,Q,b2,b4,c,c1,c7,d4,d9,f,f9,h,j1,j8,q3,t,x]};{rcases g4 with g4|g4<;>linarith only[B,C,D,L,P,U,a2,a9,b2,c,c0,c8,d4,f,f0,f3,g3,g4,h,k9,n,p,q,t,x]}}}};{rcases c3 with c3|c3;{linarith only[D,E,G,K,a6,c0,c3,d4,f,g3,h,n,q]};{rcases f3 with f3|f3;{rcases d6 with d6|d6<;>linarith only[A,B,D,E,G,I,J,K,P,S,U,a2,a6,a8,a9,b3,c,c0,c1,c3,d6,e0,f,f3,h,h1,j,j9,l3,n,p,q,r,t,u]};{linarith only[B,I,L,P,a8,b3,b4,b5,c,c3,f,f3,h,j,j9,k3,p,t,u]}}}}}};{linarith only[A,B,C,I,K,L,U,b2,c,c0,c4,d8,d9,f,j,l3,n,p,q,r,t,t0]}};{linarith only[B,C,L,a2,a5,a9,b3,c,c0,g1,h1,j,j9,k9,l3,n,p,q,r,s8,t,u]}}
             ·linarith only[C,N,a4,a5,b2,b3,b4,b5,c,c6,e4,e6,g1,h1,j,j9,p,t,u]
            ·linarith only[A,C,L,M,Q,a4,a5,a7,c,c4,d4,d7,e6,f0,g2,j,p,q,u]
         ·rcases I with I|I
          ·rcases d2 with d2|d2
           {rcases y with y|y;{linarith only[C,I,L,Q,U,a4,a5,a8,b2,b9,c,c4,c6,d2,d4,f,j,n,p,y]};{rcases D with D|D<;>linarith only[C,D,I,N,Q,a2,a4,a5,a8,a9,b2,b4,b5,b9,c,c6,d2,f9,h2,j,j1,j9,k3,p,r,y]}}
           ·rcases e4 with e4|e4
            ·rcases D with D|D
             ·linarith only[D,d2,t]
             ·rcases W with W|W
              {rcases y with y|y;{rcases x with x|x|x<;>linarith only[C,D,G,K,M,N,Q,U,W,a4,a5,a7,b2,b9,c,c4,c6,c8,d2,d7,e4,f,f0,f9,j,n,p,r,x,y]};{rcases f5 with f5|f5;{linarith only[C,D,G,K,L,N,S,W,a2,a4,a5,a9,b5,c,c6,c8,d0,e4,f0,f5,j,k5,n,p,q,r]};{rcases k4 with k4|k4;{rcases x with x|x|x<;>linarith only[C,D,E,F,G,J,K,M,N,U,W,a4,a5,a7,b2,c,c6,d2,e4,f,f5,g2,j,k4,n,q,r,t,x,y]};{linarith only[C,D,E,F,G,K,M,N,Q,W,a4,a7,b2,b9,c,d0,e4,f,j,k4,n,p,r,y]}}}}
              ·rcases b0 with b0|b0
               ·rcases g4 with g4|g4
                ·linarith only[B,C,F,M,U,a5,a7,b0,b2,b9,c,c8,c9,d4,g4,j,k9,n,p,t,u]
                ·rcases g3 with g3|g3
                 ·linarith only[d2,g3,t]
                 ·rcases c3 with c3|c3
                  ·rcases h with h|h|h
                   ·linarith only[A,B,K,U,W,a4,c,c3,d2,d4,f,f0,g4,h,k3,n,p,t]
                   ·linarith only[E,K,W,a6,c3,f,g4,h]
                   ·rcases y with y|y
                    ·linarith only[C,D,F,G,K,N,U,a5,b0,b2,b9,c,c3,c8,f,h,j,n,p,y]
                    ·rcases P with P|P
                     ·linarith only[A,B,C,F,K,L,P,a5,b0,c,c3,c9,f,h,j,n,p,q,r,t,u,y]
                     ·rcases k6 with k6|k6
                      ·linarith only[C,D,E,G,I,J,K,a6,b2,b6,b9,c,c1,c3,c4,d4,d8,e0,f,h,k6,n,y]
                      ·rcases h8 with h8|h8
                       {rcases e5 with e5|e5;{linarith only[B,D,E,F,K,P,U,a6,b0,b9,c,c0,c3,c8,e5,f,h,h8,n,p,r,y]};{rcases j7 with j7|j7;{rcases a0 with a0|a0;{rcases c5 with c5|c5;{linarith only[C,D,E,F,G,K,S,W,a0,a6,a7,b0,c,c3,c5,d7,d8,e5,f,h8,j7,p,q]};{rcases x with x|x|x;{linarith only[c5,r,x]};{linarith only[B,F,K,Q,W,a4,b0,b9,c,c3,c6,d2,e5,h,h2,k3,n,p,r,x,y]};{rcases h4 with h4|h4<;>linarith only[B,D,E,G,I,J,K,S,U,W,a0,a2,a6,a8,a9,c,c0,c1,c3,c5,c8,d4,e0,e5,f,h,h4,h8,j,n,p,q,r,x,y]}}};{rcases k2 with k2|k2<;>linarith only[B,C,D,F,K,L,P,S,U,W,a0,a5,a7,b0,b2,b3,b4,b5,b9,c,c0,c4,c8,f,h,h8,j,j7,k2,n,p,r,t,y]}};{linarith only[B,C,D,E,F,G,J,M,a8,b2,b4,b6,b9,c,c1,c7,e5,f,h8,j,j7,k6,n,r,y]}}}
                       ·rcases e5 with e5|e5
                        ·rcases f8 with f8|f8
                         ·rcases r2 with r2|r2
                          ·rcases d5 with d5|d5
                           ·rcases a3 with a3|a3
                            ·rcases l4 with l4|l4
                             {rcases d1 with d1|d1;{rcases a0 with a0|a0;{rcases x with x|x|x;{linarith only[A,D,E,K,P,U,a0,a6,c3,d8,e5,f,h,l4,n,q,r,x]};{linarith only[K,P,a0,a2,a4,a9,c3,e5,g3,h8,n,x]};{rcases d6 with d6|d6<;>linarith only[A,B,D,E,G,I,J,K,P,S,U,a0,a3,a6,c,c0,c3,d1,d4,d6,d8,e0,e5,f,h,l4,n,p,q,r,x,y]}};{linarith only[A,B,F,L,P,U,a0,b0,b9,c,c0,d8,e5,f,h,l4,n,p,r,t]}};{linarith only[A,B,E,I,K,P,U,a6,a7,b0,c,c1,c3,d1,d8,e5,f,h,l4,n,q,r2,t]}}
                             ·rcases f1 with f1|f1
                              ·linarith only[B,I,P,Q,S,a3,a5,c,d4,d5,e5,f,f1,g2,h,j,k6,l4,p,q]
                              ·rcases l6 with l6|l6
                               {rcases d6 with d6|d6;{rcases q9 with q9|q9;{rcases a0 with a0|a0;{rcases V with V|V;{rcases p6 with p6|p6;{rcases x with x|x|x<;>linarith only[A,B,C,D,E,G,I,J,K,M,P,S,U,a0,a3,a7,b2,b9,c,c3,c6,d4,d6,f,f1,g4,h2,j,k6,l6,n,p,p6,r,x,y]};{rcases d1 with d1|d1<;>linarith only[A,B,C,D,E,G,I,J,K,M,P,Q,S,V,a0,a3,a6,a7,c,c1,c3,d1,d4,d5,d6,d7,d8,e0,f,f8,h,k6,p6,q,t]}};{linarith only[B,D,E,G,I,J,K,M,V,a0,a7,c,c1,c3,d6,d8,e0,f,h,n,q,r,y]}};{linarith only[B,I,J,P,Q,U,a0,a5,b9,c,d5,d6,f,f8,h,j,n,q9,t]}};{linarith only[I,J,K,N,Q,U,a3,a5,c,c3,d6,d8,f,f8,h,j,n,p,q,q9,r,y]}};{rcases b1 with b1|b1;{rcases a0 with a0|a0;{linarith only[A,D,E,G,K,S,U,a0,a3,a6,c0,c3,d6,f,h,n,p,q,r]};{rcases a1 with a1|a1;{rcases e1 with e1|e1<;>linarith only[A,B,D,E,I,K,L,M,P,Q,S,U,a0,a1,a3,a5,a7,b1,b3,c,c0,d5,d6,e1,h,j,n,p,q,r,t,u]};{linarith only[A,B,D,G,I,J,a1,a5,b1,b4,b5,c,c1,d6,e0,h,j,n,q,r,u,y]}}};{rcases V with V|V;{rcases g7 with g7|g7;{linarith only[B,C,E,I,J,M,P,U,V,a7,b1,b9,c,d5,d7,f,f8,g7,h,n,t]};{rcases e2 with e2|e2;{rcases a1 with a1|a1<;>linarith only[A,B,D,G,I,L,P,S,a1,a2,a3,a5,a9,b1,b4,b5,c,c0,e2,f,g7,h,j,n,p,q,r,t,u,y]};{rcases g8 with g8|g8<;>linarith only[A,B,C,E,I,J,L,M,P,S,a2,a3,a7,a9,b9,c,c4,c9,d5,e2,f,f8,g8,h,j,n,p,q,r,t,u,y]}}};{linarith only[I,L,N,Q,V,a3,a5,b1,c,d8,f,h,j,n,p,q,r,t,y]}}}}
                               ·rcases b8 with b8|b8
                                {rcases e1 with e1|e1;{linarith only[A,B,I,K,L,P,S,a3,a5,a7,b0,b8,c,c0,e1,f,h,j,p,q,r,t,u]};{rcases a0 with a0|a0<;>linarith only[A,B,D,E,I,K,L,P,Q,S,U,a0,a3,a5,a6,a7,b0,b3,b8,c,c0,c3,d5,e1,f,h,j,n,p,q,r,t,u]}}
                                ·rcases p0 with p0|p0
                                 ·linarith only[B,F,J,L,P,U,a5,b4,b8,c,c1,c7,d5,f1,h,j,l6,n,p0,q,r,t,y]
                                 ·rcases q1 with q1|q1
                                  {rcases d6 with d6|d6;{rcases p1 with p1|p1;{rcases x with x|x|x<;>linarith only[B,E,I,J,K,M,P,Q,U,a3,a4,a6,b4,b6,b8,b9,c,c1,c3,c7,c8,d4,d5,d6,e0,e5,f,f1,h,h2,h8,j,k6,l4,n,p0,p1,q1,r,t,u,x,y]};{rcases q2 with q2|q2;{rcases n2 with n2|n2;{linarith only[A,E,J,K,P,U,a6,c1,c3,d6,d8,e0,f,h,l6,n,n2,q2]};{rcases a0 with a0|a0<;>linarith only[A,B,C,D,E,G,I,J,K,M,N,P,Q,a0,a6,a7,b2,b9,c,c1,c3,d6,e0,f,f8,h,l6,n2,q,t,u]}};{linarith only[B,F,P,Q,S,a3,a5,b0,c,d4,d6,d8,f,f8,g2,h,j,p,p1,q,q2]}}};{rcases b1 with b1|b1;{linarith only[A,B,D,E,F,G,J,M,a3,b1,b4,b8,c,c1,c7,d6,h,j,n,q,r,u,y]};{rcases g7 with g7|g7;{linarith only[B,I,P,Q,U,a3,a5,b1,b9,c,d5,f,f8,g7,h,j,n,p,t]};{rcases e2 with e2|e2;{linarith only[A,B,D,E,F,G,J,M,a3,b4,b8,c,c1,c7,e2,g7,h,j,n,q,r,u,y]};{rcases g8 with g8|g8<;>linarith only[A,B,C,E,F,G,I,J,P,a2,a3,a6,a9,b4,b8,b9,c,c1,c7,c9,d5,e2,f,f8,g8,h,n,p,q,r,t,u,y]}}}}}
                                  {rcases b1 with b1|b1;{linarith only[A,B,D,E,F,G,J,M,a3,b1,b4,b8,c,c1,c7,f1,h,j,n,q,q1,r,u,y]};{rcases V with V|V;{rcases g7 with g7|g7;{linarith only[B,C,E,I,J,P,U,V,a6,b1,b9,c,d5,d7,f,f8,g7,h,n,t]};{rcases e2 with e2|e2;{linarith only[A,B,D,E,F,G,J,M,a3,b4,b8,c,c1,c7,e2,g7,h,j,n,q,r,u,y]};{rcases g8 with g8|g8<;>linarith only[A,B,C,E,G,I,J,P,U,a3,a5,a6,b4,b5,b8,b9,c,c1,c4,c7,c9,d5,e2,f,f8,g2,g8,h,j,n,p,q,r,u,y]}}};{linarith only[G,I,J,L,M,Q,V,a3,a5,b1,b8,c,c4,c7,d8,f,h,j,n,p,r,t,y]}}}
                            {rcases r5 with r5|r5;{linarith only[E,K,M,P,a6,a8,c3,c7,f,h,r5]};{rcases n6 with n6|n6;{linarith only[a3,b0,b5,n6,r5]};{rcases b8 with b8|b8;{linarith only[A,B,F,L,P,S,a5,b0,b5,b8,c,c0,d5,f,h,j,n6,p,q,r,t]};{rcases s4 with s4|s4;{linarith only[E,M,a8,c7,n6,s4]};{rcases a1 with a1|a1<;>linarith only[A,C,D,E,F,G,J,M,N,a1,a3,a5,a8,b0,b4,b5,b6,b8,b9,c,c1,c7,d5,d7,f,j,n,s4,y]}}}}}
                           ·rcases c5 with c5|c5
                            {rcases d6 with d6|d6;{linarith only[C,D,F,G,I,J,K,N,U,a5,b0,b2,c,c3,c5,d5,d6,f,j,n,p,q,r,y]};{rcases V with V|V;{rcases p5 with p5|p5;{linarith only[C,F,L,a5,b0,b2,c,c5,d5,f,h,j,p,p5,q]};{rcases a3 with a3|a3;{rcases g7 with g7|g7;{rcases b1 with b1|b1;{rcases a1 with a1|a1<;>linarith only[B,C,D,G,I,L,P,S,U,a1,a3,a5,b1,b2,b4,b5,b9,c,c5,d5,d6,f,g7,h,j,n,p,p5,q,t,u]};{linarith only[C,E,I,J,N,P,U,V,a6,b1,b2,c,c5,d5,f,f8,g7,h,n,t]}};{linarith only[B,C,F,I,L,N,S,a3,b0,b4,b5,c,c5,d5,d7,f,g2,g7,j,p,q,u]}};{rcases b8 with b8|b8;{linarith only[B,F,L,P,S,a5,a7,b0,b8,c,c5,d5,f,h,j,p,p5,q,t,u]};{rcases a1 with a1|a1<;>linarith only[C,D,E,F,G,J,M,a1,a2,a3,a5,a8,a9,b0,b2,b6,b8,b9,c,c4,c5,c7,d5,d7,f,j,n,u,y]}}}};{linarith only[B,F,L,N,S,V,a5,a8,b0,c,c5,d5,d6,f,h,j,n,p,q,r,t,y]}}}
                            {rcases x with x|x|x;{linarith only[c5,r,x]};{linarith only[B,C,F,K,W,a4,a5,b0,b2,b9,c,c5,c6,d2,e4,f,g4,j,n,p,r,x,y]};{rcases d6 with d6|d6;{linarith only[D,E,G,I,J,K,a6,c,c1,c3,c4,c5,c8,d4,d6,e0,f,h,n,r,x,y]};{rcases a1 with a1|a1;{rcases b8 with b8|b8;{rcases a0 with a0|a0;{linarith only[D,E,K,P,S,U,a0,a6,a7,b0,b8,c0,c3,d5,f,h,n,p,q,r,u]};{rcases e1 with e1|e1<;>linarith only[B,F,K,L,M,P,S,U,a0,a2,a5,a9,b0,b3,b5,b8,c,c0,c5,c8,d5,e1,f,g2,h,j,n,p,q,r,t,u,x]}};{linarith only[E,M,a1,a8,b8,c7]}};{linarith only[D,F,G,J,N,a1,a2,a9,b0,c,c1,c5,d5,d6,e0,f,h,n,r,u,x,y]}}}}
                          ·linarith only[E,M,a8,c7,e5,r2]
                         ·linarith only[A,C,D,G,I,J,Q,a2,a5,a9,b2,b6,b9,c,c1,c4,e0,f,f8,j,k6,n,y]
                        ·rcases e3 with e3|e3
                         ·rcases m5 with m5|m5
                          ·rcases x with x|x|x
                           {rcases j7 with j7|j7;{rcases V with V|V;{rcases s2 with s2|s2;{linarith only[C,D,E,F,G,K,U,V,W,a4,a6,b0,b2,b9,c,f,h,n,p,r,s2,x,y]};{rcases f4 with f4|f4;{linarith only[C,D,E,F,G,S,V,a6,b0,b2,b4,b5,c,c9,e5,f,f4,h8,j7,n,p,r,x,y]};{rcases d3 with d3|d3;{linarith only[D,F,G,K,L,S,V,a4,a5,b0,b5,c,c3,c4,c8,d3,e5,h,j,p,q,r,x]};{rcases e8 with e8|e8;{rcases d9 with d9|d9;{linarith only[A,B,I,J,M,Q,b3,b4,b6,c,c4,c7,d3,d9,e0,e8,f4,g2,h,j,q,s2,u,x]};{rcases s3 with s3|s3<;>linarith only[B,C,D,E,F,G,J,Q,S,V,a4,a6,b0,b2,b4,b5,b6,c,c8,d3,d7,d9,e0,e5,e8,f,f4,g2,h,j7,p,q,r,s3,u,x]}};{linarith only[E,M,a8,c7,d3,e8]}}}}};{rcases d9 with d9|d9;{rcases f4 with f4|f4<;>linarith only[D,F,G,L,N,Q,V,a4,a5,b0,b9,c,d8,d9,f,f4,h,h8,j,n,p,q,r,t,x,y]};{linarith only[F,G,L,N,S,U,V,a5,b0,b5,c,d8,d9,e5,h,j,j7,n,p,q,r,t,y]}}};{linarith only[E,M,a8,c7,j7,m5]}}
                           ·linarith only[B,C,I,J,K,Q,W,a4,b2,b9,c,c3,c6,d2,e3,e5,f,h,j,n,r,x,y]
                           ·rcases e9 with e9|e9
                            ·linarith only[D,F,G,K,L,N,U,W,a4,b0,c,c0,c8,e9,f,h,n,p,r,x,y]
                            {rcases a3 with a3|a3;{rcases d1 with d1|d1;{rcases f4 with f4|f4;{rcases d9 with d9|d9<;>linarith only[D,G,I,L,N,a3,a5,b3,b4,b5,c,c0,c8,d9,e5,e9,f,f4,h,h8,j,n,p,r,x,y]};{rcases d6 with d6|d6;{linarith only[A,B,I,J,Q,W,a5,b3,b4,b5,c,c4,d1,d4,d6,e0,e9,f4,h,j,t,u]};{rcases V with V|V;{rcases n5 with n5|n5;{rcases a0 with a0|a0<;>linarith only[D,E,G,K,S,U,V,a0,a3,a4,b3,b4,b5,c0,c3,c8,d6,e5,e9,j2,n,n5,p,q,r,t,x]};{rcases g0 with g0|g0;{linarith only[a5,g0,p9]};{rcases p4 with p4|p4;{rcases h3 with h3|h3;{linarith only[D,G,I,J,N,a4,a5,b4,b5,c,d1,d6,e0,e5,h,h3,j,n,p4,r,u,x,y]};{rcases f1 with f1|f1<;>linarith only[B,C,D,F,G,J,N,Q,V,a2,a4,a5,a9,b0,b2,b3,b4,b5,c,c1,c8,d1,e0,e5,e9,f,f1,f4,g2,h3,j,n,p,p4,q,r,x,y]}};{linarith only[F,G,L,S,V,a2,a3,a4,a5,a9,b0,c,c0,c4,c8,e5,g0,h,j,n,n5,p,p4,q,r]}}}};{linarith only[B,C,I,L,N,Q,V,a3,a5,b3,c,c9,d8,e9,f,f4,h,j,p,q,t]}}}};{rcases V with V|V<;>linarith only[B,C,D,E,F,G,I,K,N,S,U,V,a2,a3,a4,a5,a6,a9,b0,b2,b3,b6,c,c1,c3,d1,d7,d8,e5,e9,f,h,h8,j,m5,n,q,t]}};{rcases q6 with q6|q6;{linarith only[G,W,a8,b3,b4,c7,e5,e9,q6]};{rcases q5 with q5|q5;{linarith only[E,M,a8,c7,q5,q6]};{rcases e8 with e8|e8;{linarith only[A,D,F,G,J,N,a2,a3,a4,a9,b0,b4,b5,b6,c,c1,e5,e8,f,h,q5,u,x,y]};{rcases d3 with d3|d3<;>linarith only[E,M,a3,a8,b0,b5,c7,d3,e3,e8]}}}}}
                          ·linarith only[A,C,D,F,G,J,a2,a9,b0,b2,b4,b5,b6,b9,c,c1,c4,d8,e0,e5,f,h,k6,m5,y]
                         ·linarith only[B,F,K,L,N,S,W,a2,a4,a8,a9,b0,c,c0,c3,c8,e3,f,h,n,p,q,r,t]
                  ·linarith only[B,C,F,Q,U,a2,a5,a9,b0,b2,b3,b9,c,c3,d4,f,g4,j,n,p,r,t]
               ·rcases g4 with g4|g4
                ·linarith only[B,C,M,U,a5,a7,b2,b9,c,c8,c9,d4,f0,g4,j,k9,n,p,t,u]
                ·rcases c3 with c3|c3
                 ·rcases h with h|h|h
                  ·linarith only[A,B,K,U,W,a4,c,c3,d2,d4,f,f0,g4,h,k3,n,p,t]
                  ·linarith only[E,K,W,a6,c3,f,g4,h]
                  ·rcases P with P|P
                   ·rcases y with y|y<;>linarith only[A,B,C,D,I,K,L,P,Q,U,a5,a8,b9,c,c3,c8,c9,f,h,j,n,p,q,r,t,u,y]
                   ·rcases x with x|x|x
                    {rcases y with y|y;{linarith only[C,D,G,I,K,M,U,a8,b2,b5,b9,c,c3,c4,f,h,j,n,p,r,x,y]};{rcases b8 with b8|b8;{rcases a1 with a1|a1;{rcases l0 with l0|l0;{linarith only[A,B,I,K,L,P,S,a5,a8,b5,c,c3,d0,f,h,j,l0,p,q,r,t,u,x]};{rcases V with V|V;{rcases a0 with a0|a0;{linarith only[A,D,E,K,M,P,S,U,a0,a7,b8,c3,d0,n,p,q,r,x]};{rcases g0 with g0|g0;{linarith only[a5,g0,p9]};{rcases e1 with e1|e1;{rcases b1 with b1|b1;{linarith only[A,D,E,K,M,P,S,U,a7,b1,b8,d0,e1,n,p,q,r,x]};{rcases h0 with h0|h0<;>linarith only[A,B,I,K,L,P,Q,S,a1,a8,b1,b3,c,c8,f,g0,h,h0,j,j2,p,q,r,t,u,x]}};{linarith only[B,C,F,G,J,V,a0,a5,b0,b2,b3,b4,b5,b6,b9,c,e1,f,j,l0,r,t,x]}}}};{linarith only[B,I,K,L,P,S,V,a1,a5,a8,c,c3,d8,f,h,j,p,q,r,t,x]}}};{linarith only[a1,b5,b8,d0,e0]}};{linarith only[A,B,C,D,E,F,G,J,M,b0,b2,b4,b6,b8,b9,c,d8,f,j,n,r,x,y]}}}
                    ·linarith only[P,W,t,x]
                    ·rcases y with y|y
                     ·linarith only[D,G,K,N,Q,U,a5,c,c3,c8,f,f0,h,j,n,p,x,y]
                     ·rcases d5 with d5|d5
                      {rcases a0 with a0|a0;{rcases V with V|V;{rcases e1 with e1|e1;{linarith only[A,D,E,G,K,a0,a6,c0,e1,f,h,n,q,r,y]};{rcases b8 with b8|b8;{rcases c5 with c5|c5;{linarith only[A,D,E,K,P,S,U,a0,a6,a7,b8,c3,c5,d0,f,h,n,p,q]};{rcases l0 with l0|l0<;>linarith only[A,D,E,F,G,J,K,M,N,P,S,U,V,a0,a2,a6,a7,a9,b0,b3,b4,c,c0,c1,c3,c5,d0,d4,d5,e1,f,h,j,l0,n,p,q,r,t,x]}};{linarith only[F,G,J,N,Q,V,a2,a5,a9,b0,b3,b4,b6,b8,c,c1,d4,d5,e1,h,j,n,x,y]}}};{linarith only[D,E,G,K,V,a0,a6,c0,c3,d8,f,h,n,q,r,y]}};{rcases e1 with e1|e1;{rcases b8 with b8|b8;{rcases b1 with b1|b1;{linarith only[A,D,E,K,P,S,U,a6,a7,b1,b8,c0,d0,e1,f,h,n,p,q,r]};{rcases a1 with a1|a1;{rcases h0 with h0|h0;{rcases c5 with c5|c5;{linarith only[A,B,K,L,P,S,a1,a5,a8,c,c5,f,f0,h,h0,j,p,q,t,u]};{rcases e2 with e2|e2;{linarith only[A,D,E,K,P,S,U,a1,a6,a8,c0,e2,f,h,h0,n,p,q,r]};{rcases p8 with p8|p8<;>linarith only[A,B,K,P,S,U,a1,a2,a5,a8,a9,b3,c,c0,c5,d5,e2,f,f0,h,j,n,p,p8,q,r,t,u,x]}}};{linarith only[B,I,L,P,Q,a2,a5,a8,a9,b1,b3,c,d5,h,h0,j,n,p,r,t,x]}};{linarith only[a1,b5,b8,d0,e0]}}};{linarith only[D,E,F,G,J,K,M,Q,b0,b4,b6,b8,c,c1,c4,d8,e1,f,h,n,u,x,y]}};{linarith only[B,I,L,P,Q,a0,a2,a5,a8,a9,b3,c,d5,e1,h,j,n,p,r,t,x]}}}
                      {rcases b8 with b8|b8;{rcases a0 with a0|a0;{linarith only[D,E,K,P,S,U,a0,a6,a7,b8,c0,c3,d0,d5,f,h,n,p,q,r,u]};{rcases e1 with e1|e1;{rcases a1 with a1|a1;{rcases b1 with b1|b1;{linarith only[D,E,K,P,S,U,a1,a6,a8,b1,c0,d5,e1,f,h,n,p,q,r,u]};{rcases h0 with h0|h0<;>linarith only[B,I,K,L,P,Q,S,a1,a5,a8,b1,b3,b4,b5,c,c0,c8,d5,f,g2,h,h0,j,p,q,r,t,u,x]}};{linarith only[a1,b5,b8,d0,e0]}};{linarith only[B,I,L,P,Q,a0,a5,a8,b3,b4,b5,c,c8,e1,h,j,p,t,x]}}};{linarith only[C,D,E,F,G,J,a6,b0,b2,b4,b6,b8,c,c1,c4,d4,d5,f,h,n,u,x,y]}}
                 ·linarith only[B,C,Q,U,a2,a5,a9,b2,b3,b9,c,c3,d4,f,f0,g4,j,n,p,r,t]
            ·linarith only[C,I,L,Q,a2,a4,a5,a8,a9,b2,b3,b9,c,c4,c6,d4,e4,f,j,n,p,r,t]
          {rcases c2 with c2|c2;{linarith only[B,C,G,I,a4,b2,b3,b4,b5,c,c0,c2,c6,d7,f,h2,j,j1,j8,k0,p,q,r]};{rcases x with x|x|x;{linarith only[B,C,E,I,L,N,a4,b2,b3,b4,b5,c,c2,d4,d7,d8,f,j,p,r,t,x]};{linarith only[B,C,I,a4,b2,b3,b4,b5,c,c0,c2,c6,c9,f,h2,j,j1,j8,p,r,t,x]};{rcases c5 with c5|c5;{linarith only[B,C,E,I,L,N,a4,a6,b2,b3,b4,b5,c,c2,c5,d4,d7,f,p,t,x]};{rcases y with y|y;{linarith only[C,G,I,L,U,a4,a5,b3,c,c4,c5,c6,c8,d4,d7,j,n,p,t,x,y]};{rcases e3 with e3|e3;{rcases W with W|W<;>linarith only[A,B,C,E,G,I,J,M,N,U,W,a2,a5,a7,a9,b3,c,c0,c1,c5,c6,c8,d4,d7,e0,e3,f,j,k5,n,p,r,t,u,x,y]};{linarith only[C,G,I,M,N,S,U,a2,a4,a5,a7,a8,a9,b3,c,c0,c6,c8,d4,e3,j,k5,p,q,r,t]}}}}}}
      ·linarith only[C,M,U,a2,a4,a7,a9,b2,c,c4,c6,f0,f9,h1,j,j8,j9,k3,p,t,u]
   ·rcases b7 with b7|b7
    ·rcases h with h|h|h
     ·rcases f7 with f7|f7<;>linarith only[A,N,Q,b3,b7,c,c4,c6,f,f7,f9,h,h1,h2,j,j8,p,q,t,u]
     ·linarith only[A,Q,U,a4,b7,c,c4,c6,f,f0,f9,h,j1,p,q,t,u]
     ·rcases n with n|n
      {rcases m8 with m8|m8;{rcases f7 with f7|f7<;>linarith only[A,C,N,Q,U,a9,b2,b3,c,c4,c6,f,f7,f9,h,h2,j,k0,m8,n,p,q,t,u]};{rcases j0 with j0|j0;{rcases l5 with l5|l5;{rcases f7 with f7|f7<;>linarith only[A,C,N,Q,b2,b3,b7,c,c4,c6,f0,f7,f9,h,h1,j,j0,l5,p,q,t,u]};{rcases f7 with f7|f7;{rcases c2 with c2|c2<;>linarith only[A,B,G,L,Q,U,b7,c,c2,c4,c6,f0,f7,f9,g1,h,j,j0,l5,n,p,q,t,u]};{linarith only[A,L,N,Q,b3,b7,c,c6,f7,h,j,j0,l5,n,p,q,t,u]}}};{rcases b5 with b5|b5;{rcases f7 with f7|f7<;>rcases c2 with c2|c2<;>linarith only[A,B,C,G,N,Q,a7,b3,b5,c,c2,c6,c9,d7,f,f7,h,j,j0,k0,p,q,t,u]};{rcases y with y|y;{linarith only[A,F,L,M,N,Q,b5,c,c6,d0,f,h,j,j0,p,t,u,y]};{rcases n1 with n1|n1;{linarith only[A,C,Q,b4,b5,c,c4,c6,c9,f,g1,h,j0,k0,n1,p,q,u]};{rcases q4 with q4|q4<;>rcases c2 with c2|c2<;>linarith only[A,B,C,G,L,M,Q,U,a9,b5,c,c2,c6,c9,f,g1,h,j,j0,m8,n1,p,q,q4,r,t,u,y]}}}}}}
      ·rcases D with D|D
       {rcases a2 with a2|a2|a2;{linarith only[A,N,Q,a2,a9,c,c6,f,f9,g1,h,k0,n,p,q,s9,t,u]};{rcases y with y|y;{linarith only[A,D,N,Q,a2,a9,b9,c,c6,f,f9,g1,h,n,p,r,t,u,y]};{rcases b5 with b5|b5;{linarith only[Q,a2,a7,a9,b5,n,r]};{rcases c2 with c2|c2<;>linarith only[A,B,C,D,G,M,N,Q,a2,a9,b4,b5,c,c2,c6,c9,f,f0,g1,h,j,n,p,q,r,t,u,y]}}};{linarith only[D,a2,a9,b9,f9,n]}}
       ·rcases a2 with a2|a2|a2
        ·linarith only[A,N,Q,a2,a9,c,c6,f,f9,g1,h,k0,n,p,q,s9,t,u]
        ·rcases X with X|X
         ·linarith only[Q,X,a2,a6,a9,f,h,n,r]
         ·rcases c2 with c2|c2
          ·linarith only[D,G,c2,k0]
          ·rcases f3 with f3|f3
           ·linarith only[A,L,X,a4,c,c4,c6,f,f0,f3,h,h1,j,p,q,t,u]
           ·rcases e4 with e4|e4
            ·rcases E with E|E
             ·linarith only[A,B,C,E,L,Q,S,U,X,c,c2,c6,c9,f,g1,g2,j,n,p,q,u]
             ·rcases y with y|y
              {rcases V with V|V;{rcases g9 with g9|g9;{linarith only[B,D,F,K,L,S,X,a7,c,c2,c4,d0,e4,f,g9,h,j,p,q,u,y]};{rcases W with W|W<;>linarith only[A,B,C,D,F,G,J,K,L,M,Q,U,V,W,X,a4,b2,b9,c,c4,c8,e4,f,f0,g9,h,j,n,p,q,t,u,y]}};{linarith only[B,G,K,L,Q,U,V,X,a4,c,d8,e4,f0,h,j,n,p,t,y]}}
              ·rcases d2 with d2|d2
               ·linarith only[A,B,C,Q,X,a2,a9,c,c2,c6,c9,d2,f,g1,j,n,p,q,r,u,y]
               ·rcases l8 with l8|l8
                ·linarith only[K,X,a7,b7,d0,d2,e0,e4,j,l8]
                ·rcases e7 with e7|e7
                 ·rcases e6 with e6|e6
                  {rcases e3 with e3|e3;{linarith only[E,K,a6,d2,e3,e4,e7,f,h,l8]};{rcases a0 with a0|a0<;>linarith only[D,E,K,L,S,U,X,a0,a4,a6,a7,a8,b7,b9,c,c0,c4,c6,c8,d0,d2,e3,e4,e6,e7,f,f0,h,j,n,p,q,r,t]}}
                  ·rcases g9 with g9|g9
                   ·linarith only[A,B,F,K,L,S,X,a7,c,c1,c2,d0,d2,e4,f,g9,h,j,p,q,t,u]
                   ·rcases e3 with e3|e3
                    ·linarith only[E,K,a6,d2,e3,e4,e7,f,h,l8]
                    ·rcases p2 with p2|p2
                     ·linarith only[A,E,J,K,M,U,a6,c1,c7,d2,d8,e4,f,g9,h,n,p,p2]
                     ·rcases h9 with h9|h9
                      {rcases m4 with m4|m4;{linarith only[B,C,F,J,K,L,M,Q,U,b2,c,c0,c2,d2,e4,e6,f,g9,h,j,m4,n,q,t]};{rcases d1 with d1|d1;{rcases g5 with g5|g5;{rcases m6 with m6|m6;{rcases g6 with g6|g6;{linarith only[B,E,F,J,K,M,Q,b4,c,c2,d1,d2,e4,e6,g5,g6,g9,h,j,m6,n,q,t,u]};{rcases a0 with a0|a0<;>linarith only[C,D,E,K,L,N,X,a0,a6,b2,c,d2,e4,f,g5,g6,h,j,m6,n,p,q,r,t]}};{linarith only[U,c8,g5,h9,m6,r,u]}};{rcases q0 with q0|q0;{linarith only[E,M,a8,c7,g9,j2,q0]};{rcases l1 with l1|l1;{linarith only[e3,e7,l1,l8]};{rcases s1 with s1|s1;{linarith only[K,N,a2,a9,c,d2,e4,f,g1,g5,h,m4,n,p,p2,q,s1,t,u]};{rcases W with W|W;{rcases g0 with g0|g0;{linarith only[X,g0,p9]};{rcases n4 with n4|n4;{linarith only[E,S,U,a6,a7,d0,e7,f,g5,h,m4,n,n4,p,s1]};{rcases I with I|I;{rcases b1 with b1|b1<;>linarith only[B,D,G,I,J,L,S,U,W,a2,a7,a9,b1,c,c0,c2,c8,d0,d2,e7,f,g0,g9,h,h9,j,n,n4,p,q,q0,r,t,u]};{linarith only[I,N,S,U,X,a2,a7,a9,b3,c,c0,c2,d0,d2,f,g9,h,h9,j,n4,p,q,r,t,u]}}}};{linarith only[B,F,L,S,W,X,a7,a8,c,d0,e7,f,h,j,k9,l1,p,p2,q,t,u]}}}}}};{linarith only[F,L,N,S,X,a7,b6,c,c1,d0,d1,d2,e7,f,h,h9,j,m4,n,q,t,u]}}}
                      {rcases I with I|I;{rcases n7 with n7|n7;{rcases m0 with m0|m0;{linarith only[X,a7,b7,d0,e0,e7,j,m0,n7]};{rcases m2 with m2|m2;{linarith only[B,F,L,M,Q,S,X,a2,a8,a9,c,c0,c2,d2,d8,g9,h,h9,j,m2,n,n7,p,q,t]};{rcases m3 with m3|m3;{rcases s6 with s6|s6;{rcases r3 with r3|r3;{linarith only[F,M,S,U,X,a2,a8,a9,c,c4,d2,d8,f,g2,g9,h,h9,j,m2,m3,p,p9,q,r,r3]};{rcases s5 with s5|s5;{rcases h3 with h3|h3;{rcases r6 with r6|r6;{linarith only[X,a7,b7,d0,e0,e7,j,m0,r6]};{rcases b1 with b1|b1;{linarith only[A,D,G,L,S,X,a8,b1,b7,d8,h9,j,m0,m2,n,p,q,r,s5,s6]};{rcases r1 with r1|r1<;>linarith only[I,L,N,Q,S,U,a2,a7,a8,a9,b1,c,c1,d0,d2,e7,f,g9,h,h3,j,m3,n,p,r,r1,r6,t,u]}}};{linarith only[I,L,Q,S,X,a7,a8,c,c4,d0,d2,e7,f,h,h3,h9,j,m2,n,p,q,r,t]}};{linarith only[E,I,L,N,S,a7,b7,c,c0,d0,d2,e7,h,j,m0,m3,p,q,r,r3,s5,t,u]}}};{linarith only[A,B,C,E,I,L,S,U,a7,a8,c,c9,d0,e7,f,h9,j,j2,m0,n,p,q,s6,t,u]}};{linarith only[A,I,L,N,Q,S,X,a7,a8,c,d0,d2,e7,f,h,j,m3,p,q,t,u]}}}};{linarith only[A,I,Q,S,X,a7,b7,c,c4,d0,d2,d8,e7,h,h9,j,l8,n7,p,q,t]}};{linarith only[A,B,C,I,N,S,X,a7,b3,b7,c,c2,c9,d0,d7,d8,e7,f,h9,j,p,q,t]}}
                 ·rcases d4 with d4|d4
                  ·linarith only[A,D,E,K,a4,a6,d4,e4,f,h,q]
                  ·rcases x with x|x|x
                   ·rcases I with I|I
                    ·rcases d3 with d3|d3
                     ·rcases f4 with f4|f4
                      ·linarith only[C,E,F,J,L,M,N,a4,a6,b2,b9,c,c8,e7,f,f4,h,n,r,t,x,y]
                      ·rcases h4 with h4|h4
                       ·rcases f2 with f2|f2
                        {rcases W with W|W;{rcases g6 with g6|g6;{linarith only[C,D,E,F,G,J,M,N,W,b2,b6,b7,c,d8,e7,f,f2,f4,g6,j,n,r,x,y]};{rcases V with V|V<;>linarith only[A,C,D,F,G,J,M,N,V,W,X,b2,b6,b7,c,c7,d4,d7,d8,e7,f,f2,f4,g6,h,j,n,p,q,r,t2,x,y]}};{rcases q8 with q8|q8;{linarith only[A,B,C,L,S,X,a8,c,c9,d4,f,g1,h,j,p,q,q8,r,t,u,x]};{rcases P with P|P;{linarith only[A,B,C,D,I,J,P,W,X,a2,a9,b6,b7,c,c9,f,f2,h4,j,q8,r,u,x,y]};{rcases f5 with f5|f5;{linarith only[B,I,L,S,W,X,a2,a7,a8,a9,c,c4,c8,d0,f2,f5,h,j,n,p,q,r,t,u,x]};{rcases a3 with a3|a3;{rcases V with V|V;{rcases a0 with a0|a0;{linarith only[A,B,F,J,L,P,Q,W,X,a0,a4,b4,c,f,f5,h,j,q,t,u]};{rcases e9 with e9|e9<;>linarith only[B,D,G,I,K,L,N,S,U,V,W,X,a0,a3,b3,c,c8,e9,f,f2,h,h4,j,n,p,q,r,t,u,x]}};{linarith only[B,I,L,N,S,V,W,X,a3,c,f,f2,h,h4,j,n,p,q,r,t,x,y]}};{rcases a1 with a1|a1;{rcases e3 with e3|e3;{rcases b1 with b1|b1;{linarith only[A,B,E,F,J,M,P,Q,a1,a3,a4,a6,b1,b6,c,e3,f,f5,h,q,t,u,x]};{rcases f1 with f1|f1<;>linarith only[B,I,L,N,P,Q,S,U,X,a1,a4,a8,b1,c,c8,e3,f,f1,f2,h,h4,j,n,p,q,r,t,u,x]}};{linarith only[B,F,L,M,N,S,W,a8,c,c7,c8,e3,f,f2,f5,h,j,p,q,r,t,u,x]}};{linarith only[C,D,G,I,J,W,X,a1,a3,b2,b6,b7,b9,c,c4,f,f2,h4,j,n,r,x,y]}}}}}}}
                        ·rcases e6 with e6|e6
                         ·linarith only[C,E,F,J,L,M,N,a6,b2,b9,c,c8,e6,e7,f,f2,h,n,r,t,x,y]
                         ·rcases j5 with j5|j5
                          ·rcases h6 with h6|h6
                           {rcases b0 with b0|b0;{rcases e3 with e3|e3;{linarith only[D,E,G,I,J,K,N,a6,b6,b9,c,d8,e0,e3,f,h,h6,j2,j5,n,r,u,x,y]};{rcases k1 with k1|k1;{linarith only[C,D,E,F,G,K,M,N,a6,a7,b0,b2,b9,c,d7,f,h6,j2,j5,k1,n,p,r,x,y]};{rcases m7 with m7|m7;{rcases a3 with a3|a3;{rcases j6 with j6|j6;{linarith only[A,C,D,E,F,G,S,a3,b0,b7,b9,c,d7,d8,e3,f,h6,j,j2,j6,n,p,r,x,y]};{rcases l1 with l1|l1;{linarith only[B,E,I,J,Q,a6,b6,c,c2,e0,f,h,j6,k1,l1,n,q,t,u,x,y]};{rcases q7 with q7|q7<;>linarith only[A,C,D,E,G,I,J,L,S,U,a3,b7,c,c4,c8,c9,d2,d7,d8,f,h,h6,j,j2,l1,m7,n,p,q,q7,r,t,x,y]}}};{linarith only[A,D,E,F,G,J,N,Q,a3,b0,b6,b7,b9,c,h,h6,j,j2,k1,m7,n,u,x,y]}};{linarith only[E,M,a8,c7,e7,j2,m7]}}}};{linarith only[A,D,E,F,G,J,K,M,N,b0,b4,b6,b9,c,e7,h,h6,j,j2,j5,n,r,u,x,y]}}
                           ·rcases g0 with g0|g0
                            ·linarith only[X,g0,p9]
                            ·rcases P with P|P
                             ·linarith only[A,B,C,I,K,P,X,a8,b7,c,c9,e6,f,j,j5,n,p,q,r,t,u,x,y]
                             ·rcases f6 with f6|f6
                              ·linarith only[X,a7,b7,d0,e0,f6,g0,h6,j]
                              ·rcases V with V|V
                               ·rcases e9 with e9|e9
                                ·rcases b1 with b1|b1
                                 ·linarith only[A,D,E,G,K,a6,b1,e9,f,g0,h,h6,n,q,r,x,y]
                                 ·rcases j3 with j3|j3
                                  {rcases k7 with k7|k7;{linarith only[D,E,G,K,M,V,a7,b9,c8,g0,h6,j3,k7,n,r,x,y]};{rcases a1 with a1|a1;{linarith only[A,B,F,K,L,M,P,S,U,X,a1,a8,c,f6,g0,h,h6,j,j3,n,p,q,r,t,u,x]};{rcases e3 with e3|e3;{linarith only[A,D,F,G,J,K,N,Q,b4,b6,b9,c,c1,c7,e0,e3,f,f6,h,j3,k7,n,u,y]};{rcases n8 with n8|n8;{linarith only[A,C,D,F,G,J,K,N,a1,b4,b6,c,c9,f,f6,g0,h,h6,j,j2,n,n8,q,r,u,x,y]};{rcases a3 with a3|a3;{rcases r8 with r8|r8<;>linarith only[A,C,D,F,G,I,J,K,M,V,a1,a3,b3,b6,b7,c,c4,c7,d7,e3,f,f6,j,j3,k5,n,n8,p,q,r,r8,t,u,x,y]};{linarith only[A,C,D,G,I,J,X,a1,a2,a3,a9,b3,b6,b9,c,c4,d7,j,k7,n,n8,r,u,x,y]}}}}}}
                                  {rcases f5 with f5|f5;{rcases e3 with e3|e3;{linarith only[X,a7,b7,d0,e0,e3,f5,j]};{rcases d9 with d9|d9;{linarith only[B,I,L,P,Q,S,X,a8,b1,b3,b7,c,c8,d9,e3,h,j,j3,p,t,u]};{rcases h5 with h5|h5<;>linarith only[A,B,C,F,G,I,K,L,M,N,S,X,a7,a8,b3,c,c4,c9,d0,d9,e3,f,g1,h,h5,j,n,p,q,r,t,u,x,y]}}};{rcases d9 with d9|d9;{linarith only[B,C,F,J,M,P,V,X,b1,b2,b3,b6,b7,b9,c,c7,d9,f,f5,j,j3,r,t,x]};{rcases n3 with n3|n3;{rcases n9 with n9|n9;{rcases d5 with d5|d5;{rcases k7 with k7|k7<;>linarith only[A,B,C,D,F,G,J,K,M,N,Q,S,V,X,a7,b4,b6,b7,c,c7,c9,d3,d5,d7,e9,f,f5,g2,j,k7,n,n3,n9,p,q,r,t1,u,x,y]};{linarith only[B,C,F,G,K,X,b7,c,d5,d7,e9,f,j,n,n3,n9,p,q,r,t1,u,x,y]}};{linarith only[B,E,F,J,K,M,P,Q,V,a6,b6,c,c7,c8,d9,e9,f,f5,h,n9,q,t,x]}};{linarith only[A,B,D,E,F,G,J,K,M,a6,b6,b9,c,d9,e9,f,f5,h,n,n3,r,t3,u,x,y]}}}}
                                ·linarith only[A,B,I,L,P,Q,S,X,a8,b3,c,e9,f,f2,h,h4,j,p,q,t,u]
                               ·linarith only[B,F,L,M,N,Q,V,X,a8,c,d8,e6,f,f6,g2,h,j,n,p,q,r,y]
                          ·linarith only[A,F,J,L,M,N,Q,X,b3,b6,b7,c,c7,d4,e7,f2,h,j,j5,t,u,x]
                       ·linarith only[X,a7,b7,d0,d3,e0,h4,j]
                     {rcases e9 with e9|e9;{linarith only[A,C,D,E,F,G,J,K,M,N,a4,a6,b2,b6,b9,c,c7,d3,e9,f,h,n,u,x,y]};{rcases P with P|P;{linarith only[A,B,C,E,F,J,M,P,Q,a4,b6,c,c7,c9,d3,f,h,j,n,q,t,u,x,y]};{rcases f1 with f1|f1;{linarith only[A,B,E,F,J,M,P,Q,a4,b3,b6,b7,c,c7,d3,e9,f1,h,j,q,t,u,x]};{rcases b8 with b8|b8;{linarith only[A,B,C,F,J,M,P,Q,U,a4,b6,b8,c,c9,d3,f,g1,h,j,n,q,t,u,x]};{rcases g6 with g6|g6;{linarith only[A,B,C,E,F,G,J,M,a4,b6,b8,b9,c,c9,d3,f,g6,h,j,k5,n,u,x,y]};{rcases j4 with j4|j4;{rcases f8 with f8|f8;{rcases e8 with e8|e8;{rcases e2 with e2|e2;{linarith only[A,B,D,E,F,G,J,K,M,Q,a4,b6,b8,c,c7,e2,f,f1,h,j4,q,u,x]};{rcases g8 with g8|g8<;>linarith only[A,C,G,K,M,N,P,X,a7,c,c4,c9,d7,e2,e8,f,f8,g6,g8,j,j4,k5,n,p,q,r,t,u,x,y]}};{linarith only[E,M,a8,c7,d3,e8]}};{linarith only[A,B,C,D,G,I,J,Q,X,a4,b3,b6,b7,b9,c,c9,e0,e9,f8,j,n,u,x,y]}};{linarith only[A,B,C,F,J,M,N,Q,X,a2,a4,a9,b3,b4,b6,b8,c,c9,f,g2,j,j4,n,q,u]}}}}}}}
                    ·linarith only[C,E,G,I,J,K,M,N,a6,b2,b7,c,c2,c7,d7,d8,e4,e7,f,p,q,r,t,x]
                   ·linarith only[d2,t,x]
                   ·rcases e8 with e8|e8
                    {rcases m9 with m9|m9;{linarith only[A,F,G,J,N,Q,X,a4,a7,b6,c,c1,d0,e0,e8,f,h,j,m9,n,t,u,x,y]};{rcases e6 with e6|e6;{linarith only[B,C,E,F,J,M,N,a4,a6,b2,b6,c,c1,c7,e0,e6,e8,f,h,m9,n,t,u,x,y]};{rcases e9 with e9|e9;{linarith only[A,D,E,F,G,J,K,M,Q,a6,b6,c,c1,c4,e0,e6,e8,e9,f,h,m9,n,u,x,y]};{rcases d3 with d3|d3;{linarith only[X,a7,b7,d0,d3,e0,e8,j]};{rcases c5 with c5|c5;{rcases f2 with f2|f2;{rcases f1 with f1|f1;{linarith only[A,B,C,F,G,J,X,b4,b7,c,c5,d3,d7,e6,f,f1,f2,j,q,t,u]};{rcases j4 with j4|j4;{rcases I with I|I;{rcases s0 with s0|s0;{rcases e2 with e2|e2<;>linarith only[A,C,D,E,I,J,K,X,a4,a6,b3,b7,c,c4,c5,d7,e2,e6,e8,e9,f,f1,f2,h,j,j4,q,s0,t,u,x]};{linarith only[C,D,E,G,I,J,K,M,N,a7,b6,c,c5,c9,e8,f,f2,h,j4,n,r,s0,u,x,y]}};{linarith only[A,B,C,E,I,J,N,a4,b2,c,c5,d7,d8,e0,e6,e8,f,f1,j,j4,q,t]}};{linarith only[A,B,C,F,J,L,M,N,Q,X,a4,b3,b7,c,c9,d3,f,f0,j,j4,q,t,u]}}};{linarith only[A,B,C,F,J,M,N,X,a2,a9,b3,b6,c,c5,c9,d3,e9,f,f2,j,k5,n,q,t,u,y]}};{linarith only[A,F,J,L,M,N,X,a4,c,c1,c5,d3,e0,e8,f,h,j,n,q,r,t,u,y]}}}}}}
                    ·rcases W with W|W
                     ·rcases k4 with k4|k4
                      ·linarith only[B,E,F,J,L,M,N,a4,c,c1,c2,c7,c8,e7,f,h,j,k4,n,q,r,t,y]
                      {rcases m1 with m1|m1;{linarith only[E,J,M,U,c1,c7,d2,d4,d8,e7,m1,n,r,t,x,y]};{rcases b0 with b0|b0;{rcases f4 with f4|f4;{linarith only[F,G,Q,U,W,a4,b0,c,c4,c8,f,f4,h,k4,n,p,r,t,x,y]};{rcases d3 with d3|d3;{rcases f5 with f5|f5;{rcases d1 with d1|d1;{rcases k1 with k1|k1;{linarith only[D,F,G,J,L,N,W,X,b4,c,c7,c8,d1,e7,f,f5,h,j,k1,n,r,x,y]};{rcases j6 with j6|j6;{linarith only[A,D,F,G,J,N,W,X,b4,b7,c,c7,d1,e7,f5,h,j,j6,n,r,u,x,y]};{rcases V with V|V;{rcases k2 with k2|k2;{rcases r0 with r0|r0;{linarith only[A,C,E,F,J,M,Q,a6,b7,c,c4,c9,d1,d2,e7,f,q,r0,t,u]};{rcases r4 with r4|r4;{linarith only[D,E,F,G,J,K,M,N,W,a6,b6,c,c7,d1,f,h,j6,k2,n,r4,u,x,y]};{rcases c5 with c5|c5<;>linarith only[C,D,E,F,G,J,K,M,N,S,V,W,X,a7,b0,b4,b7,c,c5,c7,d1,d7,e7,f,h,j,j6,k2,n,p,r,r0,r4,u,x,y]}}};{linarith only[C,E,F,G,J,M,Q,W,b2,b3,b7,c,c4,c7,d1,e7,f,j,j6,k1,k2,q,t]}};{linarith only[B,F,J,L,M,N,Q,V,X,c,c2,d8,e7,f,h,j,k1,n,q,r,t,y]}}}};{linarith only[A,C,F,G,N,S,W,X,a7,b0,b7,c,c1,d1,d7,e7,f,f5,g2,j,q,u]}};{rcases a0 with a0|a0;{rcases c5 with c5|c5<;>linarith only[C,D,F,G,J,M,N,S,W,X,a0,a2,a7,a9,b0,b2,b7,c,c1,c5,c7,d3,f,f4,f5,h,j,m1,p,q,r,u,y]};{linarith only[C,D,E,F,G,J,M,N,W,a0,b2,b6,c,c1,c7,f,f5,h,j,k4,m1,n,x,y]}}};{linarith only[E,M,a8,c7,d3,e8]}}};{linarith only[C,D,E,F,G,J,M,N,Q,W,b0,b2,b4,b6,c,c1,e7,h,j,m1,n,u,x,y]}}}
                     ·rcases e6 with e6|e6
                      ·linarith only[B,E,F,L,N,W,a2,a4,a6,a9,c,c0,c8,d0,e6,f,h,p,r,t,x,y]
                      ·rcases P with P|P
                       ·linarith only[A,B,C,L,P,W,X,c,c9,e6,f,g1,h,j,n,p,q,r,t,u,y]
                       ·rcases f6 with f6|f6
                        ·linarith only[W,X,a7,b7,d0,e0,f6,j]
                        ·rcases k8 with k8|k8
                         ·linarith only[A,B,L,P,S,W,X,a4,a8,c,c1,f,f0,h,j,k8,p,q,t,u]
                         ·rcases d1 with d1|d1
                          ·rcases a0 with a0|a0
                           ·linarith only[A,F,G,J,N,Q,W,X,a0,a4,b4,c,c7,d1,e0,f6,h,j,k8,q,u]
                           ·rcases e1 with e1|e1
                            ·rcases a1 with a1|a1
                             {rcases b1 with b1|b1;{linarith only[A,D,E,K,P,S,U,a1,a6,a8,b1,c0,e1,f,h,n,p,q,r]};{rcases V with V|V;{rcases a3 with a3|a3;{linarith only[A,L,N,P,S,U,X,a1,a2,a3,a9,b1,c,f,f0,h,j,p,q,r,t,u]};{rcases l9 with l9|l9;{rcases h5 with h5|h5;{linarith only[B,E,J,K,P,Q,V,a1,a3,a6,b1,c,c8,d1,f,g1,h,h5,l9,t,x]};{rcases d9 with d9|d9;{linarith only[d9,e1,h5]};{rcases h7 with h7|h7;{rcases e2 with e2|e2;{linarith only[A,D,G,L,S,a2,a8,a9,c0,d9,e2,h7,k8,n,p,q,r]};{rcases l2 with l2|l2<;>linarith only[A,B,F,K,L,N,P,S,U,X,a1,a8,b3,c,c1,d0,e2,f,f0,h,h7,j,l2,l9,n,p,q,t,u]}};{rcases f1 with f1|f1;{linarith only[B,E,J,P,Q,a1,a3,a6,b1,c,d1,e6,f,f1,g1,h,h7,t,u,x]};{rcases e2 with e2|e2;{linarith only[A,D,G,X,a4,b7,e2,e8,f1,j,k8,q]};{rcases f2 with f2|f2<;>linarith only[A,B,F,L,N,P,Q,S,X,a1,a2,a8,a9,c,c0,d0,e2,e6,e8,f,f2,g1,h,h7,j,n,p,q,r,t,u]}}}}}};{rcases b0 with b0|b0;{linarith only[A,F,N,P,S,U,W,X,a1,a2,a8,a9,b0,c,f,h,j,l9,n,p,q,r,t,u]};{rcases r9 with r9|r9;{linarith only[A,E,J,M,U,V,W,a2,a9,b0,c1,f6,k8,l9,p,r,r9]};{rcases j3 with j3|j3<;>linarith only[A,F,K,L,N,P,S,U,a1,a2,a8,a9,b3,c,c1,d0,f,h,j3,l9,n,p,q,r,r9,t,u]}}}}};{linarith only[F,L,M,N,P,S,V,X,a1,a8,c,c0,d8,e6,f,f6,h,j,p,q,r,t]}}}
                             {rcases g5 with g5|g5;{rcases b1 with b1|b1;{linarith only[A,D,E,G,K,a6,b1,e1,f,g5,h,n,q,r,y]};{rcases f8 with f8|f8;{rcases I with I|I;{rcases V with V|V;{rcases h7 with h7|h7;{rcases h3 with h3|h3;{rcases a3 with a3|a3;{rcases r7 with r7|r7<;>linarith only[A,B,C,D,E,F,G,I,M,S,V,W,X,a1,a3,a6,b7,c,c4,c9,f,f6,f8,g5,h3,h7,j,p,q,r,r7,t,u,x]};{linarith only[A,B,D,F,G,J,M,W,X,a1,a3,b6,b7,c,d1,f6,h,h7,j,n,r,u,x,y]}};{linarith only[C,D,G,I,J,N,W,X,a1,b7,c,d7,f,g5,h3,h7,j,n,r,u,x,y]}};{rcases h5 with h5|h5;{linarith only[B,E,I,J,K,P,Q,V,a6,b1,c,c8,d1,e0,f,f8,h,h5,h7,t,x]};{rcases g6 with g6|g6;{linarith only[A,B,D,G,I,J,X,a1,b3,b6,b7,c,d1,e8,g6,h,h5,j,n,r,u,x,y]};{rcases e2 with e2|e2;{linarith only[A,D,G,X,a1,b3,b7,e2,e8,g5,h5,j,n,q,r,y]};{rcases l2 with l2|l2<;>linarith only[A,B,C,E,G,I,J,K,X,a1,a2,a6,a9,b3,b7,c,c9,d1,d7,e0,e2,e8,f,f8,g5,g6,h,h7,j,l2,n,p,q,r,t,u,x,y]}}}}};{linarith only[F,G,J,L,M,Q,V,X,a1,c,c4,d8,e6,f,f6,h,j,n,q,r,t,y]}};{linarith only[A,C,I,J,N,W,X,a1,b1,b2,b4,b7,c,c7,c9,e1,f,f6,g5,j,n,p,q,r,t,y]}};{linarith only[A,D,F,G,J,M,N,X,b1,b6,b7,c,d1,e0,e8,f6,f8,h,j,n,r,u,x,y]}}};{linarith only[A,D,F,G,J,M,N,X,a1,a2,a9,c,d1,e0,e6,f,f6,g5,h,j,r,u,x,y]}}
                            ·linarith only[B,F,J,L,M,Q,W,X,a0,a2,a9,b3,c,c4,e1,e6,f6,h,j,k8,n,r,t,u,x]
                          {rcases a0 with a0|a0;{linarith only[A,F,G,J,L,M,Q,W,X,a0,a2,a4,a9,b6,c,c4,d1,e8,f6,h,j,k8,n,q,u]};{rcases f2 with f2|f2;{linarith only[F,L,N,S,X,a0,a8,c,c1,d0,d1,e6,e8,f,f2,h,j,q,t,u]};{rcases V with V|V;{rcases l7 with l7|l7;{linarith only[E,P,V,W,a6,b6,c1,c8,d1,f,f2,h,l7,n,t,x,y]};{rcases b0 with b0|b0;{linarith only[A,C,F,L,P,W,X,a2,a9,b0,b6,c,c1,c4,d1,d7,f,j,l7,n,q,t,u]};{rcases a1 with a1|a1;{linarith only[A,F,L,M,N,P,S,X,a1,a8,c,c1,d1,f,f6,h,j,l7,q,t,u]};{rcases a3 with a3|a3;{rcases I with I|I<;>linarith only[A,C,E,I,J,L,M,N,P,S,W,a1,a2,a3,a9,b0,b2,b3,b6,c,c1,d1,d7,e8,f,f6,j,l7,n,q,t,u]};{linarith only[A,D,F,G,J,N,Q,a1,a2,a3,a9,b4,b6,c,c1,f,f6,h,l7,n,u,x,y]}}}}};{linarith only[F,L,M,N,P,V,a2,a8,a9,b6,c,c1,d1,d8,e6,f,f6,h,j,n,q,t,y]}}}}
            ·linarith only[A,B,L,Q,X,a4,b3,b7,c,c2,e4,f3,f9,g1,h,j,p,t,u]
        ·linarith only[A,N,Q,U,a2,a4,a9,c,c6,f,f0,f9,h,j9,k3,n,p,t]
    ·linarith only[A,C,M,N,Q,U,a4,a7,b7,c,c6,d7,f0,f9,g2,j,j1,p,q,u]
 ·linarith only[A,C,L,M,N,Q,U,b2,b3,c,c6,f0,h1,j,j1,j8,p,q,t,u]
