import ProximityPrize.SubmissionBinaryLower.CpTree60h
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 131725000 in
theorem tree_j {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0≤ i-b)
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (r:0≤ 1-i-H)
 (l4:0≤ -H+e)
 (a0:0≤ a)
 (p:0≤ a-z)
 (h8:0≤ z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (f6:0≤ k+2*i)
 (d4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (e8:0≤ yy)
 (c0:0≤ -g∨0≤ -yy)
 (t:0≤ -l+2*s-o)
 (P:0≤ -s∨0≤ l-2*s+o)
 (f4:0≤ 1+2*o+i)
 (c7:0≤ 1+2*d+i)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (e3:0≤ 1+4*R-e+π₀)
 (G:0≤ 1+4*T+π₀)
 (w:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (b6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a8:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (u:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (j:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (N:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (b0:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (h1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (j3:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (I:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (W:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (b2:0≤ -xr+yr∨0≤ yr)
 (a4:0≤ -xr∨0≤ -yr)
 (e4:0≤ uu-zz∨0≤ -yr+uu)
 (d8:0≤ yr-uu∨0≤ yr-zz)
 (d6:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g)
 (b4:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (D:0≤ 2+yy+v-g)
 (b3:0≤ 2+yy+v-g+zz)
 (b1:0≤ 2+yy+v-g+xr-yr+zz)
 (f9:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (f1:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (h2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (c2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (l5:0≤ rA)
 (g3:0≤ 2-rA)
 (d5:0≤ yy+v-g+rA)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (e6:0≤ yy+v-g+zz+rB)
 (l7:0≤ rC)
 (l3:0≤ 2-rC)
 (l2:0≤ yy+v-g+xr-yr+zz+rC)
 (a2:0≤ -R+T∨0≤ -4+R-T)
 (j6:0≤ -2-uu+zz∨0≤ uu-zz)
 (h9:0≤ -4-k-2*z∨0≤ k+2*z)
 (g0:0≤ -a-z∨0≤ -2+a+z)
 (g6:0≤ -z∨0≤ -1+z)
 (c5:0≤ -1-R∨0≤ R)
 (L:0≤ -xr∨0≤ -2+xr)
 (j0:0≤ -xr-rB∨0≤ -4+xr+rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (f7:0≤ -2-uu∨0≤ uu)
 (b7:0≤ -yr∨0≤ -2+yr)
 (B:0≤ -2-k∨0≤ k)
 (e9:0≤ -s∨0≤ -1+s)
 (X:0≤ -d∨0≤ -1+d)
 (d1:0≤ -i∨0≤ -1+i)
 (a6:0≤ -b∨0≤ -1+b)
 (k0:0≤ -2-R∨0≤ 1+R)
 (a1:0≤ -H∨0≤ -1+H)
 (j9:0≤ -e∨0≤ -1+e)
 (h4:0≤ -yr+uu∨0≤ -2+yr-uu)
 (f5:0≤ -4-k+2*z∨0≤ k-2*z)
 (f8:0≤ -xr-uu+2*rA∨0≤ -4+xr+uu-2*rA)
 (h5:0≤ -rB∨0≤ -2+rB)
 (k1:0≤ -rA∨0≤ -2+rA)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (e0:0≤ -xr+uu∨0≤ -4+xr-uu)
 (k3:0≤ -4-xr+rB∨0≤ xr-rB)
 (a5:0≤ -zz∨0≤ -2+zz)
 (h6:0≤ -4-xr+uu∨0≤ xr-uu)
 (g7:0≤ -4-k-2*z+2*zz∨0≤ k+2*z-2*zz)
 (g1:0≤ -2-xr∨0≤ xr)
 (d2:0≤ -2-zz∨0≤ zz)
 (c8:0≤ -2-yr∨0≤ yr)
 (d7:0≤ -2-k+xr∨0≤ k-xr)
 (g5:0≤ -yr-rC∨0≤ -4+yr+rC)
 (j1:0≤ -xr+zz∨0≤ -2+xr-zz)
 (e1:0≤ -m∨0≤ -1+m)
 (k5:0≤ -zz+rA∨0≤ -2+zz-rA)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (d3:0≤ -4-yy+g+rA∨0≤ yy-g-rA)
 (g9:0≤ -yy+g-rA∨0≤ -4+yy-g+rA)
 (j4:0≤ -v∨0≤ -1+v)
 (h7:0≤ -4-xr+2*zz+rB∨0≤ xr-2*zz-rB)
 (k6:0≤ -8-xr-rB∨0≤ 4+xr+rB)
 (k7:0≤ -8-uu-rB∨0≤ 4+uu+rB)
 (k8:0≤ -yy+g+rA∨0≤ -4+yy-g-rA)
 (f2:0≤ -k+zz∨0≤ -2+k-zz)
 (k9:0≤ -R-T∨0≤ -2+R+T)
 (h0:0≤ -k+2*a∨0≤ -4+k-2*a)
 (j5:0≤ -4-2*k+R-T∨0≤ 2*k-R+T)
 (l0:0≤ -xr-yr∨0≤ -2+xr+yr)
 (j2:0≤ -4-xr-uu+2*zz∨0≤ xr+uu-2*zz)
 (f3:0≤ -k∨0≤ -2+k)
 (l1:0≤ -2-zz+rC∨0≤ zz-rC)
 (b5:0≤ -1-d∨0≤ d)
 (f0:0≤ -2-yy+g∨0≤ yy-g)
 (j7:0≤ -4-yy+g-rA∨0≤ yy-g+rA)
 (g4:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (j8:0≤ -4-k-2*a+2*zz∨0≤ k+2*a-2*zz)
 (k2:0≤ -8-xr-uu+2*zz∨0≤ 4+xr+uu-2*zz)
 (k4:0≤ -k+2*a+xr+uu∨0≤ -4+k-2*a-xr-uu)
 (g8:0≤ -k+2*z+xr+uu∨0≤ -4+k-2*z-xr-uu):0≤2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v:=by
 by_contra! he
 have c:2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v≤ -1:=by clear * - he;omega
 rcases f with f|f|f
 ·linarith only[A,c,c2,d9,e2,f,h,l4,p,q,t]
 ·rcases C with C|C
  ·rcases b4 with b4|b4
   {rcases b6 with b6|b6;{rcases L with L|L;{rcases B with B|B;{rcases a6 with a6|a6;{linarith only[F,a6,a8,a9,b4,c,c9,f,f6,q,x,y]};{rcases N with N|N|N|N|N;{linarith only[N,a6]};{rcases u with u|u|u<;>linarith only[B,N,a6,a7,q,u,y]};{rcases I with I|I<;>linarith only[B,I,N,U,V,a9,b4,b6,e3,f,q,r,x,y]};{linarith only[B,N]};{rcases I with I|I<;>linarith only[B,I,N,a0,a6,a7,b4,c6,f,f6,h,r,x]}}};{linarith only[B,E,F,J,K,L,S,U,a9,b3,b4,b6,c,c2,e3,f,h,q,x]}};{rcases b8 with b8|b8<;>linarith only[C,F,L,Q,a8,b4,b8,c,c2,c6,c9,e2,f,f1,h,r,t,x]}};{rcases d2 with d2|d2;{linarith only[J,Q,U,V,W,a7,b1,b4,c,c1,c6,d2,f,f6,f9,h,q,r,x,y]};{rcases u with u|u|u;{linarith only[F,a9,b4,b6,c,c6,c9,e3,f,f6,q,u,x]};{rcases j with j|j|j;{linarith only[C,E,F,K,a9,b4,b6,c,d2,e3,f,j,q,r,u,x]};{rcases g1 with g1|g1;{linarith only[E,J,K,S,W,b1,b4,c,d2,f,f6,g1,h,h2,p,q,x,y]};{rcases c5 with c5|c5<;>linarith only[E,F,K,Q,b4,b6,c,c5,d2,e3,f,f6,g1,h,j,q,r,u,x]}};{rcases B with B|B;{linarith only[B,K,a7,j,r]};{rcases b8 with b8|b8<;>linarith only[B,C,F,K,b4,b6,b8,c,e3,f,h,q,r,x]}}};{rcases B with B|B;{linarith only[B,K,a7,r,u]};{rcases b8 with b8|b8<;>linarith only[B,C,F,K,b4,b6,b8,c,e3,f,h,q,r,x]}}}}}
   ·rcases b6 with b6|b6
    ·rcases h4 with h4|h4
     ·rcases j with j|j|j
      ·linarith only[F,a7,c,c6,d9,f,j,p,q,r,t,y]
      ·rcases a6 with a6|a6
       ·linarith only[F,a6,a7,c,c6,d9,f,p,q,r,t,y]
       ·rcases u with u|u|u
        ·linarith only[a6,u]
        {rcases e7 with e7|e7;{rcases I with I|I;{rcases L with L|L;{rcases a2 with a2|a2;{rcases j0 with j0|j0;{rcases N with N|N|N|N|N<;>linarith only[E,I,K,L,N,S,V,a2,a6,b4,b6,c,e3,e6,e7,f,h,h2,j,j0,q,r,u]};{linarith only[L,h3,j0]}};{linarith only[A,E,G,I,V,a2,a6,b3,b4,b6,c,e7,h,h2,j,r,u]}};{linarith only[L,Q,a6,c9,e7,h,h8,j,r]}};{rcases d2 with d2|d2;{rcases a2 with a2|a2;{linarith only[I,Q,U,V,W,a2,a7,a9,b1,b4,c,c1,c2,d2,e2,e7,f,h,r,x]};{rcases k6 with k6|k6<;>linarith only[E,G,I,Q,V,W,a2,a6,a8,b1,b3,b4,b6,c,e6,e7,f,f9,h,h3,j,k6,p,r,t,u]}};{rcases X with X|X;{rcases P with P|P;{linarith only[D,E,I,P,U,V,a6,c,c9,d2,e7,f,h,j,r,t,u]};{rcases g5 with g5|g5;{rcases N with N|N|N|N|N;{linarith only[N,a6]};{linarith only[N,u]};{linarith only[N,U,X,f,q,y]};{rcases B with B|B<;>linarith only[B,E,N,P,Q,W,X,a6,a8,b3,c,c6,e7,f,g5,h,j,l2,r,u]};{rcases a2 with a2|a2;{linarith only[E,I,N,P,Q,V,W,a2,a6,a7,b4,c,c6,e7,f,g5,h,l2,r,u]};{rcases k8 with k8|k8<;>linarith only[E,G,J,K,X,a2,a7,a8,b6,c,c6,d2,d5,f,f9,g3,h,j,k8,p,q,r,t,u,y]}}};{linarith only[E,I,P,Q,X,a3,a6,c,c9,e7,f,g5,h,j,l2,l3,r,u]}}};{linarith only[E,G,I,Q,V,W,X,a6,a8,b1,b4,b6,c,c2,d4,e3,e7,h,j,q,r]}}}};{linarith only[F,G,J,V,a8,b4,b6,c,e7,f,h,j,p,q,y]}}
        {rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases P with P|P;{linarith only[B,F,P,a0,a7,c,c6,f,h,t]};{rcases L with L|L;{rcases b2 with b2|b2<;>linarith only[B,D,G,J,K,L,P,S,V,a3,a6,b2,b4,b6,c,f,h,j,p,x]};{linarith only[D,F,G,L,P,Q,V,a6,a8,b4,b6,c,c9,f,h,j,p,r,x]}}}}
      {rcases h5 with h5|h5;{rcases B with B|B;{linarith only[B,a7,j,q,y]};{rcases h1 with h1|h1|h1;{linarith only[B,E,a0,a7,c,c9,e6,f,h,h1,h5,j,p,t]};{linarith only[B,E,J,b6,c,c9,e6,f,h,h1,h5,j,p,q,t,x,y]};{rcases a4 with a4|a4<;>linarith only[B,C,E,G,J,K,S,W,a4,b4,b6,c,e6,f,h,h1,h5,j,p,q,t,y]}}};{rcases B with B|B;{linarith only[B,a7,j,q,y]};{rcases f7 with f7|f7;{rcases n with n|n|n;{linarith only[B,E,F,W,a8,b3,c,c6,f,f7,h,h4,h8,j,n,p,t]};{linarith only[B,E,J,U,V,W,a8,b3,c,e2,f,f7,h,h4,j,n,t,x]};{rcases X with X|X;{linarith only[B,C,E,F,W,X,a8,b3,c,c3,f,f7,h,h4,h8,n,p]};{rcases e7 with e7|e7<;>linarith only[B,C,D,F,G,J,V,X,b4,b6,c,e7,f,h,j,n,p,q,x,y]}}};{rcases P with P|P;{linarith only[B,F,P,a0,a7,c,c6,f,h,t]};{rcases a1 with a1|a1;{rcases b8 with b8|b8;{rcases b7 with b7|b7;{rcases a5 with a5|a5;{rcases L with L|L<;>linarith only[B,D,F,J,K,L,P,Q,S,a1,a5,a8,b4,b6,b8,c,c1,c3,c6,e3,f,f7,h,j,q,r,x]};{linarith only[B,C,D,E,G,J,P,V,W,a5,b4,b6,b7,c,f,h,j,p,q,y]}};{linarith only[B,D,F,G,J,P,V,b4,b6,b7,b8,c,c3,f,h,h4,j,p,x]}};{rcases k3 with k3|k3<;>linarith only[B,C,D,E,F,G,J,K,P,Q,S,V,W,a1,a8,b1,b4,b6,b8,c,c3,f,f7,h,h3,h5,j,k3,p,r,x]}};{linarith only[F,G,V,a0,a1,a7,a8,b4,b6,c,f,h,j,r]}}}}}}
     ·linarith only[C,E,G,J,Q,V,a3,b1,b6,c,c2,c4,c6,c9,d0,f,h,h4,p,q,r,y]
    ·rcases u with u|u|u
     ·linarith only[F,a7,c,c6,d9,f,p,q,r,t,u,y]
     {rcases d3 with d3|d3;{linarith only[d3,f,g3,x]};{rcases P with P|P;{linarith only[P,a7,c,c6,d3,d5,f,f6,h,p,t]};{rcases h6 with h6|h6;{linarith only[G,K,P,S,V,a9,b4,b6,c,c3,d3,d5,f,f6,h,h6,p,q,r]};{rcases j with j|j|j;{linarith only[C,P,V,a8,b4,c,d0,d3,d5,f,j,p]};{rcases k7 with k7|k7;{linarith only[E,G,Q,V,W,a8,b1,b6,c,c4,e6,f,f9,h,h6,j,k7,p,q,r,t,u,y]};{rcases N with N|N|N|N|N;{linarith only[J,N,V,a8,c,c6,d3,d5,f,f9,j,t,u]};{linarith only[N,u]};{linarith only[G,J,N,P,Q,U,V,b4,b6,c,c4,d0,d3,d5,f,h,h6,j,q,r]};{rcases X with X|X;{rcases b2 with b2|b2<;>linarith only[K,N,P,S,U,X,a3,b2,b6,c,d3,d5,e2,e3,f,h,j,q,u]};{linarith only[G,P,Q,V,X,b4,b6,c,c4,d0,d3,d4,d5,h,h6,j,p,q,r]}};{rcases k9 with k9|k9;{rcases a2 with a2|a2<;>linarith only[G,K,N,P,Q,U,V,a2,b4,b6,c,c4,d3,d5,e2,f,f6,h,h6,j,k9,q,r,u]};{linarith only[E,P,Q,V,W,a7,a9,b1,b3,b4,c,c3,d0,f,h,h3,k7,k9,p,r,u]}}}};{rcases b2 with b2|b2<;>linarith only[C,G,K,P,S,V,a3,a7,b2,b4,b6,c,d3,d5,e3,f,h,j,p,q,r,u,y]}}}}}
     {rcases P with P|P;{linarith only[D,P,a7,c,c6,f,h,p,t,u,x]};{rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases a1 with a1|a1;{rcases e0 with e0|e0;{rcases k1 with k1|k1;{linarith only[B,G,K,P,S,V,b4,b6,c,c3,d5,e0,f,h,k1,p,q,u,x,y]};{rcases g9 with g9|g9<;>linarith only[B,D,G,K,P,S,V,b4,b6,c,c3,e0,f,g3,g9,h,k1,p,q,u,x,y]}};{linarith only[C,D,G,P,Q,V,a1,a8,b4,b6,c,c4,e0,f,h,p,q,r,x]}};{linarith only[C,F,G,V,a0,a1,a8,b4,b6,c,f,h,q,r,u]}}}}
  ·rcases e4 with e4|e4
   ·rcases I with I|I
    ·rcases u with u|u|u
     ·linarith only[F,a7,c,c6,d9,f,p,q,r,t,u,y]
     {rcases j with j|j|j;{linarith only[F,a8,a9,c,d9,f,j,p,q,r,t,u,y]};{rcases c8 with c8|c8;{linarith only[C,F,I,V,W,a8,c,c8,f,h,h2,j,p,r,t,u]};{rcases X with X|X;{rcases N with N|N|N|N|N;{linarith only[F,N,X,a8,a9,c,f,q,u,y]};{linarith only[N,u]};{linarith only[N,U,X,f,q,y]};{rcases L with L|L<;>linarith only[C,F,K,L,N,Q,S,U,V,X,a7,a8,c,c9,f,h,j,r,u]};{linarith only[C,F,N,X,a3,a7,c,c8,f,f6,h,u]}};{linarith only[C,F,I,V,X,a3,a9,c,c8,d4,h,j,r,u]}}};{rcases d2 with d2|d2;{linarith only[C,I,J,U,V,a7,a8,b3,c,c1,c2,d2,f,h,j,r,x]};{rcases B with B|B;{linarith only[B,a7,j,q,y]};{rcases n with n|n|n;{linarith only[B,E,F,U,b3,c,c6,c9,e2,f,h,n,t,u]};{rcases a4 with a4|a4;{linarith only[B,C,E,F,J,K,S,a4,b3,c,d2,f,h,j,n,t,x]};{rcases L with L|L<;>linarith only[B,C,D,E,F,J,K,L,Q,S,U,V,W,a4,b3,c,d2,e8,f,h,j,n,r,t,x]}};{rcases a4 with a4|a4;{linarith only[B,C,F,J,K,S,a4,b3,c,c1,c3,d2,e4,f,h,j,n,t,x]};{rcases L with L|L<;>linarith only[B,C,D,F,J,K,L,Q,S,U,V,W,a4,b3,c,c1,c3,d2,e4,f,h,j,n,r,t,x]}}}}}}
     {rcases e9 with e9|e9;{linarith only[D,a7,c,c6,e9,f,h,p,t,u,x]};{rcases n with n|n|n;{linarith only[e9,n]};{rcases a5 with a5|a5;{rcases f5 with f5|f5<;>linarith only[C,D,F,J,U,V,a5,a7,c,c1,f,f5,h,h8,n,q,t,u,x,y]};{linarith only[C,D,E,J,V,a5,c,c9,f,h,n,p,q,t,u,x,y]}};{rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases a4 with a4|a4;{linarith only[B,F,J,K,S,a4,a8,b3,c,c1,c3,e4,f,h,n,t,u,x]};{rcases L with L|L<;>linarith only[B,C,D,F,J,K,L,Q,S,U,V,W,a4,a8,b3,c,c1,c3,e4,f,h,n,r,t,u,x]}}}}}
    ·rcases u with u|u|u
     ·linarith only[F,a7,c,c6,d9,f,p,q,r,t,u,y]
     {rcases j with j|j|j;{linarith only[F,a8,a9,c,d9,f,j,p,q,r,t,u,y]};{rcases a1 with a1|a1;{rcases l0 with l0|l0;{rcases g1 with g1|g1;{linarith only[C,D,F,I,S,V,a1,a8,c,c2,e8,f,g1,h,j,p,r]};{rcases c8 with c8|c8;{linarith only[C,F,Q,V,W,a1,a8,c,c8,f,g1,h,j,r,u]};{rcases X with X|X;{rcases N with N|N|N|N|N<;>linarith only[C,F,K,N,Q,S,U,V,X,a1,a3,a7,a8,a9,c,c8,f,g1,h,j,l0,q,r,u,y]};{linarith only[C,F,I,V,X,a1,a3,c,c8,d4,h,j,r,u]}}}};{linarith only[C,F,I,Q,V,a1,a3,c,c9,f,h,j,l0,r,u]}};{linarith only[F,a1,c,e2,f,f1,f9,h,r,t,u]}};{rcases d2 with d2|d2;{linarith only[C,I,J,U,V,a7,a8,b3,c,c1,c2,d2,f,h,j,r,x]};{rcases B with B|B;{linarith only[B,a7,j,q,y]};{rcases n with n|n|n;{linarith only[B,E,F,U,b3,c,c6,c9,e2,f,h,n,t,u]};{rcases a4 with a4|a4;{linarith only[B,C,E,F,J,K,S,a4,b3,c,d2,f,h,j,n,t,x]};{rcases L with L|L<;>linarith only[B,C,D,E,F,J,K,L,Q,S,U,V,W,a4,b3,c,d2,f,h,j,n,r,t,x]}};{rcases a4 with a4|a4;{linarith only[B,C,F,J,K,S,a4,b3,c,c1,c3,d2,e4,f,h,j,n,t,x]};{rcases L with L|L<;>linarith only[B,C,D,F,J,K,L,Q,S,U,V,W,a4,b3,c,c1,c3,d2,e4,f,h,j,n,r,t,x]}}}}}}
     {rcases d1 with d1|d1;{linarith only[F,a8,c,d1,d9,f,f1,h,p,r,t,u]};{rcases n with n|n|n;{linarith only[D,a7,c,c6,f,h,n,p,t,u,x]};{rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases X with X|X;{rcases L with L|L<;>linarith only[B,C,D,J,K,L,Q,S,X,a7,a8,c,c6,c9,d1,f,h,n,r,t,x]};{linarith only[C,E,J,V,X,b3,c,d4,h,n,q,t,u,x,y]}}};{rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases X with X|X;{rcases L with L|L<;>linarith only[B,C,F,K,L,Q,S,X,a7,a8,c,c1,c3,c6,c9,d1,e4,f,h,n,r,t,x]};{linarith only[C,J,V,X,b3,c,c1,c3,d4,e4,h,n,q,t,u,x,y]}}}}}
   ·rcases I with I|I
    ·rcases a1 with a1|a1
     ·rcases j with j|j|j
      ·linarith only[F,a7,c,c6,d9,f,j,p,q,r,t,y]
      {rcases L with L|L;{rcases c8 with c8|c8;{linarith only[C,D,F,I,V,W,a1,a8,c,c2,c8,f,h,j,p,r,x]};{rcases B with B|B;{rcases N with N|N|N|N|N;{linarith only[C,F,N,a7,c,c9,d9,f,p,q,r,t,y]};{rcases u with u|u|u<;>linarith only[B,F,N,a7,c,c6,d9,f,p,q,r,t,u,y]};{linarith only[B,C,I,N,U,V,a1,f,j,r]};{linarith only[B,N]};{linarith only[B,I,N,a0,f6,r]}};{linarith only[B,C,D,F,K,L,S,V,a0,a3,c,c2,c8,f,h,j,p,x]}}};{linarith only[C,F,L,Q,V,a0,a1,a8,c,c9,f,h,j,r]}}
      ·rcases B with B|B
       ·linarith only[B,a7,j,q,y]
       ·rcases L with L|L
        {rcases n with n|n|n;{linarith only[B,F,a0,a7,c,c6,f,h,n,t]};{linarith only[B,E,F,J,K,L,S,a8,b3,c,f,h,j,n,t,x]};{rcases w with w|w|w;{linarith only[B,C,D,F,G,J,K,L,S,V,a7,c,f,h,n,p,t,w,x]};{rcases e0 with e0|e0;{rcases f5 with f5|f5;{linarith only[B,J,f5]};{rcases l1 with l1|l1;{linarith only[B,C,D,F,G,K,S,c,c1,c3,e0,e8,f,f5,h,j,l1,l3,n,q,t,w]};{rcases j9 with j9|j9;{linarith only[F,G,K,S,V,a0,a8,c,c3,e0,f,h,j,j9,n,q,t,w]};{rcases e1 with e1|e1;{linarith only[B,C,D,E,F,G,K,S,V,W,a0,c,c3,e0,e1,f,h,j9,l1,l2,n,p,t,w]};{rcases c5 with c5|c5;{linarith only[D,G,K,L,S,V,c,c3,c5,e0,e1,f,f5,h,j,n,q,t,w,x,y]};{rcases j5 with j5|j5;{linarith only[B,G,I,K,a0,j,j5,q,r,w]};{rcases g9 with g9|g9<;>linarith only[C,D,G,K,L,S,V,c,c3,c5,d5,e0,f,g3,g9,h,j,j5,n,p,q,t,w,x]}}}}}}};{linarith only[A,C,F,G,K,L,S,V,a8,c,c4,e0,f1,h,j,n,p,q,t,w]}};{linarith only[B,C,E,F,G,J,K,L,S,a8,b3,c,f,h,j,n,t,w]}}}
        {rcases X with X|X;{linarith only[D,F,L,Q,X,a1,a8,c,c2,c6,c9,f,h,p,r,x]};{rcases n with n|n|n;{linarith only[C,D,L,Q,V,X,a1,c,d4,h,j,n,p,t,x]};{linarith only[C,D,J,L,Q,U,V,X,c,d4,h,j,n,q,r,t,x,y]};{rcases w with w|w|w;{linarith only[C,D,F,G,L,Q,V,X,c,d4,e3,h,j,n,p,q,r,t,w,x]};{rcases a2 with a2|a2;{linarith only[C,D,J,K,V,X,a2,c,d4,e3,h,j,n,q,r,t,w,x]};{rcases b9 with b9|b9<;>linarith only[C,D,F,G,J,K,L,Q,a0,a1,a2,b9,c,d4,f,h,j,n,p,q,r,t,w,x]}};{linarith only[D,G,J,L,Q,V,X,a1,a8,c,d4,e3,h,j,n,q,t,w,x,y]}}}}
     ·linarith only[F,a1,c,e2,f,f1,f9,h,p,r,t]
    ·rcases u with u|u|u
     ·linarith only[F,a7,c,c6,d9,f,p,q,r,t,u,y]
     ·rcases j with j|j|j
      ·linarith only[F,a8,a9,c,d9,f,j,p,q,r,t,u,y]
      {rcases c8 with c8|c8;{linarith only[C,F,I,V,W,a8,c,c2,c8,f,h,j,p,r,t,u]};{rcases N with N|N|N|N|N;{linarith only[C,F,N,V,a3,a8,a9,c,c8,f,j,q,u,y]};{linarith only[N,u]};{rcases X with X|X<;>linarith only[C,F,I,N,U,V,X,a3,a9,c,c8,d4,f,h,j,q,r,y]};{rcases L with L|L;{rcases X with X|X<;>linarith only[C,F,I,K,L,N,S,U,V,X,a3,a7,a9,c,c8,d4,f,h,j,r,u]};{linarith only[C,F,L,Q,U,V,a8,c,c9,f,h,j,r,u]}};{linarith only[C,F,I,N,V,a3,a9,c,c8,f,h,j,r,u]}}}
      {rcases f3 with f3|f3;{rcases f7 with f7|f7;{linarith only[C,I,W,a8,c4,d0,e4,f3,f7,r]};{rcases L with L|L;{rcases X with X|X;{linarith only[C,K,L,S,X,a7,f,j]};{rcases n with n|n|n;{linarith only[F,I,V,X,a7,c,d4,h,j,n,r,t,u]};{linarith only[C,E,J,V,X,b3,c,d4,h,j,n,q,t,x,y]};{rcases c5 with c5|c5;{rcases a5 with a5|a5<;>linarith only[C,D,E,J,K,L,S,V,X,a5,b3,c,c1,c3,c5,d4,e8,f,f7,h,j,n,q,t,y]};{linarith only[C,F,I,V,X,c,c3,c5,f3,f7,h,j,n,r,t,u]}}}};{linarith only[L,Q,c9,f3,j,r]}}};{rcases n with n|n|n;{linarith only[D,F,a8,c,c6,e2,f,f3,h,n,t,u,x]};{linarith only[C,D,F,J,U,V,c,c9,f,f3,h,j,n,t,x]};{rcases a2 with a2|a2;{linarith only[C,D,F,J,U,V,a2,c,c9,f,f3,h,j,n,t,x]};{rcases w with w|w|w;{linarith only[C,D,F,G,I,V,a2,a8,c,f,f3,h,n,p,r,t,w,x]};{rcases M with M|M;{linarith only[C,D,G,I,M,V,W,a2,c,c3,e4,f,h,j,n,p,q,r,u,w,x]};{rcases d3 with d3|d3;{linarith only[d3,f,g3,x]};{rcases b9 with b9|b9<;>linarith only[C,G,J,K,M,a2,b9,c,d3,d4,d5,f,f3,h,j,n,p,q,r,w,y]}}};{linarith only[C,G,a2,d4,f,w]}}}}}
     {rcases n with n|n|n;{linarith only[D,a7,c,c6,f,h,n,p,t,u,x]};{rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases g6 with g6|g6;{linarith only[B,C,D,F,U,V,c,c9,f,g6,h,n,t,u,x]};{rcases X with X|X;{rcases L with L|L<;>linarith only[B,C,F,K,L,Q,S,X,a7,a8,c,c6,c9,e2,f,g6,h,n,r,t,x]};{linarith only[C,E,J,V,X,b3,c,d4,h,n,q,t,u,x,y]}}}};{rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases a2 with a2|a2;{rcases g6 with g6|g6;{linarith only[B,C,D,F,U,V,a2,c,c9,e8,f,g6,h,n,t,u]};{rcases X with X|X;{rcases L with L|L<;>linarith only[B,C,F,K,L,Q,S,U,X,a2,a7,a8,c,c6,c9,e2,f,g6,h,n,r,t]};{linarith only[C,E,J,V,X,a2,b3,c,d4,h,n,q,t,u,y]}}};{rcases w with w|w|w;{linarith only[C,F,G,I,V,a0,a2,a7,c,f,f1,h,n,p,r,t,w]};{rcases c8 with c8|c8;{linarith only[C,G,J,W,a2,a8,c,c8,f,f1,h,n,p,q,t,w]};{rcases d3 with d3|d3;{linarith only[d3,e8,f,g3]};{rcases b9 with b9|b9<;>linarith only[C,G,I,J,K,a0,a2,a3,b9,c,c8,d3,d4,d5,f,h,n,p,q,r,t,u,w]}}};{linarith only[C,G,a2,d4,f,w]}}}}}
 ·rcases d6 with d6|d6
  ·rcases a4 with a4|a4
   ·rcases b7 with b7|b7
    ·rcases b2 with b2|b2
     ·rcases M with M|M
      {rcases I with I|I;{rcases c5 with c5|c5;{linarith only[A,D,I,J,M,U,W,b7,c,c2,c5,d6,f,h,q,r,y]};{rcases a1 with a1|a1;{rcases a5 with a5|a5<;>linarith only[A,D,E,I,M,S,U,W,a0,a1,a3,a5,b2,b7,c,c1,c2,c5,c7,f,h,p,r,x]};{linarith only[A,F,a1,c,e2,f1,f9,h,p,r,t]}}};{rcases a6 with a6|a6;{linarith only[A,F,I,M,a6,a8,a9,c,c2,c7,f,f1,p,r]};{rcases n with n|n|n;{linarith only[D,I,a6,c,c7,f,f4,h,n,p,r,t,x]};{linarith only[A,D,I,J,U,W,a6,b7,c,f,h,n,r,t,x]};{rcases e4 with e4|e4;{linarith only[A,D,I,J,U,W,a6,b7,c,c1,c3,e4,f,h,n,r,t,x]};{rcases e9 with e9|e9;{linarith only[D,I,U,a0,a6,c,c7,e9,f,h,p,r,t,x]};{rcases b5 with b5|b5<;>linarith only[A,D,I,M,W,a6,b5,c,c3,e4,e8,e9,f,h,n,p,q,r,y]}}}}}}
      {rcases u with u|u|u;{linarith only[A,F,K,M,S,a0,a3,a9,b2,c,f,f4,q,u,y]};{rcases j with j|j|j;{linarith only[A,F,K,M,S,U,a3,a9,b2,c,f,j,q,u,y]};{rcases P with P|P<;>linarith only[A,E,M,P,Q,U,W,a9,b1,b7,c,f,h,j,p,q,r,t,u,y]};{rcases n with n|n|n;{linarith only[A,E,M,Q,U,W,b1,b3,b7,c,f,h,j,n,p,r,t,u]};{linarith only[A,E,J,M,Q,U,W,b1,b7,c,f,h,j,n,p,q,r,t,x,y]};{rcases w with w|w|w;{linarith only[A,E,G,M,Q,U,W,b1,b7,c,f,h,j,n,p,q,r,t,u,w,y]};{rcases j6 with j6|j6<;>linarith only[A,D,E,G,J,K,M,Q,S,U,W,a3,b1,b2,b3,b7,c,c1,c3,c4,f,h,j,j6,n,p,q,r,t,u,w,x,y]};{linarith only[A,D,E,G,J,Q,U,W,b1,b7,c,f,h,j,n,p,q,r,t,w,x,y]}}}};{rcases n with n|n|n;{linarith only[A,D,E,M,Q,W,a0,b1,b7,c,f,f4,h,n,p,r,t,u,x]};{linarith only[A,E,J,M,Q,U,W,b1,b7,c,f,h,n,p,q,r,t,u,x,y]};{rcases w with w|w|w;{linarith only[A,E,G,M,Q,U,W,b1,b7,c,c7,f,h,n,p,q,r,t,u,w,y]};{rcases c5 with c5|c5;{linarith only[A,E,G,J,K,M,S,a4,b3,c,c5,f,h,n,q,r,u,w]};{rcases b5 with b5|b5;{rcases b0 with b0|b0<;>linarith only[A,D,E,G,K,M,Q,S,U,W,a0,a3,b0,b1,b2,b5,c,c5,f,h,n,p,q,r,u,w,x,y]};{linarith only[A,D,G,K,M,S,a3,b2,b5,c,f,h,n,p,q,r,u,w,x]}}};{linarith only[A,D,E,G,J,Q,U,W,b1,b7,c,f,h,n,p,q,r,t,u,w,x,y]}}}}
     ·rcases I with I|I
      {rcases b0 with b0|b0;{rcases M with M|M;{rcases c5 with c5|c5;{linarith only[A,D,I,J,M,U,W,b7,c,c2,c5,d6,f,h,q,r,y]};{rcases a6 with a6|a6;{linarith only[A,F,I,M,a6,c,c2,c5,c7,f1,f9,p,r]};{rcases a5 with a5|a5<;>linarith only[A,D,E,I,M,W,a0,a3,a5,a6,b2,b7,c,c1,c2,c5,c7,e8,f,f4,h,p,r]}}};{rcases j with j|j|j;{linarith only[A,F,I,M,U,W,a9,b0,b7,c,f,j,r,y]};{linarith only[D,I,M,U,W,b0,b7,c,c2,c7,f,h,j,p,r,x,y]};{rcases b5 with b5|b5<;>linarith only[A,D,I,J,M,U,W,b0,b5,b7,c,c2,c7,e8,f,h,j,p,q,r,x,y]}}};{rcases n with n|n|n;{linarith only[D,a0,a9,b0,c,c7,f,h,n,p,q,t,x,y]};{linarith only[D,K,S,W,a4,a9,b0,b7,c,c7,f,f4,h,n,p,q,t,x,y]};{rcases w with w|w|w;{linarith only[D,G,a0,a9,b0,c,c7,f,h,n,p,q,t,w,x,y]};{rcases j with j|j|j<;>linarith only[A,D,F,G,K,S,a0,a3,a4,a9,b0,b2,c,d0,f,h,j,n,p,q,t,w,x,y]};{linarith only[A,D,G,K,S,a0,a3,a4,a9,b0,b2,c,f,h,n,p,q,t,w,x,y]}}}}
      {rcases b0 with b0|b0;{rcases M with M|M;{rcases c5 with c5|c5;{linarith only[A,D,I,J,M,U,W,b7,c,c2,c5,d6,f,h,q,r,y]};{rcases a6 with a6|a6;{linarith only[A,F,I,M,a3,a6,b2,c,c2,c5,c7,f1,h2,p,r]};{rcases a5 with a5|a5<;>linarith only[A,D,E,I,M,Q,a0,a3,a5,a6,b1,b2,c,c1,c2,c5,c7,f,f4,h,p,r,x]}}};{rcases j with j|j|j;{linarith only[A,F,I,M,U,a9,b0,c,f,j,r,y]};{linarith only[D,I,M,U,a0,c,c2,c7,f,h,j,p,r,x]};{rcases n with n|n|n;{linarith only[D,I,M,c,c7,f,h,j,n,p,r,t,x]};{linarith only[A,D,I,J,M,U,W,b7,c,f,h,j,n,p,r,t,x]};{rcases B with B|B;{linarith only[B,a7,j,q,y]};{rcases w with w|w|w;{linarith only[A,B,E,G,M,U,W,b3,b7,c,f,h,j,n,p,t,w]};{rcases a5 with a5|a5<;>linarith only[A,B,D,E,G,J,K,M,S,U,a3,a4,a5,b0,b2,b3,c,c1,f,h,j,n,p,q,w,x,y]};{linarith only[A,B,D,G,J,K,S,U,a3,a4,b2,c,f,h,j,n,p,t,w,x]}}}}}};{rcases n with n|n|n;{linarith only[D,a0,a9,b0,c,c7,f,h,n,p,q,t,x,y]};{linarith only[D,K,S,W,a4,a9,b0,b7,c,c7,f,f4,h,n,p,q,t,x,y]};{rcases w with w|w|w;{linarith only[A,D,G,a0,a9,b0,c,c6,f,h,n,p,q,t,w,x,y]};{rcases j with j|j|j<;>linarith only[A,D,F,G,K,S,a0,a3,a4,a9,b0,b2,c,d0,f,h,j,n,p,q,t,w,x,y]};{linarith only[A,D,G,K,S,a0,a3,a4,a9,b0,b2,c,f,h,n,p,q,t,w,x,y]}}}}
    {rcases I with I|I;{rcases a6 with a6|a6;{linarith only[A,D,F,J,K,S,a3,a4,a6,b7,c,d6,d9,p,q,t,y]};{rcases u with u|u|u;{linarith only[a6,u]};{rcases c0 with c0|c0;{linarith only[c0,f]};{rcases b5 with b5|b5;{linarith only[A,U,b5,q,u,y]};{rcases j with j|j|j;{linarith only[a6,j]};{rcases n with n|n|n;{linarith only[A,E,I,Q,a6,b1,b7,c,c0,d6,h,n,p,r,t,u]};{rcases B with B|B;{rcases N with N|N|N|N|N;{linarith only[N,a6]};{linarith only[N,u]};{rcases w with w|w|w<;>linarith only[B,I,N,a9,b5,e3,f,f6,j,q,r,w]};{linarith only[B,N]};{linarith only[B,I,N,f6,r,u]}};{linarith only[A,B,D,J,K,S,a3,a4,a6,b7,c,h,n,t,x]}};{rcases w with w|w|w<;>linarith only[A,D,E,G,I,J,Q,a3,a6,b1,b5,b7,c,c0,d6,f,h,j,n,p,q,r,t,u,w]}};{rcases d7 with d7|d7;{linarith only[a4,a7,d7,j,q,y]};{rcases n with n|n|n;{linarith only[A,E,a6,a7,b1,b7,c,c0,d6,d7,h,j,n,p,t,u]};{linarith only[A,E,J,K,S,a6,b1,b7,c,d7,h,n,t,x]};{rcases w with w|w|w<;>linarith only[A,D,E,G,I,J,K,S,a3,a4,a7,b1,b5,b7,c,c0,d6,d7,f,h,j,n,p,q,t,u,w,x,y]}}}}}};{rcases B with B|B;{linarith only[B,a7,q,u,y]};{rcases n with n|n|n;{linarith only[A,B,E,K,S,a0,a4,a6,b1,b7,c,h,n,p,t]};{linarith only[A,B,D,J,K,S,a3,a4,a6,b7,c,h,n,t,x]};{rcases w with w|w|w<;>linarith only[A,B,D,E,G,J,K,S,a3,a4,a6,b1,b7,c,c9,e3,e8,f,h,n,p,q,t,u,w,y]}}}}};{linarith only[I,S,a3,a4,b7]}}
   ·rcases M with M|M
    {rcases a1 with a1|a1;{rcases I with I|I;{rcases P with P|P;{linarith only[D,I,P,U,W,a0,a1,a4,c,c7,f,h,p,t,x]};{rcases a5 with a5|a5<;>linarith only[A,D,E,I,J,M,P,U,W,a0,a1,a4,a5,c,c1,c7,f,h,p,r,x]}};{rcases P with P|P;{linarith only[D,I,P,U,a0,a1,c,c7,f,h,p,t,x]};{rcases e9 with e9|e9;{linarith only[D,I,U,a0,a1,c,c7,e9,f,h,p,t,x]};{rcases b5 with b5|b5<;>linarith only[A,D,I,M,P,a1,b5,c,e9,f,h,p,q,r,x,y]}}}};{linarith only[A,F,a1,c,e2,f1,h,h2,p,r,t]}}
    ·rcases P with P|P
     {rcases j with j|j|j;{linarith only[A,E,F,M,P,Q,W,a0,a4,a9,b1,c,c7,f,j,p,r,t]};{rcases u with u|u|u<;>linarith only[A,E,F,M,P,Q,U,W,a0,a4,a9,b1,c,c7,f,f4,h,j,p,r,t,u]};{linarith only[E,M,P,Q,W,a0,a4,b1,c,c7,f,h,j,p,r,t]}}
     ·rcases a1 with a1|a1
      ·rcases a5 with a5|a5
       {rcases C with C|C;{rcases j with j|j|j;{linarith only[A,C,F,M,a0,a9,c,c7,f,j,q,y]};{rcases u with u|u|u<;>linarith only[A,E,M,P,Q,U,W,a1,a5,a9,b1,c,d6,e8,f,f4,h,j,p,q,r,u,x,y]};{rcases e9 with e9|e9;{linarith only[M,Q,W,a5,b1,c,c7,e9,f,f4,h,j,p,r,t,x]};{rcases c8 with c8|c8;{rcases b0 with b0|b0;{linarith only[A,C,E,J,M,P,W,b0,b3,c,c8,f,h,j,p,q,y]};{rcases b2 with b2|b2<;>linarith only[A,D,K,M,P,S,a0,a3,b0,b2,c,c8,f,h,j,p,q,x,y]}};{linarith only[A,J,M,P,U,a3,a5,b3,c,c1,c8,e9,f,h,j,q,x,y]}}}};{rcases I with I|I<;>linarith only[A,C,D,I,J,M,P,U,a1,a5,c,c1,f,h,r,x]}}
       ·rcases d8 with d8|d8
        ·rcases c0 with c0|c0
         ·linarith only[c0,f]
         ·rcases d1 with d1|d1
          ·linarith only[A,F,a1,c,d1,d9,e2,f1,h,p]
          ·rcases j with j|j|j
           {rcases j4 with j4|j4;{linarith only[A,E,F,M,W,a4,a5,a9,c,c0,c2,d9,j,j4,p,q,r,t,y]};{rcases f2 with f2|f2;{linarith only[A,E,J,M,W,a4,a5,a9,c,d9,f2,j,j4,p,q,r,t,x,y]};{rcases C with C|C;{linarith only[A,C,J,M,P,a0,a5,a9,c,d1,f,f2,j,j4,x]};{rcases g4 with g4|g4<;>linarith only[A,C,E,F,J,a0,a8,a9,c,c0,c1,c7,d1,d9,g4,j,q,r,t,x,y]}}}}
           ·linarith only[A,E,M,P,Q,W,a0,a4,a5,a9,b1,c,c0,f,h,j,p,q,r,y]
           {rcases e0 with e0|e0;{linarith only[A,D,E,K,M,P,S,a0,a3,a4,a5,c,d8,e0,f,h,j,p,q,x,y]};{rcases f0 with f0|f0;{rcases d7 with d7|d7;{linarith only[Q,c9,d7,j,r]};{rcases C with C|C;{linarith only[A,C,D,E,M,P,Q,W,a0,a4,a5,c,c4,d0,e0,f0,h,p,q,r,x,y]};{rcases k5 with k5|k5;{linarith only[A,C,D,J,K,M,P,S,c,c1,d7,f0,g3,h,j,k5,p,x]};{rcases b5 with b5|b5;{linarith only[A,C,D,K,M,P,S,b5,c,d1,d7,h,j,p,x]};{rcases f2 with f2|f2;{linarith only[A,C,D,E,M,P,a0,c,f0,f2,h,j,p,q,x,y]};{rcases h0 with h0|h0;{linarith only[A,C,D,J,K,M,P,S,c,d7,f0,h,h0,j,q,x,y]};{rcases k0 with k0|k0;{rcases h7 with h7|h7;{rcases w with w|w|w;{linarith only[E,G,J,P,a3,b5,c,c4,d1,d5,d8,e0,f0,f2,h,h3,h7,k0,k5,w,x]};{rcases e5 with e5|e5;{rcases g2 with g2|g2;{rcases b9 with b9|b9<;>linarith only[C,E,G,K,Q,a0,b5,b9,c0,c4,e5,f,g2,h7,j,q,r,w]};{rcases b9 with b9|b9;{linarith only[A,C,D,J,K,M,P,S,b9,c,g2,h,j,p,q,x,y]};{rcases k2 with k2|k2;{rcases g8 with g8|g8<;>linarith only[A,C,D,E,G,J,K,M,P,Q,S,a0,a1,a4,b9,c,c0,c4,d8,f,g8,h,j,k2,p,q,w,x,y]};{linarith only[A,C,D,J,K,M,P,S,a3,c,c1,d1,d8,g2,h,k2,x]}}}};{linarith only[a4,d8,e5,h3]}};{linarith only[C,F,G,a3,a4,b5,c,c4,d8,e0,f,f0,f2,h,h0,h3,h7,w,x]}};{linarith only[A,C,J,K,M,P,S,c,c1,d1,d5,d7,g3,h,h7,l6,x]}};{linarith only[A,C,D,M,P,a0,c,c1,d1,f2,h,k0,p,x]}}}}}}}};{linarith only[c0,f,f0]}}}
        ·linarith only[a4,a5,d8]
      ·linarith only[A,J,P,a1,c,e2,f1,h,p,r]
  ·rcases c0 with c0|c0
   ·linarith only[c0,f]
   ·rcases b8 with b8|b8
    ·rcases a1 with a1|a1
     ·rcases b0 with b0|b0
      ·rcases a5 with a5|a5
       {rcases e5 with e5|e5;{rcases M with M|M;{rcases h9 with h9|h9;{linarith only[f6,h8,h9,q,y]};{rcases a2 with a2|a2;{linarith only[a2,c0,d6,f]};{rcases n with n|n|n;{linarith only[A,E,M,Q,U,W,a1,a2,b1,b3,c,d0,f,h,h9,n,p,t]};{linarith only[A,K,M,a2,a5,b3,c,c7,d0,f,h,n,p,r,t,x]};{rcases w with w|w|w<;>linarith only[A,E,G,J,M,Q,U,W,a2,a9,b0,b1,c,d0,f,f6,h,h9,n,p,q,r,t,w,y]}}}};{rcases u with u|u|u;{linarith only[A,E,F,M,Q,U,W,a1,a9,b0,b1,c,c2,c4,d0,e5,e6,f,p,q,u,y]};{rcases P with P|P;{linarith only[A,E,M,P,Q,U,W,a9,b1,c,c0,c4,d0,d6,e5,e6,f,h,p,r,t,u]};{rcases j with j|j|j;{linarith only[A,E,F,J,M,P,U,a9,b0,b3,c,c4,d0,e5,e6,f,j,p,y]};{linarith only[A,E,M,P,Q,U,W,a9,b1,c,c4,d0,e5,e6,f,h,j,p,q,r,u,y]};{rcases w with w|w|w<;>linarith only[A,E,G,J,M,P,U,b0,b3,c,c4,e5,e6,f,h,j,p,q,u,w,y]}}};{rcases n with n|n|n;{linarith only[A,E,M,Q,W,b0,b1,c,c4,d0,e5,e6,f,f4,h,n,p,q,r,t,u,y]};{linarith only[A,M,U,a5,c,c4,d0,e5,e6,f,h,n,p,q,t,u,x,y]};{rcases w with w|w|w<;>linarith only[A,E,G,J,K,M,Q,U,W,b0,b1,b3,c,c4,e5,e6,f,f4,h,n,p,q,r,t,u,w,y]}}}};{linarith only[a5,c1,c3,d6,e5,h3]}}
       {rcases b5 with b5|b5;{linarith only[A,D,E,a5,a8,b0,b5,b8,c,c0,c2,c9,d0,d6,h,p,q,y]};{rcases a2 with a2|a2;{linarith only[a2,c0,d6,f]};{rcases n with n|n|n;{linarith only[A,D,E,Q,W,a0,a1,a2,a5,b1,c,c0,d0,h,n,p,r,t]};{linarith only[D,J,a2,b5,b8,c,c9,d0,f,h,n,p,q,t,x,y]};{rcases w with w|w|w<;>linarith only[A,D,E,G,J,K,Q,W,a0,a2,a5,a9,b0,b1,b5,c,c0,d0,f,h,n,q,r,t,w,y]}}}}
      {rcases n with n|n|n;{linarith only[D,a0,a9,b0,c,c7,f,h,n,p,q,t,x,y]};{linarith only[A,D,a0,a9,b0,b8,c,f,f4,h,n,p,q,t,x,y]};{rcases j with j|j|j;{rcases C with C|C<;>linarith only[A,C,F,a8,b0,b8,c,c2,d0,f,j,n,p,q,t,y]};{linarith only[a0,b0,j,q]};{rcases w with w|w|w;{linarith only[A,D,G,a0,b0,c,c6,f,h,j,n,p,q,t,w,x,y]};{rcases b2 with b2|b2;{linarith only[A,D,G,K,S,a0,a3,b0,b2,c,f,h,j,n,p,q,t,w,x,y]};{rcases L with L|L<;>linarith only[A,D,G,K,L,Q,S,a0,a1,a3,b0,b2,b8,c,f,h,j,n,p,q,r,t,w,x,y]}};{linarith only[A,E,G,a0,b0,b3,b8,c,c6,h,j,n,p,q,t,w,y]}}}}
     ·linarith only[A,F,a1,c,e2,f1,f9,h,p,r,t]
    ·rcases e1 with e1|e1
     {rcases h0 with h0|h0;{rcases d8 with d8|d8;{rcases f3 with f3|f3;{rcases a1 with a1|a1;{rcases u with u|u|u;{linarith only[A,E,F,Q,a0,a3,a8,b1,b8,c,c2,c4,c7,d0,d8,e1,f,p,r,u]};{rcases I with I|I;{linarith only[A,I,U,a1,b8,e1,f,f3,r,u]};{rcases w with w|w|w<;>linarith only[A,E,G,I,Q,U,a1,a3,b1,b3,b8,c,c0,c2,c4,d6,d8,e1,f,h,p,q,r,u,w]}};{rcases n with n|n|n;{linarith only[E,Q,W,a0,a1,a7,b1,b8,c,c7,f,h,n,p,r,t,u]};{linarith only[A,E,Q,U,W,b1,b8,c,c7,e1,f,h,n,p,q,r,t,u,x,y]};{rcases w with w|w|w<;>linarith only[A,E,G,Q,U,W,a0,a3,a7,b1,b8,c,c0,c4,c7,d6,d8,e1,f,f4,h,n,p,q,r,t,u,w,y]}}};{linarith only[A,F,a1,a3,c,c4,c7,d0,d8,f,f3,h,h0,r]}};{linarith only[A,D,J,a3,a8,c,c2,c4,d0,d8,e1,e8,f,f3,h,p,q,y]}};{rcases I with I|I<;>linarith only[A,F,I,Q,U,a3,b1,b3,b8,c,c1,c2,c7,d8,e1,e8,f,h,p,r,x]}};{linarith only[A,D,a0,a8,c,d9,e1,e8,f,h,h0,p,q,r,t,y]}}
     ·rcases B with B|B
      ·linarith only[B,a9,e1,q,y]
      ·rcases a2 with a2|a2
       ·linarith only[a2,c0,d6,f]
       ·rcases n with n|n|n
        ·linarith only[A,B,E,a0,a2,a9,b3,c,d0,e1,h,n,p,t]
        ·linarith only[A,D,J,K,U,a2,b8,c,c6,d0,h,n,p,r,t,x]
        ·rcases w with w|w|w
         ·linarith only[A,B,E,G,a2,a9,b3,c,e1,f,h,n,p,t,w]
         ·rcases a1 with a1|a1
          ·rcases d1 with d1|d1
           ·linarith only[A,F,a1,c,d1,d9,e2,f1,h,p]
           ·rcases f5 with f5|f5
            ·linarith only[B,J,f5]
            ·rcases j with j|j|j
             {rcases C with C|C;{linarith only[A,B,C,D,G,c,d0,d1,f,j,n,p,q,t,w,x]};{rcases g7 with g7|g7<;>linarith only[A,C,E,F,K,a0,a8,a9,b8,c,c0,c1,c2,d9,g7,j,p,r,t,x]}}
             ·linarith only[A,B,E,G,a0,a2,b3,c,d1,f,f5,h,j,n,q,t,w]
             ·rcases d7 with d7|d7
              ·linarith only[Q,c9,d7,j,r]
              ·rcases b2 with b2|b2
               ·linarith only[A,D,E,G,K,S,a0,a2,a3,b2,b3,c,f,h,j,n,p,q,t,w,x,y]
               ·rcases j3 with j3|j3
                ·linarith only[f,j3]
                ·rcases f0 with f0|f0
                 ·rcases b5 with b5|b5
                  ·linarith only[A,D,G,K,S,a3,b2,b5,c,d1,d7,h,j,n,p,q,w,x]
                  ·rcases g0 with g0|g0
                   {rcases f8 with f8|f8;{linarith only[A,D,G,K,S,a3,b2,b5,c,c4,f0,f8,g3,h,j,n,p,q,t,w,x,y]};{rcases j1 with j1|j1;{rcases C with C|C;{linarith only[A,C,G,J,Q,a0,b5,b8,c,c3,d5,f0,f8,h,j,l5,n,q,r,t,w,x]};{rcases f2 with f2|f2;{linarith only[A,C,D,E,G,K,a0,c,e8,f0,f2,h,j,n,p,q,r,t,w]};{rcases b9 with b9|b9;{linarith only[A,E,G,K,S,a3,b2,b9,c,c3,d5,f8,g0,h,j,j1,n,p,q,t,w,y]};{rcases j7 with j7|j7<;>linarith only[A,C,D,E,G,K,Q,S,a0,a1,b9,c,c0,c1,c3,d1,d5,e8,f,f2,f8,g0,g3,h,j,j1,j7,n,p,q,t,w,y]}}}};{rcases C with C|C;{linarith only[C,G,Q,a8,b5,b8,c,c1,c3,d1,d5,f,f0,f8,g0,h,j1,l4,n,p,r,w,x]};{rcases g4 with g4|g4;{rcases b9 with b9|b9;{linarith only[D,E,G,b9,c,c0,g0,g4,h,j,n,q,t,w,y]};{rcases g2 with g2|g2;{linarith only[E,Q,b8,b9,c0,f,g0,g2,g4,h8,j,q,r,y]};{rcases k4 with k4|k4<;>linarith only[A,D,G,K,S,a0,a3,b2,b8,b9,c,c3,c4,e8,g0,g2,h,h8,j,k4,n,p,q,t,w,y]}}};{linarith only[C,D,G,a0,b5,c,c1,d1,f,g4,h,j3,n,p,t,w,x,y]}}}}}
                   {rcases f8 with f8|f8;{linarith only[A,D,G,K,S,a3,b2,b5,c,c4,f0,f8,g3,h,j,n,p,q,r,t,w,x]};{rcases j2 with j2|j2;{rcases C with C|C;{linarith only[A,C,E,G,Q,b8,c,c3,d5,f0,f8,g0,h,j,j2,l5,n,p,q,r,t,w,x]};{rcases g5 with g5|g5;{rcases b9 with b9|b9;{rcases j8 with j8|j8<;>linarith only[A,D,E,G,J,K,S,a3,b2,b9,c,c0,c4,g0,h,j,j2,j8,n,q,t,w,x,y]};{rcases g7 with g7|g7;{rcases g8 with g8|g8<;>linarith only[A,C,D,E,G,K,Q,S,W,b9,c,c0,c3,c4,f,g0,g5,g7,g8,h,j,l7,n,p,q,r,t,w,x,y]};{linarith only[A,C,D,G,J,K,S,c,c1,c4,d1,e8,g7,h,j2,n,q,t,w]}}};{linarith only[A,D,J,K,S,a3,b8,c,c2,d7,e8,g5,h,j,j3,l3,p,r,y]}}};{linarith only[A,D,J,K,S,a3,b2,c,c1,c3,d1,d7,h,j2,n,x]}}}
                 ·linarith only[c0,f,f0]
          ·linarith only[A,F,a1,c,e2,f1,f9,h,p,r,t]
         ·linarith only[A,E,G,U,a2,a9,b3,c,f,h,n,p,q,t,w,y]
