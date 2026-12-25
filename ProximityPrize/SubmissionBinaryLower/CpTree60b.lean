import ProximityPrize.SubmissionBinaryLower.CpTree60a
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 52525000 in
theorem tree_b {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (e0:0≤ 1-e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (j2:0≤ yy)
 (d1:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (S:0≤ -s∨0≤ l-2*s+o)
 (h5:0≤ 1+2*o+i)
 (b6:0≤ 1+2*d+i)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (W:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (X:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (J:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (a7:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (e1:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e2:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (K:0≤ -a+o-2*R+T+2*g-uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (e3:0≤ -xr+yr∨0≤ yr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (c0:0≤ yr-uu∨0≤ yr-zz)
 (f3:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d3:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (j0:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (j1:0≤ 9*k-4*s+3*a+d-z+30*i-2*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (e8:0≤ -uu∨0≤ -2+uu)
 (b4:0≤ -2-k∨0≤ k)
 (c5:0≤ -k-l+o∨0≤ -2+k+l-o)
 (g5:0≤ -2-R-T-rA∨0≤ R+T+rA)
 (f5:0≤ -2-l-o+uu∨0≤ l+o-uu)
 (n:0≤ -1-R∨0≤ R)
 (c1:0≤ -1-T∨0≤ T)
 (U:0≤ -g∨0≤ -1+g)
 (a5:0≤ -m∨0≤ -1+m)
 (t:0≤ -k∨0≤ -2+k)
 (c2:0≤ -2-k+uu∨0≤ k-uu)
 (e9:0≤ -k-uu∨0≤ -2+k+uu)
 (d7:0≤ -2-l+a+T∨0≤ l-a-T)
 (f6:0≤ -a-o-T∨0≤ -2+a+o+T)
 (f7:0≤ -1-l∨0≤ l)
 (C:0≤ -d∨0≤ -1+d)
 (f8:0≤ -o∨0≤ -1+o)
 (e5:0≤ -l+o∨0≤ -2+l-o)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (d4:0≤ -a-z∨0≤ -2+a+z)
 (c8:0≤ -a∨0≤ -1+a)
 (D:0≤ -1-d∨0≤ d)
 (a1:0≤ -1-o∨0≤ o)
 (g6:0≤ -2-k-a-z∨0≤ k+a+z)
 (E:0≤ -2-uu∨0≤ uu)
 (f9:0≤ -k+l-o∨0≤ -2+k-l+o)
 (g7:0≤ -2-o-z-T∨0≤ o+z+T)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a3:0≤ -rA∨0≤ -1+rA)
 (d8:0≤ -l-o∨0≤ -2+l+o)
 (g0:0≤ -o+z-T∨0≤ -2+o-z+T)
 (g1:0≤ -o-z-T∨0≤ -2+o+z+T)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (d5:0≤ -k+uu∨0≤ -2+k-uu)
 (d2:0≤ -2-R-T+rA∨0≤ R+T-rA)
 (c9:0≤ -R-T-rA∨0≤ -2+R+T+rA)
 (g2:0≤ -T∨0≤ -1+T)
 (g8:0≤ -2-k+R+T+rA∨0≤ k-R-T-rA)
 (d9:0≤ -a+o+R+rA∨0≤ -2+a-o-R-rA)
 (g9:0≤ -2-a-o-R+rA∨0≤ a+o+R-rA)
 (g3:0≤ -1-v∨0≤ v)
 (g4:0≤ -2-a+o+T∨0≤ a-o-T)
 (h0:0≤ -R∨0≤ -1+R)
 (b8:0≤ -a+o+R-rA∨0≤ -2+a-o-R+rA)
 (h1:0≤ -a-o+R-rA∨0≤ -2+a+o-R+rA)
 (c3:0≤ -R-T+uu-rA∨0≤ -2+R+T-uu+rA)
 (h2:0≤ -2-R-T+uu+rA∨0≤ R+T-uu-rA)
 (h3:0≤ -2-l+a-T∨0≤ l-a+T)
 (d0:0≤ 1-o∨0≤ -2+o)
 (c6:0≤ 1-s∨0≤ -2+s)
 (e6:0≤ -a-o-R+rA∨0≤ -2+a+o+R-rA):0≤3*k+a-2*d+3*o+10*i-3*T+4*v:=by
 by_contra! he
 have f:3*k+a-2*d+3*o+10*i-3*T+4*v≤ -1:=by clear * - he;omega
 rcases a7 with a7|a7
 ·rcases p with p|p
  ·rcases J with J|J
   ·rcases n with n|n
    ·rcases C with C|C
     ·rcases E with E|E
      ·linarith only[E,a8,b0,b3,f,h,j,y]
      ·rcases f2 with f2|f2
       {rcases a3 with a3|a3;{linarith only[F,a3,a9,b1,f,h,x,y]};{rcases U with U|U;{rcases c with c|c|c;{rcases t with t|t;{rcases X with X|X;{rcases q with q|q<;>linarith only[I,Q,X,b5,b7,b9,c,c7,h,n,q,t,x]};{linarith only[I,X,b7,c,n,t,x]}};{linarith only[N,a6,f,h,j,p,t,w,y]}};{rcases b2 with b2|b2;{rcases d9 with d9|d9<;>linarith only[A,C,J,L,N,U,a3,b1,b2,c,d9,h,h8,n,p,w,x]};{linarith only[A,C,b2,c,h,r,w]}};{linarith only[U,c]}};{rcases d1 with d1|d1;{linarith only[U,d1]};{rcases b4 with b4|b4<;>linarith only[A,N,U,a8,b4,d1,f,f2,h,h9,j,n,p,w,y]}}}}
       {rcases a3 with a3|a3;{linarith only[F,N,a3,a9,f,h,p,w,y]};{rcases f9 with f9|f9;{rcases G with G|G;{linarith only[G,N,a4,b9,c7,f,f9,h,j,n,p,r,u,w,x]};{rcases b4 with b4|b4;{rcases d4 with d4|d4;{linarith only[A,N,b1,d4,n,p,r,w,x]};{rcases X with X|X;{rcases a1 with a1|a1;{linarith only[A,a1,b6,d4,h,h4,w]};{rcases a2 with a2|a2;{linarith only[A,C,F,L,N,a2,a4,d4,f,h4,j,p,u,w]};{rcases c with c|c|c;{linarith only[G,I,c]};{linarith only[C,E,F,K,a2,a3,a9,c,f,h]};{rcases q with q|q<;>linarith only[A,I,X,a1,a2,a3,b4,b7,b9,c,e0,q,x]}}}};{linarith only[A,I,X,b4,b7,n,w,x]}}};{linarith only[G,N,b4,f,h,j,p,w,y]}}};{rcases d1 with d1|d1;{rcases c with c|c|c;{rcases t with t|t;{rcases X with X|X;{rcases q with q|q<;>linarith only[I,Q,X,b5,b7,c,f9,n,q,t,x]};{linarith only[I,X,b7,c,n,t,x]}};{linarith only[N,a6,f,h,j,p,t,w,y]}};{rcases b2 with b2|b2;{rcases d9 with d9|d9<;>linarith only[A,C,J,L,N,a3,b1,b2,c,d1,d9,h,h8,n,p,w,x]};{linarith only[A,C,b2,c,h,r,w]}};{linarith only[c,d1]}};{linarith only[B,C,N,a4,a6,c7,d1,f,f2,f9,h9,j,n,p,r,u,w]}}}}
     ·rcases W with W|W|W<;>linarith only[C,F,I,N,V,W,a4,b5,b7,f,h,j,p,r,u,w,x,y]
    ·rcases E with E|E
     ·linarith only[E,a8,b0,b3,f,h,j,y]
     ·rcases q with q|q
      {rcases D with D|D;{linarith only[A,D,P,b6,f,h,j,n,q,y]};{rcases c with c|c|c;{rcases t with t|t;{rcases f6 with f6|f6;{linarith only[D,I,a7,b0,c,d3,f,f6,h,r,t,u]};{rcases b8 with b8|b8;{rcases C with C|C<;>linarith only[C,F,N,P,V,a4,a6,a7,a9,b1,b8,c,f,f6,j,n,p,r,u,x]};{linarith only[D,L,a6,b5,b8,c,f,f6,h,j,n,q]}}};{linarith only[N,a4,a6,f,h,j,p,r,t,u,w]}};{rcases t with t|t;{rcases a0 with a0|a0;{rcases G with G|G;{rcases c2 with c2|c2;{rcases C with C|C;{rcases b8 with b8|b8<;>linarith only[C,D,F,G,K,L,P,a0,a6,a9,b1,b8,c,c2,f,h,n,q,t,x]};{linarith only[C,F,V,a0,a4,b1,f,j,n,r,t,u,x]}};{linarith only[G,a0,a4,a8,b0,b3,c2,f,h,q,r,t,u]}};{linarith only[A,E,G,K,P,V,c,f,h,j,n,q]}};{linarith only[E,F,K,N,V,a0,a6,c,f,h,j,n,p]}};{linarith only[E,K,N,V,a6,c,f,h,j,n,p,t,w]}};{linarith only[D,F,a6,b1,c,c4,f,j,j1,n,r,u,x]}}}
      {rcases a5 with a5|a5;{rcases a0 with a0|a0;{rcases U with U|U;{rcases c9 with c9|c9;{linarith only[E,K,P,U,V,a0,a4,a9,b0,b3,c9,f,n,r,u]};{rcases b2 with b2|b2;{rcases g4 with g4|g4;{rcases c3 with c3|c3<;>linarith only[F,K,L,M,N,P,Q,U,V,a8,a9,b2,c3,c4,e4,f,g4,h,j,n,p,q,u]};{linarith only[E,K,L,M,U,a0,b0,b2,b3,b6,c9,e4,f,g4,h6,j,q,u]}};{linarith only[E,F,K,a0,a5,a6,b2,b9,f,h,j,n,q,r]}}};{linarith only[E,K,N,P,U,a0,a5,b9,f,h,h5,j,n,p,q]}};{linarith only[F,N,a0,f,h,j,p,y]}};{linarith only[N,a4,a5,a7,e0,f,h,j,n,p,r,u,w,x]}}
   {rcases C with C|C;{rcases a3 with a3|a3;{linarith only[F,a3,a9,b1,f,h,x,y]};{rcases b4 with b4|b4;{rcases c with c|c|c;{linarith only[F,I,b4,c]};{rcases n with n|n;{rcases g6 with g6|g6;{linarith only[A,F,b1,g6,n,r,w,x]};{rcases g9 with g9|g9<;>linarith only[C,J,L,N,a3,b0,b3,c,g6,g9,h,h4,p,w]}};{linarith only[C,F,J,P,b0,b4,c,d3,f,j,n,r,u]}};{rcases q with q|q<;>linarith only[A,I,J,a7,b4,b6,b9,c,e0,h,q,w,x]}};{rcases h0 with h0|h0;{rcases G with G|G;{rcases a1 with a1|a1;{linarith only[G,N,a1,b6,c4,e4,h,h0,p,r,u,w]};{rcases U with U|U;{rcases d5 with d5|d5;{rcases e8 with e8|e8;{rcases c with c|c|c<;>linarith only[C,G,J,N,U,a4,a8,b0,b5,c,d5,e8,f,h,p,r,u]};{rcases g3 with g3|g3;{linarith only[G,J,K,N,Q,c7,e8,f,g3,h,j,p,w,x]};{rcases a2 with a2|a2<;>linarith only[C,F,G,J,K,L,N,P,Q,U,a2,a3,a6,a9,c7,e8,f,g3,h,p,w,x]}}};{linarith only[J,N,a4,a6,a8,b0,d5,f,h,j,p,r,u,w]}};{linarith only[J,U,a1,f,h,j,x,y]}}};{linarith only[G,N,b4,f,h,j,p,w,y]}};{linarith only[C,P,b4,c4,e4,f,h,h0,j,j1,r,u]}}}};{linarith only[C,J,Q,V,f,h,j,x,y]}}
  ·rcases S with S|S
   ·rcases n with n|n
    {rcases c with c|c|c;{rcases q with q|q<;>linarith only[B,I,M,Q,S,a4,b5,c,c7,f,h,j,n,p,q,r,u]};{linarith only[B,F,M,Q,S,c,f,h,j,n,p,y]};{linarith only[B,F,M,S,c,c7,f,h,j,n,p,y]}}
    ·rcases t with t|t
     ·rcases a5 with a5|a5
      ·rcases E with E|E
       ·linarith only[E,a8,b0,b3,f,h,j,y]
       ·rcases e3 with e3|e3
        {rcases c5 with c5|c5;{rcases f8 with f8|f8;{rcases d6 with d6|d6;{rcases G with G|G;{rcases d7 with d7|d7;{rcases a0 with a0|a0;{rcases D with D|D;{linarith only[D,G,b6]};{rcases h2 with h2|h2<;>linarith only[B,D,F,K,L,M,Q,S,a0,a8,a9,b0,b3,c5,d6,d7,f,f1,h,h2,j,n,p,t]}};{linarith only[F,N,a0,e3,f,h,j,p,y]}};{linarith only[G,M,P,V,c5,d3,d7,f,j1,r,t,u]}};{linarith only[A,B,E,G,K,M,P,S,b0,b3,c5,d6,f,f1,h,j,n]}};{rcases G with G|G;{rcases f5 with f5|f5;{rcases a0 with a0|a0;{rcases b8 with b8|b8<;>linarith only[B,G,K,L,P,V,a0,a9,b6,b8,c4,d6,e4,f,f1,f5,f8,h,n,p,r,t,u]};{linarith only[B,F,G,K,N,a0,c4,e3,e4,f,f5,h,j,p,r,u]}};{linarith only[G,M,N,Q,S,a4,a8,d6,e2,e3,f,f5,f8,h,r,t,u]}};{linarith only[A,B,E,G,K,M,P,S,c5,d6,f,f1,h,j,n,p]}}};{linarith only[B,F,M,Q,S,V,a6,d3,f,f8,j,n,p,r,u]}};{linarith only[B,E,K,M,N,S,c5,e3,f,h,h5,j,p,t,w]}}
        {rcases d2 with d2|d2;{rcases q with q|q<;>rcases W with W|W|W<;>linarith only[A,B,E,I,K,L,M,P,S,W,a5,a7,b6,d2,e2,e3,e7,f,h,j,n,p,q]};{rcases a1 with a1|a1;{linarith only[F,P,a1,a9,b6,d2,f,h,j,n]};{rcases G with G|G;{rcases g2 with g2|g2;{linarith only[G,P,a9,d2,d3,f,g2,h,r,u]};{rcases D with D|D;{linarith only[D,G,b6]};{rcases d7 with d7|d7;{rcases g0 with g0|g0;{linarith only[D,G,g0,g2,h6]};{rcases b8 with b8|b8<;>linarith only[B,D,F,L,P,Q,V,a6,a9,b8,d7,f,g0,h,j,n,p,r,t]}};{linarith only[D,G,M,P,S,d7,g2,h]}}}};{linarith only[F,G,P,V,a1,a9,d2,f,j,n]}}}}
      ·linarith only[a5,a7,e0,f,h,j,n,t,x,y]
     ·linarith only[B,M,S,a6,b1,b3,d3,f,h,j,j0,n,p,r,t,u]
   ·rcases E with E|E
    ·linarith only[E,a8,b0,b3,f,h,j,y]
    ·rcases J with J|J
     ·rcases n with n|n
      {rcases t with t|t;{rcases D with D|D;{linarith only[A,B,D,J,b9,c7,h,n,p,w]};{rcases X with X|X;{rcases c0 with c0|c0;{rcases c with c|c|c;{linarith only[I,Q,S,a4,a8,b5,c,c0,c4,e2,f,h,r,t,u]};{rcases c6 with c6|c6;{rcases d0 with d0|d0;{rcases a5 with a5|a5;{rcases c1 with c1|c1;{rcases c2 with c2|c2;{rcases g8 with g8|g8<;>linarith only[A,B,F,I,K,L,M,X,a5,a9,b7,c,c1,c2,c6,f,g8,h,n,p,w,y]};{linarith only[E,I,K,V,X,a5,b7,c,c1,c2,d0,f,j,n]}};{linarith only[F,Q,a8,c,c0,c1,d0,f,h,j,n,p]}};{linarith only[J,a5,c,d0]}};{linarith only[Q,a8,c0,d0,f,h,j,p,y]}};{rcases c2 with c2|c2<;>linarith only[A,E,I,J,Q,S,V,X,a8,b7,c,c0,c2,c6,e2,e7,f,j,p,w,y]}};{linarith only[D,a8,c,c0,f,h,j,p,y]}};{rcases d8 with d8|d8;{rcases c with c|c|c;{rcases q with q|q<;>linarith only[B,D,E,K,Q,b5,c,d8,f,h,j,n,p,q,t]};{linarith only[B,F,Q,c,d8,f,h,j,n,p,y]};{linarith only[B,F,c,c7,d8,f,h,j,n,p,y]}};{rcases c with c|c|c;{linarith only[I,M,V,X,b7,b9,c,d8,f,f4,h,j,r,t,u,x]};{rcases a2 with a2|a2<;>linarith only[F,L,Q,a2,a9,c,c0,f,f0,h,h7,p,y]};{rcases q with q|q<;>linarith only[A,B,D,b9,c,d8,f,h,j,p,q,x,y]}}}};{rcases c with c|c|c;{linarith only[I,X,b7,c,n,t,x]};{rcases a5 with a5|a5<;>linarith only[A,B,I,J,M,V,X,a5,b7,c,f,f4,j,n,p,r,t,u,w,x,y]};{linarith only[B,D,I,X,b7,b9,c,f,h,j,p,t,x,y]}}}};{linarith only[B,J,a6,b9,f,h,j,p,t,y]}}
      {rcases c1 with c1|c1;{rcases c with c|c|c;{linarith only[B,E,I,K,a4,a7,b5,b9,c,c1,f,h,j,n,p,r,u]};{linarith only[E,K,P,V,c,c1,d3,f,j,n,r,u]};{rcases c8 with c8|c8;{rcases c5 with c5|c5;{rcases q with q|q<;>linarith only[A,B,S,c,c1,c4,c5,c8,d3,f,j,p,q,r,u,y]};{linarith only[a7,b6,b9,c,c1,c5,c8,e0,f,j,j0,n,r,u]}};{linarith only[c1,c8,f,h,j,n,y]}}};{rcases C with C|C;{rcases c9 with c9|c9;{linarith only[F,a9,b1,c1,c9,d3,f,h,n,r,u,x]};{rcases c0 with c0|c0;{linarith only[C,E,L,P,Q,S,a8,c0,c4,c9,d3,e2,f,j,r,u]};{rcases a1 with a1|a1;{linarith only[F,L,P,a1,b6,c9,f,h,j,n]};{rcases g1 with g1|g1;{linarith only[L,S,a1,c0,c4,c9,e2,f0,g1,h7,r]};{rcases f7 with f7|f7;{linarith only[B,C,F,L,Q,S,a6,c4,c9,f,f7,j,n,p]};{rcases c3 with c3|c3<;>linarith only[B,F,K,L,M,Q,S,a8,a9,c0,c3,c4,e2,e4,f,f0,f7,g1,h,h6,h7,j,n,p,u]}}}}}};{linarith only[B,C,F,M,Q,V,a6,d3,f,f4,j,n,p,r,u]}}}
     ·rcases D with D|D
      {rcases c with c|c|c;{linarith only[D,I,b6,c]};{linarith only[D,b0,b3,c]};{rcases q with q|q<;>linarith only[A,D,E,J,K,a7,b6,b9,c,c7,e0,f,h,j,q]}}
      ·rcases c with c|c|c
       {rcases e9 with e9|e9;{linarith only[I,J,a4,a8,b0,b5,c,e9,f,h,r,u]};{rcases U with U|U;{rcases t with t|t;{rcases a2 with a2|a2<;>linarith only[D,F,I,J,K,L,Q,V,a2,a7,a9,c,e9,f,h,j,t,x]};{rcases g7 with g7|g7;{linarith only[I,U,a4,b1,b3,b5,c,f,g7,h,j,r,u]};{rcases d5 with d5|d5<;>linarith only[J,K,Q,a4,a6,a8,b1,b3,b5,c,d5,f,g7,h,j,t,u,x]}}};{linarith only[D,J,K,U,a4,a6,a7,b5,c,e9,f,h,j,r,u,x]}}}
       {rcases a3 with a3|a3;{linarith only[F,a3,a9,b1,f,h,x,y]};{rcases c3 with c3|c3;{rcases d0 with d0|d0;{rcases e6 with e6|e6;{rcases n with n|n;{rcases c8 with c8|c8;{linarith only[A,a7,b1,c8,e0,n,w]};{rcases e5 with e5|e5;{linarith only[B,J,L,Q,b0,c,e5,e6,h,n,p]};{rcases h3 with h3|h3;{linarith only[A,B,E,K,L,c,e5,e6,h,h3,p,w]};{rcases e1 with e1|e1|e1;{linarith only[A,B,D,M,b0,b3,e1,e5,h,n,p,w]};{rcases c6 with c6|c6;{rcases b2 with b2|b2;{rcases a2 with a2|a2<;>linarith only[A,B,D,L,M,Q,a2,a3,b2,c6,c8,e5,h,h8,n,p,w]};{linarith only[A,D,M,b2,c6,e5,h,r,w]}};{rcases W with W|W|W<;>linarith only[A,B,I,J,L,M,S,W,a7,b3,b7,b9,c,c6,e1,e6,f0,h,j2,p,w]}};{rcases d4 with d4|d4;{linarith only[c8,d4,r]};{rcases C with C|C;{rcases g5 with g5|g5<;>linarith only[A,C,E,J,K,L,M,a3,b0,b1,b3,b9,c,d4,e1,e5,g5,h,h3,h4,n,w]};{linarith only[C,V,d0]}}}}}}};{linarith only[B,K,M,P,V,a3,a9,c,c3,f,f4,n,p,r,u]}};{linarith only[J,a3,b0,c,d0,e6,h]}};{linarith only[J,Q,d0,f,h,j,x,y]}};{linarith only[J,L,P,S,V,a6,a8,b0,c,c3,c4,f,f4,j,r,u]}}}
       ·linarith only[D,J,c,f,h,j,x,y]
 ·rcases f3 with f3|f3
  ·rcases p with p|p<;>linarith only[B,I,N,P,a7,b3,f,f0,f3,h,h5,j,j0,p,r,u,w,x,y]
  {rcases p with p|p;{linarith only[I,N,P,a7,f,h,j,p,w,x,y]};{rcases U with U|U;{linarith only[B,I,M,P,U,V,a4,a7,b3,b5,f,f4,j,p,r,u,w,x]};{rcases h1 with h1|h1;{linarith only[I,P,a7,a9,f,h,h1,h5,x,y]};{rcases a1 with a1|a1<;>linarith only[A,B,L,U,a1,b1,b3,c7,f,f3,h,h1,j,p,w,y]}}}}
