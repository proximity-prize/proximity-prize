import ProximityPrize.SubmissionBinaryLower.CpTree60b
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 59950000 in
theorem tree_c {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (v:0≤ i)
 (d0:0≤ b)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d5:0≤ -H+e)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (N:0≤ k+2*i)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (g6:0≤ s)
 (q:0≤ yy)
 (c7:0≤ yy)
 (u:0≤ -l+2*s-o)
 (b8:0≤ -s∨0≤ l-2*s+o)
 (h3:0≤ 1+2*o+i)
 (d7:0≤ 1+2*d+i)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (a5:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (d4:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (U:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (t:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (p:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (g7:0≤ -a+o-2*R+T+2*g-uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (f8:0≤ -xr∨0≤ -yr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (f9:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (x:0≤ 1+w)
 (a1:0≤ 1+w+yr∨0≤ 1+w+yr-zz)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (h1:0≤ rA)
 (c2:0≤ 1-rA)
 (h4:0≤ rB)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (E:0≤ w+yr+rC∨0≤ w+yr-zz+rA)
 (g0:0≤ rD)
 (c8:0≤ 1-rD)
 (b3:0≤ w+xr+rD∨0≤ w+yr-zz+rA)
 (f2:0≤ -2-k∨0≤ k)
 (c9:0≤ -R+T∨0≤ -2+R-T)
 (c1:0≤ -xr-rC∨0≤ -2+xr+rC)
 (g1:0≤ -xr+rC∨0≤ -2+xr-rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (b5:0≤ -s∨0≤ -1+s)
 (A:0≤ -1-d∨0≤ d)
 (e2:0≤ -1-o∨0≤ o)
 (e3:0≤ -i∨0≤ -1+i)
 (V:0≤ -1-R∨0≤ R)
 (L:0≤ -H∨0≤ -1+H)
 (G:0≤ -g∨0≤ -1+g)
 (e4:0≤ -1-zz∨0≤ zz)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d8:0≤ -yy-g-rA∨0≤ -2+yy+g+rA)
 (f3:0≤ -yr-rD∨0≤ -2+yr+rD)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (a3:0≤ -yr∨0≤ -1+yr)
 (B:0≤ -k∨0≤ -2+k)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (b2:0≤ -1-w∨0≤ w)
 (g3:0≤ -rB∨0≤ -1+rB)
 (d9:0≤ -2-R+T∨0≤ R-T)
 (f6:0≤ -2-k+yr-rD∨0≤ k-yr+rD)
 (b7:0≤ -1-l∨0≤ l)
 (X:0≤ -d∨0≤ -1+d)
 (e0:0≤ -2-yr-rD∨0≤ yr+rD)
 (c4:0≤ -2-yr+rD∨0≤ yr-rD)
 (g4:0≤ -R∨0≤ -1+R)
 (e9:0≤ -uu-rB-rC∨0≤ -2+uu+rB+rC)
 (a8:0≤ -4-k-2*o-2*T+2*rB∨0≤ k+2*o+2*T-2*rB)
 (d2:0≤ -4-k-2*o-2*R+2*rB∨0≤ k+2*o+2*R-2*rB)
 (c3:0≤ -k-2*o+2*R-2*rB∨0≤ -4+k+2*o-2*R+2*rB)
 (g5:0≤ -yy∨0≤ -1+yy)
 (f7:0≤ -k-2*o-2*R-2*rB∨0≤ -4+k+2*o+2*R+2*rB)
 (e8:0≤ 1-s∨0≤ -2+s)
 (e6:0≤ -2-k+xr+rC∨0≤ k-xr-rC)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (f4:0≤ -rC∨0≤ -1+rC):0≤4*k-3*l-a+13*i-2*R+4*H+2*w:=by
 by_contra! he
 have c:4*k-3*l-a+13*i-2*R+4*H+2*w≤ -1:=by clear * - he;omega
 rcases L with L|L
 ·rcases G with G|G
  ·rcases n with n|n|n
   ·rcases e1 with e1|e1
    ·rcases b7 with b7|b7
     {rcases p with p|p;{linarith only[N,b7,c,f,p,v,x]};{rcases a1 with a1|a1<;>linarith only[D,L,M,N,a1,a9,b7,c,c6,d0,d1,d7,f0,g6,h,j,p,q,v,x]}}
     ·rcases A with A|A
      ·linarith only[A,I,d7,n]
      ·rcases a8 with a8|a8
       ·linarith only[F,G,I,a8,a9,b4,e1,f0,n]
       ·rcases y with y|y
        {rcases B with B|B;{rcases c9 with c9|c9;{linarith only[A,B,F,I,M,W,a8,b0,b7,c,c9,f,h,j,n,y]};{rcases E with E|E;{linarith only[B,E,F,G,I,a2,c,c6,c9,d0,d1,d3,d6,f,j,n,u]};{rcases P with P|P<;>linarith only[A,D,E,F,M,P,b0,c,c2,f,h,j,q,y]}}};{rcases a7 with a7|a7;{rcases a1 with a1|a1<;>linarith only[B,D,F,M,a0,a1,a7,b0,b6,c,f,h,j,q,v,x,y]};{linarith only[F,M,W,a7,a8,b0,c,f,j,v,y]}}}
        ·rcases C with C|C
         {rcases c3 with c3|c3;{linarith only[A,D,G,I,N,W,c,c3,c6,d0,d1,f,f0,h,h0,j,n,q,u,y]};{rcases t with t|t|t;{linarith only[A,W,b4,b7,c,c0,c3,f,h,r,t,u,v]};{rcases B with B|B;{rcases b1 with b1|b1;{linarith only[A,B,C,I,L,M,S,a4,a9,b1,b4,b9,c3,h,n,r]};{rcases a6 with a6|a6<;>linarith only[B,C,F,I,L,M,W,a4,a6,a8,b0,b1,b4,b7,b9,c,c3,f1,n,q,r,t,u]}};{rcases e4 with e4|e4;{rcases c4 with c4|c4;{rcases a7 with a7|a7;{rcases J with J|J;{rcases p with p|p<;>linarith only[B,D,J,M,a0,c,f,h,j,p,q,v,x,y]};{linarith only[B,D,J,M,a0,a7,b6,c,f,h,j,q,r,v,x,y]}};{linarith only[a7,c4,c8]}};{linarith only[B,C,D,G,I,S,a0,c,c4,e4,f,g0,h,j,q,r,v,x]}};{linarith only[B,C,G,a0,c,e4,f,f1,h,q,r,t,u,v,x]}}};{linarith only[D,F,W,a8,b7,c,d3,f,h,j,q,t,u,v,x,y]}}}
         {rcases t with t|t|t;{rcases d2 with d2|d2<;>linarith only[A,C,D,I,N,S,W,b4,b7,c,c0,c7,d2,f,h,j,n,r,t,u,v,y]};{rcases b2 with b2|b2;{rcases B with B|B;{rcases c3 with c3|c3<;>linarith only[A,B,C,D,I,N,S,W,b2,b4,b7,c3,d6,h,j,n,q,r,t,u,y]};{rcases e0 with e0|e0;{linarith only[B,C,D,I,M,W,a0,b4,c,c7,e0,f,g0,h,j,r,t,u,v,y]};{rcases U with U|U;{linarith only[B,C,G,I,U,W,b4,c,c8,e0,f,j,q,r,t,u,v]};{rcases c4 with c4|c4;{linarith only[C,G,I,U,b9,c4,c7,c8,t,u,v]};{rcases f7 with f7|f7<;>linarith only[B,C,D,I,U,W,a0,b2,b4,c,c0,c4,c7,e0,f,f7,h,j,n,r,t,u,v,x,y]}}}}};{linarith only[A,C,D,I,b2,c,c7,f,h,j,r,t,u,v,y]}};{linarith only[D,F,W,a8,b7,c,d3,f,h,j,q,t,u,v,x,y]}}
    ·rcases A with A|A
     ·linarith only[A,I,d7,n]
     ·rcases a8 with a8|a8
      ·linarith only[A,F,G,I,a8,b4,c0,e1,h,n,q,r]
      ·rcases y with y|y
       {rcases E with E|E;{linarith only[A,E,F,M,W,a2,a8,b0,c,e1,f,h,j,q,v,y]};{rcases g3 with g3|g3;{linarith only[A,F,M,W,b0,c,e1,f,g3,h,j,q,y]};{rcases c4 with c4|c4;{rcases p with p|p;{rcases a7 with a7|a7<;>linarith only[a7,b6,c4,c8,p]};{rcases P with P|P<;>linarith only[D,E,F,M,P,a0,a8,b0,c,c2,c4,c7,c8,e1,f,g3,h,j,p,v,x,y]}};{linarith only[F,M,W,a8,b0,c,c4,f,g0,j,v,y]}}}}
       ·rcases C with C|C
        {rcases a3 with a3|a3;{rcases V with V|V;{rcases b5 with b5|b5;{linarith only[A,N,V,W,b4,b5,c,f,h,u,v]};{rcases t with t|t|t;{linarith only[b5,t]};{rcases b8 with b8|b8;{linarith only[b5,b8]};{rcases B with B|B;{rcases p with p|p<;>linarith only[B,C,I,L,M,S,a9,b5,b8,n,p,q,r,t]};{rcases e4 with e4|e4;{rcases a7 with a7|a7;{rcases J with J|J;{rcases p with p|p<;>linarith only[B,D,J,M,a0,c,f,h,j,p,q,v,x,y]};{linarith only[B,D,J,M,W,a0,a7,b4,b6,c,f,h,j,q,r,v,y]}};{linarith only[B,C,D,G,I,S,W,a0,a7,b4,c,e4,f,h,j,q,r,v]}};{linarith only[A,B,C,G,a3,b9,c,e4,f,f1,h,q,r,t,u,v,x]}}}};{linarith only[D,F,W,a8,b5,c,c7,d3,f,h,j,t,u,v,x,y]}}};{rcases b2 with b2|b2;{rcases B with B|B;{rcases b7 with b7|b7;{rcases p with p|p<;>linarith only[A,B,D,L,M,N,a3,b7,b9,c,c6,d0,d1,g6,h,j,p,q,v,x,y]};{rcases c3 with c3|c3<;>linarith only[A,B,D,I,N,V,W,b2,b4,b7,c3,d6,h,j,n,q,y]}};{linarith only[A,B,D,V,c,f,h,j,q,v,x,y]}};{linarith only[A,D,N,V,b2,c,f,h,j,q,v,y]}}};{linarith only[C,D,G,I,N,S,a3,c,c6,d0,d1,d3,f,j,q,r,u,v,x,y]}}
        {rcases a3 with a3|a3;{rcases a6 with a6|a6;{rcases b2 with b2|b2;{rcases b1 with b1|b1;{rcases t with t|t|t;{linarith only[A,D,L,M,W,a4,a6,a8,b0,b1,b2,c,h,j,q,t,u,v,y]};{rcases B with B|B;{linarith only[B,L,M,W,a4,a6,a8,b0,b1,b2,y]};{rcases U with U|U<;>linarith only[B,C,D,G,I,U,W,a0,a6,a8,b0,b4,c,f,h,j,q,r,t,u,v,y]}};{linarith only[D,F,W,a4,a8,b1,c,d3,e1,f,h,j,q,t,u,v,x,y]}};{rcases U with U|U<;>linarith only[C,D,F,I,M,S,U,W,a4,a6,a8,b0,b1,c,f,j,q,v,y]}};{linarith only[A,D,F,M,a6,b0,b2,c,c7,f,h,j,y]}};{rcases g5 with g5|g5;{rcases b3 with b3|b3;{rcases d9 with d9|d9;{rcases f3 with f3|f3;{rcases B with B|B;{linarith only[A,B,C,D,I,M,S,a4,a9,b3,c,f3,h,j,n,q,r,y]};{rcases t with t|t|t;{linarith only[A,B,D,a4,a9,b3,c,d6,f0,f3,h,q,t,u,v,y]};{rcases d2 with d2|d2;{linarith only[A,C,I,S,b4,c0,d2,h,n,r]};{rcases U with U|U<;>linarith only[B,C,D,G,I,U,W,a4,b3,b9,c,c8,d2,f,f3,j,q,r,t,u,v,y]}};{linarith only[B,C,I,M,S,W,a3,a8,b9,c,d9,f,h,r,t,u,v,x]}}};{linarith only[a3,c8,f3]}};{rcases U with U|U<;>linarith only[A,C,D,F,G,I,S,U,W,a4,a8,b3,c,c7,c8,d9,f,h,j,q,v,y]}};{rcases d8 with d8|d8;{rcases t with t|t|t<;>linarith only[A,C,D,F,I,M,N,a6,a9,b3,c,c7,d8,e1,f,h,j,q,r,t,u,v]};{linarith only[G,c2,d8,g5]}}};{linarith only[A,C,D,I,S,W,b4,c,f,g5,h,j,r,v,y]}}};{linarith only[C,D,G,I,S,a3,c,c0,f,j,q,r,v,x,y]}}
   ·rcases a3 with a3|a3
    ·rcases Q with Q|Q
     ·rcases e9 with e9|e9
      ·rcases p with p|p<;>linarith only[F,M,Q,W,a9,b0,c,e9,f,g8,h,h4,n,p,q,r]
      {rcases P with P|P;{rcases c1 with c1|c1;{rcases E with E|E;{rcases f9 with f9|f9;{rcases t with t|t|t;{linarith only[E,G,N,Q,a2,b6,c,c1,f,h,j,n,q,t,u,v]};{rcases C with C|C;{rcases p with p|p<;>linarith only[C,E,G,M,Q,a3,a9,b6,c,c1,c7,f,f9,h,j,n,p,q,r,t,u]};{linarith only[C,E,G,I,N,Q,a2,b6,c,c1,f,h,j,n,q,r,t,u,v]}};{linarith only[E,F,G,N,a2,b4,b6,c,c1,d3,e9,f,g7,j,t,u]}};{linarith only[E,F,N,Q,a2,b4,b6,c,c1,e9,f,f9,g7,j]}};{rcases a6 with a6|a6;{linarith only[E,F,G,N,P,Q,a2,a6,b0,b4,b6,c,c1,c7,e9,f,f1,j]};{rcases d9 with d9|d9;{rcases t with t|t|t;{linarith only[E,G,N,P,Q,a6,c,c6,d0,d1,f,h,n,q,t,u,v]};{rcases X with X|X;{linarith only[E,G,N,P,Q,X,a6,a9,c,f,h,n,q,r]};{rcases b1 with b1|b1<;>rcases a5 with a5|a5|a5<;>linarith only[D,E,G,I,L,M,P,Q,S,X,a3,a4,a5,a6,b1,b9,c,c7,d3,f,f1,h,n,q,r,t,u,v]}};{linarith only[E,F,N,P,a3,a6,b9,c,d3,d9,f,f1,h,n,t,u]}};{linarith only[E,F,G,N,P,Q,a2,a6,b4,b6,c,c1,d9,e9,f,g7,q]}}}};{rcases J with J|J<;>linarith only[J,L,M,Q,a2,a3,a4,b9,c,c0,c1,f0,h,n,q,r,x]}};{rcases t with t|t|t;{linarith only[M,N,P,Q,a3,b9,c,c2,f,h,n,t,u,v,x]};{rcases C with C|C;{rcases p with p|p<;>linarith only[C,I,M,P,Q,S,a3,b9,c,c2,f,f0,h,n,p,r,t,u,v,x]};{linarith only[C,I,M,N,P,Q,S,a3,b9,c,c2,f,h,n,r,v,x]}};{linarith only[F,M,N,P,Q,a3,b9,c,c2,f,h,n,t,u,x]}}}
     {rcases E with E|E;{rcases e0 with e0|e0;{linarith only[E,F,Q,a2,a9,c,e0,f,f0,g0,j]};{rcases f4 with f4|f4;{linarith only[E,F,Q,a9,c,c0,f,f4,j,r]};{rcases B with B|B;{rcases g4 with g4|g4;{rcases g2 with g2|g2;{rcases X with X|X;{rcases c1 with c1|c1;{rcases c9 with c9|c9<;>linarith only[E,F,M,N,Q,X,a4,b6,c,c1,c5,c9,d6,f,f4,g2,h,j,n]};{linarith only[G,L,X,a2,a4,a9,c,c0,c1,f0,n,x]}};{linarith only[B,E,F,I,M,Q,X,a2,a3,c,d3,f,g9,j]}};{linarith only[B,E,F,M,Q,a2,b6,c,f,g2,g4,h,j,n,v]}};{linarith only[E,F,N,Q,a2,c,c8,d6,e0,f,g4,j,v]}};{rcases J with J|J;{linarith only[B,E,F,J,Q,a2,c,f,j,v,x]};{rcases U with U|U;{linarith only[B,E,J,U,a2,c,f,j,r,v,x]};{rcases e6 with e6|e6;{rcases e3 with e3|e3;{linarith only[L,a2,a4,c0,e3,e6,r]};{rcases e7 with e7|e7<;>linarith only[J,U,a2,a4,b6,c,c0,c5,e3,e7,f,f4,r,x]}};{linarith only[E,J,U,b6,c,e6,f,j,r,v]}}}}}}};{rcases P with P|P<;>linarith only[D,E,F,M,N,P,Q,a9,c,c2,f,h,j,n,q,r]}}
    {rcases K with K|K|K;{linarith only[G,K,N,a3,c,c0,f,j,r,u,v,x]};{rcases a5 with a5|a5|a5<;>linarith only[G,I,K,N,S,a3,a5,c,c0,c6,d0,d1,d3,f,j,q,r,u,v,x]};{linarith only[F,K,a3,c,c0,f,j,r,u,x]}}
   ·linarith only[G,n]
  ·rcases V with V|V
   ·rcases b8 with b8|b8
    ·linarith only[N,V,a0,b8,c,c0,f,h,r,u,v,x]
    ·rcases b5 with b5|b5
     ·linarith only[N,V,a0,b5,c,c0,f,h,r,u,v,x]
     ·rcases d4 with d4|d4
      {rcases e2 with e2|e2;{linarith only[V,a0,c5,d4,e2,f,h,h0]};{rcases d8 with d8|d8;{linarith only[G,d8,h1,q]};{rcases A with A|A;{linarith only[A,a0,e2]};{rcases n with n|n|n;{rcases J with J|J;{rcases B with B|B;{rcases C with C|C;{rcases p with p|p<;>linarith only[A,B,C,G,I,J,L,S,V,b5,b8,c,h,n,p,r,x]};{linarith only[B,C,I,S,V,n,r]}};{rcases p with p|p<;>linarith only[B,G,J,L,V,a0,c,f,h,p,v,x]}};{rcases a1 with a1|a1<;>linarith only[A,D,G,I,J,V,a1,b5,b8,c,d4,f,h,j,n,q,r]}};{linarith only[G,n]};{rcases t with t|t|t;{linarith only[b5,t]};{rcases K with K|K|K;{linarith only[K,b5]};{rcases J with J|J;{rcases p with p|p;{rcases a5 with a5|a5|a5<;>linarith only[A,I,J,L,N,S,a5,b5,b8,c,d4,n,p,q,r,t,u,x]};{linarith only[A,G,J,K,L,c,h,n,p,q,u,x]}};{linarith only[A,G,J,K,c,f,h,q,r,u,x]}};{rcases a1 with a1|a1<;>linarith only[A,D,F,K,a1,a9,c,c2,d4,d8,f,h,j,n,u,x]}};{rcases c9 with c9|c9;{linarith only[A,F,c,c9,f,h,n,t,u,x]};{rcases K with K|K|K;{linarith only[A,F,K,V,c,c9,f,h,u,x]};{linarith only[A,F,K,c,c9,f,h,q,u,x]};{rcases a1 with a1|a1<;>linarith only[A,D,F,G,K,a1,a9,c,d4,f,h,j,n,q,u,x]}}}}}}}}
      {rcases f6 with f6|f6;{linarith only[G,b5,b8,c5,d4,f,f6,g0,j,r]};{rcases K with K|K|K;{linarith only[K,b5]};{rcases p with p|p<;>linarith only[G,K,V,a0,b9,c,c8,d4,f,f6,h,p,q,r,u,x]};{rcases E with E|E;{rcases f2 with f2|f2;{linarith only[E,F,G,K,V,a0,a2,b9,c,c5,c8,f,f2,f6,h,u]};{rcases e5 with e5|e5;{linarith only[a2,c6,e5,f2]};{rcases f8 with f8|f8;{linarith only[E,F,G,K,V,a0,a2,b6,c,d4,f,f2,f8,h,j,r,u]};{rcases g1 with g1|g1;{linarith only[E,F,G,K,a0,a2,b6,c,e5,f,g1,h,h2,j,u,x]};{rcases U with U|U;{linarith only[E,F,G,K,U,V,a4,a9,c,d4,d7,f2,g1,h,j,u]};{rcases b2 with b2|b2;{rcases e6 with e6|e6;{rcases e3 with e3|e3;{linarith only[L,a2,a4,c0,e3,e6,r]};{rcases e7 with e7|e7<;>linarith only[E,F,K,a2,a4,b2,b6,c,c0,c5,e3,e7,f,f8,j,r,u]}};{linarith only[E,F,K,a2,b2,b6,c,e6,f,j,u,v]}};{linarith only[F,K,U,a9,b2,c,f,r,u]}}}}}}};{linarith only[D,E,F,G,K,V,a0,a9,c,c2,c5,d4,f,h,j,q,r,u]}}}}
   {rcases n with n|n|n;{rcases e2 with e2|e2;{linarith only[I,e2,h3,n]};{rcases A with A|A;{linarith only[A,I,d7,n]};{rcases y with y|y;{rcases a1 with a1|a1<;>linarith only[A,D,F,G,V,a1,b0,c,d6,f,h,j,q,v,y]};{rcases p with p|p;{rcases B with B|B;{rcases d2 with d2|d2<;>linarith only[B,D,I,N,V,W,b4,c,c6,d0,d1,d2,d3,e2,f,j,n,p,q,u,v,y]};{linarith only[A,B,D,V,c,f,h,j,q,v,x,y]}};{linarith only[A,D,G,L,V,c,d6,h,j,p,q,v,x,y]}}}}};{linarith only[G,n]};{rcases b3 with b3|b3;{rcases Q with Q|Q;{rcases A with A|A<;>linarith only[A,N,Q,V,a4,b3,c,c8,d6,d7,f,h,n,q,v,x]};{rcases a7 with a7|a7<;>linarith only[F,G,Q,V,a7,b3,c,c8,d6,d7,f,j,n,x]}};{rcases y with y|y;{linarith only[D,F,G,I,b0,b3,c,c2,d7,f,g9,h,j,q,y]};{rcases p with p|p;{rcases A with A|A<;>linarith only[A,D,L,V,c,c6,c7,d0,d1,d6,d7,f,h,j,n,p,u,v,x,y]};{linarith only[D,L,V,c,d7,h,j,n,p,q,v,x,y]}}}}}
 ·rcases E with E|E
  {rcases y with y|y;{linarith only[E,F,L,a2,a9,b0,c,j,r,x,y]};{rcases X with X|X;{linarith only[D,L,N,X,a0,c,c5,c6,c7,d0,d1,h,j,u,x,y]};{rcases C with C|C;{rcases n with n|n|n;{linarith only[L,d5,n]};{linarith only[C,D,E,L,N,S,a2,a9,c,d5,j,n,q,r,y]};{rcases e5 with e5|e5;{linarith only[L,N,a2,c5,c6,e5]};{rcases b3 with b3|b3;{rcases J with J|J<;>linarith only[C,D,J,L,S,X,a4,b3,c,c5,c8,d0,d1,d5,e5,g8,h,j,n,q,r,u,x,y]};{rcases f5 with f5|f5;{rcases b1 with b1|b1;{linarith only[C,D,L,S,a0,a4,b1,b3,c,d5,f5,h,j,q,r,y]};{rcases J with J|J<;>linarith only[C,D,J,L,S,X,a4,b1,b3,c,c5,c6,d0,d1,d5,f5,h,h1,j,n,q,r,u,x]}};{linarith only[C,D,E,L,N,S,a2,a9,c,c2,d5,f5,j,r,y]}}}}};{linarith only[C,D,L,S,X,c,d5,h,j,q,r,x,y]}}}}
  {rcases K with K|K|K;{linarith only[D,E,K,L,N,c,c2,d7,h,j,q,u,v]};{rcases X with X|X;{linarith only[D,E,L,N,X,a0,a9,c,c2,h,j,q,r]};{rcases b8 with b8|b8;{linarith only[K,L,N,X,b8,c,h,q,u,v,x]};{rcases e8 with e8|e8;{linarith only[K,L,N,X,c,e8,h,q,u,v,x]};{rcases J with J|J;{rcases C with C|C;{rcases n with n|n|n;{linarith only[L,d5,n]};{rcases P with P|P<;>rcases p with p|p<;>linarith only[C,D,E,I,J,K,L,M,N,P,S,b8,c,c2,c5,c6,d0,d1,d3,d5,e8,h,j,n,p,q,r,u,x]};{rcases p with p|p<;>linarith only[C,J,K,L,S,a0,b8,c,c5,c6,d0,d1,d5,e8,h,n,p,q,r,u,v,x]}};{linarith only[C,J,K,L,S,a0,c,c5,d5,e8,h,q,r,u,x]}};{linarith only[J,K,L,M,X,c,h,q,r,u,x]}}}}};{linarith only[D,E,F,K,L,M,N,a0,a9,c,c2,h,j,q,r,u]}}
