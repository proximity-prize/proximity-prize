import ProximityPrize.SubmissionBinaryLower.CpTree60f
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 13475000 in
theorem tree_g {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (P:0≤ b)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (n:0≤ a-z)
 (a0:0≤ 1-z)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (c9:0≤ k+2*i)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (c0:0≤ yy)
 (a5:0≤ -g∨0≤ -yy)
 (d0:0≤ -l+2*s-o)
 (K:0≤ -s∨0≤ l-2*s+o)
 (a4:0≤ 1+2*d+i)
 (x:0≤ -d+o-z+i)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (q:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (c1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (d5:0≤ -2*l+4*i+3*m)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (a1:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (X:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (b0:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e1:0≤ a-o+2*R-T-2*g+uu)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (e2:0≤ a-o-yy+R-g+zz)
 (d6:0≤ -a+o+yy-R+g-zz)
 (a2:0≤ -xr∨0≤ -yr)
 (b4:0≤ uu-zz∨0≤ -yr+uu)
 (c3:0≤ -uu+zz∨0≤ -yr+zz)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (u:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (b2:0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (S:0≤ -4-2*yy-R+T+2*g+rA∨0≤ 2*yy+R-T-2*g-rA)
 (b3:0≤ -4-yy-R+T+g+rA∨0≤ yy+R-T-g-rA)
 (b6:0≤ -4+yy-R+T-g+rA∨0≤ -yy+R-T+g-rA)
 (b7:0≤ 2*yy-R+T-2*g+rA∨0≤ -4-2*yy+R-T+2*g-rA)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (c8:0≤ -H∨0≤ -1+H)
 (b8:0≤ -rA∨0≤ -2+rA)
 (a3:0≤ -4-3*yy-R+T+3*g+rA∨0≤ 3*yy+R-T-3*g-rA)
 (U:0≤ -4-4*yy-R+T+4*g+rA∨0≤ 4*yy+R-T-4*g-rA)
 (b9:0≤ -4+4*yy-R+T-4*g+rA∨0≤ -4*yy+R-T+4*g-rA)
 (b5:0≤ -4*yy+4*g-xr∨0≤ -4+4*yy-4*g+xr)
 (A:0≤ -3*yy+3*g-xr∨0≤ -4+3*yy-3*g+xr)
 (a6:0≤ -yy-R+T+g+rA∨0≤ -4+yy+R-T-g-rA)
 (I:0≤ -2*yy-R+T+2*g+rA∨0≤ -4+2*yy+R-T-2*g-rA)
 (c6:0≤ -3*yy-R+T+3*g+rA∨0≤ -4+3*yy+R-T-3*g-rA):0≤2*k-s+a+d-z+7*i+yy+2*v:=by
 by_contra! he
 have c:2*k-s+a+d-z+7*i+yy+2*v≤ -1:=by clear * - he;omega
 rcases D with D|D
 ·rcases b6 with b6|b6
  ·linarith only[D,G,J,L,P,Q,a0,b1,b2,b6,c,c9,h,j,p,u,w,y]
  {rcases F with F|F;{rcases b7 with b7|b7;{linarith only[D,J,L,V,b6,b7,c,c9,d3,h,j,p,r,u]};{rcases K with K|K;{rcases c3 with c3|c3<;>linarith only[K,N,a4,b7,c,c0,c2,c3,d1,d6,e1,h,n,p,r,t,u,x]};{rcases c1 with c1|c1<;>linarith only[D,F,J,K,L,b7,c,c1,d1,h,j,n,p,r,t,u,w,x,y]}}};{rcases b3 with b3|b3;{linarith only[E,F,J,P,Q,b1,b3,b6,c,c0,c9,h,j,n,u,w,y]};{rcases f with f|f|f<;>linarith only[D,F,J,L,P,a4,a9,b2,b3,c,c0,f,h,j,n,p,r,t,u,w,x,y]}}}
 ·rcases A with A|A
  {rcases M with M|M;{rcases f with f|f|f;{linarith only[B,D,E,G,M,N,a4,c,f,h,j,n,p,r,w,x]};{linarith only[B,D,E,G,M,N,c,f,h,j,p,r,w,x]};{rcases q with q|q|q;{linarith only[B,C,D,E,M,a0,a7,a8,c,d4,d9,f,h,j,p,q,y]};{rcases c5 with c5|c5;{linarith only[G,Q,c,c5,f,h,j,n,p,r,w,x,y]};{rcases I with I|I;{rcases a2 with a2|a2;{linarith only[D,M,a2]};{rcases c8 with c8|c8<;>linarith only[B,D,E,I,L,M,Q,a2,a4,c,c0,c2,c5,c8,d0,f,h,j,n,p,r,t,x,y]}};{linarith only[A,C,I,J,L,V,a4,a7,c,f,h,j,n,p,q,r,t,u,y]}}};{linarith only[B,C,D,E,G,M,N,c,f,h,j,p,q,w,x,y]}}};{rcases I with I|I;{rcases K with K|K;{rcases b9 with b9|b9<;>linarith only[A,G,J,K,L,M,N,P,Q,a0,a4,a9,b2,b9,c,c9,h,j,n,p,r,t,u,w,x]};{linarith only[A,I,J,K,L,M,Q,V,c,d1,d5,h,j,n,p,u,x]}};{linarith only[A,I,J,L,M,P,a7,b1,c,c0,d7,h,j,n,r,t,u,y]}}}
  ·rcases S with S|S
   ·linarith only[A,B,E,G,N,P,Q,S,a0,a9,b1,b2,c,h,j,p,w,y]
   ·rcases q with q|q|q
    ·linarith only[A,B,C,E,G,P,S,V,a0,a9,b2,c,d3,h,j,n,q,t,u]
    ·rcases U with U|U
     {rcases f with f|f|f;{linarith only[A,B,C,G,N,S,U,V,a8,c,f,j,n,q,t,w]};{linarith only[A,B,C,G,S,U,V,a8,c,f,h,j,n,p,q,t,w,x]};{rcases a5 with a5|a5;{linarith only[S,U,a5,p]};{rcases a6 with a6|a6;{linarith only[S,U,a6]};{rcases F with F|F;{linarith only[A,B,C,E,F,N,U,V,a0,a6,a7,a9,c,f,h,j,n,q,t]};{rcases I with I|I;{linarith only[A,B,E,F,I,Q,a4,a6,c,f,h,j,n,p,w,x,y]};{rcases b0 with b0|b0;{linarith only[I,U,b0,p]};{rcases b8 with b8|b8;{linarith only[C,G,P,a7,b1,b8,c,j,n,p,q,r,t,u,w,y]};{rcases a3 with a3|a3;{rcases a2 with a2|a2;{linarith only[D,a2,a3,a6]};{rcases c7 with c7|c7;{linarith only[F,J,L,Q,c,c7,f,j,n,p,r,t,w,x,y]};{rcases c4 with c4|c4<;>linarith only[B,E,F,Q,a2,a3,a4,c,c2,c4,c7,d0,f,h,j,n,p,r,w,x,y]}}};{rcases a1 with a1|a1|a1;{rcases b5 with b5|b5;{linarith only[C,J,L,a1,a3,a7,b0,b5,c,d8,h,q,r,t,u]};{rcases X with X|X<;>linarith only[B,C,G,N,P,V,X,a0,a1,a3,a5,a8,b0,b1,b5,c,e0,f,h,n,q,r,t,x]}};{linarith only[U,a1,a6,p]};{rcases X with X|X;{rcases W with W|W<;>linarith only[A,B,C,E,F,N,U,W,X,a0,a1,a3,a5,a6,a7,a8,b8,c,f,n,q,r,t,u]};{linarith only[C,F,X,a1,a3,a5,b0,b8,c,f,h,n,q,r,u]}}}}}}}}}}}
     {rcases W with W|W;{linarith only[A,B,C,E,G,P,S,W,a0,a7,a9,b2,c,h,j,n,p,q,t,u]};{rcases b4 with b4|b4;{linarith only[A,B,C,S,V,W,a8,a9,b4,c,d2,d4,e2,j,q,r,t,u,w]};{rcases c6 with c6|c6<;>linarith only[E,G,J,P,Q,U,V,W,b1,b4,c,c2,c6,d0,d1,d2,d5,h,j,n,p,r,t,u,w]}}}
    ·linarith only[A,B,C,E,G,P,S,V,a0,b2,c,h,j,n,q,t,u,w,y]
