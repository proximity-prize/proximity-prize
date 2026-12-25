import ProximityPrize.SubmissionBinaryLower.CpTree60c
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 20350000 in
theorem tree_d {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (f:0≤ i-b)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (E:0≤ z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (U:0≤ k+2*i)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (e4:0≤ s)
 (a5:0≤ yy)
 (c8:0≤ yy)
 (c0:0≤ -g∨0≤ -yy)
 (j:0≤ -l+2*s-o)
 (e2:0≤ 1+2*o+i)
 (c1:0≤ 1+2*d+i)
 (d7:0≤ -d+o-z+i)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (c2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (x:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (p:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (B:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (q:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (S:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (a4:0≤ uu-zz∨0≤ -yr+uu)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (X:0≤ 7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*yy+2*v)
 (e3:0≤ rB)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (e6:0≤ rC)
 (e0:0≤ 1-rC)
 (d3:0≤ -2-k∨0≤ k)
 (c3:0≤ -2-yr+rC∨0≤ yr-rC)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (a6:0≤ -s∨0≤ -1+s)
 (c6:0≤ -1-d∨0≤ d)
 (C:0≤ -i∨0≤ -1+i)
 (a1:0≤ -H∨0≤ -1+H)
 (a9:0≤ -1-xr∨0≤ xr)
 (c4:0≤ -1-yr∨0≤ yr)
 (b5:0≤ -rB∨0≤ -1+rB)
 (b6:0≤ -a+z∨0≤ -2+a-z)
 (a2:0≤ -v∨0≤ -1+v)
 (c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (b7:0≤ -4-k+2*a+2*rB∨0≤ k-2*a-2*rB)
 (a7:0≤ -k-2*a-2*rB∨0≤ -4+k+2*a+2*rB)
 (L:0≤ -k+2*z-2*rB∨0≤ -4+k-2*z+2*rB)
 (c7:0≤ -yr∨0≤ -1+yr)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB):0≤2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v:=by
 by_contra! he
 have c:2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v≤ -1:=by clear * - he;omega
 rcases S with S|S
 ·rcases c6 with c6|c6
  ·linarith only[S,b2,b8,b9,c6]
  ·rcases a1 with a1|a1
   {rcases b5 with b5|b5;{rcases x with x|x<;>linarith only[E,J,N,P,Q,S,X,b2,b4,b5,c,f,h,j,r,t,x,y]};{rcases x with x|x;{rcases p with p|p|p;{rcases b3 with b3|b3;{rcases c5 with c5|c5;{linarith only[A,F,I,K,a0,a1,a3,a8,b1,b3,b4,c,c5,c6,d5,d7,f,h,j,p]};{rcases c2 with c2|c2|c2<;>linarith only[A,D,E,N,P,Q,S,b0,b1,b3,b5,c,c2,c5,d5,d8,f,h,r,x]}};{linarith only[D,E,F,I,J,K,X,a1,a3,b1,b3,c,c6,c8,d9,f,j,p,u]}};{rcases a9 with a9|a9;{rcases M with M|M;{linarith only[G,I,M,U,V,a3,a9,c,c8,f,h,p,u,y]};{rcases W with W|W;{linarith only[G,I,M,U,V,W,a3,a9,c,f,h,p,u,y]};{rcases a4 with a4|a4;{linarith only[W,a4,a5,d0,d9,p]};{rcases w with w|w;{rcases b7 with b7|b7;{rcases n with n|n|n;{linarith only[A,D,I,M,V,a0,a3,b7,c,h,n,p,r,u,w,x,y]};{rcases B with B|B|B;{linarith only[A,B,G,I,K,M,a0,a1,a3,b7,c,h,n,p,r,u,x]};{rcases a7 with a7|a7<;>linarith only[A,B,G,I,K,M,U,a0,a1,a3,a7,b5,c,f,h,n,p,r,t,u,y]};{linarith only[B,F,a0,b7,c,f,h,n,r,t,y]}};{linarith only[A,D,I,M,V,a0,b7,c,f,h,n,r,t,w,y]}};{linarith only[A,D,M,N,P,V,b0,b7,c,f,h,w,y]}};{linarith only[A,D,E,J,P,Q,S,V,W,a4,a9,c,d0,f,j,t,w,y]}}}}};{rcases n with n|n|n<;>linarith only[E,F,J,K,Q,S,X,a1,a9,c,f,h,j,n,r,t,u,x]}};{linarith only[S,p]}};{rcases d3 with d3|d3<;>linarith only[E,F,G,I,J,K,Q,S,X,a5,b1,b8,c,d2,d3,d4,f,h,j,r,t,u,x]}}}
   ·rcases w with w|w<;>linarith only[D,E,F,J,P,Q,S,U,V,X,a1,b4,c,f,h,j,t,u,w]
 ·rcases L with L|L
  ·rcases a2 with a2|a2
   ·rcases C with C|C
    ·linarith only[C,L,N,a8,b4,c,c1,d7,f,h,j,u]
    ·rcases p with p|p|p
     ·linarith only[C,b1,p]
     {rcases c4 with c4|c4;{rcases q with q|q|q;{linarith only[C,G,I,K,P,U,b2,b8,c,f,h,j,p,q,t]};{linarith only[C,G,I,K,U,a3,c,c4,c8,f,h,j,p,q,t,u]};{rcases a6 with a6|a6;{linarith only[C,G,I,K,P,U,a6,b2,b8,c,f,h,j,p,t]};{rcases W with W|W;{linarith only[F,G,U,W,a3,c,c4,f,h,j,p,q,u]};{rcases x with x|x;{rcases a4 with a4|a4;{linarith only[W,a4,a5,d0,d9,p]};{rcases b6 with b6|b6;{rcases c9 with c9|c9;{linarith only[C,E,G,J,Q,W,X,a4,b6,c,c9,d0,f,j,p,r,t,x]};{rcases w with w|w;{rcases B with B|B|B;{linarith only[B,C,D,F,L,N,Q,S,V,a6,b4,c,d4,h,j,p,r,w,y]};{rcases n with n|n|n;{linarith only[B,C,D,F,Q,V,b4,b6,c,d6,h,j,n,p,r,w,y]};{rcases d1 with d1|d1<;>linarith only[B,C,F,N,Q,a0,a8,b2,b4,b6,c,c9,d1,e1,f,h,j,n,p,r,t,y]};{linarith only[A,B,D,F,V,b1,c,d4,f,h,j,n,q,r,w,y]}};{linarith only[A,B,D,F,L,N,V,a8,c,f,h,j,q,r,t,w,y]}};{linarith only[A,D,J,P,Q,W,a4,b6,c,d0,f,j,p,r,t,w,x,y]}}};{linarith only[A,F,L,N,a3,b6,c,f,h,j,p,q,r,t,u,x,y]}}};{linarith only[A,G,Q,W,X,a5,b8,c,c4,d2,f,j,p,r,x]}}}}};{linarith only[D,E,I,J,K,L,N,Q,X,c,c4,f,h,j,p,t,u,y]}}
     {rcases c7 with c7|c7;{rcases q with q|q|q;{linarith only[C,G,I,K,P,U,c,e2,f,h,j,p,q,t]};{linarith only[C,G,I,K,a2,a5,b9,c,c7,f,h,j,p,q,t,u]};{rcases c0 with c0|c0;{linarith only[c0,p]};{rcases n with n|n|n<;>linarith only[A,E,F,G,I,J,K,L,N,a2,a8,c,c0,c7,e1,f,h,j,n,p,q,r,t,u,y]}}};{linarith only[D,U,a2,c,c7,d2,d6,e5,f]}}
   {rcases M with M|M;{linarith only[M,U,X,a2,a5,b9,c,c1,f,j,t,u,y]};{rcases c3 with c3|c3;{rcases C with C|C;{linarith only[C,L,N,a8,b4,c,c1,d7,f,h,j,u]};{rcases q with q|q|q;{linarith only[C,G,I,K,P,U,b2,b8,c,c1,f,h,j,q,t,u]};{linarith only[G,U,a2,b2,b9,c,c3,c8,d6,e0,f,j,q,r,u]};{rcases a6 with a6|a6;{linarith only[C,G,I,K,P,U,a6,b2,b8,c,e2,f,h,j,t]};{rcases x with x|x;{rcases w with w|w;{rcases B with B|B|B;{linarith only[A,B,C,F,P,c,h,j,q,r,x]};{rcases n with n|n|n;{linarith only[A,B,C,F,c,h,j,n,q,r,x]};{rcases p with p|p|p;{linarith only[C,b1,p]};{rcases a7 with a7|a7<;>linarith only[A,B,C,G,I,K,M,N,U,a0,a3,a7,c,f,h,n,p,r,t,u,x,y]};{linarith only[A,B,C,G,I,K,a6,b9,c,f,h,n,p,q,r,t,u]}};{linarith only[A,B,D,F,V,c,f,h,j,n,q,r,t,w,y]}};{linarith only[A,B,D,F,L,N,V,a8,b1,c,d4,f,h,j,q,r,w,y]}};{linarith only[c3,e0,w]}};{linarith only[A,G,L,M,a2,a5,a8,b9,c,c3,e0,e3,f,r,t,u,x,y]}}}}};{linarith only[A,D,J,L,M,X,a2,a8,c,c1,c3,c8,e3,e6,f,j,t,u,y]}}}
  {rcases q with q|q|q;{linarith only[E,F,L,P,a0,b0,c,c1,f,h,j,q,u]};{linarith only[E,F,J,L,X,a0,a5,b0,b9,c,f,h,j,q,u]};{rcases w with w|w;{linarith only[A,D,E,F,L,P,V,a0,b0,c,f,h,j,q,w,y]};{rcases n with n|n|n<;>linarith only[A,D,E,J,L,P,a0,a5,b0,c,c1,d2,e4,f,j,n,q,r,t,u,w,y]}}}
