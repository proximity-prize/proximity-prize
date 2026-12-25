import ProximityPrize.SubmissionBinaryLower.CpTree60g
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 28875000 in
theorem tree_h {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (v:0≤ i)
 (f6:0≤ b)
 (f:0≤ i-b)
 (a5:0≤ -i+e)
 (f1:0≤ 1-e)
 (p:0≤ H)
 (d3:0≤ 1-i-H)
 (f3:0≤ -H+e)
 (M:0≤ a)
 (q:0≤ a-z)
 (f7:0≤ z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (N:0≤ 2*o+4*g-m)
 (c4:0≤ k+2*i-m)
 (b4:0≤ k+2*i)
 (a2:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (f4:0≤ s)
 (L:0≤ yy)
 (g0:0≤ yy)
 (A:0≤ -g∨0≤ -yy)
 (h:0≤ -l+2*s-o)
 (f9:0≤ 1+2*o+i)
 (W:0≤ 1+2*d+i)
 (J:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b9:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (a7:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (c0:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (F:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (a8:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (a9:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (b1:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (d1:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (r:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (S:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (c1:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (e0:0≤ -g∨0≤ a+2*d-i+4*g+e-m)
 (b2:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (g1:0≤ k-2*a-4*R+4*H-2*xr)
 (X:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (K:0≤ a-o+2*R-T-2*g+uu)
 (d4:0≤ -a+o-2*R+T+2*g-uu)
 (b5:0≤ a-o-yy+R-g+zz)
 (c5:0≤ -a+o+yy-R+g-zz)
 (U:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ -xr∨0≤ -yr)
 (D:0≤ yr-uu∨0≤ yr-zz)
 (Q:0≤ 2+2*w)
 (u:0≤ 2+2*w-xr+yr)
 (f2:0≤ 2+2*w)
 (x:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f5:0≤ 2-rA)
 (b6:0≤ 2*w+rA)
 (e4:0≤ 2-rB)
 (d5:0≤ 2*w-xr+yr+rB)
 (g2:0≤ 2-rC)
 (g3:0≤ 2*w+rC)
 (c6:0≤ -uu∨0≤ -2+uu)
 (E:0≤ -yr∨0≤ -2+yr)
 (e6:0≤ -R+T∨0≤ -4+R-T)
 (V:0≤ -4-yy+g∨0≤ yy-g)
 (C:0≤ -1-d∨0≤ d)
 (c7:0≤ -1-o∨0≤ o)
 (d6:0≤ -i∨0≤ -1+i)
 (t:0≤ -1-R∨0≤ R)
 (b7:0≤ -1-T∨0≤ T)
 (P:0≤ -g∨0≤ -1+g)
 (a3:0≤ -2-zz∨0≤ zz)
 (a4:0≤ -2-uu∨0≤ uu)
 (e7:0≤ -4-uu-rC∨0≤ uu+rC)
 (c8:0≤ -1-l∨0≤ l)
 (e8:0≤ -o∨0≤ -1+o)
 (c2:0≤ -z∨0≤ -1+z)
 (G:0≤ -k∨0≤ -2+k)
 (d7:0≤ -H∨0≤ -1+H)
 (e9:0≤ -rA∨0≤ -2+rA)
 (d8:0≤ -k+2*z∨0≤ -4+k-2*z)
 (d9:0≤ -1-w∨0≤ w)
 (c3:0≤ -4-xr+2*zz+rB∨0≤ xr-2*zz-rB)
 (f0:0≤ -4-2*R-2*T-xr+rB∨0≤ 2*R+2*T+xr-rB)
 (b8:0≤ -4-2*R+2*T-xr+rB∨0≤ 2*R-2*T+xr-rB)
 (d2:0≤ -d∨0≤ -1+d)
 (c9:0≤ -xr∨0≤ -2+xr)
 (a0:0≤ -yr-rA∨0≤ -4+yr+rA)
 (e2:0≤ -k+xr∨0≤ -2+k-xr)
 (e3:0≤ -k+l-o-2*g∨0≤ -4+k-l+o+2*g)
 (e5:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (e1:0≤ -4-yy+g-yr+rA∨0≤ yy-g+yr-rA):0≤2*k-2*l+a-z+10*i-b+2*w:=by
 by_contra! he
 have c:2*k-2*l+a-z+10*i-b+2*w≤ -1:=by clear * - he;omega
 rcases E with E|E
 ·rcases a3 with a3|a3
  {rcases D with D|D;{rcases b2 with b2|b2;{linarith only[B,I,J,L,N,W,a3,b2,b5,c,f,h,j,n,u,v,x]};{rcases d7 with d7|d7;{rcases e7 with e7|e7;{rcases G with G|G;{rcases d1 with d1|d1;{rcases P with P|P;{rcases C with C|C;{linarith only[C,N,P,a6,f8]};{rcases d9 with d9|d9;{rcases b8 with b8|b8;{linarith only[B,C,D,G,K,a1,b0,b2,b8,c,d7,e4,f,h,j,n,u,x]};{rcases a8 with a8|a8|a8<;>linarith only[D,G,I,K,M,a1,a8,b2,b8,c,d5,d9,f,j,n,p,q,u,y]}};{linarith only[G,I,J,N,P,a2,c,d1,d9,f,f1,h,q,x]}}};{linarith only[B,D,G,I,K,M,P,W,c,d1,f,f1,j,n,p,q,u,y]}};{rcases c0 with c0|c0<;>linarith only[B,D,G,K,L,M,N,W,a3,a5,b2,b5,c,c0,d1,f,f3,f6,f7,h,j,n,p,q,u,x,y]}};{rcases U with U|U<;>linarith only[B,D,G,I,J,K,L,N,U,W,a3,b5,c,e7,f,g3,h,j,n,p,q,u,v,x,y]}};{linarith only[B,D,J,K,L,a3,a6,b0,b2,b5,c,d7,e7,f,g2,j,n,u,v,y]}};{linarith only[D,J,K,M,W,c,d7,f,h,j,n,q,u,v,x,y]}}};{linarith only[B,D,J,L,Q,a3,a6,b0,b4,b5,c,f,h,j,v,x]}}
  ·rcases t with t|t
   ·rcases S with S|S|S
    ·linarith only[B,E,J,Q,S,X,a6,b0,b4,c,f,h,t,v]
    ·rcases a4 with a4|a4
     ·rcases U with U|U<;>linarith only[B,I,K,N,U,a1,a4,a5,b0,c,f,f1,h,j,n,p,q,t,u,v,x,y]
     ·rcases c7 with c7|c7
      {rcases r with r|r|r;{linarith only[B,E,N,W,X,b4,c,c7,d0,f,f2,h,q,r,t]};{linarith only[B,E,L,N,X,a6,c7,d0,d3,h,p,r,t]};{rcases a8 with a8|a8|a8<;>linarith only[B,I,M,W,a6,a8,c,c7,d3,f,h,j,n,p,q,r,u,x,y]}}
      {rcases C with C|C;{linarith only[C,a6,c7]};{rcases a0 with a0|a0;{rcases V with V|V;{rcases r with r|r|r;{linarith only[B,C,E,L,V,X,a0,a1,b4,b6,c,f,h,r,t,v]};{linarith only[B,E,I,L,V,X,a0,a1,a6,b6,c,c4,f,h,r,t,v]};{rcases F with F|F|F;{rcases c3 with c3|c3;{rcases A with A|A;{linarith only[A,L,V]};{rcases e2 with e2|e2<;>linarith only[A,E,F,M,X,a2,a4,a5,c,c3,c5,d4,e2,e4,f,f3,g1,h,j,n,p,q,r,u,v,x,y]}};{linarith only[B,C,I,J,L,N,b5,c,c3,d5,f,h,j,v,x]}};{linarith only[F,L,V]};{rcases e5 with e5|e5;{rcases A with A|A<;>linarith only[A,C,E,F,L,V,a1,c,c5,e5,f,h,j,n,p,q,r,u,x,y]};{linarith only[C,F,I,L,M,N,a4,b5,c,d4,e5,f,h,j,n,p,q,r,u,v]}}}};{rcases b9 with b9|b9|b9;{linarith only[B,C,J,L,S,X,a0,a3,b0,b6,b9,c,c5,d3,f,h,p,t,x]};{rcases a9 with a9|a9|a9;{rcases c0 with c0|c0;{linarith only[C,J,S,V,X,a0,a1,a3,a5,b6,b9,c,c0,c4,c5,f,h,t,v,x]};{rcases d8 with d8|d8;{linarith only[C,E,J,S,V,X,a0,a1,a5,a9,b6,b9,c,c0,d8,h,n,p,t,u,x]};{rcases A with A|A<;>linarith only[A,E,I,N,V,a2,c,d0,d8,f,h,j,n,p,q,t,u,v,x]}}};{linarith only[B,C,I,J,N,S,X,a0,a3,a5,a9,b6,b9,c,c5,d3,f,h,p,t,x]};{linarith only[I,S,V,a5,a9,b9,c,f,h,j,n,p,q,u,v]}};{linarith only[B,C,J,N,S,V,X,a0,a3,b6,b9,c,c4,c5,f,h,t,v,x]}}};{linarith only[E,a0,f5]}}}
    {rcases c6 with c6|c6;{rcases P with P|P;{rcases c2 with c2|c2;{linarith only[I,N,P,a2,c,c2,c4,d0,f,h,j,n,p,t,u,v,x]};{rcases b1 with b1|b1|b1|b1|b1;{rcases c1 with c1|c1<;>linarith only[I,J,K,P,S,a2,a5,b1,c,c1,c2,c6,f,h,j,n,p,t,u,x,y]};{linarith only[b1,c2,q]};{linarith only[J,P,S,a2,b1,c,c2,f,h,j,n,p,u,v,x,y]};{rcases c1 with c1|c1<;>linarith only[I,J,P,S,a2,a5,b1,c,c1,c2,f,h,j,n,p,t,u,x,y]};{linarith only[b1,t]}}};{rcases r with r|r|r;{linarith only[B,E,K,P,Q,W,X,a1,c,c6,f,h,r,t,y]};{linarith only[B,E,K,L,P,Q,a1,a6,c,c6,d3,f,h,n,p,r,t,u,y]};{rcases a9 with a9|a9|a9;{rcases d6 with d6|d6;{rcases e0 with e0|e0;{linarith only[P,e0]};{rcases C with C|C;{linarith only[C,W,d6]};{rcases A with A|A;{linarith only[A,P]};{rcases e3 with e3|e3;{rcases c3 with c3|c3<;>linarith only[A,B,C,I,J,L,M,N,a2,b5,c,c3,c5,d5,d6,e0,e3,e4,f,f1,f6,f7,h,j,n,p,v,x]};{linarith only[c,e3,f,h,j,n,p,q,r,u,v,y]}}}}};{linarith only[I,a9,c,c4,d6,h,j,n,p,q,r,u,y]}};{linarith only[B,E,I,P,X,a1,a6,a9,c,d3,f,h,n,p,r,t,u,y]};{linarith only[I,a9,c,f,h,j,n,p,q,r,u,v,y]}}}};{rcases r with r|r|r<;>linarith only[B,E,L,Q,S,X,a1,a6,b4,c,c6,d4,f,h,n,p,r,t,u,v,y]}}
   {rcases a4 with a4|a4;{rcases D with D|D;{rcases b7 with b7|b7;{rcases r with r|r|r;{linarith only[B,M,W,b7,c,f,f2,h,q,r,v,y]};{linarith only[K,M,a3,a4,b0,c,c5,f,f4,h,j,n,p,q,r,t,u,v,y]};{rcases U with U|U;{rcases e6 with e6|e6;{linarith only[b7,e6,t]};{rcases A with A|A;{rcases d2 with d2|d2;{rcases F with F|F|F;{linarith only[A,F,U,a5,a6,b7,c,d2,f,j,n,p,q,u,y]};{rcases b8 with b8|b8<;>linarith only[A,B,F,M,Q,U,a1,b0,b7,b8,c,d2,d5,e4,f,h,j,n,p,q,r,x,y]};{linarith only[A,F]}};{linarith only[U,a2,b0,c,d2,f,h,j,n,p,q,r,u,v,y]}};{linarith only[A,M,U,a3,b0,c,c5,e6,f,h,j,n,p,q,r,u,v,y]}}};{linarith only[I,K,N,U,a4,c,f,j,n,p,q,u,v,y]}}};{rcases C with C|C;{linarith only[C,D,K,N,W,b4,b7,c,f,f8,j,n,p,q,u]};{rcases e8 with e8|e8;{rcases f0 with f0|f0<;>linarith only[B,C,D,J,K,M,Q,b0,b4,b7,c,d5,e4,e8,f,f0,h,j,n,p,q,v,x]};{linarith only[D,K,Q,b0,b4,b7,c,e8,f,j,q,v]}}}};{linarith only[D,I,K,N,a3,a4,c,f,j,n,p,q,u,v,y]}};{rcases c9 with c9|c9;{rcases a0 with a0|a0;{rcases D with D|D<;>linarith only[B,D,J,K,L,M,W,a0,a3,a4,b5,b6,c,c9,f,h,j,n,p,q,v,x,y]};{linarith only[E,a0,f5]}};{rcases r with r|r|r<;>linarith only[B,E,L,M,W,a4,c,c9,d4,f,h,j,q,r,t,u,v,x,y]}}}
 ·rcases b3 with b3|b3
  {rcases F with F|F|F;{rcases c8 with c8|c8;{linarith only[Q,b4,c,c8,f,q,v]};{rcases a7 with a7|a7;{rcases G with G|G;{rcases b2 with b2|b2;{rcases t with t|t;{linarith only[B,F,J,Q,a5,a6,a7,c,c4,d0,f,h,t,x]};{rcases V with V|V;{rcases e9 with e9|e9;{linarith only[F,J,M,a5,a7,b6,c,e9,f,f4,h,q,x]};{rcases e1 with e1|e1;{linarith only[F,G,L,X,a5,a7,b2,e1,f3,f5,f9]};{rcases A with A|A<;>linarith only[A,G,V,a2,b3,b6,c,c8,e1,e9,f,g0,h,j,n,p,q,t,x]}}};{rcases A with A|A<;>linarith only[A,E,G,Q,V,a2,b3,c,c8,f,h,j,n,p,q,t,x]}}};{linarith only[E,b2,b3,j,n]}};{linarith only[G,a7,c,f,f2,q,v]}};{linarith only[E,Q,a7,b3,c,c4,c8,d0,f,j,n,p,q]}}};{linarith only[E,F,Q,a1,a2,b3,c,c4,d0,f,h,j,n,p,q,v,x]};{rcases a7 with a7|a7;{rcases t with t|t;{linarith only[B,F,Q,a1,a7,b3,c,f,h,n,p,t,x]};{rcases G with G|G;{rcases D with D|D;{linarith only[D,E,F,G,K,Q,b3,c,f,f4,j,n,p,q,t,x,y]};{rcases C with C|C<;>linarith only[C,D,F,G,L,Q,W,b4,b5,c,f,f9,j,q,t]}};{linarith only[G,Q,a7,c,f,q,v]}}};{linarith only[E,F,W,a7,b3,c,c4,f,f2,j,n,p,q,v]}}}
  ·linarith only[E,b3]
