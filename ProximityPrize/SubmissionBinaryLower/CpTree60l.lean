import ProximityPrize.SubmissionBinaryLower.CpTree60k
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 11000
set_option maxHeartbeats 20075000 in
theorem tree_l {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0≤ b)
 (h:0≤ i-b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (c1:0≤ -H+e)
 (a1:0≤ a)
 (G:0≤ a-z)
 (V:0≤ z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (b7:0≤ k+2*i)
 (A:0≤ -2*d+o)
 (b8:0≤ 1+2*d-o)
 (a7:0≤ -a-2*d+3*o+i)
 (b4:0≤ g)
 (a9:0≤ yy)
 (b0:0≤ yy)
 (a2:0≤ -g∨0≤ -yy)
 (v:0≤ -l+2*s-o)
 (p:0≤ -s∨0≤ l-2*s+o)
 (d5:0≤ 1+2*d+i)
 (W:0≤ k+3*i+T)
 (L:0≤ 1+4*R-e+π₀)
 (N:0≤ 1+4*T+π₀)
 (u:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (J:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (b1:0≤ -2*l+4*i+3*m)
 (c2:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (D:0≤ 2*a+2*i+4*R+m)
 (t:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (j:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (a3:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (q:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (M:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (b9:0≤ -uu+zz∨0≤ -yr+zz)
 (c4:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (d3:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d7:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (c9:0≤ 17*k-l-20*s+5*a+10*d-3*o-3*z+56*i-8*b+yy+2*R+4*H)
 (X:0≤ 7*k-2*l-5*s+2*a-2*z+24*i-8*b+R)
 (K:0≤ 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+yy+4*R+4*H)
 (Q:0≤ -2-k∨0≤ k)
 (I:0≤ -R+T∨0≤ -8+R-T)
 (b5:0≤ -1-d∨0≤ d)
 (c0:0≤ -i∨0≤ -1+i)
 (C:0≤ -b∨0≤ -1+b)
 (a8:0≤ -e∨0≤ -1+e)
 (b3:0≤ -yr∨0≤ -4+yr)
 (a5:0≤ -d∨0≤ -1+d)
 (x:0≤ -4-xr∨0≤ xr)
 (F:0≤ -4-k-2*z∨0≤ k+2*z)
 (c6:0≤ -4-2*k+xr∨0≤ 2*k-xr)
 (c7:0≤ 8-2*k-4*b+xr∨0≤ -12+2*k+4*b-xr)
 (c8:0≤ -2*k-4*b+2*xr∨0≤ -4+2*k+4*b-2*xr)
 (a6:0≤ yy-g∨0≤ -4-yy+g)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr):0≤7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+R+H:=by
 by_contra! he
 have f:7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+R+H≤ -1:=by clear * - he;omega
 rcases j with j|j|j
 ·linarith only[D,V,b2,c1,f,h,j,n,v,y]
 ·rcases p with p|p
  ·linarith only[D,G,X,a1,b6,b7,d2,f,h,j,p,v,w]
  ·rcases x with x|x
   {rcases P with P|P;{linarith only[P,a4,x]};{rcases c0 with c0|c0;{linarith only[P,V,a4,b2,b4,c0,d3,f,h,r,v,x]};{rcases F with F|F;{linarith only[F,P,V,b1,b6,r,y]};{rcases Q with Q|Q;{linarith only[F,P,Q,X,a0,a7,b2,b4,f,j,n,p,r]};{rcases C with C|C;{linarith only[C,F,V,a4,b2,f,r,v,x]};{rcases U with U|U;{linarith only[G,P,Q,U,a1,a4,b4,c0,f,h,j,p,r,x]};{rcases c with c|c|c;{linarith only[C,c]};{linarith only[F,G,P,Q,U,a4,b1,b4,c,c0,f,h,j,p,x]};{rcases t with t|t<;>linarith only[F,G,P,Q,U,a0,a4,b4,c,f,h,j,n,p,t,w,x]}}}}}}}}
   ·rcases q with q|q|q
    ·linarith only[D,E,G,X,a1,b6,b7,f,h,j,q,v,x]
    {rcases F with F|F;{linarith only[D,E,F,V,r,x,y]};{rcases u with u|u|u;{linarith only[E,F,K,L,X,b0,b7,f,h,j,n,p,q,r,u,x]};{rcases c with c|c|c;{linarith only[A,D,V,b0,b6,c,c1,c9,f,h,j,q,r,u,v,y]};{linarith only[B,E,K,L,X,a9,c,d7,f,h,j,n,p,q,u,x,y]};{rcases t with t|t;{linarith only[B,K,L,X,a9,c,f,h,j,n,p,q,r,t,u,w]};{rcases M with M|M<;>linarith only[A,B,K,L,M,X,a9,b0,b6,c,f,h,j,n,p,q,r,t,u,v,w]}}};{rcases c with c|c|c<;>linarith only[D,E,F,K,L,V,X,a7,a9,b0,b1,c,c9,f,h,j,n,p,q,r,u,w,x,y]}}}
    ·rcases a8 with a8|a8
     ·linarith only[D,V,a8,b2,c1,f,h,n,v,y]
     ·rcases F with F|F
      ·linarith only[D,E,F,V,r,x,y]
      ·rcases a5 with a5|a5
       ·linarith only[D,F,G,X,a5,b1,b6,f,h,j,p,r,w]
       ·rcases J with J|J
        {rcases I with I|I;{rcases c with c|c|c;{linarith only[A,D,I,W,a5,b2,c,f,q,v,y]};{rcases b3 with b3|b3;{linarith only[A,E,I,J,L,W,X,a5,a8,b3,b4,c,d0,f,h,q,r,v,x]};{rcases a3 with a3|a3|a3|a3|a3<;>linarith only[A,B,D,E,F,G,I,J,L,W,a1,a3,a8,b3,b7,c,c3,f,h,j,n,q,r,v,w,x,y]}};{linarith only[A,B,E,I,J,L,a5,c,d2,f,h,n,q,r,v,w,x]}};{linarith only[A,B,E,G,I,J,N,a0,b6,f,h,j,n,q,r,v,x,y]}}
        {rcases t with t|t;{rcases C with C|C;{linarith only[A,C,D,G,J,N,V,W,f,j,n,q,t,v,w]};{rcases Q with Q|Q;{linarith only[E,F,G,J,L,Q,n,r,w,x,y]};{rcases c with c|c|c;{linarith only[C,c]};{linarith only[A,C,D,G,J,N,Q,a1,a5,a8,c,f,h,q,v,w]};{rcases c2 with c2|c2<;>linarith only[A,G,J,N,a0,a1,a5,c,c2,f,h,j,n,q,r,t,v,w]}}}};{rcases Q with Q|Q;{linarith only[A,E,Q,a5,b4,r,t,w,x,y]};{rcases c6 with c6|c6;{linarith only[D,E,Q,c6,r,y]};{rcases I with I|I;{linarith only[B,I,J,L,a4,a7,a8,b4,c6,f,h,j,n,q,t,v,w,y]};{rcases c4 with c4|c4;{rcases c7 with c7|c7;{linarith only[A,E,I,V,a0,a1,b2,c4,c7,d4,f,j,n,r,t,v,y]};{rcases M with M|M;{rcases c with c|c|c;{linarith only[A,M,W,b1,b2,c,f,j,p,q,t,y]};{linarith only[A,E,G,I,J,N,a1,c,c1,f,h,j,n,q,r,t,v,x]};{rcases c8 with c8|c8<;>linarith only[A,B,D,E,J,M,N,a0,a4,a8,b1,c,c8,f,h,j,n,p,q,r,t,v,w]}};{rcases c with c|c|c<;>linarith only[A,E,G,I,J,M,N,V,W,a1,a4,a8,b2,c,c1,c7,f,h,j,n,q,r,t,v,w,x]}}};{linarith only[I,a9,c4,j]}}}}}}
 ·rcases a2 with a2|a2
  ·linarith only[a2,j]
  {rcases p with p|p;{linarith only[D,G,K,a2,a7,b7,b8,c9,d5,f,h,p,w,y]};{rcases C with C|C;{linarith only[C,D,V,a2,b1,c9,f,h,j,r,v,y]};{rcases b5 with b5|b5;{linarith only[G,K,a2,a7,b5,b8,d3,f,h,p,r,w]};{rcases a6 with a6|a6;{linarith only[a2,a6,j]};{rcases S with S|S|S;{linarith only[B,C,D,K,S,a2,b5,b7,f,h,j,p,w,y]};{rcases b9 with b9|b9;{linarith only[B,D,K,S,W,a0,a6,a7,b0,b8,b9,d1,d6,f,h,n,p,w,y]};{rcases U with U|U;{rcases P with P|P;{rcases u with u|u|u<;>linarith only[B,C,K,L,P,S,U,a2,a9,b9,d0,d1,f,h,j,n,p,r,u,y]};{linarith only[B,C,K,P,U,X,a6,a9,b5,b9,d0,d1,f,h,p,r]}};{linarith only[B,D,K,S,U,a0,a6,a7,b0,b8,f,h,n,p,w,y]}}};{rcases u with u|u|u;{linarith only[B,K,L,N,S,W,a0,a6,a7,b0,b8,f,h,n,p,u,w]};{rcases c with c|c|c;{linarith only[C,c]};{linarith only[B,C,K,N,S,W,a6,a7,a9,c,f,h,n,p,u]};{rcases t with t|t;{linarith only[B,K,L,N,S,a6,b0,b5,c,f,h,j,n,p,r,t,u,w]};{rcases M with M|M;{rcases c5 with c5|c5<;>linarith only[B,E,M,N,S,a0,a4,b1,c,c5,f,h,n,p,t,u,v,w]};{linarith only[B,C,K,M,N,S,a2,b5,c,f,h,j,n,p,t,u,w]}}}};{linarith only[B,K,L,N,S,W,a0,a6,a7,b0,b8,f,h,n,p,u,w,y]}}}}}}}
