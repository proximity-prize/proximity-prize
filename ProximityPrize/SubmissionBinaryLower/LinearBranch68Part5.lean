import ProximityPrize.SubmissionBinaryLower.LinearFacts68

set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 145000000
open ProximityPrize.SubmissionBinaryLower.IntSum67
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxHeartbeats 14000000 in
theorem tree68NqFourthFlat_part27 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (b9:0≤ -xr+yr)
 (b7:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (k4:0≤ rA)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (K1:0≤ -l+o∨0≤ -2+l-o)
 (f7:0≤ d-P∨0≤ -2-d+P)
 (l0:0≤ -k+R-T∨0≤ -2+k-R+T)
 (h0:0≤ -2+xr-uu+rA∨0≤ -xr+uu-rA)
 (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (s1:0≤ k-2*l-2*T-2*rA)
 (U3:0≤ -4-k+4*d-2*o-2*T-2*rA∨0≤ k-4*d+2*o+2*T+2*rA)
 (m7:0≤ yy+g-rC)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug8:0≤ 1+o)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut0:0≤ (0)-(R-T)∨0≤ (R-T)-(8))
 (pluscut4:0≤ (8)-(R-T)∨0≤ (R-T)-(16))
 (pluseq67b22:0≤ 2-(P+d)∨0≤ (P+d)-(4))
 (plusintA2:0≤ 1-a∨0≤ a-2)
 (bad62:38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w<0) : False:=by
 rcases R4 with R4|R4
 ·rcases pluscut0 with pluscut0|pluscut0
  ·rcases c with c|c|c
   ·rcases C with C|C
    ·linarith only[C,L,M,R4,U4,a9,b1,b2,b3,b9,bad62,c,d9,e2,e5,j,n,p,plusaug23,pluscut0,x]
    ·linarith only[A,C,E,G,I,L,M,R4,U4,b2,bad62,c,c6,d9,e5,j,n,p,plusaug23,pluscut0,s1,x]
   ·linarith only[L,M,R4,U4,a1,b2,bad62,c,c1,c6,d9,e5,h,j,p,plusaug23,pluscut0,s1,x]
   ·linarith only[L,M,R4,U4,Xh,b2,bad62,c,c1,c6,d9,e5,h,j,p,pluscut0,s1,x]
  ·rcases v with v|v
   ·rcases d8 with d8|d8
    ·rcases b7 with b7|b7
     ·rcases pluscross67 with pluscross67|pluscross67
      ·rcases c with c|c|c
       ·linarith only[A,D,E,G,I,L,M,U4,W,Xh,a8,b1,b2,b4,b7,b8,b9,bad62,c,c2,d9,j,n,pluscross67,pluscut0,r,v]
       ·linarith only[A,D,E,G,I,M,U4,Xh,a1,a8,b1,b2,b4,b7,b8,b9,bad62,c,c2,d9,j,n,plusaug23,plusaug8,pluscross67,pluscut0,r,v]
       ·linarith only[A,E,G,I,M,R4,U4,b1,b2,b4,b7,b9,bad62,c,d9,e5,e7,j,n,pluscross67,pluscut0,r,score62,v]
      ·rcases c with c|c|c
       ·linarith only[A,D,I,L,R4,U4,V,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,pluscross67,pluscut0,s1,t,v]
       ·linarith only[A,D,I,L,M,R4,U4,Xh,a1,a7,a8,b2,b8,bad62,c,c2,c6,d8,d9,j,pluscross67,pluscut0,r,s1,v]
       ·rcases C with C|C
        ·linarith only[A,C,D,E,G,I,M,R4,U4,a7,a8,b4,b7,b8,bad62,c,c2,d8,d9,e5,j,n,plusaug23,pluscross67,pluscut0,r,score62]
        ·linarith only[A,C,D,E,G,I,M,R4,a7,a8,b4,b7,b8,bad62,c,c2,d8,d9,h3,j,n,plusaug23,pluscross67,pluscut0,r,score62]
     ·rcases pluscross67 with pluscross67|pluscross67
      ·rcases c with c|c|c
       ·linarith only[D,R4,U4,V,W,Xh,a8,a9,b2,b4,b7,b8,bad62,c,d9,j,n,old62,pluscross67,pluscut0,q,v,x]
       ·linarith only[D,F,R4,U4,Xh,a1,a8,b1,b2,b4,b7,b8,b9,bad62,c,c0,d9,e7,j,n,pluscross67,pluscut0,q,r,v]
       ·linarith only[D,R4,U4,Xh,a8,b1,b2,b4,b7,b8,b9,bad62,c,c2,d9,e7,j,k4,n,old62,pluscross67,pluscut0,q,s1,v]
      ·rcases c with c|c|c
       ·linarith only[A,D,I,L,R4,U4,V,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,pluscross67,pluscut0,s1,t,v]
       ·linarith only[A,D,I,L,M,R4,U4,Xh,a1,a7,a8,b2,b8,bad62,c,c2,c6,d8,d9,j,pluscross67,pluscut0,r,s1,v]
       ·rcases C with C|C
        ·linarith only[A,C,D,I,M,R4,U4,a8,b1,b2,b3,b8,b9,bad62,c,c2,d9,e5,e7,j,n,plusaug23,pluscross67,pluscut0,v]
        ·linarith only[A,C,D,E,G,I,M,R4,a7,a8,b4,b7,b8,bad62,c,c2,d8,d9,h3,j,n,plusaug23,pluscross67,pluscut0,r,score62]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases c with c|c|c
      ·linarith only[F,L,W,Xh,a7,a8,a9,b2,b8,bad62,c,d8,d9,e7,j,n,plusaug23,pluscross67,pluscut0,r,v]
      ·linarith only[D,M,U4,W,Xh,a1,a8,a9,b1,b2,b8,b9,bad62,c,c0,d9,j,n,plusaug23,pluscross67,pluscut0,q,r,v]
      ·linarith only[F,L,M,R4,U4,a8,a9,b1,b2,b8,b9,bad62,c,d9,e7,j,n,plusaug23,pluscross67,pluscut0,r,v]
     ·rcases c with c|c|c
      ·linarith only[A,D,I,L,M,R4,V,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,pluscross67,pluscut0,s1]
      ·linarith only[A,D,I,L,M,R4,Xh,a1,a7,a8,b2,b8,bad62,c,c2,c6,d8,d9,j,pluscross67,pluscut0,r,s1]
      ·rcases C with C|C
       ·linarith only[A,C,D,I,M,R4,U4,a8,b1,b2,b3,b8,b9,bad62,c,c2,d9,e5,e7,j,n,plusaug23,pluscross67,pluscut0,v]
       ·linarith only[A,C,D,E,G,I,M,R4,a7,a8,b8,bad62,c,c2,d8,d9,e7,j,n,plusaug23,pluscross67,pluscut0,r]
   ·rcases c with c|c|c
    ·linarith only[A,E,G,I,L,R4,U,U4,Xh,b2,bad62,c,d9,e5,j,n,p,plusaug23,pluscut0,r,v,x]
    ·linarith only[A,D,E,G,I,U,U4,Xh,a1,bad62,c,c1,c2,d9,e5,h,j,n,p,plusaug23,plusaug8,pluscut0,r,v,x]
    ·rcases pluscross67 with pluscross67|pluscross67
     ·linarith only[A,D,E,I,L,R4,U4,a8,a9,b1,b2,b8,b9,bad62,c,d9,e5,e7,j,m7,n,plusaug23,pluscross67,pluscut0,v,x]
     ·linarith only[A,D,E,G,I,R4,U,U4,Xh,a8,b2,b8,bad62,c,c2,d9,e5,e7,j,n,plusaug23,pluscross67,pluscut0,v,x]
 ·rcases l8 with l8|l8
  ·rcases c with c|c|c
   ·linarith only[A,D,I,M,R4,U4,a8,b2,b8,bad62,c,c0,d2,d3,d9,e5,j,l8,p,plusaug23,s1,x]
   ·linarith only[A,D,I,M,R4,U4,a1,a8,b2,b8,bad62,c,c0,c1,d2,d3,d9,e5,j,l8,p,plusaug23,s1]
   ·linarith only[A,D,I,M,R4,U4,a8,b2,b8,bad62,c,c1,c2,d2,d3,d9,e5,j,l8,p,plusaug23,s1]
  ·rcases l0 with l0|l0
   ·rcases pluscut0 with pluscut0|pluscut0
    ·rcases c with c|c|c
     ·rcases d8 with d8|d8
      ·rcases f7 with f7|f7
       ·rcases h0 with h0|h0
        ·linarith only[L,M,a7,a9,b3,b9,bad62,c,d2,d9,e2,h,h0,l8,n,p,pluscut0,q,score62,x]
        ·rcases C with C|C
         ·linarith only[C,L,a7,a9,b3,bad62,c,c6,d8,d9,e2,h,h0,n,old62,p,pluscut0,score62,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[C,E,G,L,a7,b4,bad62,c,c4,c6,d8,d9,e2,f7,h,h0,p,plusaug24,pluscut0,s1,x]
          ·linarith only[D,U4,a7,a9,b2,bad62,c,c2,c3,c4,c6,d8,d9,e2,e5,l8,p,plusaug23,plusaug24,pluscut0,q,s1,x]
       ·linarith only[A,D,I,L,M,U4,a7,a9,b2,bad62,c,c2,c3,c4,c6,d8,d9,e2,e5,f7,l0,plusaug23,pluscut0,s1]
      ·rcases plusaug24 with plusaug24|plusaug24
       ·linarith only[L,a7,b2,bad62,c,c6,d8,d9,e2,h,l8,p,plusaug24,pluscut0,q,s1,x]
       ·linarith only[a7,b2,bad62,c,c3,c6,d8,d9,k4,l8,plusaug23,plusaug24,pluscut0,q,s1,score62,x]
     ·linarith only[L,a1,bad62,c,c6,d9,e2,h,j,l8,old62,p,pluscut0,q,s1,score62,x]
     ·linarith only[L,a5,bad62,c,c6,d9,e2,h,j,l8,old62,p,pluscut0,q,s1,score62,x]
    ·rcases v with v|v
     ·rcases d8 with d8|d8
      ·rcases c with c|c|c
       ·linarith only[D,L,R4,W,Xh,a7,a8,b2,b8,bad62,c,c2,c3,c6,d8,d9,p,pluscut0,q,r,s1,t,v]
       ·linarith only[D,L,M,R4,W,Xh,a1,a7,a8,b8,bad62,c,c2,c6,d8,d9,h3,j,p,pluscut0,q,r,s1,v]
       ·rcases pluscross67 with pluscross67|pluscross67
        ·linarith only[D,M,U4,W,a8,a9,b1,b2,b8,b9,bad62,c,c2,d9,j,n,p,plusaug23,pluscross67,pluscut0,q,r,v]
        ·rcases C with C|C
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[C,D,L,M,U4,W,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,p,plusaug23,plusaug41,pluscross67,pluscut0,r,v]
          ·linarith only[C,D,L,M,W,a7,a8,b3,b8,bad62,c,c2,d8,d9,h3,j,n,p,plusaug41,pluscross67,pluscut0,r,score62,v]
          ·linarith only[C,D,L,M,U4,W,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,j,n,plusaug23,plusaug41,pluscross67,pluscut0,r,v]
         ·linarith only[A,C,D,E,G,I,L,M,U4,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,plusaug23,pluscross67,pluscut0,r,v]
      ·rcases c with c|c|c
       ·linarith only[D,L,M,R4,a7,a8,b2,b8,bad62,c,c2,c6,d4,d8,d9,p,plusaug23,pluscut0,q,r,s1]
       ·linarith only[D,L,M,R4,Xh,a1,a7,a8,b8,bad62,c,c2,c6,d8,d9,h3,j,p,pluscut0,q,r,s1]
       ·rcases pluseq67b22 with pluseq67b22|pluseq67b22
        ·rcases C with C|C
         ·rcases pluscross67 with pluscross67|pluscross67
          ·linarith only[D,M,U4,W,a8,a9,b1,b2,b8,b9,bad62,c,c2,d9,j,n,plusaug23,pluscross67,pluscut0,pluseq67b22,q,r,v]
          ·linarith only[A,C,D,I,L,M,R4,U4,a7,a8,b3,b8,bad62,c,c2,d8,d9,h3,n,plusaug23,pluscross67,pluscut0,pluseq67b22,r,v]
         ·linarith only[C,D,E,G,L,M,R4,U4,a7,a8,b8,bad62,c,c2,d8,e5,h3,j,n,p,plusaug23,pluscut0,q,r]
        ·rcases C with C|C
         ·rcases h0 with h0|h0
          ·rcases b7 with b7|b7
           ·linarith only[A,D,E,G,I,M,U4,a8,b7,b8,b9,bad62,c,c2,d2,d9,e5,h0,h3,j,l0,n,p,plusaug23,pluscut0,pluseq67b22,r]
           ·linarith only[b7,b9,d2,h0]
          ·rcases pluscut4 with pluscut4|pluscut4
           ·rcases plusaug24 with plusaug24|plusaug24
            ·linarith only[C,D,L,M,a8,b1,b3,b8,bad62,c,c2,c6,d8,d9,h0,h3,j,n,p,plusaug24,pluscut4,pluseq67b22,q,r]
            ·linarith only[C,D,M,a8,b1,b3,b8,bad62,c,c2,c6,d8,d9,h0,h3,j,n,p,plusaug23,plusaug24,pluscut4,pluseq67b22,q,r]
           ·rcases pluscross67 with pluscross67|pluscross67
            ·linarith only[F,W,a8,b1,b2,b4,b8,b9,bad62,c,c0,c6,d8,d9,e7,h0,j,n,plusaug20,plusaug23,pluscross67,pluscut4,r,v]
            ·linarith only[C,D,L,M,U4,a8,b1,b3,b8,bad62,c,c2,c6,d8,d9,h0,h3,j,n,p,plusaug23,pluscross67,pluscut4,r,v]
         ·linarith only[A,C,D,E,G,I,M,U4,a8,b8,bad62,c,c2,d9,e5,h3,j,l0,n,p,plusaug23,pluscut0,pluseq67b22,r]
     ·rcases b7 with b7|b7
      ·rcases d8 with d8|d8
       ·rcases C with C|C<;>linarith only[A,C,D,E,G,I,U4,a7,a8,b2,b4,b7,b8,c2,c3,d8,e5,l0,p,pluscut0,r]
       ·rcases c with c|c|c
        ·linarith only[D,E,G,L,R4,U,Xh,a7,a8,b2,b8,bad62,c,c2,c3,d8,d9,n,p,plusaug23,pluscut0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,Xh,a1,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,plusaug23,pluscut0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,V,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,pluscut0,q,r,score62,v]
      ·rcases d8 with d8|d8
       ·rcases c with c|c|c
        ·rcases K1 with K1|K1
         ·rcases f7 with f7|f7
          ·rcases C with C|C
           ·linarith only[C,E,G,L,U,a7,b3,bad62,c,d8,d9,e2,f7,h,m7,n,p,pluscut0,r,score62,v,x]
           ·linarith only[A,C,D,E,G,I,L,R4,U,a7,a8,b4,b7,b8,bad62,c,c2,c3,d8,d9,n,p,plusaug23,pluscut0,q,r,v]
          ·linarith only[A,D,E,G,I,K1,U,U4,V,Xh,a7,b2,bad62,c,c2,d8,d9,e2,e5,f7,k4,m7,n,pluscut0,s1,score62,v]
         ·linarith only[A,D,E,G,I,K1,R4,U,V,Xh,bad62,c,c2,d9,j,k4,n,p,pluscut0,r,s1,t,v,x]
        ·linarith only[A,D,E,G,I,R4,U,Xh,a1,a8,b8,bad62,c,c2,d9,h3,j,n,p,plusaug23,pluscut0,q,r,v,x]
        ·rcases pluscross67 with pluscross67|pluscross67
         ·rcases f7 with f7|f7
          ·linarith only[E,a5,a7,b4,b7,bad62,c,d8,d9,f7,j,k4,m7,n,old62,p,pluscross67,pluscut0,s1,score62,v,x]
          ·linarith only[A,D,E,I,U4,a8,b1,b2,b8,b9,bad62,c,c2,d9,e5,f7,j,k4,m7,n,p,pluscross67,pluscut0,r,s1,score62,v]
         ·rcases plusintA2 with plusintA2|plusintA2
          ·rcases f7 with f7|f7
           ·rcases U3 with U3|U3
            ·linarith only[D,E,G,U,U3,U4,a8,b8,bad62,c,c2,d9,e5,f7,h3,j,k4,n,old62,p,pluscross67,pluscut0,r,score62,v]
            ·rcases C with C|C
             ·rcases h0 with h0|h0
              ·linarith only[b7,b9,d2,h0]
              ·rcases plusaug24 with plusaug24|plusaug24
               ·linarith only[C,E,G,L,U,U3,a5,a7,b3,bad62,c,d8,d9,f7,h0,j,m7,n,plusaug24,pluscut0,score62,v,x]
               ·linarith only[C,D,E,U3,U4,a5,a7,a8,b3,b8,bad62,c,c2,c3,d8,d9,e5,f7,h0,m7,n,plusaug23,plusaug24,pluscut0,v,x]
             ·linarith only[A,C,D,E,G,I,L,U,U3,a7,a8,b4,b7,b8,bad62,c,c2,d2,d4,d8,f7,h3,n,plusaug23,pluscross67,pluscut0,plusintA2,v]
           ·linarith only[A,D,E,G,I,R4,U,U4,a8,b2,b8,bad62,c,c2,d9,e5,f7,j,n,old62,p,pluscut0,r,score62,v]
          ·linarith only[A,D,E,G,I,L,U,U4,a8,b8,bad62,c,c2,e5,h3,j,n,old62,p,pluscross67,pluscut0,plusintA2,q,score62,v]
       ·rcases c with c|c|c
        ·linarith only[D,E,G,L,R4,U,Xh,a7,a8,b2,b8,bad62,c,c2,c3,d8,d9,n,p,plusaug23,pluscut0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,Xh,a1,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,plusaug23,pluscut0,q,r,v]
        ·linarith only[D,E,G,L,R4,U,V,a7,a8,b8,bad62,c,c2,d8,d9,h3,j,n,p,pluscut0,q,r,score62,v]
   ·rcases pluscut0 with pluscut0|pluscut0
    ·rcases c with c|c|c
     ·rcases d8 with d8|d8
      ·rcases v with v|v
       ·linarith only[L,M,U4,a5,a7,b2,bad62,c,c6,d8,d9,j,l0,l8,p,plusaug23,q,s1,v,x]
       ·linarith only[A,E,I,L,M,a7,a9,b2,bad62,c,c3,c4,c6,d8,d9,e2,l0,m7,p,plusaug23,s1,v,x]
      ·linarith only[L,M,a7,b2,bad62,c,c6,d8,d9,j,l0,l8,p,plusaug23,q,s1,x]
     ·linarith only[A,D,I,L,R4,Xh,a1,bad62,c,c0,c1,c6,d9,j,l0,l8,p,pluscut0,q,s1,t]
     ·linarith only[A,D,I,L,Xh,a5,bad62,c,c0,c6,d9,j,l0,l8,p,pluscut0,q,s1,t,x]
    ·rcases v with v|v
     ·rcases d8 with d8|d8
      ·rcases c with c|c|c
       ·linarith only[D,L,M,R4,W,a7,bad62,c,c2,c6,d8,d9,h3,j,l0,p,plusaug23,pluscut0,q,s1,t,v]
       ·linarith only[D,L,M,R4,Xh,a1,bad62,c,c0,c6,d9,h3,j,l0,p,pluscut0,q,r,s1,t]
       ·rcases C with C|C
        ·linarith only[A,C,D,I,L,M,R4,U4,a8,b1,b3,b8,b9,bad62,c,c0,e5,h3,j,l0,n,p,plusaug23,pluscut0,q]
        ·linarith only[A,C,D,E,G,I,L,M,R4,U4,a8,b8,bad62,c,c0,e5,h3,j,l0,n,p,plusaug23,pluscut0,q]
      ·rcases c with c|c|c
       ·linarith only[D,L,M,R4,a7,bad62,c,c2,c6,d8,d9,h3,j,l0,p,plusaug23,pluscut0,q,s1,t]
       ·linarith only[D,L,M,R4,Xh,a1,bad62,c,c0,c6,d9,h3,j,l0,p,pluscut0,q,r,s1,t]
       ·rcases C with C|C
        ·linarith only[A,C,D,I,L,M,R4,U4,a8,b1,b3,b8,b9,bad62,c,c0,e5,h3,j,l0,n,p,plusaug23,pluscut0,q]
        ·linarith only[A,C,D,E,G,I,L,M,R4,U4,a8,b8,bad62,c,c0,e5,h3,j,l0,n,p,plusaug23,pluscut0,q]
     ·rcases c with c|c|c
      ·linarith only[A,D,E,G,I,L,R4,U,a8,b8,bad62,c,c2,d9,j,l0,n,p,plusaug23,pluscut0,q,t,v,x]
      ·linarith only[A,D,E,G,I,L,R4,U,Xh,a1,a8,b8,bad62,c,c0,c2,h3,j,l0,n,p,plusaug23,pluscut0,r,v]
      ·linarith only[A,D,E,G,I,L,R4,U,a8,b8,bad62,c,c0,c2,h3,j,l0,n,old62,p,pluscut0,q,score62,v]
set_option maxHeartbeats 14000000 in
theorem tree68NqFourthRoot_part2 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rB Pay rem67:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (G8:0≤ -2-k+xr+rB)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (t1:0≤ -2-R+T+2*g∨0≤ R-T-2*g)
 (K9:0≤ -1-R-g₁∨0≤ R+g₁)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (R9:0≤ -k-2*z+6*rB∨0≤ -4+k+2*z-6*rB)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut0:0≤ (0)-(R-T-rem67)∨0≤ (R-T-rem67)-(8))
 (pluscut3:0≤ (-4)-(5*R-1*T)∨0≤ (5*R-1*T)-(0))
 (pluscut4:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut5:0≤ (R-T-rem67)-(0))
 (pluscut7:0≤ (0)-(5*R-1*T)∨0≤ (5*R-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrlo:0≤ rem67)
 (bad62:7*k-4*l-6*s+2*a-1*d+4*o-2*z+33*i-9*b+7*P-6*R+9*H+2*T+7*w+1*Pay<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 25 (.branch 23 (.branch 22 (.leaf zz) (.leaf y)) (.branch 24 (.leaf g₁) (.leaf zd))) (.branch 27 (.branch 26 (.leaf P) (.leaf rB)) (.branch 28 (.leaf Pay) (.leaf rem67))))))
  (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_25 row68_7)) (.branch 6 (.branch 5 row68_9 row68_32) (.branch 7 row68_8 row68_4))) (.branch 12 (.branch 10 (.branch 9 row68_18 row68_5) (.branch 11 row68_17 row68_13)) (.branch 14 (.branch 13 row68_10 row68_94) (.branch 15 row68_2 (.branch 16 row68_3 row68_30))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 row68_34 row68_38) (.branch 20 row68_0 row68_48)) (.branch 23 (.branch 22 row68_49 row68_1) (.branch 24 row68_20 (.branch 25 row68_39 row68_15)))) (.branch 30 (.branch 28 (.branch 27 row68_19 row68_42) (.branch 29 row68_100 row68_71)) (.branch 32 (.branch 31 row68_14 row68_24) (.branch 33 row68_23 (.branch 34 row68_22 row68_28)))))) (.branch 53 (.branch 44 (.branch 39 (.branch 37 (.branch 36 row68_121 row68_43) (.branch 38 row68_64 row68_44)) (.branch 41 (.branch 40 row68_41 row68_274) (.branch 42 row68_595 (.branch 43 row68_122 row68_275)))) (.branch 48 (.branch 46 (.branch 45 row68_337 row68_173) (.branch 47 row68_338 row68_196)) (.branch 50 (.branch 49 row68_138 row68_376) (.branch 51 row68_96 (.branch 52 row68_97 row68_54))))) (.branch 62 (.branch 57 (.branch 55 (.branch 54 row68_12 row68_16) (.branch 56 row68_31 row68_53)) (.branch 59 (.branch 58 row68_61 row68_102) (.branch 60 row68_92 (.branch 61 row68_766 row68_255)))) (.branch 66 (.branch 64 (.branch 63 row68_83 row68_256) (.branch 65 row68_204 row68_62)) (.branch 68 (.branch 67 row68_57 row68_203) (.branch 69 row68_236 (.branch 70 row68_238 row68_276)))))))
  (.step 48 (.step 56 (.sum 9 8 27117349066905363575470040711280) (.step 56 (.sum 3 3 10576283370) (.step 42 (.sum 6605 21 117882613576026253800153466685432275437794717227647015068967125919005876002016752086314107619929123927693280070116860512036994943394596728425194) (.step 64 (.step 61 (.step 59 (.step 27 (.sum 75 20 5957834262720131459689089994539340393596876809427647845281584019291195767502928082792416914762474) (.step 27 (.sum 83 20 22225755844888440160289490972883754144223570141427668989652808179105398779318806205828762524351210) (.step 62 (.sum 29 20 66382945175356114587574724027954418701255192608303520218071779491855167426727799449977578) (.step 24 (.sum 10 20 29316918888450148366753541008983441376581153010897233042340694797378461805590214) (.step 60 (.step 46 (.step 55 (.step 44 (.sum 4155 21 1666804757463580135718943378067383985405779971896616926277943862493115478707845783109833855678259558032090205780038475890904671478998271730) (.step 52 (.sum 4017 23 9890966701568150435815498780988649431190237445594131098950343398089349692825113604706703423432636783914185462965220039933007159025493940617806018277060) (.step 52 (.sum 6 7 93067308780135179480695932) (.step 52 (.sum 2249 23 27624902601051608664467337827047481940124770484311603376005161977716072837210417774750351180046818180998255972918064794817974639912856057066735300) (.sum 433 19 23670570268108341199416308061873518093326360081595784829115663197121695831972666856605316439497099985605362))))) (.step 66 (.sum 37 20 9731172648171353160416735309285271890896912969379088569019407584747705228867996205504822002) (.step 44 (.sum 117 21 5205060092165710711299902528605483120868185694806758754223101274122808004520382273779098357968129432212204) (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 73 18 3498748996918444742451920236311730541403695422510344145851151628510072726956168541729522) (.step 58 (.sum 6 7 93067308780061438759371900) (.step 52 (.sum 265 23 7360012408458937573623038582813694085821825565805878001400161820735663861452079332571900505877924007330186116669220967562948) (.step 52 (.sum 6 7 93067308780135179480695932) (.step 52 (.sum 151 22 580618792965232972954190551158560801288903340545149617459407685090029332140190933847843932825600909172758575414002) (.sum 2 4 14867904021620)))))))))) (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 1513 22 7805272349822629150983904947193275649925169883462211157232342243617096285754182610540384112236799458012149588866139629029607346322682640) (.step 58 (.sum 6 7 93067308780061438759371900) (.sum 5761 24 423306922466444422025428009689328441398432837478864806080487545439545212076447116387722823726272417696237979198023524632856692191266665010000121652062720864772880))))) (.step 52 (.sum 569 23 1645476509540831642386337403811733683396595422593067817819499178377032769458201671257550148339513178150125418301387410716765181696784) (.step 52 (.sum 6 7 93067308780135179480695932) (.step 52 (.sum 1169 24 21590574216504836094991171729204415780397724487033696157132257274566883319855162604042563303262431301748711172944034335421178042103039278957103888) (.step 58 (.sum 2 2 3761268) (.step 58 (.step 47 (.sum 1083 20 3206990859985714448494678248583008871247815884582100893771523907782682238910877425344047507609834804585351953278460248812) (.sum 1044 24 1144901572211473772435443095120833143451867853411009264350614659531196956561590324352397048663161046234677736823243293553901513442430759876985616)) (.step 58 (.sum 6 7 93067308780061438759371900) (.sum 2 4 14867904021620)))))))))))) (.step 27 (.sum 145 20 4250263614278740290933556377907311888565359770246179585604876968216101453252537907851119889818568340202) (.step 27 (.sum 13 22 2798058386441874201406799196336421456996618501993373063637395864497294913009259468587418346) (.step 29 (.sum 125 21 43847346730922599784657932352250658294124763276725389259580458889931519442134672835687787272386740844821226) (.step 36 (.step 60 (.sum 143 24 4407467817026194857285082746760073441771427308008787560811271275044771805823068827506165551231648700043005939075619927134024) (.step 46 (.sum 25 8 30184858123537750315122783835192044) (.step 58 (.sum 2 2 3761268) (.step 58 (.step 24 (.sum 268 27 50644351075443488747215759244589162171904943339316152814834914557082048223518857188857240962683626886896243317213512248774515649980983712493789968) (.sum 81 25 422718191512723342669676924116509244103966027424853688347171831352125710348675823159612036834465955007387811147872457929488)) (.step 58 (.sum 25 11 1580559723702790331521345995967152616339035192044) (.step 24 (.sum 172 27 270440004766389019659402822285748758282043913457232111214889304215801074097442762244542428074190202157992541250911316871885502756864795312912) (.step 52 (.sum 257 24 3635603260887071807956706013676074116650380068595276056309214496422345358328730263197124664614180617772136475654403787511256386282) (.step 52 (.sum 6 8 571805545145150542883913959242) (.step 52 (.sum 339 23 11131499302656732864686215197241142168476701464374672333385918638341053413196976933787930499901398566241058066304762395911897842) (.sum 2 4 14867904021620)))))))))) (.sum 98 24 551997817536662751112011889479706905993002940887039586762255865054019844807203568687066119076447315317736066101717191402)))))) (.step 62 (.sum 97 18 774017878605283073151421376060795527283985211804455109429517202173824922094034147311225578) (.step 24 (.sum 9 11 21579387830424635273959191472461520310449276) (.step 29 (.step 66 (.sum 369 23 189406055077402482818462955207136004502844567869421842422704647251626530931135055572743634785105126673259675157464632659406199538) (.step 58 (.sum 2 2 3761268) (.step 58 (.step 27 (.sum 25 18 3411450172679957811935522557056668785848556069493306119282717834657261438881478) (.step 27 (.sum 2329 25 2516534629462751045101152286095046380080641658671095351270141699859702635461174631095253597847611631341746392336766008481548213309627603440866567163690685969168) (.sum 1169 25 89641914685195559779060688689436133740597707871670567843760983443408021497667207389212336231004228310173034196127205239930935914119198912027667323810576))) (.step 58 (.sum 6 7 93067308780061438784545920) (.sum 841 23 6424928440567892388712367648841837098436877545815102642650003008027376882173109860271556999107694301221366281041765924289999428180300582))))) (.step 59 (.step 66 (.sum 329 22 5591512961757185358916094512668578740117828797179555742685941314119508714304002419410309932744395205567190895414867909362) (.step 58 (.sum 2 2 3761268) (.step 58 (.step 27 (.sum 25 18 3411450172679957811935522557056668785848556069493306119282717834657261438881478) (.step 27 (.sum 2329 24 92863644848230814242556235965319815855314897021614905640269541627667140718801242395400687434802044348662570203026363302873345290541823495474382737650448) (.sum 1049 24 640775230850071141499239893756210832783083139334232271318768801899942908646771412441122275836657612759857760546203058854918891377872898938598160))) (.step 58 (.sum 6 7 93067308780061438784545920) (.sum 841 22 25249333474180783191343742800408887608985497297651283213893894568201912285381308422162521060797232121850157106609044023728931080998))))) (.step 47 (.sum 49 17 7803067044268380010188703872233676704462061306380004524058213276670648536466156) (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 145 22 217425979977667683049991796599866602492925188400132928218433643944193998556860632710935255458922183729904023950066) (.step 58 (.sum 6 7 93067308780061438784545920) (.sum 17 16 23932601389206903962093649401203054305704376625728910133439736343676)))))))))) (.sum 21 9 504178756932377634167628384768239473388))))) (.step 61 (.step 42 (.step 65 (.sum 2 2 3761282) (.step 65 (.sum 37 17 383311596002700322041057786411927222914017116301697720307746476192928500034282) (.step 65 (.sum 943 22 64222826971148056146169898519228198654670258056684846449420796005287005916474605582379023097217671122044277905102566936344612872938) (.step 65 (.sum 3 8 4596809627809431587949780810) (.step 65 (.sum 7 6 117855469893524508125932) (.step 65 (.sum 3 3 16561601666) (.sum 5 4 153862139424586))))))) (.step 28 (.step 55 (.step 56 (.sum 9 8 27117349066905363575470040711280) (.step 56 (.sum 57 22 109783005784226306645148439641609356931862030924423733799681250295490286596060574201422795498035456129778) (.sum 54985 21 2928702757535939606231381605361221488948157618787019745552213082676273777923909488661777148108274256205181905367492889811650249497535731833093655081960175348193010))) (.step 45 (.step 27 (.sum 125 21 6793989976911746347367233135901262093459914463444570123351846757897953877688790303488239269595251177782032) (.step 27 (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 155 22 581631410180723482629042539322303977572942313486960485722885216747317635173320046250601569010839272700173137144592) (.step 58 (.sum 46 19 47724647714522215064301183552775668731244830095165668813430847105561447001676283937435370) (.sum 189 23 14334942563355703398465487726398065096500905295628948940554738888634610067578955822616117749507070090761193907674520181520)))) (.step 62 (.sum 27 22 20751514642050253888749410776940986800355909904839064705528320806856805887067650450117427175762704) (.step 24 (.sum 233 23 2515829593629343549461810743180644685281869853871950995962313599993716686948621388709404094196604450223235806127221858147088) (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 73 21 51355572736863157795707900382610362240927579327890458413582703323269227881516926385707113529503277840) (.step 58 (.sum 6 7 93067308780061438759371900) (.step 56 (.sum 2 3 7258469488) (.step 56 (.sum 1017 25 199806318512969912794198100401025241086165528473760425024518231961553581075851562789696109949536359899051696181630346678791087390120248794402609748752) (.sum 840 24 3706093719552772933579210728712498733702699742774450469392915467632286181602620550044627147343691172026157511194283497480439765470540316840720)))))))))) (.step 43 (.step 36 (.sum 136 24 1118761065320547862425368820340940506275863708180975794006626936699068712203918587879068056586753653868718076190114157312086) (.sum 37 25 1154184219498785728675755839241223955135070462541821048557194712671678165853364769111958294196572295004996951795798)) (.step 24 (.step 62 (.sum 37 21 561899908773185445469780509998230291302483717808754936148757638275775707424086682492622303525610) (.sum 5 13 919864975221911548430877802717877480936293644374)) (.step 62 (.sum 37 21 561899908773185445469780509998230291302483717808754936148757638275775707424086682492622303525610) (.step 66 (.sum 17 15 1607709443026815863601732254387681619604269120061094405947715670) (.step 56 (.sum 2 3 7258469488) (.step 56 (.sum 53 26 111868691016639210061171469828276057676260724731693433794260918509667883297928791506434513079240139111171818229592941624080) (.step 27 (.sum 25 18 3411450172679957811935522557056668785848556069493306119282717834657261438881478) (.step 27 (.sum 81 25 100390747273510169537801735884226191434628224940525964897037275062892789099050136075257641413974392414961909816929269631724) (.sum 117 24 13548127132312594385645983110358497677310736064065799290944823160773986709033512822637637703068321496052531252085279716112))))))))))) (.step 45 (.step 27 (.sum 3021 21 6838525838142331418762326377284614639411519384956434113334128698838993209606344940633735664685929202638061433998947633217781121682682610) (.step 27 (.step 62 (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 73 22 28829797719470871003732919988750759183217838682419208298978959279886137742675424017276809005756451546471154) (.step 58 (.sum 38 19 803950391133879017105783168422872116472235929640394592578309279243192680540989636485866) (.sum 181 23 1987685797439436758308298702856404615474458014063323744353633023286231195577898656759746801342165582545583584190846780146)))) (.sum 145 22 184304794896111848234098384569170329675886815893474502572426047881001403487998835913167859458943723287350173709042)) (.step 24 (.step 55 (.sum 2413 22 162556159923825814001317481445296510270194815504493900033950106456440559174802951094841430974192596551015125275604430792252344502513956925170) (.step 62 (.sum 19 21 661212003673970760440336536033210023793207619113992130330143547125073651695886692095941362) (.sum 139 22 38525448153753318881325181652059776431306433466306485113460647887622965925644731789361590310420214293436590476018))) (.step 62 (.step 55 (.sum 145 21 1019078428475577352681763070997230627590051943502859786576872642265728774921484518928157921396071615733373682) (.sum 19 21 661212003673970760440336536033210023793207619113992130330143547125073651695886692095941362)) (.step 56 (.sum 9 8 27117349066905363575470040711280) (.step 56 (.sum 65 14 9115775499049029922982208177880350160640117123717032174367914463980) (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 1089 21 3591763460680646571412503740667955832081093793118188057594456880598180869843845928174846510328353045862180279912840299734940402) (.step 58 (.sum 6 7 93067308780061438759371900) (.sum 653 21 128414025223536508977064886115464697861519515157317497516237839649639311721284296405557610907905658509472104507164719850226)))))))))) (.step 43 (.step 27 (.sum 3021 21 6838525838142331418762326377284614639411519384956434113334128698838993209606344940633735664685929202638061433998947633217781121682682610) (.step 27 (.step 62 (.sum 39 24 268925683785154507507832428038924538584082151205173280045455921607121028406817277410782407908906095802836765426) (.sum 145 22 184304794896111848234098384569170329675886815893474502572426047881001403487998835913167859458943723287350173709042)) (.step 62 (.sum 19 23 391513760016922909767797398584918996184572674122448203764681866952064988553550232934556186833378034) (.step 24 (.sum 139 22 38525448153753318881325181652059776431306433466306485113460647887622965925644731789361590310420214293436590476018) (.step 36 (.sum 73 26 4945810507429388587580990356489068870833798024404072210845377016415269723855171358286626718209199202299068218333192848202379350) (.sum 73 27 369709227069453513361691670657877013140601802574264345794700609920087715527072683175603686021952555517303347870314913256153506695916)))))) (.step 62 (.sum 37 22 6805778298944220050419414204827981867896094733363800802612819208242253871547696493094523537175214826) (.step 24 (.sum 5 13 919864975221911548430877802717877480936293644374) (.step 56 (.sum 2 6 63513189954873382000) (.step 56 (.sum 65 14 9115775499049029922982208177880350160640117123717032174367914463980) (.step 44 (.sum 393 26 5463025724000962972129839310965884631941307938100654332152459069019961485362280588257749353680266768516240913264635967126750844704183128142486288) (.step 36 (.step 29 (.sum 2913 25 734294665758061103702239199951215125217465991743753033520944067814138520002814116529499036956969159577042322984919959159018112751066899196868287829710560977591056) (.step 60 (.sum 1257 26 153779865612303085769680733059077551832430861062139974563327530733855762564041991914054871353630912911405382760719860143204764849239045702567507962458875851558) (.sum 1297 27 925490713537004714787057127652489990474125175065032455353016025919693237996639039170772096462152779364957149904936513967996606757321640282020514181633195558497819408))) (.sum 709 26 57693121434018935789014765450578773205691480194661137827341034652475830607385398198308787742205108954150063969869249686774555645970091755201160196315222))))))))))) (.step 62 (.step 55 (.sum 37 19 391431344948912238956676616574522157911275796891600157458966141294367565534193813549802) (.step 36 (.sum 17 13 3228073903541293456812247786504605959054990976941589628) (.sum 17 15 978230368636878844418655980289141338583945240823419940677645436))) (.step 56 (.sum 9 8 27117349066905363575470040711280) (.step 56 (.sum 9 10 2341571848798173404643134388147633357548) (.step 24 (.sum 9 11 21579387830424635273959191472461520310449276) (.step 27 (.sum 25 18 3411450172679957811935522557056668785848556069493306119282717834657261438881478) (.step 27 (.sum 41 20 118407848894287763368815867650353348805080864640166702262017642517796928401990101136194480876) (.step 58 (.sum 2 2 3761268) (.step 58 (.sum 73 20 13322479035570630924294825439174621990597802292050481387293321111786360650062391123550091647206130) (.step 58 (.sum 17 12 168096587607707147043844579899684394301117352182508) (.sum 63 22 894900214832267486356307755432873804396896045541934657968969608497564307198937469893712877144137285565170))))))))))))
  ⟨⟨⟨⟨⟨⟨L,F⟩,⟨c2,j⟩⟩,⟨⟨c3,d4⟩,⟨b2,d9⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,Q⟩,⟨p,⟨e7,I⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,a1⟩,⟨G,q⟩⟩,⟨⟨x,r⟩,⟨b8,⟨a8,t⟩⟩⟩⟩,⟨⟨⟨c1,c⟩,⟨c0,D⟩⟩,⟨⟨a7,c4⟩,⟨n,⟨b3,E⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨d8,C⟩,⟨M,Xh⟩⟩,⟨⟨W,v⟩,⟨G8,⟨d7,t1⟩⟩⟩⟩,⟨⟨⟨K9,m4⟩,⟨R9,p0⟩⟩,⟨⟨R4,U4⟩,⟨old62,⟨score62,plusadv12⟩⟩⟩⟩⟩,⟨⟨⟨⟨plusaug20,plusaug23⟩,⟨plusaug24,plusaug41⟩⟩,⟨⟨plusaug8,plusboost63⟩,⟨pluscross67,⟨pluscut0,pluscut3⟩⟩⟩⟩,⟨⟨⟨pluscut4,pluscut5⟩,⟨pluscut7,plusone62⟩⟩,⟨⟨pluspolar62,plusrcap⟩,⟨plusrhi,⟨plusrlo,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree67NqCross_part36 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ P rA rB rC:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (f5:0≤ -d∨0≤ -1+d)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (m7:0≤ yy+g-rC)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (Q9:0≤ k-2*d+2*z-2*P-2*rB)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug70:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusord66:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 2*o+y-a-1∨0≤ a-2*o-y-1∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:5*k-3*l-6*s+4*a+3*o-4*z+20*i-1*b+6*P-4*R+2*H+4*w<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf P) (.leaf rA)) (.branch 27 (.leaf rB) (.leaf rC))))))
  (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_27) (.branch 3 row68_11 row68_25)) (.branch 6 (.branch 5 row68_7 row68_9) (.branch 7 row68_32 (.branch 8 row68_8 row68_4)))) (.branch 13 (.branch 11 (.branch 10 row68_18 row68_5) (.branch 12 row68_17 row68_13)) (.branch 15 (.branch 14 row68_10 row68_2) (.branch 16 row68_3 (.branch 17 row68_30 row68_21))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 row68_34 row68_0) (.branch 21 row68_87 row68_98)) (.branch 24 (.branch 23 row68_1 row68_20) (.branch 25 row68_39 (.branch 26 row68_15 row68_19)))) (.branch 31 (.branch 29 (.branch 28 row68_174 row68_120) (.branch 30 row68_71 row68_29)) (.branch 33 (.branch 32 row68_14 row68_23) (.branch 34 row68_22 (.branch 35 row68_40 row68_28)))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 row68_106 row68_43) (.branch 39 row68_64 row68_82)) (.branch 42 (.branch 41 row68_73 row68_295) (.branch 43 row68_68 (.branch 44 row68_41 row68_51)))) (.branch 49 (.branch 47 (.branch 46 row68_360 row68_199) (.branch 48 row68_55 row68_559)) (.branch 51 (.branch 50 row68_52 row68_479) (.branch 52 row68_173 (.branch 53 row68_197 row68_159))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 row68_296 row68_196) (.branch 57 row68_419 row68_420)) (.branch 60 (.branch 59 row68_246 row68_421) (.branch 61 row68_200 (.branch 62 row68_201 row68_54)))) (.branch 68 (.branch 65 (.branch 64 row68_12 row68_16) (.branch 66 row68_31 (.branch 67 row68_77 row68_198))) (.branch 70 (.branch 69 row68_102 row68_216) (.branch 71 row68_248 (.branch 72 row68_57 row68_422)))))))
  (.step 59 (.step 69 (.step 52 (.step 53 (.step 24 (.sum 305 23 387308048910805465771991129583617636974887629179908195155736218801370363732214936637010014676517666881132609822233654184284906) (.sum 57 24 374114173503105832865997998336029167343379371570310490355543434533290092793585753058720550493498256077936992156394)) (.sum 613 24 4082910629666196211213773224496756622185430568253169829876220482356021100375195510088419044632321718216753255743134927889819953221974154010)) (.sum 229 22 6416762027458367690378728071162586330768169048487717801710590790397176088100104878052154616761010519180161484475510506)) (.step 50 (.sum 31 24 733957612556482627392556669483820514117363657117907478767740068690687559125500808969366748283805691685737572) (.step 48 (.step 37 (.sum 251 23 14533667454290407894647536419487093672753225989719594118021653683765358125899668596828355198261910953398995932012973922981988) (.sum 1931 26 40231578562930382403406950064448353344909748002741548239962955482940388533380810414453053818751433707771152170398391698502329891042086730254201758370722995287142500)) (.step 49 (.step 24 (.step 51 (.step 67 (.sum 2053 23 10302817944710146183838265935832058570064865839820798533474200028089658430265122347573956171280130849624345300116903765913811876975174694103485210) (.sum 915 27 47992317658488781893170670283130289340309766262960411380374499771924922653604297719209234932318224684759342536921690306999825761077302268227309680639923631718122)) (.sum 1128 23 27536047924723815958006254155418428705373184017665932649538414577172180825698310718658940254138123035252797568746039176073764161931940561642)) (.step 53 (.sum 2217 24 27362768929698449944362333326705692513562585208371969719646359822851266655315383804045049590435062023625828658612282119626376931196286702983238332615402) (.step 37 (.step 51 (.step 68 (.sum 2 2 3802248) (.step 68 (.step 52 (.step 71 (.sum 77 26 3249878161397340773165240793214338903725081228714826846413261307557148546964659746234173250627384710973698987061012430594239258) (.sum 207 27 187069715490297320562942147395776483454531640234608522906071579601185197296953526458062631036121983173129231420634688398397665443877492759173914)) (.sum 547 26 83521730268762037374706434617125140184965838583672265534700680596643961514580893950833819051779151578981394887942348484893799638536020836978530822890)) (.step 68 (.sum 8205 25 29733079216947387331024246732911654771460053082749821146237304601927829452519710753732345772961304269397497871011862111048908313703248590261633345378649945204767253354994410) (.sum 17 25 2501282628354777964679383432869308770677374408507211634413983100930262142993387755447942538432354031172330)))) (.step 71 (.sum 169 28 466137123177385720382091075257507438691952987222628297997442773814713998967421782155582613057657498368819610788703073142782923433287013450283887338) (.sum 45 27 816871000750561098671047642111606713819293024873548516390557084442538345874177732524608359010626825918188161084438809364302570))) (.step 51 (.sum 497 25 21474224147706843435735871843266978035603807430450862824988920097174403455581480682732597204804902850441695070116647276499130901381188808748132) (.sum 13 22 5296543615021652360164022967194584627749226561918973613454971435806097282165787233460773610))))) (.sum 129 22 11583361296062341255519282654423678019291515130098710625406279951210352689487388127117912602720893873724702309476))))) (.step 51 (.step 24 (.step 53 (.sum 1871 22 938136439055705906981802622014805094562299149608303420667691541309963924006075296550104598345678245430810295715689361891482123133737448170) (.step 57 (.sum 55 22 194765588427477240092766855032455905280882840320317373092844656138582208362723713671434881820568167582442) (.step 48 (.sum 53 26 64526434827755881195415777090080287940500687805145757514075492224354619554031496052545596058340135910890597572873995524842) (.step 47 (.step 37 (.step 71 (.step 58 (.sum 1989 24 9401028802730663527224712875867436097630174751068937126844860028133278025286070515374911802798591214427808474591883806442911074789182920596624161216618) (.step 70 (.sum 1065 25 1162331841103339170832530409557785989155252816207326901599080143048779015472707481162338736915248127112516089914231941497923851715416187798625054075626) (.step 70 (.sum 97 25 10515218150538348952055323842219603033131347868041305725859398847801652586252259542975498904575906745779076412199666481072874) (.step 70 (.sum 33 25 20497325815614329225209269056913192181012214636929120945744452911851726053963398523536682370613628367795933248234) (.step 70 (.sum 345 27 172921776847862536361422605187224406716899321413699538480979281868904522648637306007156805041660470258130423180350425190033388764887581200141220637418) (.step 70 (.sum 33 25 20497325815614329155853215813653402653844529730080812772721134739542618000328822954636432737136906682327803460330) (.step 70 (.sum 97 26 8021926214805407853466131752905800823898353679988015857955580946276141058258192244887919913293554435678700418923926294173783919338) (.sum 149 26 50354347424157296641586575066021882464486429941946451828346105846083649095742690444356116309959292942231538033732093891064086723613418)))))))) (.step 50 (.sum 613 25 287838441290191229583752410195901284069747025180597306941715040402461457153800538209786543769046521893429921529525284114247527911270808466979940) (.sum 481 26 2600763208384870138029575766810724271669532900823622639526000805483825038470466386754439587169037885936695016748993301986290013446447326369359575140))) (.step 71 (.step 50 (.sum 41 20 71131413088318149213654014478687147469515096554922333293917175145594301399965763411369663588) (.step 65 (.sum 1417 27 8834198040840470182892119846685018788796570566925348038473794567248355468913532073031374322215766512339687050695948948393740373486761324069998190949218481798033891428) (.sum 249 26 101333997724342292696127853567607706204863999190783498508678968197675981146812804756335142920209853008180688247142751382747149646602341625956))) (.sum 1457 27 9649915298777544400916694177454769728959603502955334550946060116953002708843289966772410913433079173210415236533539776207099052186605001175059869081283948930187490074))) (.sum 705 24 96118680185874429849047574477249037714432446649850236605420779041949062768840001864978539351456108619976068565893324515436839254972840119066))))) (.step 50 (.step 37 (.step 46 (.sum 39 22 133935136232895010078100075032457008034779698186405540560492531818177772884869583694576310422421823588) (.step 62 (.sum 209 26 1570763577340055351282622651303942887568607518259324086361342832261484111626615910221828060718984615638185167049494138736589735323014383716) (.step 62 (.sum 1007 27 1091872938581713131025722948039042408889681120547686896391574061432629866904508733527441286483857707693180425301522385874707775935066093442444704707646537598931044) (.step 62 (.sum 146 25 1222030082697168293484018575409543119608783177865339241554615231793899743904593449389450858597122291147154243406429639116381933668) (.sum 427 25 495155813549591116111230854939520064279871872928120466181090181331518466972979605996763574949245474959919288816860915508885272347946207464548))))) (.sum 41 20 71131413088318149213654014478687147469515096554922333293917175145594301399965763411369663588)) (.step 37 (.step 58 (.step 55 (.step 69 (.sum 949 24 294051824626335505641521315463558901958986661287213301307443323894354104465043947135926978274677373096638353456281857806342391166161436639616746) (.sum 742 25 422092309476081512417425256453947463422509516169552716311667823646405135395186686687102513646133155456997984044481525606856482954905715483691787034)) (.step 69 (.sum 829 24 13644112561766442851033343932890182861552901498277203975399900179798013169519132400299866793790170139462249386607039561813030365124604669532906) (.step 57 (.sum 3 5 192599261892104330) (.step 49 (.step 71 (.sum 945 26 81103997762687015730718223056465657170142514159293020663272735807476806107468650971066176975494596599483515858408307978769089245894822072726387635071539994) (.sum 1145 26 14224309474992081638709604670586992090513648709965902928729364943548362739426655667497571076820899877337421232263157287327025268951010363414026040428298885914)) (.sum 427 21 7354204047544320099301367352760417027373954274969988988742814469964601554820060417019079777417455257179822737612463204))))) (.step 71 (.step 48 (.sum 33 24 1299194982753214821679872155043917084083365558675444091332648620642466369548093141151784365341679759629730586) (.step 49 (.step 29 (.sum 1801 21 227400364446147515282877103611592922520493568034308279077405248082786518616939508821764688342026862554419389512678383709074775419626) (.step 52 (.sum 449 24 852633632388073215453696014105438733068996124734157708196874183600637349318961939286110201056554725724469870376633981266666133376410394) (.step 53 (.sum 93 19 10521428284419222047207937519607970615974019237730180409695562184599218886692573427255449089770) (.step 70 (.step 69 (.sum 347 26 565576126789952872365241265509677646575989572107005576690560201060471546093961784861463029193618054187999305480399701385299865970651364637850394) (.sum 121 26 262563010434196334229000799187817303900317642177765450932963722949570273765928200674938189844873641509081302860945499434602505739034)) (.step 70 (.sum 101 25 18544612564304992878627312252324694626387152274699898545970124130992263968138225404072540748270082475463401991160661685855002) (.step 70 (.sum 121 23 138029883027767081888666128729953083407577716680607451329343570878759960344521244732846436631398092530865470726585066) (.step 70 (.sum 97 25 21533657631625166551112488626303918568158123950994479076853853830714416366367996855518424004463143192266524676744625107370778) (.step 70 (.sum 121 24 17102454626672452513756458459677259936901295090782789977110464330406837426884870685967774974646523726775664574735258551066) (.step 70 (.sum 101 26 23930993244623604397515034986526797624189140695197623032661261290916810804278121210437892296707641468532953260494239011634149614362) (.sum 333 22 16415974283421683481332143475671505001913819910875645926426483020255118089851423891940837500555101730748469533517002918634)))))))))) (.step 65 (.step 29 (.sum 53 20 26018294306635284390283330141110798653179902310662293733940175751415073593957570431568493781738) (.step 47 (.step 70 (.sum 2 3 7300387980) (.step 70 (.sum 2 3 7291999372) (.step 70 (.sum 38 23 399953968473596804730788386042104838953403101118533728585507311587646688737450136073842669045312468254442) (.step 70 (.sum 33 25 28803169407270999226349201448043283379866642675924269885424971119904989937818019320274016840389427158072179016474) (.step 70 (.step 66 (.sum 2 3 7300387972) (.step 66 (.step 69 (.sum 781 22 1358024015370447668463997841011888606399816884043475819891138197364869265564183920677986100580648326087786363534359164182924061466) (.sum 641 25 3354092719606052309021900374649239017280760927533398891453460875225001980939838001134526367474839748707540040557437355377452507068955816589830938)) (.sum 47 24 2066877425355668146985607527823246015030601454298105611386100902841228388951458169856430849524796950541789987610))) (.step 70 (.sum 2 4 15159936619660) (.sum 97 23 1065787344885690017150813458646156664768262420971439302363601908495338003447183453693336664248910593233314556588132))))))) (.sum 223 25 11616977958710626195598366068755338558766437833296791803147433705980973129517814770183635481717689495648745286881909743215160012518170))) (.sum 2 3 7291999362)))) (.step 48 (.sum 33 24 1299194982753214821679872155043917084083365558675444091332648620642466369548093141151784365341679759629730586) (.step 69 (.sum 354 24 4545975905408145659351561813989231021228208444712440120040087535842977436635881191822515115705673526362725409427718054582714752594714) (.step 52 (.sum 269 25 897578864129401304981949133495148462359437416352808612281530034996268182251210193096187625168957980038418864050003335334005755142839066) (.sum 75 24 348014460635751167151996149502231332573357315094037104458569485966197909698583042662917929501690579740008589146327834)))))) (.step 58 (.step 69 (.sum 10634 25 7183554448653598057653671700189213307384442105468292098280693262407763689532221788032595600498449344531718028999080965218315155185224200313833978451136299428343841319334413034) (.sum 69 23 593456009670067353846760454577378769989035021976492592326699561566401214183599988268299233723910338256625224804)) (.step 71 (.step 48 (.sum 92 25 7269361449624998526717642181378829340486963020802349865204468464977233958732947928236249747609526385403055946642083388711706) (.step 49 (.step 52 (.sum 125 23 843521519235917045270065071233825725792376997860787907311892897897239578996757285115746049929097648130737443534092388) (.sum 549 25 120717532484413116157300592938449898016210663697296075548535489024464668786253291311682059162858461656025268025799273105013135381150500683504362)) (.step 70 (.sum 2 3 7300387980) (.step 70 (.sum 2 3 7291999372) (.step 70 (.sum 89 23 638820100419802672113611417599875719248633342064151162121787614004319597661003724617604668930237885754909133744228) (.step 70 (.sum 61 24 10759418164532529669393826064156676414070071506670432810635598883720858468651881042915663823969337963138472011706468) (.step 70 (.sum 89 24 58219508671859136325044440477076180312832896705051875266276815004672132217797550193921920228482890706207335596308670564) (.step 70 (.sum 2 4 15159936619660) (.sum 361 25 3504841409878587416347874812825057579202569473535954185408463497694942249176416513004228783361355063734380048867820004291109166164388886628))))))))) (.step 69 (.sum 354 24 4545975905408145659351561813989231021228208444712440120040087535842977436635881191822515115705673526362725409427718054582714752594714) (.step 53 (.sum 8705 23 1469829455592731479004589378129946614664496817107464373979558563277660473310326618156494777561483261417592726940711986292251162519432095590458715460868319857434) (.step 52 (.sum 87 24 4360211820747205402678525907618112299381485614355623547272292857348470518007662809462159432346840076482449617267946218) (.step 48 (.sum 16 25 820324645688355363582768573218027963227452234847171376139302465873671681650875243864984598240293465756442) (.sum 44 26 2649395583693373153197603639341432278953547388845806157949841118438721711845208705843469630734569164534315918139914255130)))))))))) (.step 24 (.step 71 (.sum 122 26 3252121537344248515869421157884737856746991740700328366888375420192409954897370184563106977620029582249889547294825003210035293725418) (.sum 38 26 218269797113299849136770085453464489950270084750722342856964348270482150092506437395795163060289612829302376605765051114)) (.step 29 (.sum 1633 24 41097944227421621806183693446575985682800424740095711153992985758617906783492620912504146696141948145235772552117509825884618011421641144702656195306) (.step 69 (.sum 80 24 7793325412467384453047871528093421732796440334370505269261923326991892047855780747207178954676997585313198730189390618) (.sum 86 24 43327632639100838972735588089361350115008914406889172387215961373236617287824653076512748864556186473007207505392775914))))))
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,⟨b2,d9⟩⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,⟨I,a5⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,G⟩,⟨q,x⟩⟩,⟨⟨r,b8⟩,⟨a8,⟨t,c1⟩⟩⟩⟩,⟨⟨⟨c,c0⟩,⟨D,b1⟩⟩,⟨⟨a7,n⟩,⟨b3,⟨b4,E⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨d8,C⟩,⟨M,Xh⟩⟩,⟨⟨d2,c6⟩,⟨e5,⟨W,U⟩⟩⟩⟩,⟨⟨⟨v,J7⟩,⟨f5,j7⟩⟩,⟨⟨e8,x1⟩,⟨m4,⟨s8,t7⟩⟩⟩⟩⟩,⟨⟨⟨⟨m7,p0⟩,⟨Q9,R4⟩⟩,⟨⟨E0,U4⟩,⟨old62,⟨score62,plusadv12⟩⟩⟩⟩,⟨⟨⟨plusaug20,plusaug23⟩,⟨plusaug24,⟨plusaug42,plusaug70⟩⟩⟩,⟨⟨plusboost63,pluscross67⟩,⟨plusord66,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem tree_i61_sub1 {k l s a d o z i b yy R H T v w g e m xr yr uu zz rA rB rE : ℤ}
  (B : 0≤ H) (C : 0≤ k+2*i-m) (E : 0≤ g)
  (F : 0≤ a-o-yy+R-g+zz) (G : 0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v) (I : 0≤ a-z)
  (J : 0≤ 2+yy+v-g) (L : 0≤ k+3*i+T) (M : 0≤ k-2*a-4*R+4*H-2*xr)
  (N : 0≤ 1-i-H) (P : 0≤ -i∨0≤ -1+i) (Q : 0≤ a-o+2*R-T-2*g+uu)
  (S : 0≤ 2-rA) (V : 0≤ yy+v-g+rA) (W : 0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (a1 : 0≤ -l-o+2*i-2*g+2*m) (a2 : 0≤ -a-2*d+3*o+i) (a3 : 0≤ 2-rE)
  (a5 : 0≤ -a+o-2*R+T+2*g-uu) (a6 : 0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v) (a7 : 0≤ xr-rE)
  (a8 : 0≤ -k+2*a∨0≤ -4+k-2*a) (b0 : 0≤ 1-z) (b1 : 0≤ 1-e)
  (b2 : 0≤ -g∨0≤ -yy) (b5 : 0≤ a) (b6 : 0≤ -1-d∨0≤ d)
  (b9 : 0≤ 2+2*w) (c0 : 0≤ -k+2*a+4*R-4*H+2*xr) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr)
  (c3 : 0≤ -rA∨0≤ -2+rA) (c4 : 0≤ -a+o+yy-R+g-zz) (c5 : 0≤ -s∨0≤ l-2*s+o)
  (c6 : 0≤ 2*w+rB) (c7 : 0≤ uu-zz∨0≤ -yr+uu) (d0 : 0≤ z)
  (d2 : 0≤ -yr) (d3 : 0≤ i) (d4 : 0≤ -xr+yr∨0≤ yr)
  (d5 : 0≤ 2*o+4*g-m) (d7 : 0≤ -d∨0≤ -1+d) (d8 : 0≤ -H+e)
  (e2 : 0≤ s) (e4 : 0≤ m) (e5 : 0≤ -2*l+4*i+3*m)
  (f : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (f0 : 0≤ -2-yr∨0≤ yr) (f6 : 0≤ 2*a+2*i+4*R+m)
  (g0 : 0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v) (g1 : 0≤ -a+z∨0≤ -2+a-z) (g4 : 0≤ -4-4*R)
  (g5 : 0≤ -2*d+o) (g7 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (g9 : 0≤ -z∨0≤ -1+z)
  (h : 0≤ -l-2*a+o-4*R+2*g-2*yr) (h1 : 0≤ -d+o-z+i) (h9 : 0≤ 2-rB)
  (hgoal : 46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w ≤ -1) (j : 0≤ b) (j1 : 0≤ -rB∨0≤ -2+rB)
  (j2 : 0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v) (j3 : 0≤ rE) (j5 : 0≤ yy-g+rA)
  (k7 : 0≤ 1-d∨0≤ -2+d) (l9 : 0≤ rB) (m1 : 0≤ 3-d∨0≤ -4+d)
  (m8 : 0≤ 4-4*yy+4*g-xr-uu-4*rA+rB∨0≤ -8+4*yy-4*g+xr+uu+4*rA-rB) (n : 0≤ -4+yy-g+rA∨0≤ -yy+g-rA) (n0 : 0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
  (p : 0≤ 1+2*d-o) (p0 : 0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA) (q : 0≤ -l+2*s-o)
  (r : 0≤ 2*w+yr+rE) (t : 0≤ yy) (u0 : 0≤ 8-k+2*z∨0≤ -12+k-2*z)
  (u9 : 0≤ 4+R-T-xr-uu+rB∨0≤ -8-R+T+xr+uu-rB) (w4 : 0≤ -4*yy+4*g-xr-uu-4*rA+rB∨0≤ -4+4*yy-4*g+xr+uu+4*rA-rB) (x : 0≤ -i+e)
  (y : 0≤ yr-uu) : False :=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf w))) (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rE))))))
  (.branch 39 (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17))))) (.branch 3 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.var 1)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 3 (.var 6))) (.mulL 13 (.var 7))) (.var 8)) (.mulL 6 (.var 9))) (.mulL 3 (.var 13))))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15)))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20)))) (.branch 13 (.leaf (.le (.num 0) (.sub (.num 2) (.var 22)))) (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 22))))))) (.branch 16 (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 15))) (.mulL 2 (.var 17)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 18 (.leaf (.le (.num 0) (.sub (.num 2) (.var 24)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 20))))))))) (.branch 29 (.branch 24 (.branch 21 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13))))) (.leaf (.le (.num 0) (.sub (.var 18) (.var 24))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.mulL 2 (.var 3)))) (.le (.num 0) (.sub (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3)))))) (.branch 23 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 16))))))) (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.le (.num 0) (.var 3)))) (.branch 27 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 28 (.leaf (.le (.num 0) (.add (.num 2) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))))) (.branch 34 (.branch 31 (.branch 30 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.add (.neg (.num 2)) (.var 22)))))) (.branch 32 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 21)))) (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.sub (.var 1) (.mulL 2 (.var 2))) (.var 5))))) (.leaf (.le (.num 0) (.add (.mulL 2 (.var 14)) (.var 23))))))) (.branch 36 (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.add (.neg (.var 19)) (.var 20))))) (.leaf (.le (.num 0) (.var 6)))) (.branch 37 (.leaf (.le (.num 0) (.neg (.var 19)))) (.branch 38 (.leaf (.le (.num 0) (.var 7))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.var 19))) (.le (.num 0) (.var 19)))))))))) (.branch 59 (.branch 49 (.branch 44 (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))) (.branch 42 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 16)))) (.branch 43 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 17)))))) (.branch 46 (.branch 45 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17))))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.both (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.sub (.mulL 2 (.var 4)) (.var 5)))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 15))) (.le (.num 0) (.add (.sub (.neg (.num 1)) (.mulL 2 (.var 4))) (.var 5)))))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 19))) (.le (.num 0) (.var 19)))) (.branch 48 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 17)))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))))))) (.branch 54 (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))) (.leaf (.le (.num 0) (.sub (.neg (.num 4)) (.mulL 4 (.var 10)))))) (.branch 52 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.branch 53 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))))) (.branch 56 (.branch 55 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7))))) (.branch 57 (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))) (.branch 58 (.leaf (.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 46 (.var 0)) (.mulL 28 (.var 1))) (.mulL 20 (.var 2))) (.mulL 20 (.var 3))) (.mulL 40 (.var 4))) (.mulL 20 (.var 5))) (.mulL 8 (.var 6))) (.mulL 148 (.var 7))) (.mulL 74 (.var 9))) (.mulL 8 (.var 10))) (.mulL 16 (.var 11))) (.mulL 37 (.var 13))) (.mulL 16 (.var 14))) (.neg (.num 1)))) (.leaf (.le (.num 0) (.var 8)))))))) (.branch 69 (.branch 64 (.branch 61 (.branch 60 (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 11 (.var 0)) (.mulL 16 (.var 2))) (.mulL 4 (.var 3))) (.mulL 8 (.var 4))) (.mulL 2 (.var 6))) (.mulL 40 (.var 7))) (.mulL 4 (.var 8))) (.mulL 8 (.var 9))) (.mulL 4 (.var 13)))))) (.branch 62 (.leaf (.le (.num 0) (.var 24))) (.branch 63 (.leaf (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 22)))) (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 4))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4)))))))) (.branch 66 (.branch 65 (.leaf (.le (.num 0) (.var 23))) (.leaf (.alt (.le (.num 0) (.sub (.num 3) (.var 4))) (.le (.num 0) (.add (.neg (.num 4)) (.var 4)))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.var 20)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.add (.sub (.add (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.var 20)) (.mulL 4 (.var 22))) (.var 23))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.neg (.num 4)) (.var 9)) (.var 15)) (.var 22))) (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 22))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.neg (.num 4)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.neg (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22))))))))) (.branch 74 (.branch 71 (.branch 70 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.neg (.num 8)) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.num 4) (.var 9)) (.var 10)) (.var 12)) (.var 15)) (.mulL 2 (.var 21))) (.var 22)))))) (.branch 72 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 73 (.leaf (.le (.num 0) (.add (.add (.mulL 2 (.var 14)) (.var 19)) (.var 24)))) (.leaf (.le (.num 0) (.var 9)))))) (.branch 76 (.branch 75 (.leaf (.alt (.le (.num 0) (.add (.sub (.num 8) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.add (.neg (.num 12)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.sub (.add (.num 4) (.var 10)) (.var 12)) (.var 18)) (.var 20)) (.var 23))) (.le (.num 0) (.sub (.add (.add (.add (.sub (.neg (.num 8)) (.var 10)) (.var 12)) (.var 18)) (.var 20)) (.var 23)))))) (.branch 77 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.sub (.add (.mulL (-4) (.var 9)) (.mulL 4 (.var 15))) (.var 18)) (.var 20)) (.mulL 4 (.var 22))) (.var 23))) (.le (.num 0) (.sub (.add (.add (.add (.sub (.add (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 18)) (.var 20)) (.mulL 4 (.var 22))) (.var 23))))) (.branch 78 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.sub (.var 19) (.var 20)))))))))))
  (.step 30 (.step 24 (.step 14 (.step 32 (.sum 145 18 141597217714583393905898728744806988656610491761285010017138236265327027523158599709711224658) (.step 38 (.sum 45 21 16576493771449113179385114639667044999781708325090680585437534726126590431417151357531866217732956) (.sum 49 18 1218302453816565886342531505840243503029716125780516471265654956221024654915964451676))) (.step 32 (.sum 145 18 141597217714583393905898728744806988656610491761285010017138236265327027523158599709711224658) (.sum 1622 23 626522419564401127201039736451884372855682714298057557605285873976449166261543134607260446428015862652514821631276730231666136501789979931484))) (.step 14 (.step 32 (.sum 145 18 141597217714583393905898728744806988656610491761285010017138236265327027523158599709711224658) (.step 38 (.sum 61 21 7274889158585900723043272705430509924615411364542032936283791483343640411435936550220131887005490012) (.sum 69 18 410063769136907313733236441580117771413458618887610668685973037764409036639544207006556))) (.step 32 (.sum 145 18 141597217714583393905898728744806988656610491761285010017138236265327027523158599709711224658) (.sum 2325 23 1726297698937922667831519843457341152449999087515355983365595212612206528079900593840821875570304974515439132481579325370758417899484175557069660)))) (.step 67 (.step 24 (.step 14 (.step 32 (.sum 161 18 2146679517857255864512018759623069169115251375085691790309672983462539693453207688447339648850) (.step 38 (.sum 45 19 7932910173538064052535579219996820714565027094852391845178247496810895401815107552971456) (.sum 49 15 5796279868093105210585799554192963348907290554549960142527875187129026))) (.step 32 (.sum 161 18 2146679517857255864512018759623069169115251375085691790309672983462539693453207688447339648850) (.sum 919 23 2337612124329599220197761218076969747994233142008808284496259128621594382351499578363578235826327818159595247061280271276490777059711836))) (.sum 2 4 14885117330566)) (.step 68 (.step 24 (.sum 2 4 9212958881618) (.step 14 (.step 75 (.step 45 (.step 21 (.sum 41 25 22740378165703323392291988762863284620847505111808745249678536866628271989413201097869674482984743142852792963967836) (.step 32 (.sum 161 18 2146679517857255864512018759623069169115251375085691790309672983462539693453207688447339648850) (.step 53 (.sum 115 20 38164335918785672965149868685521072204980812326627433657289484613942164618030355048253986580343411548) (.sum 81 24 6757340669207290219569565189217948273866430943786080435738722896579747105926942605124540635477381462962423536870632284)))) (.step 45 (.sum 2 4 9316163925842) (.sum 75 21 766447677788968798826866001708665160350174384074683820364469409758652102427025219406206513726315557724))) (.sum 59 24 3667741541506080480029599031710113911623372599443759681808048816128201799515279163252254460676364711422616903809884)) (.step 49 (.step 66 (.step 32 (.sum 6 13 5095218192526735156293321612863298550381518217050) (.step 76 (.sum 21 15 77262088689991889014680883425811073860280926060641081552301855578) (.step 53 (.step 10 (.sum 21 14 3592917072318538292643354798238158117251871012457248224665736) (.step 40 (.sum 25 14 18088559603002307599016818469984862296130408482815204519791452) (.step 45 (.sum 2 3 4381136730) (.step 45 (.sum 2 4 9316163925842) (.step 59 (.sum 21 15 77262088689993752145694318035507861772631941153546398962606199642) (.step 70 (.sum 21 15 77262088689993752145694318035507861772631941302802615337896256346) (.step 34 (.sum 9 11 30296184061906514874240781645016005558391634) (.step 38 (.sum 36885 6 725882398937836919404580959179491815394450184) (.sum 657 22 163242962823142594270116602345806256497880085605710494530093670221537692868459036745819444203443937105655639718582256980972746904))))))))) (.step 70 (.step 65 (.sum 37 16 3263957109786849517854360447287695342814808875155940547082406140727802716) (.step 38 (.sum 36885 6 725882398937836919404580959179491815394450184) (.sum 135 23 13308756501790424945771662171829280411970107072006954477478048683517619611018167294934061513340410589621739343841450842))) (.step 63 (.sum 25 20 5078779611951767809103506022570287038655752358705448342329113789953395442414703262780252) (.step 38 (.sum 36885 6 725882398937836919404580959179491815394450184) (.sum 2679 23 1475987018817845683113641409297385341580586265400956953470269508892124542507426655356716238622029718340737180006527243827713552359411993617892256594))))))) (.step 59 (.step 45 (.step 38 (.sum 9 17 21737402792570421005574559754433297889958021369566412912950952291008) (.step 74 (.sum 679 24 38564354515898361708652980121558110921374693127215172595307346402380695732721647852844456534256615106567180701490519025846238547080784124764) (.step 70 (.step 65 (.sum 49 15 8343958680883239735382798972548861932183574237992784597999310743870300) (.sum 1963 20 1159763156877483352178429334709563955625000902761426655499187699250502532445779131986439010045775688773402060860357356677370560)) (.sum 1823 23 814826304314662405880954671460440168189386028256505247786205855460409093888236783734863235508996254894198949160132760492005051685973158909784922)))) (.step 45 (.sum 2 4 9316163925842) (.step 38 (.sum 9 17 21737402792570421005574559754433297889958021369566412912950952291008) (.step 74 (.step 10 (.sum 917 22 74476690086267007513343793772475305697286163015334786621399224484382972286027927005269111190242367698776064566188852097948479800156) (.sum 1289 25 82248537968561126176967340660122523393388853452255662006037200719403007273224733543040939895648761410071259742427047629649560301196644319523336981255004)) (.step 70 (.step 10 (.sum 8905 24 50160647712583218240728605414698114589585724230702866030578361072615788861508070016490799771746151517848124730718766268886054330933063509026991570125523161828911319900) (.sum 1072 25 1590356680077734592289982623641750629790459329982148260463397353703216223559892284207678145724750264397917136716277659667591870321709471764755272704860)) (.sum 1739 23 219204161263152563013454742952646490430406686346539882313060408447435097047451940255841495057561223300678651378608900676335171477939187907003226)))))) (.step 45 (.sum 630 25 572197259248698281888492126617509002363947769852845602988683351634691254743524070072606082728410636906769848360278125321514518031113985393197916) (.step 45 (.sum 2 4 9316163925842) (.sum 622 23 1037911996904432149650728665344451599994989023716994004472051099323738227423312469302730325792378114817302145814034407508669826933596))))) (.step 63 (.sum 37 16 6193661655721527100540804024519548376403462850664870657608499852867550044) (.step 74 (.step 45 (.sum 115 21 4494213902369004672652454609194631507873805415061648409014272938891274926835110960729829060528797779401564) (.step 45 (.sum 2 4 9316163925842) (.step 70 (.sum 150 23 21543187322701825194000674020994622966934306129596414432520976674862613529377075347604393183989504609365195045969036124) (.step 46 (.sum 146 23 10462039964318576150322051739567975983715141424191080298154016392450099944709679447935835752628985924110646926228511580) (.sum 517 22 104887606460375267598635145694136902846854832406904515819779258918013153808156402301770947314784544096167226452836570637714266))))) (.step 66 (.step 38 (.sum 69 20 9572206178474013342540088127599255613147738643692650451434450905168544391586142472781334567693146) (.sum 96 23 5952329873505426039352379183248042653997673886813389438925321932828636298693308824611943895811397516864880497269594)) (.step 38 (.sum 69 20 9572206178474013342540088127599255613147738643692650451434450905168544391586142472781334567693146) (.step 70 (.sum 188 24 5203072310273111361110946743683585517767502057806510040711947715897729812824516729620368657016859410583275716610101880731304796) (.sum 173 25 23072575611784013046531037437704815384375226665309137502268075538112516848886967514228465550486358942968288560130023103541307621524))))))))) (.step 34 (.sum 857 23 3743677827700698394951208915090932553430717866646619876705945413375460368031217271617158036365817092931754454043302788748342259571923804) (.step 21 (.step 32 (.sum 161 18 2146679517857255864512018759623069169115251375085691790309672983462539693453207688447339648850) (.step 38 (.sum 111 21 7520531083609218576325509919059847130557611996696683618297399622561814124486313862445785915040089362201436) (.step 26 (.sum 21 14 581597726127869342887088449801131850669593204250983762858844) (.sum 195 19 4352382990082316905454467974703764543611304333164927369310738573837737455585497826406789312273279826)))) (.step 38 (.sum 5 6 6433163198601998064320) (.sum 1905 21 42172113266540307540605728228524848633456704084834114660911446602373144843729133498452063688402034313778970867781926850615174261586)))))))
  ⟨⟨⟨⟨⟨⟨B,C⟩,⟨E,F⟩⟩,⟨⟨G,I⟩,⟨J,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,P⟩,⟨Q,⟨S,V⟩⟩⟩,⟨⟨W,a1⟩,⟨a2,⟨a3,a5⟩⟩⟩⟩⟩,⟨⟨⟨⟨a6,a7⟩,⟨a8,⟨b0,b1⟩⟩⟩,⟨⟨b2,b5⟩,⟨b6,⟨b9,c0⟩⟩⟩⟩,⟨⟨⟨c2,c3⟩,⟨c4,⟨c5,c6⟩⟩⟩,⟨⟨c7,d0⟩,⟨d2,⟨d3,d4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨d5,d7⟩,⟨d8,⟨e2,e4⟩⟩⟩,⟨⟨e5,f⟩,⟨f0,⟨f6,g0⟩⟩⟩⟩,⟨⟨⟨g1,g4⟩,⟨g5,⟨g7,g9⟩⟩⟩,⟨⟨h,h1⟩,⟨h9,⟨hgoal,j⟩⟩⟩⟩⟩,⟨⟨⟨⟨j1,j2⟩,⟨j3,⟨j5,k7⟩⟩⟩,⟨⟨l9,m1⟩,⟨m8,⟨n,n0⟩⟩⟩⟩,⟨⟨⟨p,p0⟩,⟨q,⟨r,t⟩⟩⟩,⟨⟨u0,u9⟩,⟨w4,⟨x,y⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
theorem tree63tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (v:0≤ i)
 (f6:0≤ b)
 (a5:0≤ -i+e)
 (f1:0≤ 1-e)
 (p:0≤ H)
 (d3:0≤ 1-i-H)
 (f3:0≤ -H+e)
 (M:0≤ a)
 (q:0≤ a-z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (N:0≤ 2*o+4*g-m)
 (c4:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (L:0≤ yy)
 (h:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (a7:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (g1:0≤ k-2*a-4*R+4*H-2*xr)
 (rowX63:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (K:0≤ a-o+2*R-T-2*g+uu)
 (b5:0≤ a-o-yy+R-g+zz)
 (c5:0≤ -a+o+yy-R+g-zz)
 (U:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ -xr∨0≤ -yr)
 (D:0≤ yr-uu∨0≤ yr-zz)
 (x:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (V:0≤ -4-yy+g∨0≤ yy-g)
 (d7:0≤ -H∨0≤ -1+H)
 (d2:0≤ -d∨0≤ -1+d)
 (e3:0≤ -k+l-o-2*g∨0≤ -4+k-l+o+2*g)
 (e5:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusred:0≤ -g∨0≤ -yy)
 (plustail1:0≤ -(zz+(-1)*(g-yy))+(0)∨0≤ (zz+(-1)*(g-yy))-(2))
 (plustail130:0≤ -(xr+(1)*(2*R))+(-2)∨0≤ (xr+(1)*(2*R))-(0))
 (plustail131:0≤ -(xr+(1)*(2*R))+(0)∨0≤ (xr+(1)*(2*R))-(2))
 (plustail5:0≤ -(zz+(-1)*(2*g))+(0)∨0≤ (zz+(-1)*(2*g))-(2))
 (plustail51:0≤ -(yr+(1)*(2*R))+(0)∨0≤ (yr+(1)*(2*R))-(2)):
 0≤3*k-2*l+4*a+12*d-6*o-6*z+12*i:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf w) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_11)) (.branch 4 row68_25 (.branch 5 row68_7 row68_9))) (.branch 9 (.branch 7 row68_32 (.branch 8 row68_8 row68_4)) (.branch 11 (.branch 10 row68_5 row68_17) (.branch 12 row68_13 row68_10)))) (.branch 19 (.branch 16 (.branch 14 row68_3 (.branch 15 row68_33 row68_26)) (.branch 17 row68_0 (.branch 18 row68_35 row68_1))) (.branch 22 (.branch 20 row68_108 (.branch 21 row68_15 row68_19)) (.branch 24 (.branch 23 row68_81 row68_29) (.branch 25 row68_14 row68_24))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 row68_23 (.branch 28 row68_22 row68_28)) (.branch 30 row68_37 (.branch 31 row68_72 row68_70))) (.branch 35 (.branch 33 row68_43 (.branch 34 row68_60 row68_227)) (.branch 37 (.branch 36 row68_52 row68_55) (.branch 38 row68_536 row68_399)))) (.branch 46 (.branch 42 (.branch 40 row68_54 (.branch 41 row68_164 row68_12)) (.branch 44 (.branch 43 row68_112 row68_252) (.branch 45 row68_815 row68_293))) (.branch 49 (.branch 47 row68_79 (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 21) (.mulL (-1) (.sub (.var 14) (.var 9))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 21) (.mulL (-1) (.sub (.var 14) (.var 9)))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10))))) (.neg (.num 2)))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10)))) (.num 0))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.mulL 2 (.var 10)))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 21) (.mulL (-1) (.mulL 2 (.var 14))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 21) (.mulL (-1) (.mulL 2 (.var 14)))) (.num 2)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 19) (.mulL 1 (.mulL 2 (.var 10))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 19) (.mulL 1 (.mulL 2 (.var 10)))) (.num 2))))) (.leaf (.lt (.add (.sub (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 1))) (.mulL 4 (.var 3))) (.mulL 12 (.var 4))) (.mulL 6 (.var 5))) (.mulL 6 (.var 6))) (.mulL 12 (.var 7))) (.num 0)))))))))
  (.step 43 (.step 40 (.step 45 (.sum 5 6 6179573064648418021466) (.step 37 (.sum 721 11 137439676002394679940920080361488222693798332058817121808315074) (.step 48 (.sum 5 9 1308349743455605078397516209635424) (.step 35 (.step 19 (.step 49 (.step 32 (.step 34 (.sum 28 13 1174317538091280986410606174122620545923146760400011539172) (.step 36 (.step 46 (.sum 13 11 1559200654375082382273000963063406719988298432) (.sum 13 12 9688510564745132022716000196759829773273573520064)) (.step 51 (.sum 15 13 1013121611134351381081953000404024483843752672825354342) (.step 44 (.sum 7 13 76549082584286076719557592952569724409550455362276) (.sum 7 14 278579007948929336894442285396446309697522101677525732))))) (.step 47 (.sum 13 12 9679922080180898524986507995814201888330916983488) (.step 31 (.step 36 (.step 46 (.sum 13 11 1559200654375082382273000963063406719988298432) (.sum 5 8 255168518361416825473555979360)) (.sum 9 15 132660794675830345121271775082928867746911538516935594828480)) (.sum 17 12 731747370900214787031263338195537177134858052899520)))) (.sum 13 10 63203692263326066494512305344070590554816)) (.step 51 (.step 39 (.step 36 (.step 34 (.sum 8 12 20428983258432931170859143214561776095588829888) (.step 46 (.sum 13 11 1559200654375082382273000963063406719988298432) (.sum 13 12 9688510564745132022716000196759829773273573520064))) (.sum 17 12 81516984877148552387933676519599710554898745418432)) (.step 39 (.sum 11 9 474848367348643706545868964376625856) (.step 30 (.step 39 (.step 36 (.step 46 (.sum 13 11 1559200654375082382273000963063406719988298432) (.step 34 (.sum 15 14 23650845071333586848848926423221954170889790443121950644928) (.sum 13 12 9688510564745132022716000196759829773273573520064))) (.sum 33 14 771649535674828311489179718844451838846015622554214966502931136)) (.sum 11 12 780768343545663927067061988610723771250721519718)) (.step 38 (.step 36 (.step 46 (.sum 13 11 1559200654375082382273000963063406719988298432) (.step 31 (.step 34 (.sum 17 14 65148584992252574395271802409671519778798615715459091665616) (.sum 13 12 9688510564745132022716000196759829773273573520064)) (.sum 9 13 667681053078913680906879578881135323323331987176144))) (.step 50 (.sum 5 9 2275681328965578058772325608184528) (.step 39 (.step 49 (.sum 9 13 687844503654556714437222079203170501969223642002112) (.step 22 (.step 46 (.sum 19 12 783432213983324800604286879733893213714404179081920) (.sum 5 11 59655620630035237144343349083855609387728)) (.step 46 (.sum 61 14 3624069414853350594568030662230152276541263360816023814494713967296) (.sum 20 13 109863486905737447384612343334054299522966191789744139968)))) (.step 46 (.step 22 (.sum 13 12 4262977025517742721701699953414518589296311640768) (.sum 25 13 491543363696448757183323989467024946745370857615185676992)) (.step 22 (.sum 5 11 59655620630035237144343349083855609387728) (.step 31 (.sum 25 16 3725809686777339351931089652294972686357767319496205055727973383274598) (.sum 24 14 2122008825297850235627521719171971236572183419451651802702544))))))) (.sum 13 11 844450602528584872992969256340389174315217600))))) (.step 44 (.step 49 (.step 36 (.step 46 (.sum 11 10 5348689418603236330223362844027524999872) (.step 34 (.step 30 (.sum 15 14 23650845071333586848848926423221954170889790443121950644928) (.step 38 (.step 31 (.sum 17 14 65148584992252574395271802409671519778798615715459091665616) (.sum 7 12 4702628590584976404713176134193814644947139280)) (.sum 13 11 844450602528584872992969256340389174315217600))) (.sum 11 11 60247637611146854022773319175973256491166400))) (.sum 7 11 1728197929340515696987912209659820545594064)) (.sum 7 12 7102000326405439264005699419538662026084539072)) (.sum 7 13 126472135094221990412272395169256388437810575497920)))) (.sum 2 3 4592133200))))) (.step 45 (.step 40 (.sum 5 5 1206947901403396186) (.step 48 (.sum 9 9 144710829774354420390434279208562784) (.step 19 (.sum 81 10 340414527605871533394306695223758449437991299786) (.step 46 (.sum 2 2 2262108) (.step 38 (.sum 21 12 2195673404006566329189065310840820438211559402916560) (.step 30 (.sum 41 13 54948381446259229853068084938902194521558040549139434703562) (.sum 153 13 10014941819975537373555750258235530535084985720866606991716545694416))))))) (.step 40 (.step 48 (.sum 7 10 88354630904345491191766961165672549072) (.step 37 (.step 35 (.step 19 (.sum 351 12 791775046175577453466729101536113194987998372080496987411585387200) (.step 30 (.sum 207 15 7840908980713909760475867034877651208699072091695449003050654221406089650955010) (.step 38 (.step 44 (.sum 60 9 2243395408137406108557009092781698167742144) (.step 46 (.step 22 (.sum 737 16 656989862594062250626596878851626051533519857529886855772862961190813177854368440764428669698) (.sum 1413 17 24837899806997418188687397599167525856531263410899207100824533037769881694348506179015962251186824301314)) (.sum 85 13 3056956351467068089865861926882670542326656739245538328549544642))) (.sum 145 15 38174867319620944096724904058812237311204036915021199434953722885199124974338)))) (.sum 721 11 1415009112346485011186182626603651645549049190685338256081820418)) (.step 19 (.step 32 (.sum 7 10 105525248718979086521562560021001997028) (.step 31 (.step 35 (.sum 351 12 791775046175577453466729101536113194987998372080496987411585387200) (.sum 8 15 10767362002025189038216919176196357737848168785186941177536)) (.sum 8 14 1371527224280672305111567581928791406743223754051690176))) (.sum 7 8 2693326347748536755886568168128)))) (.step 46 (.sum 2 2 2262108) (.step 34 (.step 19 (.step 32 (.sum 28 13 1174317538091280986410606174122620545923146760400011539172) (.step 31 (.step 47 (.step 48 (.sum 13 14 1715372651241574057647578405849718255694174519774703464544) (.step 35 (.sum 13 12 9679922080180898524986507995814201888330916983488) (.step 44 (.sum 13 12 9679922080180897891006516768860510310449814854336) (.step 49 (.sum 7 8 2693419956998848707163947888738) (.sum 25 14 8437865240536365501899509921621263993646328183134545686143680))))) (.step 35 (.step 36 (.step 48 (.sum 9 11 21331877976885530548344541596040461219086432) (.sum 5 8 255168518361416825473555979360)) (.step 48 (.sum 9 15 132660796210630333850402576199042891848830177577657351022688) (.sum 9 15 132660794675830345121271775082928867746911538516935594828480))) (.sum 13 14 3403767092212871485574135082310866794892070979886208146112))) (.sum 13 14 1568463198813319635395788742807819865121238338002112106176))) (.step 30 (.sum 15 14 23650845071333586848848926423221954170889790443121950644928) (.step 37 (.step 39 (.sum 13 12 4264049568416925095813877234826298920697384292038) (.step 38 (.step 39 (.sum 13 11 320316226618488963470843920526003765706406608) (.step 50 (.step 44 (.sum 7 9 33635468550112049524018999192128208) (.step 39 (.sum 13 10 170794563936209472137359954729629343963236) (.sum 11 10 5348160812035121041500917784585114041028))) (.step 22 (.sum 5 11 59655620630035237144343349083855609387728) (.step 44 (.sum 19 14 120681142481998297997781047035225519055902648296603482192592) (.sum 13 14 869239914278595531540647379685713930122742229251447352016))))) (.sum 145 15 38174867319620944096724904058812237311204036915021199434953722885199124974338))) (.step 38 (.step 31 (.sum 17 14 65148584992252574395271802409671519778798615715459091665616) (.step 36 (.sum 9 13 667681053078913680906879578881135323323331987176144) (.step 50 (.sum 5 9 2275681328965578058772325608184528) (.step 39 (.sum 8 12 20428983258432931170859143214561776095588829888) (.step 39 (.sum 8 11 2493772370414176168317766505683741847455424) (.step 22 (.sum 5 11 59655620630035237144343349083855609387728) (.step 44 (.step 42 (.sum 9 13 667848199075071959733044728679215382051788048632528) (.step 39 (.sum 13 12 4905518918592034685550639484188726374243379602112) (.sum 23 11 311328039011720104616587584930421489570846466752))) (.step 39 (.step 42 (.sum 85 14 79817954555335771488033209915721095156725511663453685952814501964496) (.sum 13 12 4905518918592034685550639484188726374243379602112)) (.sum 9 9 356618900275778005794127249467538112))))))))) (.sum 13 11 844450602528584872992969256340389174315217600))))) (.sum 2 3 4582442076)))))) (.sum 60 9 1188333518231681254058386490922434183826178))
  ⟨⟨⟨⟨⟨v,⟨f6,a5⟩⟩,⟨f1,⟨p,d3⟩⟩⟩,⟨⟨f3,⟨M,q⟩⟩,⟨⟨a1,f8⟩,⟨N,c4⟩⟩⟩⟩,⟨⟨⟨a6,⟨B,b0⟩⟩,⟨L,⟨h,y⟩⟩⟩,⟨⟨a7,⟨I,d0⟩⟩,⟨⟨c1,n⟩,⟨g1,rowX63⟩⟩⟩⟩⟩,⟨⟨⟨⟨j,⟨K,b5⟩⟩,⟨c5,⟨U,b3⟩⟩⟩,⟨⟨D,⟨x,V⟩⟩,⟨⟨d7,d2⟩,⟨e3,e5⟩⟩⟩⟩,⟨⟨⟨plusadv12,⟨plusaug2,plusaug26⟩⟩,⟨⟨plusaug81,plusaug95⟩,⟨plusintA,plusintD⟩⟩⟩,⟨⟨plusred,⟨plustail1,plustail130⟩⟩,⟨⟨plustail131,plustail5⟩,⟨plustail51,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf y))) (.branch 25 (.branch 24 (.leaf g₁) (.leaf P)) (.branch 26 (.leaf rA) (.leaf rB))))))
  (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_25 row68_7)) (.branch 6 (.branch 5 row68_8 row68_4) (.branch 7 row68_18 row68_5))) (.branch 12 (.branch 10 (.branch 9 row68_17 row68_13) (.branch 11 row68_2 row68_3)) (.branch 14 (.branch 13 row68_30 row68_21) (.branch 15 row68_34 (.branch 16 row68_26 row68_0))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 row68_87 row68_98) (.branch 20 row68_1 row68_20)) (.branch 23 (.branch 22 row68_88 row68_15) (.branch 24 row68_113 row68_47))) (.branch 29 (.branch 27 (.branch 26 row68_174 row68_120) (.branch 28 row68_71 row68_14)) (.branch 31 (.branch 30 row68_24 row68_23) (.branch 32 row68_22 (.branch 33 row68_37 row68_56)))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 row68_118 row68_58) (.branch 37 row68_66 row68_74)) (.branch 40 (.branch 39 row68_82 row68_136) (.branch 41 row68_480 row68_45))) (.branch 46 (.branch 44 (.branch 43 row68_76 row68_52) (.branch 45 row68_137 row68_249)) (.branch 48 (.branch 47 row68_175 row68_361) (.branch 49 row68_126 (.branch 50 row68_561 row68_139))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 row68_297 row68_54) (.branch 54 row68_99 row68_12)) (.branch 57 (.branch 56 row68_16 row68_218) (.branch 58 row68_53 row68_77))) (.branch 63 (.branch 61 (.branch 60 row68_216 row68_481) (.branch 62 row68_46 row68_555)) (.branch 65 (.branch 64 row68_185 row68_186) (.branch 66 row68_298 (.branch 67 row68_482 row68_299)))))))
  (.step 27 (.step 24 (.step 46 (.step 58 (.sum 85 20 20652070954132548906219918828327303974119099405203873780234061073140004480483459204995976663098050) (.step 58 (.sum 337 22 1787381082764478536663063391762007289490432641713325384976697845307855252774498824643823043454179200888604418837801778882) (.sum 63 22 290240788584478261900615065973151368715744029834133823875100133272099521234467047194631970049180583164614))) (.step 52 (.sum 353 24 618596227764881845129161089069556192465986163254597634195384994480869876651847364677187814599655670355898876406439074776610862346944) (.step 52 (.sum 832 19 1535862226635507450698391187444970541229657644524855285354750310755733677811449664584969918875439241864072456898) (.step 52 (.sum 353 24 618596227764881845129161088342071520649249788176907149356299552275337194919889818282728822733984809813055218188131521134249311810240) (.step 64 (.sum 73 22 6403007084635934430619842817839066660306508473932989131606811978952071564868914266136304946344183180120768) (.sum 353 24 618596094725665832771964094724040307764544864980201009352326265325807997140903134320354033182095489427099593173282511010524528686786)))))) (.step 24 (.step 23 (.step 58 (.sum 169 22 495591238924806459344881045665459933217076047777320198298934395563286814411426678707088803950885792090076596120258) (.step 58 (.sum 169 22 495591238924809019404133372970578444834219303125135632735150625375123665392680068321482252969210920913685607288514) (.sum 113 22 105718845224066712511283281428572348112312359829458343714545584907098467509188549218161791905722149182047106754))) (.step 23 (.sum 333 22 1390971306544310126975919291292892915762461385987904963287303855864343821599134274551625237187988758949828976255781743298) (.sum 1429 19 66678167525296375272841682747545584550253145123872307987604709638881887039042708833956913791432258101336252295011010))) (.sum 547 20 453098098423298534673487074779735887286997194365697458112146663886587974346234345150430833232944024837349305421504))) (.step 24 (.step 42 (.step 48 (.step 58 (.sum 469 21 7337385483671466829481205792468104482214278867381812855406583775007560811548136220137700447416907859375448567873731266) (.step 58 (.sum 2281 24 16101479997756942054025627207680989826652196538742023199465789856648657047336418724825024984577376693830489168313156961145943812264848185153731071616706) (.sum 81 24 391164740787010499229427120153080423201815701802648618400924575969331474839459944788411578314308293807020286991843010))) (.step 52 (.sum 449 24 298297953217006637048989797996045367407163484585000702600243354391495495155683551213096434534668084487620698719824533549357441895600832) (.step 52 (.sum 225 24 19624032885900466113547216209401813954118746839791000279652701088322693606450972833964055592161282926495613327439316458699804352) (.step 52 (.sum 689 24 5649706569943592142427446742269566160027311212119182573937141772904822138312647866256383389820040256365321943063791838126548537596955759296) (.sum 155 24 2031112185824616377731867599545976137478565014478316163951726218562827897651476503612971540836254599829513850817461383335618))))) (.step 60 (.step 52 (.sum 113 25 163790086031809061529878422863298176173474587101468456318483653814616546159311150750146884446813670836796276582252609146325696) (.step 52 (.sum 337 25 106770534313778035534158429770578843080675313582866934807967450399898819278974598689850708459860283628088900709558379774216335096171645632) (.step 52 (.sum 903 25 5130053756846889141220835519107099759393739294187042162193173060603060724028894229708709140307182525900962435693783948877894155754529557903974580928) (.sum 41 23 950253653890501997806324320185757333950418572480266585254517775546713356927300237958073098298393202458306)))) (.step 60 (.step 45 (.step 57 (.sum 2 3 4800616130) (.step 57 (.step 61 (.sum 289 24 3394307742259511845694388974318405748127862604271919982597721177371716524624047169544057670797245760619760214220715771042235619012) (.step 61 (.sum 3585 26 17378237972619034871536902946609708017858154901751285001281209333398677423445073739210535108534865660221084949949956783273153878795043993019598287924097120800882783735492) (.sum 85 24 1605905372930597520930820053264530602380287607265832878856535194770136365754459609667760445124359213475777631186016964))) (.step 58 (.sum 2 3 4800620226) (.step 58 (.sum 113 25 163791260542470768495819844776854932769335023764904067642411717221416762431907181480384970566156768155790272060012930959523524) (.sum 2 2 2335858))))) (.step 52 (.sum 89 24 4624389565398636939049887864055516957864167723238403167284008523531234837223477100697531479755974672189289051909241540) (.step 52 (.sum 337 25 106770534314267650700207389048828667943598036840300284845315128951291714997585783349396240937962721572303050063143671502498209177798356676) (.step 52 (.sum 60 24 393268044536273212802691903315062247478712349688379524876446863698069998605801197108332408477797961920244835047108) (.step 57 (.sum 2 3 4800616130) (.step 57 (.step 65 (.sum 373 25 1219954157392909385355378711738805129748414029140964665584385253637930602756738822178638399411908996439830856599068333958109990228016629444) (.sum 119 24 4652421923079347166060970597495493589421441641118788516138809464310935349995956390825233329066038957835349535873313552068)) (.sum 125 23 112674251080620975142561821357085848071439780870763700681136548988599392571336982603706900781440268756923329372931780))))))) (.step 60 (.step 46 (.sum 157 25 438525348119494157660314644791026027838170645742048970016026547097828106879788649909750135700078240636579267781882183093180036804) (.step 52 (.sum 313 24 56565505793197952642059587454024421206651877177606921160583503433457330807333819692668709584840620740269447411019420595528158347968) (.step 52 (.sum 832 19 1535862226635507450698391187444970541229657644524855285354750310755733677811449664584969918875439241864072456898) (.step 52 (.sum 89 25 421448366107418487297055395591059496719207141310495569483869068858828144435658241952277434776410909150668923506175485011648) (.step 57 (.sum 41 23 950253653888764887017629504449069762643936964055077251092028438380939979979875098703133234550062439661250) (.step 57 (.step 65 (.sum 227 24 18598397072491150715021630236429959523055023940659937354810997117902589305672638745817541370097564415339343074553944457368922822) (.sum 119 24 4652421923079347166060970597495493589421441641118788516138809464310935349995956390825233329066038957835349535873313552068)) (.sum 125 23 112674251080620975142561821357085848071439780870763700681136548988599392571336982603706900781440268756923329372931780))))))) (.step 60 (.step 61 (.sum 2 2 2348152) (.step 61 (.step 64 (.sum 225 24 19624064895946926598887110426205853417969688671468589857606299565066888346521319356118252478376847664144082394718695510201260742) (.step 58 (.sum 897 25 4371540764471592032409980900544339585780282227489731729818963648212583152052913330100957495066839499776228453111022101529773362644967674498863116992) (.step 58 (.sum 113 25 163791260552630839821167703343485156012734899449212806419007505490510070599079769880167514691884027604696125697479190332457664) (.sum 1009 24 79939310743300617791086468051001052891753854930640099901918414401554084068950006350871396384082389954859494389336453552668381851361948755292864)))) (.sum 1345 26 149430791411345610880401731998746463898239465585378540234180838901713840611241325082431968854755961153777782215828905856298069191041228211115492832894606475968))) (.step 60 (.sum 337 25 106770534326298201264733651088270076578790635390308008990370670919648785425586922785270935290724344544162956598549227821016699247574139584) (.step 60 (.step 52 (.step 56 (.sum 405 25 8795366545699599920191207648073874785385190357998950874864822913947237484397841676042708202559357733884004629067958642295063960836627051200) (.step 56 (.sum 2 2 2327636) (.sum 2 2 2344048))) (.step 52 (.sum 113 25 163790086040209307609343229165759765426796590536571488356565169794241885220446961102222610411910139190183734027045116714808006) (.step 52 (.step 56 (.sum 903 25 5130053756846889141219290862903300486355819356400742003684573330641055212796964562146158551905291284121087067322382072638915903055764246663588201152) (.step 56 (.sum 2 2 2327636) (.sum 2 2 2344048))) (.step 56 (.sum 41 23 950253653888185850088064565870173905541776427913347473037865325992348854330733385618153279967285518728898) (.step 56 (.sum 2 2 2327636) (.sum 2 2 2344048)))))) (.step 60 (.step 58 (.step 52 (.sum 317 24 75752509267199250297603826078760532379205804122612926213729891062491378706633160679162137884884030422933004492351716429074976797376) (.step 52 (.sum 537 24 22649341496160697487801314171193157289465251173810233441363041582914967728294784320299154743803554773614527015374439824762903083088542406) (.step 52 (.sum 57 23 2070904979729542359688535802852300386679172395439896073089134600847673851644030856999559024935791653908200128) (.sum 41 23 950253653297483529643134257470742523528296556242028222660704493138558700182442068377172192359016088141506)))) (.step 58 (.sum 113 25 163791260633856003439936483995825409971286066423874931147990956233385933798924938479329472918705259981292361261397195336336064) (.sum 2 2 2344052))) (.step 52 (.sum 465 25 242216650411662084881082536969046986854137258122030271376436727856120007098445518829041111740820499297662576996131130968941066854313321054912) (.step 52 (.sum 113 23 12232939021469967238184299440734436624201149501256654615357429192494618308811856472962404218115752424615725138620096) (.step 52 (.step 64 (.sum 37 24 3762978446631584069413843114879318579593874656814312185060102353909238517062176272879705475080559116084216512) (.step 58 (.sum 256 25 111505863130419689399291479584365723658651110999420239945055807158037610097671347803158305030687329717101946745413632210555198347411136) (.step 58 (.sum 161 23 29510357218577865758287942425982440291977941950534335957402501223861698207486754846907229327229532673544254477889249984) (.sum 1021 25 82879747721366028334682268670561139430332349851705892260017181571623616779189871008042190921648396229604757897722202267394579224437751033729259623104)))) (.step 65 (.sum 35 23 29247126892462079876750214526459800841534486775587135001167306363455522270751320572685718066463568581314) (.sum 119 24 4652421923079347166060970597495493589421441641118788516138809464310935349995956390825233329066038957835349535873313552068))))))))))))) (.step 24 (.step 23 (.sum 113 20 7895790388365048573019853253535996080276827577150186009100220745770800918721518375677703956505945796) (.step 23 (.step 42 (.sum 333 22 1390971306544310126975919291292896459325036495534617797873454924055553733716439290711115042839592843822606705848660961986) (.sum 113 25 163790086110475590946681669827610190974156919232420348838072448851438738956932613432437045019614704884516725309041932511850178)) (.sum 1429 19 66678167525296375272841682747545584550253145123872307987604709638881887039042708833956913791432258101336252295011010))) (.sum 1771 24 65836595435277941588691896378769701152550575531580159471768556026855680412036631728104821397916335852731107519487872723729644221483734230467604750016))))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,a4⟩⟩,⟨⟨a0,j⟩,⟨d1,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨w,e2⟩⟩,⟨⟨b9,b0⟩,⟨b1,⟨b3,n⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,rowX63⟩,⟨p,L⟩⟩,⟨⟨d6,a3⟩,⟨c1,I⟩⟩⟩,⟨⟨⟨c,b4⟩,⟨A,b7⟩⟩,⟨⟨b2,B⟩,⟨J,⟨r,n3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,q⟩,⟨K,c0⟩⟩,⟨⟨F,d2⟩,⟨c9,e1⟩⟩⟩,⟨⟨⟨j8,n9⟩,⟨e9,r9⟩⟩,⟨⟨l9,q4⟩,⟨r7,⟨m4,score61⟩⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusadv12⟩,⟨plusaug18,plusaug20⟩⟩,⟨⟨plusaug23,plusaug40⟩,⟨plusaug41,plusaug42⟩⟩⟩,⟨⟨⟨pluscross67,pluslocal67⟩,⟨plusparA2,pluspolar62⟩⟩,⟨⟨plusrootb157,plusrootb158⟩,⟨plusrootb159,⟨plusrootb160,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree68NqFourthRoot_part59 {k l s a d o z i b yy R H T w g e m π₀ xr yr zz y g₁ zd P rB rC Pay rem67:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (G8:0≤ -2-k+xr+rB∨0≤ k-xr-rB)
 (e8:0≤ -H∨0≤ -1+H)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (t1:0≤ -2-R+T+2*g∨0≤ R-T-2*g)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (R9:0≤ -k-2*z+6*rB∨0≤ -4+k+2*z-6*rB)
 (m7:0≤ yy+g-rC)
 (R4:0≤ d-2*g₁+P)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (-4)-(5*R-1*T)∨0≤ (5*R-1*T)-(0))
 (pluscut4:0≤ (0)-(R-T)∨0≤ (R-T)-(4))
 (pluscut5:0≤ (R-T-rem67)-(0))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrlo:0≤ rem67)
 (bad62:7*k-4*l-6*s+2*a-1*d+4*o-2*z+33*i-9*b+7*P-6*R+9*H+2*T+7*w+1*Pay<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf zz)))) (.branch 25 (.branch 23 (.branch 22 (.leaf y) (.leaf g₁)) (.branch 24 (.leaf zd) (.leaf P))) (.branch 27 (.branch 26 (.leaf rB) (.leaf rC)) (.branch 28 (.leaf Pay) (.leaf rem67))))))
  (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_25 row68_7)) (.branch 6 (.branch 5 row68_9 row68_32) (.branch 7 row68_8 row68_4))) (.branch 12 (.branch 10 (.branch 9 row68_18 row68_5) (.branch 11 row68_13 row68_10)) (.branch 14 (.branch 13 row68_94 row68_2) (.branch 15 row68_3 (.branch 16 row68_149 row68_50))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 row68_145 row68_59) (.branch 20 row68_21 row68_0)) (.branch 23 (.branch 22 row68_87 row68_98) (.branch 24 row68_1 (.branch 25 row68_20 row68_39)))) (.branch 30 (.branch 28 (.branch 27 row68_15 row68_19) (.branch 29 row68_146 row68_438)) (.branch 32 (.branch 31 row68_321 row68_29) (.branch 33 row68_14 (.branch 34 row68_23 row68_171)))))) (.branch 52 (.branch 43 (.branch 39 (.branch 37 (.branch 36 row68_106 row68_64) (.branch 38 row68_82 row68_119)) (.branch 41 (.branch 40 row68_73 row68_41) (.branch 42 (.leaf (.le (.num 0) (.add (.sub (.add (.var 13) (.var 19)) (.var 20)) (.var 26)))) row68_771))) (.branch 47 (.branch 45 (.branch 44 row68_52 row68_122) (.branch 46 row68_275 row68_173)) (.branch 49 (.branch 48 row68_439 row68_84) (.branch 50 row68_591 (.branch 51 row68_594 row68_200))))) (.branch 61 (.branch 56 (.branch 54 (.branch 53 row68_201 row68_54) (.branch 55 row68_12 row68_16)) (.branch 58 (.branch 57 row68_31 row68_61) (.branch 59 row68_102 (.branch 60 row68_250 row68_255)))) (.branch 65 (.branch 63 (.branch 62 row68_83 row68_256) (.branch 64 row68_62 row68_46)) (.branch 67 (.branch 66 row68_57 row68_203) (.branch 68 row68_236 (.branch 69 row68_238 row68_778)))))))
  (.step 56 (.step 42 (.step 44 (.sum 37 20 4842776963232259502347219486368444807555278881138448342264991876415175677552231770203568838) (.step 61 (.sum 37 26 14325327257664468507785970000855255142489604272424627587768729017642659402854112313362885446623425896867093363891993286) (.sum 109 27 2286422232343043118549155502087476121692043530600368440112506170890390894499622889491196395993997465713631351960923792189356060742077124))) (.step 61 (.step 28 (.step 64 (.sum 168 26 701638753331672317204651073693202004578284191546967062712306239993849019049740580811214230045174671413079174762478856530934587688902336) (.step 64 (.sum 50 19 46827426458372354680066833521627812399536660724516500942757414789001738525433886707248832) (.sum 443 26 71843659265308459928381264385619566277614652727408539501928921672113172863324419476313614291957091447491748461038923135119240589821041343481868992))) (.step 28 (.step 60 (.step 64 (.sum 93 27 13865265852727893321722587830810124062266586255405236153455856886556846174881710084567795809559744045560446391932312348394031367583424) (.step 64 (.sum 841 24 3846209990231719444953823158086183726836727768438809241737897365328730645752578102724872339794493352395791543472415842927231303415696371367616) (.sum 3989 26 733730281619309016588723387455923095979090984600225609183417126304087506765847157979330624895145040506909662582983220632395357159539940413425488022107577987570548582314688))) (.sum 1132 27 2135994386564432934798328761529223979203719568060620828259222244865032341339807642524211149937871807382553689101929242073267918421441439689834473696328995446804160)) (.step 64 (.sum 168 26 701638753460661614386343331671591019302912014090777293224587304472080834047396370639627707711190333092499817001482989128593967376129728) (.step 64 (.sum 2844 24 15577165041138385737675871229829805666929690205975870830462326365397277077471685837497720569849990048352355388826439615190121992126116623976929446976548544) (.step 46 (.sum 466 24 1493581766313930266101922566185217648401853931451371743785570485232096089179064787086023471618016236087022532590284774119932826756904640) (.sum 1477 25 2455594857496603475243167709224686322125159833165314187051794311310293339096370212060881528985820866958932281330194188184562288416516066130425566511780550)))))) (.step 28 (.sum 1717 25 162840733596733065788120733650152777280665236198441458213389499925700459943452001641844212293223625193279748695599287339575916101709283293382855998127104704) (.step 28 (.sum 1045 26 628204953190650914254518889554409313193669716113967739924288970546979273178559693583233867324633046826841440613632946345382775536962313556072846205915984576) (.sum 7409 25 1149598030587687945530922973082486621447629018887201530090274553064798526958178471429182527519625389262799992355788313942138856013824219626782051173218833839078301424683718))))) (.step 28 (.step 63 (.sum 2 2 2357038) (.step 63 (.sum 61 25 61471389532162275277463170818435584180626673231111346594336536958200705493581580506831851529222643174091870562400129732) (.step 63 (.sum 86 24 4855661418905617944049046975956625779770088259347905471263270846997833075832686551442821663272200543668543318383059654) (.step 63 (.sum 81 24 669284476986136188109819743189762255018408246263668746464636017698566243194570671244072144328129388848315021706746564) (.step 63 (.sum 104 25 22364246031998110538679208178151162009664415465774881298807620379117261152231643121117492527313037359496620420550517191727812) (.step 63 (.sum 3 3 10861549272) (.sum 380 27 198633999094773949001996690790481320631242497825498966370511060632066215517543761076359648714569037817782382973076256662100333474328601593023870245572))))))) (.step 28 (.step 61 (.step 63 (.sum 2 2 2357038) (.step 63 (.sum 1324 27 413929726551473568449533078690937242031915630780332131412369380976326888159777613073830522560560661713509358608857711775519338211156287012115559707167841068632835780) (.step 63 (.step 64 (.sum 2 2 2360446) (.step 64 (.sum 19 20 8973000973696536929942690043263819659023734195125150533178207864255302985238598554310) (.step 44 (.sum 6 9 10023420503978123439157941216109256) (.sum 76 24 282811645218596225343484121890265508227847005798255498671575579102158514409285487898541498950202777848806426420392646)))) (.step 63 (.step 60 (.sum 93 24 16053860526719631792891066423781246805675379307643958441867803256119220851203400281605734178403684628297089561058079428) (.sum 557 27 5065856156823934034761100664443123327048658843869627672318732087578761416091830619779552014081897842792131431788613937426876875936941691489471921894261444)) (.step 63 (.step 44 (.sum 3 3 10859398232) (.step 64 (.sum 133 25 14980338110294730566133894351975038585537336953795402607572081810399087382849117343673261911951240429175956247388152322920276676) (.step 64 (.sum 19 20 8973000973696536929942690043263819659023734195125150533178207864255302985238598554310) (.sum 89 24 10684495094941800000424854501811184792069174936076484481160388846750530132016976867446814903751313457049503509063576262)))) (.step 63 (.sum 3 3 10861549272) (.sum 557 27 5065856157372598271451921531463681102703565930314411973307661189070117885153933142031722770601791574852302037289915355055973696973741581022039986211717828))))))) (.sum 109 27 2286422232343052351443847682045255083733493675791327580098393070794617492412821267856775681615485325818193451232923359827928207146443460)) (.step 63 (.sum 2 2 2357038) (.step 63 (.step 61 (.sum 1324 26 305308344853038826804378517274381753003564189668848202275330599968698366287932970704041263757661978786063852989928852686555738978089897213884981386755094677188) (.sum 37 24 9979325596455884563799075476842969539831065033295805370728155186075840385452725587034931358528588076177027782)) (.step 63 (.step 61 (.step 64 (.sum 2 2 2360446) (.step 64 (.sum 19 20 8973000973696536929942690043263819659023734195125150533178207864255302985238598554310) (.step 58 (.sum 2 2 2336558) (.step 58 (.sum 19 20 8973000948502394076995909002132916908729846460893783812362534443531883899091770024646) (.step 58 (.sum 289 21 892125529787624076228365081573513667714861081927973482030080516290712813779584959450270812637782390659193578531526) (.sum 37 21 183483133670828901592396223457056619772437869084152637118926988467181883712934720185122301729478)))))) (.step 25 (.sum 2107 27 103075098790398671994620282834551974278743682089339320362891923635537176919916934618028813682919792538841786347342876422268955767693992550488992735902975380888238331314884) (.step 64 (.sum 2 2 2360446) (.step 64 (.step 58 (.sum 2 2 2336558) (.step 58 (.sum 145 26 33719904712297775391981485805708580484629110844221137064182413990877778173685454897536314350712554037627826307757601317227301249287876) (.step 58 (.sum 463 27 33789801518697489526622944939630069117013691963400976716737860259888028873941282348016696400428750617959658922634682686941849064567602742124208951584450) (.sum 73 26 625829904173363764406775983478940589704645868355133682307176083690671327789858107126135393774349346871714207565817386153666244)))) (.step 58 (.sum 2 2 2336558) (.step 58 (.sum 1233 27 49605974012657465791845116411701604654835788843692815475680831435440784249988341230849256074780199836388485950005195955118156403199693529381236595413572235444811460) (.step 58 (.sum 463 27 33789801518697489526622944939630069117013691963400976716737860259888028873941282348016696400428750617959658922634682686941849064567602742124208951584450) (.sum 617 27 380217697405219789708637960969833902758671640303122717348167850103766680915413568921958544015052902500518337916936882317535246472985031546651427466362351300)))))))) (.step 63 (.step 61 (.step 60 (.sum 533 25 10410711341499696365432280498550759320221793823350122635635735545099972355239229602835530729025895226277622520528098935930203978984724304122564) (.sum 617 26 114616422731655953850174245745167814143042530907697020743671074936339552993414562757257239361242132446974090570502528639370765312615997198280430748356)) (.sum 433 27 27395688413786301778516505369758382132469266486066643370935370714426864014521484467691940328341741507372323546552795177584364631083157068246205572846276)) (.step 63 (.step 61 (.step 44 (.sum 3 3 10859398232) (.step 64 (.sum 133 24 109994258916050359539259271928426384105356885682491524659108945467534680526089122913546025354353716302417886593674517930692) (.step 64 (.sum 19 20 8973000973696536929942690043263819659023734195125150533178207864255302985238598554310) (.sum 89 25 973742144972615884896316786524225093959087555688666964268865547428019470406898197056671118715028555642856692639683273522884)))) (.step 25 (.sum 2107 27 103075098790398671994620282834551974278743682089339320362891923635537176919916934618028813682919792538841786347342876422268955767693992550488992735902975380888238331314884) (.step 58 (.sum 2 2 2336558) (.step 58 (.sum 1233 27 49605974012626763440529095422685991048010325545649413090450634953339334123293496458034610011615014133006761701239984270106822981419094822313906104886261376965867204) (.step 58 (.sum 463 27 33789801518697489526622944939630069117013691963400976716737860259888028873941282348016696400428750617959658922634682686941849064567602742124208951584450) (.sum 617 27 380217697404292541031608532534240671042826185351334093982158479663180200639635083471843759301024852357871446740479473555779949326720964670991107559603957444)))))) (.step 63 (.sum 3 3 10861549272) (.step 61 (.sum 309 26 1913613581503081041456667649848955204181874304055210335351959213246657931216053994419574887707033750268287704423986593321278683083119953564356) (.step 25 (.sum 2366 26 501550346075845073448504165984642090223174429646785357601703366271412168698792656031492015211112241216986108576487016039264948349891420470862054283755703834068509380) (.sum 195 27 8452120269368050014639852388512401884466679402230771424268438191756292856762357755352560230222634054397789849732449424489828203302608076135108))))))))))))
  ⟨⟨⟨⟨⟨⟨L,F⟩,⟨c2,j⟩⟩,⟨⟨c3,d4⟩,⟨b2,d9⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨a9,h⟩⟩,⟨⟨Q,p⟩,⟨e7,⟨I,a5⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,k1⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,⟨b8,a8⟩⟩⟩⟩,⟨⟨⟨t,c1⟩,⟨c,c0⟩⟩,⟨⟨D,b1⟩,⟨a7,⟨n,E⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨d8,M⟩,⟨Xh,e5⟩⟩,⟨⟨W,U⟩,⟨v,G8⟩⟩⟩,⟨⟨⟨e8,d7⟩,⟨t1,m4⟩⟩,⟨⟨R9,m7⟩,⟨R4,⟨U4,old62⟩⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusadv12⟩,⟨plusaug20,plusaug23⟩⟩,⟨⟨plusaug24,plusaug8⟩,⟨plusboost63,⟨pluscross67,pluscut3⟩⟩⟩⟩,⟨⟨⟨pluscut4,pluscut5⟩,⟨plusone62,plusparA2⟩⟩,⟨⟨pluspolar62,plusrcap⟩,⟨plusrhi,⟨plusrlo,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree68fourM_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA restM:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (q0:0≤ s)
 (f:0≤ yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (B:0≤ -s∨0≤ -4*s-4*yy+π₀∨0≤ -4*s+2*d-o-4*T)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -xr∨0≤ -yr)
 (c9:0≤ uu-zz)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (b4:0≤ -R-T+v+rA)
 (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (g0:0≤ R-T-rA)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (h9:0≤ -k-2*z+R-T∨0≤ -4+k+2*z-R+T)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug211:0≤ -(xr+uu-restM+(-2)*(zz))+(-8)∨0≤ (xr+uu-restM+(-2)*(zz))-(0))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (pluscut32:0≤ (-12)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(-8))
 (pluscut43:0≤ (-4)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(0))
 (plushirestM:0≤ 4-restM)
 (pluslorestM:0≤ restM)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusred:0≤ -g)
 (bad62:10*k-7*s+7*a+4*d-2*o-15*z+46*i-27*b+7*R+34*H+2*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf restM))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_7)) (.branch 4 row68_9 (.branch 5 row68_8 row68_4))) (.branch 9 (.branch 7 row68_18 (.branch 8 row68_5 row68_17)) (.branch 11 (.branch 10 row68_13 row68_10) (.branch 12 row68_2 row68_3)))) (.branch 20 (.branch 16 (.branch 14 row68_33 (.branch 15 row68_26 row68_59)) (.branch 18 (.branch 17 row68_0 row68_35) (.branch 19 row68_1 row68_36))) (.branch 23 (.branch 21 row68_39 (.branch 22 row68_15 row68_19)) (.branch 25 (.branch 24 row68_95 row68_207) (.branch 26 row68_81 row68_29))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 row68_14 (.branch 29 row68_24 row68_22)) (.branch 32 (.branch 31 row68_40 row68_28) (.branch 33 row68_37 row68_56))) (.branch 37 (.branch 35 row68_70 (.branch 36 row68_474 row68_86)) (.branch 39 (.branch 38 row68_168 row68_131) (.branch 40 row68_117 row68_333)))) (.branch 48 (.branch 44 (.branch 42 row68_156 (.branch 43 row68_262 row68_219)) (.branch 46 (.branch 45 row68_302 row68_12) (.branch 47 row68_16 row68_31))) (.branch 51 (.branch 49 row68_431 (.branch 50 row68_270 row68_234)) (.branch 53 (.branch 52 row68_21 row68_62) (.branch 54 row68_147 row68_254))))))
  (.step 33 (.step 47 (.step 41 (.sum 4321 22 6027482613432652548490195634246318242682931291755747586877085772128128690279925743019242289593792899839639383170305385284537506684507867034503876) (.step 44 (.sum 4105 22 1363698552702070207669451814537926143962545449509596501928588539200819647878683878199165609124474268361119834998032073672585467342592352568468160) (.step 39 (.sum 27561 23 95965542547692948962511159539066143309695658155059220402091396169330837250827509892564471344014037946219301670783069907094424301557410535230266852509704104518782301489860) (.step 23 (.sum 185 18 2558180777492188830364711683160352076528937196182403763402069079617428339978588461044573762240) (.step 23 (.sum 97 14 262049108351513423213604816304348734799283112477812059937476403405504) (.sum 97 17 256801619959922640768720150856562934452629118481706140722541142902005332325562458816)))))) (.step 39 (.step 41 (.step 23 (.sum 17 13 5386082342130569917799360615921988723222389599938511558) (.step 23 (.step 49 (.sum 16645 21 284120945681094911985650269935730720818034414034810741721470680820970431498864484963169801078203696969306624045313221453866209607977794409235126450886) (.sum 8133 22 720520082934013306615645076518542978028795250191376358489744791916573421356420974328563399627208090352320457693983018543453656376489132225612006914758)) (.step 49 (.sum 13 16 657652417990998241519285846222809459253479956468018031511708293830) (.sum 8133 22 720520082934013306615645076518542978028795250191376358489744791916573421356420974328563399627208090352320457693983018543453656376489132225612006914758)))) (.step 23 (.sum 185 22 3294962640616429305670763912976598351455854585183241634050512156637714829795188362859766810348603944405159472306884) (.step 23 (.sum 135 18 9552850027006069791902732084400929529394082054221694821883911203269326743145360838087961284) (.sum 135 21 25236791231973677208064228200577179711174290479255824909649663285341440615893872204427834349661638087961284)))) (.step 34 (.step 23 (.sum 185 18 2558180778622482875998323578664671441395987220433286046903028491425766407219665771684890327748) (.step 23 (.sum 97 14 262062330468431169775967884555002288315398030439121758558714471758532) (.sum 97 17 256814577306219817003649643148415358523219904210653860654959955878800747232418183876))) (.step 23 (.sum 185 21 17392291633798175091753586201261600429537619690915571811756722895257939081367448903814429137158986015324637892) (.step 23 (.step 41 (.sum 7 14 282522910548388135362491180381137397853619937598151366) (.sum 97 14 262062330468432061370732256272632178154819532244540522317952307018436)) (.step 41 (.sum 7 17 104051336195940316204195044997929589515035387208588446512188398278) (.sum 97 17 256814577306220690744381976841353400736117375098889041672714153492765070940671425220))))))) (.step 47 (.step 23 (.step 49 (.step 42 (.sum 271 17 13670424806016034834787640855218341954697060835103556847172727650422066746855993891644539588) (.step 41 (.sum 201 15 1201977488668409821444671293954909816201155254783212906503962995886470690968266) (.sum 921 16 8843231338000804872887773548094314383834840263598766622629576507546456291225698174213096665792))) (.step 41 (.sum 121 15 986684195416539412075389676992983794166112208079466839266527707490553322180) (.sum 39 18 3069565527741745553588601720708050794835003102411460054455507935136511222900321984))) (.step 23 (.step 49 (.step 41 (.sum 61 17 153632994875795221216369067885358125559328769962158628848175280697691719674407620) (.sum 81 17 14353477028930131596772570674550765725010155518300312331580265311413885686402581184)) (.step 41 (.sum 61 17 153620055837371062690589237407941737863023210837127743399589590977677411897629380) (.sum 273 16 34617808037536826673676993471044230583366342090372743121512662137415361305617418347200))) (.step 41 (.step 49 (.sum 109 17 2848243895979998311686076104063680067850616762524665104163069356946864686493262224068) (.sum 57 19 176814647786547015317858208628523749804164955442875567930062620949512279936552136160873156)) (.step 49 (.sum 365 17 1305997663360676914533549307795816347423455176296038778313812995678412289951302477230859879104) (.sum 273 18 2705358182394974337931644917675176157815538663648745618172888229237747203581932617541126615655104))))) (.step 23 (.step 34 (.step 41 (.step 52 (.sum 2 2 2311964) (.step 52 (.sum 217 15 6443460706715424408257196235706086313385807223604430250226496154843187974249156) (.step 52 (.step 20 (.sum 7 11 404056143644194943631318464655918405365442) (.sum 11 11 70777135046239381238184194846264375073444546)) (.step 52 (.sum 5 7 75667969235898209112939206) (.step 52 (.sum 3 4 32712321874638) (.step 52 (.sum 3 4 32728706840272) (.sum 5 7 75675216751913310159887046))))))) (.sum 185 18 2558180778622482876015859084664365771251484576074924633550974854412189880286361497512327312068)) (.sum 209 22 42689979222088466517615723909684041862519994536435138838983690652260226738839266368072333944636500698981005130468038)) (.step 23 (.step 41 (.step 52 (.sum 2 2 2311964) (.step 52 (.step 49 (.sum 109 17 2848094842247775219111443316833037989625208635698724059020145115249836660391779265220) (.sum 125 17 25488283346245189656763850260645322256440961176336333488583923168950073131605780351684)) (.step 52 (.step 20 (.step 34 (.sum 7 11 404056143644194943631318464655918405365442) (.sum 17 17 348911536132328816647994043937541261925055759510973506397522222305289922)) (.step 34 (.sum 11 11 70777135046239381238184194846264375073444546) (.sum 9 16 1441733911090908539337751131040424453996794525554991718449013442))) (.step 52 (.sum 5 7 75667969235898209112939206) (.step 52 (.step 34 (.sum 3 4 32712321874638) (.step 39 (.sum 5 7 38774481324875448643527366) (.sum 7 14 282522910548388135362491180381137397853619937598151366))) (.step 52 (.sum 3 4 32728706840272) (.sum 5 7 75675216751913310159887046))))))) (.sum 97 14 262062330468432539986354438762264241912353433570790940128286403900100)) (.step 34 (.step 41 (.step 52 (.sum 2 2 2311964) (.step 52 (.step 49 (.sum 229 17 752710460060645512522085263232663249874000517981498156616108913482024108942829361590852292) (.sum 137 19 2174421825618647077131766890264345225105261300771342148020719178106459904399621968047138724809412)) (.step 52 (.step 20 (.sum 7 11 404056143644194943631318464655918405365442) (.sum 11 11 70777135046239381238184194846264375073444546)) (.step 52 (.sum 5 7 75667969235898209112939206) (.step 52 (.sum 3 4 32712321874638) (.step 52 (.sum 3 4 32728706840272) (.sum 5 7 75675216751913310159887046))))))) (.sum 97 17 256814577306221159775808520445629598065363212841764673142807740974531840825186235076)) (.step 39 (.step 41 (.step 49 (.sum 5 10 11862510186795334503196898094385491664) (.sum 3869 22 120768395454522463721071841111447660923333336435801528553649308553441621276469898414758845287312844186504528954266007923289382900384784047059654)) (.sum 97 17 256814577306221159775808520445629598065363212841764673142807740974531840825186235076)) (.step 41 (.sum 7 17 104051336195940316204195044997929589515035387208588446512188398278) (.sum 97 17 256814577306220690744381976841353400736117375098889041672714153492765070940671425220))))))))
  ⟨⟨⟨⟨⟨w,⟨D,j⟩⟩,⟨c6,⟨e0,y⟩⟩⟩,⟨⟨f7,⟨t,p9⟩⟩,⟨⟨f3,C⟩,⟨d6,r⟩⟩⟩⟩,⟨⟨⟨b6,⟨x,q0⟩⟩,⟨⟨f,J⟩,⟨u,b7⟩⟩⟩,⟨⟨S,⟨h6,c1⟩⟩,⟨⟨n,B⟩,⟨rowX63,I⟩⟩⟩⟩⟩,⟨⟨⟨⟨a0,⟨A,c0⟩⟩,⟨⟨N,k6⟩,⟨e4,h7⟩⟩⟩,⟨⟨Q,⟨c9,a5⟩⟩,⟨⟨f4,b4⟩,⟨d0,g0⟩⟩⟩⟩,⟨⟨⟨e7,⟨h9,score62⟩⟩,⟨⟨plusaug211,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨pluscut32,⟨pluscut43,plushirestM⟩⟩,⟨⟨pluslorestM,plusone62⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part58 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf zz) (.branch 22 (.leaf y) (.leaf g₁))) (.branch 25 (.branch 24 (.leaf zd) (.leaf P)) (.branch 26 (.leaf rA) (.leaf rB))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_27) (.branch 3 row68_11 row68_7)) (.branch 6 (.branch 5 row68_4 row68_5) (.branch 7 row68_17 row68_13))) (.branch 12 (.branch 10 (.branch 9 row68_10 row68_2) (.branch 11 row68_3 row68_149)) (.branch 14 (.branch 13 row68_50 row68_145) (.branch 15 row68_26 row68_21)))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 row68_0 row68_87) (.branch 19 row68_98 row68_1)) (.branch 22 (.branch 21 row68_36 row68_20) (.branch 23 row68_39 row68_15))) (.branch 28 (.branch 26 (.branch 25 row68_19 row68_47) (.branch 27 row68_146 row68_325)) (.branch 30 (.branch 29 row68_321 row68_14) (.branch 31 row68_24 row68_23))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 row68_171 row68_244) (.branch 35 row68_121 row68_118)) (.branch 38 (.branch 37 row68_292 row68_315) (.branch 39 row68_82 row68_136))) (.branch 44 (.branch 42 (.branch 41 row68_41 row68_170) (.branch 43 row68_147 row68_52)) (.branch 46 (.branch 45 row68_137 row68_564) (.branch 47 row68_232 row68_484)))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 row68_264 row68_563) (.branch 51 row68_251 row68_139)) (.branch 54 (.branch 53 row68_297 row68_99) (.branch 55 row68_12 row68_16))) (.branch 60 (.branch 58 (.branch 57 row68_67 row68_300) (.branch 59 row68_362 row68_78)) (.branch 62 (.branch 61 row68_62 row68_46) (.branch 63 row68_57 (.branch 64 row68_184 row68_299)))))))
  (.step 61 (.step 60 (.sum 2 2 2344750) (.step 60 (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.step 59 (.sum 401 16 40425227665207594661661631058153905010424956481450563804655039348629548773875363034639040) (.sum 113 19 39834548023043822420265537069952658111231505632772825665536721807961408811133712771055725908678)) (.sum 541 22 91716904143940366264854309928555558699557997618379277858482880908074989940082305224076136956399240316879525611936062338351808))) (.step 60 (.sum 2 2 2348152) (.step 60 (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.sum 201 19 5766052278499920767327624631429880043828079507734533826474410346105076376612786196774774984801880768) (.sum 7753 24 195098228899714390685935522171870538843532989933568746963725414916718350050954608207080803761390069454733436425074478558161279113772000604049245762110996883236068032))) (.step 60 (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.step 47 (.step 59 (.sum 401 16 40425227665207594661661631058153905010424956481450563804655039348629548773875363034639040) (.sum 769 22 113946627356155208628958027833217230186720595838307640051737368556897320326165438511983124088664493525289724267113005970024053450)) (.step 59 (.sum 401 16 40425227665207594661661631058153905010424956481450563804655039348629548773875363034639040) (.sum 933 19 7571994868476593895835707963906420892356170651424053624023752999530246576681394404376800382891790787977952496326))) (.step 56 (.sum 49057 20 498817655224764146452127133594807986920973345482756013232464852154757003796264786187132037365308706100411339537355747483744298349868075455739586563476160) (.sum 5161 22 420203634733806393376408306309618248196703586647530109382176365509655565225774107843182520060086078849657243336239183560621801802100281322157963974)))) (.step 60 (.sum 3 4 33192733165260) (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.sum 401 18 6816181292933167253473471488369711414005478614076415093783394352481128634358803463768403478087150272) (.sum 10421 23 28760729672656273456852387403146124625542539998776825807074499264866204549155413987690814529676872572487934332723766976349868632348819691063961161431023255124674))))))))) (.step 61 (.step 56 (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.step 22 (.sum 457 20 11554104021102764131910303675081950693240115109955392867182084500685074442583325703845777315638266454244204762816) (.step 25 (.sum 361 20 93168550268738881210997713406725233833822679580955368886228375150002483422731691030714957737986505740746646208) (.step 25 (.sum 1058 20 210198081731267488081108468308475898258307099225080384933714433131665941664697683991579157145765678960211603030611190464) (.sum 991 20 60645505554732421971703811808472614186674183216689493495908726582981173335642062093319028612523765421762369016720306880)))) (.sum 49057 20 498817655224764146452127133594807986920973345482756013232464852154757003796264786187132037365308706100411339537355747483744298349868075455739586563476160))) (.step 22 (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.step 43 (.sum 585 23 114666222435422081569403518642613087026531902274188576964520784583999088088462021268079424327046608601542670096632422981711658178244) (.sum 337 18 240293231179200319004197776376829035692061322753296628472119292479477743621938525088282784297253568)) (.sum 413 20 1363596128334861630007166113687329831305464757228333418901170665794949930207922928296895072788780083797561824964))) (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.sum 557 24 62596040476674847469028878402626333378867079301947477836927889082198038796393835389465582114026907751584915998035123342510022594456059584) (.sum 1467 25 1014543427288628967904939916695736938002338929818716773153584059674619442468687135301662484912041661001035791249777328320476840928871978258035174465594052))))) (.step 22 (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.step 59 (.sum 401 16 40425227665207594661661631058153905010424956481450563804655039348629548773875363034639040) (.step 56 (.sum 457 20 11554104021102764131910303675081950693240115109955392867182084500685074442583325703845777315638266454244204762816) (.step 60 (.sum 2 2 2344750) (.step 60 (.sum 1245 23 7025315815606135322942632436122886863944071482881117951733171920648923943220068046512971930541227842683789446714392277373225204001680318148) (.step 60 (.step 46 (.step 57 (.sum 3041 23 6482386654344346675720395501200922497539907365660759884067662395852166874724032310466897249199173874864446882823436599930539277703121120407103935172) (.step 57 (.step 58 (.sum 749 24 38540284851731306420267289703726170159174033260227581881925485665455958085391020357746687413418593303533881901187912952116613367957839375042) (.step 58 (.sum 2 2 2335858) (.sum 145 23 5396408807624062396221933379165159198629445217032901608657395436151608524636834719551102988136465047259901248334189252))) (.sum 557 23 109745574366827479098895505509026569613937204373887370607818902129634380398381848562787834613855016280833293648638605204171812690624))) (.sum 2731 24 2162498925171862301794572476233593805092614383579691674873669630524314174329755677078921027751704768528171174307885847086023431611903417347711657590012612)) (.step 60 (.sum 5 7 39070043443992402286269150) (.step 60 (.step 46 (.step 57 (.sum 3041 23 6482386654344346675720395501200922497539907365660759884067662395852166874724032310466897249199173874864446882823436599930539277703121120407103935172) (.step 57 (.step 58 (.sum 749 24 38540284851731306420267289703726170159174033260227581881925485665455958085391020357746687413418593303533881901187912952116613367957839375042) (.step 58 (.sum 2 2 2335858) (.sum 397 20 260812800254886563805890882367269925813180168109900701734251994559990077350153012090103939870609047539215091396))) (.sum 557 23 109745574366827479098895505509026569613937204373887370607818902129634380398381848562787834613855016280833293648638605204171812690624))) (.sum 2731 24 2162498925171862301794572476233593805092614383579691674873669630524314174329755677078921027751704768528171174307885847086023431611903417347711657590012612)) (.step 60 (.sum 3 4 33192733165260) (.sum 2 4 9831677273822))))))))) (.sum 17585 25 1190760645476421035915944122602403180124337482145100925172990373489007996442904713108846820109315426204179112926114521548073184190580186558142109661249705088698912603542436691497668))) (.step 26 (.sum 401 16 40423833751623503310625684283104942405715757428860325844861639304180262576788629141269184) (.step 26 (.step 59 (.sum 401 16 40425227665207594661661631058153905010424956481450563804655039348629548773875363034639040) (.step 56 (.sum 913 20 11634267997544557213836961159466045974755110562643664673896913360716041320451814197185938558980069266881206710334495424) (.sum 5 8 388748712287569197429658575556))) (.sum 39759 24 20176674283727912604400571862179182738714571582061867511402873756273502111793133662420272707415551937535584797608527076978808917247397079635854229564333293494673279496336958882091716))))))
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,a4⟩⟩,⟨⟨j,N⟩,⟨d4,a9⟩⟩⟩,⟨⟨⟨Q,w⟩,⟨e2,b9⟩⟩,⟨⟨b0,b1⟩,⟨b3,a1⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,p⟩⟩,⟨⟨s3,L⟩,⟨d6,a3⟩⟩⟩,⟨⟨⟨b8,I⟩,⟨c,b4⟩⟩,⟨⟨A,b7⟩,⟨b2,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c8,r⟩,⟨n3,C⟩⟩,⟨⟨K,c0⟩,⟨F,d2⟩⟩⟩,⟨⟨⟨e0,e1⟩,⟨j8,n9⟩⟩,⟨⟨e9,q2⟩,⟨r9,q4⟩⟩⟩⟩,⟨⟨⟨⟨r7,m4⟩,⟨old62,score61⟩⟩,⟨⟨score62,plusaug18⟩,⟨plusaug20,plusaug23⟩⟩⟩,⟨⟨⟨plusaug31,plusaug41⟩,⟨plusaug42,plusaug89⟩⟩,⟨⟨plusone62,plusparA2⟩,⟨pluspolar62,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem tree_g61_sub2 {k l s a d o z i b yy R H T v g e m xr yr rA : ℤ}
  (B : 0≤ k-2*a-4*R+4*H-2*xr) (G : 0≤ 2*a+2*i+4*R+m) (J : 0≤ H)
  (K : 0≤ l-2*s+o) (L : 0≤ -k+2*a+4*R-4*H+2*xr) (M : 0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
  (Q : 0≤ 2-rA) (V : 0≤ 2*o+4*g-m) (W : 0≤ 2*o+4*g-3*m)
  (a1 : 0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (a2 : 0≤ -xr∨0≤ -yr) (a5 : 0≤ -g∨0≤ -yy)
  (a6 : 0≤ -yy-R+T+g+rA∨0≤ -4+yy+R-T-g-rA) (a7 : 0≤ -i+e) (a9 : 0≤ g)
  (b1 : 0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b) (b2 : 0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v) (b5 : 0≤ -4*yy+4*g-xr∨0≤ -4+4*yy-4*g+xr)
  (c1 : 0≤ -l-o+2*i-2*g+2*m) (c2 : 0≤ l+2*a-o+4*R-2*g+2*yr) (c4 : 0≤ -1-d∨0≤ d)
  (c7 : 0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr) (c8 : 0≤ -H) (d1 : 0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
  (d3 : 0≤ m) (d5 : 0≤ -2*l+4*i+3*m) (d8 : 0≤ a)
  (d9 : 0≤ s) (e0 : 0≤ -2*d+o) (h : 0≤ 2-R-T+2*v)
  (ha_z : 0 ≤ -a + z ∨ 0 ≤ -2 + a - z) (hbi : 0 ≤ i - b) (hd_int : 0 ≤ -d ∨ 0 ≤ -1 + d)
  (hg_int : 0 ≤ -g ∨ 0 ≤ -1 + g) (hgoal : 253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v ≤ -1) (hi1 : 0 ≤ 1 - i)
  (hi_int : 0 ≤ -i ∨ 0 ≤ -1 + i) (hla_eq2 : 0 ≤ -yy - R + g + T ∨ 0 ≤ l + o + 2*g + 2*T) (hla_le : 0 ≤ -l - o - 2*yy - 2*R ∧ 0 ≤ -yy - R + g + T ∨ 0 ≤ -l - o - 2*g - 2*T ∧ 0 ≤ yy + R - g - T)
  (ho_n1 : 0 ≤ -1 - o ∨ 0 ≤ o) (hr33a : 0 ≤ -b ∨ 0 ≤ -1 + a ∨ 0 ≤ -1 + k + 2*i - m) (hrA0 : 0 ≤ rA)
  (hr_int : 0 ≤ -R ∨ 0 ≤ -1 + R) (hr_n1 : 0 ≤ -1 - R ∨ 0 ≤ R) (hs_int : 0 ≤ -s ∨ 0 ≤ -1 + s)
  (hxr_n : 0 ≤ -1 - xr ∨ 0 ≤ xr) (hyy_int : 0 ≤ -yy ∨ 0 ≤ -1 + yy) (hz0 : 0 ≤ z)
  (j : 0≤ 1+2*d-o) (p : 0≤ yy) (r : 0≤ k+3*i+T)
  (t : 0≤ -R-T+2*v+rA) (w : 0≤ k+2*i-m) (x : 0≤ -d+o-z+i)
  (y : 0≤ -a-2*d+3*o+i) : False :=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 17 (.branch 16 (.leaf e) (.leaf m)) (.branch 18 (.leaf xr) (.branch 19 (.leaf yr) (.leaf rA))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.add (.sub (.var 1) (.mulL 2 (.var 2))) (.var 5)))) (.branch 5 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 17))) (.le (.num 0) (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 14))) (.var 17)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.num 2) (.var 19)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16))))))) (.branch 11 (.branch 10 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.both (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.mulL 2 (.var 4)) (.var 5)))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 14))) (.le (.num 0) (.add (.sub (.neg (.num 1)) (.mulL 2 (.var 4))) (.var 5))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.neg (.var 18)))))) (.branch 12 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.sub (.neg (.var 9)) (.var 10)) (.var 12)) (.var 14)) (.var 19))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.neg (.num 4)) (.var 9)) (.var 10)) (.var 12)) (.var 14)) (.var 19))))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.branch 15 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.var 4)) (.mulL 22 (.var 7))) (.mulL 4 (.var 8))) (.mulL 5 (.var 13))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL (-4) (.var 9)) (.mulL 4 (.var 14))) (.var 17))) (.le (.num 0) (.add (.sub (.add (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 17)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18)))))))) (.branch 23 (.branch 21 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 17))) (.le (.num 0) (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 17))))) (.leaf (.le (.num 0) (.neg (.var 11)))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 27 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 9 (.var 3))) (.mulL 6 (.var 4))) (.mulL 3 (.var 5))) (.mulL 5 (.var 6))) (.mulL 86 (.var 7))) (.mulL 28 (.var 13))))) (.leaf (.le (.num 0) (.var 16)))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.var 3)))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.var 2))) (.branch 29 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 3)) (.var 6))) (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6))))) (.leaf (.le (.num 0) (.sub (.var 7) (.var 8))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14)))))))) (.branch 37 (.branch 35 (.leaf (.le (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mulL 253 (.var 0)) (.mulL 254 (.var 2))) (.mulL 260 (.var 3))) (.mulL 180 (.var 4))) (.mulL 234 (.var 5))) (.mulL 180 (.var 6))) (.mulL 660 (.var 7))) (.mulL 240 (.var 8))) (.mulL 50 (.var 9))) (.mulL 100 (.var 11))) (.mulL 100 (.var 13))) (.neg (.num 1)))) (.branch 36 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))))) (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.var 9)) (.var 10)) (.var 14)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 14))) (.mulL 2 (.var 12)))))) (.leaf (.alt (.both (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.sub (.neg (.var 9)) (.var 10)) (.var 14)) (.var 12)))) (.both (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 14))) (.mulL 2 (.var 12)))) (.le (.num 0) (.sub (.sub (.add (.var 9) (.var 10)) (.var 14)) (.var 12))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 5))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 3))) (.le (.num 0) (.sub (.add (.add (.neg (.num 1)) (.var 0)) (.mulL 2 (.var 7))) (.var 16)))))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.le (.num 0) (.var 19))) (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 10))) (.le (.num 0) (.var 10)))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 17))) (.le (.num 0) (.var 17))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.leaf (.le (.num 0) (.var 6)))))) (.branch 51 (.branch 49 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 50 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))))) (.branch 53 (.branch 52 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 19)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 54 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))))))))
  (.step 9 (.sum 16910 16 6126323304067242221518127154416527733172218355163066433862852235603924616603812766371775047426712271416353137971910) (.step 30 (.step 40 (.step 12 (.step 43 (.sum 5613 16 49237848377109448238909919507190079228597603344088198865543261415054201942544169068000304354661395130951362) (.step 36 (.sum 475 15 5722114158371457831668724311033338832941131505978555984543899053760908549709231189800) (.step 45 (.step 32 (.step 44 (.step 20 (.sum 6474 14 3702567188892312791958874169509807977650811193917153623125805816516421000621022110227101688620) (.sum 577 16 9824419199839849050743235868957878481881523026346505818866421534447549626321629576861011752)) (.step 38 (.sum 3 5 253884204252894918) (.step 17 (.step 20 (.sum 4107 15 1229551535918924720215012987395328446322122808711876150408166019746448933508623304613387142887570216) (.step 9 (.step 5 (.sum 51595 18 2940913144172112846683854474514434203827170938487336473632796363788590482509326979069367888588109148068609166507946654814944091033766777642) (.step 46 (.sum 5 4 138907699583068) (.sum 84717 19 155929425324778715413358174813431748645380288486995850164826194056317234499437180847096409134977619995213910633535354159609952422928374762315768883908))) (.sum 9831 19 6885051272719472609222135128658502394256998661410799018011441811230234048450206686856066978112853703428496773743734881504485850053318))) (.sum 5 9 1302872578874171202996751900795994)))) (.sum 5041 15 23856244771345508382680977814706941719940029836737491704197990870176335488920609131427166379157318440)) (.sum 1317 18 46241375494693056762515194139642623996212113496766530364063017952213896803603163446519176813830657428861183788)))) (.sum 2553 15 792145484581409393783364590850003947896870076417570012120407096622950779861517734146731785585448)) (.step 40 (.sum 838 15 23402755922725118694563101115046468697837059067229815633033967583751836084433669147875116) (.step 36 (.sum 475 15 5722114158371457831668724311033338832941131505978555984543899053760908549709231189800) (.step 43 (.step 10 (.sum 67737 15 486850013476445853296717142446171725815471232789156635828768967233936722412540567929513849812021724283622237681029932) (.sum 6697 17 19029777490739834092417931707387672309186437920455383820915932662477468644640095601077297333079139231303950441902892)) (.step 12 (.step 32 (.step 45 (.step 38 (.sum 665 17 1236109982590711418234508907277275344068796857144133760298728892203366065529531898913589269702587180) (.step 37 (.sum 665 18 841741453744970845737010152127808558590048512196586914413278640694654493238797446004856980709989554219820) (.step 5 (.step 9 (.sum 2453 19 8254856561090962934479994455678723012350822748101162563406718007694569084946739334478107379177408188447556014744771693346) (.step 20 (.step 44 (.step 42 (.sum 9 10 2304104811562790089921460226614090566444) (.sum 339 16 3373741182243653996297335946340961417912100078349079987196015230439955675383225655055148)) (.sum 949 17 263406184011070721191154910015387258457307712478432657291774014391747853395702862103724274492277846820)) (.sum 391 17 57029011538221896377949401228120146249887235370820458468722346273415267864756815346327886267172))) (.step 46 (.sum 5 4 138907699583068) (.step 11 (.step 44 (.sum 937 17 13576591635894199720338555667084837856861661439655437916969553243671866717013046369236890649079630628) (.sum 881 19 125240607977656505343251185360652280099803097028243262390904854896010632454962490313054219128872500792611561580636)) (.sum 3949 18 10725578785944427918860024225467001201579792574411766097173103329679220099454822210972726489510611297856313458918693662)))))) (.step 44 (.sum 913 15 81293663308390543007766601197809911865186249419994176345358284583516107045359177794761516) (.step 38 (.sum 3 5 253884204252894918) (.step 37 (.sum 1117 17 1790253982755779103459997624431432248525512249670824160810218107859301690630567875312861082672469996332) (.step 9 (.sum 1113 18 2399475244598622594067128605411148815182083918225418159385491429960027188451413790596420782312513758672880418) (.step 20 (.sum 949 17 263406184011070721191154910015387258457307712478432657291774014391747853395702862103724274492277846820) (.sum 391 17 57029011538221896377949401228120146249887235370820458468722346273415267864756815346327886267172))))))) (.sum 1021 18 832820876600014423152009130437262012286547014742391162322244531499863834496803461288748047005933656736746274)) (.step 37 (.sum 2 3 7593939992) (.sum 881 16 55648775215153264100383738915153345058067078535428716192779119961873750530780233789105815325478))))))) (.sum 1341 15 12220362929716155296260428692064991578749276482584853031646341487379633548507795209360428742)))
  ⟨⟨⟨⟨⟨B,⟨G,J⟩⟩,⟨K,⟨L,M⟩⟩⟩,⟨⟨Q,⟨V,W⟩⟩,⟨⟨a1,a2⟩,⟨a5,a6⟩⟩⟩⟩,⟨⟨⟨a7,⟨a9,b1⟩⟩,⟨⟨b2,b5⟩,⟨c1,c2⟩⟩⟩,⟨⟨c4,⟨c7,c8⟩⟩,⟨⟨d1,d3⟩,⟨d5,d8⟩⟩⟩⟩⟩,⟨⟨⟨⟨d9,⟨e0,h⟩⟩,⟨⟨ha_z,hbi⟩,⟨hd_int,hg_int⟩⟩⟩,⟨⟨hgoal,⟨hi1,hi_int⟩⟩,⟨⟨hla_eq2,hla_le⟩,⟨ho_n1,hr33a⟩⟩⟩⟩,⟨⟨⟨hrA0,⟨hr_int,hr_n1⟩⟩,⟨⟨hs_int,hxr_n⟩,⟨hyy_int,hz0⟩⟩⟩,⟨⟨j,⟨p,r⟩⟩,⟨⟨t,w⟩,⟨x,y⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part36 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr)))) (.branch 23 (.branch 21 (.leaf zz) (.branch 22 (.leaf y) (.leaf g₁))) (.branch 25 (.branch 24 (.leaf zd) (.leaf P)) (.branch 26 (.leaf rA) (.leaf rB))))))
  (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_11)) (.branch 5 (.branch 4 row68_7 row68_4) (.branch 6 row68_5 row68_17))) (.branch 11 (.branch 9 (.branch 8 row68_13 row68_10) (.branch 10 row68_2 row68_3)) (.branch 13 (.branch 12 row68_149 row68_50) (.branch 14 row68_145 row68_26)))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 row68_21 row68_0) (.branch 18 row68_87 row68_98)) (.branch 21 (.branch 20 row68_1 row68_36) (.branch 22 row68_20 row68_39))) (.branch 27 (.branch 25 (.branch 24 row68_15 row68_19) (.branch 26 row68_47 row68_146)) (.branch 29 (.branch 28 row68_325 row68_147) (.branch 30 row68_14 row68_24))))) (.branch 47 (.branch 39 (.branch 35 (.branch 33 (.branch 32 row68_23 row68_171) (.branch 34 row68_244 row68_121)) (.branch 37 (.branch 36 row68_118 row68_315) (.branch 38 row68_82 row68_136))) (.branch 43 (.branch 41 (.branch 40 row68_41 row68_353) (.branch 42 row68_170 row68_52)) (.branch 45 (.branch 44 row68_137 row68_564) (.branch 46 row68_232 row68_175)))) (.branch 55 (.branch 51 (.branch 49 (.branch 48 row68_484 (.leaf (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 12))) (.mulL 4 (.var 22)))))) (.branch 50 row68_565 row68_139)) (.branch 53 (.branch 52 row68_297 row68_99) (.branch 54 row68_12 row68_16))) (.branch 59 (.branch 57 (.branch 56 row68_67 row68_300) (.branch 58 row68_183 row68_62)) (.branch 61 (.branch 60 row68_46 row68_57) (.branch 62 row68_184 row68_299))))))
  (.step 26 (.sum 2 2 3773492) (.step 26 (.step 47 (.step 55 (.step 22 (.sum 12565 26 3242606776919833553306841443687090653592105623037764832790160614198206605771978523803586190758371429229260518606620804683081662438790939585468345715196189324563806515568537733080724164) (.sum 16869 26 6774085243068114950375226028374770791094997485795495229501202392722329001317070095185279585523276252983564399667748365233079022963837757135148845496571347663801217798909872858767518911172)) (.step 59 (.step 58 (.sum 2 2 2336556) (.step 58 (.sum 113 19 39779228943303466923725402236551477688001190965428682807893248758837987931189799327911816008390) (.step 58 (.sum 2 2 2339956) (.step 58 (.sum 5 7 39000448754626034620093150) (.step 58 (.sum 559 21 99454142952890429493314884286188811780299709158738677269090521607023584907085604640827513985776738529106214783743316678) (.step 58 (.sum 3 4 33076750173900) (.sum 2 4 9800253548254))))))) (.step 59 (.step 22 (.step 42 (.sum 585 23 114615396097894690112635763497203457540807535829157083494498830905602470121568423570575084262279735007759362661386854981711658178244) (.sum 505 20 91863611883366938031829629608839911091299382250752587674301982769959115058871164081081610322509220926912265896644)) (.sum 3203 24 84596612198973411826009519388817237062484437822977563848331525503945637813790373498789241998009810781796091892710314625791926835427402474231710651969667780)) (.step 45 (.step 52 (.step 56 (.sum 2873 20 20369422774033110826914456070324516733718282808330051557691058555008901789909406871695208578058354895658075455567941388217432772) (.step 56 (.step 58 (.sum 2 2 2336556) (.step 58 (.step 22 (.sum 93 23 98182134076555430405716086929206815161636799455676427854584228176693695623628705051254639426424165762005469762244) (.sum 113 18 343746174594660850416710574374970062172575092885332229477546478942909240611317054131552964)) (.step 58 (.step 22 (.sum 145 23 5394016825049508053104276515907277601863066247114998018415478115258807291844917883442556194345697104399101248334189252) (.sum 849 24 1997901231135936846738521591937900486124821501865321078826082455561355725377024009751932391382240977898639680665384932409932011769957270680260)) (.step 58 (.sum 5 7 39000448754626034620093150) (.step 58 (.step 22 (.sum 397 20 260663252511433444818392633478155310567245594579534398336841135531404859752460878101184553514676358361357076164) (.sum 1097 17 84315641259764589885124815816413566094842364492739420243969538389625476425298264906478680122695201476)) (.step 58 (.sum 3 4 33076750173900) (.sum 2 4 9800253548254))))))) (.sum 2 2 2327656))) (.step 22 (.sum 32569 26 165632625791134933790976197824854900386319679900568366956358147970061822346102615707340117338059267979241642788113290312587303745659310499434432442436007881181871856416349637472588982997951926980) (.sum 1881 26 654659595040965458954103604957862465688547840547411451801640821849735529156084581437142840307239384393478936861795134956187221272386341720035399002223734861068996))) (.step 22 (.sum 1591 27 32169034670915195818008641036984562508228685961806306955942881454577858580397336847099520463180441509158132590395268200739844937092711128341926895731416268125734226628) (.sum 837 25 930808395058720855091391714019215752425792120153081114391251888314021784605048796331863590807828650613544793459842550282989304046686617360573106884)))))) (.step 59 (.sum 281 21 105561067180635305124635112010493848304649634749614598043086162663543816677030289462700688420791062319190599787206) (.step 59 (.step 42 (.step 55 (.sum 913 23 8108625803509703457339853411913621523496146210687531701741366902319208472315421738541171432432819520435937095093871644951177753974188740) (.step 22 (.sum 585 23 114615396097894690112635763497203457540807535829157083494498830905602470121568423570575084262279735007759362661386854981711658178244) (.sum 1317 24 48548070294598197933345488604714093304109055338137332043358519346331108961319308072229003301350893728339937672392278288553220480630000568780280516))) (.sum 505 20 91863611883366938031829629608839911091299382250752587674301982769959115058871164081081610322509220926912265896644)) (.step 52 (.step 55 (.sum 913 23 8108625803509703457339853411913621523496146210687531701741366902319208472315421738541171432432819520435937095093871644951177753974188740) (.step 45 (.step 56 (.sum 2873 20 20369422774033110826914456070324516733718282808330051557691058555008901789909406871695208578058354895658075455567941388217432772) (.step 56 (.step 22 (.sum 225 25 3490955231060643800568484728300837967283384226481837965662819336862048707668719635845998648109210068740505786457329915106157716887236) (.sum 445 24 127171536008995022834182447030091720697649420801038584877408491985210001392980794375659350998609420205280099789948109607688419377132228)) (.sum 2 2 2327656))) (.step 22 (.sum 201 24 2129189731261889429504040091886446580125513366096412940369141956848532844017678710020110265587817544270169104261382825087244996) (.sum 281 20 690118985738476140917648518749176631103802457093354395249218386544416454173310090558470700202513497718741700)))) (.step 55 (.sum 409 22 198757987504966546533798818372358862728909185475060245151878735668762404577387609366825675126939145533301706874397862302404) (.step 22 (.sum 13969 26 48018955137844211011184990896997477488325119685388390707446552076393417254813088116776857950429383824100186729409978159886946648018584317402586858079778111100104476101651333731489256132) (.sum 445 24 127171536008995022834182447030091720697649420801038584877408491985210001392980794375659350998609420205280099789948109607688419377132228))))))) (.step 59 (.step 58 (.sum 2 2 2336556) (.step 58 (.sum 97 20 253062027378496269813802229060122036726598314321521879975901919505510348092236851267068257289657028) (.step 58 (.sum 2 2 2339956) (.step 58 (.sum 9 9 469323147024846410226290931662164676) (.step 58 (.sum 8657 22 5936128229405619956880425920534421243822080297002603384886183554164407280104884929925387510800139553984440956557649635414990991752993679133062180924100) (.step 58 (.sum 3 4 33076750173900) (.sum 2 5 32555344435717848))))))) (.step 59 (.sum 2341 23 20520415179219024122921521368645437825526071656043308040227974395882764709390177446721580615769646493518423410545127392641762392474302392686785220) (.sum 809 19 1272699423334255385653894588259906083214546838086756716887960833921203960639713644101189797650427618233817305796)))))
  ⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨⟨a4,j⟩,⟨N,d4⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,e2⟩⟩,⟨⟨b9,b0⟩,⟨b1,b3⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨x,rowX63⟩⟩,⟨⟨p,s3⟩,⟨L,d6⟩⟩⟩,⟨⟨⟨a3,b8⟩,⟨I,c⟩⟩,⟨⟨b4,A⟩,⟨b7,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨B,c8⟩,⟨r,n3⟩⟩,⟨⟨C,c0⟩,⟨F,d2⟩⟩⟩,⟨⟨⟨e0,c9⟩,⟨e1,n9⟩⟩,⟨⟨e9,q2⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨⟨q4,r7⟩,⟨m4,score61⟩⟩,⟨⟨score62,plusaug18⟩,⟨plusaug20,plusaug23⟩⟩⟩,⟨⟨⟨plusaug31,plusaug41⟩,⟨plusaug89,plusone62⟩⟩,⟨⟨plusparA2,pluspolar62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem tree62l {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (A:0≤ -2*d+o) (B:0≤ 1-z) (C:0≤ -b∨0≤ -1+b)
 (D:0≤ 2*a+2*i+4*R+m) (E:0≤ k-2*a-4*R+4*H-2*xr) (G:0≤ a-z)
 (I:0≤ -R+T∨0≤ -8+R-T) (L:0≤ 1+4*R-e+π₀) (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g) (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m) (W:0≤ k+3*i+T)
 (hx62:0≤ 7*k-2*l-5*s+2*a-2*z+24*i-8*b+R) (a0:0≤ 1-e) (a1:0≤ a)
 (a2:0≤ -g∨0≤ -yy) (a3:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R) (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (a5:0≤ -d∨0≤ -1+d) (a6:0≤ yy-g∨0≤ -4-yy+g) (a7:0≤ -a-2*d+3*o+i)
 (a9:0≤ yy) (b1:0≤ -2*l+4*i+3*m) (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b4:0≤ g) (b5:0≤ -1-d∨0≤ d) (b6:0≤ 2*o+4*g-m)
 (b8:0≤ 1+2*d-o) (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m) (c1:0≤ -H+e)
 (c4:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g) (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr) (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d2:0≤ m) (d4:0≤ b) (d7:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (extra0:0≤ i) (extra12:0≤ s) (gradezero:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+R+H)
 (h:0≤ i-b) (j:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o) (n:0≤ -i+e)
 (new23:0≤ -s∨0≤ -1+s) (new25:0≤ -z∨0≤ -1+z) (new27:0≤ -o∨0≤ -1+o)
 (new6:0≤ -xr∨0≤ -yr) (r:0≤ 1-i-H) (u:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (v:0≤ -l+2*s-o) (w:0≤ H) (x:0≤ -4-xr∨0≤ xr)
 (y:0≤ k+2*i-m):0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H:=by
 by_contra! bad
 have targetBad:10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H≤ -1:=by clear * - bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf g) (.leaf e)))) (.branch 18 (.branch 16 (.leaf m) (.branch 17 (.leaf π₀) (.leaf xr))) (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))))))
  (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_2 (.branch 2 row68_5 row68_401)) (.branch 4 row68_195 (.branch 5 row68_132 row68_4))) (.branch 9 (.branch 7 row68_263 (.branch 8 row68_211 row68_311)) (.branch 11 (.branch 10 row68_239 row68_289) (.branch 12 row68_1 row68_649)))) (.branch 20 (.branch 16 (.branch 14 row68_140 (.branch 15 row68_8 row68_348)) (.branch 18 (.branch 17 row68_85 row68_143) (.branch 19 row68_55 row68_650))) (.branch 23 (.branch 21 row68_33 (.branch 22 row68_0 row68_158)) (.branch 25 (.branch 24 row68_86 row68_166) (.branch 26 row68_45 row68_157))))) (.branch 40 (.branch 33 (.branch 30 (.branch 28 row68_3 (.branch 29 row68_279 row68_230)) (.branch 31 row68_648 (.branch 32 row68_241 row68_212))) (.branch 36 (.branch 34 row68_65 (.branch 35 row68_27 row68_168)) (.branch 38 (.branch 37 row68_6 row68_59) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 7 (.var 0)) (.var 1)) (.mulL 7 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.var 5)) (.var 6)) (.mulL 23 (.var 7))) (.mulL 8 (.var 8))) (.var 10)) (.var 11)))) row68_69)))) (.branch 47 (.branch 43 (.branch 41 row68_647 (.branch 42 row68_133 row68_128)) (.branch 45 (.branch 44 row68_260 row68_385) (.branch 46 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.neg (.var 18))))) row68_9))) (.branch 50 (.branch 48 row68_441 (.branch 49 row68_35 row68_7)) (.branch 52 (.branch 51 row68_547 row68_141) (.branch 53 (.leaf (.lt (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 10 (.var 0)) (.mulL 6 (.var 1))) (.mulL 3 (.var 3))) (.mulL 4 (.var 4))) (.mulL 6 (.var 5))) (.mulL 11 (.var 6))) (.mulL 49 (.var 7))) (.mulL 21 (.var 8))) (.mulL 2 (.var 10))) (.mulL 9 (.var 11))) (.num 0))) (.leaf (.le (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 10 (.var 0)) (.mulL 6 (.var 1))) (.mulL 3 (.var 3))) (.mulL 4 (.var 4))) (.mulL 6 (.var 5))) (.mulL 11 (.var 6))) (.mulL 49 (.var 7))) (.mulL 21 (.var 8))) (.mulL 2 (.var 10))) (.mulL 9 (.var 11))) (.neg (.num 1))))))))))
  (.step 43 (.sum 1171 10 134844444798923002356871668976776682426353013642179258815270) (.step 31 (.step 9 (.step 25 (.sum 5 7 31315197163860985127988310) (.step 8 (.sum 197 12 2966683668855035967117109050251571260226253498498024149023142690) (.step 44 (.sum 293 14 18751316403294283071623781223573853314335927990010260670525251220051263801120) (.step 50 (.sum 85 15 53815419599519544475573517170932242173634866017724325434064130191758020390) (.sum 99 12 769877611884892057881204832874410025467016379387118286857316))))) (.step 25 (.sum 5 7 31315197163860985127988310) (.step 9 (.step 8 (.step 18 (.sum 181 14 47624464523684076489019018095068497814735615518235283464761686833600394018) (.step 10 (.step 47 (.sum 129 16 8574091983457613861484918400838359298705173493261790279139619857574184091063759650) (.step 47 (.sum 105 17 34200398034338076750093885408744767350036537303846074768590619346532270681400260430630) (.sum 413 17 335284423136939545328833023953319629833419171052094098450901450771621887185099676152954254519078))) (.sum 101 15 1192532003114183286947224827706853315729271952171212379678553531202548149030))) (.step 42 (.sum 375 15 317711434420598063734160798892547831681754225551370669244572652338200094641536870176) (.step 18 (.sum 65 14 26636659904276496745957593422016816744498792168999416525778678794018) (.step 10 (.step 50 (.sum 50 15 10183307406402724021696088109916794639962976110429474488503066782947428) (.sum 547 14 14655304461173722937204957216246050472119031549450225863965989476909174788829890)) (.sum 145 16 1034616881096586315553481409359056803427800133397760074298237247205561897617838886))))) (.step 6 (.step 8 (.step 18 (.sum 181 15 8826919668038460397812995434974407646359587500686626131957070054145368530613026) (.sum 101 14 11530538191109527914633907833931040175164742388915400667957817951351586)) (.step 44 (.sum 85 15 59682581108769365282530088776299622433169351070677388691816084214620047138) (.step 18 (.step 42 (.sum 159 16 105352986560018296317795515769352357983876524083860298305942171418078273698490732326) (.sum 65 15 1772936080420547483365318523340127381277662599682725840293858668278794018)) (.sum 293 15 10236391706907145052607098520119768337558455695672899283246088919805331487257080610)))) (.step 2 (.step 45 (.sum 73 12 15717224783752717774164775668190342569255211973645034392354) (.step 30 (.step 15 (.sum 390 16 7179014661411494276497613791603437762831740894349691238324644926503122099155455552874274) (.step 19 (.sum 62 14 9392596425698143335113010969232699739131936924950124778067147057954) (.sum 192 16 2821665887852238857321908136829989573625988421363364173379011564420651565889339087650))) (.sum 222 16 2907284605041735141553262736732869628410152637629885067181691323887700592618282442530))) (.sum 50 10 71032516074364992807470011615077973314229067554)))))) (.step 16 (.step 45 (.sum 63 11 79307769772274543779219872916093864723772154450433830) (.step 28 (.step 47 (.sum 43 14 20825023970369622890829952685015667039013756593826644877247097638) (.step 25 (.sum 5 7 31315197163860985127988310) (.step 47 (.sum 795 18 8086743064358062230332329274752639705839186996174753043302258626527353248710671467183711379963045518736160) (.sum 249 15 249798912555174869929572386352759968241702188034900204356808929333041257790416678)))) (.step 25 (.sum 5 7 31315197163860985127988310) (.step 28 (.sum 3101 16 25938511818650493288313829012288834080754117087513789900860932836090209030769153257890518893487400093472) (.sum 5 6 6102163235330085800732))))) (.step 16 (.sum 2 3 7291864150) (.step 28 (.step 47 (.sum 43 14 20825023970369622890829952685015667039013756593826644877247097638) (.step 25 (.sum 5 7 31315197163860985127988310) (.step 47 (.step 45 (.sum 13 11 303413370814607701352742330872138712135957286) (.sum 795 18 8086743064358062230332329274752639705839186996174753043302258626527353248710671467183711379963045518736160)) (.sum 249 15 249798912555174869929572386352759968241702188034900204356808929333041257790416678)))) (.step 28 (.step 25 (.sum 5 7 31315197163860985127988310) (.step 45 (.step 16 (.step 47 (.sum 5 10 4198213179380133790138245126087466790) (.step 47 (.sum 5 10 4198213273845803217743647508587306790) (.sum 5 11 21494851478394728211915136983649018666790))) (.step 16 (.sum 3 4 30624782224474) (.sum 9 9 90357546528461165407473514392320806))) (.sum 3101 16 25938511818650493288313829012288834080754117087513789900860932836090209030769153257890518893487400093472))) (.sum 5 6 6102163235330085800732)))))))
  ⟨⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨D,⟨E,G⟩⟩⟩,⟨⟨I,⟨L,P⟩⟩,⟨⟨S,U⟩,⟨W,hx62⟩⟩⟩⟩,⟨⟨⟨a0,⟨a1,a2⟩⟩,⟨⟨a3,a4⟩,⟨a5,a6⟩⟩⟩,⟨⟨a7,⟨a9,b1⟩⟩,⟨⟨b2,b4⟩,⟨b5,b6⟩⟩⟩⟩⟩,⟨⟨⟨⟨b8,⟨c,c1⟩⟩,⟨c4,⟨c5,d0⟩⟩⟩,⟨⟨d2,⟨d4,d7⟩⟩,⟨⟨extra0,extra12⟩,⟨gradezero,h⟩⟩⟩⟩,⟨⟨⟨j,⟨n,new23⟩⟩,⟨⟨new25,new27⟩,⟨new6,r⟩⟩⟩,⟨⟨u,⟨v,w⟩⟩,⟨⟨x,y⟩,⟨bad,targetBad⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree68NrFlat_part36 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (d9:0≤ -H+e)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (h1:0≤ rB)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (j8:0≤ -g∨0≤ -1+g)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (g5:0≤ k+2*o+4*i+2*T)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug79:0≤ -(o)+(-1)∨0≤ (o)-(0))
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut5:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluseq67b19:0≤ (P-d)-(2))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))))))
  (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_7 row68_9)) (.branch 6 (.branch 5 row68_32 row68_8) (.branch 7 row68_4 row68_5))) (.branch 12 (.branch 10 (.branch 9 row68_17 row68_13) (.branch 11 row68_10 row68_2)) (.branch 14 (.branch 13 row68_3 row68_30) (.branch 15 row68_21 (.branch 16 row68_34 row68_26))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 row68_38 row68_0) (.branch 20 row68_49 row68_1)) (.branch 23 (.branch 22 row68_36 row68_20) (.branch 24 row68_39 (.branch 25 row68_15 row68_19)))) (.branch 30 (.branch 28 (.branch 27 row68_47 row68_85) (.branch 29 row68_42 row68_120)) (.branch 32 (.branch 31 row68_29 row68_14) (.branch 33 row68_24 (.branch 34 row68_23 row68_22)))))) (.branch 53 (.branch 44 (.branch 39 (.branch 37 (.branch 36 row68_40 row68_28) (.branch 38 row68_37 row68_106)) (.branch 41 (.branch 40 row68_72 row68_90) (.branch 42 row68_118 (.branch 43 row68_66 row68_74)))) (.branch 48 (.branch 46 (.branch 45 row68_44 row68_75) (.branch 47 row68_91 row68_51)) (.branch 50 (.branch 49 row68_148 row68_76) (.branch 51 row68_84 (.branch 52 row68_93 row68_165))))) (.branch 62 (.branch 57 (.branch 55 (.branch 54 row68_245 row68_176) (.branch 56 row68_265 row68_111)) (.branch 59 (.branch 58 row68_103 row68_12) (.branch 60 row68_16 (.branch 61 row68_31 row68_67)))) (.branch 66 (.branch 64 (.branch 63 row68_77 row68_278) (.branch 65 row68_78 row68_162)) (.branch 68 (.branch 67 row68_601 row68_89) (.branch 69 row68_107 (.branch 70 row68_184 row68_221)))))))
  (.step 28 (.step 60 (.step 62 (.sum 861 24 2194697329481429109443310244262523915084848744989353457402739465385379495724363725627122699088720454533490362153072928934386221912832259232448) (.step 62 (.sum 213 22 117017004001895788924954641018134164643836540146393320426372016567932867415432739955812127761059862275668195198659270) (.sum 91 18 14877723125297672330040049560449050800279513406229499471110020080508210340217040190274240))) (.sum 861 21 4357078234234902868059836651562471269822148733440469271328272858161535150329311009130925594323245648681709310764004502018758)) (.step 28 (.step 60 (.step 67 (.sum 97 21 43168319085916498893487820233876282293162787615320016737123857658427975322238750450670705424447766233804) (.step 67 (.step 62 (.step 61 (.sum 49 21 29589655750809733963383908578080470280663025845335390358640348960691952552365538624427239241577166) (.sum 192 20 109559057264353997181255378053251332821455297612215032564042599141301185655915163585154933459505535319746)) (.step 62 (.step 23 (.sum 97 25 4201953815549794276490208155878093080311349620195373155591277085029949621540436358294951315870564525261518112659965652277954) (.sum 289 23 30527044828490436343220751696738822232201073659792698997361558344447708788182961855821927321822401272319831332325384379947714)) (.step 23 (.sum 529 26 5159301221147087512544296392338897720910998971311832293969769878615817118584811455343837981312571366779752000641903450967434342817121190806227438274) (.sum 145 19 8597723980867279616948193610007597393949637813866914902008690698665020128358846055376295517253312)))) (.step 64 (.sum 23 15 30185447955259078013627962260817762307821519438526894205451734720) (.step 23 (.step 61 (.sum 23 16 710960553987495302080572060416425973190076304093867292314345315093184) (.step 68 (.sum 103 24 168234346827784298800392026213129114540460383126872596782471968105149296790508725877976767247553642755092536320020912834) (.sum 1433 23 126720431835146729062795602838210511451641554212502966783636603052577191317586579309746147653412424744774765119800603540452529583942001732296))) (.step 61 (.sum 49 21 29589655750809733963383908578080470280663025845335390358640348960691952552365538624427239241577166) (.sum 103 21 83935567360379528744398265373328384036934391389228750758884950602974703868345108127104649832061898660546)))))) (.step 27 (.step 23 (.sum 97 24 42304586667246353178958830039234808928832432080718609752822748633451130510705799358635348311413268338605697703930530498) (.sum 289 22 103154013167177893657747660073720251036675035349852175378074217098821409506310466155142662090519842516076235504214010562)) (.step 27 (.sum 57 18 5232612017650350878822282594335807567032779193060437871815141190736452991870280229580) (.step 27 (.step 23 (.step 61 (.sum 49 22 1484795393310759107928049464896189185797529298172076120026920168823137988270238284986079834535430059714) (.sum 188 21 14137084438282769090467750747826167723401143863145777410117915275226526784654318914499607897027292104575317698)) (.sum 289 22 103154013167177893657804305661201038690361402576015207328631735973315746132120893372070207444696621618502359559864840898)) (.step 27 (.step 68 (.sum 2 2 2376758) (.step 26 (.sum 49 22 1484746263749159055286487005189952556518999745362746811826610443010021496992915092453346090192243159758) (.step 26 (.sum 55 19 94020343764177170607066494120210987315506180555265312572531403375322116805893761226883790) (.step 23 (.sum 105 19 25773382280578953136324490240500033259450112403723838475047016579112248528407105072940820618946) (.sum 263 19 1070585589359243445010418868383639363492255258602863231908682605390402573153143245076078001245093612226))))) (.sum 181 20 35710509581232523387316225134045493160459179347175699312280404968230611943251502447442500598840957393606)))))) (.step 60 (.step 62 (.step 64 (.sum 235 21 6436191829412190259352435210353647340869974001023302863955673524536993523991600560695902785240866822366978042560) (.sum 609 19 5589089675459885380309113931749029850411895151456629275158180014278676858988729689771393514485334725249489602)) (.step 62 (.sum 431 17 42066614801967381504747420854654587371594564575946247958577826806120751314639821549709025322700) (.sum 145 17 389993828809926321317225147863954980910157429505442609047508351750922340951595576367808))) (.step 27 (.sum 241 20 31530251850666303142663514048616268529505366117951324431896754004319425789812513033796329930772234902706886) (.step 27 (.sum 3345 18 278087681167736164807669475250694201466583812902825969660072228711820197618639770658613408421793833113631949405455052) (.step 27 (.step 62 (.sum 2 3 4817405634) (.step 62 (.sum 23 15 30188041257199588005524068045306246189619140533948770577601019598) (.sum 145 17 389993828809926321314638516421564778763728128253141747792108442741448555177079511495374))) (.step 27 (.step 68 (.sum 2 2 2376758) (.step 62 (.sum 2 3 4817405634) (.step 62 (.sum 45 15 562897097348561096309178572340913511168823722607579080970952525032142) (.sum 49 17 4668729209916359911943791265134840781319834360587301983758353535638177118319310)))) (.sum 4027 22 945909748562650063026930012220340376332224534741409998401539172641292069549037120414219590033427958071428533157188469239865931329825089376367302))))))))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨a4,W⟩⟩,⟨⟨d9,a0⟩,⟨j,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,⟨b1,b3⟩⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨rowX63,p⟩⟩,⟨⟨s3,L⟩,⟨d6,⟨a3,b8⟩⟩⟩⟩,⟨⟨⟨I,a5⟩,⟨c,b4⟩⟩,⟨⟨c7,b7⟩,⟨b2,⟨B,J⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a8,c8⟩,⟨r,n3⟩⟩,⟨⟨c4,a2⟩,⟨C,⟨K,c0⟩⟩⟩⟩,⟨⟨⟨F,d2⟩,⟨h1,e0⟩⟩,⟨⟨c9,j8⟩,⟨e9,⟨r9,g5⟩⟩⟩⟩⟩,⟨⟨⟨⟨q4,r7⟩,⟨m4,old62⟩⟩,⟨⟨score61,plusaug20⟩,⟨plusaug23,⟨plusaug24,plusaug31⟩⟩⟩⟩,⟨⟨⟨plusaug42,plusaug79⟩,⟨plusaug89,pluscut5⟩⟩,⟨⟨pluseq67b19,plusparA⟩,⟨plusparK,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree68NrFlat_part70 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (W:0≤ 1-i-H)
 (d9:0≤ -H+e)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (a5:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (h1:0≤ rB)
 (c9:0≤ yy+v-g+zz+rB)
 (j8:0≤ -g∨0≤ -1+g)
 (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (g5:0≤ k+2*o+4*i+2*T)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug79:0≤ -(o)+(-1)∨0≤ (o)-(0))
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluseq67b19:0≤ 0-(P-d)∨0≤ (P-d)-(2))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))))))
  (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_25 row68_9)) (.branch 6 (.branch 5 row68_32 row68_8) (.branch 7 row68_4 row68_5))) (.branch 12 (.branch 10 (.branch 9 row68_17 row68_13) (.branch 11 row68_10 row68_2)) (.branch 14 (.branch 13 row68_3 row68_30) (.branch 15 row68_21 (.branch 16 row68_34 row68_38))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 row68_0 row68_48) (.branch 20 row68_49 row68_182)) (.branch 23 (.branch 22 row68_1 row68_36) (.branch 24 row68_20 row68_39))) (.branch 29 (.branch 27 (.branch 26 row68_15 row68_19) (.branch 28 row68_85 row68_42)) (.branch 31 (.branch 30 row68_101 row68_71) (.branch 32 row68_14 (.branch 33 row68_24 row68_23)))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 row68_40 row68_28) (.branch 37 row68_37 row68_90)) (.branch 40 (.branch 39 row68_303 row68_58) (.branch 41 row68_66 row68_74))) (.branch 46 (.branch 44 (.branch 43 row68_44 row68_41) (.branch 45 row68_75 row68_91)) (.branch 48 (.branch 47 row68_148 row68_76) (.branch 49 row68_172 (.branch 50 row68_84 row68_93))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 row68_165 row68_324) (.branch 54 row68_176 row68_560)) (.branch 57 (.branch 56 row68_103 row68_12) (.branch 58 row68_16 row68_31))) (.branch 63 (.branch 61 (.branch 60 row68_218 row68_77) (.branch 62 row68_278 row68_78)) (.branch 65 (.branch 64 row68_341 row68_89) (.branch 66 row68_107 (.branch 67 row68_83 row68_221)))))))
  (.step 28 (.step 61 (.sum 297 23 55642459476064450656209027440690643300952838632451654127316884150987573798226238980649226411496046507611966899149878315807426) (.step 58 (.sum 23 12 2303283762698419491472551102338127113595676779449024) (.sum 531 21 161064895579050347350706056633202476151011873437045630975668561385516581145941706684438967861219181096267601168384137926))) (.step 28 (.step 65 (.step 27 (.sum 49 19 11728867687635010185955123588139989654817168611194682314055302005572425321040278794394306) (.step 27 (.sum 241 19 174907748613045386043779390369026892771093614369466498537209078411594432587749366976372457785768055490) (.step 27 (.sum 9 7 707393646382525210203503324) (.step 27 (.sum 2 2 2364470) (.sum 306 23 140786825910707801891669398139343567966996899355277630299473145620394940585866007247866564859101341906229223014209681444188866))))) (.step 61 (.sum 617 23 622269667178889888526208110197980903343603722938843277068552901460207943149197025556760723860855528503891276168096251048121445108418) (.step 58 (.sum 33 16 159295371723131605250740087527921870007542979875969788780448166040522444) (.sum 99 18 62248874362634667314826523380105617227653919320232825183321842014779509854210157689699010)))) (.step 63 (.step 62 (.sum 201 16 919627943466901079020707929118626664867708396800314347298188213157718102066429549260) (.step 27 (.step 66 (.sum 67 20 224637456934066796464700513018136810297004805837222836427194369828653377367733852944506884573890) (.sum 193 22 14746987733534138909503564319938651688622516564559106190666555336205879662235312505416741647316813693773630917274306)) (.step 27 (.step 66 (.sum 9 9 433230354479946867019238960573850306) (.sum 193 22 14746987735418048938659448642538375314729920987595595661849323848492793307209134447542652713567067811685778670447298)) (.step 27 (.step 66 (.sum 353 17 419185967368145099529464789021271017089386822563032094197496203594203350666532982269431816898) (.sum 193 22 14746987735418048938659448642538375314729920987595595661849323848492802839956270310360380860107832262354201765835458)) (.step 27 (.step 37 (.step 58 (.step 66 (.sum 795 19 273210325228420609007607863152657731144568734919816543613538516537468159421980790362459320698622790656648630978) (.sum 193 23 2914476680120338735213019874153943876082702899311046493406409258706322910631369139700770143371138064383714750384275679938)) (.step 65 (.sum 2 2 2364470) (.sum 49 23 74343026233331879070313827042547525986083675147529957552373087015909051130760477956155758159738369829364418))) (.step 58 (.step 66 (.sum 795 19 273210325228420609007607863152657731144568734919816543613538516537468159421980790362459320698622790656648630978) (.sum 193 23 2914476680120338735213019874153943876363348954031989191641058608994198880551176737815453429278499403827679265753702296258)) (.step 65 (.sum 2 2 2364470) (.sum 49 23 74343026233331879070313827042547525991335792931204243989747861640202210084181607440931939786631956429923010)))) (.step 66 (.sum 2 5 20346432844314332) (.sum 49 19 11729116661523762916132970597448992942730792003979136802850242598036259810444378121274060))))))) (.step 65 (.step 27 (.sum 337 25 123430536234196571332420008706154437900904611131222993784668199257151485815891321179337893130671894646619890569390122055909143945104063170) (.step 27 (.sum 257 24 702211338746592317848247579168440789215130164051987096987690310448434700269636107327102028318274148880886978983306501290587331266) (.step 27 (.sum 9 7 707393646382525210203503324) (.step 27 (.sum 2 2 2364470) (.sum 49 24 3730446675225001884553855138606555437470768222951545854199936988648165638515414509654642381843728672338860817090))))) (.step 58 (.sum 141 23 2256340906902664833959204507848988189015649862125355968240857726074462321654234698185085248668397913186962570606133954) (.sum 49 21 29528751787172695743186789306974750955194364152815818151604458530558829917467540549398311377164994))))))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,W⟩⟩,⟨⟨d9,a0⟩,⟨j,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,⟨b1,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,c5⟩⟩,⟨⟨p,s3⟩,⟨L,d6⟩⟩⟩,⟨⟨⟨a3,b8⟩,⟨a5,c⟩⟩,⟨⟨b4,A⟩,⟨b7,⟨b2,B⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a8,c8⟩,⟨r,a2⟩⟩,⟨⟨C,q⟩,⟨K,c0⟩⟩⟩,⟨⟨⟨F,d7⟩,⟨d2,h1⟩⟩,⟨⟨c9,j8⟩,⟨n2,⟨e9,r9⟩⟩⟩⟩⟩,⟨⟨⟨⟨g5,q4⟩,⟨r7,m4⟩⟩,⟨⟨score61,plusaug20⟩,⟨plusaug23,plusaug24⟩⟩⟩,⟨⟨⟨plusaug40,plusaug42⟩,⟨plusaug79,plusaug89⟩⟩,⟨⟨pluseq67b19,plusparA⟩,⟨plusparK,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
theorem tree67FourUFlat {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (a8:0≤ -d+o-z+i)
 (u:0≤ k+3*i+T)
 (h6:0≤ -2*l+4*i+3*m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (Q:0≤ -xr∨0≤ -yr)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (e6:0≤ -z∨0≤ -1+z)
 (d9:0≤ -i∨0≤ -1+i)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv47:0≤ 0-(yr-2*uu)∨0≤ (yr-2*uu)-(8))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (pluscongrestU2:0≤ restU-(uu)+(-8)∨0≤ (uu)-restU-(0))
 (plushirestU:0≤ 4-restU)
 (plushirestZ:0≤ 4-restZ)
 (plusintrestZ:0≤ -restZ∨0≤ restZ-4)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0)∨0≤ (rA-restZ+restU)-(8)):
 0≤4*k-1*l+2*a-1*z+13*i+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rA) (.leaf fee)) (.branch 25 (.leaf restU) (.leaf restZ))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_25)) (.branch 5 (.branch 4 row68_7 row68_9) (.branch 6 row68_32 row68_8))) (.branch 10 (.branch 8 row68_4 (.branch 9 row68_18 row68_5)) (.branch 12 (.branch 11 row68_17 row68_13) (.branch 13 row68_10 row68_2)))) (.branch 21 (.branch 17 (.branch 15 row68_3 (.branch 16 row68_33 row68_0)) (.branch 19 (.branch 18 row68_79 row68_35) (.branch 20 row68_80 row68_1))) (.branch 24 (.branch 22 row68_15 (.branch 23 row68_81 row68_29)) (.branch 26 (.branch 25 row68_14 row68_24) (.branch 27 row68_23 row68_22))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 row68_40 (.branch 30 row68_28 row68_37)) (.branch 33 (.branch 32 row68_70 row68_222) (.branch 34 row68_155 row68_86))) (.branch 38 (.branch 36 row68_229 (.branch 37 row68_131 row68_260)) (.branch 40 (.branch 39 row68_63 row68_310) (.branch 41 row68_210 row68_156)))) (.branch 49 (.branch 45 (.branch 43 row68_219 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 19) (.mulL 2 (.var 20))))) (.le (.num 0) (.sub (.sub (.var 19) (.mulL 2 (.var 20))) (.num 8))))) row68_163)) (.branch 47 (.branch 46 row68_61 row68_705) (.branch 48 row68_12 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 24) (.var 20)) (.neg (.num 8)))) (.le (.num 0) (.sub (.sub (.var 20) (.var 24)) (.num 0)))))))) (.branch 53 (.branch 51 (.branch 50 row68_425 row68_486) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 25))) (.le (.num 0) (.sub (.var 25) (.num 4))))) row68_38)) (.branch 55 (.branch 54 row68_119 row68_487) (.branch 56 row68_706 (.leaf (.lt (.add (.add (.sub (.add (.sub (.mulL 4 (.var 0)) (.mulL 1 (.var 1))) (.mulL 2 (.var 3))) (.mulL 1 (.var 6))) (.mulL 13 (.var 7))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 54 (.step 43 (.step 39 (.sum 22 14 8558128417750561033503146410767341467907839224578840355946176) (.step 55 (.step 40 (.step 46 (.step 32 (.sum 21 15 12651364083378632811453562145116220097013877226043372275949126350) (.step 37 (.sum 13 17 1727327574547017004988966596366022996514340402991262487649911125256910) (.step 41 (.sum 13 18 22994184672375059172244974822882922224710896484085988483803333446793115342) (.step 38 (.sum 7 12 7235473901331049128165893227245891735724761832) (.sum 9 13 667598750565124738438815956679556029526789300202190))))) (.step 48 (.sum 4 11 2364600770308960678572328688496224929486) (.step 32 (.sum 21 15 12651364083378632811453562145116220097013877226043372275949126350) (.step 38 (.sum 11 14 83371763424410167712426508459999367473965171112197223118) (.step 17 (.sum 38 18 6314914107861637222177769930375873204604743880504563339658284002955251508678625998) (.sum 104 22 22026766083721642809519968105472182753452403175496076602261062755372314924561188355252310954373838602130563790)))))) (.step 32 (.sum 21 15 12651364083378632811453562145116220097013877226043372275949126350) (.sum 9 13 667598750565124738438812584231876225665608532411072))) (.step 48 (.sum 4 11 2364600770308960678572328688496224929486) (.step 32 (.sum 21 15 12651364083378632811453562145116220097013877226043372275949126350) (.sum 24 16 2754199276482222516114006941754659643637032739508399063837043515135694))))) (.sum 17 9 75579457464631584110956401587711750862)) (.step 31 (.sum 2 2 2225260) (.step 43 (.step 32 (.sum 181 19 6190065712325654920582762623919096594721706286047906371266760727191650589353359066676338659169960640) (.step 40 (.step 39 (.sum 97 16 39552433772869136760525367627890006539778879144293305190535443276519925304603328) (.step 55 (.step 46 (.step 37 (.sum 13 15 9758359197995303228502282099015975540522768983836751534799592) (.step 38 (.sum 7 12 7235473901331049128165893227245891735724761832) (.step 41 (.sum 13 16 129903277643713478960012094326829166029666029725900839577424701134) (.sum 9 13 667598750565124738438815956679556029526789300202190)))) (.step 17 (.step 22 (.sum 417 20 2799093614399579491444096022389731762621496669317644750861711401564914931692513048007478325844633303727377215168) (.sum 49 16 90141278195933629148432417075744838249169368128586466981177488817448921806)) (.step 51 (.sum 9 12 114178742558085495512218786815565918737512575694) (.step 22 (.sum 13 12 6556755985179579581695772153372153964517255489216) (.step 37 (.sum 338 18 1153413419485839597541412667525018373042862367726629243457919581439745418376953562089222063682964174) (.step 44 (.sum 675 18 147423786815746861645260757667014442962333661311298534150754575627061007824604543504285086296434593985230) (.step 44 (.sum 49 16 90141278195933629148432417075744838249168790608301510452269101504408431310) (.sum 745 20 1703770987349518846438036026945104318781235482353128700184519655106978975851774174471205795886290150324539060318999246)))))))) (.step 48 (.sum 3 6 486699671634082827042) (.sum 3 8 4593074633624401537585774702)))) (.sum 9 13 667598750565124738438812584231876225665608532411072))) (.sum 17 9 75579457464631584110956401587711750862))))
  ⟨⟨⟨⟨⟨w,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨y,⟨f7,t⟩⟩,⟨⟨p9,f3⟩,⟨C,d6⟩⟩⟩⟩,⟨⟨⟨r,⟨b6,f⟩⟩,⟨⟨g6,J⟩,⟨a8,u⟩⟩⟩,⟨⟨h6,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,⟨k6,e4⟩⟩,⟨⟨Q,b2⟩,⟨L,a5⟩⟩⟩,⟨⟨b0,⟨b4,e6⟩⟩,⟨⟨d9,g0⟩,⟨n4,e7⟩⟩⟩⟩,⟨⟨⟨score62,⟨plusadv47,plusaug0⟩⟩,⟨⟨plusaug14,plusaug198⟩,⟨plusaug26,pluscongrestU2⟩⟩⟩,⟨⟨⟨plushirestU,plushirestZ⟩,⟨plusintrestZ,pluslorestU⟩⟩,⟨⟨pluslorestZ,plusplX⟩,⟨plustail2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
theorem tree64fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (u:0≤ k+3*i+T)
 (b1:0≤ 1+4*T+π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (Q:0≤ -xr∨0≤ -yr)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (m8:0≤ -4-k+2*a∨0≤ k-2*a)
 (d9:0≤ -i∨0≤ -1+i)
 (c5:0≤ -rA∨0≤ -4+rA)
 (n3:0≤ -k+2*a∨0≤ -4+k-2*a)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (plusplG:0≤ -(g-yy)∨0≤ (g-yy)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail28:0≤ -(xr+(1)*(R-T-rA))+(-8)∨0≤ (xr+(1)*(R-T-rA))-(0))
 (plustail29:0≤ -(xr+(1)*(R-T-rA))+(0)∨0≤ (xr+(1)*(R-T-rA))-(8)):
 0≤3*k+2*a-4*z+12*i+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf fee))))))
  (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_25) (.branch 3 row68_7 row68_9)) (.branch 6 (.branch 5 row68_32 row68_8) (.branch 7 row68_4 (.branch 8 row68_5 row68_17)))) (.branch 14 (.branch 11 (.branch 10 row68_13 row68_10) (.branch 12 row68_2 (.branch 13 row68_3 row68_33))) (.branch 16 (.branch 15 row68_0 row68_79) (.branch 17 row68_1 (.branch 18 row68_20 row68_19))))) (.branch 29 (.branch 24 (.branch 21 (.branch 20 row68_81 row68_29) (.branch 22 row68_14 (.branch 23 row68_24 row68_70))) (.branch 26 (.branch 25 row68_222 row68_229) (.branch 27 row68_131 (.branch 28 row68_117 row68_391)))) (.branch 34 (.branch 31 (.branch 30 row68_63 row68_542) (.branch 32 row68_347 (.branch 33 row68_367 row68_46))) (.branch 36 (.branch 35 row68_813 row68_487) (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22)))) (.num 0))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22)))) (.num 8))))) (.leaf (.lt (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 6))) (.mulL 12 (.var 7))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 37 (.step 35 (.step 27 (.step 36 (.sum 7 9 47866300430404389959101005721159752) (.sum 5 7 50518721422392596390054604)) (.step 36 (.sum 13 9 1743886526486260209773609401606867648) (.step 31 (.step 33 (.step 30 (.sum 13 9 1743734952478370652497044022318205632) (.step 29 (.sum 9 9 92134788434058763757350564833932000) (.sum 13 9 1743886526486260209791401536449886926))) (.step 28 (.sum 5 7 50518721423766985924684512) (.step 33 (.sum 13 10 23214617440585096185883173165828414769856) (.sum 5 7 50518721428164495498654432)))) (.sum 13 10 23214617440585094628291238114328711207628)))) (.sum 9 11 7974741842277871009601997927874952410954432)) (.step 35 (.sum 17 11 4518970247668789247454889798353687322616865484) (.step 27 (.sum 21 12 2217267874805653288823684712690476545419556011195072) (.step 32 (.sum 19 13 8320607009938377610281172662031508520648248368760558272) (.step 23 (.sum 17 11 4519467570098473317332568909149344773917319884) (.step 36 (.sum 13 9 1743886526486260209773609401606867648) (.step 15 (.step 19 (.step 32 (.sum 33 16 1404874351207227292508843813988125852850802155482182622198304341262848704) (.sum 9 16 1416525665089353301679018821705056103678389612210516659307616960)) (.sum 25 15 161490253751991279877775382715991095322543823623850087237882680012)) (.step 34 (.step 19 (.step 32 (.sum 33 17 47473514075994624668458850162286748819534306438053915204032635600545810993856) (.sum 9 17 13054700529463480028273837460833797051500038666132124733255767628480)) (.sum 25 16 4134150496050976764871049797529372040257122064890519631483717882680012)) (.step 24 (.sum 17 17 344531241625140152984311930549293700761672963266650622584366797143347916) (.sum 7 14 233727217582100141187593481099977392097773532275871436))))))))))
  ⟨⟨⟨⟨⟨w,g9⟩,⟨j,c6⟩⟩,⟨⟨b3,e0⟩,⟨y,⟨t,p9⟩⟩⟩⟩,⟨⟨⟨f3,C⟩,⟨d6,⟨r,b6⟩⟩⟩,⟨⟨f,g6⟩,⟨u,⟨b1,c1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rowX63,I⟩,⟨a0,⟨A,Q⟩⟩⟩,⟨⟨b2,b0⟩,⟨b4,⟨d0,m8⟩⟩⟩⟩,⟨⟨⟨d9,c5⟩,⟨n3,⟨plusaug33,plusparA2⟩⟩⟩,⟨⟨plusplG,plusplX⟩,⟨plustail28,⟨plustail29,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
theorem tree65hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0≤ i-b)
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (A:0≤ 1+2*d-o)
 (V:0≤ g)
 (x:0≤ yy)
 (c0:0≤ -g∨0≤ -yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (g4:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (old62:0≤ 2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (pluscut10:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (pluscut6:0≤ (-4)-(4*g-1*xr+rB)∨0≤ (4*g-1*xr+rB)-(0))
 (plusnnI:0≤ i)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 row68_69 row68_11) (.branch 3 row68_25 (.branch 4 row68_7 row68_4))) (.branch 7 (.branch 6 row68_5 row68_17) (.branch 8 row68_13 (.branch 9 row68_10 row68_3)))) (.branch 15 (.branch 12 (.branch 11 row68_26 row68_0) (.branch 13 row68_79 (.branch 14 row68_35 row68_80))) (.branch 17 (.branch 16 row68_1 row68_108) (.branch 18 row68_95 (.branch 19 row68_81 row68_29))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 row68_14 row68_22) (.branch 23 row68_40 (.branch 24 row68_28 row68_37))) (.branch 27 (.branch 26 row68_181 row68_209) (.branch 28 row68_21 (.branch 29 row68_124 row68_117)))) (.branch 35 (.branch 32 (.branch 31 row68_455 row68_399) (.branch 33 row68_724 (.branch 34 row68_54 row68_164))) (.branch 37 (.branch 36 row68_604 row68_810) (.branch 38 row68_6 (.branch 39 row68_57 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 2 (.var 6))) (.mulL 8 (.var 7))) (.mulL 3 (.var 8))) (.mulL 2 (.var 9))) (.mulL 1 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 29 (.sum 3 6 754726377922369864448) (.step 16 (.sum 34 12 532276556776044692820653306497631164614936833168134874) (.step 38 (.step 34 (.step 33 (.sum 17 14 64955620059158142852245195095590224588933444887193378376386) (.step 33 (.sum 19 13 26401675755807248268494344826074605967927121653257145024) (.step 33 (.sum 17 14 64955620013602978811501725421460576010895914021572409839298) (.sum 5602 7 204401077993018925031338554737127845782871520962)))) (.step 34 (.sum 19 13 8252263704464635886638982615055636819372170535090009164) (.sum 19 13 14174980891611046960563705090074218609881846946395862092))) (.step 35 (.sum 10 14 37705653569760042122681424716298611495733415693119061068) (.step 31 (.step 36 (.step 18 (.sum 292 16 359387080303361253484114598888445305353984993621834210398367606419808239906737717510874) (.sum 387 17 14676574023278038732730421530544739190148982823275157185251807563614278349319095078319953930970)) (.step 30 (.step 12 (.sum 352 19 515267180456508381396683970731293395929884007660149281211667502809419433018630869299706571157106803782362) (.step 18 (.sum 62 19 2503384461520962983342865136269668389104832418966054735302531223622403515111791786279160908) (.step 33 (.sum 208 18 96663761673844531359735511464098579921355729246527340256096376458988000599654922495143897701453) (.step 33 (.sum 58 20 116900021009664858227354311910947706049296085480742825824997333454641219115619946961304298050242) (.step 33 (.sum 32 16 259790653689703770857771829949971872593509369137017062087985709470589636) (.sum 5602 7 204401077993018925031338554737127845782871520962)))))) (.step 17 (.sum 9 12 157000441741690840283596118291914489176800885440) (.step 17 (.sum 50 18 1485492504524444174835024752930249910688530581205284270997910039726114137936112552662) (.sum 45 18 169742173022385289363734432448551223497323128862386591956673990699713310165181023962))))) (.sum 9 15 153630958359872065032742815761071435029432369516576224496342))))))
  ⟨⟨⟨⟨⟨h,q⟩,⟨y,⟨K,p⟩⟩⟩,⟨⟨J,a7⟩,⟨c6,⟨a9,A⟩⟩⟩⟩,⟨⟨⟨V,x⟩,⟨c0,⟨t,e2⟩⟩⟩,⟨⟨d0,M⟩,⟨n,⟨b9,S⟩⟩⟩⟩⟩,⟨⟨⟨⟨Q,c4⟩,⟨c3,⟨c1,E⟩⟩⟩,⟨⟨d9,F⟩,⟨l6,⟨h3,e7⟩⟩⟩⟩,⟨⟨⟨e5,g4⟩,⟨old62,⟨plusadv12,plusaug2⟩⟩⟩,⟨⟨pluscut10,pluscut6⟩,⟨plusnnI,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
theorem tree65ns {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a0:0≤ a)
 (d1:0≤ z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (f3:0≤ y)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P):
 0≤2*k-1*l-2*s+1*o+8*i+2*P+1:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 25 (.branch 23 (.branch 22 (.leaf zz) (.leaf y)) (.branch 24 (.leaf g₁) (.leaf zd))) (.branch 27 (.branch 26 (.leaf P) (.leaf rA)) (.branch 28 (.leaf rB) (.leaf rC))))))
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_27 (.branch 2 row68_11 row68_25)) (.branch 4 row68_8 (.branch 5 row68_18 row68_17))) (.branch 9 (.branch 7 row68_13 (.branch 8 row68_10 row68_2)) (.branch 11 (.branch 10 row68_50 row68_30) (.branch 12 row68_21 row68_34)))) (.branch 19 (.branch 16 (.branch 14 row68_38 (.branch 15 row68_48 row68_49)) (.branch 17 row68_182 (.branch 18 row68_1 row68_108))) (.branch 22 (.branch 20 row68_15 (.branch 21 row68_123 row68_42)) (.branch 24 (.branch 23 row68_100 row68_71) (.branch 25 row68_44 (.leaf (.lt (.add (.add (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 2 (.var 2))) (.mulL 1 (.var 5))) (.mulL 8 (.var 7))) (.mulL 2 (.var 25))) (.num 1)) (.num 0))))))))
  (.step 21 (.sum 29 13 2280222884817140564431216471555451987220295820943603163868) (.step 21 (.step 16 (.sum 5 8 444100073556151873421411781322) (.sum 5 8 444100073556863807200381012682)) (.step 18 (.sum 3 7 891669948185549597744848) (.step 20 (.step 23 (.sum 5 9 1956260823245067945417538121444060) (.sum 5 11 13250998053523375381420228256618884837084)) (.step 16 (.step 22 (.sum 5 11 21420556068542426598429830453654312925904) (.sum 9 12 195618416194766077737378996809056637418455027408)) (.step 23 (.sum 21 12 9332947592175896519297451201406246284519905277345500) (.sum 9 13 786185828364574792432452826883189758684122354929360)))))))
  ⟨⟨⟨⟨j4,⟨U,d0⟩⟩,⟨a0,⟨d1,d4⟩⟩⟩,⟨⟨a9,⟨Q,w⟩⟩,⟨⟨f3,b9⟩,⟨b0,b1⟩⟩⟩⟩,⟨⟨⟨a1,⟨x,rowX63⟩⟩,⟨c5,⟨p,V⟩⟩⟩,⟨⟨a3,⟨u,c⟩⟩,⟨⟨b4,A⟩,⟨F,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
