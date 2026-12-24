import ProximityPrize.SubmissionBinaryLower.CompanionOddNq64
import ProximityPrize.SubmissionBinaryLower.CompanionNq63
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64nq {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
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
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (g2:0≤ -a+o+yy-R+g-zz)
 (b9:0≤ -xr+yr∨0≤ yr)
 (a3:0≤ -xr∨0≤ -yr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (c7:0≤ -1-d∨0≤ d)
 (I8:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (m7:0≤ yy+g-rC∨0≤ -2-yy-g+rC)
 (q6:0≤ -2+k-2*zz∨0≤ -k+2*zz)
 (q3:0≤ -xr+2*P-rB∨0≤ -2+xr-2*P+rB)
 (N0:0≤ -2-xr+4*g₁-rB∨0≤ xr-4*g₁+rB)
 (w8:0≤ -xr+4*g₁-rB∨0≤ -2+xr-4*g₁+rB)
 (V1:0≤ -k+2*d+2*P∨0≤ -2+k-2*d-2*P)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug8:0≤ 1+o)
 (pluscut1:0≤ (0)-(rB)∨0≤ (rB)-(2))
 (plusex0:0≤ exc)
 (plusex1:0≤ -e∨0≤ i-1∨0≤ H-1∨0≤ -a∨0≤ exc-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy):
 0≤8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*exc:=by
 by_contra! bad62
 rcases m7 with m7|m7
 ·rcases I8 with I8|I8
  ·rcases c7 with c7|c7
   ·linarith only[A,I,I8,c7,d9,e2,e5,e7,h,plusaug20]
   ·rcases c0 with c0|c0
    ·rcases C with C|C
     ·rcases c with c|c|c
      ·linarith only[I8,bad62,c,c3,d9,e2,e5,e7,h,h3,old62,plusex0,x]
      ·linarith only[C,I8,M,a1,b3,bad62,c,c1,c3,c7,c8,d9,e2,e5,h,h3,n,old62,plusex0,r,x]
      ·rcases v with v|v
       ·linarith only[I8,a5,bad62,c,c0,c3,d9,e5,h,h3,n,old62,plusaug20,plusex0,r,t,v,x]
       ·linarith only[C,E,I8,a5,b3,bad62,c,c3,c7,c8,d9,e5,h3,m7,n,old62,plusaug20,plusex0,r,v,x]
     ·rcases c with c|c|c
      ·linarith only[C,E,G,I8,M,bad62,c,c3,c7,d9,e2,e5,h,h3,n,old62,plusex0,t,x]
      ·linarith only[C,E,G,I8,M,a1,bad62,c,c1,c3,c7,e2,e5,h,h3,n,old62,plusex0,x]
      ·linarith only[C,E,G,I8,M,a5,bad62,c,c0,c3,c7,c8,d9,e2,e5,h,h3,n,old62,plusex0,r,x]
    ·rcases N0 with N0|N0
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[I8,bad62,c,c3,d9,e2,e5,e7,h,h3,old62,plusex0,x]
       ·linarith only[C,I8,M,a1,b3,bad62,c,c1,c3,c7,c8,d9,e2,e5,h,h3,n,old62,plusex0,r,x]
       ·rcases v with v|v
        ·linarith only[C,I8,N0,a5,b1,b3,bad62,c,d9,e5,h,h3,n,old62,plusaug20,plusex0,r,t,v,x]
        ·linarith only[C,E,I8,a5,b3,bad62,c,c3,c7,c8,d9,e5,h3,m7,n,old62,plusaug20,plusex0,r,v,x]
      ·rcases c with c|c|c
       ·linarith only[C,E,G,I8,M,bad62,c,c3,c7,d9,e2,e5,h,h3,n,old62,plusex0,t,x]
       ·linarith only[C,E,G,I8,M,a1,bad62,c,c1,c3,c7,e2,e5,h,h3,n,old62,plusex0,x]
       ·linarith only[C,E,G,I8,M,N0,a5,b1,bad62,c,c7,d9,e5,h3,n,old62,p,plusex0,r,x]
     ·rcases c with c|c|c
      ·linarith only[I8,M,N0,a5,a7,bad62,c,c3,d9,e2,e5,h,h3,old62,plusex0,t,x]
      ·linarith only[F,I8,N0,a1,a7,bad62,c,c0,c1,c3,d9,e2,e5,h,h3,old62,plusex0,x]
      ·linarith only[F,I8,N0,a5,a7,bad62,c,c0,c3,d9,e2,e5,h,h3,old62,plusex0,r,x]
  ·rcases pluscut1 with pluscut1|pluscut1
   ·rcases b9 with b9|b9
    ·rcases a8 with a8|a8
     ·rcases c0 with c0|c0
      ·rcases a3 with a3|a3
       ·rcases C with C|C
        ·rcases N0 with N0|N0
         ·rcases q6 with q6|q6
          ·rcases V1 with V1|V1
           ·rcases c with c|c|c
            ·rcases v with v|v
             ·linarith only[A,C,E,G,I,V,a9,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,p,pluscut1,plusex0,q6,score62,v,x]
             ·linarith only[A,C,E,I,I8,V,b2,b3,bad62,c,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
            ·linarith only[A,C,E,G,I,I8,L,M,V,V1,a1,a9,b1,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,q6,score62]
            ·rcases s8 with s8|s8
             ·linarith only[I8,a5,a8,b8,bad62,c,c3,e2,e7,old62,pluscut1,plusex0,s8,x]
             ·rcases v with v|v
              ·linarith only[C,N0,V,V1,a5,a8,b1,b2,b3,b8,b9,bad62,c,d9,h,n,old62,pluscut1,plusex0,s8,score62,v]
              ·linarith only[A,C,E,I,V,V1,a5,a8,b1,b2,b3,b8,b9,bad62,c,d9,h,m7,n,old62,p,plusex0,s8,score62,v]
           ·rcases c with c|c|c
            ·rcases v with v|v
             ·linarith only[A,C,E,G,I,L,V,V1,Xh,a8,b1,b2,b3,b8,b9,bad62,c,d9,h,n,old62,pluscut1,plusex0,q6,v,x]
             ·linarith only[A,C,E,G,I,L,U,V,V1,Xh,a8,b1,b2,b3,b8,b9,bad62,c,d9,h,n,old62,plusex0,v,x]
            ·linarith only[I8,L,M,V,V1,Xh,a1,a3,b1,bad62,c,d9,j,old62,pluscut1,plusex0,x]
            ·rcases v with v|v
             ·linarith only[A,C,I,I8,L,N0,V1,a5,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,pluscut1,plusex0,q,v,x]
             ·linarith only[A,C,E,G,I,I8,L,U,V1,a5,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,pluscut1,plusex0,q,v,x]
          ·rcases plusred with plusred|plusred
           ·rcases c7 with c7|c7
            ·linarith only[a9,c7,e2,e7,plusred]
            ·rcases v with v|v
             ·rcases c with c|c|c
              ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
              ·linarith only[C,I8,V,a1,a3,b1,b2,b3,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
              ·linarith only[I8,N0,V,Xh,a0,a5,a8,b1,b2,b8,b9,bad62,c,h,j,n,pluscut1,plusex0,plusred,q,r,v,x]
             ·rcases c with c|c|c
              ·linarith only[C,E,V,b1,b3,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,plusex0,plusred,score62,v,x]
              ·linarith only[C,E,I8,L,V,a1,a3,b1,b3,bad62,c,c1,c7,d9,e2,h,m7,n,old62,pluscut1,plusex0,plusred,score62,v,x]
              ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
           ·rcases c with c|c|c
            ·linarith only[C,I8,M,V,b1,b2,b3,b9,bad62,c,e2,g2,h,n,old62,p,pluscut1,plusex0,plusred,q,q6,r,score62,x]
            ·linarith only[C,I8,M,V,Xh,a0,a1,a3,a9,b1,b2,b3,bad62,c,c1,h,n,old62,pluscut1,plusex0,score62,x]
            ·rcases v with v|v
             ·linarith only[C,I8,N0,a0,a8,b1,b2,b3,b8,bad62,c,g2,h,j,n,pluscut1,plusex0,plusred,q,q6,r,v,x]
             ·linarith only[C,I8,N0,U,a5,a8,b1,b2,b3,b8,bad62,c,c0,d9,g2,h,m7,n,old62,pluscut1,plusex0,plusred,q6,r,v,x]
         ·rcases c with c|c|c
          ·linarith only[C,I8,M,N0,V,a5,b1,b2,b3,b9,bad62,c,e2,h,n,old62,p,pluscut1,plusex0,r,score62,x]
          ·linarith only[C,I8,M,N0,V,a1,a3,a9,b1,b2,b3,bad62,c,c0,d9,e2,h,n,old62,pluscut1,plusex0,score62,x]
          ·rcases V1 with V1|V1
           ·linarith only[I8,M,N0,V1,a5,b1,b9,bad62,c,c0,d9,n,old62,p,pluscut1,plusex0,r,x]
           ·linarith only[A,I,I8,L,M,N0,V1,a5,a8,b1,b8,b9,bad62,c,c0,h,j,n,pluscut1,plusex0,q,x]
        ·rcases c with c|c|c
         ·rcases c7 with c7|c7
          ·linarith only[A,C,E,G,I,I8,M,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,x]
          ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
         ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
         ·rcases q6 with q6|q6
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[A,C,E,G,I,I8,L,M,V,a5,a8,b1,b8,b9,bad62,c,d9,n,old62,pluscut1,plusex0,pluspolar62,q6,r,score62,x]
           ·linarith only[A,C,E,G,I,I8,L,M,V,a5,a8,b1,b8,b9,bad62,c,e2,n,old62,pluscut1,plusex0,pluspolar62,q6,score62,t,x]
          ·linarith only[C,I8,M,b1,b9,bad62,c,c0,d9,n,old62,p,pluscut1,plusex0,q6,r,x]
       ·rcases N0 with N0|N0
        ·rcases q6 with q6|q6
         ·rcases D with D|D
          ·rcases c7 with c7|c7
           ·linarith only[D,a9,c7,e2,e7]
           ·rcases v with v|v
            ·rcases c with c|c|c
             ·linarith only[E,G,L,V,Xh,bad62,c,c7,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
             ·linarith only[E,G,I8,L,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
             ·linarith only[D,E,G,N0,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,n,old62,pluscut1,plusex0,q,q6,r,v,x]
            ·rcases c with c|c|c
             ·linarith only[D,E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,v,x]
             ·linarith only[E,G,I8,L,M,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,x]
             ·linarith only[D,E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,q,r,v,x]
          ·rcases v with v|v
           ·rcases c with c|c|c
            ·linarith only[A,E,G,I,L,V,Xh,b2,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,E,G,I,I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,E,G,I,I8,L,V,Xh,a5,a8,b8,bad62,c,c0,d9,h,n,p,pluscut1,plusex0,q6,v,x]
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
             ·linarith only[A,E,G,I,I8,M,V,Xh,a1,a3,a9,bad62,c,c4,c7,d9,e2,h,pluscut1,plusex0,q6,x]
             ·linarith only[A,D,E,G,I,I8,U,V,Xh,a0,a8,b2,b8,bad62,c,c2,c7,e7,n,pluscut1,plusex0,r,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a9,b1,b9,bad62,c,c7,e2,h,m7,n,old62,p,pluscut1,plusex0,q6,v,x]
             ·linarith only[E,G,I8,L,M,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,x]
             ·rcases V1 with V1|V1
              ·rcases C with C|C
               ·linarith only[C,E,I8,V1,a5,a8,b1,b3,b8,b9,bad62,c,c7,d9,h,m7,n,old62,p,pluscut1,plusex0,r,v,x]
               ·linarith only[C,E,G,I8,L,N0,U,V1,a5,b1,bad62,c,c7,d9,m7,n,old62,p,pluscut1,plusex0,q6,r,v]
              ·rcases C with C|C
               ·linarith only[A,C,E,G,I,I8,L,U,V1,a5,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,pluscut1,plusex0,q,v,x]
               ·linarith only[A,C,E,G,I,I8,L,N0,U,V1,a8,b1,b8,bad62,c,h,j,n,plusex0,q,v,x]
         ·rcases plusred with plusred|plusred
          ·rcases c7 with c7|c7
           ·linarith only[a9,c7,e2,e7,plusred]
           ·rcases v with v|v
            ·rcases c with c|c|c
             ·linarith only[L,V,Xh,a3,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
             ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
             ·linarith only[I8,N0,V,Xh,a0,a5,a8,b1,b2,b8,b9,bad62,c,h,j,n,pluscut1,plusex0,plusred,q,r,v,x]
            ·rcases c with c|c|c
             ·linarith only[E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,plusred,v,x]
             ·linarith only[E,I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,c8,d9,e2,h,m7,old62,pluscut1,plusex0,v,x]
             ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
          ·rcases v with v|v
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,I,I8,b2,bad62,c,c3,c7,e7,old62,pluscut1,plusex0,x]
             ·linarith only[A,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,h,pluscut1,plusex0,v,x]
             ·linarith only[A,I,I8,V,Xh,a0,a8,b2,b8,bad62,c,c0,c7,g2,h,n,pluscut1,plusex0,plusred,q6,t,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,e2,h,n,old62,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v,x]
             ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
             ·rcases C with C|C
              ·linarith only[C,I8,N0,a0,a8,b1,b2,b3,b8,bad62,c,g2,h,j,n,pluscut1,plusex0,plusred,q,q6,r,v,x]
              ·linarith only[C,E,G,I8,N0,a3,b1,bad62,c,c0,c7,d9,n,old62,p,pluscut1,plusex0,q6,r,v,x]
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
             ·linarith only[A,E,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,e2,m7,pluscut1,plusex0,v,x]
             ·linarith only[A,I,I8,U,V,Xh,a0,a8,b2,b8,bad62,c,c0,c7,g2,h,n,pluscut1,plusex0,plusred,q6,t,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,pluscut1,plusex0,v,x]
             ·linarith only[I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,d9,e2,h,m7,old62,pluscut1,plusex0,plusred,q6,v,x]
             ·rcases C with C|C
              ·linarith only[C,I8,N0,U,a5,a8,b1,b2,b3,b8,bad62,c,c7,d9,g2,h,m7,n,old62,pluscut1,plusex0,plusred,q6,r,v,x]
              ·linarith only[C,E,G,I8,N0,U,a3,b1,bad62,c,c0,c7,d9,n,old62,p,plusex0,q6,r,v,x]
        ·rcases c with c|c|c
         ·linarith only[I8,L,M,N0,a5,b1,b9,bad62,c,c0,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
         ·linarith only[I8,L,M,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,x]
         ·rcases V1 with V1|V1
          ·linarith only[I8,M,N0,V1,a5,b1,b9,bad62,c,c0,d9,n,old62,p,pluscut1,plusex0,r,x]
          ·linarith only[A,I,I8,L,M,N0,V1,a5,a8,b1,b8,b9,bad62,c,c0,h,j,n,pluscut1,plusex0,q,x]
      ·rcases D with D|D
       ·rcases N0 with N0|N0
        ·rcases c with c|c|c
         ·rcases v with v|v
          ·linarith only[D,L,V,Xh,b1,b2,b9,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,q,v,x]
          ·linarith only[D,E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,v,x]
         ·linarith only[D,I8,L,M,V,Xh,a1,b1,b9,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,q,x]
         ·rcases v with v|v
          ·linarith only[D,I8,N0,V,Xh,a0,a5,a8,b1,b2,b8,b9,bad62,c,h,j,n,pluscut1,plusex0,q,r,v,x]
          ·linarith only[D,E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,q,r,v,x]
        ·rcases c with c|c|c
         ·linarith only[D,L,M,N0,V,Xh,a5,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,q,x]
         ·linarith only[D,I8,L,M,V,Xh,a1,b1,b9,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,q,x]
         ·rcases v with v|v
          ·linarith only[D,F,I8,V,Xh,a5,a8,b1,b2,b8,b9,bad62,c,c0,d9,h,n,old62,pluscut1,plusex0,q,r,v,x]
          ·linarith only[D,E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,q,r,v,x]
       ·rcases N0 with N0|N0
        ·rcases a3 with a3|a3
         ·rcases C with C|C
          ·rcases q6 with q6|q6
           ·rcases V1 with V1|V1
            ·rcases c with c|c|c
             ·rcases v with v|v
              ·linarith only[A,C,E,G,I,V,a9,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,p,pluscut1,plusex0,q6,score62,v,x]
              ·linarith only[A,C,E,I,I8,V,b2,b3,bad62,c,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
             ·linarith only[A,C,E,G,I,I8,L,M,V,V1,a1,a9,b1,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,q6,score62]
             ·rcases s8 with s8|s8
              ·linarith only[I8,a5,a8,b8,bad62,c,c3,e2,e7,old62,pluscut1,plusex0,s8,x]
              ·rcases v with v|v
               ·linarith only[C,N0,V,V1,a5,a8,b1,b2,b3,b8,b9,bad62,c,d9,h,n,old62,pluscut1,plusex0,s8,score62,v]
               ·linarith only[A,C,D,E,I,V,V1,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,h,m7,n,old62,p,plusex0,s8,score62,v]
            ·rcases c with c|c|c
             ·rcases v with v|v
              ·linarith only[A,C,E,G,I,L,V,V1,Xh,a8,b1,b2,b3,b8,b9,bad62,c,d9,h,n,old62,pluscut1,plusex0,q6,v,x]
              ·linarith only[A,C,E,G,I,L,U,V,V1,Xh,a8,b1,b2,b3,b8,b9,bad62,c,d9,h,n,old62,plusex0,v,x]
             ·linarith only[I8,L,M,V,V1,Xh,a1,a3,b1,bad62,c,d9,j,old62,pluscut1,plusex0,x]
             ·rcases v with v|v
              ·linarith only[A,C,I,I8,L,N0,V1,a5,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,pluscut1,plusex0,q,v,x]
              ·linarith only[A,C,E,G,I,I8,L,U,V1,a5,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,pluscut1,plusex0,q,v,x]
           ·rcases plusred with plusred|plusred
            ·rcases c7 with c7|c7
             ·linarith only[a9,c7,e2,e7,plusred]
             ·rcases v with v|v
              ·rcases c with c|c|c
               ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
               ·linarith only[C,I8,V,a1,a3,b1,b2,b3,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
               ·linarith only[I8,N0,V,Xh,a0,a5,a8,b1,b2,b8,b9,bad62,c,h,j,n,pluscut1,plusex0,plusred,q,r,v,x]
              ·rcases c with c|c|c
               ·linarith only[C,E,V,b1,b3,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,plusex0,plusred,score62,v,x]
               ·linarith only[C,E,I8,L,V,a1,a3,b1,b3,bad62,c,c1,c7,d9,e2,h,m7,n,old62,pluscut1,plusex0,plusred,score62,v,x]
               ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
            ·rcases c with c|c|c
             ·linarith only[C,I8,M,V,b1,b2,b3,b9,bad62,c,e2,g2,h,n,old62,p,pluscut1,plusex0,plusred,q,q6,r,score62,x]
             ·linarith only[C,I8,M,V,Xh,a0,a1,a3,a9,b1,b2,b3,bad62,c,c1,h,n,old62,pluscut1,plusex0,score62,x]
             ·rcases v with v|v
              ·linarith only[C,I8,N0,a0,a8,b1,b2,b3,b8,bad62,c,g2,h,j,n,pluscut1,plusex0,plusred,q,q6,r,v,x]
              ·linarith only[C,D,I8,N0,U,a5,a8,b1,b2,b3,b8,bad62,c,c2,d9,g2,h,m7,n,old62,pluscut1,plusex0,plusred,q6,r,v,x]
          ·rcases c with c|c|c
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[A,C,E,G,I,L,M,V,Xh,b2,bad62,c,d4,d9,e2,h,n,old62,plusaug41,plusex0,x]
            ·linarith only[A,C,D,E,G,I,I8,L,M,N0,b1,bad62,c,c2,d9,e2,h,n,old62,plusaug41,plusex0,x]
            ·linarith only[A,C,E,G,I,L,M,V,Xh,b2,bad62,c,d9,e2,h,n,plusaug41,plusex0,x]
           ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
           ·linarith only[A,C,E,G,I,I8,L,M,N0,a5,b1,bad62,c,d9,e5,j,n,old62,p,plusex0,r,x]
         ·rcases q6 with q6|q6
          ·rcases v with v|v
           ·rcases c with c|c|c
            ·linarith only[A,E,G,I,L,V,Xh,b2,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,E,G,I,I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,E,G,I,I8,L,V,Xh,a5,a8,b8,bad62,c,d9,h,n,p,pluscut1,plusex0,q,q6,v,x]
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
             ·linarith only[A,E,G,I,I8,M,V,Xh,a1,a3,a9,bad62,c,c4,c7,d9,e2,h,pluscut1,plusex0,q6,x]
             ·linarith only[A,D,E,G,I,I8,U,V,Xh,a0,a8,b2,b8,bad62,c,c2,c7,e7,n,pluscut1,plusex0,r,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a9,b1,b9,bad62,c,c7,e2,h,m7,n,old62,p,pluscut1,plusex0,q6,v,x]
             ·linarith only[E,G,I8,L,M,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,x]
             ·rcases V1 with V1|V1
              ·rcases C with C|C
               ·linarith only[C,E,I8,V1,a5,a8,b1,b3,b8,b9,bad62,c,c7,d9,h,m7,n,old62,p,pluscut1,plusex0,r,v,x]
               ·linarith only[C,E,G,I8,L,N0,U,V1,a5,b1,bad62,c,c7,d9,m7,n,old62,p,pluscut1,plusex0,q6,r,v]
              ·rcases C with C|C
               ·linarith only[A,C,E,G,I,I8,L,U,V1,a5,a8,b1,b3,b8,b9,bad62,c,h,j,n,p,pluscut1,plusex0,v,x]
               ·linarith only[A,C,E,G,I,I8,L,N0,U,V1,a8,b1,b8,bad62,c,h,j,n,plusex0,q,v,x]
          ·rcases plusred with plusred|plusred
           ·rcases c7 with c7|c7
            ·linarith only[a9,c7,e2,e7,plusred]
            ·rcases v with v|v
             ·rcases c with c|c|c
              ·linarith only[L,V,Xh,a3,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
              ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
              ·linarith only[I8,N0,V,Xh,a0,a5,a8,b1,b2,b8,b9,bad62,c,h,j,n,pluscut1,plusex0,plusred,q,r,v,x]
             ·rcases c with c|c|c
              ·linarith only[E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,plusred,v,x]
              ·linarith only[E,I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,c8,d9,e2,h,m7,old62,pluscut1,plusex0,v,x]
              ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
           ·rcases v with v|v
            ·rcases c7 with c7|c7
             ·rcases c with c|c|c
              ·linarith only[A,I,I8,b2,bad62,c,c3,c7,e7,old62,pluscut1,plusex0,x]
              ·linarith only[A,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,h,pluscut1,plusex0,v,x]
              ·linarith only[A,D,I,I8,a8,b2,b8,bad62,c,c2,c3,c7,d9,e7,h,old62,pluscut1,plusex0,x]
             ·rcases c with c|c|c
              ·rcases C with C|C
               ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,e2,h,n,old62,p,pluscut1,plusex0,r,score62,v,x]
               ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v,x]
              ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
              ·rcases C with C|C
               ·linarith only[C,I8,N0,a0,a8,b1,b2,b3,b8,bad62,c,g2,h,j,n,pluscut1,plusex0,plusred,q,q6,r,v,x]
               ·linarith only[C,E,G,I8,N0,a3,a5,b1,bad62,c,c7,d9,n,old62,p,pluscut1,plusex0,q6,r,v,x]
            ·rcases c7 with c7|c7
             ·rcases c with c|c|c
              ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
              ·linarith only[A,E,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,e2,m7,pluscut1,plusex0,v,x]
              ·linarith only[A,D,E,G,I,I8,U,V,Xh,a0,a8,b2,b8,bad62,c,c2,c7,e7,n,pluscut1,plusex0,r,v,x]
             ·rcases c with c|c|c
              ·rcases C with C|C
               ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
               ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,pluscut1,plusex0,v,x]
              ·linarith only[I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,d9,e2,h,m7,old62,pluscut1,plusex0,plusred,q6,v,x]
              ·rcases C with C|C
               ·linarith only[C,I8,N0,U,a5,a8,b1,b2,b3,b8,bad62,c,c7,d9,g2,h,m7,n,old62,pluscut1,plusex0,plusred,q6,r,v,x]
               ·linarith only[C,E,G,I8,N0,U,a3,a5,b1,bad62,c,c7,d9,n,old62,p,plusex0,q6,r,v,x]
        ·rcases q6 with q6|q6
         ·rcases c with c|c|c
          ·linarith only[A,E,G,I,I8,L,M,N0,a5,a9,b9,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,x]
          ·linarith only[A,E,G,I,I8,L,M,V,Xh,a1,a9,b1,b9,bad62,c,c8,e2,h,n,old62,pluscut1,plusex0,q6,x]
          ·linarith only[A,E,G,I,I8,L,M,N0,a5,a8,a9,b1,b8,b9,bad62,c,d9,h,j,n,old62,pluscut1,plusex0,q6,x]
         ·rcases c7 with c7|c7
          ·rcases c with c|c|c
           ·linarith only[A,D,I,I8,M,N0,V,Xh,a0,a7,b2,bad62,c,c2,c3,c7,e2,e7,pluscut1,plusex0,x]
           ·linarith only[A,I,I8,M,V,Xh,a0,a1,b2,bad62,c,c1,c7,e2,h,pluscut1,plusex0,x]
           ·linarith only[A,D,I,I8,M,N0,V,Xh,a0,a7,a8,b2,b8,bad62,c,c2,c3,c7,e2,pluscut1,plusex0,r,x]
          ·rcases v with v|v
           ·rcases c with c|c|c
            ·rcases C with C|C
             ·linarith only[C,I8,V,b2,b3,bad62,c,c1,e2,h,n,p,pluscut1,plusex0,r,score62,v,x]
             ·rcases a3 with a3|a3
              ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
              ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v,x]
            ·rcases a3 with a3|a3
             ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
             ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
            ·rcases C with C|C
             ·rcases a3 with a3|a3<;>linarith only[C,D,I8,V,a3,a5,a8,b1,b3,b8,b9,bad62,c,c0,d9,h,n,old62,pluscut1,plusex0,q,r,score62,v,x]
             ·rcases V1 with V1|V1
              ·rcases a3 with a3|a3
               ·linarith only[C,E,G,I8,M,V1,a3,a5,b1,bad62,c,c7,d9,n,old62,p,pluscut1,plusex0,r,x]
               ·linarith only[C,E,G,I8,V1,a3,a5,b1,b9,bad62,c,c7,d9,n,old62,p,pluscut1,plusex0,r,v,x]
              ·linarith only[A,C,D,E,G,I,I8,L,M,V1,a8,b8,bad62,c,c0,d4,d9,h,n,old62,pluscut1,plusex0,q,x]
           ·rcases c with c|c|c
            ·rcases V1 with V1|V1
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·rcases a3 with a3|a3
               ·linarith only[C,E,G,I8,L,U,V1,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v]
               ·linarith only[C,E,G,I8,L,V1,a3,b1,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,pluscut1,plusex0,v]
             ·linarith only[E,G,L,U,V,V1,Xh,bad62,c,c7,d9,n,p,plusex0,v,x]
            ·rcases a3 with a3|a3
             ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
             ·linarith only[E,I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,c8,d9,e2,h,m7,old62,pluscut1,plusex0,v,x]
            ·rcases s8 with s8|s8
             ·linarith only[E,G,I8,U,a0,a5,a8,b8,bad62,c,c3,c7,e2,n,old62,pluscut1,plusex0,r,s8,t,v,x]
             ·rcases V1 with V1|V1
              ·rcases a3 with a3|a3
               ·rcases C with C|C
                ·linarith only[C,E,I8,V,V1,a5,a8,b1,b3,b8,b9,bad62,c,c7,d9,h,m7,n,old62,p,pluscut1,plusex0,s8,score62,v]
                ·linarith only[C,E,G,I8,U,V,V1,a3,a5,b1,bad62,c,c7,d9,h,n,old62,p,pluscut1,plusex0,s8,score62,v,x]
               ·rcases C with C|C
                ·linarith only[C,E,I8,V,V1,a5,a8,b1,b3,b8,b9,bad62,c,c7,d9,h,m7,n,old62,p,pluscut1,plusex0,s8,score62,v]
                ·linarith only[C,E,G,I8,V,V1,a3,a5,b1,b9,bad62,c,c7,d9,h,m7,n,old62,p,pluscut1,plusex0,s8,score62,v,x]
              ·rcases C with C|C
               ·linarith only[A,C,D,I,I8,L,U,V1,a8,b1,b3,b8,b9,bad62,c,c0,d9,h,j,n,pluscut1,plusex0,q,q6,v,x]
               ·linarith only[A,C,D,E,G,I,I8,L,U,V1,a8,b8,bad62,c,c0,d4,d9,h,n,old62,pluscut1,plusex0,q,v,x]
     ·rcases c0 with c0|c0
      ·rcases a3 with a3|a3
       ·rcases C with C|C
        ·rcases N0 with N0|N0
         ·rcases q6 with q6|q6
          ·rcases V1 with V1|V1
           ·rcases c with c|c|c
            ·rcases v with v|v
             ·linarith only[A,C,E,G,I,V,a9,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,p,pluscut1,plusex0,q6,score62,v,x]
             ·linarith only[A,C,E,I,I8,V,b2,b3,bad62,c,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
            ·linarith only[A,C,E,G,I,I8,L,M,V,V1,a1,a9,b1,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,q6,score62]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·rcases v with v|v
              ·rcases D with D|D
               ·linarith only[D,E,G,V1,a5,bad62,c,d9,n,pluscut1,plusex0,pluspolar62,q,q6,r,t,v,x]
               ·linarith only[C,D,E,G,I8,V1,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,n,old62,p,pluscut1,plusex0,pluspolar62,q6,r,v,x]
              ·rcases D with D|D
               ·linarith only[D,E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,q,r,v,x]
               ·rcases s8 with s8|s8
                ·linarith only[C,D,E,G,I8,U,a8,b1,b3,b8,b9,bad62,c,j,n,p,pluscut1,plusex0,pluspolar62,q,r,s8,v,x]
                ·linarith only[A,C,D,E,G,I,U,V,V1,a5,b1,b3,b9,bad62,c,c2,d9,h,m7,n,old62,p,plusex0,s8,score62,v]
             ·linarith only[A,C,E,G,I,L,M,N0,V1,a8,b1,b3,b8,bad62,c,c0,d4,e5,h3,j,n,old62,plusex0,pluspolar62,q6,r]
           ·rcases c with c|c|c
            ·rcases v with v|v
             ·linarith only[A,C,E,G,I,L,V,V1,Xh,b1,b2,b3,b9,bad62,c,d9,n,old62,pluscut1,plusex0,q6,r,v,x]
             ·linarith only[A,C,E,G,I,L,U,V,V1,Xh,b1,b2,b3,b9,bad62,c,d9,n,old62,plusex0,r,v,x]
            ·linarith only[I8,L,M,V,V1,Xh,a1,a3,b1,bad62,c,d9,j,old62,pluscut1,plusex0,x]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·rcases v with v|v
              ·rcases D with D|D
               ·linarith only[D,F,N0,V,V1,Xh,a5,a8,b1,b2,b8,bad62,c,d9,e7,j,n,pluscut1,plusex0,pluspolar62,q,score62,v,x]
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,pluscut1,plusex0,plusex1,q,q6,r,v,x]
                ·linarith only[C,D,E,G,a8,b3,b8,bad62,c,c2,h3,n,p,pluscut1,plusex0,plusex1,pluspolar62,q,q6,r,v,x]
                ·linarith only[A,C,D,I,a8,b1,b3,b8,b9,bad62,c,c0,c2,d9,n,pluscut1,plusex0,plusex1,q,r,v,x]
                ·linarith only[C,D,E,G,L,a8,b3,b8,bad62,c,c2,d9,n,p,pluscut1,plusex0,plusex1,pluspolar62,q,q6,r,v,x]
                ·linarith only[A,C,D,I,a8,b3,b8,bad62,c,c0,d9,n,pluscut1,plusex1,pluspolar62,q,r,v,x]
              ·rcases D with D|D
               ·linarith only[D,E,F,L,V,V1,Xh,a5,a8,b8,bad62,c,d9,m7,n,plusex0,pluspolar62,q,score62,v,x]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[C,D,E,G,I8,L,U,V,a8,b1,b3,b8,b9,bad62,c,d4,n,old62,plusadv12,pluscut1,plusex0,plusex1,q,score62,v,x]
                 ·linarith only[D,I8,a8,b8,bad62,c,c2,c3,e7,old62,plusadv12,pluscut1,plusex0,plusex1,q,x]
                 ·linarith only[A,C,D,E,G,I,U,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,n,plusex0,plusex1,q,r,v,x]
                 ·linarith only[C,D,E,L,V1,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,m7,n,p,plusadv12,plusex0,plusex1,v,x]
                 ·linarith only[A,C,D,E,G,I,I8,U,V,V1,a8,b1,b3,b8,b9,bad62,c,c2,n,old62,p,plusadv12,pluscut1,plusex1,q,score62,v,x]
                ·linarith only[A,C,D,E,I,L,V1,a5,a8,b3,b8,bad62,c,d4,d9,m7,n,old62,p,plusadv12,plusex0,t,v,x]
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[A,C,D,E,G,I,I8,L,U,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,plusadv12,pluscut1,plusex0,plusex1,q,v,x]
                 ·linarith only[C,D,E,G,I8,U,a8,b1,b3,b8,b9,bad62,c,c2,h3,j,n,p,plusadv12,pluscut1,plusex0,plusex1,q,v,x]
                 ·linarith only[A,C,D,E,G,I,U,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,n,plusex0,plusex1,q,r,v,x]
                 ·linarith only[C,D,E,G,L,U,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,m7,n,p,plusadv12,plusex0,plusex1,q,v,x]
                 ·linarith only[C,D,E,G,U,V,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,n,old62,p,plusex1,pluspolar62,q,r,score62,v,x]
                ·linarith only[C,D,E,G,L,U,V1,b1,b3,b9,bad62,c,j,n,p,plusadv12,plusex0,q,r,v,x]
             ·linarith only[A,C,E,G,I,L,M,a8,b1,b3,b8,b9,bad62,c,c0,d4,h3,j,n,plusex0,pluspolar62,q,q6,r,x]
          ·rcases plusred with plusred|plusred
           ·rcases c7 with c7|c7
            ·linarith only[a9,c7,e2,e7,plusred]
            ·rcases v with v|v
             ·rcases c with c|c|c
              ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
              ·linarith only[C,I8,V,a1,a3,b1,b2,b3,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
              ·linarith only[I8,N0,V,Xh,a5,b1,b2,b9,bad62,c,c0,j,n,pluscut1,plusex0,plusred,q,r,v,x]
             ·rcases c with c|c|c
              ·linarith only[C,E,V,b1,b3,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,plusex0,plusred,score62,v,x]
              ·linarith only[C,E,I8,L,V,a1,a3,b1,b3,bad62,c,c1,c7,d9,e2,h,m7,n,old62,pluscut1,plusex0,plusred,score62,v,x]
              ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
           ·rcases c with c|c|c
            ·linarith only[C,I8,M,V,b1,b2,b3,b9,bad62,c,e2,g2,h,n,old62,p,pluscut1,plusex0,plusred,q,q6,r,score62,x]
            ·linarith only[C,I8,M,V,Xh,a0,a1,a3,a9,b1,b2,b3,bad62,c,c1,h,n,old62,pluscut1,plusex0,score62,x]
            ·rcases v with v|v
             ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
              ·linarith only[C,F,b1,b3,b9,bad62,c,c0,d9,g2,j,n,p,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
              ·rcases D with D|D
               ·linarith only[D,I8,N0,V,Xh,a5,b1,b2,b9,bad62,c,c0,j,n,pluscut1,plusex0,q,r,v,x]
               ·linarith only[C,D,I8,N0,a8,b1,b2,b3,b8,bad62,c,c2,d9,g2,j,n,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
              ·linarith only[C,b1,b3,b9,bad62,c,c0,d9,g2,j,n,plusaug20,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
             ·rcases s8 with s8|s8
              ·rcases D with D|D
               ·linarith only[D,E,F,I8,a0,a5,a8,b1,b2,b8,b9,bad62,c,j,m7,n,pluscut1,plusex0,q,r,s8,v,x]
               ·linarith only[C,D,E,G,I8,U,a8,b1,b3,b8,b9,bad62,c,c2,j,n,p,pluscut1,plusex0,q,r,s8,v,x]
              ·linarith only[C,N0,U,b1,b2,b3,b9,bad62,c,c0,d9,e5,g2,h,j,n,p,plusex0,plusred,q,q6,r,s8,v,x]
         ·rcases c with c|c|c
          ·linarith only[C,I8,M,N0,V,a5,b1,b2,b3,b9,bad62,c,e2,h,n,old62,p,pluscut1,plusex0,r,score62,x]
          ·linarith only[C,I8,M,N0,V,a1,a3,a9,b1,b2,b3,bad62,c,c0,d9,e2,h,n,old62,pluscut1,plusex0,score62,x]
          ·rcases v with v|v
           ·linarith only[I8,L,N0,a5,b1,b9,bad62,c,c0,j,n,p,pluscut1,plusex0,r,v,x]
           ·rcases c7 with c7|c7
            ·linarith only[A,E,I,N0,a5,a9,b9,bad62,c,c0,c7,d9,e2,e7,m7,n,pluscut1,plusex0,r,v,x]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·rcases V1 with V1|V1
              ·linarith only[E,I8,N0,V,V1,a5,b1,b9,bad62,c,c0,c7,d9,m7,n,old62,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[A,E,G,I,I8,L,N0,U,V1,a5,a7,a8,b8,b9,bad62,c,c0,d4,d9,n,pluscut1,plusex0,pluspolar62,q,r,v,x]
             ·linarith only[I8,M,N0,V,a3,a8,b1,b8,b9,bad62,c,c0,d4,n,old62,p,pluscut1,plusex0,pluspolar62,r,score62,x]
        ·rcases c with c|c|c
         ·rcases c7 with c7|c7
          ·linarith only[A,C,E,G,I,I8,M,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,x]
          ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
         ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
         ·rcases q6 with q6|q6
          ·rcases N0 with N0|N0
           ·linarith only[A,C,E,G,I,I8,L,M,N0,a5,b1,bad62,c,d9,e5,j,n,old62,p,plusex0,r,x]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[A,C,E,G,I,I8,L,M,N0,a5,a7,a8,b8,b9,bad62,c,d4,d9,n,p,pluscut1,plusex0,pluspolar62,q6,r,x]
            ·linarith only[A,C,E,G,I,L,M,a8,b1,b8,b9,bad62,c,c0,d4,h3,n,old62,plusex0,pluspolar62,q,q6,x]
          ·linarith only[C,I8,M,b1,b9,bad62,c,c0,d9,n,old62,p,pluscut1,plusex0,q6,r,x]
       ·rcases N0 with N0|N0
        ·rcases q6 with q6|q6
         ·rcases D with D|D
          ·rcases c7 with c7|c7
           ·linarith only[D,a9,c7,e2,e7]
           ·rcases v with v|v
            ·rcases c with c|c|c
             ·linarith only[E,G,L,V,Xh,bad62,c,c7,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
             ·linarith only[E,G,I8,L,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
             ·linarith only[D,E,G,N0,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,n,old62,pluscut1,plusex0,q,q6,r,v,x]
            ·rcases c with c|c|c
             ·linarith only[D,E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,v,x]
             ·linarith only[E,G,I8,L,M,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,x]
             ·linarith only[D,E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,q,r,v,x]
          ·rcases v with v|v
           ·rcases c with c|c|c
            ·linarith only[A,E,G,I,L,V,Xh,b2,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,E,G,I,I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
            ·rcases C with C|C
             ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
              ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,pluscut1,plusex0,plusex1,q,q6,r,v,x]
              ·linarith only[C,D,E,G,a8,b1,b3,b8,b9,bad62,c,c2,h3,j,n,p,pluscut1,plusex0,plusex1,q,q6,r,v,x]
              ·linarith only[A,C,D,I,a8,b1,b3,b8,b9,bad62,c,c0,c2,d9,n,pluscut1,plusex0,plusex1,q,r,v,x]
              ·linarith only[C,D,E,G,L,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,n,p,pluscut1,plusex0,plusex1,q,q6,r,v,x]
              ·linarith only[A,C,D,I,a8,b1,b3,b8,b9,bad62,c,c0,c2,d9,j,n,pluscut1,plusex1,q,r,v,x]
             ·linarith only[A,C,E,G,I,L,N0,b1,bad62,c,d9,j,n,plusex0,q,q6,r,v,x]
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
             ·linarith only[A,E,G,I,I8,M,V,Xh,a1,a3,a9,bad62,c,c4,c7,d9,e2,h,pluscut1,plusex0,q6,x]
             ·rcases C with C|C
              ·linarith only[A,C,D,E,G,I,I8,U,V,Xh,a8,b1,b3,b8,b9,bad62,c,c2,c7,d9,j,m7,n,pluscut1,plusex0,r,v,x]
              ·linarith only[A,C,D,E,G,I,V,Xh,a8,b1,b2,b8,b9,bad62,c,c2,c7,d9,e7,j,m7,n,plusex0,q6,r,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a9,b1,b9,bad62,c,c7,e2,h,m7,n,old62,p,pluscut1,plusex0,q6,v,x]
             ·linarith only[E,G,I8,L,M,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,x]
             ·rcases V1 with V1|V1
              ·rcases C with C|C
               ·rcases s8 with s8|s8
                ·linarith only[C,D,E,G,I8,U,a8,b1,b3,b8,b9,bad62,c,c2,j,n,p,pluscut1,plusex0,q,r,s8,v,x]
                ·linarith only[C,E,G,U,V,V1,a5,b1,b3,b9,bad62,c,c7,d9,h,n,old62,p,plusex0,s8,score62,v]
               ·linarith only[C,E,G,I8,L,N0,U,V1,a5,b1,bad62,c,c7,d9,m7,n,old62,p,pluscut1,plusex0,q6,r,v]
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·rcases s8 with s8|s8
                 ·linarith only[F,a8,b8,plusex1,s8]
                 ·rcases C with C|C
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[C,D,E,G,I8,L,U,V,b1,b3,b9,bad62,c,d4,n,old62,plusadv12,pluscut1,plusex0,plusex1,q,s8,score62,v,x]
                   ·linarith only[A,C,D,E,I,L,V1,a5,a8,b3,b8,bad62,c,d9,m7,n,p,plusadv12,plusex0,s8,t,v,x]
                   ·linarith only[A,C,D,E,G,I,L,U,b1,b3,b9,bad62,c,d9,h3,j,m7,n,plusadv12,plusex0,plusex1,q,s8,v,x]
                   ·linarith only[C,D,E,G,L,U,V1,b1,b3,b9,bad62,c,j,n,p,plusadv12,plusex0,q,r,v,x]
                  ·linarith only[A,C,E,G,I,I8,L,N0,U,V1,b1,bad62,c,d9,e5,j,n,p,plusex0,r,v,x]
                ·rcases C with C|C
                 ·linarith only[C,D,E,G,I8,U,a8,b3,b8,bad62,c,c2,n,p,pluscut1,plusex0,plusex1,pluspolar62,q,r,v,x]
                 ·linarith only[A,C,D,E,G,I,I8,N0,U,V1,a8,b1,b8,bad62,c,c2,n,old62,pluscut1,plusex0,plusex1,pluspolar62,q,q6,r,v,x]
                ·rcases C with C|C
                 ·linarith only[A,C,D,E,G,I,U,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,n,plusex0,plusex1,q,r,v,x]
                 ·linarith only[A,C,E,G,I,I8,L,N0,U,V1,b1,bad62,c,d9,e5,n,p,plusex0,plusex1,r,v,x]
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·rcases C with C|C
                  ·linarith only[C,D,E,G,L,U,V1,a8,b1,b3,b8,b9,bad62,c,d9,j,n,p,plusaug41,plusex0,plusex1,q,r,v,x]
                  ·linarith only[C,D,E,G,L,U,V1,a8,b8,bad62,c,c7,d9,n,p,plusaug41,plusex0,plusex1,pluspolar62,q6,r,v,x]
                 ·linarith only[D,E,G,L,U,V1,a8,b8,bad62,c,c2,d9,n,p,plusaug41,plusex0,plusex1,q,t,v,x]
                 ·rcases C with C|C
                  ·linarith only[C,D,E,G,U,V,V1,a8,b3,b8,bad62,c,c2,d9,n,plusaug41,plusex0,plusex1,pluspolar62,q,r,score62,v,x]
                  ·linarith only[C,D,E,G,L,V1,a8,b8,bad62,c,c0,c7,d9,m7,n,plusaug41,plusex0,plusex1,pluspolar62,q6,r,v,x]
                ·rcases C with C|C
                 ·linarith only[C,D,E,G,U,V,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,n,old62,p,plusex1,pluspolar62,q,r,score62,v,x]
                 ·linarith only[A,C,D,E,G,I,L,N0,U,a8,b1,b8,bad62,c,c2,d9,e5,h3,n,old62,plusex1,r,v,x]
               ·rcases C with C|C
                ·linarith only[A,C,E,F,G,I,L,N0,U,V,a8,b1,b3,b8,b9,bad62,c,c0,e5,h3,j,n,plusex0,pluspolar62,q,q6,score62,v,x]
                ·linarith only[A,C,E,F,G,I,I8,L,N0,U,a8,b1,b8,bad62,c,j,n,plusex0,pluspolar62,q,q6,r,v,x]
         ·rcases plusred with plusred|plusred
          ·rcases c7 with c7|c7
           ·linarith only[a9,c7,e2,e7,plusred]
           ·rcases v with v|v
            ·rcases c with c|c|c
             ·linarith only[L,V,Xh,a3,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
             ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
             ·linarith only[I8,N0,V,Xh,a5,b1,b2,b9,bad62,c,c0,j,n,pluscut1,plusex0,plusred,q,r,v,x]
            ·rcases c with c|c|c
             ·linarith only[E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,plusred,v,x]
             ·linarith only[E,I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,c8,d9,e2,h,m7,old62,pluscut1,plusex0,v,x]
             ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
          ·rcases v with v|v
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,I,I8,b2,bad62,c,c3,c7,e7,old62,pluscut1,plusex0,x]
             ·linarith only[A,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,h,pluscut1,plusex0,v,x]
             ·rcases C with C|C
              ·linarith only[C,b1,b3,b9,bad62,c,c0,c7,d9,g2,j,n,plusaug20,plusaug8,pluscut1,plusex0,plusred,q6,r,v,x]
              ·linarith only[A,C,E,G,I,I8,N0,V,Xh,b1,b2,b9,bad62,c,c0,c7,d9,j,n,pluscut1,plusex0,r,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,e2,h,n,old62,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v,x]
             ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
             ·rcases C with C|C
              ·rcases s8 with s8|s8
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[F,a8,b8,plusaug41,s8]
                ·rcases D with D|D
                 ·linarith only[D,F,I8,a0,a5,a8,b1,b2,b8,b9,bad62,c,c0,j,n,pluscut1,plusex0,q,r,s8,v,x]
                 ·linarith only[C,D,I8,a8,b1,b3,b8,b9,bad62,c,c0,c2,n,old62,plusaug41,pluscut1,plusex0,q,r,s8,v]
                ·linarith only[C,b1,b3,b9,bad62,c,c0,d9,g2,j,n,plusaug20,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
               ·linarith only[C,b1,b3,b9,bad62,c,c0,d9,g2,h,j,n,p,pluscut1,plusex0,plusred,q,q6,r,s8,v,x]
              ·linarith only[C,E,G,I8,N0,a3,b1,bad62,c,c0,c7,d9,n,old62,p,pluscut1,plusex0,q6,r,v,x]
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
             ·linarith only[A,E,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,e2,m7,pluscut1,plusex0,v,x]
             ·rcases C with C|C
              ·linarith only[C,I8,U,b1,b2,b3,b9,bad62,c,c0,c7,g2,j,n,plusaug20,plusaug8,pluscut1,plusex0,plusred,q6,r,v,x]
              ·linarith only[A,C,E,G,I,I8,N0,V,Xh,b1,b2,b9,bad62,c,c0,c7,d9,j,m7,n,plusex0,q6,r,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,pluscut1,plusex0,v,x]
             ·linarith only[I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,d9,e2,h,m7,old62,pluscut1,plusex0,plusred,q6,v,x]
             ·rcases C with C|C
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[C,I8,N0,U,a5,a8,b1,b3,b8,bad62,c,c0,c2,d9,g2,m7,n,old62,plusadv12,pluscut1,plusex0,plusred,q,q6,r,v,x]
               ·linarith only[C,F,I8,N0,U,a5,a8,b1,b2,b3,b8,bad62,c,c7,d9,g2,m7,n,old62,plusadv12,pluscut1,plusex0,plusred,q6,r,v,x]
               ·linarith only[C,N0,U,a3,a8,b1,b3,b8,b9,bad62,c,c0,c2,d9,e5,g2,h3,j,n,plusadv12,plusex0,plusred,q,q6,r,v,x]
               ·rcases D with D|D
                ·linarith only[D,E,I8,N0,V,Xh,a0,a5,b1,b2,b9,bad62,c,j,m7,n,pluscut1,plusex0,plusred,q,q6,r,v,x]
                ·linarith only[C,D,E,G,U,b1,b3,b9,bad62,c,d9,n,old62,plusadv12,plusex0,q,r,v,x]
              ·linarith only[C,E,G,I8,N0,U,a3,b1,bad62,c,c0,c7,d9,n,old62,p,plusex0,q6,r,v,x]
        ·rcases c with c|c|c
         ·linarith only[I8,L,M,N0,a5,b1,b9,bad62,c,c0,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
         ·linarith only[I8,L,M,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,x]
         ·rcases v with v|v
          ·linarith only[I8,L,N0,a5,b1,b9,bad62,c,c0,j,n,p,pluscut1,plusex0,r,v,x]
          ·rcases c7 with c7|c7
           ·linarith only[A,E,I,N0,a5,a9,b9,bad62,c,c0,c7,d9,e2,e7,m7,n,pluscut1,plusex0,r,v,x]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
             ·linarith only[A,E,I,I8,L,N0,a5,a7,a8,b8,b9,bad62,c,c0,d4,m7,n,old62,p,pluscut1,plusex0,plusex1,pluspolar62,q,v,x]
             ·linarith only[E,F,G,I8,N0,U,a5,a7,a8,b8,b9,bad62,c,c0,c3,c7,n,old62,p,pluscut1,plusex0,plusex1,pluspolar62,v,x]
             ·linarith only[E,G,I8,L,N0,U,a5,b1,b9,bad62,c,c0,c7,n,p,pluscut1,plusex0,plusex1,r,v,x]
             ·linarith only[E,N0,V,a5,a8,b1,b8,b9,bad62,c,c0,c7,d4,d9,m7,n,old62,p,pluscut1,plusex0,plusex1,pluspolar62,r,score62,v,x]
             ·linarith only[A,E,G,I,I8,N0,U,V,a5,a8,b1,b8,b9,bad62,c,c0,d4,d9,n,old62,p,pluscut1,plusex1,pluspolar62,r,score62,v,x]
            ·linarith only[I8,M,N0,V,a3,a8,b1,b8,b9,bad62,c,c0,d4,n,old62,p,pluscut1,plusex0,pluspolar62,r,score62,x]
      ·rcases D with D|D
       ·rcases N0 with N0|N0
        ·rcases c with c|c|c
         ·rcases v with v|v
          ·linarith only[D,L,V,Xh,b1,b2,b9,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,q,v,x]
          ·linarith only[D,E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,v,x]
         ·linarith only[D,I8,L,M,V,Xh,a1,b1,b9,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,q,x]
         ·rcases v with v|v
          ·linarith only[D,I8,N0,V,Xh,a0,a5,b1,b2,b9,bad62,c,e7,j,n,pluscut1,plusex0,q,r,v,x]
          ·linarith only[D,E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,q,r,v,x]
        ·rcases c with c|c|c
         ·linarith only[D,L,M,N0,V,Xh,a5,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,q,x]
         ·linarith only[D,I8,L,M,V,Xh,a1,b1,b9,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,q,x]
         ·rcases v with v|v
          ·linarith only[D,F,I8,V,Xh,a5,a8,b1,b2,b8,b9,bad62,c,c0,c1,d9,j,n,pluscut1,plusex0,q,r,v,x]
          ·linarith only[D,E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,q,r,v,x]
       ·rcases N0 with N0|N0
        ·rcases a3 with a3|a3
         ·rcases C with C|C
          ·rcases q6 with q6|q6
           ·rcases V1 with V1|V1
            ·rcases c with c|c|c
             ·rcases v with v|v
              ·linarith only[A,C,E,G,I,V,a9,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,p,pluscut1,plusex0,q6,score62,v,x]
              ·linarith only[A,C,E,I,I8,V,b2,b3,bad62,c,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
             ·linarith only[A,C,E,G,I,I8,L,M,V,V1,a1,a9,b1,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,q6,score62]
             ·rcases v with v|v
              ·linarith only[C,D,E,G,I8,V1,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,n,old62,p,pluscut1,plusex0,q,q6,r,v]
              ·rcases s8 with s8|s8
               ·linarith only[C,D,E,G,I8,U,a8,b1,b3,b8,b9,bad62,c,c2,j,n,p,pluscut1,plusex0,q,r,s8,v,x]
               ·linarith only[A,C,D,E,G,I,U,V,V1,a5,b1,b3,b9,bad62,c,c2,d9,h,m7,n,old62,p,plusex0,s8,score62,v]
            ·rcases c with c|c|c
             ·rcases v with v|v
              ·linarith only[A,C,E,G,I,L,V,V1,Xh,b1,b2,b3,b9,bad62,c,d9,n,old62,pluscut1,plusex0,q6,r,v,x]
              ·linarith only[A,C,E,G,I,L,U,V,V1,Xh,b1,b2,b3,b9,bad62,c,d9,n,old62,plusex0,r,v,x]
             ·linarith only[I8,L,M,V,V1,Xh,a1,a3,b1,bad62,c,d9,j,old62,pluscut1,plusex0,x]
             ·rcases pluspolar62 with pluspolar62|pluspolar62
              ·rcases v with v|v
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,pluscut1,plusex0,plusex1,q,q6,r,v,x]
                ·linarith only[C,D,E,G,a8,b3,b8,bad62,c,c2,h3,n,p,pluscut1,plusex0,plusex1,pluspolar62,q,q6,r,v,x]
                ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,n,pluscut1,plusex0,plusex1,q,q6,r,v,x]
                ·linarith only[C,D,E,G,L,a8,b3,b8,bad62,c,c2,d9,n,p,pluscut1,plusex0,plusex1,pluspolar62,q,q6,r,v,x]
                ·linarith only[A,C,D,E,G,I,L,a8,b3,b8,bad62,c,c2,d9,h3,n,pluscut1,plusex1,pluspolar62,q,q6,r,v,x]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[C,D,E,G,I8,L,U,V,a8,b1,b3,b8,b9,bad62,c,d4,n,old62,plusadv12,pluscut1,plusex0,plusex1,q,score62,v,x]
                 ·linarith only[D,I8,a8,b8,bad62,c,c2,c3,e7,old62,plusadv12,pluscut1,plusex0,plusex1,q,x]
                 ·linarith only[A,C,D,E,G,I,U,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,n,plusex0,plusex1,q,r,v,x]
                 ·linarith only[C,D,E,L,V1,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,m7,n,p,plusadv12,plusex0,plusex1,v,x]
                 ·linarith only[A,C,D,E,G,I,I8,U,V,V1,a8,b1,b3,b8,b9,bad62,c,c2,n,old62,p,plusadv12,pluscut1,plusex1,q,score62,v,x]
                ·linarith only[A,C,D,E,I,L,V1,a5,a8,b3,b8,bad62,c,d4,d9,m7,n,old62,p,plusadv12,plusex0,t,v,x]
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[A,C,D,E,G,I,I8,L,U,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,plusadv12,pluscut1,plusex0,plusex1,q,v,x]
                 ·linarith only[C,D,E,G,I8,U,a8,b1,b3,b8,b9,bad62,c,c2,h3,j,n,p,plusadv12,pluscut1,plusex0,plusex1,q,v,x]
                 ·linarith only[A,C,D,E,G,I,U,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,n,plusex0,plusex1,q,r,v,x]
                 ·linarith only[C,D,E,G,L,U,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,m7,n,p,plusadv12,plusex0,plusex1,q,v,x]
                 ·linarith only[C,D,E,G,U,V,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,n,old62,p,plusex1,pluspolar62,q,r,score62,v,x]
                ·linarith only[C,D,E,G,L,U,V1,b1,b3,b9,bad62,c,j,n,p,plusadv12,plusex0,q,r,v,x]
              ·rcases v with v|v
               ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,c2,h3,j,n,pluscut1,plusex0,pluspolar62,q,q6,r,v,x]
               ·linarith only[A,C,D,E,F,G,I,L,N0,U,a8,b1,b3,b8,b9,bad62,c,e5,h3,j,n,plusex0,pluspolar62,q,q6,r,v,x]
           ·rcases plusred with plusred|plusred
            ·rcases c7 with c7|c7
             ·linarith only[a9,c7,e2,e7,plusred]
             ·rcases v with v|v
              ·rcases c with c|c|c
               ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
               ·linarith only[C,I8,V,a1,a3,b1,b2,b3,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,score62,v,x]
               ·linarith only[D,I8,N0,V,Xh,a0,a5,a8,b1,b2,b8,b9,bad62,c,c2,j,n,pluscut1,plusex0,plusred,q,r,v,x]
              ·rcases c with c|c|c
               ·linarith only[C,E,V,b1,b3,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,plusex0,plusred,score62,v,x]
               ·linarith only[C,E,I8,L,V,a1,a3,b1,b3,bad62,c,c1,c7,d9,e2,h,m7,n,old62,pluscut1,plusex0,plusred,score62,v,x]
               ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
            ·rcases c with c|c|c
             ·linarith only[C,I8,M,V,b1,b2,b3,b9,bad62,c,e2,g2,h,n,old62,p,pluscut1,plusex0,plusred,q,q6,r,score62,x]
             ·linarith only[C,I8,M,V,Xh,a0,a1,a3,a9,b1,b2,b3,bad62,c,c1,h,n,old62,pluscut1,plusex0,score62,x]
             ·rcases v with v|v
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·linarith only[C,D,F,a3,a8,b1,b3,b8,bad62,c,d9,g2,j,n,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
               ·linarith only[C,D,I8,N0,a8,b1,b2,b3,b8,bad62,c,c2,d9,g2,j,n,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
               ·rcases b0 with b0|b0
                ·linarith only[C,D,N0,a8,b0,b1,b3,b8,b9,bad62,c,c2,d9,j,n,plusaug41,pluscut1,plusex0,q,r,v,x]
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[C,D,L,a3,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,plusaug40,plusaug41,pluscut1,plusex0,q,r,v,x]
                 ·linarith only[D,I8,N0,V,Xh,a0,a8,b1,b2,b8,b9,bad62,c,c2,j,n,plusaug40,plusaug41,pluscut1,plusex0,q,r,v,x]
                 ·linarith only[C,D,a3,a8,b0,b1,b3,b8,b9,bad62,c,c2,d9,g2,h3,j,n,plusaug40,plusaug41,pluscut1,plusex0,plusred,q6,r,v,x]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[C,D,I8,N0,U,a8,b1,b3,b8,bad62,c,c2,d9,g2,j,m7,n,old62,plusadv12,plusex0,plusred,q,q6,r,v,x]
               ·linarith only[C,D,I8,N0,U,a5,a8,b1,b2,b3,b8,bad62,c,d9,g2,m7,n,old62,plusadv12,pluscut1,plusex0,plusred,q,q6,r,v,x]
               ·linarith only[C,D,N0,U,a3,a8,b1,b3,b8,bad62,c,c2,d9,e5,g2,h3,j,n,plusadv12,plusex0,plusred,q,q6,r,v,x]
               ·linarith only[C,D,E,G,U,b1,b3,b9,bad62,c,d9,n,old62,plusadv12,plusex0,q,r,v,x]
          ·rcases c with c|c|c
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[A,C,E,G,I,L,M,V,Xh,b2,bad62,c,d4,d9,e2,h,n,old62,plusaug41,plusex0,x]
            ·linarith only[A,C,D,E,G,I,I8,L,M,N0,b1,bad62,c,c2,d9,e2,h,n,old62,plusaug41,plusex0,x]
            ·linarith only[A,C,E,G,I,L,M,V,Xh,b2,bad62,c,d9,e2,h,n,plusaug41,plusex0,x]
           ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
           ·linarith only[A,C,E,G,I,I8,L,M,N0,a5,b1,bad62,c,d9,e5,j,n,old62,p,plusex0,r,x]
         ·rcases q6 with q6|q6
          ·rcases v with v|v
           ·rcases c with c|c|c
            ·linarith only[A,E,G,I,L,V,Xh,b2,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,E,G,I,I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
            ·rcases C with C|C
             ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
              ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,pluscut1,plusex0,plusex1,q,q6,r,v,x]
              ·linarith only[C,D,E,G,a8,b1,b3,b8,b9,bad62,c,c2,h3,j,n,p,pluscut1,plusex0,plusex1,q,q6,r,v,x]
              ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,n,pluscut1,plusex0,plusex1,q,q6,r,v,x]
              ·linarith only[C,D,E,G,L,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,n,p,pluscut1,plusex0,plusex1,q,q6,r,v,x]
              ·linarith only[A,C,D,E,G,I,L,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,j,n,pluscut1,plusex1,q,q6,r,v,x]
             ·linarith only[A,C,E,G,I,L,N0,b1,bad62,c,d9,j,n,plusex0,q,q6,r,v,x]
           ·rcases c7 with c7|c7
            ·rcases c with c|c|c
             ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
             ·linarith only[A,E,G,I,I8,M,V,Xh,a1,a3,a9,bad62,c,c4,c7,d9,e2,h,pluscut1,plusex0,q6,x]
             ·rcases C with C|C
              ·linarith only[A,C,D,E,G,I,I8,U,V,Xh,a8,b1,b3,b8,b9,bad62,c,c2,c7,d9,j,m7,n,pluscut1,plusex0,r,v,x]
              ·linarith only[A,C,D,E,G,I,V,Xh,a8,b1,b2,b8,b9,bad62,c,c2,c7,d9,e7,j,m7,n,plusex0,q6,r,v,x]
            ·rcases c with c|c|c
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·linarith only[C,E,G,I8,L,a9,b1,b9,bad62,c,c7,e2,h,m7,n,old62,p,pluscut1,plusex0,q6,v,x]
             ·linarith only[E,G,I8,L,M,a1,a3,a9,b1,b9,bad62,c,c7,e2,h,n,old62,pluscut1,plusex0,q6,x]
             ·rcases V1 with V1|V1
              ·rcases C with C|C
               ·rcases s8 with s8|s8
                ·linarith only[C,D,E,G,I8,U,a8,b1,b3,b8,b9,bad62,c,c2,j,n,p,pluscut1,plusex0,q,r,s8,v,x]
                ·linarith only[C,E,G,U,V,V1,a5,b1,b3,b9,bad62,c,c7,d9,h,n,old62,p,plusex0,s8,score62,v]
               ·linarith only[C,E,G,I8,L,N0,U,V1,a5,b1,bad62,c,c7,d9,m7,n,old62,p,pluscut1,plusex0,q6,r,v]
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·rcases s8 with s8|s8
                 ·linarith only[F,a8,b8,plusex1,s8]
                 ·rcases C with C|C
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[C,D,E,G,I8,L,U,V,b1,b3,b9,bad62,c,d4,n,old62,plusadv12,pluscut1,plusex0,plusex1,q,s8,score62,v,x]
                   ·linarith only[A,C,D,E,I,L,V1,a5,a8,b3,b8,bad62,c,d9,m7,n,p,plusadv12,plusex0,s8,t,v,x]
                   ·linarith only[A,C,D,E,G,I,L,U,b1,b3,b9,bad62,c,d9,h3,j,m7,n,plusadv12,plusex0,plusex1,q,s8,v,x]
                   ·linarith only[C,D,E,G,L,U,V1,b1,b3,b9,bad62,c,j,n,p,plusadv12,plusex0,q,r,v,x]
                  ·linarith only[A,C,E,G,I,I8,L,N0,U,V1,b1,bad62,c,d9,e5,j,n,p,plusex0,r,v,x]
                ·rcases C with C|C
                 ·linarith only[C,D,E,G,I8,U,a8,b3,b8,bad62,c,c2,n,p,pluscut1,plusex0,plusex1,pluspolar62,q,r,v,x]
                 ·linarith only[A,C,D,E,G,I,I8,N0,U,V1,a8,b1,b8,bad62,c,c2,n,old62,pluscut1,plusex0,plusex1,pluspolar62,q,q6,r,v,x]
                ·rcases C with C|C
                 ·linarith only[A,C,D,E,G,I,U,a5,a8,b1,b3,b8,b9,bad62,c,c2,d9,n,plusex0,plusex1,q,r,v,x]
                 ·linarith only[A,C,E,G,I,I8,L,N0,U,V1,b1,bad62,c,d9,e5,n,p,plusex0,plusex1,r,v,x]
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·rcases C with C|C
                  ·linarith only[C,D,E,G,L,U,V1,a8,b1,b3,b8,b9,bad62,c,d9,j,n,p,plusaug41,plusex0,plusex1,q,r,v,x]
                  ·linarith only[C,D,E,G,L,U,V1,a8,b8,bad62,c,c7,d9,n,p,plusaug41,plusex0,plusex1,pluspolar62,q6,r,v,x]
                 ·linarith only[D,E,G,L,U,V1,a8,b8,bad62,c,c2,d9,n,p,plusaug41,plusex0,plusex1,q,t,v,x]
                 ·rcases C with C|C
                  ·linarith only[C,D,E,G,U,V,V1,a8,b3,b8,bad62,c,c2,d9,n,plusaug41,plusex0,plusex1,pluspolar62,q,r,score62,v,x]
                  ·linarith only[C,D,E,G,L,V1,a8,b8,bad62,c,c2,c7,d9,m7,n,plusaug41,plusex0,plusex1,pluspolar62,q6,r,v,x]
                ·rcases C with C|C
                 ·linarith only[C,D,E,G,U,V,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,n,old62,p,plusex1,pluspolar62,q,r,score62,v,x]
                 ·linarith only[A,C,D,E,G,I,L,N0,U,a8,b1,b8,bad62,c,c2,d9,e5,h3,n,old62,plusex1,r,v,x]
               ·rcases C with C|C
                ·linarith only[A,C,D,E,F,G,I,L,N0,U,a8,b1,b3,b8,b9,bad62,c,e5,h3,j,n,plusex0,pluspolar62,q,q6,r,v,x]
                ·linarith only[A,C,E,F,G,I,I8,L,N0,U,a8,b1,b8,bad62,c,j,n,plusex0,pluspolar62,q,q6,r,v,x]
          ·rcases plusred with plusred|plusred
           ·rcases c7 with c7|c7
            ·linarith only[a9,c7,e2,e7,plusred]
            ·rcases v with v|v
             ·rcases c with c|c|c
              ·linarith only[L,V,Xh,a3,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
              ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
              ·linarith only[D,I8,N0,V,Xh,a0,a5,a8,b1,b2,b8,b9,bad62,c,c2,j,n,pluscut1,plusex0,plusred,q,r,v,x]
             ·rcases c with c|c|c
              ·linarith only[E,L,V,Xh,b1,b9,bad62,c,d9,e2,h,m7,n,old62,plusex0,plusred,v,x]
              ·linarith only[E,I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,c8,d9,e2,h,m7,old62,pluscut1,plusex0,v,x]
              ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
           ·rcases v with v|v
            ·rcases c7 with c7|c7
             ·rcases c with c|c|c
              ·linarith only[A,I,I8,b2,bad62,c,c3,c7,e7,old62,pluscut1,plusex0,x]
              ·linarith only[A,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,h,pluscut1,plusex0,v,x]
              ·rcases C with C|C
               ·linarith only[A,C,D,I,a3,a8,b1,b3,b8,b9,bad62,c,c2,c7,d9,e7,j,n,pluscut1,plusex0,r,v,x]
               ·linarith only[A,C,D,E,G,I,I8,N0,V,Xh,a3,a8,b1,b2,b8,bad62,c,c2,c7,d9,j,n,pluscut1,plusex0,r,v,x]
             ·rcases c with c|c|c
              ·rcases C with C|C
               ·linarith only[C,I8,V,a3,b1,b2,b3,b9,bad62,c,e2,h,n,old62,p,pluscut1,plusex0,r,score62,v,x]
               ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v,x]
              ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
              ·rcases C with C|C
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[C,D,F,a3,a8,b1,b3,b8,b9,bad62,c,d9,g2,j,n,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
                ·linarith only[C,D,I8,N0,a8,b1,b2,b3,b8,bad62,c,c2,d9,g2,j,n,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
                ·rcases b0 with b0|b0
                 ·linarith only[C,D,N0,a8,b0,b1,b3,b8,b9,bad62,c,c2,d9,j,n,plusaug41,pluscut1,plusex0,q,r,v,x]
                 ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                  ·linarith only[C,D,L,a3,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,plusaug40,plusaug41,pluscut1,plusex0,q,r,v,x]
                  ·linarith only[D,I8,N0,V,Xh,a0,a8,b1,b2,b8,b9,bad62,c,c2,j,n,plusaug40,plusaug41,pluscut1,plusex0,q,r,v,x]
                  ·linarith only[C,D,a8,b0,b1,b3,b8,b9,bad62,c,c2,c7,d9,g2,h3,j,n,plusaug40,plusaug41,pluscut1,plusex0,plusred,q6,r,v,x]
               ·linarith only[C,E,G,I8,N0,a3,a5,b1,bad62,c,c7,d9,n,old62,p,pluscut1,plusex0,q6,r,v,x]
            ·rcases c7 with c7|c7
             ·rcases c with c|c|c
              ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
              ·linarith only[A,E,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,e2,m7,pluscut1,plusex0,v,x]
              ·rcases C with C|C
               ·linarith only[A,C,D,E,G,I,I8,U,V,Xh,a8,b1,b3,b8,b9,bad62,c,c2,c7,d9,j,m7,n,pluscut1,plusex0,r,v,x]
               ·linarith only[A,C,D,E,G,I,I8,U,V,Xh,a3,a8,b2,b8,bad62,c,c2,c7,d9,m7,n,pluscut1,plusex0,r,v,x]
             ·rcases c with c|c|c
              ·rcases C with C|C
               ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
               ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,pluscut1,plusex0,v,x]
              ·linarith only[I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,d9,e2,h,m7,old62,pluscut1,plusex0,plusred,q6,v,x]
              ·rcases C with C|C
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[C,D,I8,N0,U,a8,b1,b3,b8,bad62,c,c2,d9,g2,j,m7,n,old62,plusadv12,plusex0,plusred,q,q6,r,v,x]
                ·linarith only[C,D,I8,N0,U,a5,a8,b1,b2,b3,b8,bad62,c,d9,g2,m7,n,old62,plusadv12,pluscut1,plusex0,plusred,q,q6,r,v,x]
                ·linarith only[C,D,N0,U,a3,a8,b1,b3,b8,b9,bad62,c,c2,d9,e5,g2,h3,j,n,plusadv12,plusex0,plusred,q,q6,r,v,x]
                ·linarith only[C,D,E,G,U,b1,b3,b9,bad62,c,d9,n,old62,plusadv12,plusex0,q,r,v,x]
               ·linarith only[C,E,G,I8,N0,U,a3,a5,b1,bad62,c,c7,d9,n,old62,p,plusex0,q6,r,v,x]
        ·rcases q6 with q6|q6
         ·rcases c with c|c|c
          ·linarith only[A,E,G,I,I8,L,M,N0,a5,a9,b9,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,x]
          ·linarith only[A,E,G,I,I8,L,M,V,Xh,a1,a9,b1,b9,bad62,c,c8,e2,h,n,old62,pluscut1,plusex0,q6,x]
          ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
           ·linarith only[A,D,E,G,I,I8,L,M,N0,V,a8,b1,b8,b9,bad62,c,d4,h3,n,old62,pluscut1,plusex0,plusex1,q,q6,r,score62]
           ·linarith only[A,D,E,G,I,I8,M,N0,a8,b1,b8,b9,bad62,c,c0,c2,c3,h3,n,old62,pluscut1,plusex0,plusex1,q,q6,r]
           ·linarith only[A,D,E,G,I,L,M,N0,a5,a8,b1,b8,b9,bad62,c,c2,h3,n,pluscut1,plusex0,plusex1,q,q6,r,x]
           ·linarith only[A,D,E,G,I,L,M,N0,a5,a8,a9,b8,b9,bad62,c,c2,d9,n,p,pluscut1,plusex0,plusex1,q6,r,x]
           ·linarith only[A,D,E,G,I,I8,M,N0,V,a8,b1,b8,b9,bad62,c,c2,h3,n,old62,p,pluscut1,plusex1,q,q6,r,score62,x]
         ·rcases c7 with c7|c7
          ·rcases a3 with a3|a3
           ·linarith only[A,D,I,N0,a3,c2,c7,e2,e7,pluscut1]
           ·linarith only[A,D,I,N0,a3,b9,c2,c7,e2,e7,pluscut1]
          ·rcases v with v|v
           ·rcases c with c|c|c
            ·rcases C with C|C
             ·linarith only[C,I8,V,b2,b3,bad62,c,c1,e2,h,n,p,pluscut1,plusex0,r,score62,v,x]
             ·rcases a3 with a3|a3
              ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
              ·linarith only[C,E,G,I8,L,a3,b1,b9,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v,x]
            ·rcases a3 with a3|a3
             ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
             ·linarith only[I8,L,V,Xh,a1,a3,a9,b1,b9,bad62,c,c4,d9,e2,h,old62,pluscut1,plusex0,v,x]
            ·rcases s8 with s8|s8
             ·rcases C with C|C
              ·rcases b0 with b0|b0
               ·linarith only[C,D,I8,N0,a8,b0,b1,b2,b3,b8,b9,bad62,c,c0,c2,d9,n,old62,pluscut1,plusex0,q,r,s8,v]
               ·linarith only[C,D,I8,M,N0,a8,b0,b1,b3,b8,b9,bad62,c,c2,c3,h9,n,old62,p,pluscut1,plusex0,q,r,s8]
              ·linarith only[C,E,F,G,I8,M,a8,b8,bad62,c,c0,c7,n,p,pluscut1,plusex0,r,s8,x]
             ·rcases C with C|C
              ·rcases w8 with w8|w8
               ·rcases b0 with b0|b0
                ·linarith only[C,D,N0,V,a5,b0,b1,b2,b3,b9,bad62,c,c0,d9,h,j,n,p,pluscut1,plusex0,q,s8,score62,v]
                ·rcases V1 with V1|V1
                 ·linarith only[C,D,V,V1,a5,b1,b2,b3,b9,bad62,c,c0,d9,h,j,n,p,pluscut1,plusex0,q,s8,score62,v,w8]
                 ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                  ·linarith only[A,C,D,L,N0,V1,a7,b0,b3,b9,bad62,c,d4,h3,h9,n,plusaug40,pluscut1,plusex0,q,r,s8,v]
                  ·linarith only[D,L,N0,V,V1,b0,b1,b9,bad62,c,c0,d9,h9,j,n,plusaug40,pluscut1,plusex0,q,r,s8,score62,v,x]
                  ·rcases plusred with plusred|plusred
                   ·linarith only[D,I8,L,N0,V1,a5,a8,a9,b0,b8,b9,bad62,c,c0,n,plusaug40,pluscut1,plusex0,plusred,q,r,v,x]
                   ·rcases a3 with a3|a3
                    ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                     ·linarith only[A,C,D,L,M,N0,V1,a3,a7,b0,b3,bad62,c,d4,g2,h3,n,plusaug40,pluscut1,plusex0,plusex1,plusred,q,q6,r,s8]
                     ·linarith only[A,C,D,I8,N0,V1,a3,b0,b3,b9,bad62,c,c2,h,h3,n,plusaug40,pluscut1,plusex0,plusex1,q,s8,v]
                     ·linarith only[C,D,a3,b1,b3,bad62,c,c2,d9,g2,n,pluscut1,plusex0,plusex1,plusred,q,q6,r,s8,v,x]
                     ·linarith only[C,D,L,N0,V1,a3,a8,b1,b3,b8,bad62,c,c2,d9,g2,j,n,pluscut1,plusex0,plusex1,plusred,q,q6,v,x]
                     ·linarith only[C,D,N0,V,a3,b1,b3,bad62,c,c2,d9,h,h3,n,old62,p,pluscut1,plusex1,q,r,s8,score62,v,x]
                    ·linarith only[C,D,N0,V1,a3,a8,b0,b3,b8,b9,bad62,c,c2,d9,g2,n,plusaug40,pluscut1,plusex0,plusred,q,q6,r,s8,v,x]
               ·linarith only[C,D,I8,L,M,a8,b3,b8,b9,bad62,c,c0,n,p,pluscut1,plusex0,q,r,w8,x]
              ·rcases a3 with a3|a3
               ·rcases V1 with V1|V1
                ·linarith only[C,E,G,I8,M,V,V1,a3,a5,b1,bad62,c,c7,d9,h,n,old62,p,pluscut1,plusex0,s8,score62,x]
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[A,C,D,E,G,I,I8,L,M,N0,V,V1,a3,b1,bad62,c,n,old62,pluscut1,plusex0,plusex1,q,s8,score62,x]
                 ·linarith only[A,C,D,E,G,I,I8,M,N0,V1,a3,b1,bad62,c,c2,h,n,old62,pluscut1,plusex0,plusex1,q,s8,x]
                 ·linarith only[A,C,E,G,I,L,M,V1,a3,a5,b1,bad62,c,d9,n,plusex0,plusex1,q,r,x]
                 ·linarith only[C,D,E,G,L,M,N0,V1,a3,a8,b1,b8,bad62,c,c2,d9,j,n,p,pluscut1,plusex0,plusex1,q,x]
                 ·linarith only[C,D,E,G,I8,M,V,a3,b1,bad62,c,c2,d9,h,h3,n,old62,p,pluscut1,plusex1,s8,score62,x]
               ·linarith only[C,E,G,I8,V,a3,a5,b1,b9,bad62,c,c7,d9,h,n,old62,p,pluscut1,plusex0,q6,s8,score62,v,x]
           ·rcases c with c|c|c
            ·rcases V1 with V1|V1
             ·rcases C with C|C
              ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
              ·rcases a3 with a3|a3
               ·linarith only[C,E,G,I8,L,U,V1,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v]
               ·linarith only[C,E,G,I8,L,V1,a3,b1,b9,bad62,c,c7,d9,e2,h,m7,n,old62,p,pluscut1,plusex0,v]
             ·linarith only[E,G,L,U,V,V1,Xh,bad62,c,c7,d9,n,p,plusex0,v,x]
            ·rcases a3 with a3|a3
             ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
             ·linarith only[E,I8,L,V,Xh,a1,a3,b1,b9,bad62,c,c4,c7,c8,d9,e2,h,m7,old62,pluscut1,plusex0,v,x]
            ·rcases a3 with a3|a3
             ·rcases V1 with V1|V1
              ·rcases plusred with plusred|plusred
               ·linarith only[E,I8,V,Xh,a5,b1,b2,b9,bad62,c,d9,j,m7,n,old62,pluscut1,plusex0,plusred,q,r,v,x]
               ·rcases C with C|C
                ·rcases s8 with s8|s8
                 ·linarith only[C,D,E,G,I8,N0,U,V1,a3,a8,b1,b3,b8,b9,bad62,c,c0,c3,m7,n,old62,pluscut1,plusex0,q,r,s8,v]
                 ·linarith only[C,D,V1,a3,a5,b1,b3,bad62,c,c2,d9,h,m7,n,old62,p,plusex0,plusred,q6,r,s8,v]
                ·linarith only[C,E,G,I8,U,V1,a3,a5,b1,bad62,c,c7,d9,n,old62,p,pluscut1,plusex0,r,v,x]
              ·rcases plusred with plusred|plusred
               ·linarith only[D,E,I8,L,U,V,V1,a8,b1,b8,b9,bad62,c,c0,d9,j,m7,n,pluscut1,plusex0,plusred,q,q6,r,score62,v,x]
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[D,E,G,I8,L,N0,U,V,V1,a3,a8,b8,bad62,c,d4,h3,n,old62,pluscut1,plusex0,plusex1,q,score62,t,v]
                ·linarith only[D,E,G,I8,N0,U,V1,a3,a7,a8,b8,bad62,c,c0,c2,c3,h3,n,old62,pluscut1,plusex0,plusex1,q,t,v]
                ·rcases C with C|C
                 ·linarith only[C,D,U,V1,a3,a8,b1,b3,b8,bad62,c,c2,c3,d9,g2,n,plusex0,plusex1,plusred,q,q6,r,v,x]
                 ·linarith only[A,C,E,G,I,L,U,V1,a3,a5,b1,bad62,c,d9,n,plusex0,plusex1,q,r,v,x]
                ·linarith only[D,E,G,L,N0,U,V1,a3,a8,b8,bad62,c,c2,d9,n,p,pluscut1,plusex0,plusex1,q,t,v,x]
                ·linarith only[D,E,G,I8,N0,U,V,a3,a8,b8,bad62,c,c2,c3,d9,h3,n,old62,p,pluscut1,plusex1,q,score62,v,x]
             ·rcases V1 with V1|V1
              ·rcases C with C|C
               ·rcases s8 with s8|s8
                ·linarith only[C,D,E,G,I8,N0,U,V1,a3,a8,b1,b3,b8,b9,bad62,c,c0,c3,m7,n,old62,pluscut1,plusex0,q,r,s8,v]
                ·linarith only[C,D,E,U,V,V1,a3,a5,b1,b3,b9,bad62,c,c2,c7,d9,h,m7,n,old62,p,plusex0,q6,s8,score62,v]
               ·linarith only[C,E,G,I8,V,V1,a3,a5,b1,b9,bad62,c,c7,d9,m7,n,old62,p,pluscut1,plusex0,r,score62,v,x]
              ·rcases plusred with plusred|plusred
               ·linarith only[D,E,I8,L,U,V,V1,a8,b1,b8,b9,bad62,c,c0,d9,j,m7,n,pluscut1,plusex0,plusred,q,q6,r,score62,v,x]
               ·rcases C with C|C
                ·linarith only[C,D,I8,N0,U,V1,a3,a8,b3,b8,b9,bad62,c,c0,c2,d9,g2,n,pluscut1,plusex0,plusred,q,q6,r,v,x]
                ·linarith only[C,V1,a3,q6,x]
    ·rcases c0 with c0|c0
     ·rcases N0 with N0|N0
      ·rcases v with v|v
       ·rcases a3 with a3|a3
        ·rcases q6 with q6|q6
         ·rcases c with c|c|c
          ·linarith only[A,E,G,I,I8,L,a9,b9,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
          ·linarith only[A,E,G,I,I8,L,V,Xh,a1,a3,a9,b1,bad62,c,c8,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
          ·linarith only[A,E,G,I,L,a3,b1,b9,bad62,c,c0,d9,j,n,pluscut1,plusex0,q,q6,r,v,x]
         ·rcases plusred with plusred|plusred
          ·rcases c with c|c|c
           ·linarith only[L,V,Xh,a3,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
           ·linarith only[I8,L,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
           ·linarith only[I8,N0,V,Xh,a3,b1,b2,b9,bad62,c,c0,j,n,pluscut1,plusex0,plusred,q,r,v,x]
          ·rcases c with c|c|c
           ·rcases c7 with c7|c7
            ·linarith only[A,I,I8,b2,bad62,c,c3,c7,e7,old62,pluscut1,plusex0,x]
            ·rcases C with C|C
             ·linarith only[C,I8,V,a3,b1,b2,b3,bad62,c,d9,e2,h,n,old62,p,pluscut1,plusex0,r,score62,v,x]
             ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
           ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
           ·rcases C with C|C
            ·linarith only[C,a3,b1,b3,b9,bad62,c,c0,d9,g2,h3,j,n,p,pluscut1,plusex0,plusred,q,q6,r,v,x]
            ·linarith only[A,C,E,G,I,I8,L,N0,a3,b1,bad62,c,c0,d9,j,n,old62,p,pluscut1,plusex0,r,v,x]
        ·rcases C with C|C
         ·rcases c with c|c|c
          ·linarith only[C,I8,V,a0,a3,b2,b3,bad62,c,c1,h,n,p,pluscut1,plusex0,score62,t,v,x]
          ·linarith only[C,I8,V,a0,a1,a3,b2,b3,bad62,c,c1,h,n,p,pluscut1,plusex0,score62,t,v,x]
          ·rcases a8 with a8|a8
           ·linarith only[C,N0,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,p,plusex0,r,v,x]
           ·rcases V1 with V1|V1
            ·linarith only[C,N0,V1,b1,b3,b9,bad62,c,c0,d9,n,old62,plusaug20,plusex0,r,v]
            ·rcases q6 with q6|q6
             ·rcases b0 with b0|b0
              ·linarith only[A,E,F,G,I,N0,a8,a9,b0,b1,b2,b8,b9,bad62,c,c0,d9,e7,j,n,pluscut1,plusex0,q6,r,v]
              ·linarith only[A,E,F,G,I,L,a8,b0,b2,b8,b9,bad62,c,c0,d9,n,p,pluscut1,plusex0,q6,r,v]
             ·rcases c7 with c7|c7
              ·rcases q3 with q3|q3
               ·linarith only[A,C,I,b1,b3,b9,bad62,c,c0,c7,d9,j,n,plusaug8,plusex0,q3,r,v]
               ·rcases b0 with b0|b0
                ·linarith only[F,N0,V1,a7,a8,a9,b0,b2,b8,b9,bad62,c,c3,c7,d9,e7,n,pluscut1,plusex0,q3,r,v]
                ·linarith only[A,C,F,I,a7,a8,b0,b2,b3,b8,b9,bad62,c,c0,c3,c7,d9,e7,n,pluscut1,plusex0,q3,v]
              ·rcases b0 with b0|b0
               ·linarith only[F,N0,V1,a8,a9,b0,b1,b2,b8,b9,bad62,c,c0,d9,e7,j,n,pluscut1,plusex0,r,v]
               ·rcases q3 with q3|q3
                ·rcases plusred with plusred|plusred
                 ·linarith only[F,N0,V,V1,Xh,a8,b0,b1,b2,b8,b9,bad62,c,d9,e5,h9,j,n,plusex0,plusred,q3,r,score62,v,x]
                 ·linarith only[C,b1,b3,b9,bad62,c,c0,c7,d9,g2,h3,j,n,p,plusex0,plusred,q3,q6,r,v]
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·linarith only[A,C,F,a7,a8,b0,b2,b3,b8,b9,bad62,c,c0,d4,d9,h9,n,p,plusaug41,pluscut1,plusex0,q3,v]
                 ·linarith only[N0,plusaug41,q,q3,x]
                 ·linarith only[C,L,a7,a8,b0,b3,b8,b9,bad62,c,c0,c7,d4,d9,h3,h9,n,plusaug41,pluscut1,plusex0,q3,r,v]
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,L,V,Xh,a3,b2,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,v,x]
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[I8,L,V,Xh,a1,a3,a9,bad62,c,c4,d4,d9,e2,old62,plusaug41,pluscut1,plusex0,v,x]
           ·linarith only[I8,L,N0,V,Xh,a1,a3,b1,bad62,c,d9,e2,h,j,old62,plusaug41,pluscut1,plusex0,v,x]
           ·linarith only[A,I,I8,V,Xh,a0,a1,a3,bad62,c,c3,c4,c8,e2,h,old62,plusaug41,pluscut1,plusex0,v,x]
          ·linarith only[A,C,E,G,I,I8,L,N0,a3,b1,bad62,c,c0,d9,j,n,old62,p,pluscut1,plusex0,r,v,x]
       ·rcases c7 with c7|c7
        ·rcases c with c|c|c
         ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
         ·linarith only[A,I,I8,M,V,Xh,a0,a1,b2,bad62,c,c1,c7,e2,h,pluscut1,plusex0,x]
         ·rcases b0 with b0|b0
          ·linarith only[E,I8,N0,b0,b1,b2,b9,bad62,c,c0,d9,j,m7,n,plusaug8,plusex0,r,v]
          ·linarith only[A,E,G,I,N0,U,V,Xh,b0,b1,b9,bad62,c,c0,c7,d9,e5,j,n,plusaug20,plusaug8,plusex0,r,t,v,x]
        ·rcases c with c|c|c
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[E,G,L,U,V,Xh,bad62,c,c7,d4,d9,e2,h,n,old62,plusaug41,plusex0,v,x]
          ·linarith only[E,G,I8,L,N0,U,b1,b9,bad62,c,c0,c7,d9,e2,h,n,old62,p,plusaug41,plusex0,v,x]
          ·linarith only[E,G,L,U,V,Xh,bad62,c,c7,d9,e2,h,n,plusaug41,plusex0,v,x]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[I8,L,M,V,Xh,a1,bad62,c,c1,d4,d9,e2,h,old62,plusaug41,pluscut1,plusex0,x]
          ·linarith only[E,I8,L,N0,V,Xh,a1,b1,bad62,c,c0,c7,d9,e2,h,j,m7,n,old62,plusaug41,pluscut1,plusex0,v,x]
          ·linarith only[I8,L,M,V,Xh,a1,bad62,c,c1,c3,e2,h,old62,plusaug41,pluscut1,plusex0,x]
         ·rcases C with C|C
          ·rcases a8 with a8|a8
           ·linarith only[C,E,G,I8,L,N0,U,a8,b1,b3,b8,b9,bad62,c,c0,c7,d9,h,n,old62,p,pluscut1,plusex0,r,v,x]
           ·rcases b0 with b0|b0
            ·linarith only[E,I8,N0,b0,b1,b2,b9,bad62,c,c0,c7,d9,j,m7,n,p,plusex0,r,v]
            ·rcases q6 with q6|q6
             ·linarith only[A,E,F,G,I,L,N0,U,a8,b0,b1,b8,b9,bad62,c,c0,d9,e5,j,n,p,plusex0,q6,r,v,x]
             ·rcases s8 with s8|s8
              ·linarith only[E,F,G,I8,U,a8,b0,b8,b9,bad62,c,c0,c7,h9,n,p,pluscut1,plusex0,r,s8,v]
              ·rcases q3 with q3|q3
               ·linarith only[C,N0,U,b1,b3,b9,bad62,c,c0,c7,d9,e5,h,j,n,p,plusex0,q3,q6,r,s8,v,x]
               ·linarith only[A,C,E,G,N0,U,b0,b2,b3,b9,bad62,c,c0,d9,n,p,plusex0,q3,r,s8,v,x]
          ·linarith only[C,E,G,I8,L,M,N0,b1,bad62,c,c7,j,n,p,plusex0,r,x]
      ·rcases v with v|v
       ·rcases c with c|c|c
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·linarith only[L,N0,V,Xh,a7,bad62,c,c0,c1,d4,d9,e2,h,n,old62,plusaug41,pluscut1,plusex0,v,x]
         ·linarith only[L,V,Xh,bad62,c,c0,d9,e2,h,n,p,plusaug41,pluscut1,plusex0,v,x]
         ·linarith only[L,M,N0,V,Xh,a7,b2,bad62,c,c0,c3,d9,e2,h,n,plusaug41,pluscut1,plusex0,v,x]
        ·rcases c7 with c7|c7
         ·linarith only[A,I,I8,M,V,Xh,a0,a1,b2,bad62,c,c1,c7,e2,h,pluscut1,plusex0,x]
         ·rcases q3 with q3|q3
          ·linarith only[I8,L,N0,a1,b1,bad62,c,c0,c1,c7,e2,h,n,old62,pluscut1,plusex0,q3,t,v]
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[I8,L,M,V,Xh,a1,a7,bad62,c,c1,d4,d9,h,old62,plusaug41,pluscut1,plusex0,q,q3,x]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[I8,L,V,Xh,a1,bad62,c,c0,c1,e2,h,n,p,plusaug41,pluscut1,plusex0,plusparA,v,x]
            ·linarith only[I8,L,M,V,Xh,a1,bad62,c,c0,c1,c3,h,n,old62,plusaug41,pluscut1,plusex0,plusparA,v,x]
            ·linarith only[A,I,I8,L,V,Xh,a1,bad62,c,c0,c1,c3,h,n,old62,p,plusaug41,pluscut1,plusex0,plusparA,q,v]
           ·linarith only[I8,L,M,V,Xh,a1,bad62,c,c1,c3,e2,h,old62,plusaug41,pluscut1,plusex0,x]
        ·rcases q3 with q3|q3
         ·linarith only[A,I,N0,V,b1,b9,bad62,c,c0,d9,h3,j,n,old62,p,pluscut1,plusex0,q3,r,score62,v]
         ·rcases a8 with a8|a8
          ·rcases w8 with w8|w8
           ·linarith only[I8,V,Xh,a8,b8,bad62,c,c0,d9,h,n,p,pluscut1,plusex0,q,q3,r,t,v,w8,x]
           ·linarith only[I8,V,Xh,a7,a8,a9,b8,b9,bad62,c,c0,c3,h,n,p,pluscut1,plusex0,score62,t,v,w8,x]
          ·rcases b0 with b0|b0
           ·linarith only[F,a8,a9,b0,b2,b8,b9,bad62,c,c0,c3,d9,n,old62,p,pluscut1,plusex0,r,t,v]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[A,F,N0,a7,a8,b0,b2,b8,b9,bad62,c,c0,d4,d9,h9,n,p,plusaug41,pluscut1,plusex0,q3,t,v]
            ·linarith only[A,I8,V,a7,a8,a9,b0,b8,b9,bad62,c,c0,d4,d9,n,p,plusaug41,pluscut1,plusex0,q,q3,r,score62,v,x]
            ·linarith only[A,N0,V,Xh,a7,a8,a9,b0,b2,b8,b9,bad62,c,c0,c3,d4,d9,n,plusaug41,pluscut1,plusex0,r,v]
       ·rcases a8 with a8|a8
        ·rcases c7 with c7|c7
         ·rcases c with c|c|c
          ·linarith only[A,I,I8,M,N0,V,Xh,a0,a7,b2,b9,bad62,c,c0,c3,c7,e7,n,pluscut1,plusex0,x]
          ·linarith only[A,I,I8,M,V,Xh,a0,a1,b2,bad62,c,c1,c7,e2,h,pluscut1,plusex0,x]
          ·linarith only[A,E,I,I8,N0,V,Xh,a7,a8,b2,b8,b9,bad62,c,c0,c3,c7,d9,h,m7,n,pluscut1,plusex0,r,v,x]
         ·rcases c with c|c|c
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[E,I8,L,N0,V,Xh,a7,bad62,c,c0,c7,d4,d9,e2,h,m7,n,old62,plusaug41,pluscut1,plusex0,v,x]
           ·linarith only[E,I8,L,b9,bad62,c,c0,c7,e2,h,m7,n,p,plusaug41,pluscut1,plusex0,t,v,x]
           ·linarith only[E,I8,L,N0,V,Xh,a7,bad62,c,c0,c3,c7,d9,e2,h,m7,n,plusaug41,pluscut1,plusex0,v,x]
          ·rcases q3 with q3|q3
           ·linarith only[E,I8,L,M,N0,a1,b1,bad62,c,c0,c1,c7,e2,h,m7,n,old62,p,pluscut1,plusex0,q3,t,v]
           ·rcases a3 with a3|a3
            ·linarith only[a3,pluscut1,q,q3,x]
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[E,I8,V,Xh,a1,a3,bad62,c,c1,c7,e2,h,m7,p,pluscut1,plusex0,plusparA,v,x]
             ·linarith only[A,E,I,I8,L,V,Xh,a1,a3,bad62,c,c3,c4,c8,m7,old62,pluscut1,plusex0,plusparA,q,v,x]
             ·linarith only[A,E,I,I8,L,V,Xh,a1,a3,bad62,c,c1,c3,h,m7,old62,p,pluscut1,plusex0,plusparA,q,v]
          ·rcases V1 with V1|V1
           ·linarith only[E,I8,V,V1,a8,a9,b8,b9,bad62,c,c0,c3,c7,h,m7,n,old62,p,pluscut1,plusex0,r,score62,t,v]
           ·linarith only[A,E,G,I,I8,L,U,V,V1,Xh,a8,b8,b9,bad62,c,c0,d9,h,m7,n,pluscut1,plusex0,q,v,x]
        ·rcases c7 with c7|c7
         ·rcases D with D|D
          ·linarith only[D,a9,c7,e2,e7]
          ·rcases a3 with a3|a3
           ·linarith only[A,D,I,N0,a3,c2,c7,e2,e7,pluscut1]
           ·rcases c with c|c|c
            ·linarith only[A,I,I8,M,N0,V,Xh,a0,a7,b2,b9,bad62,c,c0,c3,c7,e7,n,pluscut1,plusex0,x]
            ·linarith only[A,E,I,I8,V,Xh,a0,a1,a3,a9,b2,bad62,c,c1,c4,c7,e2,m7,pluscut1,plusex0,v,x]
            ·linarith only[A,D,E,I,N0,V,Xh,a3,a7,a8,a9,b2,b8,bad62,c,c2,c3,c4,c7,d9,e7,m7,pluscut1,plusex0,v,x]
         ·rcases c with c|c|c
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[E,I8,L,N0,V,Xh,a7,bad62,c,c0,c7,d4,d9,e2,h,m7,n,old62,plusaug41,pluscut1,plusex0,v,x]
           ·linarith only[E,I8,L,b9,bad62,c,c0,c7,e2,h,m7,n,p,plusaug41,pluscut1,plusex0,t,v,x]
           ·linarith only[E,I8,L,N0,V,Xh,a7,bad62,c,c0,c3,c7,d9,e2,h,m7,n,plusaug41,pluscut1,plusex0,v,x]
          ·rcases q3 with q3|q3
           ·linarith only[E,I8,L,M,N0,a1,b1,bad62,c,c0,c1,c7,e2,h,m7,n,old62,p,pluscut1,plusex0,q3,t,v]
           ·rcases a3 with a3|a3
            ·linarith only[a3,pluscut1,q,q3,x]
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[E,I8,V,Xh,a1,a3,bad62,c,c1,c7,e2,h,m7,p,pluscut1,plusex0,plusparA,v,x]
             ·linarith only[A,E,I,I8,L,V,Xh,a1,a3,bad62,c,c3,c4,c8,m7,old62,pluscut1,plusex0,plusparA,q,v,x]
             ·linarith only[A,E,I,I8,L,V,Xh,a1,a3,bad62,c,c1,c3,h,m7,old62,p,pluscut1,plusex0,plusparA,q,v]
          ·rcases b0 with b0|b0
           ·linarith only[E,I8,V,a8,a9,b0,b8,b9,bad62,c,c0,c7,d4,d9,m7,n,old62,p,pluscut1,plusex0,r,score62,t,v,x]
           ·rcases s8 with s8|s8
            ·linarith only[A,E,F,I8,N0,a7,a8,b0,b8,b9,bad62,c,c0,c3,c7,d9,m7,n,p,pluscut1,plusex0,r,s8,v]
            ·rcases V1 with V1|V1
             ·linarith only[E,G,I8,U,V,V1,b9,bad62,c,c0,c7,d9,h,h3,m7,n,p,pluscut1,plusex0,s8,score62,t,v]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·rcases pluspolar62 with pluspolar62|pluspolar62
               ·linarith only[A,E,G,I,I8,L,N0,U,V1,a7,b0,b9,bad62,c,c0,d4,d9,n,plusaug40,pluscut1,plusex0,pluspolar62,q,s8,v,x]
               ·linarith only[A,E,G,L,N0,U,V1,a7,b0,b9,bad62,c,c0,c7,d4,d9,n,p,plusaug40,pluscut1,plusex0,pluspolar62,s8,v,x]
              ·linarith only[E,I8,V,V1,a9,b0,b9,bad62,c,c0,d9,h9,m7,n,plusaug40,pluscut1,plusex0,q,r,s8,score62,v,x]
              ·rcases plusparA with plusparA|plusparA|plusparA
               ·linarith only[E,G,L,U,V1,b0,b9,bad62,c,c0,c7,d9,n,p,plusaug40,plusex0,plusparA,r,s8,v,x]
               ·linarith only[A,E,G,I,I8,M,U,V,V1,b0,b9,bad62,c,c0,h3,n,pluscut1,plusex0,plusparA,q,r,s8,score62,v]
               ·rcases plusred with plusred|plusred
                ·linarith only[E,L,V1,a5,a9,b0,b9,bad62,c,c7,d9,m7,n,plusaug40,plusex0,plusred,r,s8,v,x]
                ·rcases pluspolar62 with pluspolar62|pluspolar62
                 ·rcases q6 with q6|q6
                  ·linarith only[A,E,G,I,L,M,b9,bad62,c,c0,d9,h3,n,plusex0,pluspolar62,q,q6,r,s8,x]
                  ·rcases C with C|C
                   ·linarith only[A,C,U,V1,b0,b3,bad62,c,c0,d9,g2,h,n,p,plusaug40,plusex0,plusparA,plusred,q6,r,s8,v,x]
                   ·linarith only[A,C,E,G,I,L,N0,U,V1,a7,a8,b0,b8,bad62,c,c0,d4,d9,n,p,pluscut1,plusex0,plusparA,q6,r,v,x]
                 ·rcases q6 with q6|q6
                  ·linarith only[A,E,G,I,I8,L,U,V,V1,b0,b9,bad62,c,c0,h3,n,pluscut1,plusex0,pluspolar62,q,q6,s8,score62,v]
                  ·linarith only[U,V1,b0,b9,bad62,c,c0,c7,d9,g2,h,n,p,plusaug40,plusex0,plusparA,pluspolar62,plusred,q6,s8,v,x]
     ·rcases D with D|D
      ·rcases c7 with c7|c7
       ·linarith only[D,a9,c7,e2,e7]
       ·rcases q6 with q6|q6
        ·rcases c with c|c|c
         ·linarith only[A,E,G,I,I8,L,M,a9,b9,bad62,c,c7,e2,h,n,p,pluscut1,plusex0,q6,x]
         ·linarith only[A,E,G,I,I8,L,M,V,Xh,a1,a9,b9,bad62,c,c2,c8,d4,n,old62,pluscut1,plusex0,q,q6,t]
         ·rcases a8 with a8|a8
          ·linarith only[D,E,G,I8,L,M,V,a5,a8,a9,b8,b9,bad62,c,c0,d4,n,old62,pluscut1,plusex0,q,q6,score62,t,x]
          ·linarith only[D,E,F,G,I8,L,M,a8,a9,b8,b9,bad62,c,c0,n,pluscut1,plusex0,q,q6,r,x]
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[D,L,V,Xh,b2,bad62,c,c1,d9,e2,h,n,p,pluscut1,plusex0,q,v,x]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[D,I8,L,V,Xh,a1,bad62,c,c1,e2,h,n,p,pluscut1,plusex0,plusparA,q,v,x]
           ·linarith only[D,I8,L,V,Xh,a1,bad62,c,c1,c3,e2,h,n,old62,pluscut1,plusex0,plusparA,q,v,x]
           ·linarith only[A,D,I,I8,L,V,Xh,a1,bad62,c,c1,c3,h,n,old62,p,pluscut1,plusex0,plusparA,q,v]
          ·rcases q3 with q3|q3
           ·linarith only[D,F,I8,V,Xh,a5,b1,b2,b9,bad62,c,c0,d9,j,n,old62,pluscut1,plusex0,q,q3,r,t,v]
           ·rcases a8 with a8|a8
            ·linarith only[D,I8,V,Xh,a7,a8,a9,b2,b8,bad62,c,c0,c1,c3,d4,d9,n,pluscut1,plusex0,q,q3,r,t,v]
            ·rcases s8 with s8|s8
             ·rcases N0 with N0|N0
              ·linarith only[D,F,N0,V,Xh,a8,a9,b1,b2,b8,b9,bad62,c,d9,e7,j,n,plusaug20,pluscut1,plusex0,q,r,v]
              ·linarith only[D,F,N0,a7,a8,a9,b2,b8,b9,bad62,c,c0,c3,d9,n,old62,pluscut1,plusex0,q,r,s8,v]
             ·linarith only[D,F,V,Xh,a9,b2,b9,bad62,c,c0,d4,d9,h,n,old62,pluscut1,plusex0,q,s8,score62,v]
         ·rcases a8 with a8|a8
          ·rcases c with c|c|c
           ·linarith only[D,E,L,V,Xh,a9,bad62,c,d9,e2,h,m7,n,p,plusex0,v,x]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[D,E,I8,L,V,Xh,a1,a9,bad62,c,c1,e2,h,m7,n,p,pluscut1,plusex0,plusparA,v,x]
            ·linarith only[D,E,I8,L,M,V,Xh,a1,bad62,c,c1,c3,c7,h,m7,n,old62,pluscut1,plusex0,plusparA,v,x]
            ·linarith only[A,D,I,I8,L,U,V,Xh,a1,a9,bad62,c,c1,c3,h,n,old62,pluscut1,plusex0,plusparA,q,q6,v]
           ·linarith only[D,E,I8,V,Xh,a0,a5,a8,a9,b2,b8,bad62,c,m7,n,pluscut1,plusex0,q,r,t,v,x]
          ·rcases c with c|c|c
           ·linarith only[D,E,L,V,Xh,a9,bad62,c,d9,e2,h,m7,n,p,plusex0,v,x]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[D,E,I8,L,V,Xh,a1,a9,bad62,c,c1,e2,h,m7,n,p,pluscut1,plusex0,plusparA,v,x]
            ·linarith only[D,E,I8,L,M,V,Xh,a1,bad62,c,c1,c3,c7,h,m7,n,old62,pluscut1,plusex0,plusparA,v,x]
            ·linarith only[A,D,I,I8,L,U,V,Xh,a1,a9,bad62,c,c1,c3,h,n,old62,pluscut1,plusex0,plusparA,q,q6,v]
           ·rcases w8 with w8|w8
            ·linarith only[D,E,I8,V,Xh,a9,b1,b2,b9,bad62,c,d9,e5,j,m7,n,old62,plusex0,q,r,t,v,w8,x]
            ·linarith only[D,E,I8,V,a0,a7,a8,a9,b2,b8,b9,bad62,c,c0,d4,m7,n,p,pluscut1,plusex0,q,r,score62,t,v,w8]
      ·rcases N0 with N0|N0
       ·rcases v with v|v
        ·rcases a3 with a3|a3
         ·rcases a8 with a8|a8
          ·rcases c with c|c|c
           ·rcases c7 with c7|c7
            ·linarith only[A,I,I8,b2,bad62,c,c3,c7,e7,old62,pluscut1,plusex0,x]
            ·rcases C with C|C
             ·linarith only[C,I8,V,a3,b1,b2,b3,bad62,c,d9,e2,h,n,old62,p,pluscut1,plusex0,r,score62,v,x]
             ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
           ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
           ·rcases C with C|C
            ·linarith only[C,N0,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,p,plusex0,r,v,x]
            ·linarith only[A,C,E,G,I,I8,L,M,N0,a5,b1,bad62,c,d9,e5,j,n,old62,p,plusex0,r,x]
          ·rcases q6 with q6|q6
           ·rcases c with c|c|c
            ·linarith only[A,E,G,I,I8,L,a9,b9,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,E,G,I,I8,L,V,Xh,a1,a3,a9,b1,bad62,c,c8,e2,h,n,old62,pluscut1,plusex0,q6,v,x]
            ·linarith only[A,D,E,G,I,L,a3,a8,b1,b8,b9,bad62,c,c2,h3,j,n,pluscut1,plusex0,q,q6,r,v,x]
           ·rcases plusred with plusred|plusred
            ·rcases c with c|c|c
             ·linarith only[L,V,Xh,a3,b1,b2,b9,bad62,c,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
             ·linarith only[I8,L,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,n,old62,pluscut1,plusex0,plusred,q,v,x]
             ·linarith only[I8,N0,V,Xh,a0,a3,b1,b2,b9,bad62,c,e7,j,n,pluscut1,plusex0,plusred,q,r,v,x]
            ·rcases c with c|c|c
             ·rcases c7 with c7|c7
              ·linarith only[A,I,I8,b2,bad62,c,c3,c7,e7,old62,pluscut1,plusex0,x]
              ·rcases C with C|C
               ·linarith only[C,I8,V,a3,b1,b2,b3,bad62,c,d9,e2,h,n,old62,p,pluscut1,plusex0,r,score62,v,x]
               ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
             ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
             ·rcases C with C|C
              ·rcases c7 with c7|c7
               ·linarith only[A,C,D,I,a3,a8,b1,b3,b8,b9,bad62,c,c2,c7,d9,e7,j,n,pluscut1,plusex0,r,v,x]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[C,D,F,a3,a8,b1,b3,b8,bad62,c,d9,g2,j,n,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
                ·linarith only[C,D,I8,N0,a8,b1,b3,b8,b9,bad62,c,c2,d9,g2,j,n,p,plusaug41,pluscut1,plusex0,plusred,q,q6,r,v,x]
                ·rcases b0 with b0|b0
                 ·linarith only[C,D,N0,a3,a8,b0,b1,b2,b3,b8,b9,bad62,c,c2,d9,j,n,plusaug20,pluscut1,plusex0,q,r,v,x]
                 ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                  ·linarith only[C,D,L,a3,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,plusaug40,plusaug41,pluscut1,plusex0,q,r,v,x]
                  ·linarith only[F,I8,N0,V,Xh,a0,a3,a8,b0,b1,b2,b8,b9,bad62,c,h9,j,n,plusaug40,plusaug41,pluscut1,plusex0,r,v,x]
                  ·linarith only[C,D,L,a8,b0,b3,b8,b9,bad62,c,c2,c7,d9,h3,n,plusaug40,plusaug41,pluscut1,plusex0,r,v]
              ·linarith only[A,C,E,G,I,I8,L,M,N0,a5,b1,bad62,c,d9,e5,j,n,old62,p,plusex0,r,x]
         ·rcases C with C|C
          ·rcases c with c|c|c
           ·linarith only[C,I8,V,a0,a3,b2,b3,bad62,c,c1,h,n,p,pluscut1,plusex0,score62,t,v,x]
           ·linarith only[C,I8,V,a0,a1,a3,b2,b3,bad62,c,c1,h,n,p,pluscut1,plusex0,score62,t,v,x]
           ·rcases b0 with b0|b0
            ·linarith only[C,N0,b0,b1,b2,b3,b9,bad62,c,d9,e7,j,n,plusaug20,plusex0,r,v]
            ·rcases a8 with a8|a8
             ·linarith only[C,N0,a8,b1,b3,b8,b9,bad62,c,d9,h,j,n,p,plusex0,r,v,x]
             ·rcases q3 with q3|q3
              ·rcases c7 with c7|c7
               ·linarith only[A,C,D,I,a8,b1,b3,b8,b9,bad62,c,c2,c7,d9,e7,j,n,plusex0,q3,r,v]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[C,I8,L,N0,a8,b1,b3,b8,b9,bad62,c,j,n,p,plusadv12,plusaug41,pluscut1,plusex0,r,v,x]
                 ·linarith only[C,D,F,N0,a8,b1,b2,b3,b8,b9,bad62,c,d9,j,n,old62,plusadv12,plusaug41,plusex0,q,r,v,x]
                 ·linarith only[C,D,L,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,p,plusadv12,plusaug41,plusex0,q3,v]
                 ·linarith only[C,D,F,b1,b2,b3,b9,bad62,c,j,n,p,plusadv12,plusaug41,plusex0,q3,r,v]
                ·linarith only[A,C,D,I,L,N0,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,j,n,plusaug41,plusex0,q,r,v,x]
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[C,D,L,a8,b1,b3,b8,b9,bad62,c,d9,h3,j,n,plusaug40,plusaug41,plusex0,q3,r,v]
                 ·linarith only[F,I8,N0,V,Xh,a0,a8,b0,b1,b2,b8,b9,bad62,c,h9,j,n,plusaug40,pluscut1,plusex0,q,q3,r,v,x]
                 ·linarith only[C,D,L,a8,b0,b3,b8,b9,bad62,c,c2,c7,d9,h3,n,plusaug40,plusaug41,pluscut1,plusex0,r,v]
              ·rcases c7 with c7|c7
               ·linarith only[A,C,D,F,I,a7,a8,b0,b2,b3,b8,b9,bad62,c,c3,c7,d9,e7,n,pluscut1,plusex0,q3,v]
               ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                ·linarith only[A,C,D,F,a7,a8,b0,b2,b3,b8,b9,bad62,c,d4,d9,h9,n,p,plusaug41,pluscut1,plusex0,q3,v]
                ·linarith only[N0,plusaug41,q,q3,x]
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[C,D,L,a7,a8,b0,b3,b8,b9,bad62,c,c7,d4,d9,h3,h9,n,plusaug40,plusaug41,pluscut1,plusex0,q3,v]
                 ·linarith only[F,N0,a7,a8,b0,b2,b8,b9,bad62,c,c3,c7,d9,h9,n,plusaug40,plusaug41,pluscut1,plusex0,q3,r,t,v,x]
                 ·linarith only[C,D,L,a7,a8,b0,b3,b8,b9,bad62,c,c3,c7,d4,d9,h3,n,plusaug40,plusaug41,pluscut1,plusex0,q3,v]
          ·rcases c with c|c|c
           ·linarith only[A,C,E,G,I,L,V,Xh,a3,b2,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,v,x]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[I8,L,V,Xh,a1,a3,a9,bad62,c,c4,d4,d9,e2,old62,plusaug41,pluscut1,plusex0,v,x]
            ·linarith only[I8,L,N0,V,Xh,a1,a3,b1,bad62,c,d9,e2,h,j,old62,plusaug41,pluscut1,plusex0,v,x]
            ·linarith only[A,I,I8,V,Xh,a0,a1,a3,bad62,c,c3,c4,c8,e2,h,old62,plusaug41,pluscut1,plusex0,v,x]
           ·linarith only[A,C,E,G,I,I8,L,N0,a3,a5,b1,bad62,c,d9,j,n,old62,p,pluscut1,plusex0,r,v,x]
        ·rcases c7 with c7|c7
         ·rcases c with c|c|c
          ·linarith only[A,E,G,I,I8,U,V,Xh,a0,b2,bad62,c,c7,e7,n,pluscut1,plusex0,v,x]
          ·linarith only[A,I,I8,M,V,Xh,a0,a1,b2,bad62,c,c1,c7,e2,h,pluscut1,plusex0,x]
          ·rcases V1 with V1|V1
           ·linarith only[D,E,G,I8,U,V1,bad62,c,c2,c7,h,n,plusaug8,pluscut1,plusex0,r,t,v]
           ·rcases a8 with a8|a8
            ·linarith only[A,D,E,G,I,L,U,V,V1,Xh,a8,b8,bad62,c,c2,c7,d9,e7,h,n,plusex0,v,x]
            ·rcases b0 with b0|b0
             ·linarith only[A,D,E,I,V1,a8,a9,b0,b2,b8,b9,bad62,c,c2,c7,d9,e7,m7,n,plusex0,r,v,x]
             ·rcases C with C|C
              ·linarith only[A,C,D,E,G,I,U,V,V1,Xh,a8,b0,b2,b3,b8,b9,bad62,c,c2,c7,d9,n,plusex0,r,v,x]
              ·linarith only[A,C,E,G,I,N0,U,V1,b1,b2,bad62,c,c7,d9,e5,e7,j,n,plusex0,r,v,x]
         ·rcases c with c|c|c
          ·rcases V1 with V1|V1
           ·rcases C with C|C
            ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
            ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
             ·linarith only[C,E,G,L,M,V,V1,Xh,bad62,c,c7,d4,d9,e2,h,n,old62,plusaug41,plusex0]
             ·linarith only[C,E,G,I8,L,M,N0,V1,b1,bad62,c,c7,d9,e2,h,n,old62,p,plusaug41,plusex0]
             ·linarith only[C,E,G,L,M,V,V1,Xh,bad62,c,c7,d9,e2,h,n,plusaug41,plusex0]
           ·linarith only[E,G,L,U,V,V1,Xh,bad62,c,c7,d9,n,p,plusex0,v,x]
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[I8,L,M,V,Xh,a1,bad62,c,c1,d4,d9,e2,h,old62,plusaug41,pluscut1,plusex0,x]
           ·linarith only[I8,L,M,N0,V,Xh,a1,b1,bad62,c,d9,e2,h,j,old62,plusaug41,plusex0,x]
           ·linarith only[I8,L,M,V,Xh,a1,bad62,c,c1,c3,e2,h,old62,plusaug41,pluscut1,plusex0,x]
          ·rcases b0 with b0|b0
           ·linarith only[E,G,I8,N0,U,b0,b1,b2,b9,bad62,c,c7,j,n,plusex0,r,v]
           ·rcases C with C|C
            ·rcases a8 with a8|a8
             ·linarith only[C,E,G,I8,L,N0,U,a8,b1,b3,b8,b9,bad62,c,c7,d9,e5,h,j,n,p,plusex0,r,v,x]
             ·rcases q6 with q6|q6
              ·linarith only[A,D,E,G,I,L,N0,U,a8,b0,b1,b8,b9,bad62,c,c2,d9,e5,h3,j,n,plusex0,q,q6,r,v,x]
              ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
               ·rcases q3 with q3|q3
                ·linarith only[C,D,F,N0,U,a8,b1,b3,b8,b9,bad62,c,d9,e5,j,n,p,plusaug41,plusex0,q3,q6,r,v,x]
                ·linarith only[A,C,D,F,N0,U,a7,a8,b0,b2,b3,b8,b9,bad62,c,d4,d9,h9,n,p,plusaug41,pluscut1,plusex0,q3,q6,v,x]
               ·linarith only[C,D,E,G,I8,N0,U,a8,b1,b3,b8,b9,bad62,c,c2,d9,e5,j,n,p,plusaug41,plusex0,q,q6,r,v,x]
               ·linarith only[C,D,E,G,N0,U,a8,b0,b1,b3,b8,b9,bad62,c,c2,c7,d9,e5,h3,h9,j,n,plusaug41,plusex0,q6,r,v,x]
            ·linarith only[C,E,G,I8,L,N0,U,b1,bad62,c,c7,j,n,p,plusex0,r,v,x]
       ·rcases q6 with q6|q6
        ·rcases c with c|c|c
         ·linarith only[A,E,G,I,I8,L,M,a9,b9,bad62,c,d9,e2,h,n,p,pluscut1,plusex0,q6,x]
         ·linarith only[A,E,G,I,I8,L,M,V,Xh,a1,a9,b9,bad62,c,c3,c8,n,old62,pluscut1,plusex0,q,q6,t]
         ·rcases a8 with a8|a8
          ·linarith only[A,D,E,G,I,I8,L,M,V,a5,a8,a9,b8,b9,bad62,c,c0,h,n,pluscut1,plusex0,q,q6,score62,x]
          ·rcases V1 with V1|V1
           ·linarith only[A,D,E,G,I,M,V,V1,a8,a9,b8,b9,bad62,c,c0,d9,h3,n,p,plusex0,q6,r,score62]
           ·rcases b0 with b0|b0
            ·linarith only[D,E,G,L,M,V1,a8,a9,b0,b8,b9,bad62,c,c2,d9,n,plusex0,q6,r]
            ·rcases s8 with s8|s8
             ·linarith only[A,D,E,F,G,M,N0,V1,a7,a8,b0,b8,b9,bad62,c,c3,h3,n,p,pluscut1,plusex0,q6,r,s8]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·linarith only[A,D,E,G,L,M,N0,V1,a7,b0,b9,bad62,c,d4,h3,n,p,plusaug40,pluscut1,plusex0,q6,r,s8]
              ·linarith only[D,E,G,I8,L,M,V1,a9,b0,b9,bad62,c,c0,d9,h9,n,plusaug40,pluscut1,plusex0,q6,r,s8,x]
              ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
               ·linarith only[A,D,E,G,L,M,N0,V1,a7,b0,b9,bad62,c,d4,h3,n,old62,p,plusaug40,pluscut1,plusex0,plusex1,q6,s8]
               ·linarith only[A,D,E,G,M,N0,V1,a7,b0,b9,bad62,c,c2,c3,h,h3,n,p,pluscut1,plusex0,plusex1,q6,s8]
               ·rcases pluspolar62 with pluspolar62|pluspolar62
                ·rcases q3 with q3|q3
                 ·linarith only[A,D,E,G,I,L,M,N0,V,a8,b1,b8,b9,bad62,c,c2,e5,h3,n,p,plusex0,plusex1,q3,q6,r,score62]
                 ·linarith only[A,D,E,G,I,L,M,a7,a8,b0,b8,b9,bad62,c,c3,h3,n,pluscut1,plusex0,pluspolar62,q,q3,q6,x]
                ·rcases v with v|v
                 ·linarith only[A,D,E,G,I,L,a8,b0,b8,b9,bad62,c,c2,h3,n,p,pluscut1,plusex0,pluspolar62,q6,r,v]
                 ·linarith only[A,D,E,G,I,L,U,V,a5,a8,b0,b8,b9,bad62,c,d4,h3,n,p,plusex0,plusex1,pluspolar62,q,q6,score62,v]
               ·linarith only[A,D,E,G,I,L,M,a8,b0,b8,b9,bad62,c,c2,d9,n,p,plusex0,plusex1,q6,r]
               ·linarith only[A,D,E,G,I,L,M,a8,b0,b8,b9,bad62,c,c2,d9,h3,n,p,plusex1,q6,r]
        ·rcases c7 with c7|c7
         ·rcases plusred with plusred|plusred
          ·linarith only[a9,c7,e2,e7,plusred]
          ·rcases a3 with a3|a3
           ·linarith only[A,D,I,N0,a3,c2,c7,e2,e7,pluscut1]
           ·linarith only[A,D,I,N0,a3,a7,b2,c1,c2,c3,c4,c7,e7,g2,pluscut1,plusred,q6,t]
         ·rcases v with v|v
          ·rcases c with c|c|c
           ·rcases C with C|C
            ·linarith only[C,I8,V,b2,b3,bad62,c,c1,e2,h,n,p,pluscut1,plusex0,r,score62,v,x]
            ·rcases a3 with a3|a3
             ·linarith only[C,E,G,I8,L,M,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,x]
             ·linarith only[C,E,G,L,V,Xh,a3,bad62,c,c7,d9,e2,h,n,p,pluscut1,plusex0,v,x]
           ·rcases a3 with a3|a3
            ·linarith only[I8,L,M,V,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0,x]
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[I8,V,Xh,a1,a3,bad62,c,c1,e2,h,p,pluscut1,plusex0,plusparA,t,v,x]
             ·linarith only[A,I,I8,L,V,Xh,a1,a3,a9,bad62,c,c1,c3,c4,c8,old62,pluscut1,plusex0,plusparA,q,v]
             ·linarith only[A,I,I8,L,V,Xh,a1,a3,bad62,c,c1,c3,h,old62,p,pluscut1,plusex0,plusparA,q,v]
           ·rcases a8 with a8|a8
            ·rcases s8 with s8|s8
             ·linarith only[I8,a5,a8,b8,bad62,c,c3,e2,e7,old62,pluscut1,plusex0,s8,x]
             ·rcases q3 with q3|q3
              ·rcases C with C|C
               ·linarith only[C,I8,V,a5,a8,b1,b3,b8,b9,bad62,c,c7,d9,h,n,old62,p,pluscut1,plusex0,q3,s8,score62,v,x]
               ·rcases V1 with V1|V1
                ·linarith only[C,E,G,I8,M,V,V1,a5,a8,b1,b8,bad62,c,c7,d9,h,n,old62,p,pluscut1,plusex0,q3,s8,score62]
                ·linarith only[A,C,D,E,G,I,I8,L,M,V1,a5,a8,b1,b8,bad62,c,c0,h,j,n,old62,pluscut1,plusex0,q3,x]
              ·rcases b0 with b0|b0
               ·linarith only[V,a7,a8,a9,b0,b2,b8,b9,bad62,c,c0,d4,d9,h,n,p,pluscut1,plusex0,q,q3,s8,score62,t,v]
               ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                ·linarith only[A,D,M,a7,a8,b0,b8,bad62,c,c1,d4,d9,h9,old62,plusaug40,pluscut1,plusex0,q,q3,t,x]
                ·linarith only[V,Xh,a7,a8,a9,b2,b8,bad62,c,c0,c1,d4,d9,h,n,plusaug40,pluscut1,plusex0,q,q3,s8,score62,t,v]
                ·rcases V1 with V1|V1
                 ·linarith only[M,V,V1,a7,b0,b2,bad62,c,c0,c1,c3,d4,d9,p,plusaug40,pluscut1,plusex0,q3,s8,score62,t]
                 ·rcases C with C|C
                  ·linarith only[A,C,D,I8,L,V1,a5,a8,b0,b3,b8,b9,bad62,c,c0,d9,h,n,pluscut1,plusex0,q,v,x]
                  ·linarith only[A,C,D,E,G,I,I8,L,M,V1,a5,a8,b0,b8,bad62,c,c0,h,n,p,pluscut1,plusex0,x]
            ·rcases q3 with q3|q3
             ·rcases C with C|C
              ·rcases V1 with V1|V1
               ·rcases w8 with w8|w8
                ·rcases s8 with s8|s8
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[F,a8,b8,plusaug41,s8]
                  ·linarith only[C,D,I8,a8,b1,b3,b8,b9,bad62,c,c0,c2,n,old62,p,plusaug41,pluscut1,plusex0,q,r,s8,v,w8]
                  ·linarith only[C,D,F,N0,a7,a8,b3,b8,b9,bad62,c,c0,c3,d9,h3,n,plusaug41,pluscut1,plusex0,q3,s8,v]
                 ·linarith only[C,V1,b1,b2,b3,b9,bad62,c,d9,h,j,n,p,plusex0,r,s8,v,w8]
                ·linarith only[C,D,L,a7,a8,b3,b8,b9,bad62,c,c0,d4,d9,h3,n,p,pluscut1,plusex0,q3,r,v,w8]
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[C,D,L,N0,V1,a8,b1,b3,b8,b9,bad62,c,h3,j,n,p,plusex0,plusex1,q3,r,v]
                ·linarith only[C,D,N0,V1,a8,b3,b8,b9,bad62,c,c0,h3,n,p,pluscut1,plusex0,plusex1,q3,r,v]
                ·linarith only[C,D,L,a8,b1,b3,b8,b9,bad62,c,c2,d9,h3,n,p,plusex0,plusex1,q3,r,v]
                ·linarith only[C,D,L,N0,V1,a8,b1,b3,b8,b9,bad62,c,c2,d9,j,n,p,plusex0,plusex1,q3,v]
                ·rcases b0 with b0|b0
                 ·linarith only[D,L,N0,V1,a8,b0,b8,b9,bad62,c,c0,c2,d9,n,pluscut1,plusex1,q3,r,v]
                 ·linarith only[C,D,N0,V,V1,a8,b0,b1,b3,b8,b9,bad62,c,c2,h3,h9,n,old62,p,pluscut1,plusex1,q3,r,score62,v]
              ·rcases a3 with a3|a3
               ·rcases V1 with V1|V1
                ·linarith only[C,E,G,I8,M,V1,a3,a5,b1,bad62,c,c7,d9,n,old62,p,pluscut1,plusex0,q3,r]
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[A,C,D,E,G,I,I8,L,M,N0,V,V1,a8,b1,b8,bad62,c,h3,j,n,plusex0,plusex1,q,q3,score62]
                 ·linarith only[A,C,D,E,G,I,I8,M,N0,V1,a8,b8,bad62,c,c0,n,pluscut1,plusex0,plusex1,q,q3,r,x]
                 ·linarith only[A,C,D,E,G,I,I8,L,M,V1,a5,a8,b1,b8,bad62,c,c2,n,p,plusex0,plusex1,q3,r,x]
                 ·linarith only[C,D,E,G,L,M,N0,V1,a3,a8,b1,b8,bad62,c,c2,c7,d9,j,n,p,plusex0,plusex1,q3,x]
                 ·linarith only[A,C,D,E,G,I,I8,M,N0,V,a8,b1,b8,bad62,c,c2,d9,n,old62,p,pluscut1,plusex1,q3,r,score62]
               ·linarith only[C,E,G,I8,a3,a5,b1,bad62,c,c7,d9,n,old62,p,pluscut1,plusex0,q3,q6,r,v,x]
             ·rcases w8 with w8|w8
              ·rcases s8 with s8|s8
               ·rcases b0 with b0|b0
                ·rcases a3 with a3|a3
                 ·linarith only[a3,pluscut1,q,q3,x]
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[F,a8,b8,plusaug41,s8]
                  ·linarith only[plusaug41,q,q3,w8,x]
                  ·rcases C with C|C
                   ·linarith only[C,F,N0,a7,a8,b0,b2,b3,b8,b9,bad62,c,c0,c3,d9,n,plusaug41,pluscut1,plusex0,s8,v]
                   ·linarith only[C,E,F,G,I8,a3,a8,a9,b0,b8,bad62,c,c7,n,plusaug41,pluscut1,plusex0,q3,r,s8,v,w8,x]
                ·linarith only[A,D,F,M,N0,a7,a8,b0,b8,bad62,c,c3,d9,h9,old62,pluscut1,plusex0,q3,s8,t]
               ·rcases b0 with b0|b0
                ·rcases C with C|C
                 ·rcases V1 with V1|V1
                  ·linarith only[C,V1,b0,b1,b2,b3,b9,bad62,c,d9,h,j,n,plusex0,r,s8,v,w8]
                  ·linarith only[F,L,V1,b0,b2,b9,bad62,c,c0,d9,n,pluscut1,plusex0,r,s8,v]
                 ·linarith only[C,E,G,a9,b0,b2,bad62,c,d9,h,n,pluscut1,plusex0,q,q3,r,s8,t,v,w8,x]
                ·rcases a3 with a3|a3
                 ·linarith only[a3,pluscut1,q,q3,x]
                 ·rcases V1 with V1|V1
                  ·linarith only[V,V1,a3,a7,b0,b2,bad62,c,c3,d9,h,h9,p,pluscut1,plusex0,q3,s8,score62,t,v,w8]
                  ·rcases C with C|C
                   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                    ·linarith only[A,C,D,L,a7,b0,b2,b3,b9,bad62,c,d4,d9,h9,n,p,plusaug41,pluscut1,plusex0,q3,s8,v]
                    ·linarith only[plusaug41,q,q3,w8,x]
                    ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                     ·linarith only[C,D,L,a7,b0,b3,b9,bad62,c,c7,d4,d9,h3,h9,n,plusaug40,plusaug41,pluscut1,plusex0,q3,s8,v]
                     ·linarith only[V,V1,Xh,b0,b2,b9,bad62,c,c7,d9,h9,n,plusaug40,plusaug41,pluscut1,plusex0,q3,r,s8,v,w8,x]
                     ·linarith only[C,D,L,a7,a8,b0,b3,b8,b9,bad62,c,c3,c7,d4,d9,h3,n,plusaug40,plusaug41,pluscut1,plusex0,q3,v]
                   ·linarith only[C,V1,a3,q6,x]
              ·rcases V1 with V1|V1
               ·rcases C with C|C
                ·linarith only[C,V1,a7,a8,b2,b3,b8,b9,bad62,c,c0,c3,d4,d9,n,p,pluscut1,plusex0,r,v,w8]
                ·linarith only[C,E,G,I8,M,V,V1,a7,a8,b8,bad62,c,c0,c1,c3,d4,d9,n,p,pluscut1,plusex0,q,q3,score62,w8]
               ·rcases b0 with b0|b0
                ·linarith only[V1,a7,a8,b0,b2,b8,b9,bad62,c,c0,c3,d4,d9,n,p,pluscut1,plusex0,r,v,w8]
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[A,D,L,M,V1,a7,a8,b0,b8,bad62,c,d4,d9,h9,p,plusaug40,pluscut1,plusex0,q3,t,w8]
                 ·linarith only[L,V1,a7,a8,a9,b0,b2,b8,b9,bad62,c,c0,d4,d9,h9,n,plusaug40,pluscut1,plusex0,q,v,w8,x]
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[A,D,M,a7,a8,b0,b8,bad62,c,c1,d4,d9,p,plusaug40,plusaug41,pluscut1,plusex0,q3,t,w8]
                  ·rcases C with C|C
                   ·rcases plusred with plusred|plusred
                    ·linarith only[D,L,V1,a7,a8,a9,b0,b8,b9,bad62,c,c0,d4,d9,n,plusaug40,pluscut1,plusex0,plusred,q3,r,v,w8,x]
                    ·rcases a3 with a3|a3
                     ·linarith only[a3,pluscut1,q,q3,x]
                     ·linarith only[C,D,L,V1,a3,a7,a8,b0,b3,b8,bad62,c,c2,c3,d9,g2,n,plusaug40,plusaug41,pluscut1,plusex0,plusred,q,q6,v,w8,x]
                   ·rcases a3 with a3|a3
                    ·linarith only[a3,pluscut1,q,q3,x]
                    ·linarith only[C,V1,a3,q6,x]
                  ·linarith only[A,D,L,M,a7,a8,b0,b8,bad62,c,c0,c3,d4,h3,plusaug40,plusaug41,pluscut1,plusex0,q3,t,w8]
          ·rcases V1 with V1|V1
           ·rcases c with c|c|c
            ·rcases C with C|C
             ·linarith only[C,E,I8,V,b2,b3,bad62,c,c7,d9,e2,h,m7,n,p,pluscut1,plusex0,r,score62,v,x]
             ·rcases a3 with a3|a3
              ·linarith only[C,E,G,I8,L,U,V1,a3,b1,bad62,c,c7,d9,e2,h,n,old62,p,pluscut1,plusex0,v]
              ·linarith only[C,E,G,I8,L,V1,a3,bad62,c,c7,e2,h,m7,n,p,pluscut1,plusex0,t,v]
            ·rcases a3 with a3|a3
             ·linarith only[I8,L,M,V,V1,Xh,a1,a3,b1,bad62,c,c1,d9,e2,h,old62,pluscut1,plusex0]
             ·rcases plusparA with plusparA|plusparA|plusparA
              ·linarith only[E,I8,V,Xh,a1,a3,bad62,c,c1,c7,e2,h,m7,p,pluscut1,plusex0,plusparA,v,x]
              ·linarith only[A,E,I,I8,L,V,V1,Xh,a1,a3,bad62,c,c3,c4,c7,c8,m7,old62,pluscut1,plusex0,plusparA,v]
              ·linarith only[I8,L,U,V1,a1,a3,bad62,c,c1,c3,h,old62,pluscut1,plusex0,plusparA,q6,t,v]
            ·rcases plusred with plusred|plusred
             ·linarith only[D,E,I8,V,V1,Xh,a5,a9,b9,bad62,c,c0,d9,m7,n,pluscut1,plusex0,plusred,q,r,t,v,x]
             ·rcases a8 with a8|a8
              ·rcases plusparA with plusparA|plusparA|plusparA
               ·rcases s8 with s8|s8
                ·linarith only[E,G,I8,U,a0,a5,a8,b8,bad62,c,c3,c7,e2,n,old62,pluscut1,plusex0,plusparA,s8,t,v,x]
                ·rcases C with C|C
                 ·linarith only[C,D,E,V,V1,a5,a8,b3,b8,b9,bad62,c,c0,c7,d9,h,m7,n,p,plusex0,plusparA,s8,score62,v]
                 ·rcases w8 with w8|w8
                  ·linarith only[C,E,G,I8,U,V,V1,a5,b1,bad62,c,c7,d9,h,n,old62,p,plusex0,s8,score62,v,w8,x]
                  ·linarith only[C,E,G,U,V,V1,a5,a7,bad62,c,c0,c1,c3,c7,d4,d9,n,p,pluscut1,plusex0,plusparA,s8,score62,v,w8]
               ·linarith only[A,E,G,I,I8,U,V,V1,Xh,a5,a8,b8,bad62,c,c3,h,n,old62,pluscut1,plusex0,plusparA,score62,t,v]
               ·linarith only[D,E,G,I8,U,V,V1,a5,a8,b8,bad62,c,c2,d9,h,n,p,pluscut1,plusex0,plusparA,score62,t,v]
              ·rcases w8 with w8|w8
               ·rcases C with C|C
                ·rcases s8 with s8|s8
                 ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                  ·linarith only[F,a8,b8,plusaug41,s8]
                  ·linarith only[C,D,E,F,G,I8,U,a8,b1,b3,b8,b9,bad62,c,c0,c3,n,old62,plusaug41,pluscut1,plusex0,q,r,s8,v,w8]
                  ·linarith only[C,D,E,F,I8,N0,V1,a7,a8,b3,b8,b9,bad62,c,c0,c3,c7,d9,m7,n,plusaug41,pluscut1,plusex0,s8,v]
                 ·linarith only[C,D,V1,a5,b1,b3,bad62,c,c2,d9,e5,h,m7,n,old62,p,plusex0,plusred,q6,r,s8,v,w8]
                ·linarith only[C,E,G,I8,U,V1,a5,b1,bad62,c,c7,d9,n,old62,p,plusex0,r,v,w8,x]
               ·rcases q3 with q3|q3
                ·rcases C with C|C
                 ·linarith only[C,D,I8,U,a5,a7,a8,b3,b8,b9,bad62,c,c0,c3,d9,g2,m7,n,p,pluscut1,plusex0,plusred,q3,q6,r,v,w8]
                 ·linarith only[C,D,E,G,I8,U,V,a5,a7,a8,b8,bad62,c,c0,c7,d4,n,p,pluscut1,plusex0,q3,r,score62,v,w8]
                ·linarith only[E,G,U,V,V1,a7,a8,b8,bad62,c,c0,c1,c3,d4,d9,n,p,pluscut1,plusex0,q,q3,score62,t,v,w8]
           ·rcases c with c|c|c
            ·linarith only[E,G,L,U,V,V1,Xh,bad62,c,c7,d9,n,p,plusex0,v,x]
            ·linarith only[A,I,I8,L,M,V,V1,Xh,a1,bad62,c,c1,d9,h,pluscut1,plusex0,q,x]
            ·rcases a8 with a8|a8
             ·rcases C with C|C
              ·linarith only[A,C,D,I,I8,L,U,V1,a8,a9,b3,b8,bad62,c,c0,h,n,pluscut1,plusex0,q,q6,v,x]
              ·linarith only[A,C,D,E,G,I,I8,L,U,V1,a8,b8,bad62,c,c0,d4,d9,h,n,old62,pluscut1,plusex0,q,v,x]
             ·rcases b0 with b0|b0
              ·linarith only[D,E,L,U,V1,a8,a9,b0,b2,b8,b9,bad62,c,c0,c7,d9,m7,n,plusex0,q6,r,v,x]
              ·rcases w8 with w8|w8
               ·rcases pluspolar62 with pluspolar62|pluspolar62
                ·rcases C with C|C
                 ·rcases q3 with q3|q3
                  ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                   ·linarith only[A,C,D,L,N0,U,V,V1,a7,a8,b0,b3,b8,bad62,c,d4,h3,n,p,pluscut1,plusex0,plusex1,q,q3,q6,r,score62,v]
                   ·linarith only[C,D,E,G,N0,U,V1,a7,a8,b3,b8,b9,bad62,c,c0,c2,c3,h3,n,old62,pluscut1,plusex0,plusex1,q,q3,r,v]
                   ·linarith only[C,D,I8,U,V1,a8,b1,b3,b8,b9,bad62,c,c2,d9,e5,n,p,plusex0,plusex1,q3,q6,r,v,w8,x]
                   ·linarith only[C,D,L,N0,U,V1,a8,b1,b3,b8,b9,bad62,c,c2,d9,e5,j,n,p,plusex0,plusex1,q3,q6,v,x]
                   ·linarith only[C,D,I8,N0,U,V,V1,a8,b1,b3,b8,bad62,c,c2,d9,h3,n,old62,p,plusex1,q,q3,q6,r,score62,v]
                  ·rcases a3 with a3|a3
                   ·linarith only[a3,pluscut1,q,q3,x]
                   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                    ·linarith only[C,D,F,U,a3,a7,a8,b3,b8,bad62,c,d4,d9,n,p,plusaug41,pluscut1,plusex0,pluspolar62,q,q3,q6,v,w8,x]
                    ·linarith only[plusaug41,q,q3,w8,x]
                    ·linarith only[C,D,E,G,U,a8,b0,b3,b8,b9,bad62,c,c2,d9,h3,h9,n,plusaug41,plusex0,pluspolar62,q3,q6,r,v,w8,x]
                 ·rcases a3 with a3|a3
                  ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                   ·linarith only[A,C,D,E,G,I8,L,N0,U,V,V1,a3,a7,a8,b0,b8,bad62,c,d4,n,pluscut1,plusex0,plusex1,q,score62,v,x]
                   ·linarith only[A,C,D,E,G,I8,N0,U,V1,a7,a8,b0,b8,bad62,c,c2,c3,n,pluscut1,plusex0,plusex1,q,r,v,x]
                   ·linarith only[A,C,E,G,I,I8,L,U,V1,b1,bad62,c,d9,e5,n,p,plusex0,plusex1,r,v,w8,x]
                   ·linarith only[C,D,E,G,L,N0,U,V1,a3,a8,b1,b8,bad62,c,c2,d9,j,n,p,pluscut1,plusex0,plusex1,q,v,x]
                   ·linarith only[C,D,E,G,I8,M,V,a3,a8,b1,b8,bad62,c,c2,d9,h3,n,old62,p,pluscut1,plusex1,r,score62,x]
                  ·linarith only[C,V1,a3,q6,x]
                ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                 ·linarith only[A,D,L,N0,U,V,V1,a7,a8,b0,b8,b9,bad62,c,d4,d9,h3,h9,n,plusaug40,pluscut1,plusex0,pluspolar62,q,q6,score62,v]
                 ·linarith only[E,F,L,V,V1,Xh,a8,a9,b0,b1,b8,bad62,c,d9,e5,h9,j,m7,n,plusaug40,plusex0,pluspolar62,t,v,w8,x]
                 ·rcases plusred with plusred|plusred
                  ·linarith only[A,D,F,I8,L,U,V1,a8,b0,b1,b8,bad62,c,c7,d9,j,n,plusaug40,plusex0,pluspolar62,plusred,q6,t,v,w8,x]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[I8,U,V1,b9,bad62,c,c0,c2,d9,g2,h,n,plusadv12,pluscut1,plusex0,pluspolar62,plusred,q,q6,r,v,x]
                   ·linarith only[D,L,V1,a8,b2,b8,b9,bad62,c,d9,g2,m7,n,plusadv12,plusex0,pluspolar62,plusred,q,q6,t,v,x]
                   ·linarith only[D,I8,U,V1,a8,b0,b8,b9,bad62,c,c2,d9,g2,h3,n,plusadv12,plusaug40,pluscut1,plusex0,pluspolar62,plusred,q,q6,r,v]
                   ·linarith only[A,D,N0,V1,a0,a7,b0,bad62,c,c3,c7,d4,h,old62,plusadv12,plusaug40,pluscut1,plusex0,r]
               ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                ·linarith only[A,D,E,G,L,U,a7,a8,b0,b8,bad62,c,c0,d4,h3,n,p,plusaug40,pluscut1,plusex0,q,t,v,w8]
                ·linarith only[E,L,V1,a7,a8,a9,b0,b8,b9,bad62,c,c0,d4,d9,h9,m7,n,plusaug40,pluscut1,plusex0,q,v,w8,x]
                ·rcases q3 with q3|q3
                 ·linarith only[A,D,E,G,I,U,V,V1,a5,a8,b8,bad62,c,c2,c3,h3,n,old62,p,plusex0,q3,score62,t,v,w8]
                 ·rcases plusred with plusred|plusred
                  ·linarith only[D,L,U,V1,a7,a8,a9,b0,b8,b9,bad62,c,c0,d4,d9,n,plusaug40,pluscut1,plusex0,plusred,q3,q6,r,v,w8,x]
                  ·rcases plusparA with plusparA|plusparA|plusparA
                   ·linarith only[D,E,G,L,U,V1,a7,a8,b0,b8,bad62,c,c2,c3,c7,d9,n,p,plusaug40,pluscut1,plusex0,plusparA,t,v,w8,x]
                   ·linarith only[A,D,E,G,L,U,a7,a8,b0,b8,bad62,c,c2,c3,h3,n,p,plusaug40,pluscut1,plusex0,plusparA,q,q3,t,v,w8]
                   ·rcases a3 with a3|a3
                    ·linarith only[a3,pluscut1,q,q3,x]
                    ·rcases C with C|C
                     ·linarith only[C,D,V1,a3,a7,a8,b0,b3,b8,c2,c3,d9,g2,plusaug40,pluscut1,plusparA,plusred,q3,q6,r,w8]
                     ·linarith only[C,V1,a3,q6,x]
   ·linarith only[W,pluscut1]
 ·linarith only[G,U,c8,m7]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64nq (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
 0≤8*k-3*l-8*s+2*a+2*d+1*o-2*(a%2)+28*i+4*P-2*R+2*w+2*exc:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 by_cases odd64:xr%2=1
 ·refine treeOddNq64 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - r0;omega
  ·clear * - r3;omega
  ·clear * - r0;omega
  ·clear * - r34;omega
  ·clear * - r35;omega
  ·clear * - r5;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - r9;omega
  ·clear * - r11;omega
  ·clear * - r15 r18;omega
  ·clear * - r15 r18;omega
  ·clear * - r13;omega
  ·clear * - r13;omega
  ·clear * - r28;omega
  ·clear * - r6 r7;omega
  ·clear * - r17;omega
  ·clear * - yr0;omega
  ·clear * - r43;omega
  ·clear * - r44;omega
  ·clear * - r46 r7 r8;omega
  ·clear * - r24;omega
  ·clear * - r23 r6 r7 r9;omega
  ·clear * - r10 r21 r8 r9;omega
  ·clear * - r18 r25;omega
  ·clear * - r18 r19 r41 r8;omega
  ·clear * - r18 r19 r42;omega
  ·clear * - ex;omega
  ·clear * - ex;omega
  ·clear * - ey;omega
  ·clear * - eu;omega
  ·clear * - ez;omega
  ·clear * - tw;omega
  ·clear * - nb;omega
  ·clear * - nonzero;omega
  ·clear * - ;omega
  ·clear * - ;omega
  ·clear * - nd;omega
  ·clear * - ;omega
  ·clear * - old62;omega
  ·clear * - score62;omega
  ·clear * - r0;omega
  ·clear * - exc0;omega
  ·clear * - r20 r8;omega
  ·clear * - odd64;omega
  ·exact r63nq r pr
  ·clear * - r0 r18 r28 r29;omega
  ·clear * - ex r45;omega
  ·clear * - ex;omega
 refine tree64nq (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r0 r29;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - odd64;omega
 ·clear * - exc0;omega
 ·clear * - exc1 r0 r3 r34;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
