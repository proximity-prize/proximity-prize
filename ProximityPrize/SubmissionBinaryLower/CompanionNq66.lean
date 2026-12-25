import ProximityPrize.SubmissionBinaryLower.CompanionNq64
import ProximityPrize.SubmissionBinaryLower.CompanionNq65
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66nq {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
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
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (w8:0≤ -xr+4*g₁-rB∨0≤ -2+xr-4*g₁+rB)
 (V1:0≤ -k+2*d+2*P∨0≤ -2+k-2*d-2*P)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusex0:0≤ exc)
 (plusex1:0≤ -e∨0≤ i-1∨0≤ H-1∨0≤ -a∨0≤ exc-1)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusn64:0≤ e-1∧0≤ -i∧0≤ -H∧0≤ a-1∨0≤ 8*k-3*l-8*s+2*a+2*d+o-2*z+28*i+4*P-2*R+2*w)
 (plusn65:0≤ 7*k-3*l-6*s+a+3*d-z+25*i-b+3*P-2*R+2*w)
 (plusnpar:0≤ -2-(8*k-3*l-8*s+2*a+2*d+o-2*z+28*i+4*P-2*R+2*w)∨0≤ 8*k-3*l-8*s+2*a+2*d+o-2*z+28*i+4*P-2*R+2*w)
 (plusnpole:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ o-1∨0≤ -o-1∨0≤ -y∨0≤ 1-m)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤16*k-6*l-16*s+4*a+6*d+1*o-4*z+57*i-1*b+8*P-4*R+1*H+4*w+1*exc:=by
 by_contra! bad62
 rcases U4 with U4|U4
 ·rcases plusn64 with plusn64|plusn64
  ·rcases plusintD with plusintD|plusintD
   ·linarith only[A,I,e7,plusintD,plusn64]
   ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
    ·linarith only[plusex1,plusn64]
    ·linarith only[plusex1,plusn64]
    ·linarith only[plusex1,plusn64]
    ·linarith only[plusex1,plusn64]
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·rcases b0 with b0|b0
      ·rcases c with c|c|c
       ·linarith only[L,V,bad62,c,d9,e2,h,old62,plusex1,plusn65,x]
       ·linarith only[V,a1,a9,b0,bad62,c,c1,d9,e2,h,h3,j,plusex1,plusn65]
       ·rcases a8 with a8|a8
        ·linarith only[U4,V,W,a8,b8,bad62,c,h,h3,old62,plusex1,plusn64,plusn65,r,x]
        ·rcases v with v|v
         ·rcases C with C|C
          ·linarith only[C,U4,V,W,a8,b0,b3,b8,bad62,c,d9,h3,j,n,old62,plusex1,plusn64,plusn65,pluspolar62,r,v,x]
          ·linarith only[C,E,G,U4,V,W,a8,b0,b8,bad62,c,d9,h3,j,n,old62,plusex1,plusintD,plusn64,plusn65,pluspolar62,r,v,x]
         ·rcases C with C|C
          ·linarith only[A,C,E,G,I,U,U4,V,W,a8,b3,b8,bad62,c,h3,n,old62,plusex1,plusn64,plusn65,pluspolar62,r,score62,v,x]
          ·linarith only[A,C,E,G,I,U,U4,V,W,a8,b0,b8,bad62,c,d9,h3,n,old62,plusex1,plusintD,plusn64,plusn65,pluspolar62,r,v,x]
      ·rcases g4 with g4|g4
       ·rcases a8 with a8|a8
        ·rcases c with c|c|c
         ·linarith only[L,V,bad62,c,d9,e2,h,old62,plusex1,plusn65,x]
         ·rcases plusnpar with plusnpar|plusnpar
          ·linarith only[A,V,a1,b0,c,c1,d9,e2,h,h3,old62,plusn64,plusn65,plusnpar,x]
          ·linarith only[L,M,Xh,a1,bad62,c,c1,e2,e7,g4,h,h3,j,plusex1,plusnpar,x]
         ·linarith only[U4,V,W,a8,b8,bad62,c,h,h3,old62,plusex1,plusn64,plusn65,r,x]
        ·rcases plusnpar with plusnpar|plusnpar
         ·rcases c with c|c|c
          ·linarith only[L,V,c,d9,e2,h,p,plusn65,plusnpar,x]
          ·linarith only[A,V,a1,b0,c,c1,d9,e2,h,h3,old62,plusn64,plusn65,plusnpar,x]
          ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
           ·linarith only[plusaug41,plusn64]
           ·linarith only[U4,V,W,c,g4,h3,old62,plusaug41,plusn64,plusn65,plusnpar,r,x]
           ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
            ·linarith only[plusaug40,plusn64]
            ·linarith only[U4,V,W,a8,b8,c,h3,plusaug40,plusaug41,plusn64,plusn65,plusnpar,pluspolar62,q,r,x]
            ·rcases C with C|C
             ·rcases v with v|v
              ·linarith only[C,U4,W,a8,b0,b3,b8,c,g4,h3,n,plusaug40,plusaug41,plusintD,plusn64,plusnpar,pluspolar62,r,v,x]
              ·linarith only[C,E,G,U,U4,V,W,a8,b3,b8,c,g4,h3,n,plusaug41,plusintD,plusn64,plusn65,plusnpar,pluspolar62,r,v,x]
             ·linarith only[C,E,G,M,U4,V,W,a8,b0,b8,c,g4,h3,n,plusaug40,plusaug41,plusintD,plusn64,plusn65,plusnpar,r,x]
         ·rcases c with c|c|c
          ·linarith only[L,bad62,c,d9,e2,h,j,plusex1,plusn65,plusnpar,x]
          ·linarith only[L,M,Xh,a1,bad62,c,c1,e2,e7,g4,h,h3,j,plusex1,plusnpar,x]
          ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
           ·linarith only[plusaug40,plusn64]
           ·linarith only[U4,W,a8,b8,bad62,c,e7,h3,j,plusaug40,plusex1,plusn64,plusn65,plusnpar,pluspolar62,q,r,x]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusnpar]
            ·linarith only[a5,a8,b8,bad62,c,d9,j,plusboost63,plusex1,plusn64,plusn65,plusnpar,r,x]
            ·rcases C with C|C
             ·rcases v with v|v
              ·linarith only[A,C,U4,W,a8,b0,b3,b8,bad62,c,g4,h3,j,n,plusaug23,plusaug40,plusboost63,plusex1,plusintD,plusn64,pluspolar62,v,x]
              ·linarith only[C,E,G,U,U4,W,Xh,a8,b3,b8,bad62,c,g4,h3,j,n,plusboost63,plusex1,plusintD,plusn64,plusnpar,pluspolar62,score62,v,x]
             ·linarith only[C,E,G,M,U4,W,a8,b0,b8,bad62,c,g4,h3,j,n,plusaug40,plusboost63,plusex1,plusintD,plusn64,plusn65,plusnpar,score62,x]
       ·rcases c with c|c|c
        ·linarith only[L,V,bad62,c,e2,g4,h,old62,plusex1,plusn65,x]
        ·linarith only[A,V,a1,b0,bad62,c,c1,e2,g4,h,h3,j,plusex1,plusn65]
        ·rcases a8 with a8|a8
         ·linarith only[L,V,a5,a8,b8,bad62,c,g4,h,h3,old62,plusex1,plusn65,x]
         ·rcases C with C|C
          ·rcases v with v|v
           ·rcases plusnpar with plusnpar|plusnpar
            ·linarith only[A,C,U4,W,a8,b0,b3,b8,c,h3,n,plusn64,plusnpar,pluspolar62,r,v,x]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusnpar]
             ·linarith only[V,a5,a8,b8,bad62,c,g4,old62,plusboost63,plusex1,plusn64,plusn65,r,x]
             ·linarith only[A,C,U4,W,a8,b0,b3,b8,bad62,c,e7,h3,j,n,plusaug23,plusboost63,plusex1,plusn64,pluspolar62,v,x]
           ·linarith only[A,C,E,G,I,U,U4,V,W,a8,b3,b8,bad62,c,g4,h3,j,n,plusex1,plusn64,pluspolar62,q,r,score62,v,x]
          ·linarith only[A,C,E,G,I,M,U4,W,a5,a8,b0,b8,bad62,c,g4,n,old62,plusex1,plusintD,plusn64,r,score62,x]
     ·rcases a8 with a8|a8
      ·rcases c with c|c|c
       ·linarith only[L,V,bad62,c,d9,e2,h,old62,plusex1,plusn65,x]
       ·rcases plusnpar with plusnpar|plusnpar
        ·linarith only[A,I,V,a1,c,c1,d9,e2,h,h3,old62,plusn64,plusn65,plusnpar,q,x]
        ·linarith only[L,a1,bad62,c,c1,e2,h,h3,j,plusex1,plusn65,plusnpar,x]
       ·linarith only[U4,V,W,a8,b8,bad62,c,h,h3,old62,plusex1,plusn64,plusn65,r,x]
      ·rcases g4 with g4|g4
       ·rcases C with C|C
        ·rcases V1 with V1|V1
         ·rcases c with c|c|c
          ·linarith only[L,V,V1,bad62,c,d9,e2,h,old62,plusex1,plusn65]
          ·rcases plusnpar with plusnpar|plusnpar
           ·linarith only[V,a1,c,c1,e2,h,h3,p,plusn65,plusnpar,x]
           ·linarith only[C,M,V1,a1,a9,b3,bad62,c,c1,d9,e2,e7,h,h3,j,n,plusex1,plusnpar,score62,x]
          ·linarith only[U4,V,V1,W,bad62,c,d9,h3,old62,plusex1,plusn64,plusn65,r]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[plusaug41,plusn64]
          ·linarith only[U4,V1,W,g4,h3,plusaug41,x]
          ·rcases c with c|c|c
           ·linarith only[L,V,V1,bad62,c,d9,j,plusaug41,plusex1,plusn65,x]
           ·linarith only[L,M,V,V1,Xh,a1,bad62,c,c1,g4,h,h3,j,plusaug41,plusex1,x]
           ·rcases w8 with w8|w8
            ·rcases b0 with b0|b0
             ·linarith only[U4,V,V1,W,a8,b0,b8,bad62,c,d9,e7,j,plusex1,plusn64,plusn65,pluspolar62]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·linarith only[plusaug40,plusn64]
              ·linarith only[A,L,U4,V,V1,a8,b0,b1,b8,bad62,c,d9,h3,h9,j,plusaug40,plusex1,plusintD,plusn64,plusn65,pluspolar62,w8,x]
              ·linarith only[C,M,U4,W,a8,b0,b3,b8,bad62,c,g4,h3,j,n,plusaug23,plusaug40,plusaug41,plusex1,plusintD,plusn64,pluspolar62,r]
            ·linarith only[U4,W,a7,c1,g4,h,h3,plusn64,w8]
        ·rcases V1 with V1|V1
         ·rcases L5 with L5|L5
          ·linarith only[L,L5,V,V1,bad62,d9,e2,h,old62,plusex1,plusn65]
          ·rcases c with c|c|c
           ·linarith only[L5,c]
           ·linarith only[L5,V,V1,a1,bad62,c,c1,g4,h,h3,old62,plusex1,plusn64,plusn65]
           ·linarith only[U4,V,V1,W,bad62,c,d9,h3,old62,plusex1,plusn64,plusn65,r]
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·linarith only[plusaug41,plusn64]
          ·linarith only[U4,V1,W,g4,h3,plusaug41,x]
          ·rcases c with c|c|c
           ·linarith only[L,V,V1,bad62,c,d9,j,plusaug41,plusex1,plusn65,x]
           ·linarith only[L,M,V,V1,Xh,a1,bad62,c,c1,g4,h,h3,j,plusaug41,plusex1,x]
           ·linarith only[C,E,G,M,U4,V,W,Xh,bad62,c,c1,g4,h,h3,j,n,plusaug41,plusex1,plusintD,plusn64,r,x]
       ·rcases c with c|c|c
        ·linarith only[L,V,bad62,c,e2,g4,h,old62,plusex1,plusn65,x]
        ·linarith only[L,V,a1,bad62,c,c1,e2,g4,h,h3,old62,plusex1,plusn65,x]
        ·rcases b0 with b0|b0
         ·linarith only[U4,V,W,a8,b0,b8,bad62,c,e7,g4,h3,old62,plusex1,plusn64,plusn65,pluspolar62,r]
         ·rcases C with C|C
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[A,C,M,U4,W,a8,b0,b3,b8,bad62,c,e7,g4,h3,j,n,plusboost63,plusex1,plusn64,pluspolar62,r]
           ·linarith only[V,a5,a8,b8,bad62,c,g4,old62,plusboost63,plusex1,plusn64,plusn65,r,x]
           ·linarith only[A,C,M,U4,W,a8,b0,b3,b8,bad62,c,e7,g4,h3,j,n,plusaug23,plusboost63,plusex1,plusn64,pluspolar62]
          ·linarith only[A,C,E,G,I,M,U4,W,a5,a8,b0,b8,bad62,c,g4,n,old62,plusex1,plusintD,plusn64,r,score62,x]
  ·rcases pluspolar62 with pluspolar62|pluspolar62
   ·rcases plusintD with plusintD|plusintD
    ·rcases c with c|c|c
     ·linarith only[A,I,V,b2,bad62,c,d9,e2,e7,h,j,plusex0,plusintD,plusn65,x]
     ·linarith only[A,I,a1,bad62,c,c1,d9,e2,e7,h,j,plusex0,plusintD,plusn64,plusn65,x]
     ·rcases D with D|D
      ·linarith only[D,a9,e2,e7,plusintD]
      ·rcases a8 with a8|a8
       ·linarith only[A,D,I,a8,b8,bad62,c,c2,d9,e7,j,plusex0,plusintD,plusn64,plusn65,r,x]
       ·rcases C with C|C
        ·rcases v with v|v
         ·linarith only[A,C,D,I,M,W,a8,b2,b3,b8,bad62,c,c2,d9,e7,j,n,plusaug23,plusex0,plusintD,pluspolar62,r,v,x]
         ·linarith only[A,C,D,E,G,I,U,a8,b3,b8,bad62,c,c2,d9,e7,j,n,plusex0,plusintD,plusn64,plusn65,pluspolar62,r,v,x]
        ·linarith only[A,C,D,E,G,I,M,a8,b8,bad62,c,c1,c2,d9,e7,j,n,plusex0,plusintD,plusn64,plusn65,r,x]
    ·rcases b0 with b0|b0
     ·rcases C with C|C
      ·rcases v with v|v
       ·rcases c with c|c|c
        ·linarith only[L,bad62,c,d9,e2,h,j,plusex0,plusn64,plusn65,x]
        ·rcases L5 with L5|L5
         ·linarith only[L,L5,bad62,d9,e2,h,j,plusex0,plusn64,plusn65,x]
         ·linarith only[L5,a1,a9,b0,bad62,c,c1,e2,e7,h,h3,j,plusex0,plusn64,plusn65]
        ·rcases a8 with a8|a8
         ·linarith only[U4,W,a5,a8,b8,bad62,c,d9,h,h3,j,plusex0,plusn64,plusn65,r,x]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[C,F,U4,W,Xh,a8,b0,b3,b8,bad62,c,e7,h3,j,n,plusboost63,plusex0,plusn64,pluspolar62,r,v,x]
          ·linarith only[F,U4,W,a5,a8,b8,bad62,c,d9,h3,j,plusboost63,plusex0,plusn64,plusn65,r,x]
          ·linarith only[C,F,U4,W,a5,a8,b0,b3,b8,bad62,c,d9,e7,j,n,plusaug20,plusaug23,plusboost63,plusex0,pluspolar62,v,x]
       ·rcases c with c|c|c
        ·linarith only[L,bad62,c,d9,e2,h,j,plusex0,plusn64,plusn65,x]
        ·rcases L5 with L5|L5
         ·linarith only[L,L5,bad62,d9,e2,h,j,plusex0,plusn64,plusn65,x]
         ·linarith only[L5,a1,a9,b0,bad62,c,c1,e2,e7,h,h3,j,plusex0,plusn64,plusn65]
        ·rcases a8 with a8|a8
         ·linarith only[U4,W,a5,a8,b8,bad62,c,d9,h,h3,j,plusex0,plusn64,plusn65,r,x]
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·linarith only[plusaug23,plusboost63]
          ·linarith only[C,E,F,G,U,U4,W,a8,b3,b8,bad62,c,e7,h3,j,n,plusboost63,plusex0,plusintD,plusn64,pluspolar62,r,score62,v,x]
          ·linarith only[F,U4,W,a5,a8,b8,bad62,c,d9,h3,j,plusboost63,plusex0,plusn64,plusn65,r,x]
          ·linarith only[C,E,F,G,U,U4,W,a5,a8,b3,b8,bad62,c,h3,j,n,old62,plusboost63,plusex0,plusintD,plusn64,pluspolar62,score62,v,x]
      ·rcases c with c|c|c
       ·linarith only[L,bad62,c,d9,e2,h,j,plusex0,plusn64,plusn65,x]
       ·rcases L5 with L5|L5
        ·linarith only[L,L5,bad62,d9,e2,h,j,plusex0,plusn64,plusn65,x]
        ·linarith only[L5,a1,a9,b0,bad62,c,c1,e2,e7,h,h3,j,plusex0,plusn64,plusn65]
       ·linarith only[C,E,G,M,U4,W,a5,b0,bad62,c,c1,d9,h3,j,n,plusex0,plusintD,plusn64,plusn65,pluspolar62,r,score62,x]
     ·rcases V1 with V1|V1
      ·rcases c with c|c|c
       ·linarith only[L,V1,bad62,c,d9,e2,h,j,plusex0,plusn64,plusn65]
       ·rcases L5 with L5|L5
        ·linarith only[L,L5,V1,bad62,d9,e2,h,j,plusex0,plusn64,plusn65]
        ·rcases g4 with g4|g4
         ·linarith only[L5,a1,bad62,c,c1,g4,h,h3,j,plusex0,plusn64,plusn65,x]
         ·linarith only[A,V,a1,b0,bad62,c,c1,e2,g4,h,h3,j,plusex0,plusn65]
       ·rcases a8 with a8|a8
        ·linarith only[U4,W,a5,a8,b8,bad62,c,d9,h,h3,j,plusex0,plusn64,plusn65,r,x]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[U4,V1,W,bad62,c,e7,h3,j,plusboost63,plusex0,plusn64,plusn65,r]
         ·linarith only[F,U4,W,a5,a8,b8,bad62,c,d9,h3,j,plusboost63,plusex0,plusn64,plusn65,r,x]
         ·linarith only[F,U4,V1,W,a8,b8,bad62,c,h3,j,plusaug20,plusboost63,plusex0,plusn64,plusn65]
      ·rcases c with c|c|c
       ·linarith only[L,V,V1,bad62,c,d9,old62,plusex0,plusn65,x]
       ·linarith only[A,L,M,V,V1,Xh,a1,b0,bad62,c,d9,j,plusex0,plusn65,t,x]
       ·rcases a8 with a8|a8
        ·linarith only[L,U4,V1,W,a5,a8,b8,bad62,c,h,h3,j,plusex0,plusn64,plusn65,x]
        ·rcases v with v|v
         ·rcases C with C|C
          ·rcases g4 with g4|g4
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[L,U4,V1,W,a8,b8,bad62,c,g4,h3,j,plusadv12,plusex0,plusex1,plusn64,plusn65,x]
              ·linarith only[A,C,F,I,L,M,U4,V1,W,a8,b3,b8,bad62,c,g4,h3,j,n,plusadv12,plusex0,q,score62,t,v,x]
              ·linarith only[A,C,L,M,U4,W,a8,b0,b3,b8,bad62,c,g4,h3,j,n,plusadv12,plusboost63,plusex0,plusex1,pluspolar62,v,x]
              ·linarith only[C,F,M,U4,W,b3,bad62,c,g4,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,r,v,x]
             ·linarith only[bad62,e7,j,plusboost63,plusex0,plusex1,plusn64]
             ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
             ·linarith only[C,F,U4,W,a8,b0,b3,b8,bad62,c,d9,e7,h9,j,n,plusboost63,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,v,x]
             ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
            ·linarith only[A,C,F,I,L,M,U4,V1,W,a8,b3,b8,bad62,c,g4,h3,j,n,plusboost63,plusex0,q,score62,t,v,x]
            ·linarith only[C,F,M,U4,W,a8,b3,b8,bad62,c,g4,h3,j,n,plusaug20,plusaug23,plusboost63,plusex0,plusn64,pluspolar62,v,x]
           ·rcases D with D|D
            ·linarith only[D,F,M,U4,V,V1,W,a5,a8,b8,bad62,c,e7,g4,n,old62,plusex0,plusn65,pluspolar62,q,score62,v,x]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[A,C,D,F,V,W,a8,b0,b3,b8,bad62,c,g4,h3,j,n,plusadv12,plusex0,plusex1,q,r,score62,v,x]
               ·linarith only[C,F,M,U4,V,V1,W,a5,a8,b3,b8,bad62,c,g4,n,old62,plusadv12,plusex0,plusn65,score62,v,x]
               ·linarith only[A,C,D,L,W,a8,b0,b3,b8,bad62,c,e7,g4,h3,j,n,plusadv12,plusboost63,plusex0,plusex1,pluspolar62,q,v]
               ·linarith only[A,C,D,F,W,a0,b0,b3,bad62,c,g4,h9,j,n,plusadv12,plusboost63,plusex0,plusex1,pluspolar62,q,r,v,x]
              ·linarith only[bad62,e7,j,plusboost63,plusex0,plusex1,plusn64]
              ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
              ·linarith only[a0,g4,plusex1]
              ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
             ·linarith only[C,F,M,U4,V,V1,W,a5,a8,b3,b8,bad62,c,g4,n,old62,plusboost63,plusex0,plusn65,score62,v,x]
             ·linarith only[A,C,D,F,L,W,a8,b0,b3,b8,bad62,c,e7,g4,j,n,plusaug23,plusboost63,plusex0,pluspolar62,q,v]
          ·linarith only[A,C,E,F,G,M,U4,V,V1,W,a5,a8,b0,b8,bad62,c,h3,j,n,plusex0,plusintD,plusn64,r,score62,x]
         ·rcases D with D|D
          ·linarith only[D,F,L,U4,V,V1,W,a8,b8,bad62,c,e7,h3,j,plusex0,plusn65,pluspolar62,q,x]
          ·rcases C with C|C
           ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
            ·linarith only[C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,h3,j,n,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,score62,v,x]
            ·linarith only[C,D,E,G,U,V1,a8,b3,b8,bad62,c,c2,h3,j,n,plusaug23,plusex0,plusex1,plusn64,pluspolar62,q,r,v,x]
            ·linarith only[C,D,E,G,U,U4,W,a8,b3,b8,bad62,c,c2,d9,e7,h3,n,plusex0,plusex1,plusn64,pluspolar62,r,score62,v,x]
            ·linarith only[C,E,F,G,U,U4,V1,W,a8,b3,b8,bad62,c,d9,j,n,plusaug23,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,score62,v,x]
            ·linarith only[C,D,E,G,U,U4,W,a8,b3,b8,bad62,c,c2,d9,e7,h3,j,n,plusex1,plusn64,pluspolar62,r,score62,v,x]
           ·linarith only[A,C,E,F,G,U,U4,V,V1,W,a5,a8,b0,b8,bad62,c,h3,j,n,plusex0,plusintD,plusn64,r,score62,v,x]
   ·rcases plusintD with plusintD|plusintD
    ·rcases c with c|c|c
     ·linarith only[A,I,V,b2,bad62,c,d9,e2,e7,h,j,plusex0,plusintD,plusn65,x]
     ·linarith only[A,I,a1,bad62,c,c1,d9,e2,e7,h,j,plusex0,plusintD,plusn64,plusn65,x]
     ·rcases a8 with a8|a8
      ·linarith only[A,I,a5,a8,b8,bad62,c,d9,e7,h,j,plusex0,plusintD,plusn64,plusn65,x]
      ·rcases D with D|D
       ·linarith only[D,a9,e2,e7,plusintD]
       ·rcases b0 with b0|b0
        ·linarith only[D,a8,b0,b8,bad62,c,c2,d9,e7,j,plusex0,plusintD,plusn64,plusn65,pluspolar62,r]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug23,plusboost63]
         ·linarith only[A,I,b2,bad62,e7,j,plusboost63,plusex0,plusintD,plusn64]
         ·linarith only[A,D,I,a8,b8,bad62,c,c2,d9,e7,j,plusboost63,plusex0,plusintD,plusn64,plusn65,r,x]
         ·rcases C with C|C
          ·linarith only[A,C,D,F,I,M,a8,b0,b2,b3,b8,bad62,c,d9,e7,j,n,plusaug23,plusboost63,plusex0,plusintD,pluspolar62]
          ·linarith only[A,C,D,E,G,I,M,Xh,a8,b0,b8,bad62,c,d9,e7,j,n,plusboost63,plusex0,plusintD,t,x]
    ·rcases C with C|C
     ·rcases v with v|v
      ·rcases c with c|c|c
       ·linarith only[L,bad62,c,d9,e2,h,j,plusex0,plusn64,plusn65,x]
       ·rcases L5 with L5|L5
        ·linarith only[L,L5,bad62,d9,e2,h,j,plusex0,plusn64,plusn65,x]
        ·linarith only[C,L5,M,V,a1,a9,b3,bad62,c,c1,e7,h,h3,j,n,plusex0,plusn64,plusn65,score62,x]
       ·rcases a8 with a8|a8
        ·linarith only[U4,W,a5,a8,b8,bad62,c,d9,h,h3,j,plusex0,plusn64,plusn65,r,x]
        ·rcases c0 with c0|c0
         ·rcases b0 with b0|b0
          ·linarith only[F,U4,V,W,a8,b0,b8,bad62,c,c0,d9,h3,j,plusex0,plusn64,plusn65,pluspolar62,r]
          ·rcases V1 with V1|V1
           ·linarith only[F,V1,W,a8,b8,bad62,c,c0,d9,h3,j,n,plusaug23,plusex0,plusn64,plusn65,pluspolar62,r,score62,v]
           ·rcases g4 with g4|g4
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[L,U4,V1,W,a8,b8,bad62,c,g4,h3,j,plusadv12,plusex0,plusex1,plusn64,plusn65,x]
               ·linarith only[A,F,I,L,U4,V1,W,a8,b8,bad62,c,g4,h3,j,n,plusadv12,plusex0,pluspolar62,q,score62,t,v,x]
               ·linarith only[A,C,L,U4,W,a8,b0,b3,b8,bad62,c,d9,h3,h9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusintD,pluspolar62,v]
               ·linarith only[C,F,U4,W,b0,b3,bad62,c,g4,h,h9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,v]
              ·linarith only[bad62,e7,j,plusboost63,plusex0,plusex1,plusn64]
              ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
              ·linarith only[C,F,U4,W,a8,b0,b3,b8,bad62,c,d9,e7,h9,j,n,plusboost63,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,v]
              ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
             ·linarith only[A,F,I,L,U4,V1,W,a8,b8,bad62,c,g4,h3,j,n,plusboost63,plusex0,pluspolar62,q,score62,t,v,x]
             ·linarith only[A,C,F,U4,W,a8,b0,b3,b8,bad62,c,c0,d9,h3,h9,j,n,plusaug23,plusboost63,plusex0,plusintD,pluspolar62,v]
            ·linarith only[A,C,F,U4,W,a0,a8,b0,b3,b8,bad62,c,c0,g4,j,n,p,plusaug23,plusex0,pluspolar62,r,v]
         ·rcases w8 with w8|w8
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·rcases b0 with b0|b0
            ·linarith only[F,U4,W,a8,b0,b8,bad62,c,d9,e7,h3,j,plusboost63,plusex0,plusn64,plusn65,pluspolar62,r]
            ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[F,U4,V,W,a8,b8,bad62,c,h3,j,n,plusadv12,plusex0,plusex1,plusn64,plusn65,pluspolar62,r,score62,v,x]
              ·linarith only[F,U4,W,a8,b8,bad62,c,h3,j,plusadv12,plusex0,plusex1,plusn64,plusn65,r,x]
              ·linarith only[A,C,L,U4,W,a8,b0,b3,b8,bad62,c,d9,h3,h9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusintD,pluspolar62,v]
              ·linarith only[A,C,F,U4,W,b0,b3,bad62,c,h9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,v]
             ·linarith only[bad62,e7,j,plusboost63,plusex0,plusex1,plusn64]
             ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
             ·linarith only[C,F,U4,W,a8,b0,b3,b8,bad62,c,d9,e7,h9,j,n,plusboost63,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,v]
             ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
           ·linarith only[F,U4,W,a5,a8,b8,bad62,c,d9,h3,j,plusboost63,plusex0,plusn64,plusn65,r,x]
           ·rcases b0 with b0|b0
            ·linarith only[C,F,U4,W,a8,b0,b1,b3,b8,bad62,c,d9,e7,j,n,plusaug20,plusboost63,plusex0,plusn64,plusn65,pluspolar62,v,w8]
            ·linarith only[A,C,F,U4,W,a8,b0,b3,b8,bad62,c,h3,h9,j,n,plusaug20,plusaug23,plusboost63,plusex0,plusintD,plusn64,pluspolar62,v]
          ·rcases b0 with b0|b0
           ·linarith only[F,M,U4,W,a7,a8,b0,b8,bad62,c,c0,d9,e7,h3,plusex0,plusn64,plusn65,pluspolar62,r,score62,w8]
           ·linarith only[A,C,F,U4,W,a7,a8,b0,b3,b8,bad62,c,c0,e7,h3,h9,n,plusaug23,plusex0,plusintD,plusn64,pluspolar62,score62,v,w8]
      ·rcases c with c|c|c
       ·linarith only[L,bad62,c,d9,e2,h,j,plusex0,plusn64,plusn65,x]
       ·rcases L5 with L5|L5
        ·linarith only[L,L5,bad62,d9,e2,h,j,plusex0,plusn64,plusn65,x]
        ·linarith only[C,L5,M,V,a1,a9,b3,bad62,c,c1,e7,h,h3,j,n,plusex0,plusn64,plusn65,score62,x]
       ·rcases a8 with a8|a8
        ·linarith only[U4,W,a5,a8,b8,bad62,c,d9,h,h3,j,plusex0,plusn64,plusn65,r,x]
        ·rcases c0 with c0|c0
         ·rcases b0 with b0|b0
          ·linarith only[F,U4,V,W,a8,b0,b8,bad62,c,c0,d9,h3,j,plusex0,plusn64,plusn65,pluspolar62,r]
          ·linarith only[C,E,F,G,L,U,U4,W,Xh,a8,b0,b3,b8,bad62,c,c0,h3,h9,j,n,plusex0,plusintD,plusn64,pluspolar62,r,score62,v,x]
         ·rcases b0 with b0|b0
          ·linarith only[C,E,F,G,U,U4,W,Xh,a8,b0,b3,b8,bad62,c,c0,d9,j,n,plusex0,plusintD,plusn64,plusn65,pluspolar62,r,score62,v,x]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[C,E,F,G,U,U4,W,a8,b0,b3,b8,bad62,c,e7,h3,h9,j,n,plusboost63,plusex0,plusintD,plusn64,pluspolar62,r,score62,v,x]
           ·linarith only[F,U4,W,a5,a8,b8,bad62,c,d9,h3,j,plusboost63,plusex0,plusn64,plusn65,r,x]
           ·linarith only[A,C,E,F,G,U,U4,W,Xh,a8,b0,b3,b8,bad62,c,c0,h3,j,n,plusaug23,plusboost63,plusex0,plusintD,plusn64,pluspolar62,score62,v,x]
     ·rcases V1 with V1|V1
      ·rcases L5 with L5|L5
       ·linarith only[L,L5,V1,bad62,d9,e2,h,j,plusex0,plusn64,plusn65]
       ·rcases c with c|c|c
        ·linarith only[L5,c]
        ·rcases g4 with g4|g4
         ·linarith only[L5,a1,bad62,c,c1,g4,h,h3,j,plusex0,plusn64,plusn65,x]
         ·rcases b0 with b0|b0
          ·linarith only[V,a1,a9,b0,bad62,c,c1,e2,g4,h,h3,j,plusex0,plusn65]
          ·linarith only[A,V,a1,b0,bad62,c,c1,e2,g4,h,h3,j,plusex0,plusn65]
        ·rcases c0 with c0|c0
         ·linarith only[C,E,G,M,V1,a9,bad62,c,c0,d9,e2,h3,j,n,plusex0,plusintD,plusn64,plusn65,pluspolar62,r,score62,x]
         ·linarith only[C,E,F,G,M,U4,V1,W,bad62,c,c0,d9,e2,h3,j,n,plusex0,plusintD,plusn64,plusn65,r,score62,x]
      ·rcases c with c|c|c
       ·linarith only[L,V,V1,bad62,c,d9,old62,plusex0,plusn65,x]
       ·linarith only[L,V1,a1,bad62,c,c1,h,h3,j,plusex0,plusn64,plusn65,x]
       ·rcases b0 with b0|b0
        ·linarith only[C,E,G,M,U4,V1,W,a9,b0,bad62,c,e7,h3,j,n,plusaug20,plusaug23,plusex0,plusintD,pluspolar62,r,t,x]
        ·linarith only[C,E,G,M,U4,V1,W,a5,b0,bad62,c,h3,h9,j,n,plusaug23,plusex0,plusintD,plusn64,r,score62,t,x]
 ·rcases c with c|c|c
  ·linarith only[L,V,bad62,c,d9,e2,h,old62,plusex0,plusn65,x]
  ·linarith only[L,U4,V,a1,a5,bad62,c,c1,d9,e5,h,old62,plusex0,plusn65,x]
  ·rcases c0 with c0|c0
   ·rcases a8 with a8|a8
    ·rcases L5 with L5|L5
     ·linarith only[L,L5,V,a5,bad62,c,d9,old62,plusex0,plusn65,r,x]
     ·rcases plusnpar with plusnpar|plusnpar
      ·linarith only[V,a5,a8,b8,c,d9,h,h3,p,plusaug20,plusn65,plusnpar,x]
      ·rcases v with v|v
       ·linarith only[L,L5,U4,Xh,a5,a8,b2,b8,bad62,c,c0,d9,h,j,n,plusex0,plusnpar,score62,v,x]
       ·linarith only[A,E,G,I,L,U,U4,Xh,a5,a8,b8,bad62,c,d9,e5,h,j,n,plusex0,plusn65,plusnpar,v,x]
    ·rcases L5 with L5|L5
     ·linarith only[L,L5,V,a5,bad62,c,d9,old62,plusex0,plusn65,r,x]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases plusn64 with plusn64|plusn64
       ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
        ·linarith only[plusex1,plusn64]
        ·linarith only[plusex1,plusn64]
        ·linarith only[plusex1,plusn64]
        ·linarith only[plusex1,plusn64]
        ·rcases C with C|C
         ·rcases v with v|v
          ·rcases plusnpar with plusnpar|plusnpar
           ·rcases D with D|D
            ·linarith only[D,U4,V,a5,a8,b8,c,d9,e5,plusn64,plusn65,plusnpar,pluspolar62,q,r]
            ·rcases plusnpole with plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole
             ·linarith only[plusn64,plusnpole]
             ·linarith only[plusn64,plusnpole]
             ·linarith only[plusn64,plusnpole]
             ·linarith only[C,D,L,U4,a8,b3,b8,c,c0,c2,e5,h3,n,p,plusnpar,plusnpole,pluspolar62,q,r,v]
             ·linarith only[C,D,L,U4,a8,b3,b8,c,c0,c2,d9,n,plusnpar,plusnpole,pluspolar62,q,r,v]
             ·linarith only[A,I,plusn64,plusnpole]
             ·linarith only[A,C,D,L,U4,a8,b3,b8,c,c0,c2,d9,n,plusn64,plusnpar,plusnpole,pluspolar62,q,r,v]
             ·linarith only[U4,V,a5,a8,b8,c,c0,d9,e5,n,old62,plusn64,plusn65,plusnpar,plusnpole,score62,v,x]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusnpar]
            ·linarith only[L5,U4,Xh,a5,a8,b8,bad62,c,c0,d9,e5,j,n,plusboost63,plusex1,plusn64,plusnpar,score62,v,x]
            ·rcases D with D|D
             ·linarith only[D,L,U4,V,Xh,a5,a8,b8,bad62,c,c0,d9,j,n,plusboost63,plusex1,plusn64,plusnpar,pluspolar62,q,v,x]
             ·linarith only[C,D,L,U4,a8,b3,b8,bad62,c,c0,d9,j,n,plusaug23,plusboost63,plusex1,plusn64,plusnpar,pluspolar62,q,v,x]
          ·rcases plusnpar with plusnpar|plusnpar
           ·rcases plusnpole with plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole
            ·linarith only[plusn64,plusnpole]
            ·linarith only[plusn64,plusnpole]
            ·linarith only[plusn64,plusnpole]
            ·rcases D with D|D
             ·linarith only[D,U4,V,a5,a8,b8,c,e5,h3,plusn64,plusn65,plusnpar,plusnpole,pluspolar62,q,r]
             ·linarith only[C,D,E,G,L,U,U4,V,a8,b3,b8,c,c2,e5,h3,n,p,plusnpar,plusnpole,pluspolar62,q,r,score62,v]
            ·rcases D with D|D
             ·linarith only[D,U4,V,a5,a8,b8,c,d9,e5,plusn64,plusn65,plusnpar,pluspolar62,q,r]
             ·linarith only[C,D,E,G,U,V,a8,b3,b8,c,c2,d9,h3,n,plusn64,plusnpar,plusnpole,pluspolar62,q,r,score62,v,x]
            ·linarith only[A,I,plusn64,plusnpole]
            ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
             ·linarith only[plusaug40,plusn64]
             ·linarith only[U4,V,a5,a8,b8,c,d9,e5,plusaug40,plusn64,plusn65,plusnpar,pluspolar62,q,r]
             ·linarith only[plusaug40,plusnpole]
            ·linarith only[L,U4,V,a5,a8,b8,c,d9,e5,p,plusn64,plusn65,plusnpar,plusnpole,x]
           ·rcases D with D|D
            ·linarith only[D,E,G,U,a5,a8,b8,bad62,c,d9,e7,j,n,plusex1,plusn64,plusnpar,pluspolar62,q,score62,v,x]
            ·linarith only[C,D,E,G,L,U,a8,b3,b8,bad62,c,c2,d9,e7,h3,j,n,plusex1,plusnpar,pluspolar62,q,r,score62,v,x]
         ·linarith only[A,C,E,G,I,L,M,U4,a5,a8,b8,bad62,c,c0,d9,e5,j,n,plusex1,plusn64,pluspolar62,q,r,score62,x]
       ·rcases C with C|C
        ·rcases v with v|v
         ·rcases D with D|D
          ·linarith only[D,F,L5,U4,V,Xh,a5,a8,b2,b8,bad62,c,c0,d9,j,n,plusex0,plusn64,pluspolar62,q,r,score62,v]
          ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[C,D,L,U4,a8,b3,b8,bad62,c,c0,d9,j,n,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,r,v,x]
            ·linarith only[F,L5,a5,a8,b8,c,plusboost63,plusex1]
            ·linarith only[C,D,F,L,U4,a8,b3,b8,bad62,c,c0,d9,j,n,p,plusaug23,plusboost63,plusex0,pluspolar62,q,v,x]
           ·linarith only[C,D,U4,a8,b2,b3,b8,bad62,c,c0,c2,d9,e5,j,n,plusaug23,plusex0,plusex1,plusn64,pluspolar62,q,r,v]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
            ·linarith only[D,L5,U4,Xh,a5,a8,b2,b8,bad62,c,c0,d9,e7,n,plusboost63,plusex0,plusex1,plusn64,q,score62,v,x]
            ·linarith only[C,D,F,L,U4,a8,b3,b8,bad62,c,c0,d9,n,plusaug23,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
           ·rcases V1 with V1|V1
            ·linarith only[C,D,U4,V1,Xh,a5,a8,b2,b3,b8,bad62,c,c0,c2,d9,j,n,plusex0,plusn64,pluspolar62,q,r,score62,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[C,D,L,U4,V1,a8,b3,b8,bad62,c,c0,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
              ·linarith only[D,L5,U4,V1,a8,b8,bad62,c,c0,d9,j,n,p,plusadv12,plusboost63,plusex0,plusex1,q,t,v,x]
              ·linarith only[C,D,L,U4,a8,b3,b8,bad62,c,c0,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
              ·linarith only[C,D,F,L,U4,a0,b2,b3,bad62,c,c0,j,n,plusadv12,plusboost63,plusex0,plusn64,pluspolar62,q,r,v,x]
             ·linarith only[D,L5,U4,V1,a5,a8,b8,bad62,c,c0,d9,j,n,p,plusboost63,plusex0,plusex1,q,score62,t,v,x]
             ·linarith only[C,D,F,L,U4,a8,b3,b8,bad62,c,c0,d9,j,n,p,plusaug23,plusboost63,plusex0,pluspolar62,q,v,x]
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
            ·linarith only[D,L5,U4,Xh,a5,a8,b2,b8,bad62,c,c0,d9,e7,j,n,plusboost63,plusex1,plusn64,q,score62,v,x]
            ·linarith only[C,D,F,L,U4,a8,b3,b8,bad62,c,c0,d9,j,n,plusaug23,plusboost63,plusex1,plusn64,pluspolar62,q,v,x]
         ·rcases D with D|D
          ·linarith only[D,F,L5,a5,a8,b8,bad62,c,d9,e7,j,plusex0,plusn64,plusn65,pluspolar62,q,r,x]
          ·rcases V1 with V1|V1
           ·linarith only[C,D,E,G,U,U4,V1,Xh,a5,a8,b3,b8,bad62,c,c2,d9,e5,j,n,plusex0,plusn64,pluspolar62,q,r,score62,v]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
             ·linarith only[D,E,G,L,U,U4,V1,Xh,a8,b8,bad62,c,d9,e5,j,n,plusadv12,plusex0,plusex1,plusn64,q,score62,v,x]
             ·linarith only[C,D,E,G,U,U4,V1,a8,b3,b8,bad62,c,c2,d9,e5,j,n,p,plusadv12,plusaug23,plusex0,plusex1,pluspolar62,q,v,x]
             ·linarith only[D,E,G,L,U,a8,b8,bad62,c,c2,d9,e7,h3,n,plusadv12,plusex0,plusex1,plusn64,score62,v,x]
             ·linarith only[C,D,E,G,L,U,V1,a8,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusex0,plusex1,plusn64,pluspolar62,q,score62,v,x]
             ·linarith only[D,E,G,L,U,a8,b8,bad62,c,c2,d9,e7,h3,j,n,plusadv12,plusex1,plusn64,score62,v,x]
            ·linarith only[A,D,E,F,G,I,L5,U,V1,a5,a8,b8,bad62,c,d9,j,n,p,plusadv12,plusex0,score62,t,v,x]
            ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
             ·linarith only[C,D,E,G,L,U,Xh,a8,b3,b8,bad62,c,d9,h3,j,n,plusadv12,plusex0,plusex1,plusn64,pluspolar62,q,score62,v,x]
             ·linarith only[C,D,E,G,U,U4,V1,a8,b3,b8,bad62,c,c2,d9,e5,j,n,p,plusadv12,plusaug23,plusex0,plusex1,pluspolar62,q,v,x]
             ·linarith only[C,D,E,G,L,U,a8,b3,b8,bad62,c,c2,d9,e7,h3,n,plusex0,plusex1,plusn64,pluspolar62,q,r,score62,v,x]
             ·linarith only[C,D,E,G,L,U,V1,a8,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusex0,plusex1,plusn64,pluspolar62,q,score62,v,x]
             ·linarith only[C,D,E,G,L,U,a8,b3,b8,bad62,c,c2,d9,e7,h3,j,n,plusex1,plusn64,pluspolar62,q,r,score62,v,x]
            ·linarith only[C,D,E,F,G,U,Xh,a0,b2,b3,bad62,c,j,n,plusadv12,plusex0,plusn64,pluspolar62,q,r,score62,v,x]
        ·linarith only[A,C,E,F,G,I,L,L5,M,U4,a5,a8,b8,bad62,c,c0,d9,e5,j,n,plusex0,plusn64,pluspolar62,r,score62,x]
      ·rcases b0 with b0|b0
       ·linarith only[F,V,a8,b0,b8,bad62,c,c0,d9,old62,plusex0,plusn65,pluspolar62,r]
       ·rcases V1 with V1|V1
        ·linarith only[F,L,U4,V,V1,a8,b8,bad62,c,c0,d9,e5,old62,p,plusex0,plusn65,pluspolar62,r]
        ·rcases C with C|C
         ·rcases plusn64 with plusn64|plusn64
          ·linarith only[A,C,L,M,U4,a8,b0,b3,b8,bad62,c,c0,d9,e5,j,n,p,plusaug23,plusex0,plusn64,pluspolar62]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·linarith only[A,C,F,L,M,U4,a8,b0,b2,b3,b8,bad62,c,c0,d9,e5,j,n,plusboost63,plusex0,plusn64,pluspolar62]
           ·linarith only[C,F,L5,M,V1,a5,a8,b3,b8,bad62,c,c0,d9,j,n,p,plusboost63,plusex0,pluspolar62,score62,t,x]
           ·linarith only[A,C,F,L,M,a8,b0,b2,b3,b8,bad62,c,c0,d9,j,n,p,plusaug23,plusboost63,plusex0,pluspolar62]
         ·linarith only[A,C,E,F,G,I,L,M,U4,V1,a8,b0,b8,bad62,c,c0,d9,e5,j,n,p,plusex0,pluspolar62,r,score62,x]
   ·rcases a8 with a8|a8
    ·rcases L5 with L5|L5
     ·linarith only[L,L5,V,a5,bad62,c,d9,old62,plusex0,plusn65,r,x]
     ·rcases plusnpar with plusnpar|plusnpar
      ·linarith only[V,a5,a8,b8,c,d9,h,h3,p,plusaug20,plusn65,plusnpar,x]
      ·rcases v with v|v
       ·rcases C with C|C
        ·linarith only[C,F,L,L5,U4,Xh,a5,a8,b3,b8,bad62,c,c0,d9,h,j,n,plusex0,plusn65,plusnpar,score62,v,x]
        ·linarith only[A,C,E,F,G,I,L,M,U4,a5,a8,b8,bad62,c,c0,d9,e5,h,j,n,plusex0,plusn65,plusnpar,score62,x]
       ·linarith only[A,E,G,I,L,U,U4,Xh,a5,a8,b8,bad62,c,d9,e5,h,j,n,plusex0,plusn65,plusnpar,v,x]
    ·rcases L5 with L5|L5
     ·linarith only[L,L5,V,a5,bad62,c,d9,old62,plusex0,plusn65,r,x]
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases D with D|D
       ·rcases plusn64 with plusn64|plusn64
        ·linarith only[D,L,U4,V,a5,a8,b8,bad62,c,d9,e5,e7,j,plusex0,plusn64,plusn65,pluspolar62,q,r]
        ·linarith only[D,F,L5,a5,a8,b8,bad62,c,d9,e7,j,plusex0,plusn64,plusn65,pluspolar62,q,r,x]
       ·rcases plusn64 with plusn64|plusn64
        ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
         ·linarith only[plusex1,plusn64]
         ·linarith only[plusex1,plusn64]
         ·linarith only[plusex1,plusn64]
         ·linarith only[plusex1,plusn64]
         ·rcases plusnpar with plusnpar|plusnpar
          ·rcases plusnpole with plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole
           ·linarith only[plusn64,plusnpole]
           ·linarith only[plusn64,plusnpole]
           ·linarith only[plusn64,plusnpole]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[plusaug41,plusn64]
            ·linarith only[D,L,V,a8,b8,c,c2,h3,old62,plusaug41,plusn64,plusn65,plusnpar,plusnpole,q,r]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[D,L,U4,V,a8,b8,c,c2,e5,h3,plusadv12,plusaug41,plusn65,plusnpar,plusnpole,q,r]
             ·linarith only[L,U4,V,a5,a8,b8,c,e5,h3,plusadv12,plusaug41,plusn64,plusn65,plusnpar,plusnpole,x]
             ·rcases g4 with g4|g4
              ·linarith only[g4,h3,plusnpole]
              ·rcases v with v|v
               ·rcases C with C|C
                ·linarith only[C,D,L,M,U4,a8,b3,b8,c,c2,e5,g4,n,plusadv12,plusaug41,plusnpar,pluspolar62,q,r,v]
                ·linarith only[C,D,E,G,M,U4,V,a8,b8,c,c0,c2,e5,g4,n,plusadv12,plusaug41,plusnpar,q,r,score62,x]
               ·rcases C with C|C
                ·linarith only[C,D,E,G,L,U,U4,V,a8,b3,b8,c,c2,e5,g4,n,plusadv12,plusaug41,plusnpar,pluspolar62,q,score62,v,x]
                ·linarith only[C,D,E,G,U,U4,V,a8,b8,c,c0,c2,e5,g4,n,plusadv12,plusaug41,plusnpar,q,r,score62,v,x]
             ·linarith only[a0,h,plusadv12,plusn64]
           ·rcases v with v|v
            ·rcases C with C|C
             ·rcases w8 with w8|w8
              ·rcases b0 with b0|b0
               ·linarith only[C,D,U4,V,a5,a8,b0,b1,b3,b8,c,c2,d9,j,n,p,plusn64,plusnpar,pluspolar62,q,r,score62,v,w8]
               ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
                ·linarith only[plusaug40,plusn64]
                ·linarith only[U4,V,a5,a8,b8,c,d9,e5,plusaug40,plusn64,plusn65,plusnpar,pluspolar62,q,r]
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·linarith only[plusaug41,plusn64]
                 ·linarith only[C,D,U4,V,a8,b1,b3,b8,c,c2,d9,h3,j,n,p,plusaug41,plusn64,plusnpar,plusnpole,q,r,score62,v,w8]
                 ·linarith only[C,D,L,U4,a8,b0,b3,b8,c,c2,d9,n,plusaug40,plusaug41,plusnpar,plusnpole,pluspolar62,q,r,v]
              ·linarith only[C,D,L,M,U4,W,a7,a8,b3,b8,c,c0,d9,n,p,plusn64,plusnpar,pluspolar62,q,v,w8]
             ·linarith only[C,D,E,G,M,V,a8,b8,c,c0,d9,h3,n,plusn64,plusn65,plusnpar,plusnpole,q,r,score62,x]
            ·rcases C with C|C
             ·linarith only[C,D,E,G,U,V,a8,b3,b8,c,c2,d9,h3,n,plusn64,plusnpar,plusnpole,pluspolar62,q,r,score62,v,x]
             ·linarith only[C,D,E,G,U,V,a8,b8,c,c0,d9,h3,n,plusn64,plusn65,plusnpar,plusnpole,q,r,score62,v,x]
           ·linarith only[A,I,plusn64,plusnpole]
           ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
            ·linarith only[plusaug40,plusn64]
            ·linarith only[U4,V,a5,a8,b8,c,d9,e5,plusaug40,plusn64,plusn65,plusnpar,pluspolar62,q,r]
            ·linarith only[plusaug40,plusnpole]
           ·linarith only[A,I,L,U4,V,a5,a8,b8,c,d9,e5,plusn64,plusn65,plusnpar,plusnpole,q]
          ·rcases plusintD with plusintD|plusintD
           ·linarith only[A,I,e7,plusintD,plusn64]
           ·rcases C with C|C
            ·rcases v with v|v
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusnpar]
              ·linarith only[C,L5,U4,Xh,a5,a8,b3,b8,bad62,c,c0,d9,e5,j,n,plusboost63,plusex1,plusn64,plusnpar,score62,v,x]
              ·linarith only[C,D,L,M,U4,a8,b3,b8,bad62,c,d9,h3,j,n,plusaug23,plusboost63,plusex1,plusn64,plusnpar,pluspolar62,q,v,x]
             ·linarith only[C,D,E,G,L,U,a8,b3,b8,bad62,c,c2,d9,e7,h3,j,n,plusex1,plusnpar,pluspolar62,q,r,score62,v,x]
            ·linarith only[C,D,E,G,L,M,a8,b8,bad62,c,c0,d9,e7,h3,j,n,plusex1,plusintD,plusn64,plusnpar,r,score62,x]
        ·rcases v with v|v
         ·rcases C with C|C
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug23,plusboost63]
           ·rcases b0 with b0|b0
            ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
             ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,d9,j,n,plusex0,plusex1,plusn64,plusn65,pluspolar62,q,r,v]
             ·linarith only[bad62,e7,j,plusboost63,plusex0,plusex1,plusn64]
             ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·rcases V1 with V1|V1
               ·linarith only[V1,a5,a8,b8,bad62,c,c2,d9,e7,j,plusadv12,plusboost63,plusex0,plusex1,plusn64,plusn65,r]
               ·linarith only[C,D,L,U4,V1,a8,b3,b8,bad62,c,c0,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
              ·linarith only[D,L5,U4,a5,a8,b2,b8,bad62,c,d9,e5,j,plusadv12,plusex0,plusn64,plusn65,q,r]
              ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,c0,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
              ·linarith only[C,D,F,U4,a0,b0,b2,b3,bad62,c,j,n,plusadv12,plusex0,plusn64,plusn65,pluspolar62,q,r,v]
             ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
            ·rcases V1 with V1|V1
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[C,U4,V1,Xh,a5,a8,b3,b8,bad62,c,c0,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusn64,plusn65,r,v]
              ·linarith only[D,L5,U4,a5,a8,b2,b8,bad62,c,d9,e5,j,plusadv12,plusex0,plusn64,plusn65,q,r]
              ·linarith only[C,D,L,U4,V1,W,a5,a8,b3,b8,bad62,c,c0,d9,j,n,plusadv12,plusboost63,plusex0,plusn64,pluspolar62,q,r,v]
              ·linarith only[C,D,F,U4,V1,a0,b0,b2,b3,bad62,c,h9,j,n,plusadv12,plusboost63,plusex0,plusn64,plusn65,pluspolar62,q,r,score62,v]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[C,D,L,U4,V1,Xh,a8,b3,b8,bad62,c,c0,d9,e5,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusn64,q,v,x]
               ·linarith only[A,C,D,F,L5,M,U4,V1,a5,a8,b0,b3,b8,bad62,c,d9,j,n,plusadv12,plusboost63,plusex0,q,t,v,x]
               ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,d9,h3,h9,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusn64,pluspolar62,q,v,x]
               ·linarith only[C,D,F,L,U4,a0,b0,b2,b3,bad62,c,h9,j,n,plusadv12,plusboost63,plusex0,plusn64,pluspolar62,q,r,v,x]
              ·linarith only[D,L,U4,V,V1,Xh,a8,b0,b2,b8,bad62,c,c0,d9,e7,h9,j,n,plusaug40,plusex0,pluspolar62,q,v,x]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[C,D,L,U4,V1,Xh,a8,b0,b3,b8,bad62,c,d9,e5,j,n,plusadv12,plusaug40,plusex0,plusex1,plusn64,q,score62,v,x]
                ·linarith only[C,D,U4,V1,a8,b3,b8,bad62,c,c0,c2,d9,e5,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
                ·linarith only[C,D,L,U4,V1,a8,b3,b8,bad62,c,c0,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
               ·linarith only[A,C,D,F,L5,U4,V1,a5,a8,b0,b3,b8,bad62,c,d9,j,n,plusadv12,plusaug40,plusboost63,plusex0,q,t,v,x]
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,d9,h3,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[C,D,U4,a8,b0,b3,b8,bad62,c,c2,d9,e5,h3,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v]
                ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
                ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
               ·linarith only[C,D,F,L,U4,a0,b0,b2,b3,bad62,c,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusn64,pluspolar62,q,r,v,x]
           ·linarith only[D,L5,U4,a5,a8,b2,b8,bad62,c,d9,e5,j,plusboost63,plusex0,plusn64,plusn65,q,r]
           ·linarith only[A,C,D,F,I,L,M,U4,a8,b3,b8,bad62,c,d9,h3,j,n,plusaug23,plusboost63,plusex0,pluspolar62,q,v,x]
          ·linarith only[C,D,E,G,L,L5,M,U4,a8,b8,bad62,c,c0,c2,d9,e5,j,n,plusex0,plusn64,plusn65,r,score62,x]
         ·rcases V1 with V1|V1
          ·linarith only[D,E,G,U,U4,V1,Xh,a5,a8,b8,bad62,c,c2,d9,e5,e7,j,n,plusex0,plusn64,q,r,score62,v]
          ·rcases plusintD with plusintD|plusintD
           ·rcases C with C|C
            ·linarith only[A,C,D,E,G,I,U,U4,V,a8,b2,b3,b8,bad62,c,c2,d9,e5,e7,j,n,plusex0,plusintD,plusn65,pluspolar62,v,x]
            ·linarith only[A,C,D,E,G,I,U,U4,V,Xh,a8,b2,b8,bad62,c,c0,c2,d9,e5,e7,j,n,plusex0,plusintD,v,x]
           ·rcases b0 with b0|b0
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·rcases C with C|C
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[D,E,G,L,U,U4,V1,Xh,a8,b8,bad62,c,d9,e5,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,q,v,x]
                ·linarith only[C,D,E,G,U,U4,V1,a8,b3,b8,bad62,c,c2,d9,e5,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
                ·linarith only[C,D,E,G,L,U,V1,a8,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
               ·linarith only[A,D,E,F,G,I,L5,U,V1,a5,a8,b8,bad62,c,d9,j,n,plusadv12,plusboost63,plusex0,plusn64,t,v,x]
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[C,D,E,G,L,U,Xh,a5,a8,b3,b8,bad62,c,h3,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[C,D,E,G,U,U4,V1,a8,b3,b8,bad62,c,c2,d9,e5,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
                ·linarith only[C,D,E,G,L,U,V1,a8,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
               ·linarith only[C,D,E,F,G,L,U,Xh,a0,b3,bad62,c,j,n,plusadv12,plusboost63,plusex0,plusn64,pluspolar62,q,r,score62,v,x]
              ·linarith only[C,D,E,G,L,U,V1,a5,a8,b0,b8,bad62,c,d9,h3,j,n,plusboost63,plusex0,plusintD,plusn64,pluspolar62,r,v,x]
             ·linarith only[A,D,E,F,G,I,L5,U,V1,a5,a8,b8,bad62,c,d9,j,n,p,plusboost63,plusex0,score62,t,v,x]
             ·rcases C with C|C
              ·linarith only[C,D,E,F,G,L,U,Xh,a8,b3,b8,bad62,c,d9,h3,j,n,plusboost63,plusex0,plusn64,pluspolar62,q,score62,v,x]
              ·linarith only[C,D,E,G,L,U,V1,a5,a8,b0,b8,bad62,c,d9,h3,j,n,plusboost63,plusex0,plusintD,plusn64,pluspolar62,score62,v,x]
            ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
             ·rcases C with C|C
              ·linarith only[C,D,E,G,L,U,U4,Xh,a8,b3,b8,bad62,c,d9,e5,j,n,plusaug40,plusex0,plusn64,pluspolar62,q,r,score62,v,x]
              ·linarith only[C,D,E,G,L,M,U4,V1,a8,b0,b8,bad62,c,d9,e5,h9,j,n,plusaug40,plusex0,plusintD,plusn64,r,score62,x]
             ·linarith only[D,E,G,L,U,U4,V,V1,Xh,a5,a8,b8,bad62,c,e5,h3,j,n,plusaug40,plusex0,pluspolar62,q,v,x]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·rcases C with C|C
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[D,E,G,L,U,U4,V1,Xh,a8,b8,bad62,c,e5,h3,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,q,v,x]
                 ·linarith only[C,D,E,G,U,U4,V1,a8,b3,b8,bad62,c,c2,e5,h3,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                 ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
                 ·linarith only[C,D,E,G,L,U,V1,a8,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                 ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
                ·linarith only[A,D,E,F,G,I,L5,U,V1,a5,a8,b8,bad62,c,d9,j,n,plusadv12,plusboost63,plusex0,plusn64,t,v,x]
                ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                 ·linarith only[C,D,E,G,L,U,Xh,a5,a8,b3,b8,bad62,c,h3,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                 ·linarith only[C,D,E,G,U,U4,V1,a8,b3,b8,bad62,c,c2,d9,e5,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                 ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
                 ·linarith only[C,D,E,G,L,U,V1,a8,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                 ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
                ·linarith only[C,D,E,F,G,L,U,Xh,a0,b3,bad62,c,j,n,plusadv12,plusboost63,plusex0,plusn64,pluspolar62,q,r,score62,v,x]
               ·linarith only[C,D,E,G,L,U,U4,V1,a8,b0,b8,bad62,c,c0,e5,h3,j,n,plusaug40,plusboost63,plusex0,plusintD,plusn64,r,v,x]
              ·linarith only[A,D,E,F,G,I,L5,U,V1,a5,a8,b8,bad62,c,d9,j,n,p,plusboost63,plusex0,score62,t,v,x]
              ·rcases C with C|C
               ·linarith only[C,D,E,F,G,L,U,Xh,a8,b3,b8,bad62,c,d9,h3,j,n,plusboost63,plusex0,plusn64,pluspolar62,q,score62,v,x]
               ·linarith only[C,D,E,G,L,U,U4,V1,a5,a8,b0,b8,bad62,c,e5,h3,j,n,plusaug40,plusboost63,plusex0,plusintD,plusn64,score62,v,x]
      ·rcases D with D|D
       ·rcases plusnpar with plusnpar|plusnpar
        ·linarith only[D,F,U4,V,a8,a9,b2,b8,c,c0,d9,e5,p,plusn65,plusnpar,pluspolar62,q,r]
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·linarith only[D,L,L5,U4,a5,a8,b8,bad62,c,c0,d9,e5,j,plusadv12,plusex0,plusn65,plusnpar,pluspolar62,q,r]
         ·linarith only[F,L5,U4,a5,a8,b2,b8,bad62,c,d9,e5,j,plusadv12,plusex0,plusn65,plusnpar,x]
         ·linarith only[D,L,M,U4,V,Xh,a8,b8,bad62,c,c0,d9,e5,h3,j,plusadv12,plusex0,plusn65,plusnpar,pluspolar62,q]
         ·linarith only[D,F,M,V,Xh,a0,b2,bad62,c,c0,j,plusadv12,plusex0,plusn65,plusnpar,pluspolar62,q,r]
       ·rcases plusn64 with plusn64|plusn64
        ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
         ·linarith only[plusex1,plusn64]
         ·linarith only[plusex1,plusn64]
         ·linarith only[plusex1,plusn64]
         ·linarith only[plusex1,plusn64]
         ·rcases plusnpar with plusnpar|plusnpar
          ·rcases plusnpole with plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole|plusnpole
           ·linarith only[plusn64,plusnpole]
           ·linarith only[plusn64,plusnpole]
           ·linarith only[plusn64,plusnpole]
           ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
            ·linarith only[plusaug41,plusn64]
            ·linarith only[D,L,V,a8,b8,c,c2,h3,old62,plusaug41,plusn64,plusn65,plusnpar,plusnpole,q,r]
            ·rcases C with C|C
             ·rcases b0 with b0|b0
              ·linarith only[C,M,a8,b0,b3,b8,c,c0,h3,n,plusaug41,plusn64,plusnpar,plusnpole,pluspolar62,r]
              ·linarith only[C,D,L,M,U4,a8,b0,b3,b8,c,c2,e5,h3,h9,n,plusaug41,plusnpar,plusnpole,pluspolar62,r]
             ·linarith only[C,D,E,G,M,U4,V,a8,b8,c,c0,c2,e5,h3,n,plusaug41,plusnpar,plusnpole,q,r,score62,x]
           ·rcases C with C|C
            ·rcases V1 with V1|V1
             ·linarith only[C,M,V1,a8,b3,b8,c,c0,d9,n,p,plusn64,plusnpar,pluspolar62,r]
             ·rcases b0 with b0|b0
              ·linarith only[C,L,M,V1,a8,b0,b3,b8,c,c0,d9,e7,n,plusn64,plusnpar,pluspolar62]
              ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
               ·linarith only[plusaug40,plusn64]
               ·linarith only[M,U4,V,V1,a8,b0,b8,c,c0,d9,e5,h9,plusaug40,plusn64,plusn65,plusnpar,plusnpole,pluspolar62,q,score62]
               ·rcases g4 with g4|g4
                ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
                 ·linarith only[plusaug41,plusn64]
                 ·linarith only[D,L,V,V1,a8,b8,c,c2,g4,h3,plusaug41,plusn65,plusnpar,plusnpole,q]
                 ·rcases v with v|v
                  ·linarith only[C,D,L,U4,a8,b0,b3,b8,c,c2,d9,n,plusaug40,plusaug41,plusnpar,plusnpole,pluspolar62,r,v]
                  ·linarith only[C,D,E,G,U,V,a8,b0,b3,b8,c,c2,d9,h3,n,plusaug40,plusaug41,plusn65,plusnpar,plusnpole,pluspolar62,q,r,score62,v]
                ·linarith only[C,D,L,M,U4,a8,b0,b3,b8,c,c2,e5,g4,n,p,plusaug40,plusnpar,plusnpole,pluspolar62,r]
            ·linarith only[C,D,E,G,M,V,a8,b8,c,c0,d9,h3,n,plusn64,plusn65,plusnpar,plusnpole,q,r,score62,x]
           ·linarith only[A,I,plusn64,plusnpole]
           ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
            ·linarith only[plusaug40,plusn64]
            ·linarith only[U4,V,a8,b8,c,c0,d9,e5,p,plusaug40,plusn64,plusn65,plusnpar,pluspolar62,q,r]
            ·linarith only[plusaug40,plusnpole]
           ·linarith only[A,I,L,U4,V,a5,a8,b8,c,d9,e5,plusn64,plusn65,plusnpar,plusnpole,q]
          ·rcases plusintD with plusintD|plusintD
           ·linarith only[A,I,e7,plusintD,plusn64]
           ·rcases C with C|C
            ·rcases b0 with b0|b0
             ·linarith only[C,M,a8,b0,b3,b8,bad62,c,c0,d9,j,n,plusaug23,plusex1,plusn64,plusnpar,pluspolar62,r]
             ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
              ·linarith only[plusaug23,plusboost63]
              ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusnpar]
              ·linarith only[L5,U4,a5,a8,b8,bad62,c,d9,e5,j,plusboost63,plusex1,plusn64,plusn65,plusnpar,x]
              ·linarith only[C,D,L,M,a8,b0,b3,b8,bad62,c,d9,h3,h9,j,n,plusaug23,plusboost63,plusex1,plusintD,plusn64,plusnpar,pluspolar62]
            ·linarith only[C,D,E,G,L,M,a8,b8,bad62,c,c0,d9,e7,h3,j,n,plusex1,plusintD,plusn64,plusnpar,r,score62,x]
        ·rcases C with C|C
         ·rcases v with v|v
          ·rcases V1 with V1|V1
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·linarith only[plusaug23,plusboost63]
            ·rcases w8 with w8|w8
             ·linarith only[C,F,V1,a8,b1,b2,b3,b8,bad62,c,d9,e7,j,n,plusboost63,plusex0,plusn64,pluspolar62,r,v,w8]
             ·linarith only[C,F,L,V1,W,a7,a8,b2,b3,b8,bad62,c,c0,d9,e7,n,plusboost63,plusex0,plusn64,pluspolar62,v,w8]
            ·linarith only[D,L5,U4,a5,a8,b2,b8,bad62,c,d9,e5,j,plusboost63,plusex0,plusn64,plusn65,q,r]
            ·linarith only[C,F,L,V1,W,a8,b2,b3,b8,bad62,c,c0,d9,j,n,p,plusaug23,plusboost63,plusex0,pluspolar62,v]
           ·rcases b0 with b0|b0
            ·linarith only[C,F,L,V1,W,a8,b0,b2,b3,b8,bad62,c,c0,d9,e7,j,n,plusaug23,plusex0,pluspolar62,v]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug23,plusboost63]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[D,L,U4,V1,Xh,a8,b8,bad62,c,e5,h3,j,n,plusadv12,plusaug40,plusex0,plusn64,pluspolar62,q,v,x]
               ·linarith only[A,D,F,I,L5,U4,V1,a5,a8,b8,bad62,c,d9,j,n,plusadv12,plusboost63,plusex0,pluspolar62,q,t,v,x]
               ·linarith only[A,C,D,L,U4,a8,b0,b3,b8,bad62,c,d9,h3,h9,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusn64,pluspolar62,v]
               ·linarith only[C,D,F,L,U4,a0,b0,b2,b3,bad62,c,e5,h9,j,n,plusadv12,plusboost63,plusex0,plusn64,pluspolar62,r,v]
              ·linarith only[D,L,U4,V,V1,Xh,a8,a9,b0,b2,b8,bad62,c,c0,d9,h9,j,n,plusaug40,plusex0,plusn64,pluspolar62,v,x]
              ·rcases plusintD with plusintD|plusintD
               ·linarith only[A,C,D,I,U4,a8,b0,b2,b3,b8,bad62,c,c2,d9,e5,e7,j,n,plusboost63,plusex0,plusintD,pluspolar62,v]
               ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
                ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,d9,j,n,plusaug40,plusboost63,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,v]
                ·linarith only[bad62,e7,j,plusboost63,plusex0,plusex1,plusn64]
                ·linarith only[L,bad62,e7,plusboost63,plusex0,plusex1,plusn64]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[C,D,L,U4,V1,a8,b3,b8,bad62,c,c0,c2,d9,j,n,plusadv12,plusboost63,plusex0,plusex1,plusn64,pluspolar62,q,v,x]
                 ·linarith only[D,L5,U4,V1,a5,a8,b8,bad62,c,d9,j,n,p,plusadv12,plusboost63,plusex0,plusex1,pluspolar62,q,t,v,x]
                 ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,c2,d9,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusex1,plusintD,plusn64,pluspolar62,v]
                 ·linarith only[C,D,F,L,U4,a0,b0,b2,b3,bad62,c,j,n,plusadv12,plusaug40,plusboost63,plusex0,plusintD,plusn64,pluspolar62,r,v]
                ·linarith only[L,bad62,e7,j,plusboost63,plusex1,plusn64]
             ·linarith only[A,D,F,I,L5,U4,V1,a5,a8,b8,bad62,c,d9,j,n,plusboost63,plusex0,pluspolar62,q,score62,t,v,x]
             ·linarith only[A,C,D,L,U4,a8,b0,b2,b3,b8,bad62,c,d9,h9,j,n,p,plusaug23,plusboost63,plusex0,pluspolar62,v]
          ·rcases b0 with b0|b0
           ·linarith only[C,D,E,G,U,Xh,a5,a8,b0,b3,b8,bad62,c,c0,d9,e7,j,n,plusex0,plusn64,plusn65,pluspolar62,q,r,v]
           ·rcases plusintD with plusintD|plusintD
            ·linarith only[A,C,D,E,G,I,U,U4,V,Xh,a8,b0,b2,b3,b8,bad62,c,c2,d9,e5,e7,j,n,plusex0,plusintD,pluspolar62,v,x]
            ·rcases V1 with V1|V1
             ·linarith only[C,D,E,G,U,U4,V1,Xh,a5,a8,b3,b8,bad62,c,c0,d9,e5,j,n,plusex0,plusn64,plusn65,pluspolar62,q,r,score62,v]
             ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
              ·linarith only[C,D,E,G,L,U,U4,Xh,a8,b0,b3,b8,bad62,c,d9,e5,h9,j,n,plusaug40,plusex0,plusn64,pluspolar62,q,r,score62,v,x]
              ·linarith only[A,D,E,F,G,L,U,V1,Xh,a8,b0,b8,bad62,c,c0,d9,h9,j,n,plusaug40,plusex0,plusintD,plusn64,pluspolar62,v,x]
              ·rcases plusex1 with plusex1|plusex1|plusex1|plusex1|plusex1
               ·linarith only[C,D,E,G,L,U,U4,V1,a8,b0,b3,b8,bad62,c,d9,e5,j,n,plusaug40,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,score62,v,x]
               ·linarith only[C,D,E,G,U,U4,V1,a8,b0,b2,b3,b8,bad62,c,c2,d9,e5,j,n,plusaug23,plusaug40,plusex0,plusex1,plusn64,pluspolar62,q,r,v]
               ·linarith only[C,D,E,G,L,U,a8,b0,b3,b8,bad62,c,c2,d9,e7,h3,n,plusaug40,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,score62,v,x]
               ·linarith only[C,D,E,G,L,U,V1,a8,b0,b3,b8,bad62,c,c2,d9,j,n,plusaug40,plusex0,plusex1,plusintD,plusn64,pluspolar62,r,score62,v,x]
               ·linarith only[C,D,E,G,L,U,a8,b0,b3,b8,bad62,c,c2,d9,e7,h3,j,n,plusaug40,plusex1,plusintD,plusn64,pluspolar62,r,score62,v,x]
         ·linarith only[C,D,E,G,L,L5,M,U4,a8,b8,bad62,c,c0,c2,d9,e5,j,n,plusex0,plusn64,plusn65,r,score62,x]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66nq (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (pole66:e=1→i=0→a=1→h=0→m≤1)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
 0≤16*k-6*l-16*s+4*a+6*d+1*o-4*(a%2)+57*i-1*b+8*P-4*R+1*H+4*w+1*exc:=by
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
 have at64:(0≤ e-1∧0≤ -i∧0≤ -H∧0≤ a-1)∨0≤8*k-3*l-8*s+2*a+2*d+o-2*(a%2)+28*i+4*P-2*R+2*w:=by
  by_cases ex₀:e=1∧i=0∧H=0∧0<a
  ·left;clear * - ex₀;omega
  right
  have nb:=r64nq r pr 0 (by decide) (fun hn hi hh ha=>False.elim (ex₀ ⟨hn,hi,hh,ha⟩))
  clear * - nb;omega
 have at65:=r65nq r pr exc exc0 exc1
 refine tree66nq (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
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
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r0 r29;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - exc0;omega
 ·clear * - exc1 r0 r3 r34;omega
 ·clear * - ;omega
 ·clear * - at64;omega
 ·clear * - at65;omega
 ·clear * - r30 r15 r18;omega
 ·clear * - pole66 r0 r7 r13;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
