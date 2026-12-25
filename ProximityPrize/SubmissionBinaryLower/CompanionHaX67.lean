import ProximityPrize.SubmissionBinaryLower.CompanionHaX66
import ProximityPrize.SubmissionBinaryLower.CompanionHaXPlus66
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (F0:0≤ i-b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (p:0≤ 1+2*d-o)
 (E:0≤ g)
 (t:0≤ yy)
 (b2:0≤ -g∨0≤ -yy)
 (q:0≤ -l+2*s-o)
 (f9:0≤ 1+2*d+i)
 (L:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (f6:0≤ 2*a+2*i+4*R+m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (f4:0≤ xr-yr∨0≤ xr)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (c7:0≤ uu-zz∨0≤ -yr+uu)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g4:0≤ -4-4*R∨0≤ 4*R)
 (a8:0≤ -k+2*a∨0≤ -4+k-2*a)
 (c8:0≤ yy-g∨0≤ -2-yy+g)
 (b6:0≤ -1-d∨0≤ d)
 (e1:0≤ -s∨0≤ -1+s)
 (k8:0≤ -4-3*R-T∨0≤ 3*R+T)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (j6:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (q5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (y9:0≤ 8+a-i+e-m∨0≤ -10-a+i-e+m)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug101:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusha66a:0≤ k-l+a+6*d-2*o+7*i+2*yy+v)
 (plusintD2:0≤ -d∨0≤ d-1):
 0≤2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+1*v:=by
 by_contra! bad62
 rcases b6 with b6|b6
 ·linarith only[B,F0,I,a6,b0,b6,bad62,f9,g7,p]
 ·rcases a1 with a1|a1
  ·rcases d4 with d4|d4
   ·rcases n with n|n
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·rcases Xh with Xh|Xh|Xh
      ·rcases g4 with g4|g4
       ·linarith only[B,C,E,F0,J,S,Xh,b0,b6,bad62,d3,e4,f6,g4,n,p]
       ·rcases f4 with f4|f4
        ·linarith only[C,E,F0,G,I,M,Xh,b0,b6,bad62,c2,d3,e4,f4,plusha66a]
        ·rcases q5 with q5|q5
         ·linarith only[C,E,F0,I,J,M,S,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5]
         ·rcases plusintD2 with plusintD2|plusintD2
          ·linarith only[E,F0,I,J,M,S,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5]
          ·linarith only[C,E,F0,I,J,M,S,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2]
      ·linarith only[B,C,E,F0,I,J,S,Xh,b0,b6,bad62,d3,e4,f6,n,p]
      ·rcases c7 with c7|c7
       ·linarith only[B,C,E,F,F0,I,J,S,Xh,a5,b0,b6,bad62,c7,d3,e4,f6,n,p]
       ·rcases g4 with g4|g4
        ·rcases c1 with c1|c1
         ·linarith only[B,E,F0,J,L,S,Xh,b0,b6,bad62,c0,c1,g4,n,p]
         ·linarith only[B,E,F0,J,L,S,Xh,a1,a5,b0,b6,bad62,c1,c2,c7,g4,n,p]
        ·rcases k8 with k8|k8
         ·linarith only[B,E,F0,I,J,L,S,Xh,a1,a5,bad62,c2,c7,d3,g4,k8,n,p]
         ·rcases f4 with f4|f4
          ·rcases e1 with e1|e1
           ·linarith only[E,F0,G,I,L,M,Xh,b0,b6,bad62,c2,d3,e1,f4,plusha66a]
           ·rcases plusintD2 with plusintD2|plusintD2
            ·linarith only[Xh,a1,a5,c2,c7,e1,p,plusaug2,plusintD2,x]
            ·linarith only[E,F0,I,J,L,M,S,Xh,a1,a5,bad62,c2,c7,d3,f4,n,p,plusintD2]
          ·rcases q5 with q5|q5
           ·linarith only[E,F0,G,I,L,M,Xh,a5,bad62,c2,c7,d3,f4,g4,k8,p,plusha66a,q5]
           ·rcases plusintD2 with plusintD2|plusintD2
            ·linarith only[F0,I,L,M,Xh,a1,a5,b5,bad62,c2,c7,d3,d4,f4,p,plusha66a,plusintD2,q5]
            ·rcases a8 with a8|a8
             ·linarith only[E,F0,I,J,L,M,S,Xh,a8,bad62,d3,f4,k8,n,p,plusintD2]
             ·linarith only[E,F0,I,J,M,S,Xh,a1,a5,a8,b5,bad62,c2,c7,d3,f4,k8,n,p]
     ·linarith only[B,F0,I,a6,b0,b6,bad62,d3,g7,plusaug2]
     ·rcases b2 with b2|b2
      ·linarith only[b2,plusaug2]
      ·linarith only[S,b2,n,plusaug2]
    ·rcases Xh with Xh|Xh|Xh
     ·rcases a8 with a8|a8
      ·rcases q5 with q5|q5
       ·rcases f4 with f4|f4
        ·linarith only[C,E,F0,G,I,M,Xh,b0,b6,bad62,c2,d3,e4,f4,plusha66a]
        ·rcases g4 with g4|g4
         ·linarith only[B,C,F0,M,V,Xh,b0,b6,bad62,d3,f4,f6,g4,n,p,t]
         ·linarith only[C,F0,I,M,V,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5,t]
       ·rcases f4 with f4|f4
        ·linarith only[C,E,F0,G,I,M,Xh,b0,b6,bad62,c2,d3,e4,f4,plusha66a]
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[C,F0,I,M,a6,a8,b5,bad62,e4,f4,g7,p,plusintD2,q5]
         ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2,t]
      ·linarith only[B,F0,I,V,Xh,a8,b5,b6,bad62,d3,n,p,t]
     ·rcases f4 with f4|f4
      ·rcases e1 with e1|e1
       ·linarith only[C,E,F0,G,I,M,b0,b6,bad62,c2,d3,e1,e4,f4,plusha66a]
       ·rcases c1 with c1|c1<;>linarith only[E,F0,M,V,Xh,a1,a6,b0,b6,bad62,c1,c2,d3,e1,f4,n,p,t]
      ·rcases g4 with g4|g4
       ·rcases c1 with c1|c1
        ·rcases plusaug101 with plusaug101|plusaug101
         ·linarith only[B,C,F0,a6,b0,b6,bad62,c0,c1,f6,g4,g7,p,plusaug101]
         ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
        ·linarith only[B,E,F0,a1,a6,b0,b6,bad62,c1,c2,d3,g4,g7,p]
       ·rcases q5 with q5|q5
        ·linarith only[F0,I,M,V,Xh,a6,b6,bad62,d3,f4,g4,n,p,q5,t]
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[C,F0,I,M,V,Xh,b5,bad62,d3,e4,f4,n,p,plusintD2,q5,t]
         ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,g4,n,p,plusintD2,t]
     ·rcases c7 with c7|c7
      ·rcases g4 with g4|g4
       ·rcases c1 with c1|c1
        ·linarith only[B,E,F0,L,V,Xh,b0,b6,bad62,c0,c1,g4,n,p,t]
        ·linarith only[B,E,F0,L,V,Xh,b0,b6,bad62,c0,c1,d4,g4,n,p,t]
       ·rcases f4 with f4|f4
        ·linarith only[E,F,F0,G,I,L,M,Xh,a5,b0,b6,bad62,c2,c7,d3,f4,g4,plusha66a,t]
        ·rcases j6 with j6|j6
         ·rcases plusintD2 with plusintD2|plusintD2
          ·linarith only[B,C,F0,I,L,V,Xh,a5,b5,bad62,c4,c7,d3,f6,g4,j6,n,p,plusintD2]
          ·linarith only[B,E,F,F0,I,L,V,Xh,a5,bad62,c7,d3,g4,n,p,plusintD2,t]
         ·linarith only[E,F,F0,I,L,M,V,Xh,a5,b6,bad62,c7,d3,f4,g4,j6,n,p,t]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·rcases g4 with g4|g4
        ·rcases c1 with c1|c1
         ·linarith only[B,E,F0,L,V,Xh,b0,b6,bad62,c0,c1,g4,n,p,t]
         ·linarith only[B,E,F0,L,V,Xh,a1,a5,b0,b6,bad62,c1,c2,c7,g4,n,p,t]
        ·rcases f4 with f4|f4
         ·rcases e1 with e1|e1
          ·linarith only[E,F0,G,I,L,M,Xh,b0,b6,bad62,c2,d3,e1,f4,plusha66a]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[Xh,a1,a5,c2,c7,e1,p,plusaug2,plusintD2,x]
           ·linarith only[E,F0,I,L,M,V,Xh,a1,a5,bad62,c2,c7,d3,f4,n,p,plusintD2,t]
         ·rcases q5 with q5|q5
          ·linarith only[F0,I,L,M,Xh,a1,a5,b0,bad62,c2,c7,d3,d4,f4,g4,plusha66a,q5]
          ·rcases a8 with a8|a8
           ·rcases plusintD2 with plusintD2|plusintD2
            ·linarith only[F0,I,M,Xh,a5,a6,a8,b5,bad62,c2,c7,f4,g7,p,plusha66a,plusintD2,q5]
            ·rcases k8 with k8|k8
             ·linarith only[B,E,F0,L,V,Xh,a1,a5,a8,b0,bad62,c2,c7,g4,k8,n,p,plusaug2,t,x]
             ·linarith only[E,F0,I,L,M,V,Xh,a8,bad62,d3,f4,k8,n,p,plusintD2,t]
           ·linarith only[B,E,F0,I,L,V,Xh,a1,a5,a8,b5,bad62,c2,c7,d3,n,p,t]
       ·linarith only[B,F0,G,I,Xh,a5,a6,b6,bad62,c2,c7,d3,g7,plusaug2]
       ·linarith only[B,F0,I,L,V,Xh,a1,a5,b6,bad62,c2,c7,d3,n,p,plusaug2,t]
   ·rcases f4 with f4|f4
    ·rcases e1 with e1|e1
     ·linarith only[C,E,F0,G,I,M,b0,b6,bad62,c2,d3,e1,e4,f4,plusha66a]
     ·rcases n with n|n
      ·rcases b2 with b2|b2
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[Xh,e1]
         ·linarith only[B,C,E,F0,J,S,Xh,a6,b0,b6,bad62,d3,e1,f6,n,p]
         ·rcases c7 with c7|c7
          ·linarith only[B,C,E,F,F0,J,S,Xh,a5,a6,b0,b6,bad62,c7,d3,e1,f6,n,p]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[Xh,a1,a5,c2,c7,e1,p,plusaug2,plusintD2,x]
           ·linarith only[E,F0,I,J,L,M,S,Xh,a1,a5,bad62,c2,c7,d3,f4,n,p,plusintD2]
        ·linarith only[B,F0,I,a6,b0,b6,bad62,d3,g7,plusaug2]
        ·linarith only[b2,plusaug2]
       ·linarith only[E,S,b2,n]
      ·rcases q5 with q5|q5
       ·rcases k8 with k8|k8
        ·rcases j6 with j6|j6
         ·rcases c1 with c1|c1
          ·linarith only[B,E,F0,I,V,a1,a6,b0,bad62,c0,c1,c2,c4,f4,g7,j6,k8,n,p,q5]
          ·linarith only[B,E,F0,I,V,a1,a3,b0,bad62,c0,c1,c2,c4,d3,g7,j6,k8,n,p,plush1,q5]
         ·rcases c7 with c7|c7
          ·rcases plusaug101 with plusaug101|plusaug101
           ·linarith only[B,F,F0,a5,a6,b0,b6,bad62,c7,d3,d5,f6,g7,j6,k8,plusaug101,t]
           ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
          ·linarith only[B,F,F0,a1,a5,a6,b0,b6,bad62,c2,c7,d3,g7,j6,k8,p,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[Xh,e1]
         ·rcases c1 with c1|c1<;>linarith only[E,F0,M,V,Xh,a1,a6,b0,b6,bad62,c1,c2,d3,e1,f4,n,p,t]
         ·linarith only[E,F0,I,M,V,Xh,a6,b0,b6,bad62,d3,d4,e1,f4,k8,n,q5,t]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[Xh,e1]
        ·linarith only[C,E,F0,I,M,V,Xh,bad62,c2,d3,e1,f4,f6,n,p,q,q5,t]
        ·rcases c7 with c7|c7
         ·linarith only[C,E,F,F0,I,M,V,Xh,a5,bad62,c2,c7,d3,e1,f4,f6,n,p,q,q5,t]
         ·rcases j6 with j6|j6
          ·linarith only[E,F0,I,M,V,Xh,a1,a5,b5,bad62,c2,c4,c7,d3,f4,g0,j6,n,p,q5,t]
          ·linarith only[F,F0,I,L,M,V,Xh,a1,a5,bad62,c2,c7,d3,d4,f4,j6,n,p,plusha66a,q5,t]
    ·rcases g4 with g4|g4
     ·rcases c1 with c1|c1
      ·rcases plusaug101 with plusaug101|plusaug101
       ·linarith only[B,C,F0,a6,b0,b6,bad62,c0,c1,f6,g4,g7,p,plusaug101]
       ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
      ·linarith only[B,E,F0,a1,a6,b0,b6,bad62,c1,c2,d3,g4,g7,p]
     ·rcases n with n|n
      ·rcases Xh with Xh|Xh|Xh
       ·rcases q5 with q5|q5
        ·linarith only[C,E,F0,I,J,M,S,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5]
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[E,F0,I,J,M,S,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5]
         ·linarith only[C,E,F0,I,J,M,S,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2]
       ·linarith only[C,E,F0,I,J,M,S,Xh,b6,bad62,d3,e4,f4,f6,g4,n,p]
       ·rcases c7 with c7|c7
        ·linarith only[C,E,F,F0,I,J,M,S,Xh,a5,b6,bad62,c7,d3,e4,f4,f6,g4,n,p]
        ·rcases k8 with k8|k8
         ·linarith only[B,E,F0,I,J,L,S,Xh,a1,a5,bad62,c2,c7,d3,g4,k8,n,p]
         ·rcases q5 with q5|q5
          ·linarith only[E,F0,G,I,L,M,Xh,a5,bad62,c2,c7,d3,f4,g4,k8,p,plusha66a,q5]
          ·rcases a8 with a8|a8
           ·rcases plusintD2 with plusintD2|plusintD2
            ·linarith only[F0,I,M,Xh,a5,a6,a8,b5,bad62,c2,c7,f4,g7,p,plusha66a,plusintD2,q5]
            ·linarith only[E,F0,I,J,L,M,S,Xh,a8,bad62,d3,f4,k8,n,p,plusintD2]
           ·linarith only[E,F0,I,J,M,S,Xh,a1,a5,a8,b5,bad62,c2,c7,d3,f4,k8,n,p]
      ·rcases c7 with c7|c7
       ·rcases k8 with k8|k8
        ·rcases Xh with Xh|Xh|Xh<;>linarith only[B,F,F0,I,J,L,Xh,a5,b6,bad62,c7,d3,g4,k8,p,t]
        ·rcases Xh with Xh|Xh|Xh
         ·rcases q5 with q5|q5
          ·linarith only[C,F0,I,M,V,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[F0,I,M,V,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2,t]
         ·rcases q5 with q5|q5
          ·linarith only[F0,I,M,V,Xh,a6,b6,bad62,d3,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[C,F0,I,M,V,Xh,b5,bad62,d3,e4,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,g4,n,p,plusintD2,t]
         ·rcases j6 with j6|j6
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[B,C,F0,I,L,V,Xh,a5,b5,bad62,c4,c7,d3,f6,j6,k8,n,p,plusintD2]
           ·linarith only[B,E,F,F0,I,L,V,Xh,a5,bad62,c7,d3,k8,n,p,plusintD2,t]
          ·linarith only[E,F,F0,I,L,M,V,Xh,a5,b6,bad62,c7,d3,f4,j6,k8,n,p,t]
       ·rcases k8 with k8|k8
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,F0,I,J,L,Xh,a1,a5,b6,bad62,c2,c7,d3,g4,k8,p,t]
         ·linarith only[B,F0,I,J,L,Xh,a1,a5,b6,bad62,c2,c7,d3,g4,k8,p,t]
         ·linarith only[B,E,F0,I,L,V,Xh,a1,a5,bad62,c2,c7,d3,g4,k8,n,p,t]
        ·rcases Xh with Xh|Xh|Xh
         ·rcases q5 with q5|q5
          ·linarith only[C,F0,I,M,V,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[F0,I,M,V,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2,t]
         ·rcases q5 with q5|q5
          ·linarith only[F0,I,M,V,Xh,a6,b6,bad62,d3,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[C,F0,I,M,V,Xh,b5,bad62,d3,e4,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,g4,n,p,plusintD2,t]
         ·rcases q5 with q5|q5
          ·linarith only[E,F0,G,I,L,M,Xh,a5,bad62,c2,c7,d3,f4,g4,k8,p,plusha66a,q5]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[F0,I,L,M,Xh,a1,a5,b5,bad62,c2,c7,d3,d4,f4,p,plusha66a,plusintD2,q5]
           ·rcases a8 with a8|a8
            ·linarith only[E,F0,I,L,M,V,Xh,a8,bad62,d3,f4,k8,n,p,plusintD2,t]
            ·linarith only[E,F0,I,M,V,Xh,a1,a5,a8,b5,bad62,c2,c7,d3,f4,k8,n,p,t]
  ·rcases d4 with d4|d4
   ·rcases n with n|n
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·rcases Xh with Xh|Xh|Xh
      ·rcases g4 with g4|g4
       ·linarith only[B,C,E,F0,J,S,Xh,b0,b6,bad62,d3,e4,f6,g4,n,p]
       ·rcases f4 with f4|f4
        ·linarith only[C,E,F0,G,I,M,Xh,b0,b6,bad62,c2,d3,e4,f4,plusha66a]
        ·rcases q5 with q5|q5
         ·linarith only[C,E,F0,I,J,M,S,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5]
         ·rcases plusintD2 with plusintD2|plusintD2
          ·linarith only[E,F0,I,J,M,S,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5]
          ·linarith only[C,E,F0,I,J,M,S,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2]
      ·linarith only[B,C,E,F0,I,J,S,Xh,b0,b6,bad62,d3,e4,f6,n,p]
      ·rcases c7 with c7|c7
       ·linarith only[B,C,E,F,F0,I,J,S,Xh,a5,b0,b6,bad62,c7,d3,e4,f6,n,p]
       ·rcases q5 with q5|q5
        ·rcases plusintD2 with plusintD2|plusintD2
         ·rcases k8 with k8|k8
          ·linarith only[B,C,E,F0,J,L,S,Xh,a5,b0,bad62,c0,c7,d4,f6,k8,n,p,plusaug2,plusintD2,x]
          ·rcases f4 with f4|f4
           ·rcases e1 with e1|e1
            ·linarith only[E,F0,G,I,L,M,Xh,b0,b6,bad62,c2,d3,e1,f4,plusha66a]
            ·linarith only[B,F0,J,L,S,Xh,a5,b0,bad62,c0,c7,d4,e1,k8,n,p,plusaug2,plusintD2,q5,x]
           ·linarith only[C,E,F0,G,I,J,M,S,Xh,a5,bad62,c2,c7,d3,e4,f4,k8,n,p,plusha66a,q5]
         ·linarith only[B,C,E,F0,J,L,S,Xh,a5,b0,bad62,c0,c7,d3,d4,f6,n,p,plusintD2,q5]
        ·rcases f4 with f4|f4
         ·rcases a8 with a8|a8
          ·rcases plusintD2 with plusintD2|plusintD2
           ·rcases e1 with e1|e1
            ·linarith only[E,F0,G,I,L,M,Xh,b0,b6,bad62,c2,d3,e1,f4,plusha66a]
            ·linarith only[B,F0,I,J,L,S,Xh,a5,bad62,c0,c7,d4,e1,n,p,plusaug2,plusintD2,x]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[B,E,F0,J,L,M,S,Xh,a1,a5,b0,bad62,c2,c7,d3,f4,n,p,plusadv12,plusaug2,plusintD2]
            ·linarith only[E,F0,I,J,M,S,Xh,a1,a5,a6,b0,bad62,c2,c7,d3,f4,n,p,plusadv12,plusintD2]
            ·linarith only[B,E,F0,J,S,Xh,a1,a5,a8,b0,bad62,c2,c7,d3,n,p,plusadv12,plusaug2,plusintD2]
            ·linarith only[B,C,E,F0,J,M,S,Xh,a5,a8,bad62,c2,c7,d3,f4,g0,n,p,plusadv12,plusintD2,x]
          ·linarith only[B,E,F0,I,J,S,Xh,a5,a8,b5,bad62,c0,c2,c7,d3,d4,g0,n,p]
         ·rcases plusintD2 with plusintD2|plusintD2
          ·linarith only[F0,I,J,L,M,S,Xh,a5,b5,bad62,c2,c7,d3,d4,f4,n,p,plusha66a,plusintD2,q5]
          ·rcases a8 with a8|a8
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[B,E,F0,I,J,L,M,S,Xh,a1,a5,bad62,c2,c7,d3,f4,n,p,plusadv12,plusaug2,plusintD2,q5]
            ·linarith only[B,E,F0,I,J,L,S,Xh,a1,a5,bad62,c2,c7,d3,n,p,plusadv12,plusintD2]
            ·linarith only[B,E,F0,I,J,M,S,Xh,a1,a5,a8,b0,bad62,c2,c7,d3,f4,n,p,plusadv12,plusaug2,q5]
            ·linarith only[B,C,E,F0,J,L,S,Xh,a8,bad62,n,p,plusadv12,plusintD2,x]
           ·linarith only[B,E,F0,I,J,S,Xh,a5,a8,b5,bad62,c0,c2,c7,d3,d4,g0,n,p]
     ·linarith only[B,F0,I,a6,b0,b6,bad62,d3,g7,plusaug2]
     ·rcases b2 with b2|b2
      ·linarith only[b2,plusaug2]
      ·linarith only[S,b2,n,plusaug2]
    ·rcases Xh with Xh|Xh|Xh
     ·rcases a8 with a8|a8
      ·rcases q5 with q5|q5
       ·rcases f4 with f4|f4
        ·linarith only[C,E,F0,G,I,M,Xh,b0,b6,bad62,c2,d3,e4,f4,plusha66a]
        ·rcases g4 with g4|g4
         ·linarith only[B,C,F0,M,V,Xh,b0,b6,bad62,d3,f4,f6,g4,n,p,t]
         ·linarith only[C,F0,I,M,V,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5,t]
       ·rcases f4 with f4|f4
        ·linarith only[C,E,F0,G,I,M,Xh,b0,b6,bad62,c2,d3,e4,f4,plusha66a]
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[C,F0,I,M,a6,a8,b5,bad62,e4,f4,g7,p,plusintD2,q5]
         ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2,t]
      ·linarith only[B,F0,I,V,Xh,a8,b5,b6,bad62,d3,n,p,t]
     ·rcases f4 with f4|f4
      ·rcases e1 with e1|e1
       ·linarith only[C,E,F0,G,I,M,b0,b6,bad62,c2,d3,e1,e4,f4,plusha66a]
       ·rcases c1 with c1|c1
        ·linarith only[B,C,E,F0,Xh,a1,a6,b0,bad62,c0,c1,c2,d3,e1,f4,g7,p,t]
        ·linarith only[B,C,E,F0,Xh,a1,a6,b0,bad62,c0,c1,c2,d3,d4,e1,g7,p,t]
      ·rcases g4 with g4|g4
       ·rcases c1 with c1|c1
        ·rcases plusaug101 with plusaug101|plusaug101
         ·linarith only[B,C,F0,a6,b0,b6,bad62,c0,c1,f6,g4,g7,p,plusaug101]
         ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
        ·linarith only[B,C,E,F0,V,a1,b0,b6,bad62,c0,c1,c2,d3,d4,g4,g7,n,p,t]
       ·rcases q5 with q5|q5
        ·linarith only[F0,I,M,V,Xh,a6,b6,bad62,d3,f4,g4,n,p,q5,t]
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[C,F0,I,M,V,Xh,b5,bad62,d3,e4,f4,n,p,plusintD2,q5,t]
         ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,g4,n,p,plusintD2,t]
     ·rcases c7 with c7|c7
      ·rcases g4 with g4|g4
       ·rcases c1 with c1|c1
        ·linarith only[B,E,F0,L,V,Xh,b0,b6,bad62,c0,c1,g4,n,p,t]
        ·linarith only[B,E,F0,L,V,Xh,b0,b6,bad62,c0,c1,d4,g4,n,p,t]
       ·rcases f4 with f4|f4
        ·linarith only[E,F,F0,G,I,L,M,Xh,a5,b0,b6,bad62,c2,c7,d3,f4,g4,plusha66a,t]
        ·rcases j6 with j6|j6
         ·rcases plusintD2 with plusintD2|plusintD2
          ·linarith only[B,C,F0,I,L,V,Xh,a5,b5,bad62,c4,c7,d3,f6,g4,j6,n,p,plusintD2]
          ·linarith only[B,E,F,F0,I,L,V,Xh,a5,bad62,c7,d3,g4,n,p,plusintD2,t]
         ·linarith only[E,F,F0,I,L,M,V,Xh,a5,b6,bad62,c7,d3,f4,g4,j6,n,p,t]
      ·rcases q5 with q5|q5
       ·rcases k8 with k8|k8
        ·rcases c1 with c1|c1<;>linarith only[B,E,F0,L,V,Xh,a5,a6,b0,b6,bad62,c0,c1,c7,d4,k8,n,p,t]
        ·rcases f4 with f4|f4
         ·rcases e1 with e1|e1
          ·linarith only[E,F0,G,I,L,M,Xh,b0,b6,bad62,c2,d3,e1,f4,plusha66a]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[B,E,F0,L,V,Xh,a5,b0,bad62,c0,c7,d4,e1,k8,n,p,plusaug2,q5,t,x]
           ·linarith only[B,F0,G,I,L,Xh,a5,b0,bad62,c0,c2,c7,d4,e1,g7,k8,plusaug2,q5]
           ·linarith only[B,F0,L,V,Xh,a5,b0,b6,bad62,c0,c7,d3,d4,k8,n,p,plusaug2,q5,t]
         ·linarith only[C,E,F0,G,I,M,V,Xh,a5,bad62,c2,c7,d3,e4,f4,k8,n,p,plusha66a,q5,t]
       ·rcases f4 with f4|f4
        ·rcases e1 with e1|e1
         ·linarith only[E,F0,G,I,L,M,Xh,b0,b6,bad62,c2,d3,e1,f4,plusha66a]
         ·rcases a8 with a8|a8
          ·rcases plusintD2 with plusintD2|plusintD2
           ·rcases b2 with b2|b2
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[B,L,Xh,a5,b2,c0,c7,d4,e1,p,plusaug2,plusintD2,x]
             ·linarith only[B,F0,G,I,Xh,a5,a6,b2,bad62,c0,c2,c7,d4,e1,g7,plusaug2,plusintD2]
             ·linarith only[b2,plusaug2]
            ·rcases c8 with c8|c8
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[B,L,Xh,a5,b2,c0,c7,c8,d4,e1,p,plusaug2,plusintD2,x]
              ·linarith only[B,F0,G,I,Xh,a5,a6,b2,bad62,c0,c2,c7,c8,d4,e1,g7,plusaug2,plusintD2]
              ·linarith only[b2,c8,plusaug2]
             ·linarith only[B,F0,L,V,Xh,a8,b0,b6,bad62,c8,n,p,t]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,E,F0,L,M,V,Xh,a1,a5,b0,bad62,c2,c7,d3,f4,n,p,plusadv12,plusaug2,plusintD2,t]
             ·linarith only[E,F0,I,M,V,Xh,a1,a5,a6,b0,bad62,c2,c7,e1,f4,n,p,plusadv12,plusintD2,t]
             ·linarith only[B,E,F0,V,Xh,a1,a5,a8,b0,bad62,c2,c7,d3,n,p,plusadv12,plusaug2,plusintD2,t]
             ·linarith only[B,C,E,F0,M,V,Xh,a5,a8,bad62,c2,c7,d3,f4,g0,n,p,plusadv12,plusintD2,t,x]
            ·linarith only[B,F0,G,I,Xh,a5,a6,bad62,c2,c7,d3,g7,plusaug2,plusintD2]
            ·linarith only[B,F0,L,V,Xh,a8,b0,bad62,n,p,plusaug2,plusintD2,t]
          ·linarith only[B,F0,I,L,V,Xh,a5,a8,b5,bad62,c0,c2,c7,d3,d4,g0,n,p,t]
        ·rcases j6 with j6|j6
         ·rcases W with W|W
          ·linarith only[B,F0,I,L,V,W,Xh,a5,b5,bad62,c0,c4,c7,d3,d4,j6,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[B,F0,I,L,M,V,Xh,a5,b5,bad62,c4,c7,d3,d4,f4,j6,n,p,plusintD2,q5]
           ·rcases c8 with c8|c8
            ·rcases k8 with k8|k8
             ·linarith only[B,F0,I,L,V,W,Xh,a1,a5,b0,bad62,c0,c2,c7,c8,d3,d4,k8,n,p,q5,x]
             ·linarith only[E,F0,I,L,M,V,Xh,b5,bad62,c4,d3,f4,j6,k8,n,p,plusintD2,t]
            ·linarith only[B,F0,I,J,L,Xh,a5,bad62,c0,c7,c8,d3,d4,p,plusintD2,t]
         ·linarith only[B,F,F0,I,L,M,V,Xh,a5,bad62,c2,c7,d3,d4,f4,j6,n,p,plusha66a,q5,t]
   ·rcases f4 with f4|f4
    ·rcases e1 with e1|e1
     ·linarith only[C,E,F0,G,I,M,b0,b6,bad62,c2,d3,e1,e4,f4,plusha66a]
     ·rcases n with n|n
      ·rcases b2 with b2|b2
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[Xh,e1]
         ·linarith only[B,C,E,F0,J,S,Xh,a6,b0,b6,bad62,d3,e1,f6,n,p]
         ·rcases c7 with c7|c7
          ·linarith only[B,C,E,F,F0,J,S,Xh,a5,a6,b0,b6,bad62,c7,d3,e1,f6,n,p]
          ·rcases u8 with u8|u8
           ·rcases k8 with k8|k8
            ·rcases W with W|W
             ·linarith only[B,F0,J,W,Xh,a5,b0,b2,b6,bad62,c4,c7,d3,d4,g7,k8,p,u8]
             ·linarith only[B,F0,J,L,S,W,Xh,a1,a5,b0,b2,bad62,c2,c4,c7,d3,d4,k8,n,u8,x]
            ·linarith only[C,E,F0,I,J,M,Xh,a1,b5,bad62,c2,c4,d3,d4,f4,g7,k8,p,q,u8]
           ·rcases plusaug101 with plusaug101|plusaug101
            ·linarith only[E,F,S,Xh,a1,a5,b0,c2,c7,d4,d5,e1,n,plusaug101,plusaug2,u8,x]
            ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
        ·linarith only[B,F0,I,a6,b0,b6,bad62,d3,g7,plusaug2]
        ·linarith only[b2,plusaug2]
       ·linarith only[E,S,b2,n]
      ·rcases q5 with q5|q5
       ·rcases g4 with g4|g4
        ·rcases plusaug101 with plusaug101|plusaug101
         ·rcases c1 with c1|c1
          ·linarith only[B,E,F0,a6,b0,b6,bad62,c0,c1,c2,f4,g0,g4,p,plusaug101,q]
          ·rcases j6 with j6|j6
           ·rcases Xh with Xh|Xh|Xh
            ·linarith only[Xh,e1]
            ·linarith only[B,E,F0,G,Xh,b0,b6,bad62,c1,c2,d5,f6,g0,g4,plusaug101,q,t]
            ·rcases a8 with a8|a8
             ·linarith only[B,E,F0,V,Xh,a8,b0,bad62,c1,c2,c4,g4,g7,j6,n,p,plusaug101,q,q5]
             ·rcases W with W|W
              ·rcases b2 with b2|b2
               ·linarith only[B,F0,V,W,Xh,a8,b0,b2,b6,bad62,c4,d3,d5,f6,g4,g7,j6,n]
               ·linarith only[B,C,F0,I,L,W,Xh,a1,a3,b0,b2,bad62,c0,c1,c2,c4,d3,j6,p,plush1,q5]
              ·rcases b2 with b2|b2
               ·linarith only[B,F0,I,V,W,Xh,a1,a8,b0,b2,bad62,c1,c2,c4,d3,g4,g7,j6,n,q5,x]
               ·rcases y9 with y9|y9
                ·linarith only[B,C,F0,W,Xh,a1,a6,b0,b1,b2,bad62,c1,c2,c4,j6,p,plusaug101,q,q5,y9]
                ·rcases j5 with j5|j5
                 ·linarith only[B,C,F0,I,L,S,W,Xh,a3,b0,b2,bad62,c0,c4,d3,j5,j6,plush1,q5,x,y9]
                 ·rcases c7 with c7|c7
                  ·linarith only[B,C,F0,I,V,W,Xh,a5,bad62,c1,c2,c7,d3,d5,g4,j5,j6,p,q,t,x,y9]
                  ·linarith only[B,F0,I,L,V,W,Xh,a1,a3,a5,bad62,c0,c2,c4,c7,d3,d4,j5,p,plush1,plusha66a,q5,t,x]
           ·rcases c7 with c7|c7
            ·linarith only[B,F,F0,a5,a6,b0,b6,bad62,c7,d3,d5,f6,g4,g7,j6,plusaug101,t]
            ·linarith only[B,F,F0,a5,a6,b0,b6,bad62,c7,d3,d4,g4,g7,j6,plusaug101,t]
         ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[Xh,e1]
         ·linarith only[Xh,e1,g4,t]
         ·rcases c7 with c7|c7
          ·linarith only[F,Xh,a5,c7,e1,g4,t]
          ·rcases k8 with k8|k8
           ·linarith only[B,F0,I,L,V,Xh,a5,b0,bad62,c2,c7,d4,g4,k8,n,p,plusha66a,q5,t]
           ·linarith only[Xh,a5,c7,d4,e1,k8,q5]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[Xh,e1]
        ·linarith only[C,E,F0,I,M,V,Xh,bad62,c2,d3,e1,f4,f6,n,p,q,q5,t]
        ·rcases c7 with c7|c7
         ·linarith only[C,E,F,F0,I,M,V,Xh,a5,bad62,c2,c7,d3,e1,f4,f6,n,p,q,q5,t]
         ·rcases plusintD2 with plusintD2|plusintD2
          ·linarith only[B,F0,I,L,M,Xh,a5,b5,bad62,c2,c7,d3,d4,f4,p,plusha66a,plusintD2,q5]
          ·rcases j6 with j6|j6
           ·rcases k8 with k8|k8
            ·rcases c1 with c1|c1
             ·linarith only[B,F0,L,V,Xh,a5,a6,b0,bad62,c0,c1,c2,c4,c7,d4,g0,j6,k8,n,p,t]
             ·rcases a8 with a8|a8
              ·linarith only[B,C,E,F0,L,V,Xh,a1,a8,b0,bad62,c1,c2,c4,g0,j6,k8,n,p,q5]
              ·rcases W with W|W
               ·rcases k7 with k7|k7
                ·rcases g4 with g4|g4
                 ·linarith only[B,F0,I,J,L,W,Xh,a5,bad62,c2,c4,c7,d4,g4,j6,k7,p,plusha66a,q5]
                 ·linarith only[B,F0,I,L,V,W,Xh,b5,bad62,c4,d3,g4,j6,k7,n,p]
                ·linarith only[B,F0,I,J,L,W,Xh,a5,b0,bad62,c7,d3,d4,k7,p,t]
               ·rcases b2 with b2|b2
                ·linarith only[B,F0,L,V,W,Xh,a1,a5,a8,b0,b2,bad62,c2,c7,d3,d4,g0,k8,n,t,x]
                ·rcases c8 with c8|c8
                 ·linarith only[B,F0,I,L,V,W,Xh,a1,a5,a8,b0,b2,bad62,c2,c7,c8,d3,d4,k8,n,x]
                 ·rcases k7 with k7|k7
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[B,F0,V,Xh,a1,a8,b0,b1,bad62,c1,c2,c4,c8,d3,j6,k8,n,p,plusadv12,q,t]
                   ·linarith only[B,F0,I,J,Xh,a1,a8,b5,bad62,c1,c2,c4,c8,j6,k8,p,plusadv12,plusintD2,t]
                   ·linarith only[B,F0,I,Xh,a1,a5,b1,b2,bad62,c1,c2,c4,c7,c8,j6,k7,p,plusadv12,plusha66a,q5]
                   ·rcases y9 with y9|y9
                    ·linarith only[B,C,F0,Xh,a1,a6,b2,b5,bad62,c1,c2,c4,c8,j6,k7,p,plusadv12,plusha66a,q,y9]
                    ·linarith only[B,C,F0,I,L,Xh,a5,a6,b5,bad62,c2,c7,d4,k7,p,plusha66a,q5,x,y9]
                  ·rcases u8 with u8|u8
                   ·rcases g4 with g4|g4
                    ·rcases j5 with j5|j5
                     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                      ·linarith only[B,F0,V,W,Xh,a1,a8,b0,b1,bad62,c1,c2,c4,c8,d3,g4,n,p,plusadv12,q,u8]
                      ·linarith only[B,F0,I,V,W,Xh,a1,a8,b5,bad62,c1,c2,c4,c8,g4,k7,n,plusadv12,q,u8,x]
                      ·linarith only[B,F0,G,I,S,W,Xh,a1,a5,b0,b2,bad62,c1,c2,c4,c7,d3,g4,j5,p,plusadv12,u8]
                      ·linarith only[B,C,F0,S,W,Xh,a6,b2,bad62,c1,c2,c4,d3,g0,g4,j5,p,plusadv12,q,u8,x]
                     ·linarith only[B,F0,I,L,V,W,Xh,a1,a3,a5,bad62,c0,c2,c4,c7,d3,d4,g0,j5,p,plush1,t,u8,x]
                    ·linarith only[B,F0,I,L,Xh,a6,bad62,c4,c8,d3,g4,p,u8]
                   ·linarith only[B,F,F0,I,J,L,Xh,a5,b0,bad62,c7,c8,d3,d4,k7,p,t,u8]
            ·linarith only[E,F0,I,M,V,Xh,b5,bad62,c2,c4,d3,d4,f4,g0,j6,k8,n,p,q,t]
           ·linarith only[B,F,F0,I,L,M,V,Xh,a5,b0,bad62,c7,d3,d4,f4,j6,n,plusintD2,q5,t]
    ·rcases g4 with g4|g4
     ·rcases n with n|n
      ·rcases u8 with u8|u8
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[B,C,E,F0,J,M,S,Xh,b0,b6,bad62,d3,f4,f6,g4,n,p]
        ·linarith only[B,C,E,F0,J,M,S,Xh,b0,b6,bad62,d3,f4,f6,g4,n,p]
        ·rcases c1 with c1|c1
         ·linarith only[B,C,E,F0,I,J,L,Xh,b0,bad62,c0,c1,c4,f6,g4,p,u8]
         ·rcases a8 with a8|a8
          ·rcases W with W|W
           ·linarith only[B,F0,J,L,W,Xh,a8,b0,b6,bad62,c4,d3,g4,g7,p,u8]
           ·linarith only[B,C,F0,J,L,W,Xh,a1,a8,b0,b6,bad62,c1,c2,c4,d3,g4,p,u8,x]
          ·rcases b2 with b2|b2
           ·rcases W with W|W
            ·linarith only[B,F0,J,W,Xh,a8,b0,b2,b6,bad62,c4,d3,g4,g7,p,u8]
            ·linarith only[B,F0,J,W,Xh,a1,a8,b0,b2,b6,bad62,c1,c2,c4,d3,g4,g7,p,u8,x]
           ·linarith only[E,S,b2,n]
       ·rcases plusaug101 with plusaug101|plusaug101
        ·rcases c7 with c7|c7
         ·linarith only[B,E,F,F0,S,a5,a6,b0,b6,bad62,c7,d5,f6,g4,g7,n,plusaug101,u8]
         ·linarith only[B,E,F,F0,S,a1,a5,a6,b0,b6,bad62,c2,c7,d4,d5,g4,g7,n,plusaug101,u8]
        ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
      ·rcases plusaug101 with plusaug101|plusaug101
       ·rcases c1 with c1|c1
        ·linarith only[B,C,F0,a6,b0,b6,bad62,c0,c1,f6,g4,g7,p,plusaug101]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,C,F0,G,M,Xh,b0,b6,bad62,c1,c2,d5,f4,f6,g4,plusaug101,q]
         ·linarith only[B,E,F0,G,Xh,b0,b6,bad62,c1,c2,d5,f6,g0,g4,plusaug101,q,t]
         ·rcases c7 with c7|c7
          ·linarith only[B,E,F,F0,G,Xh,a5,b0,b6,bad62,c1,c2,c7,d5,f6,g0,g4,plusaug101,q,t]
          ·rcases j6 with j6|j6
           ·rcases a8 with a8|a8
            ·linarith only[B,E,F0,V,Xh,a8,b0,bad62,c1,c2,c4,g0,g4,g7,j6,n,p,plusaug101,q]
            ·rcases plusintD2 with plusintD2|plusintD2
             ·linarith only[B,F0,I,Xh,a5,a8,b0,bad62,c2,c7,g0,g7,p,plusha66a,plusintD2]
             ·rcases W with W|W
              ·rcases b2 with b2|b2
               ·linarith only[B,F0,I,V,W,Xh,a5,a8,b2,bad62,c4,c7,d3,d4,g4,g7,j6,n,plusintD2]
               ·rcases j5 with j5|j5
                ·linarith only[B,C,F0,G,S,W,Xh,a1,b0,b2,bad62,c1,c2,c4,d3,g4,j5,j6,plusaug101,q]
                ·linarith only[B,F0,I,L,V,W,Xh,a3,a5,b0,bad62,c0,c4,c7,d3,d4,j5,p,plush1,plusintD2,t]
              ·rcases q5 with q5|q5
               ·rcases c8 with c8|c8
                ·linarith only[B,F0,I,L,V,W,Xh,a1,a5,b0,bad62,c2,c7,c8,d3,d4,n,p,plusintD2,q5,x]
                ·rcases j5 with j5|j5
                 ·rcases b2 with b2|b2
                  ·linarith only[b2,c8,t]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[Xh,a1,b0,b1,c1,c2,c4,c8,g4,j6,plusadv12,plusaug101,q]
                   ·linarith only[B,F0,I,J,Xh,a1,a8,bad62,c1,c2,c4,c8,f6,g4,j6,plusadv12,plusintD2,q5,t]
                   ·linarith only[B,F0,S,W,Xh,a1,a3,b0,b2,bad62,c0,c1,c2,c4,d3,j5,j6,plusadv12,plusaug101,plush1,plusintD2,q,q5]
                   ·linarith only[B,C,F0,S,W,Xh,a3,a5,b2,bad62,c0,c1,c2,c4,c7,d3,g0,j5,plusadv12,plusaug101,plush1,plusintD2,q5,x]
                 ·linarith only[B,F0,I,L,V,W,Xh,a1,a3,a5,bad62,c0,c2,c4,c7,d3,d4,j5,p,plush1,plusha66a,q5,t,x]
               ·rcases c8 with c8|c8
                ·linarith only[B,F0,I,L,V,W,Xh,a1,a5,bad62,c2,c7,c8,d3,d4,g4,n,p,q5,x]
                ·rcases j5 with j5|j5
                 ·rcases y9 with y9|y9
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[a1,b0,b1,c1,c2,c8,g4,plusadv12,plusaug101,q5,t]
                   ·linarith only[a1,b1,c1,c2,c8,g4,plusadv12,q5,t,x]
                   ·rcases u8 with u8|u8
                    ·linarith only[Xh,a1,b0,b1,c1,c2,c4,c8,g4,plusaug101,q,u8,y9]
                    ·rcases k7 with k7|k7
                     ·linarith only[B,F0,I,Xh,a1,a5,b1,bad62,c1,c2,c4,c7,c8,g4,j6,k7,p,plusadv12,plusha66a,q5]
                     ·linarith only[B,F,F0,G,L,Xh,a5,b0,bad62,c2,c7,c8,d3,d4,g4,k7,plusaug101,t,u8]
                   ·linarith only[B,C,F0,L,Xh,a1,a6,bad62,c1,c2,c8,g4,p,plusadv12,plusaug101,q5,t,y9]
                  ·rcases b2 with b2|b2
                   ·linarith only[b2,c8,t]
                   ·rcases k7 with k7|k7
                    ·linarith only[B,C,F0,I,S,Xh,a5,b2,b5,bad62,c2,c7,d4,j5,k7,p,plusha66a,q5,x,y9]
                    ·rcases u8 with u8|u8
                     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                      ·linarith only[plusadv12,y9]
                      ·linarith only[b5,plusadv12,x,y9]
                      ·linarith only[B,F0,G,I,S,W,Xh,a1,a5,b0,b2,bad62,c1,c2,c4,c7,d3,g4,j5,p,plusadv12,u8]
                      ·linarith only[B,C,F0,S,W,Xh,a6,b2,bad62,c1,c2,c4,d3,g0,g4,j5,plusadv12,plusaug101,q,u8,x]
                     ·linarith only[B,C,F,F0,G,S,Xh,a5,b0,bad62,c2,c7,d3,d4,g4,j5,k7,t,u8,x,y9]
                 ·linarith only[B,F0,I,L,V,W,Xh,a1,a3,a5,bad62,c0,c2,c4,c7,d3,d4,g0,j5,p,plush1,q5,t,x]
           ·linarith only[B,F,F0,G,Xh,a5,b0,b6,bad62,c2,c7,d3,d4,g4,g7,j6,plusaug101,t]
       ·linarith only[B,F0,a6,b0,b6,bad62,d3,g7,p,plusaug101]
     ·rcases n with n|n
      ·rcases Xh with Xh|Xh|Xh
       ·rcases q5 with q5|q5
        ·linarith only[C,E,F0,I,J,M,S,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5]
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[E,F0,I,J,M,S,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5]
         ·linarith only[C,E,F0,I,J,M,S,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2]
       ·linarith only[C,E,F0,I,J,M,S,Xh,b6,bad62,d3,e4,f4,f6,g4,n,p]
       ·rcases c7 with c7|c7
        ·linarith only[C,E,F,F0,I,J,M,S,Xh,a5,b6,bad62,c7,d3,e4,f4,f6,g4,n,p]
        ·rcases q5 with q5|q5
         ·linarith only[F0,I,J,L,M,S,Xh,a5,b6,bad62,c2,c7,d3,d4,f4,g4,n,p,plusha66a,q5]
         ·rcases W with W|W
          ·linarith only[B,F0,I,J,L,M,S,W,Xh,a5,b5,bad62,c7,d3,d4,f4,n,p,q5]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[F0,I,J,L,M,S,Xh,a5,b5,bad62,c2,c7,d3,d4,f4,n,p,plusha66a,plusintD2,q5]
           ·rcases b2 with b2|b2
            ·rcases k8 with k8|k8
             ·linarith only[B,F0,J,L,S,W,Xh,a1,a5,b0,b2,bad62,c2,c7,d3,d4,g4,k8,n,x]
             ·rcases a8 with a8|a8
              ·linarith only[E,F0,I,J,L,M,S,Xh,a8,bad62,d3,f4,k8,n,p,plusintD2]
              ·linarith only[E,F0,I,J,M,S,Xh,a5,a8,b5,bad62,c2,c7,d3,d4,f4,g0,k8,n,p]
            ·linarith only[E,S,b2,n]
      ·rcases c7 with c7|c7
       ·rcases k8 with k8|k8
        ·rcases Xh with Xh|Xh|Xh<;>linarith only[B,F,F0,I,J,L,Xh,a5,b6,bad62,c7,d3,g4,k8,p,t]
        ·rcases Xh with Xh|Xh|Xh
         ·rcases q5 with q5|q5
          ·linarith only[C,F0,I,M,V,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[F0,I,M,V,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2,t]
         ·rcases q5 with q5|q5
          ·linarith only[F0,I,M,V,Xh,a6,b6,bad62,d3,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[C,F0,I,M,V,Xh,b5,bad62,d3,e4,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,g4,n,p,plusintD2,t]
         ·rcases j6 with j6|j6
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[B,C,F0,I,L,V,Xh,a5,b5,bad62,c4,c7,d3,f6,j6,k8,n,p,plusintD2]
           ·linarith only[B,E,F,F0,I,L,V,Xh,a5,bad62,c7,d3,k8,n,p,plusintD2,t]
          ·linarith only[E,F,F0,I,L,M,V,Xh,a5,b6,bad62,c7,d3,f4,j6,k8,n,p,t]
       ·rcases j5 with j5|j5
        ·rcases Xh with Xh|Xh|Xh
         ·rcases q5 with q5|q5
          ·linarith only[C,F0,I,M,V,Xh,b6,bad62,d3,e4,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[F0,I,M,V,Xh,a6,b5,bad62,d3,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,n,p,plusintD2,t]
         ·rcases q5 with q5|q5
          ·linarith only[F0,I,M,V,Xh,a6,b6,bad62,d3,f4,g4,n,p,q5,t]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[C,F0,I,M,V,Xh,b5,bad62,d3,e4,f4,n,p,plusintD2,q5,t]
           ·linarith only[C,F0,I,M,V,Xh,bad62,d3,e4,f4,f6,g4,n,p,plusintD2,t]
         ·rcases k8 with k8|k8
          ·rcases plusaug101 with plusaug101|plusaug101
           ·rcases a8 with a8|a8
            ·linarith only[B,F0,L,Xh,a5,a6,a8,b0,bad62,c7,d4,g4,k8,p,plusaug101]
            ·rcases j6 with j6|j6
             ·rcases W with W|W
              ·linarith only[B,F0,I,J,L,V,W,Xh,a5,b5,bad62,c4,c7,d3,d4,g4,j6,n,p]
              ·rcases b2 with b2|b2
               ·linarith only[B,F0,L,V,W,Xh,a1,a5,a8,b0,b2,bad62,c2,c7,d3,d4,g0,k8,n,t,x]
               ·rcases c1 with c1|c1
                ·linarith only[B,F0,I,L,V,Xh,a5,a8,b0,bad62,c0,c1,c2,c7,d4,g0,k8,n,p,t]
                ·rcases c8 with c8|c8
                 ·linarith only[B,F0,I,L,V,W,Xh,a1,a5,a8,b0,b2,bad62,c2,c7,c8,d3,d4,k8,n,x]
                 ·rcases k7 with k7|k7
                  ·linarith only[Xh,b2,b5,c1,c2,c4,g4,j6,k7,p,q]
                  ·rcases u8 with u8|u8
                   ·linarith only[B,F0,I,L,Xh,a6,bad62,c4,c8,d3,g4,p,u8]
                   ·linarith only[B,F,F0,I,L,V,Xh,a5,bad62,c7,c8,d3,d4,g4,k7,n,p,t,u8]
             ·linarith only[B,F,F0,I,S,Xh,a5,a8,bad62,c2,c7,d3,d4,j5,j6,plusha66a,t]
           ·linarith only[B,F0,L,Xh,a5,a6,bad62,c7,d3,d4,g4,k8,p,plusaug101]
          ·rcases q5 with q5|q5
           ·linarith only[E,F0,G,I,L,M,Xh,a5,bad62,c2,c7,d3,f4,g4,k8,p,plusha66a,q5]
           ·rcases plusintD2 with plusintD2|plusintD2
            ·linarith only[F0,I,L,M,Xh,a5,b5,bad62,c2,c7,d3,d4,f4,k8,p,plusha66a,plusintD2,q5]
            ·rcases a8 with a8|a8
             ·linarith only[E,F0,I,L,M,V,Xh,a8,bad62,d3,f4,k8,n,p,plusintD2,t]
             ·linarith only[E,F0,I,M,V,Xh,a5,a8,b5,bad62,c2,c7,d3,d4,f4,g0,k8,n,p,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[B,F0,I,M,V,Xh,b6,bad62,d3,f4,g4,g7,j5,p,t]
         ·linarith only[B,F0,I,M,V,Xh,b6,bad62,d3,f4,g4,g7,j5,p,t]
         ·linarith only[B,F0,I,L,V,Xh,a5,b5,bad62,c7,d3,d4,g4,g7,j5,p,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤2*k-3*s+2*a+6*d-2*o-2*(a%2)+13*i-4*b+2*yy+3*H+1*v:=by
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev66:=r66haX r pr det0
 have prev66b:=r66bhaX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree67haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r0 r26 r5;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - prev66;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
