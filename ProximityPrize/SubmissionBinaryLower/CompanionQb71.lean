import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree71qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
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
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (c2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (a6:0≤ -s∨0≤ -1+s)
 (c6:0≤ -1-d∨0≤ d)
 (c7:0≤ -yr∨0≤ -1+yr)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut13:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(2))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparK2:0≤ -k∨0≤ k-2):
 0≤3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 by_contra! bad62
 rcases plusde with plusde|plusde
 ·rcases plusaug30 with plusaug30|plusaug30
  ·rcases c6 with c6|c6
   ·linarith only[G,I,J,K,P,a8,b2,b8,b9,bad62,c6,d6,h,old62,plusaug30,plusde,u,y]
   ·linarith only[G,I,J,K,a3,a8,b0,b8,bad62,c6,d6,h,j,old62,plusaug30,plusde,u,y]
  ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
   ·linarith only[b1,plusaug2,plusaug30]
   ·linarith only[G,I,K,P,a8,b2,b8,bad62,d6,e5,h,j,plusaug2,plusaug29,plusaug30,plusde,t,u]
   ·rcases pluscut13 with pluscut13|pluscut13
    ·linarith only[G,I,K,P,a8,b8,b9,bad62,d5,d6,h,j,plusaug14,plusaug2,plusaug29,plusaug30,pluscut13,plusde,t]
    ·linarith only[G,I,K,P,a8,b9,bad62,d0,d6,e5,h,j,plusaug14,plusaug2,plusaug29,plusaug30,pluscut13,plusde,t]
 ·rcases plusaug30 with plusaug30|plusaug30
  ·rcases a6 with a6|a6
   ·rcases c6 with c6|c6
    ·linarith only[J,P,a8,b9,bad62,c6,old62,plusaug30,plusde,u,y]
    ·linarith only[G,I,J,K,a3,a6,a8,b0,b8,bad62,c6,d6,h,j,old62,plusaug30,u,y]
   ·rcases c6 with c6|c6
    ·linarith only[J,P,a8,b9,bad62,c6,old62,plusaug30,plusde,u,y]
    ·rcases plusparK2 with plusparK2|plusparK2
     ·linarith only[G,I,J,K,a3,a6,a8,b0,bad62,d6,e1,h,old62,plusaug30,plusde,plusparK2,r]
     ·rcases w with w|w
      ·rcases b3 with b3|b3
       ·linarith only[A,D,F,J,V,a8,b0,b3,bad62,d5,h,plusaug30,plusde,plusparK2,w,y]
       ·linarith only[D,V,a5,b0,b3,bad62,c6,d2,d9,e1,plusaug30,plusde,plusparK2,w,y]
      ·rcases b3 with b3|b3
       ·linarith only[A,D,J,b0,b3,bad62,d5,plusaug30,u,w,y]
       ·linarith only[D,J,a5,b0,b3,b9,bad62,d2,d6,d9,e1,plusaug30,plusde,plusparK2,r,u,w,y]
  ·rcases w with w|w
   ·rcases pluscut13 with pluscut13|pluscut13
    ·rcases W with W|W
     ·rcases pluscut7 with pluscut7|pluscut7
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[b1,plusaug2,plusaug30]
       ·rcases a6 with a6|a6
        ·linarith only[G,I,K,P,a6,a8,b2,b8,bad62,d5,d6,h,j,plusaug2,plusaug29,plusaug30,pluscut13,t,u]
        ·rcases b3 with b3|b3
         ·rcases plusintD2 with plusintD2|plusintD2
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug29,plusone62]
           ·linarith only[A,D,J,K,b3,bad62,d5,d6,plusaug30,pluscut7,plusone62,r,u,y]
           ·linarith only[plusaug2,plusaug26,plusintD2,plusone62,u]
           ·linarith only[D,V,W,a3,a6,b2,b3,b8,d5,d6,plusaug26,pluscut13,plusde,plusone62,y]
           ·linarith only[D,V,a3,a6,b3,d5,plusaug2,plusaug26,pluscut13,pluscut7,plusde,plusintD2,plusone62,u,y]
           ·linarith only[b8,d6,plusaug26,plusone62]
           ·linarith only[D,W,a3,a6,b3,d5,plusde,plusone62]
          ·linarith only[A,D,I,K,Q,a3,b3,bad62,d5,e1,h,plusaug29,plusaug30,pluscut13,pluscut7,plusde,plusintD2,t]
         ·rcases plusintD2 with plusintD2|plusintD2
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug29,plusone62]
           ·linarith only[J,bad62,e1,old62,plusaug30,plusde,plusone62,y]
           ·linarith only[plusaug2,plusaug26,plusintD2,plusone62,u]
           ·linarith only[D,V,a5,a6,b2,b3,d5,d6,d9,e5,plusaug26,pluscut13,plusde,plusone62,y]
           ·linarith only[D,V,a5,a6,b3,d5,d9,plusaug2,plusaug26,pluscut13,plusde,plusintD2,plusone62,u,w,y]
           ·linarith only[b8,d6,plusaug26,plusone62]
           ·linarith only[D,a5,a6,b3,d9,plusde,plusone62]
          ·rcases n with n|n|n
           ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
           ·linarith only[I,K,Q,a3,a5,b3,bad62,d5,d6,e1,n,plusaug29,plusaug30,pluscut13,plusde,plusintD2,r,t]
           ·linarith only[D,Q,a3,a5,b3,bad62,d2,d9,e1,n,plusaug29,plusaug30,plusde,plusintD2,r,y]
       ·rcases b3 with b3|b3
        ·linarith only[D,I,W,a8,b3,b8,b9,bad62,d5,d6,e1,h,plusaug2,plusaug29,plusaug30,pluscut13,plusde,u,y]
        ·rcases c6 with c6|c6
         ·linarith only[D,I,a5,a8,b3,b8,b9,bad62,c6,d5,d6,d9,plusaug2,plusaug29,plusaug30,pluscut13,plusde,u,y]
         ·linarith only[D,I,K,a5,b3,b9,bad62,c6,d5,d6,d9,e1,plusaug2,plusaug29,plusaug30,pluscut13,plusde,r,t,u]
      ·rcases a6 with a6|a6
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[b1,plusaug2,plusaug30]
        ·linarith only[G,I,K,P,W,a6,a8,b2,b8,bad62,d5,d6,h,j,plusaug2,plusaug29,plusaug30,pluscut7,t,u]
        ·linarith only[G,I,K,W,a6,a8,b9,bad62,d5,h,j,old62,plusaug14,plusaug2,plusaug29,plusaug30,pluscut7,t]
       ·rcases c6 with c6|c6
        ·linarith only[D,V,a6,a8,b9,bad62,c6,d5,old62,plusaug29,plusaug30,pluscut13,plusde,u,w,y]
        ·rcases b3 with b3|b3
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[b1,plusaug2,plusaug30]
          ·linarith only[D,F,I,V,W,a3,a6,b3,bad62,d5,e1,h,plusaug2,plusaug29,plusaug30,pluscut7,plusde,u,y]
          ·linarith only[D,I,W,b3,b9,bad62,c6,d5,e1,h,plusaug2,plusaug29,plusaug30,pluscut13,pluscut7,plusde,u,y]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[b1,plusaug2,plusaug30]
          ·linarith only[D,F,I,V,W,a3,a5,a6,b3,bad62,d5,d9,e1,plusaug2,plusaug29,plusaug30,pluscut7,plusde,u,y]
          ·linarith only[D,I,W,a5,b3,b9,bad62,c6,d5,d9,e1,plusaug2,plusaug29,plusaug30,pluscut13,pluscut7,plusde,u,y]
     ·rcases a6 with a6|a6
      ·rcases c2 with c2|c2|c2
       ·linarith only[G,I,K,P,W,a6,a8,b2,b8,b9,bad62,c2,d8,h,old62,plusaug29,plusaug30,t]
       ·linarith only[A,G,I,K,P,W,a6,a8,b1,b2,b9,bad62,c2,d8,h,j,plusaug14,plusaug29,plusaug30,t]
       ·linarith only[G,I,K,P,W,a6,a8,b2,b9,bad62,c2,d6,d8,h,j,old62,plusaug14,plusaug29,plusaug30,t]
      ·rcases c6 with c6|c6
       ·linarith only[D,V,a6,a8,b9,bad62,c6,d5,old62,plusaug29,plusaug30,pluscut13,plusde,u,w,y]
       ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
        ·linarith only[b1,plusaug0,plusaug30]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[b1,plusaug2,plusaug30]
         ·rcases plusintD2 with plusintD2|plusintD2
          ·linarith only[A,D,V,W,a6,a8,bad62,old62,plusaug0,plusaug2,plusaug26,plusaug29,plusde,plusintD2,w,y]
          ·rcases plusaug96 with plusaug96|plusaug96
           ·rcases b3 with b3|b3
            ·rcases c2 with c2|c2|c2
             ·linarith only[A,D,I,K,Q,W,a3,a8,b3,bad62,c2,d5,d8,e1,h,plusaug29,plusaug30,plusde,plusintD2,t]
             ·rcases n with n|n|n
              ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
              ·linarith only[A,D,I,K,P,Q,W,a3,a8,b1,b3,bad62,c2,d5,d8,h,n,plusaug29,plusaug30,plusde,plusintD2,t]
              ·linarith only[D,Q,V,a3,a5,b1,b3,bad62,c2,d2,d5,d8,e1,n,plusaug29,plusaug30,plusaug96,plusde,plusintD2,w,y]
             ·linarith only[D,F,Q,V,W,a3,a5,b3,bad62,c2,d2,d5,d6,d8,e1,h,plusaug29,plusaug30,plusde,plusintD2,w,y]
            ·linarith only[A,D,Q,V,W,a3,a5,b3,bad62,d2,d9,e1,plusaug29,plusaug30,plusde,plusintD2,w,y]
           ·rcases c2 with c2|c2|c2
            ·rcases b3 with b3|b3
             ·linarith only[A,D,I,K,Q,a3,a8,b3,bad62,c2,d5,d8,e1,h,plusaug29,plusaug30,plusaug96,plusde,plusintD2,t]
             ·linarith only[A,D,F,I,K,a3,a5,a6,b3,bad62,c2,d8,d9,e1,plusaug29,plusaug30,plusaug96,plusde,plusintD2,u]
            ·rcases n with n|n|n
             ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
             ·rcases b3 with b3|b3
              ·linarith only[A,D,I,K,P,Q,a3,a8,b1,b3,bad62,c2,d5,d8,h,n,plusaug29,plusaug30,plusaug96,plusde,plusintD2,t]
              ·linarith only[A,D,I,K,P,Q,a5,a6,a8,b1,b2,b3,bad62,c2,d8,d9,n,plusaug29,plusaug96,plusde,plusintD2,t]
             ·rcases plusaug84 with plusaug84|plusaug84
              ·linarith only[F,G,I,K,P,Q,a3,a8,b1,bad62,c2,d8,h,j,n,plusaug29,plusaug30,plusaug84,plusaug96,plusintD2,t]
              ·rcases plusparK2 with plusparK2|plusparK2
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·rcases b3 with b3|b3
                 ·linarith only[D,F,V,a3,a8,b3,bad62,c2,d4,d5,d8,h,n,plusadv12,plusaug2,plusaug29,plusaug30,plusaug96,plusde,plusparK2,w,y]
                 ·linarith only[D,F,I,K,Q,a5,b2,b3,bad62,c2,d4,d8,d9,e1,n,plusadv12,plusaug29,plusaug84,plusaug96,plusde,plusintD2,plusparK2]
                ·rcases b3 with b3|b3
                 ·linarith only[D,a3,b1,b3,c2,d5,d8,plusadv12,plusaug26,plusaug84,plusde]
                 ·linarith only[D,a5,b1,b3,c2,d8,d9,plusadv12,plusaug26,plusaug84,plusaug96,plusde]
                ·rcases b3 with b3|b3
                 ·linarith only[D,F,V,a3,a8,b3,bad62,c2,d4,d5,d8,h,n,plusadv12,plusaug2,plusaug29,plusaug30,plusaug96,plusde,plusparK2,w,y]
                 ·linarith only[D,F,I,K,Q,a5,a8,b2,b3,bad62,c2,d8,d9,e1,n,plusadv12,plusaug29,plusaug96,plusde,plusintD2,plusparK2,y]
                ·linarith only[E,b1,n,plusadv12]
               ·rcases b3 with b3|b3
                ·linarith only[D,F,V,a3,a5,a8,b1,b3,bad62,c2,d2,d5,d8,h,n,plusaug2,plusaug29,plusaug30,plusde,plusparK2,w,y]
                ·linarith only[D,F,V,a5,b1,b3,bad62,c2,d2,d5,d8,d9,e1,n,plusaug2,plusaug29,plusaug30,plusaug84,plusaug96,pluscut13,plusde,w,y]
            ·rcases b3 with b3|b3
             ·linarith only[D,F,Q,V,a3,a8,b3,bad62,c2,d5,d6,d8,e1,h,plusaug29,plusaug30,plusaug96,plusde,plusintD2,w,y]
             ·linarith only[D,F,Q,a5,b2,b3,bad62,c2,d6,d8,d9,e1,plusaug0,plusaug29,plusaug30,plusaug96,plusde,plusintD2,y]
         ·linarith only[plusaug0,plusaug2]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[b1,plusaug2,plusaug30]
         ·linarith only[plusaug0,plusaug2]
         ·rcases plusaug84 with plusaug84|plusaug84
          ·linarith only[A,G,I,K,P,W,a8,bad62,c6,d5,h,j,plusaug0,plusaug2,plusaug29,plusaug30,plusaug84,pluscut13,t]
          ·rcases b3 with b3|b3
           ·rcases plusaug96 with plusaug96|plusaug96
            ·linarith only[A,D,V,a5,b3,bad62,c6,d2,d5,e1,plusaug0,plusaug2,plusaug29,plusaug30,plusaug96,plusde,w,y]
            ·rcases c2 with c2|c2|c2
             ·linarith only[A,D,F,I,K,b3,b9,bad62,c2,d5,d8,e1,h,old62,plusaug2,plusaug29,plusaug30,plusaug84,plusaug96,plusde]
             ·rcases n with n|n|n
              ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
              ·linarith only[D,b1,b3,c2,d5,d8,n,plusaug2,plusaug26,plusaug84,plusde]
              ·linarith only[D,F,V,a5,a8,b1,b3,b9,bad62,c2,d2,d5,d8,h,n,plusaug2,plusaug29,plusaug30,plusaug84,plusde,w,y]
             ·linarith only[D,F,V,b3,bad62,c2,c6,d5,d6,d8,e1,h,plusaug0,plusaug2,plusaug29,plusaug30,plusaug84,plusaug96,plusde,w,y]
           ·linarith only[A,D,F,V,W,a5,b3,bad62,c6,d5,d9,e1,plusaug2,plusaug29,plusaug30,plusaug84,pluscut13,plusde,w,y]
    ·rcases plusaug96 with plusaug96|plusaug96
     ·rcases pluscut7 with pluscut7|pluscut7
      ·rcases b3 with b3|b3
       ·rcases c7 with c7|c7
        ·linarith only[A,K,P,b3,c7,plusaug26,pluscut13,pluscut7,t,w]
        ·rcases W with W|W
         ·rcases n with n|n|n
          ·linarith only[A,D,J,b3,bad62,c7,d5,n,plusaug30,u,y]
          ·linarith only[D,I,J,K,W,a5,a8,b3,b9,bad62,d2,d5,e1,e5,h,n,plusaug29,plusaug30,pluscut13,plusde,t]
          ·linarith only[D,K,W,a5,a8,b3,b9,bad62,c7,d2,d5,e1,e5,n,plusaug29,plusaug30,pluscut13,plusde,y]
         ·linarith only[A,D,P,V,W,a5,a8,b3,b9,bad62,c7,d2,d5,plusaug29,plusaug30,plusde,w,y]
       ·rcases c7 with c7|c7
        ·linarith only[D,K,a5,a8,b3,b9,bad62,c7,d0,d2,d9,e1,plusaug29,plusaug30,pluscut13,plusde,t,u,w]
        ·rcases a6 with a6|a6
         ·rcases n with n|n|n
          ·linarith only[G,I,J,K,a6,a8,b9,bad62,d0,d6,e1,h,n,old62,plusaug30,pluscut13,r,u,y]
          ·linarith only[G,I,K,P,a6,a8,b9,bad62,d0,e5,h,j,n,plusaug14,plusaug29,plusaug30,pluscut13,t]
          ·linarith only[D,I,K,a5,a6,a8,b8,b9,bad62,c7,d2,e5,h,n,plusaug29,plusaug30,plusde,u]
         ·rcases c6 with c6|c6
          ·linarith only[D,V,a5,a6,a8,b3,b9,bad62,c6,d2,d6,d9,e5,plusaug26,plusaug29,plusde,u,w,y]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[b1,plusaug2,plusaug30]
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[b1,plusaug0,plusaug30]
            ·rcases n with n|n|n
             ·linarith only[D,J,K,Q,a5,bad62,c7,d0,d2,d6,e1,n,plusaug0,plusaug30,pluscut13,plusde,r,u,y]
             ·linarith only[D,J,K,a5,b3,bad62,d0,d2,d9,e1,e5,n,plusaug0,plusaug29,plusaug30,pluscut13,plusde,t]
             ·linarith only[D,J,K,a5,b3,bad62,c7,d0,d2,d9,e1,e5,n,plusaug0,plusaug29,plusaug30,pluscut13,plusde,y]
            ·linarith only[plusaug0,plusaug2]
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[b1,plusaug0,plusaug30]
            ·linarith only[plusaug0,plusaug2]
            ·rcases plusaug84 with plusaug84|plusaug84
             ·linarith only[G,I,J,K,a5,b3,b8,bad62,c6,d6,e1,h,j,plusaug0,plusaug2,plusaug29,plusaug30,plusaug84,t]
             ·rcases n with n|n|n
              ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
              ·linarith only[D,a5,b3,b9,bad62,d2,d6,d9,e1,n,plusaug2,plusaug29,plusaug30,plusaug84,plusde,r,y]
              ·linarith only[D,a5,b3,bad62,c6,d2,d9,e1,n,plusaug0,plusaug2,plusaug29,plusaug30,plusde,r,y]
      ·rcases b3 with b3|b3
       ·linarith only[D,V,a5,a8,b3,b9,bad62,d2,d5,e1,plusaug29,plusaug30,plusaug96,pluscut13,pluscut7,plusde,w,y]
       ·linarith only[D,V,a5,a8,b3,b9,bad62,d2,d9,e1,plusaug29,plusaug30,plusaug96,pluscut13,pluscut7,plusde,u,w,y]
     ·rcases b3 with b3|b3
      ·linarith only[A,D,P,V,a5,a8,b3,b9,bad62,d2,d5,plusaug29,plusaug30,plusaug96,pluscut13,plusde,w,y]
      ·linarith only[A,D,V,a5,a8,b3,b9,bad62,d0,d2,d9,plusaug14,plusaug29,plusaug30,plusaug96,pluscut13,plusde,u,w,y]
   ·rcases W with W|W
    ·rcases pluscut7 with pluscut7|pluscut7
     ·rcases c6 with c6|c6
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[b1,plusaug2,plusaug30]
       ·linarith only[P,c6,plusaug2,plusaug26,u]
       ·rcases pluscut13 with pluscut13|pluscut13
        ·linarith only[D,I,V,a8,b8,b9,bad62,c6,d5,d6,h,plusaug2,plusaug29,plusaug30,pluscut13,plusde,u,w,y]
        ·rcases a6 with a6|a6
         ·linarith only[G,I,K,P,a6,a8,b9,bad62,d0,d6,e5,h,j,plusaug2,plusaug29,plusaug30,pluscut13,t,u]
         ·rcases b3 with b3|b3
          ·linarith only[D,W,a6,b2,b3,b9,c6,d5,e5,plusaug26,plusde,u]
          ·rcases n with n|n|n
           ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
           ·linarith only[a6,b9,c6,n,plusaug26,plusde,r]
           ·linarith only[D,a5,a6,a8,b3,b9,bad62,c6,d2,d9,e5,n,plusaug2,plusaug29,plusaug30,plusde,u,y]
      ·rcases a6 with a6|a6
       ·linarith only[G,I,K,P,Q,a6,a8,b2,b8,bad62,c6,d6,e5,h,j,plusaug29,plusaug30,t]
       ·rcases b3 with b3|b3
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·linarith only[plusaug29,plusone62]
         ·linarith only[A,D,J,K,b3,bad62,d5,d6,plusaug30,pluscut7,plusone62,r,u,y]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[b1,plusaug2,plusaug30]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·linarith only[plusaug2,plusaug26,plusintD2,plusone62,u]
           ·linarith only[A,D,Q,W,a3,a5,b3,bad62,d2,d5,d6,e1,e5,plusaug29,plusaug30,plusde,plusintD2,u,y]
          ·linarith only[A,D,I,K,W,a5,b3,bad62,c6,d2,d5,d6,e1,e5,h,plusaug2,plusaug29,plusaug30,plusde,u]
         ·linarith only[D,J,Q,W,a3,a6,b2,b3,bad62,d5,d6,e5,plusaug29,plusaug30,plusde,plusone62,y]
         ·rcases pluscut13 with pluscut13|pluscut13
          ·linarith only[D,F,V,a3,b3,b9,bad62,c6,d5,e1,h,plusaug29,plusaug30,pluscut13,pluscut7,plusde,plusone62,u,y]
          ·rcases n with n|n|n
           ·linarith only[A,D,J,K,b3,bad62,d5,d6,n,plusaug30,pluscut7,r,u,y]
           ·linarith only[D,J,K,W,a5,b3,bad62,c6,d2,d5,e1,e5,n,plusaug29,plusaug30,pluscut13,plusde,plusone62,t]
           ·rcases c7 with c7|c7
            ·linarith only[K,b3,c7,e5,n,pluscut7,t]
            ·linarith only[D,J,K,W,a5,b3,bad62,c6,c7,d2,d5,e1,e5,n,plusaug29,plusaug30,pluscut13,plusde,y]
         ·linarith only[b8,d6,plusaug26,plusone62]
         ·linarith only[D,W,a3,a6,b3,d5,plusde,plusone62]
        ·rcases pluscut13 with pluscut13|pluscut13
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[b1,plusaug2,plusaug30]
          ·rcases plusintD2 with plusintD2|plusintD2
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·linarith only[plusaug29,plusone62]
            ·linarith only[J,bad62,e1,old62,plusaug30,plusde,plusone62,y]
            ·linarith only[plusaug2,plusaug26,plusintD2,plusone62,u]
            ·linarith only[D,V,a5,a6,b2,b3,d5,d6,d9,e5,plusaug26,pluscut13,plusde,plusone62,y]
            ·linarith only[D,V,a3,a6,d5,plusaug2,plusaug26,pluscut13,plusde,plusintD2,plusone62,u,w,y]
            ·linarith only[b8,d6,plusaug26,plusone62]
            ·linarith only[D,a5,a6,b3,d9,plusde,plusone62]
           ·rcases n with n|n|n
            ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
            ·linarith only[I,K,Q,a3,a5,b3,bad62,d5,d6,e1,n,plusaug29,plusaug30,pluscut13,plusde,plusintD2,r,t]
            ·linarith only[D,Q,a3,a5,b3,bad62,d2,d9,e1,n,plusaug29,plusaug30,plusde,plusintD2,r,y]
          ·linarith only[D,I,K,a5,b3,bad62,c6,d5,d6,d9,e1,plusaug2,plusaug29,plusaug30,pluscut13,plusde,r,u,w]
         ·rcases c7 with c7|c7
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[b1,plusaug2,plusaug30]
           ·linarith only[D,K,a3,a5,b2,b3,bad62,c7,d0,d2,d9,e1,e5,plusaug2,plusaug29,plusaug30,pluscut13,plusde,t,u]
           ·linarith only[D,K,a5,b3,b9,bad62,c6,c7,d0,d2,d9,e1,plusaug2,plusaug29,plusaug30,pluscut13,plusde,t,u]
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·linarith only[b1,plusaug0,plusaug30]
           ·rcases n with n|n|n
            ·linarith only[D,J,K,Q,a5,bad62,c7,d0,d2,d6,e1,n,plusaug0,plusaug30,pluscut13,plusde,r,u,y]
            ·linarith only[D,J,K,a5,b3,bad62,d0,d2,d9,e1,e5,n,plusaug0,plusaug29,plusaug30,pluscut13,plusde,t]
            ·linarith only[D,J,K,a5,b3,bad62,c7,d0,d2,d9,e1,e5,n,plusaug0,plusaug29,plusaug30,pluscut13,plusde,y]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[b1,plusaug2,plusaug30]
            ·linarith only[plusaug0,plusaug2]
            ·rcases plusaug84 with plusaug84|plusaug84
             ·linarith only[G,I,J,K,a5,b3,b8,bad62,c6,d6,e1,h,j,plusaug0,plusaug2,plusaug29,plusaug30,plusaug84,t]
             ·rcases n with n|n|n
              ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
              ·linarith only[D,a5,b3,b9,bad62,d2,d6,d9,e1,n,plusaug2,plusaug29,plusaug30,plusaug84,plusde,r,y]
              ·linarith only[D,a5,b3,bad62,c6,d2,d9,e1,n,plusaug0,plusaug2,plusaug29,plusaug30,plusde,r,y]
     ·linarith only[D,F,I,V,W,a3,a8,b2,b8,b9,bad62,d5,e1,h,plusaug29,plusaug30,pluscut7,plusde,w,y]
    ·rcases a6 with a6|a6
     ·linarith only[A,F,I,K,P,W,a6,a8,b9,bad62,h,j,plusaug14,plusaug29,plusaug30,w,y]
     ·rcases pluscut13 with pluscut13|pluscut13
      ·linarith only[A,D,J,V,W,a3,a5,a6,a8,bad62,d2,d5,e1,plusaug29,plusaug30,pluscut13,plusde,w,y]
      ·rcases plusaug96 with plusaug96|plusaug96
       ·rcases c6 with c6|c6
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[b1,plusaug2,plusaug30]
         ·linarith only[P,c6,plusaug2,plusaug26,u]
         ·rcases pluscut7 with pluscut7|pluscut7
          ·rcases c7 with c7|c7
           ·rcases n with n|n|n
            ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
            ·linarith only[a6,b9,c6,n,plusaug26,plusde,r]
            ·rcases b3 with b3|b3
             ·linarith only[K,b3,c7,e5,n,pluscut7,t]
             ·linarith only[G,K,W,a5,b3,b9,c7,d0,d9,e5,n,plusaug14,pluscut7,r,t,u]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[a6,b9,c6,d4,plusadv12,plusaug26,plusde,r,u]
            ·linarith only[a6,b9,c6,plusadv12,plusaug26,plusde,r]
            ·linarith only[D,a5,a8,b9,bad62,c6,c7,d2,d4,e5,plusadv12,plusaug29,plusaug30,plusde,r,u,y]
            ·rcases n with n|n|n
             ·linarith only[J,b1,bad62,d6,n,old62,plusadv12,plusaug30,plusde,y]
             ·linarith only[A,E,I,K,P,W,a6,b1,b9,bad62,c6,c7,h,n,plusadv12,plusaug29,plusde,r,t]
             ·linarith only[E,b1,n,plusadv12]
          ·linarith only[D,V,a5,a6,a8,b9,bad62,c6,d2,d5,plusaug2,plusaug29,plusaug30,plusaug96,pluscut7,plusde,u,w,y]
        ·rcases plusaug84 with plusaug84|plusaug84
         ·rcases c7 with c7|c7
          ·linarith only[G,K,P,Q,a5,a8,bad62,c6,c7,d0,d2,j,plusaug29,plusaug30,plusaug84,pluscut13,t]
          ·linarith only[A,D,P,Q,W,a5,a8,b2,bad62,c6,c7,d2,e5,plusaug29,plusaug30,plusaug84,plusde,y]
         ·rcases n with n|n|n
          ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
          ·linarith only[A,D,J,K,P,W,a5,a8,b9,bad62,d0,d2,n,plusaug29,plusaug30,plusaug84,pluscut13,plusde,r,w]
          ·rcases pluscut7 with pluscut7|pluscut7
           ·rcases b3 with b3|b3
            ·rcases c7 with c7|c7
             ·linarith only[K,b3,c7,e5,n,pluscut7,t]
             ·rcases c2 with c2|c2|c2
              ·linarith only[D,J,K,P,Q,W,b3,b8,bad62,c2,d5,d8,n,plusaug29,plusaug30,plusaug84,pluscut7,plusde,t]
              ·linarith only[D,J,a5,a8,b1,b3,bad62,c2,c6,c7,d2,d5,d8,e1,e5,n,plusaug29,plusaug30,plusde,y]
              ·linarith only[D,K,W,a5,a8,b2,b3,bad62,c2,c6,c7,d2,d5,d8,e1,n,plusaug29,plusaug30,pluscut7,plusde,u]
            ·linarith only[A,D,K,W,a5,b3,bad62,c6,d0,d2,d9,e1,e5,n,plusaug29,plusaug30,plusaug84,pluscut7,plusde,t,u]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[b1,plusaug2,plusaug30]
            ·rcases plusintD2 with plusintD2|plusintD2
             ·rcases c2 with c2|c2|c2
              ·linarith only[D,V,W,a5,a8,bad62,c2,d2,d5,d8,e1,plusaug2,plusaug29,plusaug30,plusaug84,pluscut7,plusde,plusintD2,w,y]
              ·linarith only[D,V,a5,b1,b2,bad62,c2,d2,d5,d8,e1,plusaug2,plusaug29,plusaug30,plusaug84,plusaug96,pluscut7,plusde,plusintD2,u,w,y]
              ·linarith only[D,V,W,a5,a8,b2,bad62,c2,d2,d5,d8,e1,n,plusaug2,plusaug29,plusaug30,pluscut7,plusde,u,w,y]
             ·linarith only[A,D,J,Q,V,a3,a5,bad62,d2,d5,e1,plusaug29,plusaug30,plusaug96,pluscut7,plusde,plusintD2,w,y]
            ·linarith only[A,D,V,a5,bad62,c6,d2,d5,e1,plusaug2,plusaug29,plusaug30,plusaug84,plusaug96,pluscut7,plusde,u,w,y]
       ·rcases c6 with c6|c6
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[b1,plusaug2,plusaug30]
         ·linarith only[P,c6,plusaug2,plusaug26,u]
         ·rcases plusaug84 with plusaug84|plusaug84
          ·linarith only[A,D,P,a5,a8,b9,bad62,d2,plusaug14,plusaug2,plusaug29,plusaug30,plusaug84,plusaug96,plusde,w,y]
          ·rcases c2 with c2|c2|c2
           ·linarith only[D,I,K,P,a5,a8,b9,bad62,c2,c6,d2,d6,d8,h,plusaug29,plusaug30,plusaug96,plusde,r,t,w]
           ·rcases plusparK2 with plusparK2|plusparK2
            ·linarith only[A,D,P,a5,a8,b9,bad62,c6,d2,old62,plusaug29,plusaug30,plusaug96,plusde,plusparK2,w,y]
            ·rcases n with n|n|n
             ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
             ·linarith only[D,I,K,P,a5,a8,b1,b9,bad62,c2,c6,d2,d8,h,n,plusaug29,plusaug84,plusaug96,plusde,plusparK2,r,w]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[D,a5,b9,bad62,c2,c6,d2,d4,d8,e1,plusadv12,plusaug29,plusaug30,plusaug96,plusde,plusparK2,r,u,w,y]
              ·linarith only[D,I,K,P,a5,a8,b1,b9,bad62,c2,c6,d2,d8,h,plusadv12,plusaug29,plusaug84,plusaug96,plusde,plusparK2,r,w]
              ·rcases pluscut7 with pluscut7|pluscut7
               ·rcases b3 with b3|b3
                ·linarith only[D,K,a5,a8,b3,b9,bad62,c2,c6,d2,d4,d5,d8,e5,plusadv12,plusaug29,plusaug30,pluscut7,plusde,t,u]
                ·linarith only[D,K,a5,a8,b2,b3,b9,bad62,c2,c6,d0,d2,d8,d9,e5,n,plusadv12,plusaug29,plusaug30,plusaug96,pluscut7,plusde,u]
               ·linarith only[D,V,a5,a8,b2,b9,bad62,c2,c6,d2,d4,d5,d8,plusadv12,plusaug29,plusaug30,pluscut7,plusde,u,w,y]
              ·linarith only[E,b1,n,plusadv12]
           ·rcases b3 with b3|b3
            ·linarith only[D,a5,a8,b2,b3,b9,bad62,c2,d2,d5,d6,d8,e1,plusaug29,plusaug30,plusaug96,plusde,u,w,y]
            ·linarith only[D,a5,b2,b3,b9,bad62,c2,c6,d2,d6,d8,d9,e1,plusaug29,plusaug30,plusaug84,plusaug96,plusde,u,y]
        ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
         ·linarith only[b1,plusaug0,plusaug30]
         ·rcases n with n|n|n
          ·linarith only[A,D,J,Q,a5,b2,bad62,d2,d6,e1,n,plusaug0,plusaug30,plusaug96,plusde,r,w,y]
          ·linarith only[A,D,J,P,a3,a5,a8,bad62,c6,d2,n,plusaug29,plusaug30,plusaug96,plusde,r,w,y]
          ·linarith only[A,D,J,Q,a5,b2,bad62,d2,e1,n,plusaug0,plusaug29,plusaug30,plusaug96,plusde,r,w,y]
         ·rcases plusparK2 with plusparK2|plusparK2
          ·linarith only[A,D,P,a5,a8,b9,bad62,d2,d6,plusaug29,plusaug96,plusde,plusparK2,r,w,y]
          ·rcases b3 with b3|b3
           ·rcases c2 with c2|c2|c2
            ·linarith only[D,K,P,a5,a8,b3,b9,bad62,c2,d2,d5,d8,plusaug29,plusaug30,plusaug96,pluscut13,plusde,plusparK2,t]
            ·rcases n with n|n|n
             ·linarith only[J,bad62,e1,n,old62,plusaug30,plusde,y]
             ·linarith only[D,K,P,a5,a8,b1,b3,b9,bad62,c2,d2,d5,d8,n,plusaug29,plusaug30,plusaug96,pluscut13,plusde,plusparK2,w]
             ·rcases pluscut7 with pluscut7|pluscut7
              ·rcases c7 with c7|c7
               ·linarith only[K,b3,c7,e5,n,pluscut7,t]
               ·linarith only[D,J,a5,b1,b3,bad62,c2,c6,c7,d2,d5,d8,e1,e5,n,plusaug0,plusaug29,plusaug30,plusde,y]
              ·linarith only[D,J,V,a5,b1,b2,bad62,c2,c6,d2,d5,d8,e1,n,plusaug0,plusaug29,plusaug30,pluscut7,plusde,w,y]
            ·linarith only[D,a5,b2,b3,bad62,c2,c6,d2,d5,d6,d8,e1,plusaug0,plusaug29,plusaug30,plusaug96,plusde,u,w,y]
           ·linarith only[A,D,a3,a5,b2,b3,bad62,c6,d2,d9,e1,plusaug0,plusaug29,plusaug30,plusaug96,plusde,r,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤3*k-1*l-4*s+2*d+3*o-2*(a%2)+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 have old62:=row_d r pr
 simp only[grade] at old62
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree71qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
