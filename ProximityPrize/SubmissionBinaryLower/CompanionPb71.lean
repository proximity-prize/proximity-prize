import ProximityPrize.SubmissionBinaryLower.CompanionHaX64
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree71pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusintz:0≤ -z∨0≤ z-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc12:0≤ o-2*d-1∨0≤ a+R-rA-2∨0≤ -a-R+rA)
 (pluspbc49:0≤ (a+R)-1∨0≤ 0-(a+R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤7*k+2*s+5*a-18*d+14*o-9*z+34*i-1*b+3*yy+13*H-14*T+15*v:=by
 by_contra! bad62
 rcases rowX63 with rowX63|rowX63
 ·rcases p with p|p
  ·rcases a2 with a2|a2
   ·rcases pluspbc49 with pluspbc49|pluspbc49
    ·rcases d6 with d6|d6
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,L,M,N,Q,V,a2,a6,bad62,d6,f0,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,e4,f0,f1,f4,h6,j,p,plusaug29,plusaug37,pluspbc49]
     ·rcases a0 with a0|a0
      ·rcases plusaug37 with plusaug37|plusaug37
       ·linarith only[L,N,V,a2,a6,bad62,c4,f0,h8,j,p,plusaug29,plusaug37,w,y]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,h6,j,plusaug29,plusparA2,pluspbc49,y]
        ·linarith only[I,L,V,rowX63,a0,a2,a6,b7,bad62,c4,d6,f0,f1,h8,j,plusaug29,plusaug37,plusparA2,y]
        ·rcases pluspbc8 with pluspbc8|pluspbc8
         ·linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,j,plusaug29,plusparA2,pluspbc8,y]
         ·linarith only[I,L,rowX63,a2,a6,b7,bad62,c4,d6,f0,f1,j,plusaug29,plusaug37,plusparA2,pluspbc49,pluspbc8,w,y]
      ·linarith only[L,N,V,a0,a2,a6,b0,bad62,c4,f0,h8,j,p,plusaug29,x,y]
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·linarith only[L,V,a2,b0,bad62,c4,f0,h4,j,old62,plusaug29,pluspbc49,pluspbc8,w,x]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[L,N,a2,b0,bad62,c4,c7,f0,h4,old62,p,plusaug30,pluspbc49,pluspbc8,w,x]
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·linarith only[plusaug29,plusone62]
       ·linarith only[L,N,a2,bad62,c4,c7,f0,h8,j,old62,p,plusaug30,plusone62,pluspbc8,w]
       ·linarith only[I,N,rowX63,b7,p,plusaug26,plusone62,pluspbc49,w,x]
       ·linarith only[L,N,a2,bad62,c4,c7,f0,h4,j,old62,p,plusaug29,plusaug30,plusone62,pluspbc8,w]
       ·linarith only[L,N,a2,bad62,c4,f0,h4,j,p,plusaug29,plusaug30,plusone62,pluspbc49,pluspbc8,w,y]
       ·linarith only[b0,plusaug26,plusone62,x]
       ·linarith only[L,a2,bad62,c4,f0,h4,j,old62,plusaug29,plusaug30,plusone62,pluspbc49,pluspbc8,w]
   ·rcases pluspbc49 with pluspbc49|pluspbc49
    ·rcases plusintz with plusintz|plusintz
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[V,a2,a6,a9,b0,bad62,c4,f0,h,old62,plusaug30,plusintz,w,x]
      ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,old62,plusaug29,plusaug30,plusintz,w,x]
     ·rcases G with G|G
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases d6 with d6|d6
        ·rcases a0 with a0|a0
         ·rcases plusaug37 with plusaug37|plusaug37
          ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,d6,f0,h,h6,h8,j,p,plusaug30,plusaug37,w,y]
          ·rcases plusaug43 with plusaug43|plusaug43
           ·linarith only[B,G,M,Q,a0,b9,bad62,c7,d6,f0,f1,h,h6,j,plusaug30,plusaug37,plusaug43,plusintz,y]
           ·linarith only[B,G,I,M,Q,rowX63,a0,a2,a9,b7,bad62,c7,d6,f0,f1,h,h6,plusaug30,plusaug37,plusaug43,plusintz,y]
         ·linarith only[B,M,Q,a0,a2,a6,a9,b0,bad62,d6,f0,f1,h,h6,h8,j,old62,p,plusaug30,x]
        ·rcases plusaug37 with plusaug37|plusaug37
         ·linarith only[a2,a6,a9,bad62,c4,c7,f0,h,h8,plusaug30,plusaug37,w,y]
         ·rcases a0 with a0|a0
          ·linarith only[G,I,rowX63,a0,a2,a9,b7,bad62,c4,c7,d6,f0,f1,h,h6,plusaug30,plusaug37,plusintz,y]
          ·linarith only[V,a0,a2,a6,a9,b0,bad62,c4,f0,h,h8,old62,plusaug30,x]
       ·linarith only[G,plusaug30]
      ·rcases d6 with d6|d6
       ·linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,w]
       ·linarith only[G,I,rowX63,a2,a9,b7,bad62,c4,d6,f0,f1,h,h8,old62,plusaug29,pluspbc49,w,x,y]
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[N,a2,a9,b0,bad62,c4,f0,h,h4,h6,old62,p,plusaug30,pluspbc49,w,x]
     ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
      ·linarith only[plusaug29,plusone62]
      ·linarith only[I,rowX63,a2,a9,b0,b7,bad62,c4,f0,h,h6,h8,old62,plusaug30,plusone62,pluspbc49,w,x]
      ·linarith only[I,N,rowX63,b7,p,plusaug26,plusone62,pluspbc49,w,x]
      ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,h4,old62,plusaug29,plusaug30,plusone62,w,x]
      ·linarith only[N,a2,a9,bad62,c4,f0,h,h4,old62,p,plusaug29,plusaug30,plusone62,pluspbc49,w,y]
      ·linarith only[b0,plusaug26,plusone62,x]
      ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,h4,old62,plusaug29,plusaug30,plusone62,pluspbc49,w,x]
  ·rcases a2 with a2|a2
   ·rcases d6 with d6|d6
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,plusaug29,pluspbc8,w]
     ·rcases plusintz with plusintz|plusintz
      ·linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,plusaug29,plusintz,pluspbc8,w]
      ·rcases G with G|G
       ·rcases plusaug37 with plusaug37|plusaug37
        ·rcases pluspbc49 with pluspbc49|pluspbc49
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,plusaug29,plusaug37,plusintz,plusparA2,pluspbc49,w,y]
          ·rcases pluspbc12 with pluspbc12|pluspbc12|pluspbc12
           ·linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,pluspbc12,pluspbc49,u,w]
           ·linarith only[B,I,L,M,Q,V,rowX63,a2,a6,b7,bad62,f0,f4,h8,j,p,plusaug29,pluspbc12,w,x]
           ·rcases plusaug87 with plusaug87|plusaug87
            ·linarith only[B,G,L,M,Q,V,a2,e4,p,plusaug87,plusintz,plusparA2,pluspbc12,u]
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,plusaug29,plusaug87,plusaug90,pluspbc49,w,y]
             ·linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,plusaug90,pluspbc12,w,x]
          ·linarith only[plusintz,plusparA2]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,plusaug87,plusintz,pluspbc49,u]
          ·linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,plusaug87,plusintz,pluspbc49,u,w]
        ·linarith only[B,G,L,M,Q,a2,b9,bad62,d6,f0,f1,f4,h4,h6,j,p,plusaug29,plusaug37,plusintz,pluspbc8]
       ·linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,old62,p,plusaug29,pluspbc8,w]
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,p,plusaug29,pluspbc8]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·rcases plusintz with plusintz|plusintz
       ·linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,plusaug29,plusintz,pluspbc8,w]
       ·rcases G with G|G
        ·rcases pluspbc49 with pluspbc49|pluspbc49
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,plusaug29,plusaug37,plusintz,plusparA2,pluspbc49,w,y]
          ·rcases pluspbc12 with pluspbc12|pluspbc12|pluspbc12
           ·linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,pluspbc12,pluspbc49,u,w]
           ·linarith only[B,I,L,M,Q,V,rowX63,a2,a6,b7,bad62,f0,f4,h8,j,p,plusaug29,pluspbc12,w,x]
           ·rcases plusaug87 with plusaug87|plusaug87
            ·linarith only[B,G,L,M,Q,V,a2,e4,p,plusaug87,plusintz,plusparA2,pluspbc12,u]
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,plusaug29,plusaug87,plusaug90,pluspbc49,w,y]
             ·linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,plusaug90,pluspbc12,w,x]
          ·linarith only[plusintz,plusparA2]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,plusaug87,plusintz,pluspbc49,u]
          ·linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,plusaug87,plusintz,pluspbc49,u,w]
        ·linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,old62,p,plusaug29,pluspbc8,w]
      ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,f0,f1,f4,h4,h6,j,p,plusaug29,plusaug37,pluspbc8]
   ·rcases d6 with d6|d6
    ·rcases plusintz with plusintz|plusintz
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,old62,plusaug29,plusintz,w]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases a0 with a0|a0
       ·rcases plusaug37 with plusaug37|plusaug37
        ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug30,plusaug37,w,y]
        ·rcases G with G|G
         ·rcases plusaug43 with plusaug43|plusaug43
          ·linarith only[B,G,M,Q,a0,b9,bad62,c7,d6,f0,f1,h,h6,j,plusaug30,plusaug37,plusaug43,plusintz,y]
          ·linarith only[B,G,I,M,Q,rowX63,a0,a2,a9,b7,bad62,c7,d6,f0,f1,h,h6,plusaug30,plusaug37,plusaug43,plusintz,y]
         ·linarith only[B,G,M,a2,a9,b3,b9,bad62,d6,f0,f1,h,h6,h8,old62,plusaug30,w,x]
       ·linarith only[B,M,Q,a0,a2,a6,a9,b0,bad62,d6,f0,f1,h,h6,h8,j,old62,p,plusaug30,x]
      ·linarith only[B,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,plusaug30,w]
    ·rcases plusaug37 with plusaug37|plusaug37
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
     ·rcases a0 with a0|a0
      ·rcases pluspbc49 with pluspbc49|pluspbc49
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[a0,a2,a6,a9,bad62,c4,c7,d6,f0,f1,h,h6,old62,plusaug29,plusparA2,pluspbc49]
        ·linarith only[I,rowX63,a0,a2,a6,a9,b7,bad62,c4,d6,f0,f1,h,h6,j,plusaug29,plusaug37,plusparA2,y]
        ·linarith only[B,I,M,Q,rowX63,a0,a2,a6,a9,b7,bad62,d6,f0,f1,h,old62,p,plusaug29,plusaug37,plusparA2,pluspbc49]
       ·linarith only[B,M,a2,a9,b0,b3,b9,bad62,c4,e4,f0,f4,h,h4,old62,p,plusaug29,pluspbc49,w]
      ·linarith only[B,M,Q,V,a0,a2,a6,a9,b0,bad62,f0,h,h6,h8,j,old62,p,plusaug29,x]
 ·rcases p with p|p
  ·rcases a2 with a2|a2
   ·rcases plusaug37 with plusaug37|plusaug37
    ·linarith only[L,N,V,a2,a6,bad62,c4,f0,h8,j,p,plusaug29,plusaug37,w,y]
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·rcases d6 with d6|d6
      ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,e4,f0,f1,f4,h6,h8,j,plusaug29,plusaug37,pluspbc8]
      ·rcases a0 with a0|a0
       ·linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,h8,j,plusaug29,pluspbc8,y]
       ·linarith only[L,N,V,a0,a2,a6,b0,bad62,c4,f0,h8,j,p,plusaug29,x,y]
     ·rcases plusintz with plusintz|plusintz
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[L,N,a2,a6,bad62,c4,c7,f0,j,old62,p,plusaug30,plusintz,pluspbc8,w]
       ·linarith only[L,N,a2,bad62,c4,c7,f0,j,old62,p,plusaug29,plusaug30,plusintz,pluspbc8,w]
      ·rcases pluspbc49 with pluspbc49|pluspbc49
       ·rcases d6 with d6|d6
        ·linarith only[B,L,M,Q,V,a2,b9,bad62,d6,f0,f1,f4,h6,j,p,plusaug29,plusaug37,plusintz,pluspbc49,pluspbc8]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[L,a2,a6,bad62,c4,d6,f0,f1,h6,h8,j,plusaug29,plusparA2,pluspbc49,pluspbc8,y]
         ·linarith only[I,L,V,rowX63,a2,a6,b7,bad62,c4,d6,f0,f1,h8,j,plusaug29,plusaug37,plusparA2,pluspbc8,y]
         ·linarith only[plusintz,plusparA2]
       ·linarith only[I,rowX63,b7,h4,plusaug26,plusaug37,plusintz,pluspbc49]
   ·rcases plusintz with plusintz|plusintz
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[V,a2,a6,a9,b0,bad62,c4,f0,h,old62,plusaug30,plusintz,w,x]
     ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,old62,plusaug29,plusaug30,plusintz,w,x]
    ·rcases d6 with d6|d6
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,M,N,Q,a2,a6,a9,bad62,d6,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·rcases G with G|G
       ·linarith only[B,G,I,M,Q,rowX63,a2,a9,b7,b9,bad62,c7,d6,e4,f0,f1,f4,h6,j,plusaug29,plusaug37,plusintz]
       ·linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,w]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[a2,a6,a9,bad62,c4,c7,f0,h,h8,plusaug29,plusaug37,w,y]
      ·linarith only[I,rowX63,a2,a9,b7,bad62,c4,c7,d6,f0,f1,h,h4,h6,old62,plusaug29,plusaug37,plusintz,x]
  ·rcases a2 with a2|a2
   ·rcases pluspbc8 with pluspbc8|pluspbc8
    ·rcases d6 with d6|d6
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,plusaug29,pluspbc8,w]
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,p,plusaug29,pluspbc8]
    ·rcases G with G|G
     ·rcases plusaug43 with plusaug43|plusaug43
      ·linarith only[B,L,M,N,Q,a2,a6,bad62,e4,f0,f4,h4,h8,j,p,plusaug29,plusaug43,pluspbc8,w]
      ·rcases plusintz with plusintz|plusintz
       ·linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,plusaug29,plusintz,pluspbc8,w]
       ·rcases plusaug37 with plusaug37|plusaug37
        ·rcases pluspbc49 with pluspbc49|pluspbc49
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,plusaug29,plusaug37,plusintz,plusparA2,pluspbc49,w,y]
          ·rcases pluspbc12 with pluspbc12|pluspbc12|pluspbc12
           ·linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,pluspbc12,pluspbc49,u,w]
           ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,f0,f4,h,h8,j,p,plusaug29,pluspbc12,w,x]
           ·rcases plusaug87 with plusaug87|plusaug87
            ·linarith only[B,G,L,M,Q,V,a2,e4,p,plusaug87,plusintz,plusparA2,pluspbc12,u]
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,plusaug29,plusaug87,plusaug90,pluspbc49,w,y]
             ·linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,plusaug90,pluspbc12,w,x]
          ·linarith only[plusintz,plusparA2]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,plusaug87,plusintz,pluspbc49,u]
          ·linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,plusaug87,plusintz,pluspbc49,u,w]
        ·linarith only[B,G,L,M,Q,a2,b9,bad62,f0,f1,f4,h4,h6,j,p,plusaug29,plusaug37,plusaug43,plusintz,pluspbc8]
     ·linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,old62,p,plusaug29,pluspbc8,w]
   ·rcases d6 with d6|d6
    ·rcases plusintz with plusintz|plusintz
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,old62,plusaug29,plusintz,w]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·rcases G with G|G
       ·linarith only[B,G,I,M,Q,rowX63,a2,a9,b7,b9,bad62,c7,d6,e4,f0,f1,f4,h6,j,plusaug29,plusaug37,plusintz]
       ·linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,w]
    ·rcases plusintz with plusintz|plusintz
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,old62,p,plusaug29,plusintz,w]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·linarith only[B,I,M,rowX63,a2,a9,b3,b7,bad62,c7,d6,f0,f1,h,h4,h6,old62,p,plusaug29,plusaug37,plusintz,x]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤7*k+2*s+5*a-18*d+14*o-9*(a%2)+34*i-1*b+3*yy+13*H-14*T+15*v:=by
 have old62:=row_b r pr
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree71pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - r18 r15 eu na;omega
 ·clear * - ;omega
 ·exact Or.inr (r64pb r pr)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
