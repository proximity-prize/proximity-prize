import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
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
 rcases c1 with c1|c1
 ·rcases D with D|D
  ·rcases a7 with a7|a7
   ·rcases V with V|V
    ·linarith only[B,D,K,L,V,a1,a6,a7,bad62,j,q,v,y]
    ·rcases plusred with plusred|plusred
     ·rcases plusintD with plusintD|plusintD
      ·linarith only[N,a6,f8,plusintD,plusred]
      ·rcases e3 with e3|e3
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[B,D,K,a5,a7,b0,bad62,e3,j,plusaug2,plusintD,q,y]
        ·rcases d2 with d2|d2
         ·linarith only[B,I,bad62,c4,d2,plusaug2,q]
         ·linarith only[D,K,a1,a7,b0,bad62,d2,e3,j,plusaug2,q,y]
        ·linarith only[plusaug2,plusred]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plustail131 with plustail131|plustail131
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[D,K,a1,a6,bad62,c4,e3,f8,j,n,p,plustail130,v,y]
          ·rcases d2 with d2|d2
           ·linarith only[a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·linarith only[rowX63,a1,a5,a6,a7,b0,bad62,d2,f3,g1,plusaug2,plustail130,plustail51]
            ·rcases plusintA with plusintA|plusintA
             ·linarith only[D,K,a6,b0,bad62,d2,j,n,p,plusintA,plustail131,q,y]
             ·linarith only[D,K,a6,bad62,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v,y]
         ·linarith only[M,a6,a7,bad62,f3,g1,plusaug2,plustail131,q,v]
        ·linarith only[D,K,a1,bad62,e3,j,plusaug2,q,v,y]
        ·linarith only[plusaug2,plusred]
     ·rcases plusintD with plusintD|plusintD
      ·linarith only[N,V,a6,f8,plusintD,plusred]
      ·rcases e3 with e3|e3
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[B,D,K,a5,a7,b0,bad62,e3,j,plusaug2,plusintD,q,y]
        ·rcases d2 with d2|d2
         ·linarith only[B,I,bad62,c4,d2,plusaug2,q]
         ·linarith only[D,K,a1,a7,b0,bad62,d2,e3,j,plusaug2,q,y]
        ·linarith only[V,plusaug2,plusred]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plustail131 with plustail131|plustail131
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[D,K,a1,a6,bad62,c4,e3,f8,j,n,p,plustail130,v,y]
          ·rcases d2 with d2|d2
           ·linarith only[V,a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·linarith only[rowX63,a1,a5,a6,a7,b0,bad62,d2,f3,g1,plusaug2,plustail130,plustail51]
            ·rcases plusintA with plusintA|plusintA
             ·linarith only[D,K,a6,b0,bad62,d2,j,n,p,plusintA,plustail131,q,y]
             ·linarith only[D,K,a6,bad62,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v,y]
         ·linarith only[M,a6,a7,bad62,f3,g1,plusaug2,plustail131,q,v]
        ·linarith only[D,K,a1,bad62,e3,j,plusaug2,q,v,y]
        ·linarith only[V,plusaug2,plusred]
   ·rcases e3 with e3|e3
    ·rcases plusaug95 with plusaug95|plusaug95
     ·rcases e5 with e5|e5
      ·rcases plustail130 with plustail130|plustail130
       ·rcases plusintD with plusintD|plusintD
        ·linarith only[B,a6,c4,f8,n,p,plusaug26,plusintD,plustail130]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[a1,a5,c4,f8,n,p,plusaug2,plusaug95,plustail130]
         ·linarith only[I,a1,bad62,c4,f8,n,p,plusaug2,plustail130,q]
         ·linarith only[a1,a7,bad62,c4,e3,n,p,plusaug2,plusaug26,plusaug95,plusintD,plustail130]
       ·rcases d7 with d7|d7
        ·rcases plusintD with plusintD|plusintD
         ·rcases plusred with plusred|plusred
          ·linarith only[N,a6,f8,plusintD,plusred]
          ·linarith only[B,a6,a7,bad62,c4,c5,d0,e5,plusaug26,plusintD,plusred,q]
         ·rcases U with U|U
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[U,a5,b0,bad62,d7,e3,f6,g1,h,j,plusaug2,plusintD,plustail130,q,x]
           ·linarith only[B,N,U,bad62,d7,e3,f6,f8,g1,h,j,plusaug2,plustail130,q,x]
           ·linarith only[U,a6,a7,bad62,c4,e3,j,plusaug2,plusintD,plustail130,q]
          ·rcases plusintA with plusintA|plusintA
           ·linarith only[U,a7,bad62,c1,c4,e3,j,plusintA,plusintD,q]
           ·rcases plusred with plusred|plusred
            ·linarith only[I,N,U,bad62,c1,d7,e3,f6,g1,h,j,plusintA,plusred,plustail130,q,x]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[a7,bad62,c1,c4,c5,d0,d7,e3,e5,f1,g1,plusadv12,plusred,plustail130,q]
             ·linarith only[a7,bad62,c1,c5,d0,d7,e3,e5,g1,plusadv12,plusintA,plusintD,plusred,plustail130,q]
             ·linarith only[a1,a6,a7,bad62,c1,c5,e3,e5,f1,plusadv12,plusintD,plusred]
             ·linarith only[a5,c4,plusadv12,plusaug95,plusintA]
        ·linarith only[B,I,M,N,bad62,d3,d7,e3,f6,h,plusaug95,x]
      ·rcases plustail130 with plustail130|plustail130
       ·rcases plusintD with plusintD|plusintD
        ·linarith only[B,a6,c4,f8,n,p,plusaug26,plusintD,plustail130]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[a1,a5,c4,f8,n,p,plusaug2,plusaug95,plustail130]
         ·linarith only[I,a1,bad62,c4,f8,n,p,plusaug2,plustail130,q]
         ·linarith only[a1,a7,bad62,c4,e3,n,p,plusaug2,plusaug26,plusaug95,plusintD,plustail130]
       ·rcases d7 with d7|d7
        ·rcases plusintD with plusintD|plusintD
         ·rcases U with U|U
          ·linarith only[B,M,U,a6,a7,bad62,c4,d7,g1,j,plusintD,plustail130,q]
          ·linarith only[B,I,L,M,N,U,a6,b5,bad62,e5,j,plusintD,q]
         ·rcases U with U|U
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[U,a5,b0,bad62,d7,e3,f6,g1,h,j,plusaug2,plusintD,plustail130,q,x]
           ·linarith only[B,N,U,bad62,d7,e3,f6,f8,g1,h,j,plusaug2,plustail130,q,x]
           ·linarith only[U,a6,a7,bad62,c4,e3,j,plusaug2,plusintD,plustail130,q]
          ·linarith only[I,L,N,U,b5,bad62,c1,e3,e5,f6,h,j,plusintD,q,x]
        ·linarith only[B,I,M,N,bad62,d3,d7,e3,f6,h,plusaug95,x]
     ·linarith only[B,I,N,a1,a6,bad62,e3,f6,h,plusaug95,x]
    ·rcases plusintD with plusintD|plusintD
     ·linarith only[B,M,a6,a7,bad62,c4,e3,plusintD,q]
     ·rcases e5 with e5|e5
      ·rcases plustail5 with plustail5|plustail5
       ·rcases b3 with b3|b3
        ·rcases plusaug95 with plusaug95|plusaug95
         ·rcases d2 with d2|d2
          ·rcases plusred with plusred|plusred
           ·linarith only[a1,a6,bad62,c4,d2,e3,e5,f8,plusaug95,plusred,plustail5]
           ·rcases V with V|V
            ·linarith only[L,V,a1,a6,a7,b3,bad62,c4,c5,e5,n,p,plusintD,q]
            ·linarith only[V,a1,a6,bad62,c4,d2,e3,e5,f8,plusaug95,plusred,plustail5]
          ·linarith only[a1,a6,a7,bad62,c4,d2,e5,plustail5,q]
         ·linarith only[a1,a6,a7,bad62,c4,e3,plusaug95,v]
        ·rcases d2 with d2|d2
         ·rcases plusred with plusred|plusred
          ·linarith only[a1,a6,bad62,c4,d2,e3,e5,f8,plusred,plustail5,v]
          ·linarith only[rowX63,a1,a6,a7,b3,bad62,c4,c5,d2,e3,e5,plusred,q]
         ·linarith only[a1,a6,a7,bad62,c4,d2,e5,plustail5,q]
       ·rcases plusred with plusred|plusred
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[a1,a6,a7,bad62,c4,e3,f8,n,p,plustail130,v]
          ·rcases d2 with d2|d2
           ·linarith only[a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[rowX63,a1,a6,a7,b0,bad62,d2,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
             ·linarith only[rowX63,a1,a7,b0,bad62,d2,e3,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
             ·rcases U with U|U
              ·linarith only[U,rowX63,a1,a6,a7,b0,bad62,d2,n,p,plusadv12,plusaug2,plustail51,v]
              ·linarith only[U,a1,a7,bad62,c1,d2,j,plusadv12,plusaug2,plusred,plustail51,v]
             ·rcases U with U|U
              ·linarith only[U,rowX63,a5,a6,a7,bad62,c4,e3,n,p,plusadv12,plustail51,v]
              ·linarith only[U,bad62,c1,c4,d2,e3,f3,g1,j,plusadv12,plusred,plustail130,plustail51,v]
            ·rcases plusintA with plusintA|plusintA
             ·rcases plustail131 with plustail131|plustail131
              ·linarith only[a6,a7,b0,bad62,c4,d2,n,p,plusintA,plustail131,q]
              ·linarith only[M,a6,a7,bad62,c4,f3,g1,j,plusaug2,plustail131,plustail51,q,v]
             ·linarith only[a6,a7,bad62,c4,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v]
         ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
         ·linarith only[plusaug2,plusred]
        ·linarith only[a1,a6,a7,bad62,c1,c4,c5,e5,plusred,plustail5,q]
      ·rcases V with V|V
       ·rcases U with U|U
        ·linarith only[L,U,V,a1,a6,a7,bad62,c4,j,n,p,plusintD,q,v]
        ·linarith only[L,U,a6,b5,bad62,e3,e5,j,plusintD,q,v]
       ·rcases plusred with plusred|plusred
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[a1,a6,a7,bad62,c4,e3,f8,n,p,plustail130,v]
          ·rcases d2 with d2|d2
           ·linarith only[a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·rcases U with U|U
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[rowX63,a1,a6,a7,b0,bad62,d2,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
              ·linarith only[rowX63,a1,a7,b0,bad62,d2,e3,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
              ·linarith only[U,rowX63,a1,a6,a7,b0,bad62,d2,n,p,plusadv12,plusaug2,plustail51,v]
              ·linarith only[U,rowX63,a5,a6,a7,bad62,c4,e3,n,p,plusadv12,plustail51,v]
             ·linarith only[L,U,b5,bad62,c1,d2,e5,j,q,v]
            ·rcases plusintA with plusintA|plusintA
             ·rcases plustail131 with plustail131|plustail131
              ·linarith only[a6,a7,b0,bad62,c4,d2,n,p,plusintA,plustail131,q]
              ·linarith only[M,a6,a7,bad62,c4,f3,g1,j,plusaug2,plustail131,plustail51,q,v]
             ·linarith only[a6,a7,bad62,c4,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v]
         ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
         ·linarith only[plusaug2,plusred]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[a1,a6,a7,bad62,c4,e3,f8,n,p,plustail130,v]
          ·rcases d2 with d2|d2
           ·linarith only[V,a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·rcases U with U|U
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[rowX63,a1,a6,a7,b0,bad62,d2,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
              ·linarith only[rowX63,a1,a7,b0,bad62,d2,e3,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
              ·linarith only[U,rowX63,a1,a6,a7,b0,bad62,d2,n,p,plusadv12,plusaug2,plustail51,v]
              ·linarith only[U,rowX63,a6,a7,bad62,c4,e3,f3,n,p,plusadv12,plustail51]
             ·linarith only[L,U,b5,bad62,c1,d2,e5,j,q,v]
            ·rcases plusintA with plusintA|plusintA
             ·rcases plustail131 with plustail131|plustail131
              ·linarith only[a6,a7,b0,bad62,c4,d2,n,p,plusintA,plustail131,q]
              ·linarith only[M,a6,a7,bad62,c4,f3,g1,j,plusaug2,plustail131,plustail51,q,v]
             ·linarith only[a6,a7,bad62,c4,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v]
         ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
         ·linarith only[V,plusaug2,plusred]
  ·rcases plustail130 with plustail130|plustail130
   ·rcases plusaug95 with plusaug95|plusaug95
    ·rcases plusintD with plusintD|plusintD
     ·linarith only[B,a6,c4,f8,n,p,plusaug26,plusintD,plustail130]
     ·rcases V with V|V
      ·rcases plustail1 with plustail1|plustail1
       ·linarith only[D,L,a1,b5,bad62,c4,f8,j,n,p,plusaug95,plusintD,plustail1,plustail130]
       ·rcases plusred with plusred|plusred
        ·linarith only[L,V,plusred]
        ·rcases d2 with d2|d2
         ·linarith only[a6,c4,c5,d0,d2,n,p,plusaug26,plusred,plustail1,plustail130]
         ·linarith only[D,L,a1,a6,b5,bad62,c4,d0,d2,f8,j,n,p,plusaug95,plustail130]
      ·linarith only[D,V,a1,b5,bad62,c1,c4,f8,j,n,p,plusaug95,plusintD,plustail130]
    ·linarith only[B,a1,a6,bad62,f6,h,plusaug95,v,x]
   ·rcases b3 with b3|b3
    ·rcases plusintD with plusintD|plusintD
     ·linarith only[B,D,L,M,a6,b3,b5,bad62,d3,g1,j,plusintD,plustail130,q]
     ·rcases V with V|V
      ·rcases plustail1 with plustail1|plustail1
       ·rcases plusintA with plusintA|plusintA
        ·linarith only[D,L,b5,bad62,c4,f8,j,plusintA,plusintD,plustail1,q,v]
        ·rcases d7 with d7|d7
         ·linarith only[D,L,a6,b3,b5,bad62,d7,g1,j,plusintA,plusintD,plustail130,q,v]
         ·rcases plustail131 with plustail131|plustail131
          ·rcases plusaug95 with plusaug95|plusaug95
           ·linarith only[a1,c4,d3,d7,f8,n,plusaug95,plustail131]
           ·linarith only[D,L,a6,b3,b5,bad62,f1,f3,f6,g1,h,j,plusaug95,plusintD,plustail130,v,x]
          ·linarith only[D,L,a6,b3,b5,bad62,d3,g1,j,plusintA,plusintD,plustail131,q,v]
       ·rcases plusred with plusred|plusred
        ·linarith only[L,V,plusred]
        ·rcases d7 with d7|d7
         ·rcases d2 with d2|d2
          ·linarith only[M,a6,b3,c5,d2,plusred,plustail1,plustail130]
          ·linarith only[D,L,a6,b3,b5,bad62,c4,d2,d7,f8,g1,j,plustail130,q,v]
         ·linarith only[D,a1,a6,b3,b5,bad62,c4,d7,f8,j,n,plustail1,q,v]
      ·rcases d7 with d7|d7
       ·linarith only[D,V,b5,bad62,c1,d7,g1,j,plusintD,plustail130,q,v]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[d7,f3,plusaug2]
        ·linarith only[B,D,L,a1,b3,b5,bad62,c4,d7,f8,j,n,plusaug2,q,v]
        ·linarith only[D,V,a1,a6,b3,b5,bad62,c4,d7,f8,j,n,plusaug2,plusintD,q,v]
    ·rcases V with V|V
     ·linarith only[B,D,L,V,a1,a6,b3,b5,bad62,c4,f8,j,q,v]
     ·rcases plusintD with plusintD|plusintD
      ·linarith only[B,D,M,N,V,a6,b3,b5,bad62,d3,f8,g1,j,plusintD,plustail130,q]
      ·rcases d7 with d7|d7
       ·linarith only[D,V,b5,bad62,c1,d7,g1,j,plusintD,plustail130,q,v]
       ·rcases e3 with e3|e3
        ·linarith only[B,I,N,bad62,d3,d7,e3,f6,h,plusintD,x]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[d7,f3,plusaug2]
         ·linarith only[D,V,a1,b3,b5,bad62,c4,e3,f8,j,plusaug2,q,v]
         ·linarith only[D,V,a1,b3,b5,bad62,c4,f8,j,plusaug2,plusintD,v]
 ·rcases D with D|D
  ·rcases a7 with a7|a7
   ·rcases V with V|V
    ·linarith only[B,D,K,L,V,a1,a6,a7,bad62,j,q,v,y]
    ·rcases plusred with plusred|plusred
     ·rcases plusintD with plusintD|plusintD
      ·linarith only[N,a6,f8,plusintD,plusred]
      ·rcases e3 with e3|e3
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[B,D,K,a5,a7,b0,bad62,e3,j,plusaug2,plusintD,q,y]
        ·rcases d2 with d2|d2
         ·linarith only[B,I,bad62,c4,d2,plusaug2,q]
         ·linarith only[D,K,a1,a7,b0,bad62,d2,e3,j,plusaug2,q,y]
        ·linarith only[plusaug2,plusred]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plustail131 with plustail131|plustail131
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[D,K,a1,a6,bad62,c4,e3,f8,j,n,p,plustail130,v,y]
          ·rcases d2 with d2|d2
           ·linarith only[a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·linarith only[rowX63,a1,a5,a6,a7,b0,bad62,d2,f3,g1,plusaug2,plustail130,plustail51]
            ·rcases plusintA with plusintA|plusintA
             ·linarith only[D,K,a6,b0,bad62,d2,j,n,p,plusintA,plustail131,q,y]
             ·linarith only[D,K,a6,bad62,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v,y]
         ·linarith only[M,a6,a7,bad62,f3,g1,plusaug2,plustail131,q,v]
        ·linarith only[D,K,a1,bad62,e3,j,plusaug2,q,v,y]
        ·linarith only[plusaug2,plusred]
     ·rcases plusintD with plusintD|plusintD
      ·linarith only[N,V,a6,f8,plusintD,plusred]
      ·rcases e3 with e3|e3
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[B,D,K,a5,a7,b0,bad62,e3,j,plusaug2,plusintD,q,y]
        ·rcases d2 with d2|d2
         ·linarith only[B,I,bad62,c4,d2,plusaug2,q]
         ·linarith only[D,K,a1,a7,b0,bad62,d2,e3,j,plusaug2,q,y]
        ·linarith only[V,plusaug2,plusred]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plustail131 with plustail131|plustail131
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[D,K,a1,a6,bad62,c4,e3,f8,j,n,p,plustail130,v,y]
          ·rcases d2 with d2|d2
           ·linarith only[V,a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·linarith only[rowX63,a1,a5,a6,a7,b0,bad62,d2,f3,g1,plusaug2,plustail130,plustail51]
            ·rcases plusintA with plusintA|plusintA
             ·linarith only[D,K,a6,b0,bad62,d2,j,n,p,plusintA,plustail131,q,y]
             ·linarith only[D,K,a6,bad62,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v,y]
         ·linarith only[M,a6,a7,bad62,f3,g1,plusaug2,plustail131,q,v]
        ·linarith only[D,K,a1,bad62,e3,j,plusaug2,q,v,y]
        ·linarith only[V,plusaug2,plusred]
   ·rcases e3 with e3|e3
    ·rcases plusaug95 with plusaug95|plusaug95
     ·rcases plustail130 with plustail130|plustail130
      ·rcases plusintD with plusintD|plusintD
       ·linarith only[B,a6,c4,f8,n,p,plusaug26,plusintD,plustail130]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[a1,a5,c4,f8,n,p,plusaug2,plusaug95,plustail130]
        ·linarith only[I,a1,bad62,c4,f8,n,p,plusaug2,plustail130,q]
        ·linarith only[a1,a7,bad62,c4,e3,n,p,plusaug2,plusaug26,plusaug95,plusintD,plustail130]
      ·rcases d7 with d7|d7
       ·rcases plusintD with plusintD|plusintD
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[B,M,a5,a6,plusaug2,plusintD]
         ·linarith only[B,M,plusaug2,plusaug26,plusintD]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[B,M,a6,a7,bad62,d7,f1,g1,plusadv12,plusaug2,plusintD,plustail130,q]
          ·linarith only[B,M,a6,a7,bad62,d7,e3,g1,plusadv12,plusaug2,plustail130,q]
          ·linarith only[B,I,a6,bad62,f1,plusadv12,plusintD,q]
          ·rcases e5 with e5|e5
           ·rcases plusred with plusred|plusred
            ·linarith only[plusaug2,plusred]
            ·linarith only[a5,a6,a7,bad62,c4,c5,d0,e5,plusadv12,plusaug26,plusintD,plusred,q]
           ·rcases U with U|U
            ·linarith only[B,M,U,a6,a7,bad62,c4,d7,g1,j,plusintD,plustail130,q]
            ·linarith only[B,L,M,N,U,a5,a6,b5,bad62,e5,j,plusadv12,plusintD,q]
        ·rcases U with U|U
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[U,a5,b0,bad62,d7,e3,f6,g1,h,j,plusaug2,plusintD,plustail130,q,x]
          ·linarith only[B,N,U,bad62,d7,e3,f6,f8,g1,h,j,plusaug2,plustail130,q,x]
          ·linarith only[U,a6,a7,bad62,c4,e3,j,plusaug2,plusintD,plustail130,q]
         ·rcases e5 with e5|e5
          ·rcases plusintA with plusintA|plusintA
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[I,N,a5,bad62,e3,f6,h,plusaug2,plusintA,plusintD,q,x]
            ·linarith only[B,I,N,bad62,e3,f6,h,plusaug2,plusintA,q,x]
            ·rcases plusred with plusred|plusred
             ·linarith only[plusaug2,plusred]
             ·rcases plustail5 with plustail5|plustail5
              ·linarith only[a6,a7,bad62,c4,e5,plusintA,plusintD,plustail5,q]
              ·linarith only[U,a5,a6,a7,bad62,c1,c4,c5,e3,j,plusintA,plusred,plustail5,q]
           ·rcases plusred with plusred|plusred
            ·linarith only[I,N,U,bad62,c1,d7,e3,f3,f6,g1,h,j,plusintA,plusred,plustail130,q,x]
            ·rcases plustail5 with plustail5|plustail5
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[a7,bad62,c5,d0,d7,e3,e5,f1,g1,plusadv12,plusintA,plusintD,plusred,plustail130,plustail5,q]
              ·linarith only[a7,bad62,c5,d0,d7,e3,e5,g1,plusadv12,plusintA,plusintD,plusred,plustail130,plustail5,q]
              ·linarith only[a1,a6,a7,bad62,e3,e5,f1,plusadv12,plusintD,plustail5]
              ·linarith only[a5,c4,plusadv12,plusaug95,plusintA]
             ·linarith only[U,a5,a7,bad62,c1,c4,c5,e3,j,plusaug26,plusintA,plusred,plustail5,q]
          ·linarith only[I,L,M,N,U,b5,bad62,e3,e5,f6,h,j,plusintD,q,x]
       ·linarith only[B,I,M,N,bad62,d3,d7,e3,f6,h,plusaug95,x]
     ·linarith only[B,I,N,a1,a6,bad62,e3,f6,h,plusaug95,x]
    ·rcases plusintD with plusintD|plusintD
     ·linarith only[B,M,a6,a7,bad62,c4,e3,plusintD,q]
     ·rcases e5 with e5|e5
      ·rcases plustail5 with plustail5|plustail5
       ·rcases b3 with b3|b3
        ·rcases d2 with d2|d2
         ·rcases plusaug95 with plusaug95|plusaug95
          ·rcases plusred with plusred|plusred
           ·linarith only[a1,a6,bad62,c4,d2,e3,e5,f8,plusaug95,plusred,plustail5]
           ·rcases V with V|V
            ·linarith only[L,V,a1,a6,a7,b3,bad62,c4,c5,e5,n,p,plusintD,q]
            ·linarith only[V,a1,a6,bad62,c4,d2,e3,e5,f8,plusaug95,plusred,plustail5]
          ·linarith only[a1,a6,a7,bad62,c4,e3,plusaug95,v]
         ·linarith only[a1,a6,a7,bad62,c4,d2,e5,plustail5,q]
        ·rcases plusred with plusred|plusred
         ·linarith only[a1,a6,a7,bad62,c4,e3,e5,f8,plusred,plustail5,v]
         ·rcases d2 with d2|d2
          ·linarith only[rowX63,a1,a6,a7,b3,bad62,c4,c5,d2,e3,e5,plusred,q]
          ·linarith only[a1,a6,a7,bad62,c4,d2,e5,plustail5,q]
       ·rcases plusred with plusred|plusred
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[a1,a6,a7,bad62,c4,e3,f8,n,p,plustail130,v]
          ·rcases d2 with d2|d2
           ·linarith only[a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·rcases plusaug95 with plusaug95|plusaug95
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[rowX63,a1,a7,b0,bad62,d2,f3,g1,plusadv12,plusaug2,plusaug95,plustail130,plustail51,v]
              ·linarith only[rowX63,a1,a7,b0,bad62,d2,e3,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
              ·rcases plustail131 with plustail131|plustail131
               ·linarith only[rowX63,a1,a5,a7,b0,bad62,d2,n,p,plusadv12,plusaug2,plusaug95,plustail131,plustail51]
               ·rcases U with U|U
                ·linarith only[U,plustail131,plustail51]
                ·linarith only[U,a7,bad62,c1,d2,f3,g1,j,plusaug2,plusred,plustail131,plustail51,q,v]
              ·rcases U with U|U
               ·linarith only[U,rowX63,a5,c4,e3,n,p,plusadv12,plusaug95,plustail51]
               ·linarith only[U,rowX63,a5,a7,bad62,c1,c4,e3,plusadv12,plusaug95,plusred,plustail51,v]
             ·linarith only[a1,a6,a7,bad62,c4,e3,plusaug95,v]
            ·rcases plusintA with plusintA|plusintA
             ·rcases plustail131 with plustail131|plustail131
              ·linarith only[a6,a7,b0,bad62,c4,d2,n,p,plusintA,plustail131,q]
              ·linarith only[M,a6,a7,bad62,c4,f3,g1,j,plusaug2,plustail131,plustail51,q,v]
             ·linarith only[a6,a7,bad62,c4,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v]
         ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
         ·linarith only[plusaug2,plusred]
        ·rcases d2 with d2|d2
         ·linarith only[M,a5,a6,bad62,c1,c4,c5,d0,d2,e3,plusred,plustail5,q]
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[a1,a6,a7,b0,bad62,c4,d2,e3,f8,n,p,plustail130]
          ·rcases d7 with d7|d7
           ·rcases plustail51 with plustail51|plustail51
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[rowX63,a1,a6,a7,b0,bad62,c1,c5,d7,g1,plusadv12,plusaug2,plusred,plustail130,plustail5,plustail51,v]
              ·linarith only[rowX63,a1,a7,b0,bad62,c1,c5,d2,d7,e3,f3,g1,plusadv12,plusred,plustail130,plustail5,plustail51]
              ·linarith only[a1,a6,a7,bad62,c1,c5,d2,e5,plusadv12,plusaug2,plusred,q,v]
              ·rcases b3 with b3|b3
               ·linarith only[rowX63,a5,a6,a7,b3,bad62,c1,c4,c5,e5,n,p,plusadv12,plusaug2,plusred,plustail51]
               ·linarith only[rowX63,a5,a6,a7,b3,bad62,c1,c4,c5,e5,plusadv12,plusaug2,plusred,q]
             ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
             ·rcases V with V|V
              ·rcases plusaug81 with plusaug81|plusaug81
               ·rcases plusintA with plusintA|plusintA
                ·rcases b3 with b3|b3
                 ·linarith only[L,V,a6,a7,b3,bad62,c4,c5,n,p,plusaug81,plustail5,q]
                 ·linarith only[rowX63,a6,a7,b3,bad62,c4,c5,e3,e5,plusaug81,plusintA,plusred,q]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[L,V,rowX63,a1,a6,a7,bad62,c4,c5,d0,f1,plusadv12,plustail5,plustail51,v]
                 ·linarith only[L,V,rowX63,a1,a6,a7,bad62,c5,d0,d3,g1,plusadv12,plusaug26,plustail130,plustail5,plustail51]
                 ·rcases b3 with b3|b3
                  ·linarith only[L,V,rowX63,a1,a6,a7,b3,bad62,c5,f1,n,p,plusadv12,plusaug81,plustail5,plustail51,q]
                  ·linarith only[rowX63,a1,a6,a7,b3,bad62,c1,c5,e5,plusadv12,plusaug81,plusred,plustail5,q]
                 ·linarith only[a5,a6,a7,bad62,c4,e3,plusadv12,plusintA,v]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[L,V,rowX63,a1,a6,a7,bad62,c4,f1,plusadv12,plusaug81,plustail51,v]
                ·linarith only[L,V,rowX63,a1,a7,bad62,c5,d0,d3,e3,g1,plusadv12,plusaug81,plustail130,plustail5,plustail51]
                ·rcases U with U|U
                 ·linarith only[L,U,V,a1,a6,a7,bad62,c4,n,p,plusaug81,plustail51,q]
                 ·linarith only[U,a1,a6,a7,bad62,c1,c4,j,plusadv12,plusaug81,q,v]
                ·linarith only[a5,a6,a7,bad62,c1,c4,c5,e5,plusadv12,plusaug81,plusred,q,v]
              ·linarith only[V,plusaug2,plusred]
            ·rcases plustail131 with plustail131|plustail131
             ·rcases plusintA with plusintA|plusintA
              ·linarith only[a6,a7,b0,bad62,c4,d2,n,p,plusintA,plustail131,q]
              ·linarith only[a6,a7,bad62,c4,d7,g1,j,plusintA,plustail130,plustail51,q,v]
             ·linarith only[M,a6,a7,bad62,c4,d7,g1,j,plustail131,plustail51,q,v]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[d7,f3,plusaug2]
            ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
            ·rcases V with V|V
             ·rcases U with U|U
              ·linarith only[L,U,V,a1,a6,a7,bad62,c4,c5,d0,d7,j,n,plustail5,q,v]
              ·rcases plusaug81 with plusaug81|plusaug81
               ·rcases b3 with b3|b3
                ·linarith only[L,V,a6,a7,b3,bad62,c4,c5,d7,n,plusaug81,plustail5,q]
                ·linarith only[rowX63,a6,a7,b3,c1,c4,c5,d3,d7,e5,f3,plusaug81,plusred,plustail5]
               ·linarith only[U,a1,a6,a7,bad62,c1,c4,d7,f3,j,plusaug81,q,v]
             ·linarith only[V,plusaug2,plusred]
      ·rcases V with V|V
       ·rcases U with U|U
        ·linarith only[L,U,V,a1,a6,a7,bad62,c4,j,n,p,plusintD,q,v]
        ·linarith only[L,U,a6,b5,bad62,e3,e5,j,plusintD,q,v]
       ·rcases plusred with plusred|plusred
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[a1,a6,a7,bad62,c4,e3,f8,n,p,plustail130,v]
          ·rcases d2 with d2|d2
           ·linarith only[a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[rowX63,a1,a6,a7,b0,bad62,d2,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
             ·linarith only[rowX63,a1,a7,b0,bad62,d2,e3,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
             ·rcases U with U|U
              ·linarith only[U,rowX63,a1,a6,a7,b0,bad62,d2,n,p,plusadv12,plusaug2,plustail51,v]
              ·linarith only[L,U,V,a7,b5,bad62,c1,d2,e5,f3,j,p,plustail51,q,v]
             ·rcases U with U|U
              ·linarith only[U,rowX63,a5,a6,a7,bad62,c4,e3,n,p,plusadv12,plustail51,v]
              ·linarith only[L,U,V,b5,bad62,c1,d2,e3,e5,f3,j,p,plusadv12,plustail51,q,v]
            ·rcases plusintA with plusintA|plusintA
             ·rcases plustail131 with plustail131|plustail131
              ·linarith only[a6,a7,b0,bad62,c4,d2,n,p,plusintA,plustail131,q]
              ·linarith only[M,a6,a7,bad62,c4,f3,g1,j,plusaug2,plustail131,plustail51,q,v]
             ·linarith only[a6,a7,bad62,c4,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v]
         ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
         ·linarith only[plusaug2,plusred]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plustail130 with plustail130|plustail130
          ·linarith only[a1,a6,a7,bad62,c4,e3,f8,n,p,plustail130,v]
          ·rcases d2 with d2|d2
           ·linarith only[V,a6,bad62,d2,e3,f3,g1,plusaug2,plusred,plustail130,q,v]
           ·rcases plustail51 with plustail51|plustail51
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[rowX63,a1,a6,a7,b0,bad62,d2,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
             ·linarith only[rowX63,a1,a7,b0,bad62,d2,e3,f3,g1,plusadv12,plusaug2,plustail130,plustail51,v]
             ·rcases U with U|U
              ·linarith only[U,rowX63,a1,a6,a7,b0,bad62,d2,n,p,plusadv12,plusaug2,plustail51,v]
              ·linarith only[L,U,V,a5,a7,b5,bad62,c1,d2,e5,j,plustail51,q,v]
             ·rcases U with U|U
              ·linarith only[U,rowX63,a6,a7,bad62,c4,e3,f3,n,p,plusadv12,plustail51]
              ·linarith only[L,U,V,a5,b5,bad62,c1,d2,e3,e5,j,plusadv12,plustail51,q,v]
            ·rcases plusintA with plusintA|plusintA
             ·rcases plustail131 with plustail131|plustail131
              ·linarith only[a6,a7,b0,bad62,c4,d2,n,p,plusintA,plustail131,q]
              ·linarith only[M,a6,a7,bad62,c4,f3,g1,j,plusaug2,plustail131,plustail51,q,v]
             ·linarith only[a6,a7,bad62,c4,f3,g1,j,plusaug2,plusintA,plustail130,plustail51,q,v]
         ·linarith only[a1,a7,bad62,c4,e3,plusaug2,q,v]
         ·linarith only[V,plusaug2,plusred]
  ·rcases plustail130 with plustail130|plustail130
   ·rcases plusaug95 with plusaug95|plusaug95
    ·rcases plusintD with plusintD|plusintD
     ·linarith only[B,a6,c4,f8,n,p,plusaug26,plusintD,plustail130]
     ·rcases plustail1 with plustail1|plustail1
      ·linarith only[D,L,a1,b5,bad62,c4,f8,j,n,p,plusaug95,plusintD,plustail1,plustail130]
      ·rcases d2 with d2|d2
       ·rcases plusred with plusred|plusred
        ·linarith only[D,a1,a5,a6,b5,bad62,c1,c4,f8,j,n,p,plusaug95,plusred,plustail1,plustail130]
        ·linarith only[a6,c4,c5,d0,d2,n,p,plusaug26,plusred,plustail1,plustail130]
       ·linarith only[D,L,a1,a6,b5,bad62,c4,d0,d2,f8,j,n,p,plusaug95,plustail130]
    ·linarith only[B,a1,a6,bad62,f6,h,plusaug95,v,x]
   ·rcases b3 with b3|b3
    ·rcases plusintD with plusintD|plusintD
     ·linarith only[B,D,L,M,a6,b3,b5,bad62,d3,g1,j,plusintD,plustail130,q]
     ·rcases e5 with e5|e5
      ·rcases V with V|V
       ·rcases plustail1 with plustail1|plustail1
        ·rcases plusintA with plusintA|plusintA
         ·linarith only[D,L,b5,bad62,c4,f8,j,plusintA,plusintD,plustail1,q,v]
         ·rcases d7 with d7|d7
          ·linarith only[D,L,a6,b3,b5,bad62,d7,g1,j,plusintA,plusintD,plustail130,q,v]
          ·rcases plusaug95 with plusaug95|plusaug95
           ·rcases plustail131 with plustail131|plustail131
            ·linarith only[a1,c4,d3,d7,f8,n,plusaug95,plustail131]
            ·linarith only[D,L,a6,b3,b5,bad62,f1,f3,g1,j,plusintA,plusintD,plustail131,q,v]
           ·linarith only[D,L,a6,b3,b5,bad62,f1,f3,f6,g1,h,j,plusaug95,plusintD,plustail130,v,x]
        ·rcases plusred with plusred|plusred
         ·linarith only[L,V,plusred]
         ·rcases d2 with d2|d2
          ·linarith only[M,a6,b3,c5,d2,plusred,plustail1,plustail130]
          ·rcases d7 with d7|d7
           ·linarith only[D,L,a6,b3,b5,bad62,c4,d2,d7,f8,g1,j,plustail130,q,v]
           ·linarith only[D,a1,a6,b3,b5,bad62,c4,d7,f8,j,n,plustail1,q,v]
       ·rcases plustail1 with plustail1|plustail1
        ·linarith only[D,V,a1,a6,b3,b5,bad62,c4,e5,f8,j,plustail1,plustail130]
        ·rcases d7 with d7|d7
         ·rcases plustail5 with plustail5|plustail5
          ·linarith only[D,V,b5,bad62,d7,g1,j,plusintD,plustail1,plustail130,plustail5,q,v]
          ·rcases d2 with d2|d2
           ·linarith only[D,a6,b3,bad62,c1,c4,d0,d2,f3,f8,g1,j,plustail130,plustail5,q,v]
           ·linarith only[D,L,a6,b3,b5,bad62,c4,d2,d7,f8,g1,j,plustail130,q,v]
         ·linarith only[D,a1,a6,b3,b5,bad62,c4,d7,f8,j,n,plustail1,q,v]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[D,L,b0,b5,bad62,e5,f3,g1,j,plusaug2,plusintD,plustail130,q,v]
       ·linarith only[B,D,L,b0,b5,bad62,c4,e5,f6,f8,h,j,plusaug2,q,v,x]
       ·linarith only[D,L,a1,b5,bad62,c4,e5,f8,j,plusaug2,plusintD,q,v]
    ·rcases V with V|V
     ·linarith only[B,D,L,V,a1,a6,b3,b5,bad62,c4,f8,j,q,v]
     ·rcases plusintD with plusintD|plusintD
      ·linarith only[B,D,M,N,V,a6,b3,b5,bad62,d3,f8,g1,j,plusintD,plustail130,q]
      ·rcases plusintA with plusintA|plusintA
       ·linarith only[D,L,b0,b3,b5,bad62,c4,f8,j,plusintA,plusintD,q,v]
       ·rcases plustail1 with plustail1|plustail1
        ·rcases d7 with d7|d7
         ·linarith only[D,L,b5,bad62,d7,g1,j,plusintD,plustail1,plustail130,q,v]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[d7,f3,plusaug2]
          ·rcases e3 with e3|e3
           ·linarith only[B,D,I,L,b0,b5,bad62,c1,d3,d7,e3,f3,f6,h,j,plusaug2,plusintA,x]
           ·linarith only[D,V,a1,b3,b5,bad62,c4,e3,f8,j,plusaug2,q,v]
          ·linarith only[D,V,a1,b3,b5,bad62,c4,f8,j,plusaug2,plusintD,v]
        ·linarith only[D,a1,b0,b3,b5,bad62,c4,f8,j,plusintD,plustail1,v]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63tilt (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤3*k-2*l+4*a+12*d-6*o-6*(a%2)+12*i:=by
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine tree63tilt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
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
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey nc nd;omega
 ·clear * - ex nc nf;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
