import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e1:0≤ a-o+2*R-T-2*g+uu)
 (d6:0≤ -a+o+yy-R+g-zz)
 (a2:0≤ -xr∨0≤ -yr)
 (c3:0≤ -uu+zz∨0≤ -yr+zz)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (b3:0≤ -4-yy-R+T+g+rA∨0≤ yy+R-T-g-rA)
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug104:0≤ -(R-T)+(0)∨0≤ (R-T)-(2))
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug57:0≤ -(R)+(1)∨0≤ (R)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (pluscut12:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut16:0≤ (-12)-(xr)∨0≤ (xr)-(-8))
 (pluscut19:0≤ (0)-(2*a-2*z+xr)∨0≤ (2*a-2*z+xr)-(4))
 (pluscut29:0≤ (-4)-(yy-1*g+yr)∨0≤ (yy-1*g+yr)-(0))
 (pluscut3:0≤ (-2)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(0))
 (pluscut33:0≤ (-6)-(l-o)∨0≤ (l-o)-(-4))
 (pluscut38:0≤ (2)-(a-1*z+2*R)∨0≤ (a-1*z+2*R)-(4))
 (pluscut4:0≤ (-4)-(R-T-rA)∨0≤ (R-T-rA)-(0))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z):
 0≤1*k+1*d+2*z+3*i-2*b+1*v:=by
 by_contra! bad62
 rcases pluscut16 with pluscut16|pluscut16
 ·linarith only[J,L,bad62,d3,h,j,plusaug29,pluscut16,plusyz,r,w,y]
 ·rcases plusaug30 with plusaug30|plusaug30
  ·rcases pluscut38 with pluscut38|pluscut38
   ·rcases pluscut0 with pluscut0|pluscut0
    ·linarith only[J,L,bad62,d3,h,j,plusaug26,plusaug30,pluscut0,pluscut38,r,w,y]
    ·rcases b3 with b3|b3
     ·rcases c3 with c3|c3
      ·linarith only[Q,b3,c3,d6,e1]
      ·rcases plusred with plusred|plusred
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·linarith only[B,E,Q,a7,b3,bad62,c2,c3,d0,d1,d3,d4,d5,d6,h,j,plusaug30,plusaug33,pluscut0,plusred,plusyz,w,y]
        ·linarith only[Q,V,a7,b3,bad62,c2,c3,d0,d1,d3,d4,d5,d6,h,j,plusaug30,plusaug33,plusred,plusyz,w,y]
        ·linarith only[B,E,Q,a7,b3,bad62,c2,c3,d0,d1,d3,d4,d5,d6,h,j,plusaug30,plusaug33,pluscut0,plusred,plusyz,w,y]
       ·linarith only[B,E,bad62,c2,c3,d0,d1,d6,d8,d9,h,j,plusaug30,pluscut0,plusred,plusyz,r,y]
     ·rcases plusred with plusred|plusred
      ·rcases plusintD with plusintD|plusintD
       ·linarith only[V,d3,j,plusintD,plusred]
       ·rcases pluscut4 with pluscut4|pluscut4
        ·rcases pluscut3 with pluscut3|pluscut3
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·linarith only[B,E,Q,a7,bad62,d4,h,j,plusaug30,plusaug33,pluscut0,pluscut3,pluscut4,plusintD,plusyz,y]
          ·linarith only[Q,a7,bad62,d4,h,j,plusaug30,plusaug33,pluscut3,pluscut4,plusintD,plusyz,w,y]
          ·linarith only[B,E,Q,a7,bad62,d4,h,j,plusaug30,plusaug33,pluscut0,pluscut3,pluscut4,plusintD,plusyz,w,y]
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·linarith only[N,Q,a7,bad62,d3,d4,h,j,plusaug30,plusaug33,pluscut3,pluscut4,plusyz,w]
          ·linarith only[N,Q,a7,bad62,d4,h,plusaug30,plusaug33,pluscut4,plusintD,plusyz,w]
          ·linarith only[N,Q,a7,bad62,d3,d4,h,j,plusaug30,plusaug33,pluscut3,pluscut4,plusyz,w]
        ·linarith only[bad62,plusaug30,pluscut4,plusintD,plusyz,r,t]
      ·linarith only[V,b3,bad62,d3,d8,j,plusaug26,plusaug30,plusred,plusyz,r,t,y]
   ·linarith only[N,bad62,d3,h,j,plusaug30,pluscut38,plusyz,r,w,y]
  ·rcases plusred with plusred|plusred
   ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
    ·linarith only[a7,plusaug2,plusaug30]
    ·rcases pluscut29 with pluscut29|pluscut29
     ·rcases pluscut0 with pluscut0|pluscut0
      ·rcases pluscut38 with pluscut38|pluscut38
       ·linarith only[J,L,V,bad62,c2,d0,d1,d5,p,plusaug2,plusaug26,plusaug29,pluscut0,pluscut29,pluscut38,plusred,w,y]
       ·rcases pluscut12 with pluscut12|pluscut12
        ·rcases pluscut3 with pluscut3|pluscut3
         ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
         ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
        ·linarith only[B,E,bad62,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut38,plusyz,r,y]
      ·linarith only[B,E,V,bad62,c2,d5,h,p,plusaug2,plusaug29,plusaug30,pluscut0,pluscut29,plusred,plusyz,r,w,y]
     ·rcases plusaug105 with plusaug105|plusaug105
      ·rcases plusaug104 with plusaug104|plusaug104
       ·rcases b3 with b3|b3
        ·rcases c3 with c3|c3
         ·linarith only[Q,b3,c3,d6,e1]
         ·rcases a2 with a2|a2
          ·rcases pluscut19 with pluscut19|pluscut19
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[J,L,Q,V,b3,bad62,c2,c3,d0,d1,d3,d6,h,plusaug2,plusaug30,plusboost62,pluscut19,pluscut29,plusred,plusyz,w]
            ·linarith only[J,L,Q,b3,bad62,c3,d3,d6,h,plusaug2,plusaug29,plusaug30,plusboost62,pluscut19,pluscut29,plusred,plusyz,w,y]
            ·linarith only[J,L,Q,V,a2,b3,bad62,d3,h,p,plusaug2,plusaug29,plusaug30,plusboost62,pluscut19,plusred,plusyz]
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·rcases pluscut0 with pluscut0|pluscut0
             ·rcases pluscut38 with pluscut38|pluscut38
              ·linarith only[J,L,Q,a7,b3,bad62,c3,d3,d4,d6,h,plusaug2,plusaug26,plusaug29,plusaug33,pluscut0,pluscut29,pluscut38,plusred,w,y]
              ·rcases pluscut3 with pluscut3|pluscut3
               ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
               ·rcases pluscut12 with pluscut12|pluscut12
                ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
                ·linarith only[B,E,Q,a7,b3,bad62,c3,d4,d6,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut12,pluscut29,pluscut3,pluscut38,plusred,plusyz]
             ·linarith only[B,E,Q,a7,b3,bad62,c3,d4,d6,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut0,pluscut19,pluscut29,plusred,plusyz,y]
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·linarith only[plusaug29,plusboost63]
             ·linarith only[Q,a2,a7,b3,bad62,c2,c3,d0,d1,d4,d6,h,plusaug2,plusaug30,plusaug33,plusboost63,pluscut19,pluscut29,plusred,plusyz,w,y]
             ·linarith only[B,E,Q,a7,b3,bad62,c3,d4,d6,h,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut19,pluscut29,plusred,plusyz,w,y]
             ·linarith only[J,L,Q,a2,a7,b3,bad62,c3,d4,d6,h,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut19,pluscut29,plusred,plusyz,y]
            ·rcases plusparK with plusparK|plusparK
             ·rcases pluscut0 with pluscut0|pluscut0
              ·rcases pluscut38 with pluscut38|pluscut38
               ·linarith only[J,L,Q,a7,b3,bad62,c3,d3,d4,d6,h,plusaug2,plusaug26,plusaug29,plusaug33,pluscut0,pluscut29,pluscut38,plusred,w,y]
               ·rcases pluscut12 with pluscut12|pluscut12
                ·rcases pluscut3 with pluscut3|pluscut3
                 ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
                 ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
                ·linarith only[B,E,plusaug30,pluscut12,pluscut38,plusparK,plusyz]
              ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
             ·linarith only[J,L,Q,a2,a7,b3,bad62,c3,d4,d6,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut29,plusparK,plusred,plusyz,w,y]
          ·rcases pluscut0 with pluscut0|pluscut0
           ·rcases pluscut38 with pluscut38|pluscut38
            ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut38,r,w,y]
            ·rcases pluscut12 with pluscut12|pluscut12
             ·rcases pluscut3 with pluscut3|pluscut3
              ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
              ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
             ·linarith only[B,E,bad62,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut38,plusyz,r,y]
           ·rcases f with f|f|f
            ·linarith only[B,E,Q,V,a2,b3,bad62,c2,c3,d0,d3,d6,f,h,plusaug2,plusaug29,plusaug30,pluscut0,plusred,plusyz,y]
            ·rcases pluscut3 with pluscut3|pluscut3
             ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
             ·rcases pluscut19 with pluscut19|pluscut19
              ·linarith only[B,E,Q,V,a2,b3,bad62,c2,d0,d3,f,h,p,plusaug2,plusaug29,plusaug30,pluscut0,pluscut19,pluscut3,w]
              ·rcases plusparA with plusparA|plusparA|plusparA
               ·linarith only[B,E,Q,V,a2,b3,bad62,c2,d0,d5,f,h,p,plusaug2,plusaug29,plusaug30,pluscut19,pluscut3,plusparA,plusyz]
               ·rcases plusparK with plusparK|plusparK
                ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                 ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,plusparA,plusparK]
                 ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,plusparA,plusparK,w]
                 ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,plusparA,plusparK,w]
                ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                 ·linarith only[Q,a7,b3,bad62,d4,h,p,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusred,plusyz]
                 ·linarith only[Q,a2,a7,b3,bad62,c2,d0,d4,f,h,p,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusyz,w]
                 ·linarith only[Q,a7,b3,bad62,d4,h,p,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusred,plusyz,w]
               ·linarith only[B,E,Q,a2,b3,bad62,c2,c3,d3,d5,d6,h,plusaug2,plusaug29,plusaug30,pluscut0,pluscut3,plusparA,w]
            ·linarith only[Q,b3,c2,c3,d0,d6,f]
        ·rcases pluscut4 with pluscut4|pluscut4
         ·rcases a2 with a2|a2
          ·rcases pluscut3 with pluscut3|pluscut3
           ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[J,L,a2,bad62,d3,h,plusaug2,plusaug30,plusboost62,pluscut3,plusyz,r,w]
            ·rcases pluscut19 with pluscut19|pluscut19
             ·linarith only[J,L,Q,bad62,d3,h,plusaug2,plusaug29,plusaug30,plusboost62,pluscut19,pluscut3,pluscut4,plusyz,w]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·rcases pluscut12 with pluscut12|pluscut12
               ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
               ·rcases plusparK with plusparK|plusparK
                ·rcases pluscut0 with pluscut0|pluscut0
                 ·rcases pluscut38 with pluscut38|pluscut38
                  ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut3,pluscut38,r,w]
                  ·linarith only[B,E,plusaug30,pluscut12,pluscut38,plusparK,plusyz]
                 ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,pluscut19,plusparK,plusyz]
                ·linarith only[Q,a7,bad62,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz]
              ·rcases plusparK with plusparK|plusparK
               ·linarith only[B,E,Q,a7,bad62,d4,h,plusaug2,plusaug26,plusaug29,plusaug33,pluscut19,pluscut3,pluscut4,plusparK,plusyz,w]
               ·linarith only[J,L,Q,a2,a7,bad62,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz,w]
              ·rcases plusparK with plusparK|plusparK
               ·rcases pluscut0 with pluscut0|pluscut0
                ·rcases pluscut38 with pluscut38|pluscut38
                 ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut3,pluscut38,r,w]
                 ·rcases pluscut12 with pluscut12|pluscut12
                  ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
                  ·linarith only[B,E,plusaug30,pluscut12,pluscut38,plusparK,plusyz]
                ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
               ·linarith only[Q,a7,bad62,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz,w]
            ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
             ·linarith only[Q,a7,bad62,d3,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,plusboost62,pluscut3,pluscut4,plusyz]
             ·linarith only[J,L,Q,a2,a7,bad62,d3,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,plusboost62,pluscut3,pluscut4,plusyz]
             ·linarith only[Q,a7,bad62,d3,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,plusboost62,pluscut3,pluscut4,plusyz]
          ·rcases pluscut19 with pluscut19|pluscut19
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[Q,V,a2,bad62,c2,d0,d1,d3,h,plusaug2,plusaug30,plusboost62,pluscut4,plusparA,plusred,plusyz,w]
             ·linarith only[plusboost62,plusparA]
             ·linarith only[J,L,Q,V,bad62,d3,d8,h,plusaug2,plusaug29,plusaug30,plusboost62,pluscut19,pluscut4,plusred,plusyz]
            ·linarith only[J,L,Q,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut19,pluscut4,plusparA,plusyz,w,y]
            ·linarith only[J,L,Q,V,a2,bad62,c2,d0,d1,d3,h,plusaug2,plusaug29,plusaug30,pluscut19,pluscut4,plusparA,w,y]
           ·rcases pluscut0 with pluscut0|pluscut0
            ·rcases pluscut38 with pluscut38|pluscut38
             ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut38,r,w,y]
             ·rcases pluscut12 with pluscut12|pluscut12
              ·rcases pluscut3 with pluscut3|pluscut3
               ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
               ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
              ·linarith only[B,E,bad62,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut38,plusyz,r,y]
            ·rcases plusparK with plusparK|plusparK
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,pluscut19,plusparK,plusyz]
              ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
              ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[Q,a7,bad62,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut4,plusparK,plusyz,y]
              ·rcases f with f|f|f
               ·linarith only[B,E,Q,V,a2,a7,bad62,c2,d0,d4,f,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut0,pluscut4,plusparK,plusyz,y]
               ·linarith only[B,E,Q,V,a2,a7,b3,bad62,c2,d0,d4,f,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut0,pluscut4,plusyz,w,y]
               ·linarith only[Q,V,a2,a7,bad62,c2,d0,d4,f,h,plusaug2,plusaug29,plusaug30,plusaug33,pluscut4,plusparK,plusyz,w,y]
              ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
               ·linarith only[plusaug29,plusboost63]
               ·linarith only[Q,a7,bad62,d4,h,plusaug2,plusaug30,plusaug33,plusboost63,pluscut4,plusparK,plusyz,w,y]
               ·linarith only[Q,a7,bad62,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut4,plusparK,plusyz,y]
               ·linarith only[Q,a7,bad62,d4,h,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut4,plusparK,plusyz,y]
         ·rcases pluscut0 with pluscut0|pluscut0
          ·rcases pluscut3 with pluscut3|pluscut3
           ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
           ·linarith only[J,L,bad62,d3,plusaug104,plusaug2,plusaug29,plusaug30,pluscut0,pluscut3,pluscut4,plusyz,r,t,w]
          ·rcases plusparK with plusparK|plusparK
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[V,bad62,d3,plusaug2,plusboost62,pluscut4,plusred,plusyz,r,t]
            ·rcases pluscut19 with pluscut19|pluscut19
             ·linarith only[bad62,plusaug2,plusaug26,plusaug29,plusboost62,pluscut0,pluscut19,pluscut4,r,t,y]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,pluscut19,plusparK,plusyz]
              ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
              ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
            ·linarith only[d3,plusaug26,plusboost62,plusparK]
           ·rcases a2 with a2|a2
            ·linarith only[J,L,a2,bad62,plusaug104,plusaug2,plusaug29,plusaug30,pluscut4,plusparK,plusyz,r,t,y]
            ·rcases pluscut3 with pluscut3|pluscut3
             ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[a7,bad62,d4,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz,t]
              ·linarith only[V,a2,a7,bad62,c2,d4,d5,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz,t,w]
              ·linarith only[a7,bad62,d4,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz,t,w]
       ·rcases pluscut0 with pluscut0|pluscut0
        ·rcases plusparK with plusparK|plusparK
         ·rcases pluscut38 with pluscut38|pluscut38
          ·linarith only[J,L,V,bad62,d3,h,plusaug104,plusaug2,plusaug26,plusaug29,pluscut0,pluscut38,plusred,r,w]
          ·rcases pluscut12 with pluscut12|pluscut12
           ·rcases pluscut19 with pluscut19|pluscut19
            ·linarith only[J,L,bad62,d3,h,plusaug105,plusaug2,plusaug29,plusaug30,pluscut12,pluscut19,plusyz,w,y]
            ·linarith only[B,E,plusaug104,plusaug26,pluscut16,pluscut19,plusparK,plusyz,r]
           ·linarith only[B,E,plusaug30,pluscut12,pluscut38,plusparK,plusyz]
         ·linarith only[J,L,bad62,h,plusaug2,plusaug29,plusaug30,pluscut0,plusparK,plusyz,r,y]
        ·rcases plusparK with plusparK|plusparK
         ·linarith only[B,E,d8,plusaug104,plusaug26,pluscut0,plusparK,r]
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·linarith only[B,C,E,V,bad62,d3,d8,h,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,pluscut0,plusred,plusyz]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[C,V,a7,bad62,h,plusaug104,plusaug2,plusaug30,plusaug33,plusboost63,plusparK,plusred,plusyz,r]
           ·linarith only[B,C,E,V,a7,bad62,d8,h,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut0,plusred,plusyz]
           ·linarith only[C,V,a7,bad62,h,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,plusparK,plusred,plusyz]
          ·linarith only[B,C,E,V,bad62,h,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,pluscut0,plusred,plusyz,w]
      ·rcases pluscut12 with pluscut12|pluscut12
       ·rcases pluscut3 with pluscut3|pluscut3
        ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
        ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·linarith only[B,C,E,V,bad62,d3,d8,h,plusaug105,plusaug2,plusaug29,plusaug30,plusaug33,pluscut12,plusred,plusyz]
        ·linarith only[B,C,E,V,a7,bad62,d8,h,plusaug105,plusaug2,plusaug29,plusaug30,plusaug33,pluscut12,plusred,plusyz,r]
        ·linarith only[B,C,E,V,bad62,h,plusaug105,plusaug2,plusaug29,plusaug30,plusaug33,pluscut12,plusred,plusyz,w]
    ·linarith only[plusaug2,plusred]
   ·rcases plusaug107 with plusaug107|plusaug107
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·linarith only[a7,plusaug2,plusaug30]
     ·rcases plusaug105 with plusaug105|plusaug105
      ·rcases pluscut29 with pluscut29|pluscut29
       ·rcases pluscut3 with pluscut3|pluscut3
        ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
        ·rcases pluscut12 with pluscut12|pluscut12
         ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
         ·rcases pluscut38 with pluscut38|pluscut38
          ·linarith only[V,bad62,c2,d5,h,p,plusaug105,plusaug107,plusaug2,plusaug26,plusaug29,pluscut29,pluscut3,pluscut38,plusyz,w]
          ·linarith only[B,E,bad62,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,pluscut38,plusyz,r]
       ·rcases b3 with b3|b3
        ·rcases c3 with c3|c3
         ·linarith only[Q,b3,c3,d6,e1]
         ·rcases a2 with a2|a2
          ·rcases pluscut19 with pluscut19|pluscut19
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[J,L,Q,V,b3,bad62,c2,c3,d0,d1,d3,d6,h,plusaug107,plusaug2,plusboost62,pluscut19,plusred,plusyz,w,y]
            ·linarith only[J,L,Q,b3,bad62,c3,d3,d6,h,plusaug107,plusaug2,plusaug29,plusaug30,plusboost62,pluscut19,pluscut29,plusred,plusyz,w]
            ·linarith only[J,L,Q,V,a2,b3,bad62,d3,h,plusaug107,plusaug2,plusaug29,plusaug30,plusboost62,pluscut19,plusred,plusyz]
           ·rcases pluscut3 with pluscut3|pluscut3
            ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
            ·rcases plusparK with plusparK|plusparK
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·rcases pluscut0 with pluscut0|pluscut0
               ·rcases pluscut38 with pluscut38|pluscut38
                ·linarith only[J,L,bad62,c3,d3,d6,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut29,pluscut38,plusred,r,w]
                ·linarith only[bad62,c3,d3,d6,h,plusaug2,plusaug29,plusaug30,pluscut29,pluscut38,plusred,plusyz,r,w]
               ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,pluscut19,plusparK,plusyz]
              ·linarith only[B,E,Q,a7,b3,bad62,c3,d4,d6,h,plusaug107,plusaug2,plusaug26,plusaug29,plusaug33,pluscut19,pluscut29,plusparK,plusred,plusyz,w]
              ·rcases pluscut0 with pluscut0|pluscut0
               ·rcases pluscut38 with pluscut38|pluscut38
                ·linarith only[J,L,bad62,c3,d3,d6,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut29,pluscut38,plusred,r,w]
                ·linarith only[bad62,c3,d3,d6,h,plusaug2,plusaug29,plusaug30,pluscut29,pluscut38,plusred,plusyz,r,w]
               ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[Q,a7,b3,bad62,d4,h,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusyz]
              ·linarith only[J,L,Q,a2,a7,b3,bad62,d4,h,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusyz,w]
              ·linarith only[Q,a7,b3,bad62,d4,h,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusyz,w]
          ·rcases pluscut0 with pluscut0|pluscut0
           ·rcases pluscut38 with pluscut38|pluscut38
            ·linarith only[J,L,bad62,c3,d3,d6,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut29,pluscut38,plusred,r,w]
            ·linarith only[bad62,c3,d3,d6,h,plusaug2,plusaug29,plusaug30,pluscut29,pluscut38,plusred,plusyz,r,w]
           ·rcases f with f|f|f
            ·linarith only[B,E,Q,V,a2,b3,bad62,c2,c3,d0,d3,d6,f,h,plusaug107,plusaug2,plusaug29,plusaug30,pluscut0,plusred,plusyz]
            ·rcases pluscut3 with pluscut3|pluscut3
             ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
             ·rcases pluscut19 with pluscut19|pluscut19
              ·linarith only[B,E,Q,V,a2,b3,bad62,c2,d0,d3,f,h,p,plusaug2,plusaug29,plusaug30,pluscut0,pluscut19,pluscut3,w]
              ·rcases plusparK with plusparK|plusparK
               ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,pluscut19,plusparK,plusyz]
                ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
                ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,pluscut19,plusparK,plusyz,w]
               ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                ·linarith only[Q,a7,b3,bad62,d4,h,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusyz]
                ·linarith only[Q,a2,a7,b3,bad62,c2,d0,d4,f,h,p,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusyz,w]
                ·linarith only[Q,a7,b3,bad62,d4,h,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut3,plusparK,plusyz,w]
            ·linarith only[Q,b3,c2,c3,d0,d6,f]
        ·rcases pluscut12 with pluscut12|pluscut12
         ·rcases pluscut3 with pluscut3|pluscut3
          ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
          ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
         ·rcases pluscut38 with pluscut38|pluscut38
          ·rcases pluscut4 with pluscut4|pluscut4
           ·linarith only[V,b3,bad62,d3,plusaug2,plusaug29,pluscut4,plusred,plusyz,r,t]
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·rcases pluscut0 with pluscut0|pluscut0
             ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut38,r,w,y]
             ·rcases plusparK with plusparK|plusparK
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·linarith only[plusaug29,plusboost62]
               ·linarith only[V,b3,bad62,d3,plusaug107,plusaug2,plusboost62,plusred,plusyz,r,t]
               ·rcases pluscut19 with pluscut19|pluscut19
                ·linarith only[bad62,plusaug2,plusaug26,plusaug29,plusboost62,pluscut0,pluscut19,pluscut4,r,t,y]
                ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,pluscut19,plusparK,plusyz]
               ·linarith only[d3,plusaug26,plusboost62,plusparK]
              ·linarith only[C,bad62,plusaug2,plusaug29,plusaug30,plusaug33,pluscut4,plusparK,plusyz,t,y]
            ·rcases pluscut0 with pluscut0|pluscut0
             ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut38,r,w,y]
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·linarith only[V,b3,bad62,d3,plusaug107,plusaug2,plusboost62,plusred,plusyz,r,t]
              ·rcases pluscut19 with pluscut19|pluscut19
               ·linarith only[bad62,plusaug2,plusaug26,plusaug29,plusboost62,pluscut0,pluscut19,pluscut4,r,t,y]
               ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                ·linarith only[plusaug29,plusboost63]
                ·linarith only[B,C,E,V,a7,b3,bad62,d4,plusaug107,plusaug2,plusaug33,plusboost62,plusboost63,pluscut19,plusred,plusyz,r,t,y]
                ·linarith only[B,C,E,a7,bad62,d4,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut0,pluscut19,pluscut4,plusyz,t,y]
                ·linarith only[B,C,E,V,a7,b3,bad62,d4,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut19,plusred,plusyz,t,y]
              ·rcases plusparK with plusparK|plusparK
               ·linarith only[d3,plusaug26,plusboost62,plusparK]
               ·linarith only[C,V,a7,b3,bad62,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,plusboost62,plusparK,plusred,plusyz,t]
            ·rcases pluscut0 with pluscut0|pluscut0
             ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug26,plusaug29,pluscut0,pluscut38,r,w,y]
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·linarith only[V,b3,bad62,d3,plusaug107,plusaug2,plusboost62,plusred,plusyz,r,t]
              ·rcases pluscut19 with pluscut19|pluscut19
               ·linarith only[bad62,plusaug2,plusaug26,plusaug29,plusboost62,pluscut0,pluscut19,pluscut4,r,t,y]
               ·rcases pluscut3 with pluscut3|pluscut3
                ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
                ·rcases plusaug104 with plusaug104|plusaug104
                 ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                  ·linarith only[plusaug29,plusboost63]
                  ·linarith only[bad62,plusaug2,plusboost62,plusboost63,pluscut3,pluscut4,plusyz,r,t]
                  ·linarith only[B,E,a7,bad62,d4,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut0,pluscut19,pluscut3,pluscut4,plusyz,t]
                  ·linarith only[a7,bad62,d3,d4,plusaug104,plusaug2,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusyz,t]
                 ·linarith only[B,C,E,V,b3,bad62,plusaug104,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut0,plusred,plusyz,t,w]
              ·rcases plusparK with plusparK|plusparK
               ·linarith only[d3,plusaug26,plusboost62,plusparK]
               ·linarith only[C,bad62,plusaug2,plusaug29,plusaug30,plusaug33,plusboost62,pluscut4,plusparK,plusyz,t,y]
          ·linarith only[B,E,bad62,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut38,plusyz,r,y]
      ·rcases pluscut12 with pluscut12|pluscut12
       ·rcases pluscut3 with pluscut3|pluscut3
        ·linarith only[plusaug2,plusaug26,pluscut3,plusyz,y]
        ·linarith only[J,L,bad62,d3,h,plusaug2,plusaug29,plusaug30,pluscut12,pluscut3,plusyz,r,w]
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·linarith only[B,C,E,bad62,d8,h,plusaug105,plusaug2,plusaug29,plusaug30,plusaug33,pluscut12,plusyz,y]
        ·linarith only[B,C,E,V,a7,bad62,d8,h,plusaug105,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut12,plusred,plusyz,r]
        ·linarith only[B,C,E,V,bad62,h,plusaug105,plusaug107,plusaug2,plusaug29,plusaug30,plusaug33,pluscut12,plusred,plusyz,w]
     ·linarith only[plusaug107,plusaug2,plusred]
    ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
     ·linarith only[plusaug29,plusboost62]
     ·rcases b3 with b3|b3
      ·rcases pluscut0 with pluscut0|pluscut0
       ·linarith only[J,L,bad62,d3,h,j,plusboost62,pluscut0,plusyz,r,w,y]
       ·rcases c3 with c3|c3
        ·linarith only[Q,b3,c3,d6,e1]
        ·linarith only[B,E,bad62,c2,c3,d0,d1,d6,d8,h,j,plusaug30,plusboost62,pluscut0,plusred,plusyz,r,y]
      ·linarith only[b3,bad62,d8,j,plusaug107,plusaug26,plusboost62,plusyz,r,t,y]
     ·rcases plusintD with plusintD|plusintD
      ·linarith only[j,plusaug26,plusboost62,plusintD,y]
      ·rcases plusparA with plusparA|plusparA|plusparA
       ·linarith only[plusboost62,plusparA]
       ·rcases b3 with b3|b3
        ·rcases plusaug105 with plusaug105|plusaug105
         ·rcases pluscut12 with pluscut12|pluscut12
          ·rcases plusaug104 with plusaug104|plusaug104
           ·rcases pluscut4 with pluscut4|pluscut4
            ·rcases c3 with c3|c3
             ·linarith only[Q,c3,d6,e1,plusaug107,pluscut4]
             ·rcases f with f|f|f
              ·linarith only[J,L,Q,bad62,c2,c3,d0,d3,d6,f,h,j,plusaug29,plusaug30,pluscut12,pluscut4,plusred,plusyz,w,y]
              ·rcases pluscut33 with pluscut33|pluscut33
               ·rcases pluscut3 with pluscut3|pluscut3
                ·linarith only[B,E,bad62,c2,c3,d6,h,j,plusaug29,plusaug30,pluscut16,pluscut3,pluscut33,plusred,plusyz,r]
                ·rcases pluscut29 with pluscut29|pluscut29
                 ·linarith only[B,E,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,pluscut16,pluscut29,pluscut3,plusyz,r]
                 ·linarith only[J,L,bad62,c3,d3,d6,h,j,plusaug29,pluscut12,pluscut29,plusred,plusyz,r,w]
               ·linarith only[J,L,d0,d3,f,j,p,plusaug26,pluscut12,pluscut33,w,y]
              ·linarith only[Q,c2,c3,d0,d6,f,plusaug107,pluscut4]
            ·linarith only[J,L,bad62,d3,j,plusaug104,plusaug29,pluscut12,pluscut4,plusyz,r,t,w,y]
           ·rcases pluscut3 with pluscut3|pluscut3
            ·rcases plusaug57 with plusaug57|plusaug57
             ·rcases pluscut19 with pluscut19|pluscut19
              ·linarith only[J,L,d3,j,plusaug26,plusaug57,pluscut12,pluscut19,pluscut3,w,y]
              ·rcases plusparK with plusparK|plusparK
               ·linarith only[B,E,plusaug104,plusaug26,pluscut16,pluscut19,plusparK,plusyz,r]
               ·linarith only[J,L,bad62,h,j,plusaug29,plusaug30,pluscut12,plusparK,plusyz,r,y]
             ·linarith only[B,E,bad62,h,plusaug105,plusaug29,plusaug30,plusaug57,pluscut16,pluscut3,plusintD,plusyz,y]
            ·rcases plusaug57 with plusaug57|plusaug57
             ·rcases plusparK with plusparK|plusparK
              ·rcases pluscut19 with pluscut19|pluscut19
               ·linarith only[J,L,bad62,d3,h,j,plusaug26,plusaug29,plusaug57,pluscut12,pluscut19,pluscut3,r,w]
               ·linarith only[B,E,plusaug104,plusaug26,pluscut16,pluscut19,plusparK,plusyz,r]
              ·linarith only[J,L,bad62,h,j,plusaug29,plusaug30,pluscut12,pluscut3,plusparK,plusyz,r]
             ·linarith only[J,L,bad62,d3,h,j,plusaug105,plusaug29,plusaug30,plusaug57,pluscut12,pluscut3,plusyz,w]
          ·rcases pluscut29 with pluscut29|pluscut29
           ·rcases f with f|f|f
            ·linarith only[B,E,bad62,c2,d0,f,h,p,plusaug105,plusaug29,plusaug30,pluscut12,pluscut29,plusintD,plusparA,plusyz,y]
            ·linarith only[B,E,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,pluscut12,pluscut29,plusyz,r,y]
            ·linarith only[B,E,Q,b3,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,pluscut12,pluscut29,plusyz,r,y]
           ·rcases c3 with c3|c3
            ·linarith only[Q,b3,c3,d6,e1]
            ·rcases pluscut0 with pluscut0|pluscut0
             ·rcases pluscut38 with pluscut38|pluscut38
              ·linarith only[J,L,bad62,c3,d3,d6,h,j,plusaug26,plusaug29,pluscut0,pluscut29,pluscut38,plusred,r,w]
              ·linarith only[B,E,bad62,c3,d6,h,j,plusaug29,plusaug30,pluscut12,pluscut29,pluscut38,plusred,plusyz,r]
             ·rcases a2 with a2|a2
              ·rcases pluscut4 with pluscut4|pluscut4
               ·rcases pluscut3 with pluscut3|pluscut3
                ·linarith only[J,L,a2,c2,c3,d5,d6,plusaug26,pluscut29,pluscut3,plusintD,plusred,plusyz,w,y]
                ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                 ·rcases plusparK with plusparK|plusparK
                  ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,plusparA,plusparK]
                  ·linarith only[Q,a7,bad62,d4,h,j,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz]
                 ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                  ·linarith only[plusaug29,plusboost63]
                  ·linarith only[Q,a7,bad62,d4,h,j,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparA,plusyz,w]
                  ·linarith only[B,E,Q,a7,bad62,d4,h,j,plusaug29,plusaug30,plusaug33,plusboost63,pluscut0,pluscut3,pluscut4,plusparA,plusyz]
                  ·linarith only[Q,a7,bad62,d4,h,j,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparA,plusyz]
                 ·rcases plusparK with plusparK|plusparK
                  ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,plusparA,plusparK,w]
                  ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                   ·linarith only[plusaug29,plusboost63]
                   ·linarith only[Q,a7,bad62,d4,h,j,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparK,plusyz,w]
                   ·linarith only[Q,a7,bad62,d4,h,j,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparK,plusyz]
                   ·linarith only[Q,a7,bad62,d4,h,j,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparK,plusyz]
               ·rcases pluscut3 with pluscut3|pluscut3
                ·linarith only[J,L,a2,c2,c3,d5,d6,plusaug26,pluscut29,pluscut3,plusintD,plusred,plusyz,w,y]
                ·rcases plusparK2 with plusparK2|plusparK2
                 ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                  ·rcases plusparK with plusparK|plusparK
                   ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,plusparA,plusparK]
                   ·linarith only[C,bad62,j,plusaug29,plusaug30,plusaug33,pluscut3,pluscut4,plusparK,plusyz,t]
                  ·rcases plusparK with plusparK|plusparK
                   ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,plusparA,plusparK,w]
                   ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                    ·linarith only[plusaug29,plusboost63]
                    ·linarith only[bad62,j,plusboost63,pluscut3,pluscut4,plusparA,plusyz,r,t]
                    ·linarith only[C,a7,bad62,j,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparA,plusparK,plusyz,t]
                    ·rcases plusaug104 with plusaug104|plusaug104
                     ·linarith only[J,L,a2,a7,bad62,d4,j,plusaug104,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparK,plusyz,t]
                     ·linarith only[B,C,E,a7,plusaug104,plusaug26,plusaug33,plusboost63,pluscut0,plusparA,plusparK2]
                  ·rcases plusparK with plusparK|plusparK
                   ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,plusparA,plusparK,w]
                   ·rcases plusaug104 with plusaug104|plusaug104
                    ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
                     ·linarith only[plusaug29,plusboost63]
                     ·linarith only[J,L,a2,bad62,j,plusaug104,plusaug30,plusboost63,pluscut3,pluscut4,plusparK,plusyz,r,t]
                     ·linarith only[a7,bad62,d4,j,plusaug104,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparK,plusyz,t]
                     ·linarith only[a7,bad62,d4,j,plusaug104,plusaug29,plusaug30,plusaug33,plusboost63,pluscut3,pluscut4,plusparK,plusyz,t]
                    ·linarith only[B,C,E,plusaug104,plusaug26,plusaug33,pluscut0,plusparA,plusparK2,w]
                 ·linarith only[J,L,a2,bad62,c3,d6,h,j,plusaug29,plusaug30,pluscut29,plusparK2,plusred,plusyz,r]
              ·linarith only[a2,plusaug107,pluscut29]
         ·rcases plusparK with plusparK|plusparK
          ·linarith only[B,E,plusaug105,plusaug26,pluscut16,plusparA,plusparK,r]
          ·rcases pluscut29 with pluscut29|pluscut29
           ·rcases f with f|f|f
            ·rcases pluscut12 with pluscut12|pluscut12
             ·linarith only[J,L,bad62,h,j,plusaug29,plusaug30,pluscut12,plusparK,plusyz,r,y]
             ·linarith only[B,E,bad62,c2,d0,f,h,p,plusaug29,plusaug30,pluscut12,pluscut29,plusintD,plusparA,plusyz,r,y]
            ·linarith only[bad62,c2,d0,d9,f,h,j,p,plusaug105,plusaug26,plusaug29,pluscut29,plusyz,r,y]
            ·linarith only[Q,b3,bad62,c2,d0,d9,f,h,j,p,plusaug105,plusaug26,plusaug29,pluscut29,plusyz,r,y]
           ·rcases c3 with c3|c3
            ·linarith only[Q,b3,c3,d6,e1]
            ·rcases a2 with a2|a2
             ·linarith only[J,L,a2,bad62,c3,d6,h,j,plusaug105,plusaug26,plusaug29,pluscut29,plusparA,plusred,plusyz,r]
             ·linarith only[Q,a2,b3,plusaug105,pluscut29]
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug105 with plusaug105|plusaug105
          ·rcases pluscut12 with pluscut12|pluscut12
           ·linarith only[J,L,b3,bad62,d3,j,plusaug105,plusaug107,plusaug29,pluscut12,plusyz,r,t,w,y]
           ·rcases pluscut38 with pluscut38|pluscut38
            ·rcases plusaug104 with plusaug104|plusaug104
             ·rcases pluscut0 with pluscut0|pluscut0
              ·linarith only[J,L,b3,bad62,d3,j,plusaug104,plusaug107,plusaug26,plusaug29,pluscut0,pluscut38,r,t,w,y]
              ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
               ·linarith only[B,E,a7,d4,plusaug30,plusaug33,pluscut0,plusparA,plusparK]
               ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,plusparA,plusparK,w]
               ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut0,plusparA,plusparK,w]
             ·linarith only[b3,bad62,plusaug104,plusaug107,plusaug26,plusaug29,pluscut38,plusintD,plusparA,plusparK,r,t]
            ·linarith only[B,E,plusaug30,pluscut12,pluscut38,plusparK,plusyz]
          ·linarith only[B,E,plusaug105,plusaug26,pluscut16,plusparA,plusparK,r]
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·linarith only[C,b3,bad62,j,plusaug107,plusaug29,plusaug30,plusaug33,plusparK,plusyz,t,y]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[b3,bad62,plusaug107,plusboost63,plusintD,plusyz,r,t]
           ·linarith only[C,a7,b3,bad62,plusaug107,plusaug29,plusaug30,plusaug33,plusboost63,plusintD,plusparK,plusyz,t]
           ·linarith only[C,a7,b3,bad62,plusaug107,plusaug29,plusaug30,plusaug33,plusboost63,plusintD,plusyz,t]
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·linarith only[plusaug29,plusboost63]
           ·linarith only[b3,bad62,plusaug107,plusboost63,plusintD,plusyz,r,t]
           ·linarith only[C,b3,bad62,j,plusaug107,plusaug29,plusaug30,plusaug33,plusboost63,plusparK,plusyz,t,y]
           ·linarith only[C,b3,bad62,j,plusaug107,plusaug29,plusaug30,plusaug33,plusboost63,plusparK,plusyz,t,y]
       ·rcases c3 with c3|c3
        ·linarith only[bad62,c3,d6,e1,h,plusaug107,plusaug29,plusintD,plusparA,r]
        ·linarith only[bad62,c2,c3,d0,d1,d3,d6,h,j,plusaug26,plusaug29,plusintD,plusparA,plusred,r,w,y]
     ·rcases plusparK with plusparK|plusparK
      ·linarith only[d3,plusaug26,plusboost62,plusparK]
      ·rcases pluscut12 with pluscut12|pluscut12
       ·linarith only[J,L,bad62,h,j,plusaug29,plusaug30,pluscut12,plusparK,plusyz,r,y]
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·rcases b3 with b3|b3
         ·rcases pluscut29 with pluscut29|pluscut29
          ·rcases f with f|f|f
           ·linarith only[C,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,plusaug33,pluscut29,plusparK,plusyz,y]
           ·linarith only[B,C,E,a7,bad62,c2,d0,d4,f,h,j,p,plusaug29,plusaug30,plusaug33,pluscut12,pluscut29,plusyz,y]
           ·linarith only[B,C,E,Q,b3,bad62,c2,d0,f,h,j,p,plusaug107,plusaug29,plusaug30,plusaug33,pluscut12,pluscut29,plusyz,y]
          ·rcases c3 with c3|c3
           ·linarith only[Q,b3,c3,d6,e1]
           ·rcases pluscut4 with pluscut4|pluscut4
            ·linarith only[Q,a7,bad62,c3,d4,d6,d8,h,j,plusaug29,plusaug30,plusaug33,pluscut29,pluscut4,plusparK,plusred,plusyz]
            ·linarith only[C,a7,bad62,c3,d4,d6,d8,j,plusaug29,plusaug30,plusaug33,pluscut29,pluscut4,plusparK,plusred,plusyz,t]
         ·linarith only[C,b3,bad62,j,plusaug107,plusaug29,plusaug30,plusaug33,plusparK,plusyz,t,y]
        ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
         ·rcases b3 with b3|b3
          ·rcases c3 with c3|c3
           ·linarith only[Q,b3,c3,d6,e1]
           ·rcases a2 with a2|a2
            ·rcases pluscut4 with pluscut4|pluscut4
             ·linarith only[J,L,Q,a2,a7,bad62,d4,h,j,plusaug29,plusaug30,plusaug33,plusboost62,pluscut4,plusparK,plusyz,y]
             ·rcases plusparK2 with plusparK2|plusparK2
              ·rcases pluscut19 with pluscut19|pluscut19
               ·rcases plusaug104 with plusaug104|plusaug104
                ·linarith only[J,L,bad62,d8,j,plusaug104,plusaug29,plusaug30,pluscut19,pluscut4,plusparK,plusyz,t,y]
                ·rcases pluscut0 with pluscut0|pluscut0
                 ·rcases plusaug105 with plusaug105|plusaug105
                  ·linarith only[J,L,bad62,h,j,plusaug105,plusaug29,plusaug30,pluscut0,pluscut19,plusparK,plusyz,y]
                  ·linarith only[B,C,E,d7,plusadv14,plusaug105,plusaug26,plusaug33,plusboost62,pluscut12,plusparK2]
                 ·linarith only[B,C,E,bad62,d7,j,plusadv14,plusaug104,plusaug29,plusaug33,plusboost62,pluscut0,pluscut19,pluscut4,plusparK2,t,y]
               ·rcases plusaug104 with plusaug104|plusaug104
                ·linarith only[J,L,a2,a7,bad62,d4,j,plusaug104,plusaug29,plusaug30,plusaug33,plusboost62,pluscut4,plusparK,plusyz,t,y]
                ·rcases pluscut29 with pluscut29|pluscut29
                 ·rcases f with f|f|f
                  ·linarith only[B,E,c2,d0,f,j,p,plusaug30,pluscut12,pluscut19,pluscut29,plusparK2,plusyz,y]
                  ·linarith only[B,E,c2,d0,f,j,p,plusaug30,pluscut12,pluscut29,plusparK2,y]
                  ·linarith only[Q,b3,c2,c3,d0,d6,f]
                 ·linarith only[B,C,E,a7,bad62,c3,d6,h,j,plusaug104,plusaug26,plusaug29,plusaug33,plusboost62,pluscut19,pluscut29,plusparK2,plusred,plusyz]
              ·linarith only[C,J,L,a2,a7,bad62,h,j,plusaug29,plusaug30,plusaug33,plusboost62,plusparK2,plusyz,y]
            ·rcases pluscut29 with pluscut29|pluscut29
             ·rcases f with f|f|f
              ·linarith only[Q,a2,b3,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,plusparK,plusyz,y]
              ·linarith only[B,C,E,a7,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,plusaug33,plusboost62,pluscut12,pluscut29,plusyz,y]
              ·linarith only[Q,b3,c2,c3,d0,d6,f]
             ·linarith only[a2,plusaug107,pluscut29]
          ·linarith only[C,b3,bad62,j,plusadv14,plusaug107,plusaug29,plusaug30,plusaug33,plusboost62,plusparK,plusyz,t,y]
         ·rcases pluscut4 with pluscut4|pluscut4
          ·linarith only[Q,a7,bad62,d4,d8,h,j,plusadv14,plusaug29,plusaug30,plusaug33,pluscut4,plusparK,plusyz,y]
          ·rcases pluscut0 with pluscut0|pluscut0
           ·linarith only[C,J,L,a7,bad62,h,j,plusadv14,plusaug29,plusaug30,plusaug33,pluscut0,plusparK,plusyz,y]
           ·rcases plusaug104 with plusaug104|plusaug104
            ·linarith only[a7,bad62,d4,d8,j,plusadv14,plusaug104,plusaug29,plusaug30,plusaug33,pluscut4,plusparK,plusyz,t,y]
            ·linarith only[B,C,E,a7,bad62,d8,j,plusadv14,plusaug104,plusaug29,plusaug30,plusaug33,pluscut0,pluscut4,plusyz,t,y]
         ·rcases plusparK2 with plusparK2|plusparK2
          ·linarith only[a7,d8,plusadv14,plusaug26,plusboost62,plusparK2]
          ·rcases a2 with a2|a2
           ·linarith only[C,J,L,a2,a7,bad62,h,j,plusaug29,plusaug30,plusaug33,plusboost62,plusparK2,plusyz,y]
           ·rcases pluscut29 with pluscut29|pluscut29
            ·linarith only[C,a7,bad62,c2,d5,d8,h,j,p,plusaug29,plusaug30,plusaug33,plusboost62,pluscut29,plusparK2,plusyz,y]
            ·linarith only[a2,plusaug107,pluscut29]
         ·rcases b3 with b3|b3
          ·rcases c3 with c3|c3
           ·linarith only[Q,b3,c3,d6,e1]
           ·rcases a2 with a2|a2
            ·rcases pluscut4 with pluscut4|pluscut4
             ·linarith only[J,L,Q,a2,a7,bad62,d4,h,j,plusaug29,plusaug30,plusaug33,plusboost62,pluscut4,plusparK,plusyz,y]
             ·rcases plusparK2 with plusparK2|plusparK2
              ·rcases pluscut19 with pluscut19|pluscut19
               ·rcases plusaug104 with plusaug104|plusaug104
                ·linarith only[J,L,bad62,d8,j,plusaug104,plusaug29,plusaug30,pluscut19,pluscut4,plusparK,plusyz,t,y]
                ·rcases pluscut0 with pluscut0|pluscut0
                 ·rcases plusaug105 with plusaug105|plusaug105
                  ·linarith only[J,L,bad62,h,j,plusaug105,plusaug29,plusaug30,pluscut0,pluscut19,plusparK,plusyz,y]
                  ·linarith only[B,C,E,d7,plusadv14,plusaug105,plusaug26,plusaug33,plusboost62,pluscut12,plusparK2]
                 ·linarith only[B,C,E,bad62,d7,j,plusadv14,plusaug104,plusaug29,plusaug33,plusboost62,pluscut0,pluscut19,pluscut4,plusparK2,t,y]
               ·rcases plusaug104 with plusaug104|plusaug104
                ·linarith only[J,L,a2,a7,bad62,d4,j,plusaug104,plusaug29,plusaug30,plusaug33,plusboost62,pluscut4,plusparK,plusyz,t,y]
                ·rcases pluscut29 with pluscut29|pluscut29
                 ·rcases f with f|f|f
                  ·linarith only[B,E,c2,d0,f,j,p,plusaug30,pluscut12,pluscut19,pluscut29,plusparK2,plusyz,y]
                  ·linarith only[B,E,c2,d0,f,j,p,plusaug30,pluscut12,pluscut29,plusparK2,y]
                  ·linarith only[Q,b3,c2,c3,d0,d6,f]
                 ·linarith only[B,C,E,a7,bad62,c3,d6,h,j,plusaug104,plusaug26,plusaug29,plusaug33,plusboost62,pluscut19,pluscut29,plusparK2,plusred,plusyz]
              ·linarith only[C,J,L,a2,a7,bad62,h,j,plusaug29,plusaug30,plusaug33,plusboost62,plusparK2,plusyz,y]
            ·rcases pluscut29 with pluscut29|pluscut29
             ·rcases f with f|f|f
              ·linarith only[Q,a2,b3,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,plusparK,plusyz,y]
              ·linarith only[B,C,E,a7,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,plusaug33,plusboost62,pluscut12,pluscut29,plusyz,y]
              ·linarith only[Q,b3,c2,c3,d0,d6,f]
             ·linarith only[a2,plusaug107,pluscut29]
          ·linarith only[C,b3,bad62,j,plusadv14,plusaug107,plusaug29,plusaug30,plusaug33,plusboost62,plusparK,plusyz,t,y]
        ·rcases b3 with b3|b3
         ·rcases pluscut0 with pluscut0|pluscut0
          ·rcases plusaug105 with plusaug105|plusaug105
           ·rcases c3 with c3|c3
            ·linarith only[Q,b3,c3,d6,e1]
            ·rcases pluscut29 with pluscut29|pluscut29
             ·rcases f with f|f|f
              ·linarith only[bad62,c2,d0,f,h,j,p,plusaug105,plusaug29,plusaug30,pluscut29,plusparK,plusyz,y]
              ·linarith only[B,E,bad62,c2,d0,f,h,j,p,plusaug29,plusaug30,pluscut12,pluscut29,plusyz,r,y]
              ·linarith only[Q,b3,c2,c3,d0,d6,f]
             ·linarith only[J,L,bad62,c3,d6,h,j,plusaug29,plusaug30,pluscut0,pluscut29,plusparK,plusred,plusyz,r]
           ·linarith only[B,C,E,bad62,d8,h,j,plusaug105,plusaug29,plusaug30,plusaug33,plusboost62,pluscut12,plusyz,y]
          ·rcases pluscut29 with pluscut29|pluscut29
           ·linarith only[B,C,E,bad62,c2,d5,d8,h,j,p,plusaug29,plusaug30,plusaug33,plusboost62,pluscut0,pluscut29,plusyz,y]
           ·rcases c3 with c3|c3
            ·linarith only[Q,b3,c3,d6,e1]
            ·rcases a2 with a2|a2
             ·rcases plusaug104 with plusaug104|plusaug104
              ·rcases pluscut4 with pluscut4|pluscut4
               ·linarith only[J,L,Q,a2,a7,bad62,c3,d4,d6,h,j,plusaug29,plusaug30,plusaug33,plusboost62,pluscut29,pluscut4,plusparK,plusred,plusyz]
               ·linarith only[J,L,a2,a7,bad62,c3,d4,d6,j,plusaug104,plusaug29,plusaug30,plusaug33,plusboost62,pluscut29,pluscut4,plusparK,plusred,plusyz,t]
              ·linarith only[B,C,E,bad62,c3,d6,d8,h,j,plusaug104,plusaug29,plusaug30,plusaug33,plusboost62,pluscut0,pluscut29,plusred,plusyz]
             ·linarith only[a2,plusaug107,pluscut29]
         ·linarith only[C,b3,bad62,j,plusaug107,plusaug29,plusaug30,plusaug33,plusboost62,plusparK,plusyz,t,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤1*k+1*d+2*(a%2)+3*i-2*b+1*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree66eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - r26;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - red;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
