import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67EbFlat {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (a5:0≤ -g∨0≤ -yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e1:0≤ a-o+2*R-T-2*g+uu)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (u:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug104:0≤ -(R-T)+(0)∨0≤ (R-T)-(2))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug18:0≤ -2*a-4*R-2*yr-l+o+2*g)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug57:0≤ -(R)+(1)∨0≤ (R)-(2))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(R-T-rA)∨0≤ (R-T-rA)-(0))
 (pluscut1:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (pluscut10:0≤ (0)-(2*g-1*uu)∨0≤ (2*g-1*uu)-(2))
 (pluscut12:0≤ (0)-(v)∨0≤ (v)-(1))
 (pluscut15:0≤ (0)-(R-T-rA)∨0≤ (R-T-rA)-(4))
 (pluscut16:0≤ (-1)-(v)∨0≤ (v)-(0))
 (pluscut19:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut20:0≤ (0)-(yr)∨0≤ (yr)-(4))
 (pluscut25:0≤ (-4)-(yy-1*g+yr)∨0≤ (yy-1*g+yr)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusyz:0≤ z):
 0≤14*k-9*l+12*s+10*a+8*d-11*o+24*z+24*i-12*b+12*H+12*v:=by
 by_contra! bad62
 rcases pluscut0 with pluscut0|pluscut0
 ·rcases pluscut20 with pluscut20|pluscut20
  ·rcases plusparK with plusparK|plusparK
   ·rcases pluscut1 with pluscut1|pluscut1
    ·rcases pluscut10 with pluscut10|pluscut10
     ·rcases plusaug57 with plusaug57|plusaug57
      ·rcases f with f|f|f
       ·linarith only[J,L,Q,bad62,d0,d2,d3,f,h,j,plusaug26,plusaug29,plusaug57,pluscut0,pluscut1,pluscut10,plusyz,w]
       ·linarith only[J,L,Q,bad62,d0,d2,d3,d9,f,h,j,p,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,w]
       ·linarith only[J,L,Q,a9,bad62,d0,d2,d3,d9,f,h,j,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,w]
      ·linarith only[J,Q,b1,bad62,d0,d2,d3,d8,h,j,plusaug26,plusaug29,plusaug57,pluscut0,pluscut10,plusyz,w]
     ·linarith only[J,Q,b1,bad62,d0,d3,e1,h,j,plusaug14,plusaug26,plusaug29,pluscut0,pluscut10,plusyz,w,y]
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·linarith only[a7,d3,plusaug2,plusparK,w]
     ·rcases c4 with c4|c4
      ·linarith only[c4,d8,plusaug2,plusaug26,y]
      ·rcases plusaug55 with plusaug55|plusaug55
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
        ·linarith only[B,E,a9,c2,d5,plusaug2,plusaug26,pluscut1,pluscut20,plusparA,plusparK,w,y]
        ·linarith only[G,J,Q,b1,bad62,c4,d0,d1,h,plusaug2,plusaug26,plusaug29,plusaug55,pluscut0,plusparA,w]
       ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
     ·linarith only[B,E,c2,d5,plusaug14,plusaug2,plusaug26,pluscut1,pluscut20,plusparK,w]
   ·rcases rowX63 with rowX63|rowX63
    ·rcases plusintI with plusintI|plusintI
     ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
      ·linarith only[plusaug29,plusboost62]
      ·linarith only[G,J,Q,V,rowX63,b1,bad62,c2,d0,d9,h,j,plusboost62,pluscut0,pluscut20,plusintI,plusyz,u]
      ·rcases plusparA with plusparA|plusparA|plusparA
       ·linarith only[plusboost62,plusparA]
       ·rcases c4 with c4|c4
        ·linarith only[c4,j,plusintI,plusparA,y]
        ·rcases plusaug55 with plusaug55|plusaug55
         ·linarith only[J,Q,a9,b1,bad62,c2,c4,d0,d1,h,plusaug29,plusaug55,pluscut0,pluscut20,plusintI,plusparA,plusyz]
         ·linarith only[J,Q,b1,bad62,c4,d0,d3,h,j,plusaug29,plusaug55,pluscut0,plusparA,plusparK,plusyz,w]
       ·linarith only[J,bad62,d0,d1,d9,j,plusaug29,plusboost62,plusintI,plusparA,u,y]
      ·linarith only[J,Q,rowX63,bad62,c2,d0,d3,d5,d8,d9,h,j,plusaug29,plusboost62,pluscut0,pluscut20,plusintI,plusyz]
     ·rcases pluscut25 with pluscut25|pluscut25
      ·linarith only[J,Q,b1,bad62,c2,d0,d8,h,j,p,plusaug14,plusaug26,plusaug29,pluscut0,pluscut25,plusparK,plusyz]
      ·rcases f with f|f|f
       ·linarith only[J,Q,V,bad62,c2,d0,d3,d8,f,h,j,plusaug14,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[a7,plusaug2,plusintI]
        ·linarith only[G,J,Q,V,a9,bad62,c2,d0,f,h,p,plusaug2,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y]
        ·linarith only[J,Q,bad62,c2,d0,d9,f,h,j,plusaug2,plusaug29,pluscut0,pluscut20,pluscut25,plusintI,plusparK,plusyz,y]
       ·linarith only[J,Q,V,a9,bad62,c2,d0,d3,f,h,j,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y]
    ·rcases c4 with c4|c4
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·linarith only[a7,c4,d8,j,plusaug2,y]
      ·linarith only[c4,d8,plusaug2,plusaug26,y]
      ·rcases f with f|f|f
       ·linarith only[J,Q,bad62,c2,c4,d0,d8,f,h,j,plusaug2,plusaug29,pluscut0,pluscut20,plusparK,plusyz,y]
       ·linarith only[J,Q,bad62,c2,c4,d0,d8,f,h,j,p,plusaug2,plusaug29,pluscut0,pluscut20,plusparK,plusyz,y]
       ·linarith only[J,Q,bad62,c2,c4,d0,d9,f,h,j,plusaug2,plusaug29,pluscut0,pluscut20,plusparK,plusyz,y]
     ·rcases plusintI with plusintI|plusintI
      ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
       ·linarith only[plusaug29,plusboost62]
       ·linarith only[J,Q,a9,b1,bad62,c2,c4,d0,d1,d8,h,plusboost62,pluscut0,pluscut20,plusintI,plusparK,plusyz]
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·linarith only[plusboost62,plusparA]
        ·rcases plusaug55 with plusaug55|plusaug55
         ·linarith only[J,Q,rowX63,a7,b1,bad62,c2,c4,d0,d1,d5,h,plusaug29,plusaug55,pluscut0,pluscut20,plusintI,plusparA,plusyz]
         ·linarith only[J,Q,b1,bad62,c4,d0,d3,h,j,plusaug29,plusaug55,pluscut0,plusparA,plusparK,plusyz,w]
        ·linarith only[J,bad62,c4,d0,d1,j,plusaug29,plusboost62,plusintI,plusparA,plusparK,u]
       ·linarith only[J,Q,a9,bad62,c2,c4,d0,d3,d5,d8,h,j,plusaug29,plusboost62,pluscut0,pluscut20,plusintI,plusyz]
      ·rcases f with f|f|f
       ·linarith only[J,Q,V,bad62,c2,c4,d0,d3,d8,e0,f,h,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz]
       ·linarith only[G,J,Q,rowX63,a7,bad62,c2,c4,d0,d5,f,h,p,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y]
       ·linarith only[J,Q,rowX63,a7,bad62,c2,c4,d0,d3,d9,f,h,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y]
  ·rcases pluscut1 with pluscut1|pluscut1
   ·rcases plusparA with plusparA|plusparA|plusparA
    ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
     ·linarith only[plusaug29,plusboost62]
     ·linarith only[J,L,Q,b1,bad62,d0,d3,d5,d8,h,j,plusaug26,plusboost62,pluscut0,pluscut1,plusyz,w]
     ·linarith only[plusboost62,plusparA]
     ·linarith only[J,L,Q,b1,bad62,d0,d3,d5,d8,h,j,plusaug26,plusaug29,plusboost62,pluscut0,pluscut1,plusyz]
    ·linarith only[J,L,Q,b1,bad62,d0,d3,d5,h,j,plusaug26,plusaug29,pluscut0,pluscut1,plusparA,plusyz,w]
    ·linarith only[J,L,Q,bad62,d0,d3,d8,h,j,plusaug14,plusaug26,plusaug29,pluscut0,pluscut1,plusparA,u,w]
   ·rcases rowX63 with rowX63|rowX63
    ·rcases plusaug107 with plusaug107|plusaug107
     ·rcases a5 with a5|a5
      ·linarith only[B,G,Q,rowX63,a5,bad62,d0,d3,h,plusaug18,plusaug26,plusaug29,pluscut0,pluscut1,pluscut20,plusyz,w]
      ·linarith only[B,G,Q,rowX63,a5,bad62,d0,d3,h,plusaug107,plusaug18,plusaug26,plusaug29,pluscut0,pluscut1,pluscut20,plusyz,w]
     ·rcases plusparK with plusparK|plusparK
      ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
         ·linarith only[B,E,a7,d3,d4,plusaug33,pluscut1,plusparA,plusparK,w]
         ·rcases c4 with c4|c4
          ·linarith only[G,c4,j,plusaug26,plusaug55,plusparK,w,y]
          ·rcases pluscut16 with pluscut16|pluscut16
           ·linarith only[G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w]
           ·linarith only[B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w]
        ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
       ·rcases plusaug55 with plusaug55|plusaug55
        ·linarith only[a7,d4,plusaug26,plusaug33,plusaug55,plusparK,w]
        ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
         ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w]
         ·rcases c4 with c4|c4
          ·linarith only[G,c4,j,plusaug26,plusaug55,plusparK,w,y]
          ·rcases pluscut16 with pluscut16|pluscut16
           ·linarith only[G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w]
           ·linarith only[B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w]
        ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
      ·rcases plusintI with plusintI|plusintI
       ·rcases pluscut12 with pluscut12|pluscut12
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·rcases a2 with a2|a2
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·linarith only[plusaug29,plusboost62]
           ·linarith only[J,L,Q,a2,bad62,d0,d1,d9,h,plusboost62,pluscut0,pluscut12,plusintI,plusparA,plusyz,u]
           ·linarith only[plusboost62,plusparA]
           ·linarith only[J,L,Q,a2,d3,h,plusboost62,pluscut0,pluscut12,plusintI,plusparA]
          ·linarith only[a2,pluscut20]
         ·rcases c4 with c4|c4
          ·linarith only[c4,j,plusintI,plusparA,y]
          ·rcases pluscut16 with pluscut16|pluscut16
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[J,bad62,c4,d0,d1,d5,j,plusaug29,plusaug35,pluscut16,plusintI,plusparA,plusyz]
            ·linarith only[G,J,Q,b1,bad62,d0,d3,d5,h,j,plusaug29,plusaug35,pluscut0,plusintI,plusparA,plusyz]
           ·linarith only[B,G,J,b1,bad62,c4,d0,j,plusaug29,pluscut1,pluscut16,plusparA,plusparK,plusyz,w]
         ·linarith only[G,J,Q,bad62,d0,d1,d8,d9,h,j,plusaug29,pluscut0,plusintI,plusparA,u,w]
        ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
         ·linarith only[plusaug29,plusboost62]
         ·linarith only[B,G,J,b1,bad62,d0,d8,d9,j,plusboost62,pluscut1,pluscut12,plusparK,plusyz,w]
         ·linarith only[B,G,J,b1,bad62,d0,d9,j,plusaug29,plusboost62,pluscut1,pluscut12,plusparK,plusyz,w]
         ·linarith only[J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz]
       ·rcases a2 with a2|a2
        ·rcases f with f|f|f
         ·linarith only[J,L,Q,a2,bad62,d0,d8,f,h,j,plusaug29,pluscut0,plusintI,plusparK,plusyz,y]
         ·linarith only[J,L,Q,a2,bad62,d0,d8,f,h,j,p,plusaug29,pluscut0,plusintI,plusparK,plusyz,y]
         ·linarith only[J,L,Q,a2,bad62,d0,d9,f,h,j,p,plusaug107,plusaug29,pluscut0,plusintI,plusparK,plusyz,y]
        ·linarith only[a2,pluscut20]
    ·rcases plusaug75 with plusaug75|plusaug75
     ·rcases plusparK with plusparK|plusparK
      ·rcases plusaug55 with plusaug55|plusaug55
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
         ·linarith only[B,E,a7,d3,d4,plusaug33,pluscut1,plusparA,plusparK,w]
         ·rcases c4 with c4|c4
          ·linarith only[G,c4,j,plusaug26,plusaug55,plusparK,w,y]
          ·rcases pluscut16 with pluscut16|pluscut16
           ·linarith only[G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w]
           ·linarith only[B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w]
        ·linarith only[a7,d4,plusaug26,plusaug33,plusaug55,plusparK,w]
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
         ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w]
         ·rcases c4 with c4|c4
          ·linarith only[G,c4,j,plusaug26,plusaug55,plusparK,w,y]
          ·rcases pluscut16 with pluscut16|pluscut16
           ·linarith only[G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w]
           ·linarith only[B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w]
       ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
      ·rcases a2 with a2|a2
       ·rcases c5 with c5|c5
        ·rcases plusaug107 with plusaug107|plusaug107
         ·linarith only[G,J,L,Q,a2,b1,bad62,c5,d0,d8,d9,h,j,plusaug107,plusaug29,plusparK,plusyz,w]
         ·rcases pluscut25 with pluscut25|pluscut25
          ·linarith only[B,J,Q,b1,bad62,c2,d0,d8,h,j,p,plusaug14,plusaug26,plusaug29,pluscut0,pluscut1,pluscut25,plusyz]
          ·rcases plusintI with plusintI|plusintI
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases plusaug56 with plusaug56|plusaug56
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·rcases pluscut12 with pluscut12|pluscut12
               ·linarith only[J,L,a2,bad62,d0,d1,d9,plusaug56,plusboost62,pluscut12,plusintI,plusparA,plusyz,u]
               ·linarith only[B,G,J,b1,bad62,d0,d8,d9,j,plusboost62,pluscut1,pluscut12,plusparK,plusyz,w]
              ·linarith only[plusboost62,plusparA]
              ·linarith only[J,L,a2,d3,plusaug56,plusboost62,plusintI,plusparA]
             ·linarith only[B,Q,b1,bad62,d0,d3,d8,d9,h,j,plusaug29,plusaug56,pluscut0,pluscut1,plusparK,plusyz,w]
            ·rcases pluscut16 with pluscut16|pluscut16
             ·linarith only[J,L,Q,a2,b1,bad62,d0,d1,h,j,plusaug29,pluscut0,pluscut16,plusintI,plusyz,y]
             ·linarith only[B,G,J,b1,bad62,d0,j,plusaug29,pluscut1,pluscut16,plusparA,plusparK,plusyz,w,y]
            ·linarith only[J,L,Q,a2,bad62,d0,d1,d8,d9,h,j,plusaug29,pluscut0,plusintI,plusparA,u]
           ·rcases f with f|f|f
            ·linarith only[J,L,Q,a2,bad62,d0,d8,f,h,j,plusaug14,plusaug29,pluscut0,plusintI,plusparK,plusyz]
            ·linarith only[J,L,Q,a2,bad62,d0,d8,f,h,j,p,plusaug18,plusaug29,pluscut0,pluscut25,plusintI,plusparK,plusyz]
            ·linarith only[J,L,Q,a2,bad62,d0,d9,f,h,j,p,plusaug107,plusaug29,pluscut0,plusintI,plusparK,plusyz,y]
        ·rcases a5 with a5|a5
         ·linarith only[G,J,Q,rowX63,a5,a7,bad62,d8,d9,h,j,plusaug18,plusaug29,plusaug75,pluscut0,pluscut20,plusparK,plusyz,w]
         ·linarith only[G,J,L,Q,a2,a5,bad62,c5,d8,d9,h,j,plusaug18,plusaug29,plusaug75,pluscut0,pluscut20,plusparK,plusyz,w]
       ·linarith only[a2,pluscut20]
     ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
      ·linarith only[plusaug29,plusboost62]
      ·rcases plusintI with plusintI|plusintI
       ·linarith only[B,G,J,bad62,d0,d1,d8,j,plusaug75,plusboost62,pluscut1,plusintI,plusyz,u,w]
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
           ·linarith only[B,E,a7,d4,plusaug33,pluscut1,plusintI,plusparA,plusparK]
           ·linarith only[G,J,bad62,d0,d1,j,plusaug26,plusaug55,plusaug75,plusboost62,plusparA,plusparK,u,w]
          ·linarith only[a7,d4,plusaug26,plusaug33,plusaug55,plusparK,w]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
           ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w]
           ·linarith only[G,J,bad62,d0,d1,j,plusaug26,plusaug55,plusaug75,plusboost62,plusparA,plusparK,u,w]
         ·rcases f with f|f|f
          ·linarith only[G,J,Q,bad62,d0,f,h,j,plusaug55,plusaug75,plusboost62,pluscut0,plusintI,plusparK,plusyz,w]
          ·linarith only[G,J,Q,bad62,d0,f,h,j,p,plusaug55,plusaug75,plusboost62,pluscut0,plusintI,plusparK,plusyz,w]
          ·linarith only[G,J,Q,rowX63,a7,bad62,d0,d9,f,h,plusaug75,plusboost62,pluscut0,plusintI,plusparK,plusyz,w]
        ·linarith only[B,E,Q,b1,bad62,d0,d8,h,j,plusaug55,plusaug75,plusboost62,pluscut0,pluscut1,plusintI,plusyz]
      ·rcases plusparA with plusparA|plusparA|plusparA
       ·linarith only[plusboost62,plusparA]
       ·rcases plusintI with plusintI|plusintI
        ·linarith only[B,G,J,b1,bad62,d0,d1,j,plusaug29,plusaug75,pluscut1,plusintI,plusparA,plusyz,w]
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·linarith only[B,E,a7,d4,plusaug33,pluscut1,plusintI,plusparA,plusparK]
          ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w]
          ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w]
         ·rcases f with f|f|f
          ·linarith only[G,J,Q,bad62,d0,f,h,j,plusaug29,plusaug75,pluscut0,plusintI,plusparA,plusparK,plusyz,w]
          ·linarith only[G,J,Q,bad62,d0,f,h,j,p,plusaug29,plusaug75,pluscut0,plusintI,plusparA,plusparK,plusyz,w]
          ·linarith only[G,J,Q,rowX63,a7,bad62,d0,d9,f,h,plusaug29,plusaug75,pluscut0,plusintI,plusparK,plusyz,w]
       ·linarith only[B,G,J,bad62,d0,d1,j,plusaug26,plusaug29,plusaug75,plusboost62,pluscut1,plusparA,u,w]
      ·rcases plusparK with plusparK|plusparK
       ·linarith only[d3,plusaug26,plusboost62,plusparK]
       ·rcases f with f|f|f
        ·linarith only[G,J,Q,bad62,d0,d3,d8,f,h,j,plusaug29,plusaug75,plusboost62,pluscut0,plusparK,plusyz]
        ·linarith only[G,J,Q,bad62,d0,d3,d8,f,h,j,p,plusaug29,plusaug75,plusboost62,pluscut0,plusparK,plusyz]
        ·linarith only[G,J,Q,rowX63,a7,bad62,d0,d3,d9,f,h,plusaug29,plusaug75,plusboost62,pluscut0,plusparK,plusyz]
 ·rcases W with W|W
  ·rcases pluscut20 with pluscut20|pluscut20
   ·rcases plusaug104 with plusaug104|plusaug104
    ·rcases plusparK with plusparK|plusparK
     ·rcases pluscut1 with pluscut1|pluscut1
      ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
       ·linarith only[plusaug29,plusboost62]
       ·linarith only[J,L,b1,bad62,d0,d3,d5,d8,j,plusaug104,plusaug26,plusboost62,pluscut0,pluscut1,plusyz,t,w]
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·linarith only[plusboost62,plusparA]
        ·linarith only[J,L,b1,bad62,d0,d3,d5,j,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,plusparA,plusyz,t,w]
        ·linarith only[J,L,b1,bad62,d0,d3,j,plusaug104,plusaug26,plusaug29,plusboost62,pluscut0,pluscut1,plusparA,t,w,y]
       ·linarith only[d3,plusaug26,plusboost62,plusparK]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[a7,d3,plusaug2,plusparK,w]
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·rcases plusaug55 with plusaug55|plusaug55
         ·linarith only[W,c2,d5,plusaug26,plusaug55,pluscut20,plusparA]
         ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
        ·linarith only[B,E,a9,c2,d5,plusaug2,plusaug26,pluscut1,pluscut20,plusparA,plusparK,w,y]
        ·linarith only[B,G,V,W,bad62,c2,d0,d1,plusaug104,plusaug2,plusaug26,plusaug29,pluscut0,pluscut1,pluscut20,plusparA,t,u,y]
       ·linarith only[B,E,c2,d5,plusaug14,plusaug2,plusaug26,pluscut1,pluscut20,plusparK,w]
     ·rcases pluscut10 with pluscut10|pluscut10
      ·rcases pluscut25 with pluscut25|pluscut25
       ·linarith only[J,b1,bad62,c2,d0,d2,d8,j,p,plusaug104,plusaug26,plusaug29,pluscut0,pluscut10,pluscut25,plusparK,plusyz,t]
       ·rcases a5 with a5|a5
        ·rcases c4 with c4|c4
         ·linarith only[V,a5,c4,d3,j]
         ·rcases plusintI with plusintI|plusintI
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·linarith only[plusaug29,plusboost62]
           ·linarith only[J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusboost62,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[plusboost62,plusparA]
            ·linarith only[J,W,a5,b1,bad62,c2,d0,d5,j,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparA,plusyz,r,t]
            ·linarith only[J,bad62,c4,d0,d1,j,plusaug29,plusboost62,plusintI,plusparA,plusparK,u]
           ·linarith only[J,a9,bad62,c2,c4,d0,d3,d5,d8,j,plusaug104,plusaug29,plusboost62,pluscut0,pluscut20,plusintI,plusyz,t]
          ·rcases f with f|f|f
           ·linarith only[J,V,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
           ·linarith only[J,W,a9,bad62,c2,c4,d0,d5,f,p,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
           ·linarith only[J,W,a9,bad62,c2,c4,d0,d5,f,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
        ·rcases plusintI with plusintI|plusintI
         ·rcases pluscut12 with pluscut12|pluscut12
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·linarith only[plusaug29,plusboost62]
           ·linarith only[J,a5,a9,bad62,c2,d0,d9,old62,plusaug104,plusboost62,pluscut0,pluscut20,plusintI,plusyz,t,u]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[plusboost62,plusparA]
            ·linarith only[J,W,a5,b1,bad62,c2,d0,d5,j,plusaug104,plusaug29,pluscut0,pluscut20,pluscut25,plusintI,plusparA,plusyz,r,t]
            ·linarith only[J,a5,bad62,d0,d1,d9,j,old62,plusaug29,plusboost62,plusintI,plusparA,u]
           ·rcases c4 with c4|c4
            ·linarith only[G,W,a5,c4,d2,j,pluscut0,pluscut10,pluscut12,pluscut20,pluscut25,plusintI,t]
            ·linarith only[J,a9,bad62,c2,c4,d0,d3,d5,plusaug104,plusaug29,plusboost62,pluscut0,pluscut12,pluscut20,plusintI,plusyz,t]
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·linarith only[plusaug29,plusboost62]
           ·linarith only[J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u]
           ·linarith only[J,b1,bad62,d0,d3,d9,j,plusaug29,plusboost62,pluscut12,plusparK,plusyz,w]
           ·linarith only[J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz]
         ·rcases f with f|f|f
          ·linarith only[J,V,bad62,c2,d0,d2,d3,d8,f,j,plusaug104,plusaug29,pluscut0,pluscut10,pluscut20,plusintI,plusparK,plusyz,t]
          ·linarith only[G,J,V,W,bad62,c2,d0,f,j,p,plusaug104,plusaug29,pluscut0,pluscut20,pluscut25,plusintI,plusparK,plusyz,t]
          ·linarith only[G,J,V,W,a9,bad62,c2,d0,f,j,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
      ·linarith only[J,b1,bad62,d0,d8,d9,e1,j,plusaug104,plusaug29,pluscut0,pluscut10,plusparK,plusyz,t,y]
    ·rcases c4 with c4|c4
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·linarith only[a7,c4,d8,j,plusaug2,y]
      ·linarith only[c4,d8,plusaug2,plusaug26,y]
      ·rcases plusaug107 with plusaug107|plusaug107
       ·rcases a5 with a5|a5
        ·linarith only[a5,plusaug2]
        ·linarith only[a5,plusaug107,plusaug2]
       ·rcases pluscut25 with pluscut25|pluscut25
        ·rcases c5 with c5|c5
         ·rcases pluscut1 with pluscut1|pluscut1
          ·rcases plusaug57 with plusaug57|plusaug57
           ·linarith only[J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y]
           ·rcases pluscut19 with pluscut19|pluscut19
            ·rcases f with f|f|f
             ·rcases pluscut15 with pluscut15|pluscut15
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·linarith only[plusaug29,plusboost62]
               ·linarith only[J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w]
               ·linarith only[c4,j,plusaug26,plusboost62,y]
               ·linarith only[J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz]
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·linarith only[plusaug29,plusboost62]
               ·linarith only[J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w]
               ·linarith only[c4,j,plusaug26,plusboost62,y]
               ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                ·linarith only[C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
                ·linarith only[C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
                ·linarith only[C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
             ·linarith only[d9,f,p,plusaug57]
             ·linarith only[J,L,Q,bad62,c5,d0,d8,d9,f,h,j,p,plusaug14,plusaug26,plusaug29,pluscut19,plusyz,r]
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases f with f|f|f
              ·linarith only[B,E,Q,bad62,c4,d0,d8,f,h,j,plusaug29,plusaug57,pluscut15,pluscut19,plusyz,y]
              ·linarith only[d9,f,p,plusaug57]
              ·linarith only[Q,c5,d9,f,p,plusaug57,pluscut15]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[B,C,E,b1,bad62,c4,d0,d8,j,plusaug29,plusaug33,plusaug57,pluscut15,pluscut19,plusyz,t,y]
              ·rcases plusaug35 with plusaug35|plusaug35
               ·linarith only[B,C,E,a7,bad62,c4,d0,d5,d8,j,plusaug29,plusaug33,plusaug35,plusaug57,pluscut15,pluscut19,plusyz,t,y]
               ·rcases f with f|f|f
                ·linarith only[B,C,J,a7,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,plusaug57,pluscut15,pluscut19,plusyz,t]
                ·linarith only[d9,f,p,plusaug57]
                ·linarith only[C,J,L,a7,bad62,c5,d0,d8,f,h,j,p,plusaug14,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t]
              ·rcases f with f|f|f
               ·linarith only[B,C,E,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,plusaug57,pluscut15,pluscut19,plusyz,t,w,y]
               ·linarith only[d9,f,p,plusaug57]
               ·linarith only[C,J,bad62,c5,d0,d8,d9,f,j,p,plusaug14,plusaug26,plusaug29,plusaug33,pluscut15,plusyz,t,w]
          ·rcases f with f|f|f
           ·linarith only[B,E,bad62,c2,c4,d0,d8,f,h,j,p,plusaug29,pluscut1,pluscut25,plusyz,r,y]
           ·linarith only[B,E,Q,bad62,c2,c5,d0,d9,f,h,j,p,plusaug29,pluscut1,pluscut20,pluscut25,plusyz,r,y]
           ·rcases plusaug56 with plusaug56|plusaug56
            ·linarith only[J,Q,bad62,c2,c5,d0,f,h,j,p,plusaug14,plusaug26,plusaug29,plusaug56,pluscut20,plusyz,r,y]
            ·linarith only[B,E,Q,bad62,c5,d0,d8,f,h,j,p,plusaug14,plusaug26,plusaug29,plusaug56,pluscut1,plusyz,r]
         ·rcases pluscut15 with pluscut15|pluscut15
          ·linarith only[c5,plusaug107,pluscut15]
          ·rcases pluscut1 with pluscut1|pluscut1
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·rcases plusaug57 with plusaug57|plusaug57
             ·linarith only[J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y]
             ·rcases plusparK with plusparK|plusparK
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·linarith only[plusaug29,plusboost62]
               ·rcases f with f|f|f
                ·linarith only[J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w]
                ·linarith only[d9,f,p,plusaug57]
                ·linarith only[C,J,bad62,d0,d9,f,j,p,plusaug107,plusaug26,plusaug33,plusboost62,pluscut15,plusyz,r,t,y]
               ·linarith only[c4,j,plusaug26,plusboost62,y]
               ·linarith only[d3,plusaug26,plusboost62,plusparK]
              ·linarith only[C,J,b1,bad62,d0,d8,j,plusaug14,plusaug29,plusaug33,pluscut15,plusparK,plusyz,t]
            ·rcases plusaug35 with plusaug35|plusaug35
             ·rcases plusaug57 with plusaug57|plusaug57
              ·linarith only[J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y]
              ·rcases f with f|f|f
               ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
                ·linarith only[plusaug29,plusboost62]
                ·linarith only[J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w]
                ·linarith only[c4,j,plusaug26,plusboost62,y]
                ·linarith only[C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
               ·linarith only[d9,f,p,plusaug57]
               ·linarith only[C,a7,d9,f,p,plusaug107,plusaug26,plusaug33,plusaug35]
             ·rcases f with f|f|f
              ·linarith only[C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,plusyz,r,t]
              ·linarith only[C,J,a7,bad62,c2,d0,d3,d9,f,j,p,plusaug26,plusaug33,plusaug35,pluscut15,pluscut25,plusyz,r,t,y]
              ·linarith only[C,J,W,a7,bad62,c4,d0,d8,f,j,p,plusaug107,plusaug26,plusaug33,plusaug35,pluscut15,plusyz,r,t]
            ·rcases plusaug57 with plusaug57|plusaug57
             ·linarith only[J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y]
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·rcases f with f|f|f
               ·linarith only[J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w]
               ·linarith only[d9,f,p,plusaug57]
               ·linarith only[C,J,bad62,d0,d8,d9,f,j,p,plusaug107,plusaug14,plusaug26,plusaug33,plusboost62,pluscut15,plusyz,t,w]
              ·linarith only[c4,j,plusaug26,plusboost62,y]
              ·linarith only[C,J,bad62,c4,d0,d3,d5,d8,j,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
           ·rcases pluscut16 with pluscut16|pluscut16
            ·rcases plusaug35 with plusaug35|plusaug35
             ·linarith only[B,E,bad62,c2,d0,d5,d8,h,j,p,plusaug14,plusaug29,plusaug35,pluscut1,pluscut25,plusyz,r,y]
             ·rcases f with f|f|f
              ·linarith only[B,E,bad62,c2,d0,d8,f,h,j,p,plusaug29,pluscut1,pluscut15,pluscut25,plusyz,r,t,y]
              ·linarith only[B,E,bad62,c2,d0,d9,f,h,j,p,plusaug26,plusaug29,pluscut1,pluscut25,plusyz,r,y]
              ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
               ·linarith only[B,C,E,bad62,d0,f,j,p,plusaug104,plusaug107,plusaug26,plusaug29,plusaug33,pluscut1,pluscut15,pluscut16,plusyz,t,y]
               ·linarith only[B,C,E,W,a7,bad62,c2,c4,c5,d0,d8,f,j,p,plusaug29,plusaug33,plusaug35,pluscut1,pluscut15,pluscut25,plusyz,t]
               ·linarith only[B,C,E,W,bad62,c2,d0,f,j,p,plusaug14,plusaug29,plusaug33,plusaug35,pluscut1,pluscut15,pluscut16,pluscut25,plusyz,t,y]
            ·linarith only[B,E,b1,bad62,c2,d0,d8,j,p,plusaug14,plusaug26,plusaug29,pluscut1,pluscut16,pluscut25,plusyz]
        ·linarith only[plusaug107,pluscut20,pluscut25]
     ·rcases pluscut1 with pluscut1|pluscut1
      ·rcases pluscut25 with pluscut25|pluscut25
       ·rcases plusparK with plusparK|plusparK
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases pluscut19 with pluscut19|pluscut19
          ·rcases f with f|f|f
           ·linarith only[J,L,Q,bad62,c4,d0,d3,d8,f,h,j,plusaug26,plusaug29,pluscut15,pluscut19,plusyz,w]
           ·linarith only[J,L,bad62,d0,d9,f,j,p,plusaug104,plusaug26,plusaug29,pluscut0,pluscut19,plusyz,r,t,y]
           ·linarith only[J,L,Q,a9,bad62,c4,d0,d3,d9,f,h,j,plusaug26,plusaug29,pluscut15,pluscut19,plusyz,w]
          ·rcases plusaug57 with plusaug57|plusaug57
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[J,L,c2,c4,d5,e0,p,plusaug26,plusaug57,pluscut1,pluscut25,plusparA,w]
            ·linarith only[B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r]
            ·linarith only[J,L,bad62,c2,c4,d0,d1,e0,old62,plusaug26,plusaug29,plusaug57,pluscut1,pluscut25,plusparA,u]
           ·linarith only[B,E,d3,d8,plusaug57,pluscut19,plusparK,w]
         ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
          ·linarith only[plusaug29,plusboost62]
          ·linarith only[J,b1,bad62,c4,d0,d8,j,plusaug26,plusboost62,pluscut15,plusparK,plusyz,r,t]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[plusboost62,plusparA]
           ·linarith only[J,b1,bad62,c4,d0,j,plusaug26,plusaug29,pluscut15,plusparA,plusparK,plusyz,r,t]
           ·linarith only[J,b1,bad62,c4,d0,j,plusaug26,plusaug29,plusboost62,pluscut15,plusparA,plusparK,r,t]
          ·linarith only[d3,plusaug26,plusboost62,plusparK]
        ·rcases plusintI with plusintI|plusintI
         ·rcases pluscut16 with pluscut16|pluscut16
          ·linarith only[J,L,b1,bad62,c4,d0,d8,h,j,plusaug29,pluscut1,pluscut16,plusintI,plusyz,r]
          ·rcases pluscut15 with pluscut15|pluscut15
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,Q,b1,bad62,c2,c4,d0,d1,d8,h,p,plusboost62,pluscut15,pluscut25,plusintI,plusparK,plusyz]
             ·linarith only[plusboost62,plusparA]
             ·linarith only[J,Q,bad62,c2,c4,d0,d3,d5,d8,h,j,p,plusaug29,plusboost62,pluscut15,pluscut25,plusintI,plusyz]
            ·linarith only[J,b1,bad62,c4,d0,j,plusaug29,pluscut0,pluscut16,plusparA,plusparK,plusyz,r,t]
            ·linarith only[J,Q,bad62,c2,d0,d9,h,p,plusaug29,pluscut15,pluscut16,pluscut25,plusintI,plusparA,plusparK,u]
           ·linarith only[J,b1,bad62,c4,d0,d8,j,plusaug29,pluscut15,pluscut16,plusintI,plusyz,r,t]
         ·rcases pluscut10 with pluscut10|pluscut10
          ·linarith only[J,b1,bad62,c2,d0,d2,d8,h,j,p,plusaug26,plusaug29,pluscut0,pluscut10,pluscut25,plusparK,plusyz,t]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[a7,plusaug2,plusintI]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·rcases pluscut15 with pluscut15|pluscut15
             ·linarith only[J,L,Q,bad62,c2,d0,d5,d8,h,p,plusaug2,plusaug29,plusaug35,pluscut1,pluscut15,pluscut25,plusintI,plusparK,plusyz]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
              ·linarith only[C,J,a7,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
              ·linarith only[C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
            ·rcases pluscut15 with pluscut15|pluscut15
             ·linarith only[J,L,Q,bad62,d0,d5,d8,e1,h,plusaug2,plusaug29,plusaug35,pluscut1,pluscut10,pluscut15,plusintI,plusparK,plusyz]
             ·rcases f with f|f|f
              ·linarith only[J,bad62,c4,d0,d8,f,plusaug2,plusaug26,plusaug29,pluscut15,plusparK,plusyz,r,t]
              ·linarith only[J,bad62,c2,d0,d9,f,p,plusaug2,plusaug26,plusaug29,pluscut15,pluscut25,plusparK,plusyz,r,t,y]
              ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
               ·linarith only[C,J,W,a9,bad62,d0,d5,d8,f,plusaug2,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t]
               ·linarith only[C,J,L,W,a7,a9,bad62,d0,d8,f,h,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t]
               ·linarith only[C,J,W,a9,bad62,d0,d8,f,plusaug2,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
           ·rcases plusaug107 with plusaug107|plusaug107
            ·rcases a5 with a5|a5
             ·linarith only[a5,plusaug2]
             ·linarith only[a5,plusaug107,plusaug2]
            ·rcases c5 with c5|c5
             ·rcases pluscut15 with pluscut15|pluscut15
              ·rcases f with f|f|f
               ·linarith only[J,L,Q,bad62,c2,c4,d0,d8,f,h,p,plusaug29,pluscut1,pluscut15,pluscut25,plusintI,plusparK,plusyz]
               ·linarith only[J,Q,bad62,c2,c4,d0,f,h,j,p,plusaug29,pluscut15,pluscut25,plusintI,plusparK,plusyz,y]
               ·linarith only[J,Q,bad62,c2,c4,c5,d0,f,h,j,p,plusaug29,pluscut15,pluscut25,plusintI,plusparK,plusyz,y]
              ·rcases f with f|f|f
               ·rcases pluscut19 with pluscut19|pluscut19
                ·linarith only[J,L,bad62,c4,d0,d8,f,h,j,plusaug29,pluscut19,plusintI,plusparK,plusyz,r]
                ·linarith only[B,J,bad62,c2,c4,d0,d8,f,p,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusparK,plusyz,r,t]
               ·linarith only[J,bad62,c2,c4,d0,d9,f,p,plusaug26,plusaug29,pluscut15,pluscut25,plusparK,plusyz,r,t,y]
               ·linarith only[J,L,Q,bad62,c2,c4,c5,d0,d8,d9,f,h,p,plusaug26,plusaug29,pluscut1,pluscut20,plusyz,r]
             ·rcases pluscut15 with pluscut15|pluscut15
              ·linarith only[c5,plusaug107,pluscut15]
              ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
               ·linarith only[C,J,b1,bad62,c4,d0,d8,j,plusaug29,plusaug33,pluscut15,plusparK,plusyz,t]
               ·rcases plusaug35 with plusaug35|plusaug35
                ·linarith only[C,J,a7,b1,bad62,d0,d5,d8,j,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
                ·rcases f with f|f|f
                 ·linarith only[C,J,a7,bad62,c4,d0,d8,f,j,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
                 ·linarith only[C,J,a7,bad62,c2,c4,d0,d9,f,p,plusaug26,plusaug33,plusaug35,pluscut15,pluscut25,plusparK,plusyz,t,y]
                 ·linarith only[C,J,L,a7,bad62,c4,d0,d8,f,h,j,p,plusaug107,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t]
               ·rcases f with f|f|f
                ·linarith only[C,J,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t,w]
                ·linarith only[C,J,bad62,c2,c4,d0,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut25,plusintI,plusparK,plusyz,t,w,y]
                ·linarith only[C,J,bad62,c4,d0,d8,f,j,p,plusaug107,plusaug26,plusaug29,plusaug33,pluscut15,plusparK,plusyz,t,w]
       ·rcases a5 with a5|a5
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug57 with plusaug57|plusaug57
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[a7,plusaug104,plusaug2,plusaug57,plusparK,r]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w]
            ·rcases pluscut19 with pluscut19|pluscut19
             ·linarith only[J,L,b1,bad62,d0,d3,d5,h,plusaug2,plusaug26,plusaug29,plusaug57,pluscut19,plusyz,r,w]
             ·linarith only[B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r]
            ·linarith only[J,L,bad62,c4,d0,d1,d3,plusaug2,plusaug26,plusaug29,plusaug57,pluscut1,plusparA,u,w]
           ·linarith only[a5,plusaug2]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[a7,d3,plusaug2,plusparK,w]
           ·rcases pluscut19 with pluscut19|pluscut19
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·linarith only[J,L,Q,b1,bad62,c4,d0,d3,d8,h,plusaug2,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w]
              ·linarith only[J,L,Q,b1,bad62,d0,d3,d5,h,plusaug2,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz,w]
              ·linarith only[d3,plusaug26,plusboost62,plusparK]
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·linarith only[J,W,a5,b1,bad62,d0,d5,d8,plusaug2,plusaug26,plusboost62,pluscut15,plusparK,plusyz,r,t]
              ·linarith only[J,b1,bad62,d0,d5,plusaug2,plusaug26,plusaug29,plusboost62,pluscut15,plusparK,plusyz,r,t,w]
              ·linarith only[d3,plusaug26,plusboost62,plusparK]
            ·linarith only[B,E,d3,d8,plusaug57,pluscut19,plusparK,w]
           ·linarith only[a5,plusaug2]
         ·rcases plusintI with plusintI|plusintI
          ·rcases plusaug57 with plusaug57|plusaug57
           ·linarith only[J,L,b1,bad62,c4,d0,j,plusaug104,plusaug29,plusaug57,pluscut0,pluscut1,plusintI,plusyz,r,t]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·rcases pluscut12 with pluscut12|pluscut12
               ·linarith only[J,L,Q,bad62,c4,d0,d1,d9,h,plusboost62,pluscut1,pluscut12,pluscut15,plusintI,plusparA,plusyz]
               ·linarith only[J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u]
              ·linarith only[plusboost62,plusparA]
              ·rcases f with f|f|f
               ·linarith only[J,L,Q,bad62,c4,d0,d3,d8,f,h,j,plusaug29,plusboost62,pluscut1,pluscut15,plusintI,plusyz]
               ·linarith only[d9,f,p,plusaug57]
               ·linarith only[J,L,Q,a9,d3,d9,f,plusboost62,pluscut1,pluscut15,plusintI,plusparA]
             ·linarith only[J,L,W,a5,b1,bad62,d0,d5,d8,h,j,plusaug29,pluscut1,pluscut15,plusintI,plusyz,r,t]
            ·linarith only[J,b1,bad62,c4,d0,h,j,plusaug29,plusaug57,plusintI,plusparA,plusparK,plusyz,r]
            ·linarith only[J,bad62,c4,d0,d1,d8,d9,j,plusaug29,plusintI,plusparA,u]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[a7,plusaug2,plusintI]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·rcases pluscut15 with pluscut15|pluscut15
             ·linarith only[J,L,Q,b1,bad62,d0,d5,d8,h,plusaug2,plusaug29,plusaug35,pluscut1,pluscut15,plusintI,plusparK,plusyz]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
              ·linarith only[C,J,a7,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
              ·linarith only[C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases f with f|f|f
              ·linarith only[J,L,Q,bad62,c4,d0,d8,f,h,plusaug2,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz]
              ·linarith only[J,L,Q,bad62,d0,d9,f,h,p,plusaug18,plusaug2,plusaug29,pluscut1,pluscut15,pluscut25,plusintI,plusparK,plusyz]
              ·linarith only[J,L,Q,V,a9,bad62,d0,d3,d8,f,h,plusaug2,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz]
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·linarith only[C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
              ·rcases f with f|f|f
               ·linarith only[C,J,W,a5,a7,bad62,d0,d8,f,plusaug2,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
               ·linarith only[C,J,L,a7,bad62,d0,d9,f,p,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,pluscut25,plusparK,plusyz,t]
               ·linarith only[C,J,L,W,a7,a9,bad62,d0,d8,f,h,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t]
              ·linarith only[C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
           ·linarith only[a5,plusaug2]
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[a7,d3,plusaug2,plusparK,w]
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases pluscut19 with pluscut19|pluscut19
            ·rcases pluscut15 with pluscut15|pluscut15
             ·linarith only[J,L,Q,a5,b1,bad62,d0,d3,d8,h,plusaug18,plusaug2,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusyz,w]
             ·rcases f with f|f|f
              ·linarith only[J,L,a9,bad62,c2,d0,d2,d3,d8,f,plusaug2,plusaug26,plusaug29,pluscut10,pluscut15,pluscut19,pluscut20,plusyz,t,w]
              ·linarith only[J,L,bad62,d0,d2,d3,d9,f,p,plusaug2,plusaug26,plusaug29,pluscut10,pluscut15,pluscut19,plusyz,r,t,w]
              ·linarith only[J,L,a5,a9,bad62,d0,d8,f,plusaug18,plusaug2,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusparK,plusyz,r,t]
            ·rcases plusaug57 with plusaug57|plusaug57
             ·rcases plusparA with plusparA|plusparA|plusparA
              ·linarith only[J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w]
              ·linarith only[B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r]
              ·linarith only[J,L,a5,bad62,d0,d1,d3,plusaug18,plusaug2,plusaug26,plusaug29,plusaug57,pluscut1,pluscut25,plusparA,u,w]
             ·linarith only[B,E,d3,d8,plusaug57,pluscut19,plusparK,w]
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[J,L,a5,bad62,d8,d9,e1,h,plusaug18,plusaug2,plusaug26,plusboost62,pluscut1,pluscut10,pluscut25,plusparK,plusyz,r]
            ·linarith only[J,L,a5,bad62,d9,e1,h,plusaug18,plusaug2,plusaug26,plusaug29,plusboost62,pluscut1,pluscut10,pluscut25,plusparK,plusyz,r]
            ·linarith only[d3,plusaug26,plusboost62,plusparK]
          ·linarith only[a5,plusaug2,pluscut20,pluscut25]
         ·rcases plusaug75 with plusaug75|plusaug75
          ·linarith only[J,L,a5,bad62,d1,d8,d9,h,j,plusaug18,plusaug29,plusaug75,pluscut1,pluscut25,plusparK,plusyz,r]
          ·rcases pluscut12 with pluscut12|pluscut12
           ·rcases pluscut15 with pluscut15|pluscut15
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·linarith only[J,L,Q,a5,bad62,d0,d1,d8,h,j,plusaug18,plusboost62,pluscut1,pluscut15,pluscut25,plusparK,plusyz,u]
              ·linarith only[plusboost62,plusparA]
              ·rcases f with f|f|f
               ·linarith only[J,L,Q,a9,bad62,c2,d0,d3,d8,f,h,plusaug29,plusaug75,plusboost62,pluscut1,pluscut15,pluscut20,plusparK,plusyz]
               ·linarith only[J,L,d9,f,p,pluscut1,plusparA,plusparK]
               ·linarith only[J,L,Q,a9,bad62,c2,d0,d3,f,h,plusaug29,plusaug75,plusboost62,pluscut1,pluscut15,pluscut20,plusparK,plusyz]
             ·rcases f with f|f|f
              ·linarith only[J,a9,bad62,c2,d0,f,h,plusaug29,plusaug75,pluscut0,pluscut20,plusparA,plusparK,plusyz,r,t]
              ·linarith only[J,L,a9,bad62,c2,d0,d9,f,h,p,plusaug29,plusaug75,pluscut0,pluscut1,pluscut20,plusparK,plusyz,r,t]
              ·linarith only[J,L,Q,a5,a9,bad62,d0,f,h,j,plusaug18,plusaug29,pluscut1,pluscut15,pluscut25,plusparA,plusparK,plusyz,r]
             ·linarith only[J,L,Q,bad62,d0,d1,d8,h,j,plusaug29,plusaug75,pluscut1,pluscut15,plusparA,plusparK,u]
            ·rcases plusintI with plusintI|plusintI
             ·linarith only[J,L,a5,b1,bad62,d0,d8,h,j,plusaug18,plusaug29,pluscut1,pluscut15,pluscut25,plusintI,plusyz,r,t]
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[a7,plusaug2,plusintI]
              ·rcases pluscut10 with pluscut10|pluscut10
               ·rcases f with f|f|f
                ·linarith only[a9,c2,d0,d2,f,pluscut10,pluscut12,pluscut15,pluscut20,t]
                ·linarith only[J,L,a9,bad62,c2,d0,d2,f,p,plusaug29,plusaug75,pluscut1,pluscut10,pluscut15,pluscut20,plusintI,plusparK,plusyz,t]
                ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                 ·linarith only[C,J,L,a5,a9,bad62,d0,f,plusaug18,plusaug2,plusaug26,plusaug29,plusaug33,pluscut1,pluscut12,pluscut15,pluscut25,plusparK,plusyz,t]
                 ·rcases plusaug35 with plusaug35|plusaug35
                  ·linarith only[C,a7,plusaug26,plusaug33,plusaug35,pluscut12,pluscut15,t]
                  ·linarith only[C,J,L,a5,a7,a9,bad62,d0,d8,f,h,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,pluscut25,plusyz,r,t]
                 ·linarith only[C,J,L,a5,a9,bad62,d0,d8,f,plusaug18,plusaug2,plusaug26,plusaug29,plusaug33,pluscut1,pluscut15,pluscut25,plusparK,plusyz,t,w]
               ·linarith only[J,L,a5,bad62,d0,d8,e1,h,plusaug18,plusaug2,plusaug26,plusaug29,pluscut1,pluscut10,pluscut15,pluscut25,plusyz,r,t]
              ·linarith only[a5,plusaug2,pluscut20,pluscut25]
           ·linarith only[J,b1,bad62,d0,d3,d8,j,plusaug29,plusaug75,pluscut12,plusparK,plusyz,w]
      ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
       ·linarith only[B,C,E,b1,bad62,c4,d0,d8,j,plusaug104,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,plusyz,t]
       ·rcases plusaug107 with plusaug107|plusaug107
        ·rcases a5 with a5|a5
         ·rcases rowX63 with rowX63|rowX63
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[B,C,E,rowX63,a5,a7,b1,bad62,d0,d2,d5,d8,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
            ·linarith only[B,C,J,rowX63,a5,a7,bad62,d0,d2,d5,e0,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[B,C,E,a7,b1,bad62,d0,d1,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t]
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[B,C,W,a5,a7,bad62,d0,d5,d8,e1,h,j,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,E,W,a5,bad62,d0,d5,d8,e1,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[B,C,E,a7,bad62,d0,d5,d8,e1,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[B,C,E,W,a5,bad62,d0,d5,d7,d8,e1,h,plusadv12,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[B,E,W,a5,a7,b1,bad62,d0,d1,d8,e1,plusadv12,plusaug104,plusaug2,plusaug35,pluscut1,pluscut10,plusyz,r]
             ·linarith only[a5,plusaug2]
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·rcases plusaug35 with plusaug35|plusaug35
             ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,J,a7,b1,bad62,d0,d2,j,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[C,J,a7,a9,bad62,c2,d0,d5,d8,h,j,plusadv12,plusaug2,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t]
              ·linarith only[B,J,rowX63,a7,bad62,c2,d0,d1,d2,d8,j,plusadv12,plusaug104,plusaug2,plusaug35,pluscut1,pluscut10,pluscut20,plusyz,u]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·rcases plusaug75 with plusaug75|plusaug75
              ·linarith only[C,d2,d7,plusadv12,plusaug104,plusaug2,plusaug33,plusaug75,pluscut10]
              ·rcases f with f|f|f
               ·linarith only[B,E,a9,bad62,c2,d0,d1,d8,e0,f,h,plusaug29,plusaug75,pluscut1,pluscut20,plusyz,r]
               ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
               ·rcases plusaug35 with plusaug35|plusaug35
                ·linarith only[B,C,E,a9,bad62,c2,d0,d1,d8,f,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t]
                ·linarith only[B,C,J,a9,bad62,c2,d0,d7,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut20,plusyz]
             ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d5,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t]
             ·rcases plusaug56 with plusaug56|plusaug56
              ·rcases f with f|f|f
               ·linarith only[a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20]
               ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
               ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
                ·linarith only[B,C,J,a9,bad62,d0,d2,d7,f,h,plusadv12,plusadv14,plusaug104,plusaug2,plusaug29,plusaug33,pluscut1,pluscut10,plusyz]
                ·linarith only[C,a7,plusadv14,plusaug104,plusaug26,plusaug33,plusaug56]
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·linarith only[Q,W,a7,c2,d0,d8,f,plusadv14,plusaug56,pluscut15,pluscut20]
                 ·linarith only[C,J,W,rowX63,a5,bad62,d0,d7,d8,f,plusadv12,plusaug2,plusaug26,plusaug29,plusaug33,plusaug56,pluscut15,plusyz,t]
                ·linarith only[B,C,J,a9,bad62,d0,d2,d7,f,h,plusadv12,plusadv14,plusaug104,plusaug2,plusaug29,plusaug33,pluscut1,pluscut10,plusyz]
              ·linarith only[B,C,E,b1,bad62,d0,d5,d7,d8,h,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug56,pluscut1,plusyz]
             ·rcases plusaug35 with plusaug35|plusaug35
              ·linarith only[B,C,E,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut1,pluscut10,plusyz]
              ·rcases plusparK with plusparK|plusparK
               ·linarith only[B,E,d8,plusaug104,plusaug26,pluscut1,plusparK,r]
               ·rcases plusintI with plusintI|plusintI
                ·linarith only[J,W,a5,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug2,plusaug35,pluscut10,plusintI,plusyz,r]
                ·rcases plusaug75 with plusaug75|plusaug75
                 ·linarith only[W,a5,a7,plusadv12,plusaug2,plusaug75,plusintI,plusparK,plusyz]
                 ·rcases plusaug56 with plusaug56|plusaug56
                  ·rcases pluscut15 with pluscut15|pluscut15
                   ·rcases f with f|f|f
                    ·linarith only[B,C,E,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug33,plusaug35,plusaug56,plusaug75,pluscut1,pluscut20,plusintI,plusyz]
                    ·linarith only[B,C,W,a7,a9,bad62,c2,d0,e0,f,p,plusadv12,plusaug104,plusaug26,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t]
                    ·linarith only[B,C,Q,rowX63,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut15,pluscut20,plusyz]
                   ·linarith only[C,J,rowX63,a5,a7,b1,bad62,c2,d0,e0,plusadv12,plusaug26,plusaug33,plusaug35,plusaug56,plusaug75,pluscut15,pluscut20,plusyz,t]
                  ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d8,h,plusadv12,plusaug2,plusaug26,plusaug33,plusaug35,plusaug56,pluscut1,pluscut10,plusyz]
            ·linarith only[a5,plusaug2]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[B,C,E,a7,b1,bad62,d0,d1,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t]
            ·rcases plusintI with plusintI|plusintI
             ·linarith only[B,C,W,a5,a7,bad62,d0,d5,d8,e1,h,j,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusintI,plusyz,t]
             ·linarith only[B,C,E,W,a5,a7,bad62,c4,d0,d5,d8,e1,h,j,plusaug29,plusaug33,pluscut1,pluscut10,plusintI,plusyz]
         ·rcases rowX63 with rowX63|rowX63
          ·rcases pluscut25 with pluscut25|pluscut25
           ·linarith only[B,C,E,W,rowX63,a5,a7,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug29,plusaug33,pluscut1,pluscut25,plusyz]
           ·rcases pluscut10 with pluscut10|pluscut10
            ·linarith only[B,J,rowX63,a5,bad62,d0,d2,e0,plusaug104,plusaug107,plusaug18,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,pluscut25,plusyz,r,t]
            ·linarith only[B,C,E,W,rowX63,a5,a7,bad62,d0,d8,d9,e1,h,plusaug107,plusaug18,plusaug29,plusaug33,pluscut1,pluscut10,pluscut25,plusyz,r]
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·rcases plusaug35 with plusaug35|plusaug35
             ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,C,J,a7,b1,bad62,d0,d2,j,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[C,J,a7,a9,bad62,c2,d0,d5,d8,h,j,plusadv12,plusaug2,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t]
              ·linarith only[B,J,rowX63,a7,bad62,c2,d0,d1,d2,d8,j,plusadv12,plusaug104,plusaug2,plusaug35,pluscut1,pluscut10,pluscut20,plusyz,u]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·rcases plusaug75 with plusaug75|plusaug75
              ·linarith only[C,d2,d7,plusadv12,plusaug104,plusaug2,plusaug33,plusaug75,pluscut10]
              ·rcases f with f|f|f
               ·linarith only[B,E,a9,bad62,c2,d0,d1,d8,e0,f,h,plusaug29,plusaug75,pluscut1,pluscut20,plusyz,r]
               ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
               ·rcases plusaug35 with plusaug35|plusaug35
                ·linarith only[B,C,E,a9,bad62,c2,d0,d1,d8,f,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t]
                ·linarith only[B,C,J,a9,bad62,c2,d0,d7,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut20,plusyz]
             ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d5,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t]
             ·rcases pluscut25 with pluscut25|pluscut25
              ·linarith only[B,E,W,b1,bad62,c2,d0,d2,d5,d8,h,p,plusaug107,plusaug2,plusaug26,plusaug29,pluscut1,pluscut10,pluscut25,plusyz]
              ·rcases plusaug56 with plusaug56|plusaug56
               ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
                ·rcases f with f|f|f
                 ·linarith only[a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20]
                 ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
                 ·linarith only[B,C,J,a5,a9,bad62,d0,d7,f,plusadv12,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t]
                ·linarith only[C,a7,plusadv14,plusaug104,plusaug26,plusaug33,plusaug56]
                ·rcases f with f|f|f
                 ·linarith only[W,a7,c2,d0,d2,d8,f,plusadv14,plusaug104,plusaug56,pluscut10,pluscut20]
                 ·linarith only[W,a7,c2,d0,d8,f,plusadv14,plusaug107,plusaug56,pluscut20]
                 ·rcases pluscut15 with pluscut15|pluscut15
                  ·linarith only[Q,W,a7,c2,d0,d8,f,plusadv14,plusaug56,pluscut15,pluscut20]
                  ·linarith only[C,J,W,rowX63,bad62,c2,d0,d7,d8,f,plusadv12,plusaug2,plusaug26,plusaug29,plusaug33,plusaug56,pluscut15,pluscut20,plusyz,t]
                ·rcases f with f|f|f
                 ·linarith only[a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20]
                 ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
                 ·linarith only[B,C,J,a5,a9,bad62,d0,d7,f,plusadv12,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t]
               ·linarith only[B,C,E,a5,b1,bad62,d0,d7,d8,h,plusadv12,plusaug18,plusaug2,plusaug29,plusaug33,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t]
             ·rcases plusaug35 with plusaug35|plusaug35
              ·linarith only[B,C,E,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut1,pluscut10,plusyz]
              ·rcases plusparK with plusparK|plusparK
               ·linarith only[B,E,d8,plusaug104,plusaug26,pluscut1,plusparK,r]
               ·rcases plusintI with plusintI|plusintI
                ·linarith only[J,W,a5,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug107,plusaug2,plusaug35,pluscut10,plusintI,plusyz,r]
                ·rcases plusaug75 with plusaug75|plusaug75
                 ·linarith only[W,a5,a7,plusadv12,plusaug107,plusaug2,plusaug75,plusintI,plusparK,plusyz]
                 ·rcases pluscut25 with pluscut25|pluscut25
                  ·linarith only[B,E,W,a7,b1,bad62,c2,d0,d2,d8,e0,h,plusadv12,plusaug107,plusaug35,plusaug75,pluscut1,pluscut10,pluscut25,plusintI,plusyz]
                  ·rcases plusaug56 with plusaug56|plusaug56
                   ·rcases pluscut15 with pluscut15|pluscut15
                    ·rcases f with f|f|f
                     ·linarith only[B,C,E,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug33,plusaug35,plusaug56,plusaug75,pluscut1,pluscut20,plusintI,plusyz]
                     ·linarith only[B,C,W,a7,a9,bad62,c2,d0,e0,f,p,plusadv12,plusaug104,plusaug26,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t]
                     ·linarith only[B,C,Q,rowX63,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut15,pluscut20,plusyz]
                    ·linarith only[C,J,rowX63,a5,a7,b1,bad62,c2,d0,e0,plusadv12,plusaug107,plusaug26,plusaug33,plusaug35,plusaug56,plusaug75,pluscut15,pluscut20,plusyz,t]
                   ·linarith only[B,C,E,a5,a7,b1,bad62,d0,d8,h,plusadv12,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,plusaug56,pluscut1,pluscut25,plusyz]
            ·linarith only[a5,plusaug107,plusaug2]
           ·rcases pluscut25 with pluscut25|pluscut25
            ·linarith only[B,C,E,W,a5,a7,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug26,plusaug29,plusaug33,pluscut1,pluscut25,plusyz]
            ·linarith only[B,C,E,W,a5,a7,bad62,d0,d8,d9,e1,h,j,plusaug107,plusaug18,plusaug29,plusaug33,pluscut1,pluscut10,pluscut25,plusyz,r]
        ·rcases pluscut25 with pluscut25|pluscut25
         ·rcases f with f|f|f
          ·linarith only[B,E,bad62,c2,c4,d0,d8,f,h,old62,p,plusaug29,pluscut1,pluscut25,plusyz,r,y]
          ·linarith only[B,E,bad62,c2,c4,d0,f,h,j,p,plusaug29,pluscut0,pluscut1,pluscut25,plusyz,r,t,y]
          ·linarith only[B,C,E,W,a7,bad62,c2,c4,d0,d8,e0,f,h,p,plusaug26,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,r]
         ·linarith only[plusaug107,pluscut20,pluscut25]
       ·rcases pluscut25 with pluscut25|pluscut25
        ·rcases f with f|f|f
         ·linarith only[B,C,E,bad62,c2,c4,d0,d8,f,h,old62,p,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,w,y]
         ·linarith only[B,E,bad62,c2,c4,d0,f,h,j,p,plusaug29,pluscut0,pluscut1,pluscut25,plusyz,r,t,y]
         ·linarith only[B,C,E,W,bad62,c2,c4,d0,d5,d8,f,h,old62,p,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,y]
        ·rcases a5 with a5|a5
         ·rcases pluscut10 with pluscut10|pluscut10
          ·rcases plusaug35 with plusaug35|plusaug35
           ·linarith only[B,C,E,b1,bad62,d0,d2,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
           ·rcases rowX63 with rowX63|rowX63
            ·linarith only[B,C,E,rowX63,a5,bad62,d0,d2,d5,e0,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
            ·rcases f with f|f|f
             ·linarith only[B,C,E,a9,bad62,c2,d0,d2,d8,f,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,pluscut20,plusyz,t]
             ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
             ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
              ·linarith only[B,C,E,rowX63,a9,bad62,d0,d2,d7,f,j,plusadv14,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[B,C,E,a9,bad62,d0,d2,d8,f,j,plusadv14,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
              ·linarith only[B,C,E,W,a7,a9,bad62,c2,d0,d8,f,h,j,plusadv14,plusaug29,plusaug33,plusaug35,pluscut1,pluscut20,plusyz]
              ·linarith only[B,C,E,rowX63,a9,bad62,d0,d2,d7,f,j,plusadv14,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
          ·linarith only[B,C,E,W,a5,b1,bad62,d0,d1,d8,e1,j,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t]
         ·rcases rowX63 with rowX63|rowX63
          ·linarith only[B,C,E,W,rowX63,a5,bad62,d0,d8,e0,plusaug104,plusaug18,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,pluscut25,plusyz,t,w]
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[B,C,E,a5,b1,bad62,d0,d5,d8,j,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t]
            ·rcases plusaug56 with plusaug56|plusaug56
             ·rcases f with f|f|f
              ·linarith only[a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20]
              ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,C,E,rowX63,a5,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t]
               ·linarith only[B,C,E,a5,a9,bad62,d0,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t]
               ·linarith only[C,J,rowX63,bad62,c2,d0,d2,d7,f,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,pluscut20,plusyz,t]
               ·linarith only[B,C,E,W,rowX63,a7,bad62,c2,d0,f,j,plusadv12,plusaug104,plusaug33,plusaug35,plusaug56,pluscut0,pluscut1,pluscut20,plusyz,t]
             ·linarith only[B,C,E,a5,b1,bad62,d0,d8,h,j,plusaug18,plusaug29,plusaug33,plusaug35,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t]
           ·linarith only[B,C,E,W,a5,bad62,c4,d9,e1,j,plusaug104,plusaug18,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,pluscut20,pluscut25,plusyz,t,w]
   ·rcases plusaug104 with plusaug104|plusaug104
    ·rcases plusparK with plusparK|plusparK
     ·rcases pluscut10 with pluscut10|pluscut10
      ·rcases c4 with c4|c4
       ·rcases plusaug55 with plusaug55|plusaug55
        ·linarith only[G,c4,j,plusaug26,plusaug55,plusparK,w,y]
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[J,L,b1,bad62,c4,d0,d2,d3,d8,j,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,t,w]
         ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·rcases plusaug55 with plusaug55|plusaug55
         ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
         ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
          ·linarith only[plusaug29,plusboost62]
          ·rcases pluscut1 with pluscut1|pluscut1
           ·linarith only[J,L,b1,bad62,d0,d2,d3,d8,j,plusaug104,plusaug26,plusboost62,pluscut0,pluscut1,pluscut10,plusyz,t,w]
           ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
          ·linarith only[plusboost62,plusparA]
          ·linarith only[d3,plusaug26,plusboost62,plusparK]
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[J,L,b1,bad62,d0,d2,d3,j,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusparA,plusyz,t,w]
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·linarith only[B,E,a7,d3,d4,plusaug33,pluscut1,plusparA,plusparK,w]
          ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w]
          ·linarith only[B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w]
        ·rcases pluscut16 with pluscut16|pluscut16
         ·linarith only[G,J,bad62,c4,d0,d1,j,plusaug104,plusaug26,plusaug29,pluscut0,pluscut16,plusparA,plusparK,t,w]
         ·linarith only[J,bad62,c4,d0,d3,d8,j,plusaug26,plusaug29,pluscut16,plusparA,u,w]
      ·rcases pluscut1 with pluscut1|pluscut1
       ·rcases c4 with c4|c4
        ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
         ·linarith only[plusaug29,plusboost62]
         ·linarith only[J,L,bad62,c4,d0,d3,d5,d8,j,plusaug104,plusaug26,plusboost62,pluscut0,pluscut1,plusyz,t,w]
         ·linarith only[c4,j,plusaug26,plusboost62,y]
         ·linarith only[d3,plusaug26,plusboost62,plusparK]
        ·linarith only[J,L,bad62,c4,d0,d3,d5,e0,e1,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,t,w]
       ·linarith only[B,E,d3,e1,j,plusaug104,pluscut1,pluscut10,plusparK,w,y]
     ·rcases pluscut10 with pluscut10|pluscut10
      ·rcases a2 with a2|a2
       ·rcases c4 with c4|c4
        ·linarith only[J,L,a2,b1,bad62,c4,d0,d2,d8,j,plusaug29,pluscut0,pluscut10,plusparK,plusyz,t,y]
        ·rcases plusintI with plusintI|plusintI
         ·rcases plusaug55 with plusaug55|plusaug55
          ·linarith only[G,J,L,a2,b1,bad62,c4,d0,j,plusaug29,plusaug55,pluscut0,plusintI,plusyz,r,t,w]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·rcases pluscut12 with pluscut12|pluscut12
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,L,a2,bad62,c4,d0,d1,d9,plusaug104,plusboost62,pluscut0,pluscut12,plusintI,plusparA,plusyz,t]
             ·linarith only[plusboost62,plusparA]
             ·linarith only[J,L,a2,d3,plusaug104,plusboost62,pluscut0,pluscut12,plusintI,plusparA,t]
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u]
             ·linarith only[plusboost62,plusparA]
             ·linarith only[J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz]
           ·linarith only[J,b1,bad62,d0,d2,j,plusaug104,plusaug29,plusaug55,pluscut0,pluscut10,plusparA,plusparK,plusyz,r,t]
           ·linarith only[J,L,a2,bad62,d0,d1,d8,d9,j,plusaug104,plusaug29,pluscut0,plusintI,plusparA,t,u]
         ·rcases f with f|f|f
          ·linarith only[J,L,a2,bad62,c4,d0,d8,f,j,plusaug104,plusaug29,pluscut0,plusintI,plusparK,plusyz,t]
          ·linarith only[J,L,a2,bad62,c4,d0,d8,f,j,p,plusaug104,plusaug29,pluscut0,plusintI,plusparK,plusyz,t]
          ·linarith only[J,L,a2,a9,bad62,d0,d8,f,j,plusaug104,plusaug18,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
       ·linarith only[a2,pluscut20]
      ·linarith only[J,b1,bad62,d0,d8,d9,e1,j,plusaug104,plusaug29,pluscut0,pluscut10,plusparK,plusyz,t,y]
    ·rcases c4 with c4|c4
     ·rcases a2 with a2|a2
      ·rcases pluscut25 with pluscut25|pluscut25
       ·rcases plusaug57 with plusaug57|plusaug57
        ·rcases f with f|f|f
         ·linarith only[c2,c4,d0,f,j,p,plusaug26,plusaug57,pluscut25,y]
         ·linarith only[c2,c4,d0,d9,f,j,p,plusaug26,pluscut25,y]
         ·linarith only[J,L,a2,bad62,c2,d0,d8,f,h,j,p,plusaug14,plusaug26,plusaug29,pluscut20,pluscut25,plusyz,r]
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases pluscut19 with pluscut19|pluscut19
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·linarith only[plusaug29,plusboost62]
           ·linarith only[J,L,Q,bad62,c4,d0,d3,d5,d8,h,j,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w]
           ·linarith only[c4,j,plusaug26,plusboost62,y]
           ·linarith only[J,L,Q,bad62,c4,d0,d3,d5,d8,h,j,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz]
          ·rcases f with f|f|f
           ·linarith only[B,E,Q,bad62,c4,d0,d8,f,h,j,plusaug29,plusaug57,pluscut15,pluscut19,plusyz,y]
           ·linarith only[d9,f,p,plusaug57]
           ·linarith only[Q,d9,f,p,plusaug57,pluscut15,pluscut20,pluscut25]
         ·rcases pluscut1 with pluscut1|pluscut1
          ·rcases pluscut16 with pluscut16|pluscut16
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·linarith only[C,c4,j,plusaug26,plusaug33,pluscut15,pluscut16,t,y]
            ·rcases plusaug35 with plusaug35|plusaug35
             ·linarith only[C,a7,plusaug26,plusaug33,plusaug35,pluscut15,pluscut16,t]
             ·rcases f with f|f|f
              ·linarith only[C,J,a7,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,pluscut16,plusyz,r,t]
              ·linarith only[d9,f,p,plusaug57]
              ·linarith only[C,J,L,a7,bad62,c4,d8,d9,f,h,j,p,plusaug18,plusaug26,plusaug33,plusaug35,pluscut1,pluscut20,pluscut25,plusyz,r]
            ·linarith only[C,J,b1,bad62,d0,d8,j,plusaug14,plusaug26,plusaug29,plusaug33,pluscut15,pluscut16,plusyz,t,w]
           ·rcases plusparK with plusparK|plusparK
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·rcases f with f|f|f
              ·linarith only[J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w]
              ·linarith only[d9,f,p,plusaug57]
              ·linarith only[d9,f,p,plusaug26,pluscut20,pluscut25,plusparK,r]
             ·linarith only[c4,j,plusaug26,plusboost62,y]
             ·linarith only[d3,plusaug26,plusboost62,plusparK]
            ·rcases f with f|f|f
             ·linarith only[J,bad62,c4,d0,d8,f,j,plusaug29,pluscut16,plusparK,plusyz,y]
             ·linarith only[d9,f,p,plusaug57]
             ·linarith only[J,L,bad62,d0,d8,d9,f,j,p,plusaug18,plusaug26,plusaug29,pluscut1,pluscut16,pluscut20,pluscut25,plusyz,r]
          ·linarith only[B,E,b1,bad62,d0,d8,h,j,plusaug14,plusaug26,plusaug29,plusaug57,pluscut1,plusyz,r]
       ·rcases a5 with a5|a5
        ·linarith only[G,J,W,a5,bad62,c4,d1,d8,d9,j,plusaug104,plusaug18,plusaug26,plusaug29,pluscut20,plusyz,r]
        ·rcases plusaug55 with plusaug55|plusaug55
         ·linarith only[J,L,a2,c4,j,plusaug104,plusaug26,plusaug55,r,y]
         ·rcases plusparK with plusparK|plusparK
          ·linarith only[J,a5,bad62,c4,d8,d9,j,plusaug104,plusaug18,plusaug26,plusaug29,pluscut0,pluscut25,plusparK,plusyz,r,t]
          ·rcases pluscut15 with pluscut15|pluscut15
           ·linarith only[J,Q,a5,bad62,c4,d8,d9,h,j,plusaug18,plusaug29,plusaug55,pluscut15,pluscut25,plusparK,plusyz,y]
           ·linarith only[J,a5,bad62,c4,d8,d9,j,plusaug18,plusaug26,plusaug29,plusaug55,pluscut15,pluscut25,plusparK,plusyz,r,t]
      ·linarith only[a2,pluscut20]
     ·rcases pluscut1 with pluscut1|pluscut1
      ·rcases plusparK with plusparK|plusparK
       ·rcases plusaug57 with plusaug57|plusaug57
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[a7,plusaug104,plusaug2,plusaug57,plusparK,r]
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·linarith only[J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w]
          ·rcases pluscut19 with pluscut19|pluscut19
           ·linarith only[J,L,b1,bad62,d0,d3,d5,h,plusaug2,plusaug26,plusaug29,plusaug57,pluscut19,plusyz,r,w]
           ·linarith only[B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r]
          ·linarith only[J,L,bad62,c4,d0,d1,d3,plusaug2,plusaug26,plusaug29,plusaug57,pluscut1,plusparA,u,w]
         ·rcases plusaug107 with plusaug107|plusaug107
          ·rcases a5 with a5|a5
           ·linarith only[a5,plusaug2]
           ·linarith only[a5,plusaug107,plusaug2]
          ·rcases a5 with a5|a5
           ·linarith only[a5,p,plusaug107]
           ·rcases pluscut25 with pluscut25|pluscut25
            ·rcases pluscut19 with pluscut19|pluscut19
             ·linarith only[J,L,b1,bad62,d0,d3,d5,h,j,plusaug26,plusaug29,plusaug57,pluscut19,plusyz,r,w]
             ·rcases f with f|f|f
              ·linarith only[B,E,c2,c4,d0,f,p,plusaug104,plusaug57,pluscut19,pluscut25,plusparK,r,y]
              ·linarith only[B,E,c2,c4,d0,f,p,plusaug104,pluscut19,pluscut25,plusparK,r,y]
              ·linarith only[d9,f,p,plusaug26,pluscut20,pluscut25,plusparK,r]
            ·rcases pluscut10 with pluscut10|pluscut10
             ·rcases plusaug75 with plusaug75|plusaug75
              ·linarith only[J,L,d2,d3,j,plusaug104,plusaug26,plusaug57,plusaug75,pluscut1,pluscut10,w]
              ·rcases plusparA with plusparA|plusparA|plusparA
               ·linarith only[J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w]
               ·rcases pluscut19 with pluscut19|pluscut19
                ·linarith only[J,L,a5,b1,bad62,d0,d3,h,j,plusaug18,plusaug26,plusaug29,plusaug57,pluscut19,pluscut25,plusyz,r,w]
                ·linarith only[B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r]
               ·linarith only[J,L,bad62,d0,d1,d3,j,plusaug26,plusaug29,plusaug57,plusaug75,pluscut1,plusparA,u,w]
             ·linarith only[J,L,a5,bad62,d9,e1,h,j,plusaug18,plusaug26,plusaug29,plusaug57,pluscut1,pluscut10,pluscut25,plusparK,plusyz,r]
        ·rcases pluscut19 with pluscut19|pluscut19
         ·rcases f with f|f|f
          ·rcases pluscut15 with pluscut15|pluscut15
           ·linarith only[J,L,Q,bad62,c4,d0,d3,d8,f,h,j,plusaug26,plusaug29,pluscut15,pluscut19,plusyz,w]
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[J,bad62,c4,d0,d3,d8,f,j,plusaug26,plusboost62,pluscut15,plusyz,r,t,w]
            ·linarith only[J,bad62,c4,d0,d3,f,j,plusaug26,plusaug29,plusboost62,pluscut15,plusyz,r,t,w]
            ·linarith only[d3,plusaug26,plusboost62,plusparK]
          ·linarith only[d9,f,p,plusaug57]
          ·linarith only[J,L,a9,bad62,d0,d3,d8,f,h,j,plusaug18,plusaug26,plusaug29,pluscut19,pluscut20,plusyz,r,w]
         ·linarith only[B,E,d3,d8,plusaug57,pluscut19,plusparK,w]
       ·rcases plusintI with plusintI|plusintI
        ·rcases pluscut16 with pluscut16|pluscut16
         ·linarith only[J,L,b1,bad62,c4,d0,d8,h,j,plusaug29,pluscut1,pluscut16,plusintI,plusyz,r]
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·rcases pluscut15 with pluscut15|pluscut15
           ·rcases pluscut12 with pluscut12|pluscut12
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,L,Q,bad62,c4,d0,d1,d9,h,plusboost62,pluscut1,pluscut12,pluscut15,plusintI,plusparA,plusyz]
             ·linarith only[plusboost62,plusparA]
             ·linarith only[J,L,Q,d3,h,plusboost62,pluscut1,pluscut12,pluscut15,plusintI,plusparA]
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u]
             ·linarith only[plusboost62,plusparA]
             ·linarith only[J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz]
           ·linarith only[J,b1,bad62,c4,d0,d8,j,plusaug29,pluscut15,pluscut16,plusintI,plusyz,r,t]
          ·linarith only[J,b1,bad62,c4,d0,j,plusaug29,pluscut0,pluscut16,plusparA,plusparK,plusyz,r,t]
          ·linarith only[J,bad62,d0,d8,d9,j,plusaug29,pluscut16,plusparA,plusparK,u]
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases f with f|f|f
          ·linarith only[J,L,Q,bad62,c4,d0,d8,f,h,j,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz]
          ·linarith only[J,L,Q,bad62,c4,d0,d9,f,h,j,p,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz]
          ·linarith only[J,L,Q,a9,bad62,d0,d8,f,h,j,plusaug18,plusaug29,pluscut1,pluscut15,pluscut20,plusintI,plusparK,plusyz]
         ·rcases f with f|f|f
          ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
           ·linarith only[C,J,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[C,J,a7,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t]
            ·linarith only[C,J,a7,bad62,c4,d0,d8,f,j,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
           ·linarith only[C,J,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t,w]
          ·linarith only[J,L,bad62,c4,d0,d9,f,j,p,plusaug26,plusaug29,pluscut1,pluscut15,plusparK,plusyz,r,t]
          ·linarith only[J,L,a9,bad62,d0,d8,f,h,j,plusaug18,plusaug26,plusaug29,pluscut1,pluscut15,pluscut20,plusyz,r,t]
      ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
       ·linarith only[B,C,E,b1,bad62,c4,d0,d8,j,plusaug104,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,plusyz,t]
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·rcases plusaug35 with plusaug35|plusaug35
         ·linarith only[B,C,E,b1,bad62,d0,d1,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t]
         ·rcases f with f|f|f
          ·linarith only[B,C,E,bad62,c4,d0,d7,f,j,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t]
          ·linarith only[B,C,J,bad62,c4,d0,d7,f,j,p,plusadv12,plusaug104,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t]
          ·linarith only[B,C,J,a9,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
        ·linarith only[B,C,E,a7,b1,bad62,d0,d1,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,plusyz,t]
        ·rcases pluscut25 with pluscut25|pluscut25
         ·rcases f with f|f|f
          ·linarith only[B,C,E,bad62,c2,c4,d0,d5,d7,d8,f,h,p,plusadv12,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,y]
          ·linarith only[B,C,E,bad62,c2,c4,d0,d7,d9,f,h,p,plusadv12,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t,y]
          ·linarith only[C,J,W,bad62,c2,c4,d0,d7,d8,f,h,p,plusadv12,plusaug26,plusaug29,plusaug33,pluscut20,pluscut25,plusyz,y]
         ·rcases a5 with a5|a5
          ·rcases rowX63 with rowX63|rowX63
           ·linarith only[C,J,W,rowX63,a5,bad62,d0,d7,d9,e0,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t]
           ·rcases f with f|f|f
            ·linarith only[C,J,rowX63,a5,bad62,d0,d7,d8,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t]
            ·linarith only[C,J,rowX63,a5,bad62,d0,d7,d8,f,j,p,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t]
            ·linarith only[C,J,rowX63,a5,bad62,d0,d7,d8,f,h,j,plusadv12,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t]
          ·rcases plusaug56 with plusaug56|plusaug56
           ·rcases pluscut10 with pluscut10|pluscut10
            ·rcases a2 with a2|a2
             ·rcases f with f|f|f
              ·linarith only[C,J,L,a2,bad62,d0,d2,d7,f,j,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,plusyz,t]
              ·linarith only[C,J,L,a2,bad62,d0,d2,d7,f,j,p,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,plusyz,t]
              ·linarith only[C,J,L,a2,a9,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut20,plusyz,t]
             ·linarith only[a2,pluscut20]
            ·rcases a2 with a2|a2
             ·linarith only[C,J,L,a2,a5,bad62,c4,d0,d7,e1,h,plusadv12,plusaug18,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,pluscut25,plusyz,t]
             ·linarith only[a2,pluscut20]
           ·linarith only[B,C,E,a5,b1,bad62,d0,d7,d8,h,j,plusadv12,plusaug18,plusaug29,plusaug33,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t]
        ·rcases plusparK with plusparK|plusparK
         ·linarith only[B,E,d8,plusaug104,plusaug26,pluscut1,plusparK,r]
         ·rcases plusaug35 with plusaug35|plusaug35
          ·linarith only[B,C,E,a7,b1,bad62,c4,d0,d1,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,pluscut1,plusyz]
          ·rcases plusintI with plusintI|plusintI
           ·linarith only[B,J,a7,bad62,c4,d0,d1,d8,j,plusadv12,plusaug104,plusaug35,pluscut1,plusintI,plusyz,r,u]
           ·rcases pluscut10 with pluscut10|pluscut10
            ·rcases a2 with a2|a2
             ·rcases rowX63 with rowX63|rowX63
              ·rcases c5 with c5|c5
               ·rcases plusaug56 with plusaug56|plusaug56
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·rcases f with f|f|f
                  ·linarith only[J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz]
                  ·linarith only[J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz]
                  ·linarith only[J,L,Q,a2,a7,bad62,c5,d0,d2,d9,f,h,j,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz]
                 ·rcases f with f|f|f
                  ·linarith only[C,J,L,a2,a7,bad62,d0,d2,d8,f,j,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t]
                  ·linarith only[C,J,L,a2,a7,bad62,d0,d2,d8,f,j,p,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t]
                  ·linarith only[C,J,L,a2,a7,bad62,c5,d0,d2,d8,f,j,p,plusaug26,plusaug33,plusaug35,plusaug56,pluscut10,pluscut15,plusyz,r,t]
                ·linarith only[B,C,E,a7,b1,bad62,d0,d2,d8,h,j,plusadv12,plusaug26,plusaug33,plusaug35,plusaug56,pluscut1,pluscut10,plusyz]
               ·rcases a5 with a5|a5
                ·linarith only[C,J,W,rowX63,a5,a7,bad62,d0,d9,e0,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut20,plusparK,plusyz,t]
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·linarith only[J,L,Q,rowX63,a2,a5,a7,bad62,c5,d0,h,plusadv12,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz]
                 ·rcases f with f|f|f
                  ·linarith only[C,J,L,a2,a7,bad62,d0,d2,d8,f,j,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t]
                  ·linarith only[C,J,L,a2,a7,bad62,d0,d2,d8,f,j,p,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t]
                  ·linarith only[C,J,L,rowX63,a2,a7,bad62,d0,d2,d8,f,j,plusaug18,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,pluscut20,plusyz,r,t]
              ·rcases pluscut15 with pluscut15|pluscut15
               ·rcases plusaug107 with plusaug107|plusaug107
                ·rcases a5 with a5|a5
                 ·rcases f with f|f|f
                  ·linarith only[J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz]
                  ·linarith only[J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz]
                  ·linarith only[J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz]
                 ·rcases f with f|f|f<;>linarith only[J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz]
                ·rcases f with f|f|f
                 ·linarith only[J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz]
                 ·linarith only[J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz]
                 ·linarith only[J,L,Q,a2,a7,bad62,d0,d8,f,h,j,p,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz]
               ·rcases f with f|f|f
                ·linarith only[C,J,L,a2,a7,bad62,d0,d2,d8,f,j,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t]
                ·linarith only[C,J,L,a2,a7,bad62,d0,d2,d8,f,j,p,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t]
                ·linarith only[C,J,L,rowX63,a2,a7,bad62,d0,d8,f,h,j,plusaug18,plusaug26,plusaug33,plusaug35,pluscut15,pluscut20,plusyz,r,t]
             ·linarith only[a2,pluscut20]
            ·rcases a2 with a2|a2
             ·rcases c5 with c5|c5
              ·rcases pluscut15 with pluscut15|pluscut15
               ·rcases f with f|f|f
                ·linarith only[J,L,Q,a2,a7,bad62,c4,d0,d8,e1,f,h,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz]
                ·linarith only[J,L,Q,a2,a7,bad62,c4,d0,e1,f,h,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz]
                ·linarith only[C,J,L,Q,a2,a7,bad62,c4,d0,d9,e1,f,h,plusadv12,plusaug18,plusaug33,plusaug35,pluscut10,pluscut15,pluscut20,plusparK,plusyz]
               ·rcases f with f|f|f
                ·linarith only[C,J,a7,bad62,c4,d0,d8,f,j,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
                ·linarith only[C,J,L,a2,a7,bad62,c4,d0,d8,f,j,p,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
                ·linarith only[C,J,L,a2,a7,bad62,c5,d0,d8,f,h,j,p,plusaug18,plusaug26,plusaug33,plusaug35,pluscut15,pluscut20,plusyz,r,t]
              ·rcases a5 with a5|a5
               ·linarith only[B,C,E,W,a5,a7,bad62,d0,d8,d9,e1,h,j,plusadv12,plusaug18,plusaug33,plusaug35,pluscut1,pluscut10,pluscut20,plusyz]
               ·linarith only[C,J,L,a2,a5,a7,bad62,c5,d0,d8,d9,e1,h,j,plusaug18,plusaug26,plusaug33,plusaug35,pluscut10,pluscut20,plusyz,r,t]
             ·linarith only[a2,pluscut20]
       ·rcases plusaug35 with plusaug35|plusaug35
        ·linarith only[B,C,E,b1,bad62,c4,d0,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t]
        ·rcases pluscut25 with pluscut25|pluscut25
         ·rcases f with f|f|f
          ·linarith only[B,C,E,bad62,c2,c4,d0,d5,d8,f,h,p,plusaug29,plusaug33,plusaug35,pluscut1,pluscut25,plusyz,y]
          ·linarith only[B,C,E,bad62,c2,c4,d0,f,p,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t,y]
          ·linarith only[B,C,J,bad62,c2,c4,d0,d8,d9,f,h,p,plusaug26,plusaug33,plusaug35,pluscut1,pluscut20,pluscut25,plusyz,y]
         ·rcases a5 with a5|a5
          ·rcases rowX63 with rowX63|rowX63
           ·linarith only[B,C,J,rowX63,a5,bad62,d0,d9,e0,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
           ·rcases f with f|f|f
            ·linarith only[B,C,E,rowX63,a5,a7,bad62,d0,d8,f,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
            ·linarith only[B,C,rowX63,a5,a7,bad62,d0,d8,d9,f,p,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,C,E,rowX63,a5,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
             ·linarith only[B,C,E,a9,bad62,d0,d8,f,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
             ·linarith only[B,C,J,rowX63,bad62,d0,d7,d8,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,t]
             ·linarith only[B,C,E,rowX63,a5,a7,bad62,d0,d8,f,plusadv12,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases f with f|f|f
            ·linarith only[B,C,J,bad62,d0,d2,d8,f,j,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t]
            ·linarith only[B,C,J,bad62,d0,d2,d8,f,j,p,plusaug104,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,w]
            ·rcases c5 with c5|c5
             ·linarith only[C,J,bad62,c5,d0,d2,d8,d9,f,j,p,plusaug104,plusaug26,plusaug33,plusaug35,pluscut0,pluscut10,plusyz,t,w]
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[B,C,J,rowX63,a5,bad62,c5,d0,d8,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t]
              ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
               ·linarith only[B,C,J,rowX63,a7,bad62,d0,d8,f,j,plusaug104,plusaug18,plusaug2,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,w]
               ·linarith only[B,C,J,rowX63,a7,bad62,d0,d8,f,plusaug104,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,w]
               ·rcases plusaug107 with plusaug107|plusaug107
                ·linarith only[a5,plusaug107,plusaug2]
                ·linarith only[B,C,J,bad62,c5,d0,d8,f,j,p,plusaug104,plusaug107,plusaug18,plusaug26,plusaug33,plusaug35,pluscut1,pluscut20,plusyz,t,w]
           ·linarith only[B,C,J,a5,bad62,c4,d0,d8,e1,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,pluscut25,plusyz,t]
  ·rcases pluscut1 with pluscut1|pluscut1
   ·rcases pluscut25 with pluscut25|pluscut25
    ·rcases pluscut19 with pluscut19|pluscut19
     ·rcases f with f|f|f
      ·rcases pluscut15 with pluscut15|pluscut15
       ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
        ·linarith only[plusaug29,plusboost62]
        ·linarith only[J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w]
        ·linarith only[J,L,Q,bad62,d0,d3,f,h,j,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz,w,y]
        ·linarith only[J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz]
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
         ·linarith only[plusaug29,plusboost62]
         ·linarith only[J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w]
         ·linarith only[plusboost62,plusparA]
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·linarith only[C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
          ·linarith only[C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
          ·linarith only[C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t]
        ·linarith only[J,bad62,d0,d3,f,j,plusaug26,plusaug29,pluscut15,plusparA,plusyz,r,t,w,y]
        ·linarith only[J,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug29,pluscut15,plusparA,r,t,u]
      ·linarith only[J,L,bad62,d0,d3,d9,f,j,p,plusaug26,plusaug29,pluscut0,pluscut19,plusyz,r,t,w,y]
      ·linarith only[J,L,W,bad62,c2,d0,d3,d8,d9,f,h,j,p,plusaug26,plusaug29,pluscut19,pluscut25,plusyz,r]
     ·rcases c5 with c5|c5
      ·rcases plusparK with plusparK|plusparK
       ·linarith only[B,E,W,c5,p,plusaug14,plusaug26,pluscut0,pluscut19,plusparK,w]
       ·rcases c4 with c4|c4
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases f with f|f|f
          ·linarith only[J,L,Q,bad62,c4,d0,d8,f,h,j,plusaug29,pluscut1,pluscut15,plusparK,plusyz,y]
          ·linarith only[c2,c4,d0,d9,f,j,p,plusaug26,pluscut25,y]
          ·linarith only[Q,c2,c4,c5,d0,d9,f,j,p,plusaug26,pluscut15,pluscut25,y]
         ·rcases plusaug35 with plusaug35|plusaug35
          ·linarith only[B,E,Q,W,bad62,c5,d0,d5,d8,h,j,p,plusaug29,plusaug35,pluscut15,pluscut19,plusyz,r,y]
          ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
           ·linarith only[B,C,W,bad62,c5,d0,d5,d8,j,p,plusaug14,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,pluscut19,plusparK,plusyz,t]
           ·rcases f with f|f|f
            ·linarith only[C,J,a7,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t]
            ·linarith only[C,J,L,a7,bad62,d0,d9,f,j,p,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusparK,plusyz,t,y]
            ·linarith only[C,J,L,W,a7,bad62,c4,d0,d8,d9,f,h,j,plusaug26,plusaug33,plusaug35,pluscut1,plusyz,r]
           ·linarith only[B,C,J,W,bad62,c5,d0,d5,d8,j,p,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,pluscut19,plusparK,plusyz,t]
        ·rcases plusaug35 with plusaug35|plusaug35
         ·linarith only[B,Q,W,b1,bad62,c4,c5,d0,d5,d8,h,p,plusaug29,plusaug35,pluscut0,pluscut19,plusparK,plusyz,y]
         ·rcases f with f|f|f
          ·linarith only[B,J,Q,W,bad62,c4,c5,d0,d8,e0,f,h,p,plusaug26,plusaug29,plusaug35,pluscut19,plusparK,plusyz]
          ·linarith only[B,Q,W,bad62,c2,c4,c5,d0,f,h,p,plusaug26,plusaug29,plusaug35,pluscut19,pluscut25,plusparK,plusyz,r,y]
          ·linarith only[B,J,Q,W,bad62,c4,c5,d0,d8,e0,f,h,p,plusaug26,plusaug29,plusaug35,pluscut19,plusyz,r]
      ·rcases a5 with a5|a5
       ·linarith only[B,J,W,a5,b1,bad62,c2,d0,d5,d8,h,j,p,plusaug26,plusaug29,pluscut19,pluscut25,plusyz,r]
       ·rcases plusaug107 with plusaug107|plusaug107
        ·linarith only[B,J,W,a5,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug26,plusaug29,pluscut19,pluscut25,plusyz,r]
        ·rcases pluscut15 with pluscut15|pluscut15
         ·linarith only[c5,plusaug107,pluscut15]
         ·rcases c4 with c4|c4
          ·rcases plusaug57 with plusaug57|plusaug57
           ·linarith only[J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y]
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·linarith only[B,C,E,W,a5,bad62,c4,c5,d0,d3,d5,d8,j,plusaug29,plusaug33,plusaug57,pluscut19,plusyz,t,y]
            ·linarith only[B,C,E,W,a5,a7,bad62,c4,c5,d0,d5,d8,j,plusaug29,plusaug33,plusaug57,pluscut19,plusyz,r,t,y]
            ·linarith only[B,C,E,W,a5,b1,bad62,c4,c5,d0,d5,d8,j,plusaug29,plusaug33,plusaug57,pluscut19,plusyz,t,y]
          ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
           ·rcases f with f|f|f
            ·linarith only[B,C,E,bad62,c2,c4,d0,d8,e0,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t]
            ·linarith only[B,C,E,bad62,c2,c4,d0,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y]
            ·linarith only[B,C,E,W,bad62,c2,c4,d0,d3,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y]
           ·rcases f with f|f|f
            ·linarith only[B,C,E,W,a7,bad62,c2,c4,c5,d0,d8,e0,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t]
            ·linarith only[B,C,E,W,a7,bad62,c2,c4,c5,d0,f,p,plusaug26,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y]
            ·linarith only[C,J,L,W,a7,bad62,c2,c5,d0,d8,f,h,j,p,plusaug26,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,r,t]
           ·rcases f with f|f|f
            ·linarith only[B,C,E,bad62,c2,c4,d0,d8,e0,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,w]
            ·linarith only[B,C,E,W,bad62,c2,c4,c5,d0,f,p,plusaug26,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y]
            ·linarith only[B,C,E,W,bad62,c2,c4,c5,d0,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y]
    ·rcases a5 with a5|a5
     ·rcases plusaug75 with plusaug75|plusaug75
      ·linarith only[J,L,W,a5,d3,j,plusaug75,pluscut1,w]
      ·rcases pluscut20 with pluscut20|pluscut20
       ·rcases pluscut10 with pluscut10|pluscut10
        ·rcases plusaug104 with plusaug104|plusaug104
         ·rcases f with f|f|f
          ·linarith only[J,W,a9,bad62,c2,d0,d3,d8,e0,f,plusaug104,plusaug29,plusaug75,pluscut0,pluscut20,plusyz,t,w]
          ·linarith only[J,L,a9,bad62,c2,d0,d3,f,p,plusaug104,plusaug26,plusaug29,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,w]
          ·linarith only[J,L,a9,bad62,c2,d0,d3,f,plusaug104,plusaug26,plusaug29,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,w]
         ·rcases plusaug35 with plusaug35|plusaug35
          ·rcases f with f|f|f
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[J,W,bad62,c2,d0,d2,d3,d8,e0,f,h,plusaug75,plusboost62,pluscut10,pluscut20,plusyz,r,w]
            ·linarith only[J,W,bad62,c2,d0,d2,d3,f,h,plusaug104,plusaug29,plusaug75,plusboost62,pluscut10,pluscut20,plusyz,r,w]
            ·linarith only[J,L,W,a9,bad62,c2,d0,d2,d3,d8,f,h,plusaug29,plusaug75,plusboost62,pluscut1,pluscut10,pluscut20,plusyz]
           ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases plusaug57 with plusaug57|plusaug57
             ·linarith only[J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w]
             ·rcases pluscut15 with pluscut15|pluscut15
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·linarith only[plusaug29,plusboost62]
               ·linarith only[J,Q,W,a9,bad62,c2,d0,d3,d8,f,h,plusaug57,plusaug75,plusboost62,pluscut15,pluscut20,plusyz,w]
               ·linarith only[plusboost62,plusparA]
               ·linarith only[J,Q,W,a9,bad62,c2,d0,d3,d8,f,h,plusaug29,plusaug57,plusaug75,plusboost62,pluscut15,pluscut20,plusyz]
              ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
               ·linarith only[J,W,a7,a9,bad62,d0,d2,d8,f,j,plusaug2,plusaug29,plusaug35,plusaug75,pluscut10,pluscut15,plusyz,r,t]
               ·linarith only[J,W,a9,bad62,d0,d2,d8,f,plusaug2,plusaug26,plusaug29,plusaug35,plusaug57,pluscut10,pluscut15,plusyz,r,t]
               ·linarith only[a5,plusaug2]
            ·rcases pluscut19 with pluscut19|pluscut19
             ·linarith only[J,L,W,a9,bad62,d0,d3,f,h,j,plusaug26,plusaug29,pluscut19,plusparA,plusyz,r,w]
             ·linarith only[B,E,W,a9,bad62,d0,d2,f,plusaug104,plusaug26,plusaug29,plusaug35,plusaug75,pluscut0,pluscut10,pluscut19,plusparA,plusyz,t]
            ·linarith only[J,L,W,a9,bad62,d0,d3,d8,f,h,plusaug26,plusaug29,plusaug75,pluscut1,plusparA,r,w]
          ·rcases plusaug56 with plusaug56|plusaug56
           ·linarith only[J,L,W,a9,b1,bad62,d0,d2,j,plusaug104,plusaug26,plusaug35,plusaug56,pluscut0,pluscut1,pluscut10,plusyz,r,t]
           ·rcases f with f|f|f
            ·linarith only[J,L,W,bad62,c2,d0,d2,d3,d8,e0,f,h,plusaug35,plusaug75,pluscut1,pluscut10,pluscut20,plusyz,r]
            ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·rcases pluscut15 with pluscut15|pluscut15
              ·linarith only[J,Q,W,a9,bad62,c2,d0,d3,e0,f,h,plusaug35,plusaug75,pluscut15,pluscut20,plusparA,plusyz,w]
              ·linarith only[J,L,W,a9,bad62,d0,d2,d8,f,h,j,plusaug26,plusaug35,pluscut1,pluscut10,pluscut15,plusyz,r,t]
             ·linarith only[J,W,a9,bad62,d0,d2,d3,f,h,j,plusaug26,plusaug35,plusaug56,pluscut10,plusparA,plusyz,r]
             ·linarith only[J,L,W,a9,bad62,d0,d1,d2,d3,d8,f,h,plusaug26,plusaug35,plusaug75,pluscut1,pluscut10,plusparA]
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·linarith only[C,J,W,a5,bad62,d0,d3,d5,e1,h,j,plusaug26,plusaug29,plusaug33,plusaug75,pluscut10,plusyz,r]
         ·linarith only[C,J,W,a5,a7,bad62,d0,d1,d8,d9,e1,h,plusaug29,plusaug33,plusaug75,pluscut10,plusyz,r,u]
         ·linarith only[C,J,W,a5,bad62,d0,d3,d5,e1,h,j,plusaug26,plusaug29,plusaug33,plusaug75,pluscut10,plusyz,r]
       ·linarith only[J,L,W,a9,bad62,d0,d8,d9,h,j,plusaug18,plusaug26,plusaug29,pluscut1,pluscut20,plusyz,r,w]
     ·rcases pluscut20 with pluscut20|pluscut20
      ·rcases plusaug75 with plusaug75|plusaug75
       ·linarith only[J,L,W,a5,d3,j,plusaug75,pluscut1,pluscut20,pluscut25,w]
       ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
        ·linarith only[plusaug29,plusboost62]
        ·rcases plusintI with plusintI|plusintI
         ·linarith only[J,L,W,a5,a9,bad62,d0,d1,d8,h,plusaug18,plusaug75,plusboost62,pluscut1,pluscut25,plusintI,plusyz,r,w]
         ·rcases pluscut15 with pluscut15|pluscut15
          ·rcases f with f|f|f
           ·linarith only[W,a5,c2,d0,d3,f,pluscut20,pluscut25,plusintI]
           ·linarith only[J,W,a9,bad62,c2,d0,d3,e0,f,p,plusaug26,plusaug75,plusboost62,pluscut0,pluscut20,plusyz,r,t,w]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[Q,W,a9,c2,d0,d3,e0,f,plusaug75,pluscut15,pluscut20,plusintI,plusparA]
            ·linarith only[J,L,W,a9,bad62,d0,f,h,plusaug26,plusaug75,plusboost62,pluscut0,pluscut1,plusparA,plusyz,r,t,w]
            ·linarith only[J,Q,W,a9,bad62,d0,d1,d3,d8,f,plusaug26,plusaug75,plusboost62,pluscut15,plusparA,r,w]
          ·linarith only[J,L,W,a5,a9,bad62,d0,d8,h,j,plusaug18,plusaug26,plusboost62,pluscut1,pluscut15,pluscut25,plusyz,r,t,w]
        ·rcases plusintI with plusintI|plusintI
         ·linarith only[J,L,W,a5,a9,bad62,d0,h,plusaug18,plusaug29,plusaug75,plusboost62,pluscut0,pluscut1,pluscut25,plusintI,plusyz,r,t,w]
         ·rcases pluscut15 with pluscut15|pluscut15
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[plusboost62,plusparA]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[a7,plusaug2,plusintI]
            ·rcases plusaug56 with plusaug56|plusaug56
             ·linarith only[J,L,W,a5,a9,bad62,d0,plusaug18,plusaug2,plusaug26,plusaug29,plusaug56,plusaug75,pluscut0,pluscut1,pluscut25,plusyz,r,t,w]
             ·rcases pluscut19 with pluscut19|pluscut19
              ·linarith only[J,L,Q,W,a5,a9,bad62,d0,d3,h,plusaug18,plusaug2,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusparA,plusyz,w]
              ·linarith only[B,E,Q,W,a5,a9,bad62,d0,h,plusaug18,plusaug2,plusaug29,plusaug56,pluscut15,pluscut19,pluscut25,plusintI,plusparA,plusyz,w]
            ·linarith only[a5,plusaug2,pluscut20,pluscut25]
           ·linarith only[J,Q,W,a5,a9,bad62,d0,d1,d3,h,plusaug18,plusaug26,plusaug29,plusaug75,plusboost62,pluscut15,pluscut25,plusparA,w]
          ·linarith only[J,L,W,a5,a9,bad62,d0,h,j,plusaug18,plusaug26,plusaug29,plusboost62,pluscut1,pluscut15,pluscut25,plusyz,r,t,w]
        ·rcases plusparK with plusparK|plusparK
         ·linarith only[d3,plusaug26,plusboost62,plusparK]
         ·rcases pluscut16 with pluscut16|pluscut16
          ·rcases pluscut15 with pluscut15|pluscut15
           ·linarith only[J,L,Q,W,a5,a9,bad62,d0,h,plusaug18,plusaug29,plusaug75,plusboost62,pluscut1,pluscut15,pluscut16,pluscut25,plusparK,plusyz]
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·linarith only[C,J,L,W,a5,a9,bad62,d0,j,plusaug18,plusaug26,plusaug29,plusaug33,plusboost62,pluscut1,pluscut15,pluscut16,pluscut25,plusparK,plusyz,t]
            ·linarith only[C,J,L,W,a5,a7,a9,bad62,d0,d8,h,j,plusaug18,plusaug26,plusaug29,plusaug33,plusboost62,pluscut1,pluscut15,pluscut25,plusyz,t]
            ·linarith only[C,J,L,W,a5,a9,bad62,d0,d8,j,plusaug18,plusaug26,plusaug29,plusaug33,plusboost62,pluscut1,pluscut15,pluscut16,pluscut25,plusyz,t]
          ·linarith only[J,W,a5,a9,bad62,d0,d3,d8,j,plusaug18,plusaug29,plusaug75,plusboost62,pluscut16,pluscut25,plusparK,plusyz]
      ·linarith only[J,L,W,a9,bad62,d0,d8,d9,h,j,plusaug18,plusaug26,plusaug29,pluscut1,pluscut20,plusyz,r,w]
   ·rcases pluscut20 with pluscut20|pluscut20
    ·rcases plusaug107 with plusaug107|plusaug107
     ·rcases a5 with a5|a5
      ·rcases pluscut10 with pluscut10|pluscut10
       ·rcases plusaug104 with plusaug104|plusaug104
        ·rcases c4 with c4|c4
         ·linarith only[V,a5,c4,d3,j]
         ·rcases rowX63 with rowX63|rowX63
          ·rcases plusintI with plusintI|plusintI
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·linarith only[plusaug29,plusboost62]
            ·linarith only[B,J,W,rowX63,a5,b1,bad62,c4,d0,d1,d8,plusboost62,pluscut1,plusintI,plusyz,w]
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[plusboost62,plusparA]
             ·linarith only[J,W,rowX63,b1,bad62,c4,d0,j,plusaug104,plusaug29,pluscut0,plusintI,plusparA,plusyz,r,t,w]
             ·linarith only[B,J,rowX63,a5,bad62,c2,c4,d0,d1,plusaug29,plusboost62,pluscut1,pluscut20,plusintI,plusparA,u]
            ·linarith only[G,J,W,rowX63,bad62,c4,d0,d3,d5,d8,plusaug104,plusaug29,plusboost62,pluscut0,plusintI,plusyz,t]
           ·rcases plusaug55 with plusaug55|plusaug55
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[G,V,rowX63,a5,e0,plusaug26,plusaug55,plusparA]
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[a7,plusaug2,plusintI]
              ·rcases plusparK with plusparK|plusparK
               ·linarith only[B,E,W,a9,plusaug2,plusaug26,pluscut1,plusparA,plusparK,w,y]
               ·rcases f with f|f|f
                ·linarith only[J,W,bad62,c2,d0,d2,d3,f,plusaug2,plusaug29,pluscut0,pluscut10,pluscut20,plusintI,plusparA,plusparK,plusyz,t,y]
                ·linarith only[J,a9,bad62,c2,d0,f,p,plusaug104,plusaug2,plusaug29,pluscut0,pluscut20,plusintI,plusparA,plusparK,plusyz,t,y]
                ·linarith only[J,a9,bad62,c2,d0,f,plusaug104,plusaug2,plusaug29,pluscut0,pluscut20,plusintI,plusparA,plusparK,plusyz,t,y]
              ·linarith only[a5,plusaug2]
             ·linarith only[G,J,V,rowX63,a5,b1,bad62,c4,d0,d1,plusaug26,plusaug29,plusaug55,plusparA,w]
            ·linarith only[B,E,W,rowX63,a5,bad62,d0,d3,d5,e0,plusaug104,plusaug29,plusaug55,pluscut0,pluscut1,plusintI,plusyz,t]
          ·rcases plusparK with plusparK|plusparK
           ·rcases plusaug55 with plusaug55|plusaug55
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
             ·linarith only[B,E,W,rowX63,a7,pluscut1,plusparA,plusparK,w,y]
             ·linarith only[G,J,rowX63,a5,a7,bad62,c4,d0,d1,plusaug104,plusaug26,plusaug29,plusaug55,pluscut0,plusparA,t,u,w]
            ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
           ·rcases plusintI with plusintI|plusintI
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[B,J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusboost62,pluscut0,pluscut1,pluscut20,plusintI,plusyz,t]
             ·rcases plusparA with plusparA|plusparA|plusparA
              ·linarith only[plusboost62,plusparA]
              ·linarith only[J,W,rowX63,a5,a7,b1,bad62,d0,d2,j,plusaug104,plusaug29,pluscut0,pluscut10,plusintI,plusparA,plusyz,r,t]
              ·linarith only[B,J,W,rowX63,a7,bad62,c2,c4,d0,d1,j,plusaug29,plusboost62,pluscut1,pluscut20,plusintI,plusparA,u]
             ·linarith only[G,J,W,a9,bad62,c4,d0,d3,d5,d8,plusaug104,plusaug29,plusboost62,pluscut0,plusintI,plusyz,t]
            ·rcases f with f|f|f
             ·linarith only[W,a5,c2,d0,d3,f,pluscut20,plusintI]
             ·linarith only[G,J,V,rowX63,a5,a7,bad62,c2,c4,d0,f,plusaug104,plusaug107,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
             ·linarith only[G,J,V,rowX63,a5,a7,bad62,c2,c4,d0,f,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t]
        ·rcases plusaug75 with plusaug75|plusaug75
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[W,a9,d2,j,plusadv12,plusaug104,plusaug2,plusaug75,pluscut10]
           ·linarith only[W,a9,d2,d7,plusadv12,plusaug104,plusaug2,plusaug75,pluscut10]
           ·linarith only[a5,plusaug2]
          ·linarith only[B,E,W,a9,bad62,d0,d2,d5,d8,j,plusadv12,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,t]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[G,J,W,a7,a9,bad62,d0,d2,d5,d8,h,j,plusadv12,plusaug104,plusaug2,plusaug29,pluscut10,plusyz]
           ·rcases f with f|f|f
            ·linarith only[a9,c2,d0,d2,d8,f,plusaug104,plusaug2,plusaug75,pluscut10,pluscut20]
            ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
            ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
             ·linarith only[W,a9,d2,d7,plusadv14,plusaug104,plusaug2,plusaug75,pluscut10]
             ·linarith only[B,E,W,a9,bad62,d0,d2,d8,f,h,plusadv14,plusaug104,plusaug2,plusaug26,plusaug29,pluscut1,pluscut10,plusyz]
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[J,W,rowX63,a5,a7,bad62,d0,d2,d8,e0,f,h,plusadv12,plusadv14,plusaug104,plusaug29,pluscut10,plusyz]
              ·linarith only[J,W,rowX63,a5,a7,bad62,d0,d2,d8,e0,f,h,plusadv12,plusadv14,plusaug29,plusaug75,pluscut10,plusyz]
             ·linarith only[W,a9,d2,d7,plusadv14,plusaug104,plusaug2,plusaug75,pluscut10]
           ·linarith only[a5,plusaug2]
          ·rcases rowX63 with rowX63|rowX63
           ·linarith only[rowX63,a5,d2,plusaug104,plusaug75,pluscut10]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[B,E,a7,b1,bad62,d0,d1,d2,d8,j,plusadv12,plusaug104,plusaug29,plusaug35,pluscut1,pluscut10,plusyz,r]
            ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
             ·linarith only[B,E,W,rowX63,a5,d2,j,plusadv12,plusadv14,plusaug104,plusaug75,pluscut1,pluscut10,plusyz,r]
             ·linarith only[B,E,a7,b1,bad62,d0,d1,d2,d8,j,plusadv12,plusadv14,plusaug104,plusaug35,pluscut1,pluscut10,plusyz,r]
             ·linarith only[B,J,W,rowX63,a5,a7,bad62,d0,d1,d8,plusadv12,plusadv14,plusaug35,plusaug75,pluscut1,plusyz,u]
             ·linarith only[B,E,W,rowX63,a5,d2,j,plusadv12,plusadv14,plusaug104,plusaug75,pluscut1,pluscut10,plusyz,r]
         ·rcases plusaug35 with plusaug35|plusaug35
          ·linarith only[B,E,W,a9,b1,bad62,d0,d1,d2,d8,e0,h,plusaug29,plusaug35,plusaug75,pluscut1,pluscut10,plusyz]
          ·rcases f with f|f|f
           ·linarith only[B,E,W,a9,bad62,c2,d0,d2,d8,e0,f,h,plusaug29,plusaug35,plusaug75,pluscut1,pluscut10,pluscut20,plusyz]
           ·linarith only[a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20]
           ·rcases pluscut15 with pluscut15|pluscut15
            ·linarith only[B,J,Q,W,a9,bad62,c2,d0,e0,f,h,plusaug26,plusaug35,plusaug75,pluscut1,pluscut15,pluscut20,plusyz]
            ·rcases plusaug56 with plusaug56|plusaug56
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[B,J,W,rowX63,bad62,d0,d2,d5,e0,f,plusaug26,plusaug29,plusaug35,plusaug75,pluscut1,pluscut10,pluscut15,plusyz,t]
              ·linarith only[B,J,W,rowX63,a7,bad62,d0,d2,e0,f,plusaug26,plusaug35,plusaug56,plusaug75,pluscut1,pluscut10,pluscut15,plusyz,r,t]
             ·linarith only[B,E,W,a9,bad62,d0,d2,d8,f,h,j,plusaug26,plusaug29,plusaug35,plusaug56,pluscut1,pluscut10,plusyz]
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·linarith only[B,C,E,W,a5,bad62,d0,d3,d5,e1,j,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,r,t,y]
        ·linarith only[C,J,V,W,a5,a7,bad62,d0,d1,d5,d8,d9,e1,j,plusaug29,plusaug33,pluscut10,plusyz,u]
        ·linarith only[B,C,E,W,a5,bad62,d0,d3,d5,e1,j,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,r,t,y]
      ·rcases plusparK with plusparK|plusparK
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[G,plusaug26,plusaug55,plusparA,plusparK,w]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[a7,d3,plusaug2,plusparK,w]
          ·linarith only[B,E,W,a9,plusaug2,plusaug26,pluscut1,plusparA,plusparK,w,y]
          ·linarith only[a5,plusaug107,plusaug2]
         ·linarith only[J,W,a5,bad62,c2,d0,d3,old62,plusaug26,plusaug29,plusaug55,pluscut20,plusparA,plusparK,u]
        ·linarith only[B,E,d3,d8,plusaug55,pluscut1,plusparK,w]
       ·rcases pluscut25 with pluscut25|pluscut25
        ·linarith only[B,J,W,a5,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug26,plusaug29,pluscut1,pluscut25,plusyz,r]
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·rcases plusaug104 with plusaug104|plusaug104
          ·rcases plusaug55 with plusaug55|plusaug55
           ·rcases rowX63 with rowX63|rowX63
            ·linarith only[B,J,rowX63,a5,a7,bad62,d0,d4,plusaug104,plusaug107,plusaug18,plusaug29,plusaug33,plusaug55,pluscut0,pluscut1,pluscut25,plusparK,plusyz,t]
            ·linarith only[J,W,rowX63,a5,a7,bad62,d0,d4,plusaug104,plusaug107,plusaug18,plusaug29,plusaug33,plusaug55,pluscut0,pluscut25,plusparK,plusyz,t,w]
           ·rcases c4 with c4|c4
            ·linarith only[V,a5,c4,d3,j,plusaug107]
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusaug55,plusboost62,pluscut0,pluscut20,plusparK,plusyz,t]
             ·linarith only[B,W,a5,a9,bad62,d0,j,plusaug104,plusaug18,plusaug29,plusaug55,plusboost62,pluscut0,pluscut1,pluscut25,plusparK,plusyz,r,t,w]
             ·rcases f with f|f|f
              ·linarith only[J,W,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
              ·linarith only[J,W,bad62,c2,c4,d0,d3,d8,f,p,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
              ·linarith only[J,W,a9,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
          ·linarith only[B,C,E,a5,b1,bad62,d0,d8,j,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t]
         ·rcases plusaug104 with plusaug104|plusaug104
          ·rcases plusaug55 with plusaug55|plusaug55
           ·rcases c4 with c4|c4
            ·linarith only[V,a5,a7,c4,d4,j,plusaug107,plusaug26,plusaug33,plusaug55]
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[J,a7,a9,b1,bad62,c2,c4,d0,plusaug104,plusaug2,plusaug29,plusaug55,pluscut0,pluscut20,plusyz,r,t,y]
             ·rcases plusaug35 with plusaug35|plusaug35
              ·linarith only[a7,d4,plusaug26,plusaug33,plusaug35,plusaug55]
              ·rcases f with f|f|f
               ·linarith only[B,C,W,a7,bad62,c2,d0,d4,f,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut20,plusparK,plusyz,t,y]
               ·linarith only[J,W,a7,bad62,c2,d0,d4,f,p,plusaug104,plusaug107,plusaug2,plusaug33,plusaug35,plusaug55,pluscut0,pluscut20,plusparK,plusyz,t,y]
               ·linarith only[J,W,a7,a9,bad62,c2,d0,d4,f,plusaug104,plusaug2,plusaug33,plusaug35,plusaug55,pluscut0,pluscut20,plusparK,plusyz,t,y]
             ·linarith only[a5,plusaug107,plusaug2]
           ·rcases c4 with c4|c4
            ·linarith only[V,a5,c4,d3,j,plusaug107]
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusaug55,plusboost62,pluscut0,pluscut20,plusparK,plusyz,t]
             ·linarith only[B,W,a5,a9,bad62,d0,j,plusaug104,plusaug18,plusaug29,plusaug55,plusboost62,pluscut0,pluscut1,pluscut25,plusparK,plusyz,r,t,w]
             ·rcases f with f|f|f
              ·linarith only[J,W,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
              ·linarith only[J,W,bad62,c2,c4,d0,d3,d8,f,p,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
              ·linarith only[J,W,a9,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
          ·rcases rowX63 with rowX63|rowX63
           ·linarith only[B,C,J,W,rowX63,a5,a7,bad62,d0,e0,plusaug104,plusaug107,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,r,t]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[B,C,E,W,a5,a7,a9,bad62,d0,d1,d8,j,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t]
            ·rcases plusaug55 with plusaug55|plusaug55
             ·rcases plusaug75 with plusaug75|plusaug75
              ·linarith only[C,W,rowX63,a5,a7,plusaug104,plusaug107,plusaug26,plusaug33,plusaug55,plusaug75]
              ·linarith only[C,J,W,rowX63,a5,a7,bad62,d0,e0,h,plusaug18,plusaug26,plusaug33,plusaug35,plusaug55,plusaug75,pluscut25,plusyz,r]
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,C,W,a5,a7,a9,bad62,d0,j,plusadv12,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusyz,t]
               ·linarith only[B,C,E,W,a5,a7,a9,bad62,d0,d8,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t]
               ·linarith only[C,J,W,rowX63,a5,a7,bad62,d0,d8,h,j,plusadv12,plusaug107,plusaug18,plusaug2,plusaug29,plusaug33,pluscut0,pluscut25,plusyz,t]
               ·linarith only[J,W,rowX63,a5,a7,bad62,d0,d1,d8,j,plusadv12,plusaug104,plusaug107,plusaug2,plusaug35,plusyz,r,u]
              ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
               ·linarith only[B,C,E,W,a5,a9,bad62,d0,d7,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusyz,t]
               ·linarith only[B,C,E,W,a5,a7,a9,bad62,d0,d8,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t]
               ·rcases f with f|f|f
                ·linarith only[C,J,W,a5,a7,bad62,c2,d0,d1,d8,f,plusadv14,plusaug104,plusaug107,plusaug2,plusaug33,plusaug35,pluscut0,pluscut20,plusyz,t]
                ·linarith only[C,J,W,a7,bad62,c2,d0,d1,d8,f,old62,plusaug104,plusaug107,plusaug2,plusaug29,plusaug33,plusaug35,pluscut20,plusyz,y]
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[plusadv12,plusadv14]
                  ·linarith only[a7,d8,plusadv12,plusadv14]
                  ·linarith only[J,Q,W,rowX63,a7,bad62,c2,d0,d8,f,h,plusadv12,plusadv14,plusaug2,plusaug29,plusaug55,pluscut15,pluscut20,plusyz]
                  ·linarith only[J,Q,W,a5,a7,bad62,c2,d0,d1,d8,f,plusadv12,plusadv14,plusaug107,plusaug2,plusaug35,plusaug55,pluscut15,pluscut20,plusyz]
                 ·rcases plusaug56 with plusaug56|plusaug56
                  ·linarith only[C,J,W,rowX63,a5,a7,bad62,d0,d8,plusaug107,plusaug18,plusaug26,plusaug33,plusaug35,plusaug56,pluscut15,pluscut25,plusyz,r,t]
                  ·linarith only[B,C,E,a5,a7,a9,bad62,d0,d8,f,h,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug56,pluscut1,pluscut15,pluscut25,plusyz,t]
               ·linarith only[B,C,E,W,a5,a9,bad62,d0,d7,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusyz,t]
              ·linarith only[a5,plusaug107,plusaug2]
         ·rcases plusaug104 with plusaug104|plusaug104
          ·rcases plusaug55 with plusaug55|plusaug55
           ·rcases rowX63 with rowX63|rowX63
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·linarith only[G,V,rowX63,a5,e0,plusaug107,plusaug26,plusaug55,plusparA]
             ·rcases plusaug35 with plusaug35|plusaug35
              ·linarith only[B,W,a5,a7,a9,bad62,d0,d4,j,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusparA,plusparK,plusyz,t]
              ·linarith only[J,rowX63,a5,a7,bad62,d0,d4,plusaug104,plusaug107,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut25,plusparA,plusparK,plusyz,t]
             ·linarith only[G,J,V,rowX63,a5,b1,bad62,d0,d5,old62,plusaug104,plusaug107,plusaug29,pluscut0,plusparA,plusparK,t,u]
            ·rcases plusintI with plusintI|plusintI
             ·linarith only[J,W,rowX63,a5,a7,bad62,d0,plusaug104,plusaug107,plusaug18,plusaug29,plusaug55,pluscut0,pluscut25,plusintI,plusyz,r,t,w,y]
             ·linarith only[J,W,rowX63,a5,a7,bad62,d0,d5,e0,plusaug104,plusaug107,plusaug18,plusaug29,plusaug55,pluscut0,pluscut25,plusintI,plusparK,plusyz,t]
           ·rcases c4 with c4|c4
            ·linarith only[V,a5,c4,d3,j,plusaug107]
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusaug55,plusboost62,pluscut0,pluscut20,plusparK,plusyz,t]
             ·linarith only[B,W,a5,a9,bad62,d0,j,plusaug104,plusaug18,plusaug29,plusaug55,plusboost62,pluscut0,pluscut1,pluscut25,plusparK,plusyz,r,t,w]
             ·rcases f with f|f|f
              ·linarith only[J,W,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
              ·linarith only[J,W,bad62,c2,c4,d0,d3,d8,f,p,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
              ·linarith only[J,W,a9,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t]
          ·rcases f with f|f|f
           ·linarith only[B,C,E,W,a5,bad62,c2,d0,d1,d8,f,j,plusaug104,plusaug107,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,t]
           ·linarith only[B,C,E,W,bad62,c2,d0,d9,f,j,p,plusaug104,plusaug107,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,r,t]
           ·linarith only[B,C,E,W,a9,bad62,c2,d0,d1,d8,f,j,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,t]
     ·rcases pluscut25 with pluscut25|pluscut25
      ·rcases f with f|f|f
       ·linarith only[B,E,bad62,c2,d0,d8,f,h,j,old62,p,plusaug29,pluscut1,pluscut25,plusyz,r,y]
       ·linarith only[B,E,bad62,c2,d0,d9,f,h,j,p,plusaug26,plusaug29,pluscut1,pluscut25,plusyz,r,y]
       ·rcases pluscut15 with pluscut15|pluscut15
        ·linarith only[B,E,Q,W,bad62,c2,d0,d5,d9,f,h,j,p,plusaug29,pluscut1,pluscut15,pluscut25,plusyz,r,y]
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·linarith only[B,C,E,W,bad62,c2,d0,d5,d9,f,j,p,plusaug29,plusaug33,pluscut1,pluscut15,pluscut25,plusyz,r,t,y]
         ·rcases plusaug56 with plusaug56|plusaug56
          ·rcases c5 with c5|c5
           ·linarith only[J,Q,W,bad62,c5,d0,f,h,j,p,plusaug14,plusaug26,plusaug29,plusaug56,plusyz,r,w,y]
           ·rcases plusaug35 with plusaug35|plusaug35
            ·linarith only[B,C,E,W,a7,bad62,c2,d0,f,j,p,plusaug14,plusaug29,plusaug33,plusaug35,plusaug56,pluscut1,pluscut15,pluscut25,plusyz,t,y]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[B,C,E,W,bad62,c2,c5,d0,d7,f,j,p,plusadv12,plusaug26,plusaug29,plusaug33,plusaug35,pluscut1,pluscut25,plusyz,t,y]
             ·linarith only[B,C,E,W,a7,bad62,c2,d0,f,j,p,plusadv12,plusaug14,plusaug29,plusaug33,plusaug56,pluscut1,pluscut15,pluscut25,plusyz,t,y]
             ·linarith only[C,J,W,bad62,c2,d0,d5,d7,d8,f,h,j,p,plusadv12,plusaug14,plusaug26,plusaug29,plusaug33,pluscut25,plusyz]
             ·linarith only[C,J,W,a7,bad62,c2,c5,d0,d8,f,h,j,old62,plusadv12,plusaug14,plusaug26,plusaug33,plusaug35,pluscut25,plusyz,t]
          ·linarith only[B,C,E,W,a7,bad62,c2,d0,d8,f,h,j,p,plusaug26,plusaug29,plusaug33,plusaug56,pluscut1,pluscut25,plusyz,r]
         ·linarith only[B,C,E,W,bad62,c2,d0,d9,f,j,p,plusaug29,plusaug33,pluscut1,pluscut15,pluscut20,pluscut25,plusyz,t,w,y]
      ·linarith only[plusaug107,pluscut20,pluscut25]
    ·rcases plusaug35 with plusaug35|plusaug35
     ·linarith only[G,J,W,a9,bad62,d8,d9,j,plusaug18,plusaug26,plusaug29,plusaug35,pluscut0,pluscut20,plusyz,r,t,w]
     ·rcases a2 with a2|a2
      ·linarith only[J,L,W,a2,a9,bad62,d0,d8,d9,h,j,plusaug18,plusaug26,plusaug29,plusaug35,pluscut20,plusyz,r]
      ·linarith only[a2,pluscut20]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67EbFlat (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤14*k-9*l+12*s+10*a+8*d-11*o+24*(a%2)+24*i-12*b+12*H+12*v:=by
 have old62:=row_g r pr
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
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree67EbFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ey;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
