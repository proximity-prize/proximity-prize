import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (P:0≤ b)
 (a7:0≤ -i+e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (p:0≤ yy)
 (a5:0≤ -g∨0≤ -yy)
 (K:0≤ -s∨0≤ l-2*s+o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (q:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (c1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (d5:0≤ -2*l+4*i+3*m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut102:0≤ (2)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(4))
 (pluscut106:0≤ (-2)-(d+R)∨0≤ (d+R)-(-1))
 (pluscut114:0≤ (-4)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(0))
 (pluscut12:0≤ (0)-(g-yy)∨0≤ (g-yy)-(4))
 (pluscut150:0≤ (8)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(12))
 (pluscut170:0≤ (4)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(8))
 (pluscut172:0≤ (4)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(6))
 (pluscut55:0≤ (-8)-(4*R+2*xr)∨0≤ (4*R+2*xr)-(-4))
 (pluscut6:0≤ (-4)-(4*R+2*xr)∨0≤ (4*R+2*xr)-(0))
 (pluscut67:0≤ (-12)-(4*R+2*xr)∨0≤ (4*R+2*xr)-(-8))
 (pluscut70:0≤ (0)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(2))
 (pluscut80:0≤ (-1)-(d+R)∨0≤ (d+R)-(0))
 (pluscut84:0≤ (-2)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(0))
 (pluscut98:0≤ (0)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(4))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusyz:0≤ z):
 0≤1*k-1*s+1*d+2*z+1*i:=by
 by_contra! bad62
 rcases pluscut6 with pluscut6|pluscut6
 ·rcases pluscut12 with pluscut12|pluscut12
  ·rcases a5 with a5|a5
   ·rcases pluscut84 with pluscut84|pluscut84
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·linarith only[a7,j,plusaug2,pluscut84,plusyz,y]
     ·linarith only[plusaug2,plusaug26,pluscut84,plusyz,y]
     ·linarith only[a5,plusaug2]
    ·rcases pluscut80 with pluscut80|pluscut80
     ·rcases pluscut114 with pluscut114|pluscut114
      ·rcases rowX63 with rowX63|rowX63
       ·rcases plusparK with plusparK|plusparK
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[a7,d3,plusaug2,plusparK,w]
         ·rcases K with K|K
          ·linarith only[K,rowX63,a5,bad62,d3,plusaug2,plusaug26,pluscut80,pluscut84,plusyz,w]
          ·rcases q with q|q|q
           ·linarith only[K,a7,bad62,d3,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,q,w]
           ·linarith only[K,rowX63,a5,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,plusparK,q,w]
           ·linarith only[K,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,plusparK,q,w]
         ·linarith only[a5,plusaug2]
        ·rcases K with K|K
         ·linarith only[K,P,rowX63,a5,b1,bad62,j,pluscut114,pluscut6,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[K,rowX63,a7,a9,bad62,c1,j,plusaug2,pluscut114,pluscut6,pluscut84,plusyz,w]
           ·rcases W with W|W
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·rcases pluscut70 with pluscut70|pluscut70
             ·rcases plusaug90 with plusaug90|plusaug90
              ·linarith only[K,W,rowX63,a5,bad62,c1,e0,plusaug90,pluscut84,plusparK,plusyz,w]
              ·rcases pluscut106 with pluscut106|pluscut106
               ·rcases pluscut55 with pluscut55|pluscut55
                ·linarith only[J,K,L,W,a9,bad62,c1,plusaug2,plusaug26,pluscut106,pluscut55,pluscut84,plusyz,w]
                ·linarith only[B,E,K,W,rowX63,a5,bad62,c1,plusaug2,plusaug90,pluscut55,pluscut84,plusyz,w]
               ·linarith only[K,W,a5,bad62,c1,e0,plusaug90,pluscut106,pluscut70,plusparK,plusyz,w]
             ·linarith only[K,rowX63,a9,bad62,c1,plusaug2,plusaug26,pluscut70,pluscut80,plusyz,w]
           ·linarith only[a5,plusaug2]
       ·rcases plusparK with plusparK|plusparK
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[a7,d3,plusaug2,plusparK,w]
         ·rcases K with K|K
          ·linarith only[K,rowX63,a5,a7,bad62,d3,plusaug2,plusaug26,pluscut80,pluscut84,plusyz,w]
          ·rcases q with q|q|q
           ·linarith only[K,a7,bad62,d3,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,q,w]
           ·linarith only[J,K,L,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut6,pluscut80,pluscut84,plusparK,q,w]
           ·linarith only[K,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,plusparK,q,w]
         ·linarith only[a5,plusaug2]
        ·rcases K with K|K
         ·linarith only[J,K,L,P,b1,bad62,j,pluscut6,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases W with W|W
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[K,rowX63,a7,bad62,c1,j,plusaug2,pluscut114,pluscut6,pluscut84,plusparK,plusyz,w]
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·linarith only[a5,plusaug2]
           ·linarith only[K,W,rowX63,a5,a7,bad62,c1,plusparK,plusyz,w]
      ·rcases K with K|K
       ·linarith only[J,K,L,bad62,d3,j,plusaug26,pluscut114,pluscut6,pluscut80,pluscut84,w]
       ·linarith only[J,K,L,bad62,d3,d5,j,plusaug26,pluscut114,pluscut80,pluscut84,w]
     ·rcases pluscut170 with pluscut170|pluscut170
      ·rcases rowX63 with rowX63|rowX63
       ·rcases plusparK with plusparK|plusparK
        ·rcases K with K|K
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
          ·linarith only[B,E,K,bad62,d3,plusaug26,pluscut170,pluscut80,plusparA,plusyz,w]
          ·linarith only[K,bad62,d3,plusaug26,pluscut170,pluscut6,pluscut80,plusparA,w]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[a7,d3,plusaug2,plusparK,w]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
           ·rcases pluscut55 with pluscut55|pluscut55
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[J,K,L,bad62,d3,d5,plusaug2,plusaug26,plusaug90,pluscut55,w]
             ·rcases pluscut67 with pluscut67|pluscut67
              ·rcases f with f|f|f
               ·linarith only[J,L,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,w]
               ·rcases q with q|q|q
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·rcases pluscut114 with pluscut114|pluscut114
                   ·rcases pluscut102 with pluscut102|pluscut102
                    ·linarith only[B,E,d3,e0,pluscut102,pluscut114,pluscut80,plusparK,plusyz,w]
                    ·linarith only[a7,bad62,d3,d4,f,p,plusaug2,plusaug26,pluscut102,plusyz,q,w]
                   ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut114,pluscut70,plusyz,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
                ·linarith only[J,L,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut170,pluscut67,pluscut84,plusyz,q,w]
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·linarith only[B,E,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut70,pluscut98,plusyz,q,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
               ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,r,w]
              ·linarith only[B,E,d3,plusaug90,pluscut67,plusparK,plusyz,w]
            ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
           ·linarith only[K,bad62,d3,d5,plusaug2,plusaug26,plusparA,w]
          ·linarith only[a5,plusaug2]
        ·rcases K with K|K
         ·linarith only[K,P,b1,bad62,j,pluscut170,pluscut6,pluscut80,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases W with W|W
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[K,P,a7,a9,b1,bad62,c1,j,plusaug2,pluscut84,plusparK,plusyz,w]
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·linarith only[a5,plusaug2]
           ·linarith only[K,W,rowX63,a5,bad62,c1,plusaug26,pluscut80,plusparK,plusyz,w]
       ·rcases plusparK with plusparK|plusparK
        ·rcases K with K|K
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
          ·linarith only[B,E,K,bad62,d3,plusaug26,pluscut170,pluscut80,plusparA,plusyz,w]
          ·linarith only[K,bad62,d3,plusaug26,pluscut170,pluscut6,pluscut80,plusparA,w]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[a7,d3,plusaug2,plusparK,w]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
           ·rcases pluscut55 with pluscut55|pluscut55
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[J,K,L,bad62,d3,d5,plusaug2,plusaug26,plusaug90,pluscut55,w]
             ·rcases pluscut67 with pluscut67|pluscut67
              ·rcases f with f|f|f
               ·linarith only[J,L,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,w]
               ·rcases q with q|q|q
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·rcases pluscut114 with pluscut114|pluscut114
                   ·rcases pluscut102 with pluscut102|pluscut102
                    ·linarith only[B,E,d3,e0,pluscut102,pluscut114,pluscut80,plusparK,plusyz,w]
                    ·linarith only[a7,bad62,d3,d4,f,p,plusaug2,plusaug26,pluscut102,plusyz,q,w]
                   ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut114,pluscut70,plusyz,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
                ·linarith only[J,L,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut170,pluscut67,pluscut84,plusyz,q,w]
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·linarith only[B,E,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut70,pluscut98,plusyz,q,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
               ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,r,w]
              ·linarith only[B,E,d3,plusaug90,pluscut67,plusparK,plusyz,w]
            ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
           ·linarith only[K,bad62,d3,d5,plusaug2,plusaug26,plusparA,w]
          ·linarith only[a5,plusaug2]
        ·rcases K with K|K
         ·linarith only[K,P,b1,bad62,j,pluscut170,pluscut6,pluscut80,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases W with W|W
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[K,P,a7,a9,b1,bad62,c1,j,plusaug2,pluscut84,plusparK,plusyz,w]
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·linarith only[a5,plusaug2]
           ·linarith only[K,W,rowX63,a5,a7,bad62,c1,plusparK,plusyz,w]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·rcases f with f|f|f
        ·linarith only[J,L,a7,bad62,d3,f,j,plusaug2,pluscut6,pluscut84,plusyz,w]
        ·linarith only[J,L,a7,bad62,d3,f,j,p,plusaug2,pluscut170,pluscut84,plusyz,w]
        ·linarith only[J,L,a7,a9,bad62,d3,f,j,plusaug2,pluscut6,pluscut84,plusyz,r,w]
       ·rcases K with K|K
        ·linarith only[J,K,L,bad62,d3,plusaug2,plusaug26,pluscut6,pluscut84,plusyz,w]
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
         ·rcases f with f|f|f
          ·linarith only[bad62,d3,f,plusaug2,plusaug26,pluscut84,plusparA,plusyz,w]
          ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut170,pluscut84,plusyz,w]
          ·rcases pluscut55 with pluscut55|pluscut55
           ·rcases plusaug90 with plusaug90|plusaug90
            ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,plusaug90,pluscut55,pluscut84,r,w]
            ·rcases pluscut67 with pluscut67|pluscut67
             ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,r,w]
             ·rcases c1 with c1|c1
              ·linarith only[B,E,K,a9,bad62,c1,f,plusaug2,plusaug90,pluscut67,pluscut84,plusyz,r]
              ·rcases W with W|W
               ·linarith only[B,E,K,W,a9,bad62,c1,f,plusaug2,plusaug90,pluscut67,pluscut84,plusyz,r]
               ·linarith only[B,E,K,W,bad62,c1,d3,f,plusaug2,plusaug90,pluscut170,pluscut67,plusyz,r]
           ·rcases plusparK with plusparK|plusparK
            ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
            ·rcases c1 with c1|c1
             ·linarith only[K,bad62,c1,plusaug2,plusparK,plusyz]
             ·rcases W with W|W
              ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
              ·linarith only[K,W,bad62,c1,f,plusaug2,plusaug26,pluscut170,pluscut55,plusparA,plusparK,plusyz,r]
         ·linarith only[K,bad62,d3,d5,plusaug2,plusaug26,plusparA,w]
       ·linarith only[a5,plusaug2]
   ·rcases pluscut84 with pluscut84|pluscut84
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·linarith only[a7,j,plusaug2,pluscut84,plusyz,y]
     ·linarith only[plusaug2,plusaug26,pluscut84,plusyz,y]
     ·linarith only[a5,plusaug2,pluscut12]
    ·rcases pluscut80 with pluscut80|pluscut80
     ·rcases pluscut114 with pluscut114|pluscut114
      ·rcases rowX63 with rowX63|rowX63
       ·rcases plusparK with plusparK|plusparK
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[a7,d3,plusaug2,plusparK,w]
         ·rcases K with K|K
          ·linarith only[K,rowX63,a5,bad62,d3,plusaug2,plusaug26,pluscut12,pluscut80,pluscut84,plusyz,w]
          ·rcases q with q|q|q
           ·linarith only[K,a7,bad62,d3,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,q,w]
           ·linarith only[K,rowX63,a5,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut12,pluscut80,pluscut84,plusparK,q,w]
           ·linarith only[K,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,plusparK,q,w]
         ·linarith only[a5,plusaug2,pluscut12]
        ·rcases K with K|K
         ·linarith only[J,K,L,P,b1,bad62,j,pluscut6,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[K,rowX63,a7,a9,bad62,c1,j,plusaug2,pluscut114,pluscut6,pluscut84,plusyz,w]
           ·rcases W with W|W
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·rcases pluscut70 with pluscut70|pluscut70
             ·rcases plusaug90 with plusaug90|plusaug90
              ·linarith only[K,W,rowX63,a5,bad62,c1,e0,plusaug90,pluscut12,pluscut84,plusparK,plusyz,w]
              ·rcases pluscut106 with pluscut106|pluscut106
               ·rcases pluscut55 with pluscut55|pluscut55
                ·linarith only[J,K,L,W,a9,bad62,c1,plusaug2,plusaug26,pluscut106,pluscut55,pluscut84,plusyz,w]
                ·linarith only[B,E,K,W,rowX63,a5,bad62,c1,plusaug2,plusaug90,pluscut12,pluscut55,pluscut84,plusyz,w]
               ·linarith only[K,W,a5,bad62,c1,e0,plusaug90,pluscut106,pluscut12,pluscut70,plusparK,plusyz,w]
             ·linarith only[K,rowX63,a9,bad62,c1,plusaug2,plusaug26,pluscut70,pluscut80,plusyz,w]
           ·linarith only[a5,plusaug2,pluscut12]
       ·rcases plusparK with plusparK|plusparK
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[a7,d3,plusaug2,plusparK,w]
         ·rcases K with K|K
          ·linarith only[K,rowX63,a5,a7,bad62,d3,plusaug2,plusaug26,pluscut12,pluscut80,pluscut84,plusyz,w]
          ·rcases q with q|q|q
           ·linarith only[K,a7,bad62,d3,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,q,w]
           ·linarith only[J,K,L,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut6,pluscut80,pluscut84,plusparK,q,w]
           ·linarith only[K,a7,bad62,d4,d5,plusaug2,plusaug26,pluscut80,pluscut84,plusparK,q,w]
         ·linarith only[a5,plusaug2,pluscut12]
        ·rcases K with K|K
         ·linarith only[J,K,L,P,b1,bad62,j,pluscut6,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases W with W|W
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[K,rowX63,a7,bad62,c1,j,plusaug2,pluscut114,pluscut6,pluscut84,plusparK,plusyz,w]
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·linarith only[a5,plusaug2,pluscut12]
           ·linarith only[K,W,rowX63,a5,a7,bad62,c1,pluscut12,plusparK,plusyz,w]
      ·rcases K with K|K
       ·linarith only[J,K,L,bad62,d3,j,plusaug26,pluscut114,pluscut6,pluscut80,pluscut84,w]
       ·linarith only[J,K,L,bad62,d3,d5,j,plusaug26,pluscut114,pluscut80,pluscut84,w]
     ·rcases pluscut170 with pluscut170|pluscut170
      ·rcases rowX63 with rowX63|rowX63
       ·rcases plusparK with plusparK|plusparK
        ·rcases K with K|K
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
          ·linarith only[B,E,K,bad62,d3,plusaug26,pluscut170,pluscut80,plusparA,plusyz,w]
          ·linarith only[K,bad62,d3,plusaug26,pluscut170,pluscut6,pluscut80,plusparA,w]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[a7,d3,plusaug2,plusparK,w]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
           ·rcases pluscut55 with pluscut55|pluscut55
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[J,K,L,bad62,d3,d5,plusaug2,plusaug26,plusaug90,pluscut55,w]
             ·rcases pluscut67 with pluscut67|pluscut67
              ·rcases f with f|f|f
               ·linarith only[J,L,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,w]
               ·rcases q with q|q|q
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·rcases pluscut114 with pluscut114|pluscut114
                   ·rcases pluscut102 with pluscut102|pluscut102
                    ·linarith only[B,E,d3,e0,pluscut102,pluscut114,pluscut80,plusparK,plusyz,w]
                    ·linarith only[a7,bad62,d3,d4,f,p,plusaug2,plusaug26,pluscut102,plusyz,q,w]
                   ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut114,pluscut70,plusyz,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
                ·linarith only[J,L,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut170,pluscut67,pluscut84,plusyz,q,w]
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·linarith only[B,E,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut70,pluscut98,plusyz,q,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
               ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,r,w]
              ·linarith only[B,E,d3,plusaug90,pluscut67,plusparK,plusyz,w]
            ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
           ·linarith only[K,bad62,d3,d5,plusaug2,plusaug26,plusparA,w]
          ·linarith only[a5,plusaug2,pluscut12]
        ·rcases K with K|K
         ·linarith only[K,P,b1,bad62,j,pluscut170,pluscut6,pluscut80,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases W with W|W
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[K,P,a7,a9,b1,bad62,c1,j,plusaug2,pluscut84,plusparK,plusyz,w]
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·linarith only[a5,plusaug2,pluscut12]
           ·linarith only[K,W,rowX63,a5,bad62,c1,plusaug26,pluscut12,pluscut80,plusparK,plusyz,w]
       ·rcases plusparK with plusparK|plusparK
        ·rcases K with K|K
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
          ·linarith only[B,E,K,bad62,d3,plusaug26,pluscut170,pluscut80,plusparA,plusyz,w]
          ·linarith only[K,bad62,d3,plusaug26,pluscut170,pluscut6,pluscut80,plusparA,w]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[a7,d3,plusaug2,plusparK,w]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
           ·rcases pluscut55 with pluscut55|pluscut55
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[J,K,L,bad62,d3,d5,plusaug2,plusaug26,plusaug90,pluscut55,w]
             ·rcases pluscut67 with pluscut67|pluscut67
              ·rcases f with f|f|f
               ·linarith only[J,L,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,w]
               ·rcases q with q|q|q
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·rcases pluscut114 with pluscut114|pluscut114
                   ·rcases pluscut102 with pluscut102|pluscut102
                    ·linarith only[B,E,d3,e0,pluscut102,pluscut114,pluscut80,plusparK,plusyz,w]
                    ·linarith only[a7,bad62,d3,d4,f,p,plusaug2,plusaug26,pluscut102,plusyz,q,w]
                   ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut114,pluscut70,plusyz,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
                ·linarith only[J,L,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut170,pluscut67,pluscut84,plusyz,q,w]
                ·rcases pluscut98 with pluscut98|pluscut98
                 ·rcases pluscut70 with pluscut70|pluscut70
                  ·linarith only[B,E,d3,e0,pluscut70,pluscut80,pluscut98,plusparK,plusyz,w]
                  ·linarith only[B,E,a7,bad62,d4,f,p,plusaug2,plusaug26,pluscut70,pluscut98,plusyz,q,w]
                 ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut84,pluscut98,plusyz,w]
               ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,r,w]
              ·linarith only[B,E,d3,plusaug90,pluscut67,plusparK,plusyz,w]
            ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
           ·linarith only[K,bad62,d3,d5,plusaug2,plusaug26,plusparA,w]
          ·linarith only[a5,plusaug2,pluscut12]
        ·rcases K with K|K
         ·linarith only[K,P,b1,bad62,j,pluscut170,pluscut6,pluscut80,pluscut84,plusparK,plusyz]
         ·rcases c1 with c1|c1
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
          ·rcases W with W|W
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[K,P,a7,a9,b1,bad62,c1,j,plusaug2,pluscut84,plusparK,plusyz,w]
            ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
            ·linarith only[a5,plusaug2,pluscut12]
           ·linarith only[K,W,rowX63,a5,a7,bad62,c1,pluscut12,plusparK,plusyz,w]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·rcases f with f|f|f
        ·linarith only[J,L,a7,bad62,d3,f,j,plusaug2,pluscut6,pluscut84,plusyz,w]
        ·linarith only[J,L,a7,bad62,d3,f,j,p,plusaug2,pluscut170,pluscut84,plusyz,w]
        ·linarith only[J,L,a7,a9,bad62,d3,f,j,plusaug2,pluscut6,pluscut84,plusyz,r,w]
       ·rcases K with K|K
        ·linarith only[J,K,L,bad62,d3,plusaug2,plusaug26,pluscut6,pluscut84,plusyz,w]
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
         ·rcases f with f|f|f
          ·linarith only[bad62,d3,f,plusaug2,plusaug26,pluscut84,plusparA,plusyz,w]
          ·linarith only[J,L,bad62,d3,f,p,plusaug2,plusaug26,pluscut170,pluscut84,plusyz,w]
          ·rcases pluscut55 with pluscut55|pluscut55
           ·rcases plusaug90 with plusaug90|plusaug90
            ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,plusaug90,pluscut55,pluscut84,r,w]
            ·rcases pluscut67 with pluscut67|pluscut67
             ·linarith only[J,L,a9,bad62,d3,f,plusaug2,plusaug26,pluscut67,pluscut84,plusyz,r,w]
             ·rcases c1 with c1|c1
              ·linarith only[B,E,K,a9,bad62,c1,f,plusaug2,plusaug90,pluscut67,pluscut84,plusyz,r]
              ·rcases W with W|W
               ·linarith only[B,E,K,W,a9,bad62,c1,f,plusaug2,plusaug90,pluscut67,pluscut84,plusyz,r]
               ·linarith only[B,E,K,W,bad62,c1,d3,f,plusaug2,plusaug90,pluscut170,pluscut67,plusyz,r]
           ·rcases plusparK with plusparK|plusparK
            ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
            ·rcases c1 with c1|c1
             ·linarith only[K,bad62,c1,plusaug2,plusparK,plusyz]
             ·rcases W with W|W
              ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
              ·linarith only[K,W,bad62,c1,f,plusaug2,plusaug26,pluscut170,pluscut55,plusparA,plusparK,plusyz,r]
         ·linarith only[K,bad62,d3,d5,plusaug2,plusaug26,plusparA,w]
       ·linarith only[a5,plusaug2,pluscut12]
  ·rcases pluscut80 with pluscut80|pluscut80
   ·rcases pluscut98 with pluscut98|pluscut98
    ·rcases pluscut106 with pluscut106|pluscut106
     ·rcases plusparA with plusparA|plusparA|plusparA
      ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
      ·rcases pluscut55 with pluscut55|pluscut55
       ·rcases plusaug90 with plusaug90|plusaug90
        ·linarith only[J,L,P,b1,bad62,d3,j,plusaug26,plusaug90,pluscut55,w,y]
        ·rcases pluscut67 with pluscut67|pluscut67
         ·rcases q with q|q|q
          ·linarith only[a7,d4,j,plusaug26,pluscut106,q,y]
          ·rcases plusparK with plusparK|plusparK
           ·linarith only[J,L,a7,d4,j,plusaug26,pluscut106,pluscut67,plusparK,q,w,y]
           ·rcases c1 with c1|c1
            ·rcases K with K|K
             ·linarith only[J,K,L,a7,bad62,d4,j,pluscut106,pluscut67,plusparK,plusyz,q,w,y]
             ·linarith only[K,bad62,c1,j,plusparK,plusyz]
            ·rcases K with K|K
             ·linarith only[J,K,L,a7,bad62,d4,j,pluscut106,pluscut67,plusparK,plusyz,q,w,y]
             ·linarith only[J,K,L,bad62,c1,j,p,plusaug26,pluscut12,pluscut67,plusparK,plusyz,w,y]
          ·rcases plusparK with plusparK|plusparK
           ·linarith only[a7,d4,j,plusaug26,pluscut106,plusparK,q,w,y]
           ·rcases c1 with c1|c1
            ·rcases K with K|K
             ·linarith only[J,K,L,a7,bad62,d4,j,pluscut106,pluscut67,plusparK,plusyz,q,w,y]
             ·linarith only[K,bad62,c1,j,plusparK,plusyz]
            ·rcases K with K|K
             ·linarith only[J,K,L,a7,bad62,d4,j,pluscut106,pluscut67,plusparK,plusyz,q,w,y]
             ·linarith only[J,K,L,bad62,c1,j,p,plusaug26,pluscut12,pluscut67,plusparK,plusyz,w,y]
         ·rcases K with K|K
          ·linarith only[B,E,K,bad62,d3,j,plusaug90,pluscut67,plusyz,w,y]
          ·rcases c1 with c1|c1
           ·rcases plusparK with plusparK|plusparK
            ·linarith only[B,E,d3,plusaug90,pluscut67,plusparK,plusyz,w]
            ·linarith only[K,bad62,c1,j,plusparK,plusyz]
           ·linarith only[K,bad62,c1,j,p,plusaug26,plusaug90,pluscut12,plusyz,w,y]
       ·rcases K with K|K
        ·rcases q with q|q|q
         ·linarith only[B,E,K,a7,bad62,d4,j,pluscut106,pluscut55,plusparA,plusyz,q,y]
         ·linarith only[B,E,K,a7,bad62,d4,j,pluscut106,pluscut55,plusparA,plusyz,q,w,y]
         ·linarith only[B,E,K,a7,bad62,d4,j,pluscut106,pluscut55,plusparA,plusyz,q,w,y]
        ·rcases c1 with c1|c1
         ·rcases plusparK with plusparK|plusparK
          ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
         ·linarith only[K,bad62,c1,j,p,plusaug26,pluscut12,plusparA,plusyz,w,y]
      ·rcases K with K|K
       ·linarith only[J,K,L,bad62,d3,j,plusaug26,pluscut6,plusparA,w,y]
       ·linarith only[K,bad62,d3,d5,j,plusaug26,plusparA,w]
     ·rcases plusparA with plusparA|plusparA|plusparA
      ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
      ·rcases pluscut55 with pluscut55|pluscut55
       ·rcases plusaug90 with plusaug90|plusaug90
        ·linarith only[J,L,P,b1,bad62,d3,j,plusaug26,plusaug90,pluscut106,pluscut55,pluscut98,w]
        ·rcases pluscut67 with pluscut67|pluscut67
         ·rcases q with q|q|q
          ·rcases K with K|K
           ·linarith only[K,bad62,d3,plusaug26,pluscut106,pluscut67,pluscut98,plusyz,w]
           ·rcases c1 with c1|c1
            ·rcases pluscut70 with pluscut70|pluscut70
             ·rcases pluscut84 with pluscut84|pluscut84
              ·linarith only[B,E,K,bad62,c1,j,pluscut106,pluscut84,pluscut98,plusyz,y]
              ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
               ·linarith only[K,a7,bad62,d3,d4,d5,j,plusaug0,pluscut80,pluscut84,q,w]
               ·linarith only[p,plusaug0,pluscut12]
               ·rcases pluscut114 with pluscut114|pluscut114
                ·rcases plusparK with plusparK|plusparK
                 ·linarith only[B,E,d3,plusaug0,pluscut106,pluscut114,pluscut70,plusparK,plusyz,w]
                 ·linarith only[K,bad62,c1,j,plusparK,plusyz]
                ·linarith only[J,K,L,bad62,d3,d5,j,plusaug26,pluscut114,pluscut80,pluscut84,w]
             ·linarith only[K,a7,bad62,d3,d4,d5,j,plusaug26,pluscut70,pluscut80,q,w]
            ·linarith only[K,bad62,c1,p,plusaug26,pluscut106,pluscut12,pluscut67,pluscut98,plusyz,w]
          ·rcases f with f|f|f
           ·linarith only[a7,bad62,d4,f,plusaug26,pluscut106,pluscut67,pluscut98,plusyz,q,w]
           ·rcases plusparK with plusparK|plusparK
            ·linarith only[a7,d4,plusaug26,pluscut67,pluscut98,plusparK,q,w]
            ·linarith only[J,L,a7,bad62,d4,f,j,p,pluscut106,pluscut67,plusparK,plusyz,q,w,y]
           ·linarith only[bad62,f,p,plusaug26,pluscut106,pluscut12,pluscut67,pluscut98,plusyz,r]
          ·rcases f with f|f|f
           ·linarith only[bad62,d3,f,plusaug26,pluscut106,pluscut67,pluscut98,plusyz,w]
           ·rcases c1 with c1|c1
            ·rcases plusparK with plusparK|plusparK
             ·rcases pluscut84 with pluscut84|pluscut84
              ·linarith only[B,E,pluscut106,pluscut84,pluscut98,plusparK,plusyz,y]
              ·rcases pluscut114 with pluscut114|pluscut114
               ·linarith only[B,E,a7,bad62,d4,f,p,plusaug26,pluscut114,pluscut80,pluscut84,plusparK,q,w]
               ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut114,pluscut80,pluscut84,w]
             ·rcases K with K|K
              ·linarith only[J,K,L,bad62,d3,j,pluscut67,plusparK,plusyz,w,y]
              ·linarith only[K,bad62,c1,j,plusparK,plusyz]
            ·rcases K with K|K
             ·linarith only[K,bad62,d3,plusaug26,pluscut106,pluscut67,pluscut98,plusyz,w]
             ·linarith only[K,bad62,c1,p,plusaug26,pluscut106,pluscut12,pluscut67,pluscut98,plusyz,w]
           ·linarith only[bad62,f,p,plusaug26,pluscut106,pluscut12,pluscut67,pluscut98,plusyz,r]
         ·rcases K with K|K
          ·linarith only[B,E,K,bad62,d3,j,plusaug90,pluscut67,plusyz,w,y]
          ·rcases c1 with c1|c1
           ·rcases plusparK with plusparK|plusparK
            ·linarith only[B,E,d3,plusaug90,pluscut67,plusparK,plusyz,w]
            ·linarith only[K,bad62,c1,j,plusparK,plusyz]
           ·linarith only[K,bad62,c1,p,plusaug26,pluscut106,pluscut12,pluscut55,pluscut98,plusyz,w]
       ·rcases K with K|K
        ·rcases plusparK with plusparK|plusparK
         ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
         ·linarith only[K,P,b1,bad62,j,plusparA,plusparK,plusyz,y]
        ·rcases c1 with c1|c1
         ·rcases plusparK with plusparK|plusparK
          ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
          ·linarith only[K,bad62,c1,j,plusparK,plusyz]
         ·linarith only[K,bad62,c1,p,plusaug26,pluscut106,pluscut12,pluscut6,pluscut98,plusyz,w]
      ·rcases K with K|K
       ·linarith only[K,bad62,d3,plusaug26,pluscut106,pluscut6,pluscut98,plusparA,w]
       ·linarith only[K,bad62,d3,d5,j,plusaug26,plusparA,w]
    ·linarith only[J,L,d3,j,plusaug26,pluscut80,pluscut98,w,y]
   ·rcases pluscut150 with pluscut150|pluscut150
    ·rcases plusparA with plusparA|plusparA|plusparA
     ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
     ·rcases pluscut55 with pluscut55|pluscut55
      ·rcases plusaug90 with plusaug90|plusaug90
       ·linarith only[J,L,P,b1,bad62,d3,j,plusaug26,plusaug90,pluscut150,pluscut55,pluscut80,w]
       ·rcases f with f|f|f
        ·linarith only[B,E,bad62,d3,f,plusaug26,plusaug90,pluscut150,pluscut80,plusyz,w]
        ·rcases pluscut67 with pluscut67|pluscut67
         ·rcases q with q|q|q
          ·rcases pluscut84 with pluscut84|pluscut84
           ·linarith only[B,E,bad62,f,j,p,pluscut150,pluscut80,pluscut84,plusyz,y]
           ·rcases pluscut170 with pluscut170|pluscut170
            ·rcases pluscut70 with pluscut70|pluscut70
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·linarith only[a7,bad62,d3,f,p,plusaug0,pluscut80,plusyz,w]
              ·linarith only[p,plusaug0,pluscut12]
              ·linarith only[B,E,bad62,d3,f,p,plusaug0,pluscut170,pluscut70,pluscut80,plusyz,w]
             ·rcases pluscut98 with pluscut98|pluscut98
              ·rcases pluscut102 with pluscut102|pluscut102
               ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
                ·linarith only[a7,bad62,d3,f,p,plusaug0,pluscut80,plusyz,w]
                ·linarith only[p,plusaug0,pluscut12]
                ·linarith only[B,E,bad62,d3,f,p,plusaug0,pluscut102,pluscut80,pluscut98,plusyz,w]
               ·rcases pluscut114 with pluscut114|pluscut114
                ·rcases pluscut172 with pluscut172|pluscut172
                 ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
                  ·linarith only[a7,bad62,d3,d4,f,j,p,plusaug0,pluscut102,plusyz,q,w]
                  ·linarith only[p,plusaug0,pluscut12]
                  ·linarith only[B,E,bad62,d3,f,p,plusaug0,pluscut114,pluscut172,pluscut80,plusyz,w]
                 ·linarith only[a7,bad62,d3,d4,f,j,p,plusaug26,pluscut172,plusyz,q,w]
                ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut102,pluscut114,plusyz,w]
              ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut70,pluscut98,plusyz,w]
            ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut170,pluscut84,plusyz,w]
          ·rcases pluscut84 with pluscut84|pluscut84
           ·linarith only[B,E,bad62,f,j,p,pluscut150,pluscut80,pluscut84,plusyz,y]
           ·rcases pluscut170 with pluscut170|pluscut170
            ·linarith only[a7,bad62,d4,f,p,plusaug26,pluscut170,pluscut67,pluscut80,plusyz,q,w]
            ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut170,pluscut84,plusyz,w]
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·linarith only[a7,bad62,d3,f,p,plusaug0,pluscut80,plusyz,w]
           ·linarith only[p,plusaug0,pluscut12]
           ·rcases pluscut84 with pluscut84|pluscut84
            ·linarith only[B,E,bad62,f,j,p,pluscut150,pluscut80,pluscut84,plusyz,y]
            ·rcases pluscut170 with pluscut170|pluscut170
             ·rcases pluscut70 with pluscut70|pluscut70
              ·linarith only[B,E,bad62,d3,f,p,plusaug0,pluscut170,pluscut70,pluscut80,plusyz,w]
              ·linarith only[B,E,a7,bad62,d4,f,j,p,plusaug26,pluscut170,pluscut70,plusyz,q,w]
             ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut170,pluscut84,plusyz,w]
         ·linarith only[B,E,bad62,d3,f,p,plusaug90,pluscut67,pluscut80,plusyz,w]
        ·linarith only[bad62,f,p,plusaug26,pluscut12,pluscut150,pluscut55,pluscut80,plusyz,r]
      ·rcases f with f|f|f
       ·rcases plusparK with plusparK|plusparK
        ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
        ·linarith only[P,b1,bad62,f,j,plusparA,plusparK,plusyz,y]
       ·linarith only[B,E,bad62,d3,f,p,pluscut55,pluscut80,plusparA,plusyz,w]
       ·linarith only[bad62,f,p,plusaug26,pluscut12,pluscut150,pluscut6,pluscut80,plusyz,r]
     ·rcases f with f|f|f
      ·linarith only[bad62,d3,f,plusaug26,pluscut150,pluscut6,pluscut80,plusparA,w]
      ·linarith only[bad62,d3,f,p,plusaug26,pluscut80,plusparA,w]
      ·linarith only[bad62,f,p,plusaug26,pluscut12,pluscut150,pluscut6,pluscut80,plusparA,r]
    ·rcases plusparA with plusparA|plusparA|plusparA
     ·linarith only[J,L,d3,plusaug26,pluscut6,plusparA,w]
     ·rcases pluscut55 with pluscut55|pluscut55
      ·rcases plusaug90 with plusaug90|plusaug90
       ·linarith only[J,L,P,b1,bad62,d3,j,plusaug26,plusaug90,pluscut55,w,y]
       ·rcases pluscut67 with pluscut67|pluscut67
        ·rcases f with f|f|f
         ·linarith only[J,L,bad62,d3,f,j,plusaug26,pluscut67,plusyz,w,y]
         ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut150,plusyz,w,y]
         ·linarith only[J,L,bad62,d3,f,j,p,plusaug26,pluscut12,pluscut67,plusyz,r,w,y]
        ·rcases f with f|f|f
         ·linarith only[B,E,bad62,d3,f,j,plusaug90,pluscut67,plusyz,w,y]
         ·linarith only[B,E,bad62,d3,f,j,p,plusaug90,pluscut150,pluscut67,plusyz,w,y]
         ·linarith only[bad62,f,j,p,plusaug26,plusaug90,pluscut12,plusyz,r,y]
      ·rcases f with f|f|f
       ·rcases plusparK with plusparK|plusparK
        ·linarith only[B,E,d3,pluscut55,plusparA,plusparK,w]
        ·linarith only[P,b1,bad62,f,j,plusparA,plusparK,plusyz,y]
       ·linarith only[B,E,bad62,d3,f,j,p,pluscut150,pluscut55,plusparA,plusyz,w,y]
       ·linarith only[bad62,f,j,p,plusaug26,pluscut12,plusparA,plusyz,r,y]
     ·rcases f with f|f|f
      ·linarith only[J,L,bad62,d3,f,j,plusaug26,pluscut6,plusparA,w,y]
      ·linarith only[bad62,d3,f,p,plusaug26,pluscut80,plusparA,w]
      ·linarith only[bad62,f,j,p,plusaug14,plusaug26,pluscut12,plusparA,r]
 ·rcases K with K|K
  ·rcases plusparK with plusparK|plusparK
   ·linarith only[B,E,d3,d8,pluscut6,plusparK,w]
   ·linarith only[K,P,b1,bad62,d8,j,plusparK,plusyz,y]
  ·rcases rowX63 with rowX63|rowX63
   ·rcases pluscut12 with pluscut12|pluscut12
    ·rcases a5 with a5|a5
     ·rcases plusparK with plusparK|plusparK
      ·linarith only[B,E,d3,d8,pluscut6,plusparK,w]
      ·rcases c1 with c1|c1
       ·linarith only[K,bad62,c1,j,plusparK,plusyz]
       ·rcases W with W|W
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[K,W,a7,bad62,c1,j,plusaug2,plusparK,plusyz,w]
         ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
         ·linarith only[a5,plusaug2]
        ·linarith only[B,E,K,W,rowX63,a5,bad62,d5,j,pluscut6,plusparK,plusyz,w]
     ·rcases plusparK with plusparK|plusparK
      ·linarith only[B,E,d3,d8,pluscut6,plusparK,w]
      ·rcases c1 with c1|c1
       ·linarith only[K,bad62,c1,j,plusparK,plusyz]
       ·rcases W with W|W
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[K,W,a7,bad62,c1,j,plusaug2,plusparK,plusyz,w]
         ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
         ·linarith only[a5,plusaug2,pluscut12]
        ·linarith only[B,E,K,W,rowX63,a5,bad62,d5,j,pluscut12,pluscut6,plusparK,plusyz,w]
    ·rcases c1 with c1|c1
     ·rcases plusparK with plusparK|plusparK
      ·linarith only[B,E,d3,d8,pluscut6,plusparK,w]
      ·linarith only[K,bad62,c1,j,plusparK,plusyz]
     ·linarith only[K,bad62,c1,j,p,plusaug14,plusaug26,pluscut12,plusyz,w]
   ·rcases c1 with c1|c1
    ·rcases plusparK with plusparK|plusparK
     ·linarith only[B,E,d3,d8,pluscut6,plusparK,w]
     ·linarith only[K,bad62,c1,j,plusparK,plusyz]
    ·rcases plusparK with plusparK|plusparK
     ·linarith only[B,E,d3,d8,pluscut6,plusparK,w]
     ·rcases pluscut12 with pluscut12|pluscut12
      ·rcases W with W|W
       ·rcases a5 with a5|a5
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[K,W,a7,bad62,c1,j,plusaug2,plusparK,plusyz,w]
         ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
         ·linarith only[a5,plusaug2]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[K,W,a7,bad62,c1,j,plusaug2,plusparK,plusyz,w]
         ·linarith only[K,W,bad62,c1,plusaug2,plusaug26,plusparK,plusyz,w]
         ·linarith only[a5,plusaug2,pluscut12]
       ·rcases a5 with a5|a5
        ·linarith only[K,W,rowX63,a5,a7,bad62,c1,plusparK,plusyz,w]
        ·linarith only[K,W,rowX63,a5,a7,bad62,c1,pluscut12,plusparK,plusyz,w]
      ·linarith only[K,bad62,c1,j,p,plusaug14,plusaug26,pluscut12,plusyz,w]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤1*k-1*s+1*d+2*(a%2)+1*i:=by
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
 refine tree65eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - previous;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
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
 ·clear * - r32;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
