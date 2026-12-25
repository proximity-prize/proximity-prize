import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (c3:0≤ b)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (j0:0≤ -H+e)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (v9:0≤ 1+4*R-e+π₀)
 (b9:0≤ 1+4*T+π₀)
 (d8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (t:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (C:0≤ -xr∨0≤ -yr)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (w0:0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (c4:0≤ 2-rA)
 (h6:0≤ -R-T+2*v+rA)
 (U:0≤ 2-rD)
 (q1:0≤ -g∨0≤ -1+g)
 (t3:0≤ -4-R+T+rA∨0≤ R-T-rA)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (u3:0≤ -2*k+xr+rD∨0≤ -4+2*k-xr-rD)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug103:0≤ -(k)+(-2)∨0≤ (k)-(0))
 (plusaug110:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug49:0≤ rD)
 (plusaug98:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusintI:0≤ -i∨0≤ i-1)
 (pluspar13:0≤ (-4)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(-2))
 (pluspar14:0≤ (-2)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(0))
 (pluspar15:0≤ (0)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(2))
 (pluspar20:0≤ (0)-(k+R+o-2*d-z)∨0≤ (k+R+o-2*d-z)-(2))
 (pluspar52:0≤ -s∨0≤ (4)-(R+s-g)∨0≤ (R+s-g)-(6)):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
 by_contra! bad62
 rcases p9 with p9|p9
 ·rcases t3 with t3|t3
  ·rcases d8 with d8|d8
   ·rcases t with t|t
    ·rcases q1 with q1|q1
     ·linarith only[U,a8,p9,q1,t]
     ·rcases pluspar20 with pluspar20|pluspar20
      ·rcases c2 with c2|c2
       ·rcases plusaug103 with plusaug103|plusaug103
        ·rcases rowX63 with rowX63|rowX63|rowX63
         ·linarith only[E,S,rowX63,a6,b3,bad62,c4,e8,plusaug103,t,t3]
         ·rcases pluspar14 with pluspar14|pluspar14
          ·linarith only[E,M,Q,S,rowX63,b3,bad62,c4,d8,k2,pluspar14,t,t3,v9,y]
          ·linarith only[E,S,rowX63,a6,b3,bad62,c2,c4,e8,plusaug103,pluspar14,t,t3,y]
         ·linarith only[E,M,S,rowX63,a6,b3,bad62,c4,d8,e8,plusaug103,q1,t,t3,v9]
        ·rcases C with C|C
         ·rcases b8 with b8|b8
          ·rcases rowX63 with rowX63|rowX63|rowX63
           ·linarith only[E,S,rowX63,b3,b8,bad62,c2,c4,e8,plusaug103,pluspar20,t,t3]
           ·linarith only[E,S,rowX63,b3,b8,bad62,c2,c4,e8,plusaug103,pluspar20,t,t3,y]
           ·linarith only[E,S,rowX63,b3,b8,bad62,c2,c4,e8,plusaug103,pluspar20,q1,t,t3]
          ·linarith only[C,K,a8,b8,c2,k2,n,pluspar20]
         ·linarith only[C,S,W,a6,a7,bad62,c2,c3,c4,c8,f,j,n,plusaug103,pluspar20,q1,t3]
       ·rcases plusaug103 with plusaug103|plusaug103
        ·linarith only[E,M,Q,c2,d8,g0,plusaug103,plusaug26,t,v9]
        ·rcases plusaug98 with plusaug98|plusaug98
         ·linarith only[E,S,a6,bad62,c2,c4,d8,j0,plusaug103,plusaug98,pluspar20,t,t3,v9]
         ·rcases rowX63 with rowX63|rowX63|rowX63
          ·linarith only[rowX63,plusaug98]
          ·rcases plusintI with plusintI|plusintI
           ·rcases b8 with b8|b8
            ·linarith only[E,S,rowX63,b8,bad62,c4,d8,g0,j0,plusaug98,plusintI,pluspar20,t,t3,v9,y]
            ·linarith only[E,M,S,rowX63,a6,b8,bad62,c4,d8,e5,k2,n,t3,v9,y]
           ·linarith only[E,M,S,rowX63,a6,bad62,c4,d8,n,plusaug103,plusintI,t3,v9,y]
          ·linarith only[E,M,S,rowX63,a6,bad62,c4,d8,j0,n,plusaug98,q1,t,t3,v9]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·linarith only[P,S,rowX63,a6,bad62,c4,e5,g0,n,pluspar20,t,t3]
       ·linarith only[E,P,S,rowX63,a6,b3,bad62,c4,e5,g0,n,pluspar20,t3,y]
       ·linarith only[E,S,rowX63,a6,b3,bad62,c4,e5,g0,pluspar20,q1,t,t3]
    ·rcases C with C|C
     ·linarith only[C,D,E,M,S,U,a6,a8,bad62,c3,c4,c8,d8,f,g0,n,p9,plusaug26,t,t3,v9]
     ·linarith only[C,D,E,M,S,U,a6,a7,a8,bad62,c3,c4,c8,d8,f,g0,n,p9,plusaug26,t,t3,v9]
   ·rcases pluspar20 with pluspar20|pluspar20
    ·rcases plusaug98 with plusaug98|plusaug98
     ·linarith only[E,M,S,a6,b3,bad62,c4,d8,e8,h,n,plusaug98,pluspar20,t3,v9]
     ·rcases rowX63 with rowX63|rowX63|rowX63
      ·linarith only[rowX63,plusaug98]
      ·rcases b8 with b8|b8
       ·linarith only[E,M,S,rowX63,a6,b3,b8,bad62,c4,d8,n,plusaug98,pluspar20,t3,v9,y]
       ·linarith only[E,M,S,rowX63,a6,b3,b8,bad62,c4,d8,e5,k2,n,t3,v9,y]
      ·linarith only[E,M,S,U,rowX63,a6,a8,b3,bad62,c4,d8,e5,n,p9,plusaug98,t3,v9]
    ·rcases rowX63 with rowX63|rowX63|rowX63
     ·linarith only[E,P,S,rowX63,a6,bad62,c4,e5,e8,g0,n,pluspar20,t3]
     ·linarith only[E,P,S,rowX63,a6,b3,bad62,c4,e5,g0,n,pluspar20,t3,y]
     ·linarith only[E,P,S,U,rowX63,a6,a8,bad62,c4,e5,e8,g0,n,p9,pluspar20,t3]
  ·rcases plusaug103 with plusaug103|plusaug103
   ·rcases plusaug98 with plusaug98|plusaug98
    ·linarith only[D,E,P,a6,bad62,e8,h6,n,plusaug103,plusaug98,t3]
    ·rcases t with t|t
     ·rcases q1 with q1|q1
      ·linarith only[U,a8,p9,q1,t]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·linarith only[rowX63,plusaug98]
       ·rcases c2 with c2|c2
        ·rcases pluspar13 with pluspar13|pluspar13
         ·linarith only[D,E,rowX63,b3,bad62,h6,k2,plusaug26,pluspar13,t,t3,y]
         ·linarith only[E,rowX63,a6,b3,bad62,c2,e8,h6,plusaug103,plusaug98,pluspar13,t,t3,y]
        ·rcases d8 with d8|d8<;>linarith only[E,M,Q,c2,d8,g0,plusaug103,plusaug26,t,v9]
       ·linarith only[D,rowX63,plusaug103,plusaug26,plusaug98,q1]
     ·rcases c2 with c2|c2
      ·linarith only[Q,b6,bad62,c2,c3,c8,f,g0,j,plusaug103,plusaug26,plusaug98,t]
      ·linarith only[D,Q,a6,b6,bad62,c2,c3,c8,f,g0,h6,plusaug103,plusaug26,t,t3]
   ·rcases d8 with d8|d8
    ·rcases t with t|t
     ·rcases q1 with q1|q1
      ·linarith only[U,a8,p9,q1,t]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·rcases pluspar15 with pluspar15|pluspar15
        ·linarith only[D,rowX63,bad62,h,h6,n,plusaug103,pluspar15,t3]
        ·linarith only[E,P,rowX63,a6,b3,bad62,e5,e8,g0,h6,pluspar15,t,t3]
       ·rcases pluspar15 with pluspar15|pluspar15
        ·rcases b8 with b8|b8
         ·linarith only[D,E,rowX63,a6,b3,b8,bad62,h6,n,plusaug103,pluspar15,t3,y]
         ·linarith only[D,E,rowX63,a6,b3,b8,bad62,h6,k2,n,pluspar15,t3,y]
        ·linarith only[E,rowX63,a6,b3,bad62,e5,g0,h6,pluspar15,t,t3,y]
       ·linarith only[D,E,P,rowX63,a6,b9,bad62,d8,h6,n,plusaug103,q1,t3]
     ·rcases plusaug98 with plusaug98|plusaug98
      ·linarith only[G,P,W,a3,a6,b6,bad62,c3,c8,f,g0,j,plusaug98,t]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·linarith only[rowX63,plusaug98]
       ·linarith only[D,E,U,rowX63,a6,a8,b3,bad62,c3,c8,f,g0,h6,j,n,p9,plusaug103,t,t3,y]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[D,E,M,rowX63,a6,b6,b9,bad62,c3,c8,d8,g0,j,n,plusaug2,plusaug98,t]
        ·linarith only[D,E,rowX63,b6,b9,bad62,c3,c8,d8,g0,h6,j,n,plusaug103,plusaug2,t,t3]
        ·linarith only[D,E,rowX63,a6,b9,bad62,d8,g0,j,n,plusaug103,plusaug2,plusaug98,q,t]
    ·rcases t with t|t
     ·rcases q1 with q1|q1
      ·linarith only[U,a8,p9,q1,t]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·rcases pluspar15 with pluspar15|pluspar15
        ·linarith only[D,rowX63,bad62,h,h6,n,plusaug103,pluspar15,t3]
        ·linarith only[E,P,rowX63,a6,b3,bad62,e5,e8,g0,h6,pluspar15,t,t3]
       ·rcases pluspar15 with pluspar15|pluspar15
        ·linarith only[D,E,M,rowX63,a6,b3,bad62,d8,h,h6,n,plusaug103,pluspar15,t3,v9,y]
        ·linarith only[E,rowX63,a6,b3,bad62,e5,g0,h6,pluspar15,t,t3,y]
       ·rcases pluspar15 with pluspar15|pluspar15
        ·rcases plusintI with plusintI|plusintI
         ·linarith only[D,S,U,rowX63,a6,a8,bad62,h,h6,n,p9,plusintI,pluspar15,q1,t3]
         ·rcases pluspar20 with pluspar20|pluspar20
          ·rcases C with C|C
           ·linarith only[C,D,S,rowX63,a6,a8,bad62,h,n,plusaug103,pluspar20,q1]
           ·linarith only[C,D,M,P,U,rowX63,a3,a6,a7,a8,b9,bad62,d8,h,j,n,p9,plusaug26,pluspar20,q1]
          ·rcases b8 with b8|b8
           ·linarith only[P,Q,a6,b8,g0,plusintI,pluspar20,t]
           ·rcases pluspar52 with pluspar52|pluspar52|pluspar52
            ·linarith only[D,S,a6,b8,bad62,h,n,plusintI,pluspar20,pluspar52]
            ·rcases u3 with u3|u3
             ·rcases C with C|C
              ·linarith only[C,Q,U,a4,a6,b8,h,plusintI,pluspar20,u3]
              ·linarith only[C,D,U,rowX63,a4,a6,a7,b8,bad62,c3,c8,h,j,n,p9,plusaug26,pluspar20,u3]
             ·linarith only[D,P,S,rowX63,a6,a8,bad62,n,p9,plusintI,pluspar52,u3]
            ·linarith only[D,P,S,U,rowX63,a6,a8,bad62,n,p9,plusaug26,pluspar52,q1]
        ·linarith only[P,S,U,rowX63,a6,a8,bad62,e5,g0,h6,n,p9,pluspar15,q1,t3]
     ·rcases plusaug98 with plusaug98|plusaug98
      ·linarith only[G,P,W,a3,a6,b6,bad62,c3,c8,f,g0,j,plusaug98,t]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·linarith only[rowX63,plusaug98]
       ·linarith only[D,E,U,rowX63,a6,a8,b3,bad62,c3,c8,f,g0,h6,j,n,p9,plusaug103,t,t3,y]
       ·rcases pluspar20 with pluspar20|pluspar20
        ·rcases pluspar13 with pluspar13|pluspar13
         ·linarith only[D,S,U,rowX63,a8,bad62,h,k2,n,p9,plusaug103,plusaug26,pluspar13]
         ·rcases b8 with b8|b8
          ·rcases q1 with q1|q1
           ·linarith only[D,S,U,rowX63,a8,b8,bad62,n,p9,plusaug103,pluspar20,q1]
           ·rcases C with C|C
            ·linarith only[C,D,rowX63,a6,a8,bad62,g0,j,n,plusaug103,pluspar13,pluspar20,q,q1,t]
            ·linarith only[C,D,M,U,rowX63,a3,a6,a7,a8,b9,bad62,d8,g0,j,n,p9,plusaug103,pluspar13,pluspar20,q1]
          ·linarith only[D,S,U,rowX63,a6,a8,b8,bad62,j,k2,n,p9,pluspar13,pluspar20,q,t]
        ·rcases plusintI with plusintI|plusintI
         ·rcases pluspar15 with pluspar15|pluspar15
          ·linarith only[D,S,U,W,rowX63,a8,b6,bad62,f,h,j,n,p9,plusintI,pluspar15,t]
          ·linarith only[P,S,U,rowX63,a6,a8,b6,bad62,e5,g0,n,p9,plusaug98,pluspar15]
         ·rcases pluspar14 with pluspar14|pluspar14
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[M,plusaug2,plusintI]
           ·linarith only[D,P,S,U,rowX63,a8,b6,bad62,g0,n,p9,plusaug2,pluspar20]
           ·rcases b8 with b8|b8
            ·linarith only[D,P,S,rowX63,a6,b8,bad62,g0,n,plusaug2,pluspar20]
            ·rcases C with C|C
             ·linarith only[C,D,S,rowX63,a6,a8,b8,bad62,h,n,plusaug2]
             ·rcases pluspar13 with pluspar13|pluspar13
              ·linarith only[D,S,U,rowX63,a8,bad62,h,k2,n,p9,plusaug2,plusaug26,pluspar13,pluspar20]
              ·rcases u3 with u3|u3
               ·linarith only[C,D,M,P,U,rowX63,a3,a4,a6,a7,b8,b9,bad62,d8,h,j,n,p9,pluspar13,u3]
               ·rcases pluspar52 with pluspar52|pluspar52|pluspar52
                ·linarith only[D,W,a6,b8,bad62,f,h,j,n,plusaug2,pluspar14,pluspar52,t]
                ·linarith only[D,S,rowX63,a6,a8,bad62,h,n,p9,pluspar14,pluspar52,u3]
                ·linarith only[D,P,S,U,rowX63,a6,a8,bad62,g0,n,p9,plusaug2,pluspar13,pluspar52]
          ·linarith only[P,S,U,rowX63,a6,a8,bad62,g0,n,p9,plusaug103,plusintI,pluspar14]
 ·rcases e6 with e6|e6
  ·rcases d8 with d8|d8
   ·rcases t3 with t3|t3
    ·rcases c2 with c2|c2
     ·linarith only[E,S,W,a3,a4,b3,bad62,c2,c3,c4,c8,e6,e8,n,p9,plusaug26,plusaug49,t3]
     ·rcases plusaug98 with plusaug98|plusaug98
      ·linarith only[E,M,S,a4,a6,b6,bad62,c2,c3,c4,d8,e6,e8,g0,p9,plusaug49,plusaug98,t3,v9,w0]
      ·rcases plusintI with plusintI|plusintI
       ·rcases u3 with u3|u3
        ·rcases rowX63 with rowX63|rowX63|rowX63
         ·linarith only[rowX63,plusaug98]
         ·linarith only[E,rowX63,a4,a6,b6,bad62,c3,c8,d8,e6,g0,j0,p9,plusaug98,plusintI,u3,v9,w0,y]
         ·linarith only[E,M,S,rowX63,a4,a6,b6,bad62,c4,d8,j0,p9,plusaug98,plusintI,t3,u3,v9]
        ·rcases rowX63 with rowX63|rowX63|rowX63
         ·linarith only[rowX63,plusaug98]
         ·linarith only[E,M,S,rowX63,a6,b6,bad62,c4,d8,e5,n,p9,plusaug49,t3,u3,v9,y]
         ·linarith only[E,M,S,rowX63,a6,b6,bad62,c4,d8,e5,n,p9,plusaug49,t3,u3,v9]
       ·rcases rowX63 with rowX63|rowX63|rowX63
        ·linarith only[rowX63,plusaug98]
        ·linarith only[E,M,Q,S,rowX63,a4,a6,b6,bad62,c3,c4,c8,d8,e6,g0,p9,plusaug49,plusintI,t3,v9,y]
        ·linarith only[E,M,S,rowX63,a4,a6,b6,bad62,c4,d8,n,p9,plusaug49,plusaug98,plusintI,t3,v9]
    ·rcases plusaug103 with plusaug103|plusaug103
     ·linarith only[D,Q,a3,a4,b6,bad62,c3,c8,e6,e8,g0,h6,p9,plusaug103,plusaug26,plusaug49,t3]
     ·rcases rowX63 with rowX63|rowX63|rowX63
      ·linarith only[D,rowX63,a3,a4,a6,b6,bad62,c3,c8,e6,e8,g0,h6,p9,plusaug103,plusaug49,t3,w0]
      ·linarith only[D,E,rowX63,a4,a6,b3,b9,bad62,c3,c8,d8,e6,g0,h6,n,p9,plusaug103,plusaug49,t3,y]
      ·linarith only[D,E,rowX63,a4,a6,b6,b9,bad62,c3,c8,d8,e6,g0,h6,n,p9,plusaug103,plusaug49,t3]
   ·rcases plusaug103 with plusaug103|plusaug103
    ·linarith only[E,K,M,Q,a3,a4,b6,d8,e6,p9,plusaug103,plusaug49,v9]
    ·rcases plusaug98 with plusaug98|plusaug98
     ·linarith only[E,M,a4,a6,b6,bad62,c3,c8,d8,e6,g0,n,p9,plusaug103,plusaug49,plusaug98,v9,w0]
     ·rcases t3 with t3|t3
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·linarith only[rowX63,plusaug98]
       ·linarith only[E,M,S,rowX63,a4,a6,b3,bad62,c3,c4,c8,d8,e6,g0,j0,n,p9,plusaug49,t3,v9,y]
       ·linarith only[E,M,S,rowX63,a6,b3,b6,bad62,c4,d8,e5,n,plusaug98,t3,v9]
      ·rcases pluspar14 with pluspar14|pluspar14
       ·rcases plusintI with plusintI|plusintI
        ·linarith only[D,K,k2,plusintI,pluspar14]
        ·rcases rowX63 with rowX63|rowX63|rowX63
         ·linarith only[rowX63,plusaug98]
         ·linarith only[D,E,rowX63,a6,b3,bad62,h6,n,plusaug103,plusintI,t3,y]
         ·rcases b8 with b8|b8
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[M,plusaug2,plusintI]
           ·rcases pluspar13 with pluspar13|pluspar13
            ·linarith only[D,K,b8,plusaug103,plusaug26,pluspar13]
            ·linarith only[M,S,rowX63,a3,b9,bad62,d8,e6,g0,n,plusaug103,plusaug2,plusintI,pluspar13]
           ·linarith only[E,Q,a4,b3,b8,g0,p9,plusaug2,plusaug49]
          ·rcases pluspar13 with pluspar13|pluspar13
           ·rcases C with C|C
            ·linarith only[C,D,S,rowX63,a8,b6,b8,bad62,c3,c8,e6,k2,n,plusaug26,pluspar13]
            ·linarith only[C,D,S,rowX63,a7,b6,b8,bad62,c3,c8,e6,j,k2,n,plusaug26,pluspar13]
           ·rcases u3 with u3|u3
            ·rcases C with C|C
             ·linarith only[C,b6,b8,k2,p9,u3]
             ·linarith only[C,D,M,Q,U,rowX63,a3,a4,a6,a7,b8,b9,bad62,d8,e6,h6,j,plusintI,pluspar13,t3,u3]
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[M,plusaug2,plusintI]
             ·linarith only[M,S,rowX63,a3,b8,b9,bad62,d8,e6,g0,n,plusaug2,plusintI,pluspar13]
             ·linarith only[D,S,rowX63,a6,a8,bad62,c3,c8,e6,n,p9,plusaug2,plusaug49,plusintI,pluspar14,u3]
       ·rcases b8 with b8|b8
        ·linarith only[D,a4,a6,b6,b8,bad62,c3,c8,e6,g0,h6,p9,plusaug49,plusaug98,pluspar14,t3,w0]
        ·rcases rowX63 with rowX63|rowX63|rowX63
         ·linarith only[rowX63,plusaug98]
         ·linarith only[D,E,W,rowX63,a4,a6,b3,b8,bad62,c3,c8,e6,h6,n,p9,plusaug49,pluspar14,t3,y]
         ·rcases pluspar15 with pluspar15|pluspar15
          ·rcases plusintI with plusintI|plusintI
           ·rcases c2 with c2|c2
            ·linarith only[D,M,S,W,a3,a4,b8,b9,bad62,c2,c3,c8,d8,e6,n,p9,plusaug49,plusintI,w0]
            ·rcases C with C|C
             ·linarith only[C,D,S,rowX63,a6,a8,b6,bad62,c2,h6,n,plusintI,pluspar15,t3]
             ·rcases plusaug110 with plusaug110|plusaug110
              ·linarith only[C,D,S,rowX63,a6,a7,a8,b6,bad62,c2,c3,c8,j,n,plusaug110,plusintI,pluspar15]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
                ·linarith only[C,D,S,rowX63,a4,a6,a7,b6,b9,bad62,c3,c8,d8,j,n,plusadv12,plusaug110,plusaug2,plusintI,pluspar15]
                ·linarith only[C,D,S,rowX63,a7,b1,b6,b8,b9,bad62,c3,c8,d8,g0,j,n,plusadv12,plusaug2,pluspar14]
                ·linarith only[C,D,S,rowX63,a4,a6,a7,b1,b9,bad62,d8,j,n,p9,plusadv12,plusaug2,plusaug49,plusintI,pluspar15,q]
               ·linarith only[C,W,rowX63,a4,a6,a7,b8,b9,bad62,c2,d8,e6,h6,j,j0,plusadv12,plusaug110,t3,v9]
               ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
                ·linarith only[C,S,W,rowX63,a7,b6,b9,bad62,c3,c8,d8,e6,h6,j,k2,n,plusadv12,plusaug2,pluspar15,t3]
                ·linarith only[C,S,rowX63,a4,a7,b1,b6,b9,bad62,c3,c8,d8,e5,e6,j,n,plusadv12,plusaug110,plusaug2,pluspar14]
                ·linarith only[C,D,S,rowX63,a6,a7,b1,b9,bad62,c2,c3,c8,d8,e6,j,n,plusadv12,plusaug2,pluspar14]
               ·linarith only[C,D,E,M,S,rowX63,a7,b6,b8,bad62,c3,c8,e6,j,n,plusadv12,plusintI,pluspar15]
           ·linarith only[M,S,rowX63,a3,a6,b8,b9,bad62,d8,e6,g0,n,plusintI,pluspar14]
          ·linarith only[M,S,rowX63,a3,a6,b8,b9,bad62,d8,e5,e6,g0,n,pluspar15]
  ·rcases t3 with t3|t3
   ·rcases pluspar20 with pluspar20|pluspar20
    ·rcases d8 with d8|d8
     ·rcases plusaug98 with plusaug98|plusaug98
      ·rcases b8 with b8|b8
       ·linarith only[E,M,S,a4,b3,b8,bad62,c4,d8,e6,e8,n,p9,plusaug49,plusaug98,pluspar20,t3,v9]
       ·linarith only[E,S,a6,b3,b8,bad62,c4,e5,k2,n,plusaug98,t3]
      ·rcases b8 with b8|b8
       ·rcases pluspar15 with pluspar15|pluspar15
        ·rcases plusintI with plusintI|plusintI
         ·linarith only[E,K,Q,a4,b6,b8,c4,d8,e8,j0,p9,plusaug49,plusintI,pluspar15,t3,v9]
         ·rcases rowX63 with rowX63|rowX63|rowX63
          ·linarith only[rowX63,plusaug98]
          ·linarith only[E,M,Q,S,rowX63,a4,bad62,c4,d8,e6,e8,p9,plusaug49,plusintI,t3,v9,y]
          ·linarith only[E,M,S,rowX63,a4,a6,b6,bad62,c4,d8,e6,p9,plusaug49,plusaug98,plusintI,t3,v9]
        ·rcases q1 with q1|q1
         ·rcases rowX63 with rowX63|rowX63|rowX63
          ·linarith only[rowX63,plusaug98]
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[E,M,rowX63,a4,b6,b8,d8,g0,j0,p9,plusaug2,plusaug49,plusaug98,v9,y]
           ·linarith only[E,M,S,rowX63,a4,b6,b8,bad62,d8,g0,p9,plusaug2,plusaug49,plusaug98,pluspar15,v9,y]
           ·linarith only[plusaug2,q1]
          ·linarith only[rowX63,a6,b6,b8,g0,plusaug98,pluspar15]
         ·linarith only[E,Q,a4,b3,b8,g0,p9,plusaug49,q1]
       ·rcases rowX63 with rowX63|rowX63|rowX63
        ·linarith only[rowX63,plusaug98]
        ·linarith only[E,S,rowX63,a6,b8,bad62,c4,d8,e5,j0,k2,n,t3,v9,y]
        ·linarith only[E,M,S,rowX63,a6,b6,b8,bad62,c4,d8,e5,k2,n,t3,v9]
     ·rcases plusaug98 with plusaug98|plusaug98
      ·linarith only[E,M,S,a4,b3,bad62,c4,d8,e6,e8,h,n,p9,plusaug49,plusaug98,pluspar20,t3,v9]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·linarith only[rowX63,plusaug98]
       ·rcases b8 with b8|b8
        ·linarith only[E,M,S,rowX63,a4,a6,b3,b8,bad62,c4,d8,e6,p9,plusaug49,plusaug98,pluspar20,t3,v9,y]
        ·linarith only[E,M,S,rowX63,a6,b3,b8,bad62,c4,d8,e5,k2,n,t3,v9,y]
       ·linarith only[E,M,S,rowX63,a6,b3,bad62,c4,d8,e5,e6,n,plusaug98,t3,v9]
    ·rcases rowX63 with rowX63|rowX63|rowX63
     ·linarith only[P,S,rowX63,a4,a6,b6,bad62,c4,e5,g0,n,p9,plusaug49,pluspar20,t3]
     ·linarith only[E,P,S,rowX63,a6,b3,bad62,c4,e5,g0,n,pluspar20,t3,y]
     ·linarith only[M,P,S,rowX63,a6,bad62,c4,e5,e6,e8,g0,n,pluspar20,t3]
   ·rcases d8 with d8|d8
    ·rcases pluspar15 with pluspar15|pluspar15
     ·rcases plusaug98 with plusaug98|plusaug98
      ·linarith only[D,E,M,P,a4,bad62,e6,e8,h,h6,p9,plusaug49,plusaug98,pluspar15,t3]
      ·rcases rowX63 with rowX63|rowX63|rowX63
       ·linarith only[rowX63,plusaug98]
       ·linarith only[D,E,M,rowX63,a4,a6,b3,bad62,d8,e6,h6,n,p9,plusaug49,plusaug98,t3,v9,y]
       ·rcases pluspar20 with pluspar20|pluspar20
        ·rcases plusintI with plusintI|plusintI
         ·linarith only[D,M,rowX63,b6,b9,bad62,d8,e6,h,h6,k2,n,plusintI,pluspar20,t3]
         ·rcases pluspar13 with pluspar13|pluspar13
          ·linarith only[D,E,M,rowX63,a4,b6,b9,bad62,d8,e6,h,h6,p9,plusaug26,plusaug49,pluspar13,t3]
          ·linarith only[M,P,Q,rowX63,a4,b6,b9,bad62,d8,e6,e8,g0,h6,p9,plusaug49,plusintI,pluspar13,t3]
        ·linarith only[E,P,Q,rowX63,a4,a6,b6,b9,bad62,d8,h6,p9,plusaug49,pluspar15,pluspar20,t3]
     ·rcases rowX63 with rowX63|rowX63|rowX63
      ·linarith only[E,P,rowX63,a6,bad62,e5,e8,g0,h6,n,pluspar15,t3]
      ·linarith only[E,rowX63,a6,b3,bad62,e5,e8,g0,h6,n,pluspar15,t3,y]
      ·linarith only[E,P,rowX63,a6,b6,b9,bad62,d8,e5,g0,h6,n,pluspar15,t3]
    ·rcases u3 with u3|u3
     ·rcases pluspar20 with pluspar20|pluspar20
      ·rcases b8 with b8|b8
       ·rcases plusintI with plusintI|plusintI
        ·rcases rowX63 with rowX63|rowX63|rowX63
         ·linarith only[D,E,rowX63,b3,b8,bad62,e8,h,h6,n,plusintI,pluspar20,t3]
         ·linarith only[D,E,M,rowX63,b3,b8,bad62,d8,e8,h6,n,plusintI,pluspar20,t3,v9,y]
         ·linarith only[D,E,rowX63,b3,b6,b8,bad62,h,h6,n,plusintI,pluspar20,t3]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[M,plusaug2,plusintI]
         ·rcases rowX63 with rowX63|rowX63|rowX63
          ·linarith only[D,E,P,rowX63,bad62,e8,h6,n,plusaug2,plusintI,t3]
          ·linarith only[D,E,rowX63,b3,bad62,e8,h6,n,plusaug2,t3,y]
          ·rcases pluspar13 with pluspar13|pluspar13
           ·linarith only[D,K,rowX63,b6,b8,bad62,h,h6,n,plusaug26,pluspar13,t3]
           ·linarith only[M,P,S,rowX63,b6,b9,bad62,d8,e6,g0,h6,n,plusaug2,plusintI,pluspar13,t3]
         ·linarith only[E,Q,a4,b3,b8,g0,p9,plusaug2,plusaug49]
       ·rcases C with C|C
        ·linarith only[C,b6,b8,k2,p9,u3]
        ·linarith only[C,K,M,Q,W,a4,a7,b6,b8,b9,bad62,c3,c8,d8,e6,f,h6,j,k2,p9,t3,u3]
      ·rcases plusintI with plusintI|plusintI
       ·rcases plusaug98 with plusaug98|plusaug98
        ·linarith only[D,E,P,a4,a6,b6,bad62,e5,e8,g0,h6,p9,plusaug98,pluspar20,t3,u3]
        ·rcases rowX63 with rowX63|rowX63|rowX63
         ·linarith only[rowX63,plusaug98]
         ·linarith only[D,E,rowX63,a4,a6,b3,bad62,e5,e6,g0,h6,j0,p9,plusaug98,pluspar20,t3,u3,y]
         ·rcases C with C|C
          ·linarith only[C,D,rowX63,b6,p9,plusaug98,plusintI,u3]
          ·linarith only[C,D,W,rowX63,a4,a6,a7,b6,b9,bad62,d8,e6,f,g0,j,j0,p9,plusaug98,plusintI,u3]
       ·linarith only[M,P,Q,a4,b3,e6,e8,g0,p9,plusintI,pluspar20,u3]
     ·rcases b8 with b8|b8
      ·linarith only[b6,b8,g0,p9,plusaug49,u3]
      ·rcases c2 with c2|c2
       ·rcases C with C|C
        ·rcases pluspar15 with pluspar15|pluspar15
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·rcases rowX63 with rowX63|rowX63|rowX63
            ·linarith only[D,rowX63,b8,bad62,h,h6,k2,n,pluspar15,t3]
            ·linarith only[C,D,rowX63,a8,bad62,h6,k2,n,plusaug49,pluspar15,t3,u3,y]
            ·linarith only[rowX63,b6,b8,b9,bad62,c2,d8,e5,h6,k2,n,plusadv12,plusaug2,pluspar15,t3]
           ·linarith only[K,M,b8,b9,d8,k2,plusadv12,plusaug2,pluspar15]
           ·rcases rowX63 with rowX63|rowX63|rowX63
            ·linarith only[rowX63,b8,b9,bad62,d8,e5,h,h6,k2,n,plusadv12,plusaug2,pluspar15,t3]
            ·linarith only[C,rowX63,a8,b9,bad62,d8,e5,h6,k2,n,plusadv12,plusaug2,plusaug49,pluspar15,t3,u3,y]
            ·linarith only[C,S,rowX63,a8,b6,b9,bad62,d8,e5,h,h6,k2,n,plusadv12,plusaug2,pluspar15,t3]
           ·rcases pluspar52 with pluspar52|pluspar52|pluspar52
            ·linarith only[D,E,M,b8,bad62,h,h6,n,plusadv12,pluspar15,pluspar52,t3]
            ·linarith only[C,D,E,M,S,a8,b8,bad62,c2,e5,n,p9,plusadv12,plusaug49,pluspar15,pluspar52]
            ·rcases rowX63 with rowX63|rowX63|rowX63
             ·linarith only[D,E,S,rowX63,a4,b6,b8,bad62,e5,h,j0,p9,plusadv12,plusaug49,pluspar15,pluspar52]
             ·linarith only[rowX63,b6,pluspar52,y]
             ·linarith only[C,D,E,M,S,rowX63,a8,b6,bad62,h,n,plusadv12,plusaug2,pluspar15,pluspar52]
          ·rcases pluspar20 with pluspar20|pluspar20
           ·linarith only[K,a8,b8,c2,k2,n,plusaug49,pluspar20,u3]
           ·rcases rowX63 with rowX63|rowX63|rowX63
            ·linarith only[D,S,rowX63,b8,bad62,e5,h,n,plusaug2,pluspar20]
            ·linarith only[C,D,rowX63,a8,b8,bad62,e5,h,h6,n,plusaug2,pluspar20,t3,y]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[D,S,rowX63,a4,b1,b6,b8,b9,bad62,c2,d8,e5,p9,plusadv12,plusaug2,plusaug49,pluspar20]
             ·linarith only[rowX63,a4,b6,b8,b9,bad62,d8,e5,h,h6,j0,p9,plusadv12,plusaug2,plusaug49,pluspar15,pluspar20,t3]
             ·linarith only[D,S,rowX63,a4,b6,b9,bad62,d8,e5,e6,h,n,p9,plusadv12,plusaug2,plusaug49,pluspar20]
             ·rcases pluspar52 with pluspar52|pluspar52|pluspar52
              ·linarith only[D,S,b8,bad62,e5,h,n,plusaug2,pluspar20,pluspar52]
              ·linarith only[C,D,E,M,S,a8,b8,bad62,c2,e5,n,p9,plusadv12,plusaug2,plusaug49,pluspar52]
              ·rcases plusintI with plusintI|plusintI
               ·linarith only[C,D,P,S,rowX63,a8,b6,bad62,n,plusaug2,plusintI,pluspar52]
               ·rcases pluspar13 with pluspar13|pluspar13
                ·linarith only[D,E,K,M,plusadv12,plusaug26,pluspar13]
                ·linarith only[M,P,S,rowX63,b8,bad62,e6,g0,n,plusadv12,plusaug2,plusintI,pluspar13]
          ·linarith only[C,p9,plusaug2,plusaug49]
         ·rcases rowX63 with rowX63|rowX63|rowX63
          ·linarith only[C,S,rowX63,a6,a8,b8,bad62,e5,h,h6,n,pluspar15,t3]
          ·linarith only[C,rowX63,a6,a8,b8,bad62,e5,h6,n,plusaug49,pluspar15,t3,u3,y]
          ·linarith only[C,P,S,rowX63,a6,a8,b6,b8,bad62,e5,g0,n,pluspar15]
        ·rcases plusintI with plusintI|plusintI
         ·rcases rowX63 with rowX63|rowX63|rowX63
          ·linarith only[C,W,rowX63,a4,a6,a7,b6,b8,bad62,e5,f,h,j,n,p9,plusaug49]
          ·linarith only[C,G,M,W,rowX63,a6,a7,b8,b9,bad62,c2,d8,e5,e6,f,h6,j,n,t3,y]
          ·rcases pluspar15 with pluspar15|pluspar15
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[C,W,rowX63,a4,a6,a7,b1,b6,b8,b9,bad62,c2,d8,e6,f,j,p9,plusadv12,plusaug49]
            ·linarith only[C,M,W,rowX63,a4,a7,b6,b8,b9,bad62,c2,d8,f,h6,j0,k2,p9,plusadv12,plusaug49,pluspar15,t3]
            ·linarith only[C,S,W,rowX63,a4,a7,b1,b6,b9,bad62,c2,d8,e6,f,j,p9,plusadv12,plusaug49,plusintI,pluspar15]
            ·rcases q1 with q1|q1
             ·rcases pluspar52 with pluspar52|pluspar52|pluspar52
              ·linarith only[C,D,E,M,W,a4,a6,a7,b6,b8,bad62,h,j,n,p9,plusadv12,plusaug49,pluspar15,pluspar52]
              ·linarith only[D,E,K,M,S,b8,bad62,c2,e5,e6,n,plusadv12,pluspar52,q1]
              ·rcases plusaug110 with plusaug110|plusaug110
               ·linarith only[D,E,M,S,rowX63,a8,b6,bad62,h,n,plusadv12,plusaug110,plusintI,pluspar15,pluspar52]
               ·linarith only[E,K,a4,e6,g0,j0,plusadv12,plusaug110,plusintI,q1]
             ·linarith only[C,D,E,M,S,rowX63,a7,bad62,c3,e6,f,h,n,plusadv12,plusintI,pluspar15,q1,w0]
           ·linarith only[P,S,rowX63,a6,b8,b9,bad62,d8,e5,e6,g0,j0,n,pluspar15]
         ·rcases pluspar20 with pluspar20|pluspar20
          ·linarith only[K,a8,b8,c2,k2,n,plusaug49,pluspar20,u3]
          ·rcases rowX63 with rowX63|rowX63|rowX63
           ·linarith only[C,M,S,rowX63,a3,a4,a6,a7,b6,b8,b9,bad62,d8,h,j,n,p9,plusaug49,plusintI,pluspar20]
           ·linarith only[C,M,rowX63,a3,a6,a7,a8,b8,b9,bad62,c2,d8,h6,j,n,plusaug49,plusintI,pluspar20,t3,u3,y]
           ·rcases pluspar13 with pluspar13|pluspar13
            ·linarith only[D,M,S,rowX63,b6,b9,bad62,d8,e6,h,n,plusaug26,pluspar13,pluspar20]
            ·linarith only[M,P,Q,S,rowX63,a4,b8,b9,bad62,d8,e6,g0,p9,plusaug49,plusintI,pluspar13]
       ·rcases rowX63 with rowX63|rowX63|rowX63
        ·linarith only[D,rowX63,a6,b8,bad62,c2,e5,h6,k2,n,t3]
        ·linarith only[D,E,rowX63,a6,a8,b3,bad62,e5,h6,n,plusaug49,t3,u3,y]
        ·rcases pluspar15 with pluspar15|pluspar15
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[D,M,S,rowX63,b6,b9,bad62,c2,d8,e6,h6,n,plusaug2,pluspar15,t3]
          ·linarith only[D,M,S,rowX63,b8,b9,bad62,c2,d8,e5,e6,n,plusaug2]
          ·linarith only[D,M,S,rowX63,a4,b8,b9,bad62,c2,d8,e6,n,p9,plusaug2,plusaug49,pluspar15,u3]
         ·linarith only[M,S,rowX63,a6,b8,b9,bad62,c2,d8,e5,e6,g0,n,pluspar15]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine tree66ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf r32;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
