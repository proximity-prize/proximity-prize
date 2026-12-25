import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (h3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (d7:0≤ -d∨0≤ -1+d)
 (c3:0≤ -rA∨0≤ -2+rA)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (r7:0≤ 4-k-2*z∨0≤ -8+k+2*z)
 (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (y1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (v0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (C5:0≤ 12-5*R+T∨0≤ -16+5*R-T)
 (plusadv35:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*g))-8∨0≤ 6-(m-a-e+i-(2*g)))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug75:0≤ -(yy)+(1)∨0≤ (yy)-(2))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (plusintI:0≤ -i∨0≤ i-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
 by_contra! bad62
 rcases h3 with h3|h3
 ·rcases n with n|n
  ·rcases A with A|A
   ·rcases e3 with e3|e3
    ·linarith only[C,d0,e3,e4,plusaug26]
    ·linarith only[A,E,I,J,N,S,bad62,d5,e3,e5,g0,j,j2,n,p,plusaug26]
   ·rcases plusintI with plusintI|plusintI
    ·linarith only[A,B,E,J,S,a3,a6,bad62,c0,c4,d0,e5,g0,g5,j,n,plush1,plusintI,q]
    ·rcases e3 with e3|e3
     ·linarith only[C,d0,e3,e4,plusaug26]
     ·rcases W with W|W
      ·rcases Xh with Xh|Xh|Xh
       ·linarith only[C,I,J,S,Xh,bad62,d5,e3,e4,n,p,plusintI,q]
       ·linarith only[A,C,E,J,S,Xh,a2,bad62,d5,e4,n,p,q]
       ·linarith only[A,E,J,L,S,W,Xh,bad62,d5,e5,n]
      ·linarith only[A,J,N,S,W,b5,bad62,d0,d5,e3,e5,g0,g5,j,j2,n,plusaug26,x]
  ·rcases A with A|A
   ·rcases c3 with c3|c3
    ·rcases e3 with e3|e3
     ·linarith only[C,d0,e3,e4,plusaug26]
     ·linarith only[A,I,N,V,bad62,c3,d5,e3,e5,g0,j,j2,n,p,plusaug26,t]
    ·rcases Xh with Xh|Xh|Xh
     ·linarith only[C,V,Xh,a2,a6,b5,bad62,d0,e4,j,n,p,q,t]
     ·rcases a1 with a1|a1
      ·rcases e3 with e3|e3
       ·linarith only[C,d0,e3,e4,plusaug26]
       ·linarith only[C,I,N,Xh,a1,bad62,c2,c3,c4,e3,e5,g0,g8,j,n,p,plusaug26,plush2,t]
      ·linarith only[A,C,Xh,a1,b5,bad62,c2,c3,c4,d0,g8,j,j2,n,p,plusaug14,plusaug26,plush2,t]
     ·linarith only[A,L,V,Xh,b5,bad62,c3,e5,n,p,plusaug26,t]
   ·rcases e3 with e3|e3
    ·linarith only[C,d0,e3,e4,plusaug26]
    ·rcases plusintI with plusintI|plusintI
     ·rcases v1 with v1|v1
      ·rcases a1 with a1|a1
       ·linarith only[A,C,E,V,a1,a2,bad62,e3,j,j2,n,p,plusintI,t,v1]
       ·rcases c3 with c3|c3
        ·linarith only[A,B,V,a1,a3,a6,bad62,c0,c3,c4,d0,g0,g5,j,plush1,plusintI,q,t,v1]
        ·rcases W with W|W
         ·linarith only[A,B,C,W,a1,a3,a6,bad62,c0,c3,c4,d0,g5,j,j2,n,plush1,plusintI,t,v1]
         ·rcases l0 with l0|l0
          ·linarith only[A,B,C,V,a1,a3,a6,b5,bad62,c0,c3,c4,d0,j,l0,plush1,plusintI,q,t,v1]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·rcases j5 with j5|j5
            ·rcases v0 with v0|v0
             ·rcases Xh with Xh|Xh|Xh
              ·linarith only[A,C,W,Xh,bad62,c4,d5,e5,l0,n,p,plush1,plusintI,v1,x]
              ·linarith only[A,C,W,Xh,bad62,c4,d5,e5,l0,n,p,plush1,plusintI,t,v1,x]
              ·linarith only[A,B,J,S,W,Xh,a1,a3,b5,bad62,c0,c4,d0,g0,g5,j,j5,plush1,plusintI,q,v0,x]
             ·linarith only[A,B,S,W,a1,a3,bad62,c0,c4,d0,g0,g5,h3,j,j5,plush1,plusintI,plusparA,q,v0,v1,x]
            ·linarith only[A,B,J,S,W,a1,a3,b5,bad62,c0,c4,d0,g0,g5,j,j5,l0,plush1,plusintI,q,x]
           ·linarith only[A,B,C,J,S,W,a1,a3,a6,bad62,c0,c4,d0,g5,j,l0,n,plush1,plusintI,plusparA,x]
           ·linarith only[A,B,C,a1,a3,a6,bad62,c0,c4,g0,g5,j,plush1,plusintI,plusparA,q]
      ·rcases a1 with a1|a1
       ·linarith only[V,a1,a2,a6,bad62,e3,j,j2,n,plusintI,q,t]
       ·rcases r5 with r5|r5
        ·linarith only[A,B,C,V,a1,a2,a3,a6,bad62,c0,d0,g5,j,n,plusintI,q,r5,t,v1]
        ·linarith only[A,B,C,a1,a3,a6,b5,bad62,c0,c4,d0,g5,j,plush1,plusintI,q,r5,v1]
     ·rcases W with W|W
      ·rcases j5 with j5|j5
       ·rcases c3 with c3|c3
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[C,I,V,Xh,bad62,c3,d5,e3,e4,j5,p,plusintI,q]
         ·linarith only[A,C,N,V,Xh,a2,bad62,c3,d5,e3,e5,g0,j,n,p,plusaug26,t]
         ·linarith only[A,L,V,W,Xh,bad62,c3,d5,e5,j5,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[C,I,V,Xh,a2,bad62,e3,e4,n,p,plusintI,q,t]
         ·linarith only[A,C,I,V,Xh,a2,bad62,c3,e3,e4,n,p,q,t]
         ·rcases a1 with a1|a1
          ·linarith only[I,L,V,Xh,a1,a2,bad62,c3,e3,h3,n,p,t]
          ·rcases r5 with r5|r5
           ·linarith only[A,B,C,L,V,Xh,a1,a3,b5,bad62,c0,c3,c4,n,p,plusaug26,plush1,r5,t]
           ·linarith only[A,B,C,J,L,S,W,Xh,a1,a3,b5,bad62,c0,c4,g5,j5,plusaug26,plush1,r5]
       ·rcases a1 with a1|a1
        ·linarith only[I,N,V,a1,bad62,e3,g0,j,j2,j5,p,plusaug14,plusaug26,t]
        ·linarith only[A,B,C,V,W,a1,a3,b5,bad62,c0,c4,d0,j,j2,j5,p,plusaug26,plush1,s2,t]
      ·rcases j5 with j5|j5
       ·rcases c3 with c3|c3
        ·linarith only[A,N,V,W,b5,bad62,c3,d0,d5,e3,e5,g0,g5,j,j2,j5,plusaug26,x]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[C,I,V,Xh,a2,bad62,e3,e4,n,p,plusintI,q,t]
         ·linarith only[A,C,I,V,Xh,a2,bad62,c3,e3,e4,n,p,q,t]
         ·rcases a1 with a1|a1
          ·linarith only[I,L,V,Xh,a1,a2,bad62,c3,e3,h3,n,p,t]
          ·rcases r5 with r5|r5
           ·linarith only[A,B,C,L,V,Xh,a1,a3,b5,bad62,c0,c3,c4,n,p,plusaug26,plush1,r5,t]
           ·rcases r7 with r7|r7
            ·linarith only[B,C,L,Xh,a1,a3,b5,bad62,c0,c3,c4,d0,n,p,plusaug26,plush1,r5,r7,t]
            ·rcases d7 with d7|d7
             ·linarith only[A,B,C,I,L,W,Xh,a1,a3,b5,bad62,c0,c4,d7,p,plush1,r7,x]
             ·rcases v1 with v1|v1
              ·rcases plusparA with plusparA|plusparA|plusparA
               ·rcases l0 with l0|l0
                ·linarith only[B,I,a3,c0,j5,l0,plusparA,r7,v1]
                ·rcases y1 with y1|y1
                 ·linarith only[C,L,W,Xh,a1,b5,bad62,c4,d0,g5,l0,n,plusaug26,plush1,v1,x,y1]
                 ·rcases v0 with v0|v0
                  ·rcases plusaug75 with plusaug75|plusaug75
                   ·linarith only[A,C,J,L,S,W,Xh,a1,b5,bad62,c4,g5,j5,plusaug75,plusintI,v0,x]
                   ·linarith only[A,B,C,J,L,V,W,Xh,a1,a3,b5,bad62,c0,c4,n,p,plusaug26,plusaug75,plush1,x]
                  ·linarith only[A,B,F,I,J,S,W,Xh,a1,a3,bad62,c0,g5,h3,j5,plush1,plusintI,plusparA,v0,x,y1]
               ·rcases l0 with l0|l0
                ·linarith only[A,B,C,L,V,Xh,a1,a3,bad62,c0,c3,c4,l0,p,plusaug26,plush1,plusparA,r5,t]
                ·linarith only[A,B,C,J,L,S,W,Xh,a1,a3,bad62,c0,c4,g5,l0,n,plusaug26,plush1,plusparA,x]
               ·rcases y1 with y1|y1
                ·linarith only[A,B,C,L,Xh,a1,a3,bad62,c0,c3,c4,d7,n,plusaug26,plush1,plusparA,t,v1,y1]
                ·rcases l0 with l0|l0
                 ·linarith only[A,B,L,V,Xh,a1,a3,b0,bad62,c0,c3,j5,l0,p,plusintI,t,v1,y1]
                 ·rcases plusadv35 with plusadv35|plusadv35|plusadv35|plusadv35
                  ·linarith only[A,C,L,V,W,Xh,a1,b0,b1,bad62,c4,g5,j,j2,l0,n,plusadv35,plush1,t,y1]
                  ·linarith only[A,W,Xh,a1,a6,b0,bad62,c4,e5,g5,h3,j,plusadv35,plush1,r5,v1,x,y1]
                  ·rcases v0 with v0|v0
                   ·linarith only[A,B,C,I,J,L,S,W,Xh,a1,a3,bad62,c0,c4,g5,j5,plusaug26,plush1,plusparA,v0,x]
                   ·linarith only[A,F,I,S,W,a1,g5,h3,j5,plusadv35,plusintI,plusparA,v0,v1,x]
                  ·linarith only[B,C,I,L,W,Xh,a1,a3,b1,bad62,c0,c4,l0,n,p,plusadv35,plusaug26,plush1,plusparA]
              ·rcases u8 with u8|u8
               ·rcases y1 with y1|y1
                ·linarith only[A,C,N,V,Xh,b5,bad62,c3,c4,d0,g0,j,n,p,plusaug26,q,t,u8,y1]
                ·linarith only[A,I,J,N,S,W,Xh,a1,b5,bad62,g0,h3,j,j5,plusintI,t,v1,x,y1]
               ·linarith only[A,F,I,J,L,Xh,a1,bad62,h3,p,plusintI,r7,t,u8,v1]
       ·rcases a1 with a1|a1
        ·linarith only[I,N,V,a1,bad62,e3,g0,j,j2,j5,p,plusaug14,plusaug26,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[C,V,Xh,a1,b5,bad62,e3,j,j2,j5,p,plusaug14,plusintI,s2,t]
         ·linarith only[A,C,V,Xh,a1,a2,bad62,j5,p,plusaug14,q,s2,t]
         ·rcases v0 with v0|v0
          ·rcases c3 with c3|c3
           ·linarith only[A,B,C,L,V,W,Xh,a1,a3,b5,bad62,c0,c3,c4,plusaug26,plush1,t,v0,x]
           ·rcases C5 with C5|C5
            ·rcases l0 with l0|l0
             ·linarith only[B,C,C5,L,Xh,a1,a3,b5,bad62,c0,c3,c4,j5,l0,p,plusaug26,plush1,t]
             ·linarith only[B,C,C5,L,W,Xh,a1,a3,b5,bad62,c0,c4,g5,j5,l0,plusaug26,plush1,x]
            ·rcases l0 with l0|l0
             ·linarith only[A,B,C,C5,L,V,Xh,a1,a3,b5,bad62,c0,c3,c4,l0,p,plusaug26,plush1,t]
             ·linarith only[A,C5,J,L,S,W,Xh,a1,b5,bad62,c4,g5,h3,j5,l0,plush1,plusintI,x]
          ·linarith only[A,B,L,V,Xh,a1,a3,b5,bad62,c0,j5,p,plusaug26,plush1,s2,t,v0]
 ·rcases n with n|n
  ·rcases u8 with u8|u8
   ·rcases A with A|A
    ·rcases e3 with e3|e3
     ·linarith only[C,d0,e3,e4,plusaug26]
     ·linarith only[A,E,I,J,N,S,bad62,d5,e3,e5,g0,j,j2,n,p,plusaug26]
    ·rcases Xh with Xh|Xh|Xh
     ·linarith only[C,J,S,Xh,b5,bad62,d0,d5,e4,j,j2,n,p,q]
     ·linarith only[A,C,E,J,S,Xh,a2,bad62,d5,e4,n,p,q]
     ·linarith only[A,C,E,J,S,Xh,b5,bad62,c4,d5,h3,n,p,plusaug26,q,u8]
   ·rcases Xh with Xh|Xh|Xh
    ·linarith only[C,J,S,Xh,b5,bad62,d0,d5,e4,j,j2,n,p,q]
    ·linarith only[C,E,F,J,S,Xh,a2,bad62,e4,e5,h3,n,p,u8]
    ·linarith only[C,E,F,J,S,Xh,a2,bad62,e4,e5,h3,n,p,u8]
  ·rcases A with A|A
   ·rcases c3 with c3|c3
    ·rcases e3 with e3|e3
     ·linarith only[C,d0,e3,e4,plusaug26]
     ·linarith only[A,I,N,V,bad62,c3,d5,e3,e5,g0,j,j2,n,p,plusaug26,t]
    ·rcases Xh with Xh|Xh|Xh
     ·linarith only[C,V,Xh,a2,a6,b5,bad62,d0,e4,j,n,p,q,t]
     ·rcases a1 with a1|a1
      ·rcases e3 with e3|e3
       ·linarith only[C,d0,e3,e4,plusaug26]
       ·linarith only[C,I,N,Xh,a1,bad62,c2,c3,c4,e3,e5,g0,g8,j,n,p,plusaug26,plush2,t]
      ·linarith only[A,C,Xh,a1,b5,bad62,c2,c3,c4,d0,g8,j,j2,n,p,plusaug14,plusaug26,plush2,t]
     ·linarith only[B,L,V,Xh,a3,b5,bad62,c0,c3,c4,h3,n,p,plusaug14,plusaug26,plush1,q,t]
   ·rcases e3 with e3|e3
    ·linarith only[C,d0,e3,e4,plusaug26]
    ·rcases plusintI with plusintI|plusintI
     ·rcases Xh with Xh|Xh|Xh
      ·linarith only[V,Xh,a2,a6,bad62,d0,e3,j,n,plusintI,q,t]
      ·linarith only[A,C,V,Xh,a2,a3,a6,bad62,c0,c4,d0,d5,g0,j,n,p,plush1,plusintI,q,t]
      ·linarith only[A,C,V,Xh,a2,a3,a6,bad62,c0,c4,d0,d5,g0,h3,j,n,p,plush1,plusintI,q,t]
     ·rcases W with W|W
      ·rcases j5 with j5|j5
       ·rcases c3 with c3|c3
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[C,I,V,Xh,bad62,c3,d5,e3,e4,j5,p,plusintI,q]
         ·linarith only[A,C,N,V,Xh,a2,bad62,c3,d5,e3,e5,g0,j,n,p,plusaug26,t]
         ·linarith only[A,L,V,W,Xh,bad62,c3,d5,e5,j5,t]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[C,I,V,Xh,a2,bad62,e3,e4,n,p,plusintI,q,t]
         ·linarith only[A,C,I,V,Xh,a2,bad62,c3,e3,e4,n,p,q,t]
         ·linarith only[A,C,I,L,V,Xh,a2,bad62,c3,e3,h3,n,p,q,t]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[C,N,V,Xh,b5,bad62,e3,e5,g0,j,j5,p,plusaug14,plusintI,t]
        ·linarith only[A,C,V,Xh,a2,bad62,e5,j5,p,plusaug14,s2,t]
        ·linarith only[A,C,L,V,Xh,a2,bad62,h3,j5,p,plusaug14,q,s2,t]
      ·rcases j5 with j5|j5
       ·rcases c3 with c3|c3
        ·linarith only[A,N,V,W,b5,bad62,c3,d0,d5,e3,e5,g0,g5,j,j2,j5,plusaug26,x]
        ·rcases Xh with Xh|Xh|Xh
         ·linarith only[C,I,V,Xh,a2,bad62,e3,e4,n,p,plusintI,q,t]
         ·linarith only[A,C,I,V,Xh,a2,bad62,c3,e3,e4,n,p,q,t]
         ·linarith only[A,C,I,L,V,Xh,a2,bad62,c3,e3,h3,n,p,q,t]
       ·rcases Xh with Xh|Xh|Xh
        ·linarith only[C,N,V,Xh,b5,bad62,e3,e5,g0,j,j5,p,plusaug14,plusintI,t]
        ·linarith only[A,C,V,Xh,a2,bad62,e5,j5,p,plusaug14,s2,t]
        ·linarith only[A,C,L,V,Xh,a2,bad62,h3,j5,p,plusaug14,q,s2,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree65haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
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
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
