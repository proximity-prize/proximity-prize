import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65fourM {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (J:0≤ -l+2*s-o)
 (p:0≤ -s∨0≤ l-2*s+o)
 (p8:0≤ 1+2*d+i)
 (a8:0≤ -d+o-z+i)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (f6:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (h7:0≤ xr-yr∨0≤ xr)
 (Q:0≤ -xr∨0≤ -yr)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (g3:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (U:0≤ -R+T∨0≤ -4+R-T)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug123:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug195:0≤ -(g-yy-restG+(-2)*(g-yy))+(-8)∨0≤ (g-yy-restG+(-2)*(g-yy))-(0))
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (pluscut1:0≤ (-12)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(-8))
 (pluscut16:0≤ (-4)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(0))
 (pluscut26:0≤ (8)-(4*d-2*uu)∨0≤ (4*d-2*uu)-(12))
 (plushirestG:0≤ 4-restG)
 (pluslorestG:0≤ restG)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (plusred:0≤ -g∨0≤ -yy):
 0≤4*k-1*s+2*a+2*d-1*o-2*z+14*i-4*b+1*R+1*H+2*v:=by
 by_contra! bad62
 rcases g0 with g0|g0
 ·rcases S with S|S
  ·rcases rowX63 with rowX63|rowX63
   ·rcases g3 with g3|g3
    ·rcases plusred with plusred|plusred
     ·rcases p with p|p
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut1 with pluscut1|pluscut1
        ·linarith only[C,D,L,N,S,rowX63,a8,b7,bad62,c1,j,p,p9,plusaug30,pluscut1,plusred,r,w]
        ·rcases e7 with e7|e7
         ·linarith only[C,D,L,S,rowX63,a0,a8,b0,b3,b7,bad62,c0,c6,e7,g0,p,p9,plusaug30,pluscut1,t]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·linarith only[C,D,I,L,S,b0,b7,bad62,c1,e7,g0,j,p,p9,plusaug24,plusaug30,w]
          ·rcases h7 with h7|h7
           ·linarith only[A,C,J,L,S,a0,b0,b3,b6,b7,bad62,c0,e7,g0,h7,p,plusaug30,pluscut1,r,score62,w,x]
           ·linarith only[C,D,L,S,a0,b0,b3,b7,bad62,c0,e7,g0,h7,p,plusaug24,plusaug30,pluscut1,w,x]
       ·rcases e7 with e7|e7
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·linarith only[plusaug29,plusone62]
         ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,e7,f3,g0,p,p9,plusaug30,plusone62,plusred,r,t]
         ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,c6,e7,f3,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
         ·linarith only[C,a0,c1,c6,e7,plusone62,y]
         ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,c6,e7,f3,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
         ·linarith only[C,p9,plusaug26,plusone62]
         ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
        ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut1 with pluscut1|pluscut1
        ·linarith only[C,D,L,N,S,rowX63,a5,a8,b7,bad62,c1,j,p,p9,plusaug30,pluscut1,plusred,r,w]
        ·rcases b2 with b2|b2
         ·rcases e7 with e7|e7
          ·linarith only[C,D,L,S,rowX63,a0,a8,b0,b2,b7,bad62,c0,c6,e7,g0,h,p,plusaug30,pluscut1,plusred,t]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·rcases h7 with h7|h7
            ·linarith only[A,C,D,J,L,S,b0,b2,b6,b7,bad62,c1,e7,g0,h,h7,j,plusaug24,plusaug30,score62,w,x]
            ·linarith only[C,D,L,S,a0,b0,b2,b7,bad62,c1,e7,g0,h,h7,j,p,plusaug24,plusaug30,w]
           ·rcases n4 with n4|n4
            ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
             ·linarith only[C,I,L,rowX63,a5,b0,bad62,c0,e7,g0,j,p,p9,plusaug24,plusaug30,pluscut1,plusparA2,w,x]
             ·rcases h7 with h7|h7
              ·linarith only[A,C,D,J,L,S,a0,a5,b0,b6,b7,bad62,e7,g0,h7,j,plusaug30,plusparA2,r,w,x]
              ·linarith only[C,D,L,S,rowX63,a0,a5,b0,b7,bad62,e7,g0,h7,j,p,plusaug30,plusparA2,plusred,r,w]
             ·linarith only[C,L,S,rowX63,a0,b0,b3,b7,bad62,c0,g0,n4,p9,plusaug24,plusaug30,pluscut1,plusparA2,score62,w,x]
            ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,f,g0,j,n4,p,p9,plusaug30,r,w]
         ·linarith only[C,D,L,S,rowX63,a8,b0,b2,b7,bad62,g0,j,p,p9,plusaug30,r,t,w,x]
       ·rcases b2 with b2|b2
        ·rcases e7 with e7|e7
         ·rcases pluscut1 with pluscut1|pluscut1
          ·linarith only[C,D,L,N,S,rowX63,a0,b2,b7,bad62,c6,e7,f3,h,p,p9,plusaug29,plusaug30,pluscut1,plusred,t]
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug29,plusone62]
           ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,c0,e7,g0,p9,plusaug30,pluscut1,plusone62,score62,t,x]
           ·rcases f6 with f6|f6|f6
            ·linarith only[C,D,L,S,a0,b0,b2,b7,bad62,c0,c6,e7,f6,g0,h,p,plusaug30,pluscut1,plusone62,t,x]
            ·linarith only[C,D,S,a0,b7,c6,e7,f6,plusone62,t]
            ·linarith only[D,L,S,rowX63,a0,b0,b2,b7,bad62,c0,c6,e7,f3,f6,g0,h,p,plusaug29,plusaug30,pluscut1,plusone62,t]
           ·linarith only[C,a0,c1,c6,e7,plusone62,y]
           ·rcases f6 with f6|f6|f6
            ·linarith only[C,D,L,S,rowX63,a0,a5,b0,b7,bad62,c0,e7,f3,f6,g0,p,plusaug30,pluscut1,plusone62,r,t]
            ·linarith only[a0,c1,c6,e7,f6,plusaug30,plusone62,t]
            ·linarith only[a0,c1,c6,e7,f6,t]
           ·linarith only[C,p9,plusaug26,plusone62]
           ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
         ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,e7,g0,h,j,p,p9,plusaug29,plusaug30,r,t]
        ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,f3,g0,j,p,p9,plusaug29,plusaug30,plusred,r,t]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases e7 with e7|e7
       ·linarith only[C,J,L,a0,b0,bad62,c1,e7,g0,g3,h,plusred,t]
       ·rcases h7 with h7|h7
        ·linarith only[A,I,J,L,rowX63,a5,b0,bad62,e7,g0,g3,h,h7,j,plusaug30,plusred,w]
        ·linarith only[C,I,J,L,S,b0,b3,b7,bad62,e7,g0,g3,h,h7,j,plusaug30,plusred,r,w]
      ·linarith only[J,L,b0,bad62,g0,g3,h,j,plusaug30,plusred,t]
    ·rcases plusred with plusred|plusred
     ·rcases b2 with b2|b2
      ·rcases p with p|p
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[C,D,L,N,S,rowX63,a8,b7,bad62,c1,j,p,p9,plusaug30,pluscut1,plusred,r,w]
         ·rcases e7 with e7|e7
          ·linarith only[C,D,L,S,rowX63,a0,a8,b0,b3,b7,bad62,c0,c6,e7,g0,p,p9,plusaug30,pluscut1,t]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,D,I,L,S,b0,b7,bad62,c1,e7,g0,j,p,p9,plusaug24,plusaug30,w]
           ·rcases h7 with h7|h7
            ·linarith only[A,C,L,S,a0,b0,b2,b3,b6,b7,bad62,e7,f3,f7,g0,g3,h7,p,plusaug30,r,w,x]
            ·linarith only[C,D,L,S,a0,b0,b3,b7,bad62,c0,e7,g0,h7,p,plusaug24,plusaug30,pluscut1,w,x]
        ·rcases e7 with e7|e7
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug29,plusone62]
          ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,e7,f3,g0,p,p9,plusaug30,plusone62,plusred,r,t]
          ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,c6,e7,f3,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
          ·linarith only[C,a0,c1,c6,e7,plusone62,y]
          ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,c6,e7,f3,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
          ·linarith only[C,p9,plusaug26,plusone62]
          ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
         ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[C,D,L,S,rowX63,a8,b0,b2,b7,bad62,g0,g3,j,p,p9,plusaug30,r,t,w,x]
        ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,f3,g0,g3,j,p,p9,plusaug29,plusaug30,plusred,r,t]
      ·rcases p with p|p
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[C,D,L,N,S,rowX63,a8,b7,bad62,c1,j,p,p9,plusaug30,pluscut1,plusred,r,w]
         ·rcases e7 with e7|e7
          ·linarith only[C,D,L,S,rowX63,a0,a8,b0,b3,b7,bad62,c0,c6,e7,g0,p,p9,plusaug30,pluscut1,t]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,D,I,L,S,b0,b7,bad62,c1,e7,g0,j,p,p9,plusaug24,plusaug30,w]
           ·rcases h7 with h7|h7
            ·linarith only[A,C,L,S,a0,b0,b2,b3,b6,b7,bad62,e7,f3,f7,g0,h7,p,plusaug30,r,w,x]
            ·linarith only[C,D,L,S,a0,b0,b3,b7,bad62,c0,e7,g0,h7,p,plusaug24,plusaug30,pluscut1,w,x]
        ·rcases e7 with e7|e7
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug29,plusone62]
          ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,e7,f3,g0,p,p9,plusaug30,plusone62,plusred,r,t]
          ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,c6,e7,f3,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
          ·linarith only[C,a0,c1,c6,e7,plusone62,y]
          ·linarith only[C,D,L,S,rowX63,a0,b0,b7,bad62,c6,e7,f3,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
          ·linarith only[C,p9,plusaug26,plusone62]
          ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
         ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[C,D,L,S,rowX63,a8,b0,b2,b7,bad62,g0,j,p,p9,plusaug30,r,t,w,x]
        ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,f3,g0,j,p,p9,plusaug29,plusaug30,plusred,r,t]
     ·linarith only[b0,g0,g3,plusred,x]
   ·rcases g3 with g3|g3
    ·rcases p with p|p
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases pluscut1 with pluscut1|pluscut1
       ·rcases plusred with plusred|plusred
        ·linarith only[C,L,N,bad62,c1,j,p,p9,plusaug30,pluscut1,plusred,r,t,w,y]
        ·rcases e7 with e7|e7
         ·linarith only[C,J,L,S,a0,b0,b3,b7,bad62,e7,g0,g3,h,p,plusred,t,y]
         ·linarith only[C,I,J,L,b0,bad62,e7,g0,g3,h,j,p,p9,plusaug30,plusred,r,w]
       ·rcases e7 with e7|e7
        ·linarith only[C,L,S,a0,b0,b3,b7,bad62,c0,c1,e7,g0,p,p9,plusaug30,pluscut1,t,x,y]
        ·rcases plusaug24 with plusaug24|plusaug24
         ·linarith only[C,D,I,L,S,b0,b7,bad62,c1,e7,g0,j,p,p9,plusaug24,plusaug30,w]
         ·rcases h7 with h7|h7
          ·linarith only[A,C,J,L,S,a0,b0,b3,b6,b7,bad62,c0,e7,g0,h7,p,plusaug30,pluscut1,r,score62,w,x]
          ·linarith only[C,L,S,rowX63,a0,b0,b3,b7,bad62,c0,e7,g0,h7,p,plusaug24,plusaug30,pluscut1,w,x]
      ·rcases plusred with plusred|plusred
       ·rcases pluscut1 with pluscut1|pluscut1
        ·linarith only[C,D,L,N,rowX63,bad62,c1,j,p,p9,plusaug29,plusaug30,pluscut1,plusred,t,y]
        ·rcases e7 with e7|e7
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug29,plusone62]
          ·linarith only[C,D,L,S,rowX63,b0,b7,bad62,c0,c1,g0,j,p,p9,plusaug30,pluscut1,plusone62,t]
          ·linarith only[C,D,S,rowX63,a0,b7,c6,d6,e7,plusaug30,plusone62,plusred,t]
          ·linarith only[C,a0,c1,c6,e7,plusone62,y]
          ·linarith only[D,L,S,rowX63,a0,b0,b7,bad62,d6,e7,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
          ·linarith only[C,p9,plusaug26,plusone62]
          ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
         ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
       ·linarith only[J,L,b0,bad62,g0,g3,h,j,plusaug30,plusred,t]
     ·rcases b2 with b2|b2
      ·rcases pluscut1 with pluscut1|pluscut1
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases plusred with plusred|plusred
         ·linarith only[C,L,N,b2,bad62,c1,h,j,p,p9,plusaug30,pluscut1,plusred,r,t,w,y]
         ·rcases e7 with e7|e7
          ·linarith only[C,J,L,a0,b0,bad62,c1,e7,g0,g3,h,plusred,t]
          ·rcases h7 with h7|h7
           ·linarith only[A,I,J,L,N,a5,b0,bad62,e7,g0,g3,h,h7,j,p8,plusaug30,pluscut1,plusred,r,w]
           ·linarith only[C,D,I,J,L,S,b0,b7,bad62,e7,g0,g3,h,h7,j,plusaug30,plusred,r,w]
        ·rcases plusred with plusred|plusred
         ·linarith only[C,D,L,N,rowX63,b2,bad62,c1,h,j,p,p9,plusaug29,plusaug30,pluscut1,plusred,t,y]
         ·linarith only[J,L,b0,bad62,g0,g3,h,j,plusaug30,plusred,t]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases e7 with e7|e7
         ·linarith only[C,D,L,S,a0,b0,b2,b3,b7,bad62,c0,c1,e7,g0,h,p,p9,plusaug30,pluscut1,t,x]
         ·rcases plusaug24 with plusaug24|plusaug24
          ·rcases h7 with h7|h7
           ·linarith only[A,C,D,J,L,S,b0,b2,b6,b7,bad62,c1,e7,g0,h,h7,j,plusaug24,plusaug30,score62,w,x]
           ·linarith only[C,D,L,S,a0,b0,b2,b7,bad62,c1,e7,g0,h,h7,j,p,plusaug24,plusaug30,w]
          ·rcases n4 with n4|n4
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·linarith only[C,I,L,b0,b2,bad62,c0,e7,g0,h,j,p,p9,plusaug24,plusaug30,pluscut1,plusparA2,w,x]
            ·rcases h7 with h7|h7
             ·linarith only[A,C,D,J,L,S,a0,a5,b0,b6,b7,bad62,e7,g0,h7,j,plusaug30,plusparA2,r,w,x]
             ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,e7,g0,h,h7,j,p,plusaug30,plusparA2,r,w]
            ·linarith only[C,D,L,S,a0,b0,b2,b3,b7,bad62,c0,g0,h,n4,p,p9,plusaug24,plusaug30,pluscut1,plusparA2,x]
           ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,f,g0,j,n4,p,p9,plusaug30,r,w]
        ·rcases e7 with e7|e7
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug29,plusone62]
          ·linarith only[C,D,L,S,rowX63,a0,b0,b2,b7,bad62,c0,e7,g0,h,j,p,p9,plusaug30,pluscut1,plusone62,t]
          ·linarith only[C,D,S,rowX63,a0,b0,b7,c0,c6,d6,e7,g0,plusaug30,pluscut1,plusone62,t]
          ·linarith only[C,a0,c1,c6,e7,plusone62,y]
          ·linarith only[C,D,S,rowX63,a0,b0,b7,c0,c6,d6,e7,g0,plusaug30,pluscut1,plusone62,t]
          ·linarith only[C,p9,plusaug26,plusone62]
          ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
         ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,e7,g0,h,j,p,p9,plusaug29,plusaug30,r,t]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,c1,g0,j,p,p9,plusaug30,r,t,w]
       ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,c1,g0,j,p,p9,plusaug29,plusaug30,r,t]
    ·rcases p with p|p
     ·rcases plusred with plusred|plusred
      ·rcases b2 with b2|b2
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[C,L,N,bad62,c1,j,p,p9,plusaug30,pluscut1,plusred,r,t,w,y]
         ·rcases e7 with e7|e7
          ·linarith only[C,L,S,a0,b0,b3,b7,bad62,c0,c1,e7,g0,p,p9,plusaug30,pluscut1,t,x,y]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,D,I,L,S,b0,b7,bad62,c1,e7,g0,j,p,p9,plusaug24,plusaug30,w]
           ·rcases h7 with h7|h7
            ·linarith only[A,L,S,rowX63,a0,b0,b2,b3,b6,b7,bad62,c6,e7,g0,g3,h7,p,plusaug30,r,score62,w,x]
            ·linarith only[C,L,S,rowX63,a0,b0,b3,b7,bad62,c0,e7,g0,h7,p,plusaug24,plusaug30,pluscut1,w,x]
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[C,D,L,N,rowX63,bad62,c1,j,p,p9,plusaug29,plusaug30,pluscut1,plusred,t,y]
         ·rcases e7 with e7|e7
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug29,plusone62]
           ·linarith only[C,D,L,S,rowX63,b0,b7,bad62,c0,c1,g0,j,p,p9,plusaug30,pluscut1,plusone62,t]
           ·linarith only[C,D,S,rowX63,a0,b7,c6,d6,e7,plusaug30,plusone62,plusred,t]
           ·linarith only[C,a0,c1,c6,e7,plusone62,y]
           ·linarith only[D,L,S,rowX63,a0,b0,b7,bad62,d6,e7,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
           ·linarith only[C,p9,plusaug26,plusone62]
           ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
          ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[C,L,N,bad62,c1,j,p,p9,plusaug30,pluscut1,plusred,r,t,w,y]
         ·rcases e7 with e7|e7
          ·linarith only[C,L,S,a0,b0,b3,b7,bad62,c0,c1,e7,g0,p,p9,plusaug30,pluscut1,t,x,y]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[C,D,I,L,S,b0,b7,bad62,c1,e7,g0,j,p,p9,plusaug24,plusaug30,w]
           ·rcases h7 with h7|h7
            ·linarith only[A,L,S,rowX63,a0,b0,b2,b3,b6,b7,bad62,c6,e7,g0,h7,p,plusaug30,r,score62,w,x]
            ·linarith only[C,L,S,rowX63,a0,b0,b3,b7,bad62,c0,e7,g0,h7,p,plusaug24,plusaug30,pluscut1,w,x]
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[C,D,L,N,rowX63,bad62,c1,j,p,p9,plusaug29,plusaug30,pluscut1,plusred,t,y]
         ·rcases e7 with e7|e7
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·linarith only[plusaug29,plusone62]
           ·linarith only[C,D,L,S,rowX63,b0,b7,bad62,c0,c1,g0,j,p,p9,plusaug30,pluscut1,plusone62,t]
           ·linarith only[C,D,S,rowX63,a0,b7,c6,d6,e7,plusaug30,plusone62,plusred,t]
           ·linarith only[C,a0,c1,c6,e7,plusone62,y]
           ·linarith only[D,L,S,rowX63,a0,b0,b7,bad62,d6,e7,g0,p,plusaug29,plusaug30,plusone62,plusred,t]
           ·linarith only[C,p9,plusaug26,plusone62]
           ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
          ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
      ·linarith only[b0,g0,g3,plusred,x]
     ·rcases plusred with plusred|plusred
      ·rcases b2 with b2|b2
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,c1,g0,g3,j,p,p9,plusaug30,r,t,w]
        ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,g0,g3,j,p,p9,plusaug29,plusaug30,plusred,t]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,c1,g0,j,p,p9,plusaug30,r,t,w]
        ·linarith only[C,D,L,S,rowX63,b0,b2,b7,bad62,g0,j,p,p9,plusaug29,plusaug30,plusred,t]
      ·linarith only[b0,g0,g3,plusred,x]
  ·rcases p with p|p
   ·rcases g3 with g3|g3
    ·rcases Q with Q|Q
     ·rcases e7 with e7|e7
      ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut1 with pluscut1|pluscut1
        ·rcases plusred with plusred|plusred
         ·linarith only[C,I,L,N,bad62,c1,e7,j,p,p9,plusaug30,pluscut1,plusred,r,w,y]
         ·linarith only[C,I,J,L,b0,bad62,e7,g0,g3,h,j,p,p9,plusaug30,plusred,r,w]
        ·linarith only[C,D,I,L,S,b0,b7,bad62,c0,e7,g0,j,p,p9,plusaug30,pluscut1,w,x]
       ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases e7 with e7|e7
       ·linarith only[A,C,D,J,Q,S,a0,a8,b7,c6,e7,f3,p,r,t,y]
       ·linarith only[A,C,D,I,J,L,Q,S,a5,b0,b7,bad62,e7,g0,j,p9,plusaug30,r,score62,w,x]
      ·rcases e7 with e7|e7
       ·linarith only[A,C,D,J,Q,S,a0,b6,b7,c6,e7,f3,p,plusaug30,r,t,y]
       ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
    ·rcases Q with Q|Q
     ·rcases plusred with plusred|plusred
      ·rcases e7 with e7|e7
       ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases pluscut1 with pluscut1|pluscut1
         ·linarith only[C,I,L,N,bad62,c1,e7,j,p,p9,plusaug30,pluscut1,plusred,r,w,y]
         ·linarith only[C,D,I,L,S,b0,b7,bad62,c0,e7,g0,j,p,p9,plusaug30,pluscut1,w,x]
        ·linarith only[C,D,I,L,S,b0,b7,bad62,e7,f7,g0,j,p,p9,plusaug29,plusaug30,r]
      ·linarith only[b0,g0,g3,plusred,x]
     ·rcases b2 with b2|b2
      ·linarith only[A,C,L,Q,S,b0,b2,b3,b6,b7,bad62,g0,g3,j,p,p9,plusaug29,r,t,w,x]
      ·linarith only[A,C,D,L,Q,S,b0,b2,b6,b7,bad62,g0,j,p,p9,plusaug29,r,t,w,x]
   ·rcases g3 with g3|g3
    ·rcases Q with Q|Q
     ·rcases b2 with b2|b2
      ·rcases pluscut1 with pluscut1|pluscut1
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases e7 with e7|e7
         ·linarith only[C,D,I,L,Q,S,b0,b2,b7,bad62,e7,g0,h,j,p,plusaug30,r,t,y]
         ·rcases plusred with plusred|plusred
          ·linarith only[C,I,L,N,b2,bad62,c1,e7,h,j,p,p9,plusaug30,pluscut1,plusred,r,w,y]
          ·linarith only[C,D,I,J,L,S,b0,b7,bad62,e7,g0,g3,h,j,p9,plusaug30,plusred,r,w]
        ·rcases e7 with e7|e7
         ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
         ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,e7,f7,g0,h,j,p,p9,plusaug29,plusaug30,r]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases e7 with e7|e7
         ·linarith only[C,D,L,Q,S,a0,b0,b2,b7,bad62,c0,e7,g0,h,j,p,plusaug30,pluscut1,t,x,y]
         ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,c0,e7,g0,h,j,p,p9,plusaug30,pluscut1,r,w,x]
        ·rcases e7 with e7|e7
         ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
         ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,e7,f7,g0,h,j,p,p9,plusaug29,plusaug30,r]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[C,I,L,Q,S,b0,b2,b3,b7,bad62,g0,j,p,plusaug30,r,t,w,x,y]
       ·linarith only[C,D,I,L,Q,S,b0,b2,b7,bad62,g0,j,p,plusaug29,plusaug30,r,t,x,y]
     ·rcases b2 with b2|b2
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases e7 with e7|e7
        ·linarith only[A,C,D,J,L,Q,S,a0,a8,b0,b2,b7,bad62,c6,e7,f3,g0,h,plusaug30,r,t]
        ·linarith only[A,C,D,I,J,L,Q,S,a5,b0,b7,bad62,e7,g0,j,p9,plusaug30,r,score62,w,x]
       ·rcases e7 with e7|e7
        ·linarith only[A,C,D,J,L,Q,S,a0,b0,b2,b6,b7,bad62,c6,e7,f3,g0,h,plusaug30,r,t,y]
        ·linarith only[C,D,I,L,S,b0,b2,b7,bad62,e7,f7,g0,h,j,p,p9,plusaug29,plusaug30,r]
      ·linarith only[A,C,L,Q,S,b0,b2,b3,b6,b7,bad62,g0,j,p,p9,plusaug29,r,t,w,x]
    ·rcases b2 with b2|b2
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[C,L,S,b0,b2,b3,b7,bad62,c1,g0,g3,j,p,plusaug30,r,t,w,x,y]
      ·linarith only[C,D,L,S,b0,b2,b7,bad62,c1,g0,g3,j,p,plusaug29,plusaug30,r,t,x,y]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[C,L,S,b0,b2,b3,b7,bad62,c1,g0,j,p,plusaug30,r,t,w,x,y]
      ·linarith only[C,D,L,S,b0,b2,b7,bad62,c1,g0,j,p,plusaug29,plusaug30,r,t,x,y]
 ·rcases e8 with e8|e8
  ·rcases h7 with h7|h7
   ·rcases plusaug30 with plusaug30|plusaug30
    ·rcases pluscut16 with pluscut16|pluscut16
     ·rcases e7 with e7|e7
      ·rcases Q with Q|Q
       ·linarith only[A,C,J,N,Q,a0,b4,b6,bad62,e7,g0,h7,p9,plusaug30,pluscut16,r,score62,t,y]
       ·rcases b2 with b2|b2
        ·linarith only[A,J,N,Q,a0,b2,b4,b6,bad62,c6,e7,f,g0,h,plusaug30,pluscut16,r,score62,t,y]
        ·linarith only[A,J,N,Q,a0,b2,b6,bad62,c1,c6,e7,f3,plusaug26,plusaug30,pluscut16,r,score62,y]
      ·rcases n4 with n4|n4
       ·rcases U with U|U
        ·linarith only[A,C,J,N,U,a0,a5,b4,bad62,c1,e7,g0,h7,j,p8,plusaug30,pluscut16,r,u,w]
        ·rcases plusaug195 with plusaug195|plusaug195
         ·rcases b2 with b2|b2
          ·rcases Q with Q|Q<;>linarith only[A,N,Q,U,a0,a8,b2,b6,c6,f,h7,n4,plusaug195,pluscut16,plushirestG,r]
          ·rcases Q with Q|Q
           ·linarith only[A,L,Q,a0,b2,b6,bad62,f,h7,j,n4,plusaug195,plusaug30,plushirestG,r,score62,t,u,y]
           ·linarith only[A,I,L,N,Q,b2,b6,bad62,e7,f,j,p8,plusaug195,plusaug30,pluscut16,plushirestG,r,score62,u,y]
         ·rcases plusred with plusred|plusred
          ·linarith only[A,C,I,N,U,a5,b4,bad62,c1,e0,e7,g0,h7,j,plusaug30,pluscut16,plusred,r,y]
          ·linarith only[C,I,N,U,b4,bad62,c1,e0,e7,e8,g0,h,j,plusaug195,plusaug30,pluscut16,pluslorestG,plusred,r,y]
       ·linarith only[A,I,J,L,N,bad62,e0,h7,j,n4,plusaug30,pluscut16,r,score62,u,w]
     ·rcases U with U|U
      ·rcases Q with Q|Q
       ·linarith only[A,J,Q,U,a0,a5,a8,b4,bad62,c0,e8,g0,h7,plusaug30,pluscut16,t,u,w,y]
       ·linarith only[A,J,Q,U,a0,a5,a8,b4,bad62,c0,e8,g0,h7,plusaug30,pluscut16,r,u,y]
      ·rcases Q with Q|Q
       ·rcases plusaug195 with plusaug195|plusaug195
        ·linarith only[A,I,L,Q,a5,bad62,c0,d6,f,h7,j,plusaug195,plusaug30,pluscut16,plushirestG,t,u,w,y]
        ·rcases n4 with n4|n4
         ·rcases plusred with plusred|plusred
          ·rcases pluscut26 with pluscut26|pluscut26
           ·rcases rowX63 with rowX63|rowX63
            ·linarith only[I,J,N,Q,U,rowX63,a5,b4,bad62,e8,g0,plusaug30,pluscut26,plusred,r,score62,y]
            ·rcases S with S|S
             ·linarith only[A,C,N,Q,S,U,a0,a5,b1,b4,bad62,c6,g0,h7,n4,plusaug30,pluscut26,r,t,y]
             ·linarith only[A,D,J,N,S,U,rowX63,a0,b1,bad62,c6,e8,h7,n4,plusaug30,pluscut26,plusred,r,score62,u,y]
           ·rcases plusaug123 with plusaug123|plusaug123
            ·linarith only[A,L,Q,a0,a5,bad62,c0,c6,d6,h7,n4,plusaug123,plusaug30,pluscut26,t,u,x]
            ·linarith only[Q,a0,c6,n4,plusaug123,plusaug26,t,u,y]
          ·linarith only[J,Q,U,a0,b4,bad62,e8,g0,h,j,n4,plusaug195,pluslorestG,plusred,t,u,y]
         ·rcases plusred with plusred|plusred
          ·rcases pluscut26 with pluscut26|pluscut26
           ·linarith only[A,I,N,U,a5,b4,bad62,e0,f7,g0,h7,j,n4,plusaug30,pluscut26,plusred,r,w]
           ·rcases plusaug123 with plusaug123|plusaug123
            ·linarith only[A,I,J,L,a5,bad62,c0,d6,e8,h7,j,n4,plusaug123,plusaug30,pluscut26,u,w,x]
            ·linarith only[A,I,J,L,Q,a5,bad62,e8,h7,plusaug123,plusaug30,plusred,r,t,u,w,y]
          ·linarith only[A,I,J,L,a5,b4,bad62,e8,g0,h,h7,j,n4,plusaug195,plusaug30,pluslorestG,plusred,r,w]
       ·rcases plusaug195 with plusaug195|plusaug195
        ·linarith only[A,J,L,Q,a5,a8,bad62,c0,f,j,plusaug195,plusaug30,pluscut16,plushirestG,r,u,y]
        ·rcases S with S|S
         ·linarith only[A,C,J,S,U,a0,a5,a8,b1,b4,bad62,e8,g0,h7,plusaug30,r,t,u,w,y]
         ·rcases plusred with plusred|plusred
          ·rcases e7 with e7|e7
           ·linarith only[A,J,Q,U,a0,a5,b4,bad62,c1,c6,d6,e7,e8,f3,g0,plusaug30,plusred,t,w]
           ·rcases rowX63 with rowX63|rowX63
            ·rcases pluscut26 with pluscut26|pluscut26
             ·linarith only[I,J,N,U,rowX63,a5,b4,bad62,c6,e7,e8,g0,plusaug30,pluscut26,plusred,r,w,y]
             ·rcases n4 with n4|n4
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·linarith only[J,L,rowX63,a0,a5,bad62,c0,c6,d6,e8,n4,plusaug30,pluscut26,plusparA2,t,w,x]
               ·linarith only[J,L,rowX63,a0,a5,b4,bad62,d6,e8,g0,n4,plusaug30,plusparA2,plusred,t,u,w]
               ·linarith only[J,L,rowX63,a0,a5,b4,bad62,c0,d6,e8,g0,n4,plusaug30,pluscut26,plusparA2,score62,u,w]
              ·linarith only[A,I,J,L,rowX63,a5,b4,bad62,c0,d6,e8,g0,h7,j,n4,plusaug30,pluscut26,u,w]
            ·rcases n4 with n4|n4
             ·rcases pluscut26 with pluscut26|pluscut26
              ·linarith only[A,D,J,N,S,U,rowX63,a0,b1,bad62,c6,e8,h7,n4,plusaug30,pluscut26,plusred,r,score62,u,y]
              ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
               ·rcases plusaug123 with plusaug123|plusaug123
                ·linarith only[a0,c0,c6,d6,n4,plusaug123,pluscut26,plusparA2,t,u,w,x]
                ·linarith only[A,D,J,L,Q,S,rowX63,a0,a5,b1,b3,bad62,e8,n4,plusaug123,plusaug30,plusred,t,u,y]
               ·linarith only[A,D,L,Q,S,rowX63,a0,a5,b1,b3,b4,bad62,d6,g0,n4,plusaug30,plusparA2,plusred,t,u]
               ·linarith only[D,S,rowX63,a0,b1,b3,c0,c6,d6,n4,pluscut26,plusparA2,u]
             ·rcases pluscut26 with pluscut26|pluscut26
              ·linarith only[A,I,N,U,a5,b4,bad62,e0,f7,g0,h7,j,n4,plusaug30,pluscut26,plusred,r,w]
              ·rcases plusaug123 with plusaug123|plusaug123
               ·linarith only[A,I,J,L,a5,bad62,c0,d6,e8,h7,j,n4,plusaug123,plusaug30,pluscut26,u,w,x]
               ·linarith only[A,I,J,L,Q,a5,bad62,e8,n4,plusaug123,plusaug30,plusred,r,t,u,w,y]
          ·rcases n4 with n4|n4
           ·rcases rowX63 with rowX63|rowX63
            ·linarith only[J,U,rowX63,a0,a5,b4,bad62,d6,e8,g0,h,n4,plusaug195,plusaug30,pluslorestG,plusred,t,w]
            ·linarith only[A,D,J,Q,S,U,rowX63,a0,a5,b1,b3,b4,bad62,d6,e8,g0,h,n4,plusaug195,pluslorestG,plusred,t,y]
           ·linarith only[A,I,J,L,a5,b4,bad62,e8,g0,h,h7,j,n4,plusaug195,plusaug30,pluslorestG,plusred,r,w]
    ·rcases n4 with n4|n4
     ·rcases S with S|S
      ·rcases U with U|U
       ·rcases e7 with e7|e7
        ·rcases f6 with f6|f6|f6
         ·linarith only[A,C,D,J,S,U,a0,a5,b4,b7,bad62,c1,e8,f6,g0,h7,j,plusaug30,r,score62,t]
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·linarith only[plusaug29,plusone62]
          ·linarith only[A,J,U,a0,b4,b6,bad62,c1,c6,e8,f6,g0,h7,plusaug30,plusone62,r,score62,t,u]
          ·linarith only[C,D,S,a0,b7,c6,e7,f6,plusone62,t]
          ·linarith only[C,a0,c1,c6,e7,plusone62,y]
          ·linarith only[a0,c1,c6,e7,f6,plusaug30,plusone62,t]
          ·linarith only[C,p9,plusaug26,plusone62]
          ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
         ·linarith only[a0,c1,c6,e7,f6,t]
        ·linarith only[A,C,I,J,U,b4,b6,bad62,e7,g0,h6,h7,j,plusaug29,plusaug30,r,score62,u,x]
       ·linarith only[A,C,S,U,a0,a5,b1,b4,bad62,c6,g0,h7,n4,plusaug29,plusaug30,r,t,x,y]
      ·rcases pluscut16 with pluscut16|pluscut16
       ·rcases p with p|p
        ·linarith only[A,J,a0,b4,b6,bad62,c1,c6,e0,e8,f3,g0,h7,p,p8,p9,plusaug29,plusaug30,y]
        ·rcases plusred with plusred|plusred
         ·linarith only[A,C,D,J,N,S,a0,a5,b4,b7,bad62,c1,c6,f3,g0,h7,plusaug29,plusaug30,pluscut16,plusred,r,y]
         ·rcases plusaug195 with plusaug195|plusaug195
          ·rcases b2 with b2|b2
           ·rcases Q with Q|Q
            ·linarith only[A,L,N,Q,a0,b2,b6,bad62,c6,f,h7,p,plusaug195,plusaug29,plusaug30,pluscut16,plushirestG,r,t]
            ·linarith only[A,N,Q,a0,b2,b4,b6,bad62,c6,e8,f,g0,h7,p,plusaug195,plusaug29,plusaug30,pluscut16,plushirestG,r,t]
           ·rcases Q with Q|Q
            ·linarith only[A,Q,a0,b2,b6,c6,f,h7,n4,plusaug195,plusaug26,plushirestG,r,t,u,y]
            ·rcases f6 with f6|f6|f6
             ·linarith only[A,J,L,N,Q,b2,b6,bad62,f,f6,j,plusaug195,pluscut16,plushirestG,r,score62,u,y]
             ·linarith only[A,Q,S,a0,b1,b2,b3,b4,b6,bad62,c6,f,f6,g0,h7,n4,p,p8,plusaug195,plusaug29,plusaug30,plushirestG,y]
             ·linarith only[A,D,L,N,Q,S,b1,b2,b6,bad62,f,f6,h,j,plusaug195,plusaug29,plusaug30,pluscut16,plushirestG,r,y]
          ·linarith only[J,b4,bad62,e8,g0,h,j,plusaug195,plusaug30,pluslorestG,plusred,t]
       ·rcases plusaug195 with plusaug195|plusaug195
        ·rcases f6 with f6|f6|f6
         ·linarith only[L,bad62,c0,d6,e8,f,f6,h,j,plusaug195,plusaug30,pluscut16,plushirestG,t,u]
         ·linarith only[A,S,a0,a8,b1,b3,b4,bad62,c0,c6,f,f6,g0,h,h6,h7,n4,plusaug195,plusaug29,plusaug30,pluscut16,plushirestG,t,y]
         ·linarith only[D,L,S,b1,bad62,c0,d6,e8,f,f6,h,j,plusaug195,plusaug29,plusaug30,pluscut16,plushirestG,t]
        ·rcases plusred with plusred|plusred
         ·rcases Q with Q|Q
          ·rcases U with U|U
           ·rcases e7 with e7|e7
            ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
            ·linarith only[A,C,D,I,J,S,U,b4,b6,b7,bad62,e7,g0,h6,h7,j,plusaug29,plusaug30,r,score62,x]
           ·rcases pluscut26 with pluscut26|pluscut26
            ·rcases rowX63 with rowX63|rowX63
             ·linarith only[D,J,N,S,U,rowX63,a0,a5,b1,c6,e8,f3,n4,plusaug26,pluscut26,plusred,r,y]
             ·linarith only[A,D,J,N,S,U,rowX63,a0,a5,b1,c6,e8,h7,n4,plusaug30,pluscut26,plusred,r,y]
            ·rcases f6 with f6|f6|f6
             ·rcases plusaug123 with plusaug123|plusaug123
              ·linarith only[A,L,Q,a0,a5,bad62,c0,d6,f6,h7,j,plusaug123,plusaug30,pluscut26,t,u,x]
              ·linarith only[Q,a0,c6,n4,plusaug123,plusaug26,t,u,y]
             ·linarith only[D,S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
             ·linarith only[D,Q,S,a0,b1,c0,c6,d6,f6,n4,plusaug26,pluscut26,t,x]
          ·rcases U with U|U
           ·rcases e7 with e7|e7
            ·rcases b2 with b2|b2
             ·linarith only[A,C,D,J,Q,S,a0,b2,b4,b6,b7,bad62,c0,c6,e7,e8,g0,h,plusaug30,pluscut16,plusred,t]
             ·linarith only[A,C,D,Q,S,U,a0,b2,b7,c6,e7,f3,plusaug30,t]
            ·linarith only[A,C,D,I,J,S,U,b4,b6,b7,bad62,e7,g0,h6,h7,j,plusaug29,plusaug30,r,score62,x]
           ·rcases rowX63 with rowX63|rowX63
            ·rcases pluscut26 with pluscut26|pluscut26
             ·linarith only[D,J,N,S,U,rowX63,a0,a5,b1,c6,e8,f3,n4,plusaug26,pluscut26,plusred,r,y]
             ·rcases f6 with f6|f6|f6
              ·linarith only[J,L,rowX63,b4,bad62,c0,d6,e8,f6,g0,j,plusaug30,pluscut26,score62,t,u]
              ·linarith only[D,S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
              ·linarith only[D,L,S,rowX63,a0,a5,b1,bad62,c0,d6,e8,f6,h6,j,n4,plusaug29,plusaug30,pluscut26,t,x]
            ·rcases pluscut26 with pluscut26|pluscut26
             ·linarith only[A,D,J,N,S,U,rowX63,a0,a5,b1,c6,e8,h7,n4,plusaug30,pluscut26,plusred,r,y]
             ·rcases plusaug123 with plusaug123|plusaug123
              ·rcases f6 with f6|f6|f6
               ·linarith only[A,D,L,S,rowX63,a0,a5,b1,bad62,c0,d6,f6,h7,j,plusaug123,plusaug30,pluscut26,t,u,x]
               ·linarith only[D,S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
               ·linarith only[D,S,rowX63,a0,b1,c0,c6,d6,f6,n4,plusaug30,pluscut26,t]
              ·linarith only[D,S,rowX63,a0,b1,c6,d6,n4,plusaug123,plusaug30,plusred,t,u,y]
         ·linarith only[J,b4,bad62,e8,g0,h,j,plusaug195,plusaug30,pluslorestG,plusred,t]
     ·linarith only[A,I,J,L,a5,bad62,e0,e8,f7,h7,j,n4,plusaug29,plusaug30,r,score62,u]
   ·rcases g3 with g3|g3
    ·rcases plusred with plusred|plusred
     ·rcases p with p|p
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut16 with pluscut16|pluscut16
        ·linarith only[C,N,a0,b4,bad62,c1,g0,h7,p,p9,plusaug30,pluscut16,plusred,r,t,w,y]
        ·linarith only[J,a0,b4,bad62,c0,e8,g0,h7,p,plusaug30,pluscut16,t,u,w,x,y]
       ·linarith only[C,J,a0,b4,bad62,c1,e8,g0,h7,p,p9,plusaug29,plusaug30,plusred,r,t,y]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut16 with pluscut16|pluscut16
        ·rcases b2 with b2|b2
         ·linarith only[C,N,a0,b2,b4,bad62,c1,g0,h,h7,p,p9,plusaug30,pluscut16,plusred,r,t,w,y]
         ·linarith only[C,N,a0,b2,b4,bad62,c1,g0,h7,p,p9,plusaug30,pluscut16,plusred,r,t,w,y]
        ·rcases S with S|S
         ·rcases rowX63 with rowX63|rowX63
          ·linarith only[C,J,S,rowX63,a0,a5,a8,b1,b4,bad62,e8,g0,h7,plusaug30,plusred,t,u,w,y]
          ·rcases U with U|U
           ·rcases e7 with e7|e7
            ·rcases b2 with b2|b2
             ·linarith only[C,J,S,a0,b2,b3,b4,b7,bad62,c0,c1,e7,e8,g0,h,plusaug30,pluscut16,plusred,t,u,y]
             ·linarith only[C,D,U,rowX63,a0,b2,b3,b4,bad62,c0,c1,e7,g0,p,plusaug30,pluscut16,t,u,y]
            ·rcases b2 with b2|b2
             ·linarith only[I,U,b2,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,u,w]
             ·linarith only[I,U,b2,b4,bad62,c0,e7,g0,h7,j,p,plusaug30,pluscut16,u,w,x,y]
           ·rcases b2 with b2|b2
            ·linarith only[U,b2,e8,f,plusred]
            ·linarith only[C,S,U,a0,b1,b2,b4,bad62,c6,g0,h7,p,plusaug30,r,t,w,x,y]
         ·rcases n4 with n4|n4
          ·rcases U with U|U
           ·rcases e7 with e7|e7
            ·rcases Q with Q|Q
             ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
             ·linarith only[A,J,Q,U,a0,a5,a8,b4,bad62,c0,c6,e7,e8,g0,plusaug30,pluscut16,t,u]
            ·rcases b2 with b2|b2
             ·linarith only[I,U,b2,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,u,w]
             ·linarith only[I,U,b2,b4,bad62,c0,e7,g0,h7,j,p,plusaug30,pluscut16,u,w,x,y]
           ·rcases rowX63 with rowX63|rowX63
            ·rcases pluscut26 with pluscut26|pluscut26
             ·linarith only[J,N,S,U,rowX63,a5,b1,b3,b4,bad62,c6,e8,f3,g0,plusaug30,pluscut26,plusred,r,w,y]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[J,L,rowX63,a0,a5,bad62,c0,c6,d6,e8,n4,plusaug30,pluscut26,plusparA2,t,w,x]
              ·linarith only[J,L,rowX63,a0,a5,b4,bad62,d6,e8,g0,n4,plusaug30,plusparA2,plusred,t,u,w]
              ·linarith only[J,L,rowX63,a0,a5,b4,bad62,c0,d6,e8,g0,n4,plusaug30,pluscut26,plusparA2,score62,u,w]
            ·rcases pluscut26 with pluscut26|pluscut26
             ·linarith only[D,N,S,U,rowX63,a0,b1,c6,h7,n4,pluscut26,plusred,r,u,y]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·rcases plusaug123 with plusaug123|plusaug123
               ·linarith only[a0,c0,c6,d6,n4,plusaug123,pluscut26,plusparA2,t,u,w,x]
               ·linarith only[D,S,rowX63,a0,b1,b3,c6,d6,n4,plusaug123,plusred,t,u,y]
              ·rcases b2 with b2|b2
               ·linarith only[U,b2,e8,f,plusred]
               ·linarith only[D,L,S,rowX63,a0,b1,b2,b3,b4,bad62,d6,g0,n4,p,plusaug30,plusparA2,plusred,t,u]
              ·linarith only[D,S,rowX63,a0,b1,b3,c0,c6,d6,n4,pluscut26,plusparA2,u]
          ·rcases pluscut26 with pluscut26|pluscut26
           ·rcases b2 with b2|b2
            ·linarith only[I,b2,b4,bad62,e8,f,f7,g0,h7,j,n4,p,plusaug30,plusred,r,u,w]
            ·linarith only[I,L,N,b2,bad62,e0,f7,h7,j,n4,p,plusaug30,pluscut26,plusred,r,w]
           ·rcases plusaug123 with plusaug123|plusaug123
            ·rcases b2 with b2|b2
             ·linarith only[I,b2,b4,bad62,c0,d6,e8,f,g0,h7,j,n4,p,plusaug30,pluscut26,u,w,x]
             ·linarith only[I,L,b2,bad62,c0,d6,h7,j,n4,p,plusaug123,plusaug30,pluscut26,u,w,x]
            ·rcases b2 with b2|b2
             ·linarith only[b2,e8,f,plusaug123,plusred]
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[J,L,rowX63,a0,a5,bad62,d6,e8,h7,plusaug123,plusaug30,plusred,t,u,w,y]
              ·linarith only[D,L,S,rowX63,b1,b2,bad62,j,p,plusaug123,plusaug30,plusred,r,t,u,w,y]
       ·rcases n4 with n4|n4
        ·rcases U with U|U
         ·rcases e7 with e7|e7
          ·rcases b2 with b2|b2
           ·rcases S with S|S
            ·linarith only[C,D,J,S,a0,b2,b4,b7,bad62,c1,e8,g0,h,h7,j,plusaug29,plusaug30,plusred,r,t]
            ·linarith only[C,D,J,S,b2,b4,b7,bad62,c1,e8,g0,h,j,plusaug29,plusaug30,plusred,r,t,y]
           ·rcases pluscut16 with pluscut16|pluscut16
            ·linarith only[C,N,a0,b2,b4,bad62,c1,g0,h7,p,p9,plusaug29,plusaug30,pluscut16,plusred,r,t,y]
            ·rcases S with S|S
             ·rcases f6 with f6|f6|f6
              ·linarith only[C,U,b2,b4,bad62,c0,c1,f6,g0,j,p,plusaug30,pluscut16,t,u,x,y]
              ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
               ·linarith only[plusaug29,plusone62]
               ·linarith only[U,a0,b2,b4,bad62,c0,c1,e7,f6,g0,p,plusaug30,pluscut16,plusone62,t,u,x,y]
               ·linarith only[D,S,a0,b7,c6,e7,f6,h7,plusaug30,plusone62,t]
               ·linarith only[C,a0,c1,c6,e7,plusone62,y]
               ·linarith only[a0,c1,c6,e7,f6,plusaug30,plusone62,t]
               ·linarith only[C,p9,plusaug26,plusone62]
               ·linarith only[a0,c6,e7,h7,plusaug30,plusone62,y]
              ·linarith only[a0,c1,c6,e7,f6,t]
             ·rcases f6 with f6|f6|f6
              ·linarith only[C,D,S,U,b2,b4,b7,bad62,c0,c1,f6,g0,j,p,plusaug30,pluscut16,t,x,y]
              ·linarith only[C,D,S,a0,b7,c6,e7,f6,t,y]
              ·linarith only[a0,c1,c6,e7,f6,t]
          ·rcases b2 with b2|b2
           ·linarith only[I,J,b2,b4,bad62,e7,e8,f7,g0,h,h7,j,plusaug29,plusaug30,plusred,r,u]
           ·linarith only[I,U,b2,b4,bad62,e7,f7,g0,h7,j,p,plusaug29,plusaug30,r,u,x]
         ·rcases rowX63 with rowX63|rowX63
          ·rcases pluscut26 with pluscut26|pluscut26
           ·linarith only[N,U,rowX63,a0,c6,e8,f3,h6,h7,n4,plusaug30,pluscut26,plusred,r,t]
           ·rcases f6 with f6|f6|f6
            ·linarith only[J,L,rowX63,a0,a5,b4,bad62,c0,d6,e8,f6,g0,h7,j,plusaug30,pluscut26,t,u]
            ·linarith only[U,rowX63,a0,c6,d6,e8,f6,h6,h7,n4,plusaug30,plusred,t]
            ·rcases S with S|S
             ·linarith only[S,U,rowX63,a0,a5,b1,b4,bad62,c0,c6,f6,g0,h7,n4,p,plusaug29,pluscut26,t,x,y]
             ·linarith only[D,L,S,rowX63,a0,b1,bad62,c0,d6,f6,h6,n4,p,plusaug29,plusaug30,pluscut26,t,x]
          ·rcases pluscut26 with pluscut26|pluscut26
           ·rcases S with S|S
            ·linarith only[C,D,N,S,U,rowX63,a0,b1,c6,n4,plusaug26,pluscut26,plusred,t,y]
            ·linarith only[D,N,S,U,rowX63,a0,b1,c6,h7,n4,plusaug30,pluscut26,plusred,y]
           ·rcases plusaug123 with plusaug123|plusaug123
            ·rcases S with S|S
             ·linarith only[C,D,S,U,rowX63,a0,b1,c0,c6,d6,n4,plusaug30,pluscut26,t,x]
             ·rcases f6 with f6|f6|f6
              ·rcases b2 with b2|b2
               ·linarith only[U,b2,e8,f,plusred]
               ·linarith only[D,L,S,rowX63,a0,b1,b2,bad62,c0,d6,f6,h7,p,plusaug123,plusaug30,pluscut26,t,u,x]
              ·linarith only[D,S,U,a0,b1,b3,c6,f6,h7,n4,y]
              ·linarith only[D,S,rowX63,a0,b1,c0,c6,d6,f6,n4,plusaug30,pluscut26,t]
            ·rcases S with S|S
             ·linarith only[C,D,S,rowX63,a0,b1,c6,d6,n4,plusaug123,plusred,t,y]
             ·linarith only[D,S,rowX63,a0,b1,c6,d6,n4,plusaug123,plusaug30,plusred,t,u,y]
        ·rcases S with S|S
         ·rcases b2 with b2|b2
          ·linarith only[I,b2,b4,bad62,e8,f,f7,g0,h7,j,n4,p,plusaug29,plusaug30,plusred,r,u]
          ·linarith only[C,I,L,S,b1,b2,b4,bad62,f7,g0,h7,j,n4,p,plusaug29,plusaug30,r,x]
         ·rcases rowX63 with rowX63|rowX63
          ·linarith only[I,L,rowX63,bad62,f7,h7,j,n4,plusaug29,plusaug30,plusred,r,score62,u]
          ·rcases b2 with b2|b2
           ·linarith only[I,b2,b4,bad62,e8,f,f7,g0,h7,j,n4,p,plusaug29,plusaug30,plusred,r,u]
           ·linarith only[D,I,L,S,rowX63,b1,b2,bad62,e0,f7,h7,j,n4,p,plusaug29,plusaug30,plusred,u]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases pluscut16 with pluscut16|pluscut16
       ·rcases plusaug195 with plusaug195|plusaug195
        ·rcases U with U|U
         ·rcases e7 with e7|e7
          ·linarith only[C,J,U,a0,b4,bad62,c1,e7,g0,g3,h,plusred,t]
          ·linarith only[I,J,U,b4,bad62,e7,g0,g3,h,h7,j,plusaug30,plusred,r,u,w]
         ·rcases p with p|p
          ·rcases Q with Q|Q
           ·linarith only[I,Q,U,b4,bad62,g0,j,p,plusaug30,r,t,u,w,y]
           ·linarith only[A,J,L,Q,a0,a8,b4,bad62,f,g0,h7,p,p8,plusaug195,plusaug30,plushirestG,r,u,w,y]
          ·rcases b2 with b2|b2
           ·rcases Q with Q|Q
            ·linarith only[I,Q,U,b2,b4,bad62,f,g0,j,p,plusaug30,r,t,u,w,y]
            ·linarith only[A,L,Q,a0,a8,b2,b4,b6,bad62,c6,f,g0,h7,p,p8,plusaug195,plusaug30,plushirestG,r,u]
           ·rcases Q with Q|Q
            ·linarith only[I,L,Q,b2,b4,bad62,f,g0,j,p,plusaug195,plusaug30,plushirestG,r,t,u,w,y]
            ·linarith only[A,J,L,N,Q,b2,b6,bad62,f,j,plusaug195,plusaug30,pluscut16,plushirestG,r,score62,u,y]
        ·linarith only[C,J,N,b4,bad62,c1,g0,g3,h,j,plusaug195,plusaug30,pluscut16,pluslorestG,plusred,r,t,w,y]
       ·rcases S with S|S
        ·rcases e7 with e7|e7
         ·linarith only[C,J,S,a0,b1,b4,bad62,c0,e7,e8,g0,g3,h,plusaug30,pluscut16,plusred,t,u,y]
         ·rcases U with U|U
          ·linarith only[I,J,U,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,plusred,r,u,w]
          ·linarith only[C,S,U,a0,b1,b4,bad62,c0,e8,g0,h,h7,j,plusaug30,pluscut16,plusred,r,t,w,y]
        ·rcases U with U|U
         ·rcases e7 with e7|e7
          ·linarith only[C,J,U,a0,b4,bad62,c1,e7,g0,g3,h,plusred,t]
          ·linarith only[I,J,U,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,plusred,r,u,w]
         ·rcases p with p|p
          ·linarith only[J,U,a0,b4,bad62,c0,e8,g0,h7,p,plusaug30,pluscut16,r,t,u,w,y]
          ·rcases b2 with b2|b2
           ·linarith only[U,b2,b4,bad62,c0,d6,e8,f,g0,j,p,plusaug30,pluscut16,t,u,w]
           ·rcases n4 with n4|n4
            ·rcases plusaug195 with plusaug195|plusaug195
             ·rcases Q with Q|Q
              ·linarith only[L,Q,a0,b2,bad62,c0,d6,f,j,n4,p,plusaug195,plusaug30,pluscut16,plushirestG,t,u,y]
              ·linarith only[A,J,L,Q,a5,a8,bad62,c0,f,j,plusaug195,plusaug30,pluscut16,plushirestG,r,u,y]
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[J,U,rowX63,a0,a5,b4,bad62,d6,e8,g0,h,n4,plusaug195,plusaug30,pluslorestG,plusred,t,w]
              ·linarith only[D,J,S,U,rowX63,a0,b1,b3,b4,bad62,d6,e8,g0,h,n4,plusaug195,pluslorestG,plusred,t,u,y]
            ·rcases plusaug123 with plusaug123|plusaug123
             ·linarith only[I,L,bad62,f7,h,h7,j,n4,p,plusaug123,plusaug30,plusred,r,u,w]
             ·linarith only[I,L,bad62,e0,f7,h,j,n4,p,plusaug123,plusaug30,plusred,r,u,w]
      ·rcases U with U|U
       ·linarith only[J,U,b4,bad62,g0,g3,h,j,plusaug30,plusred,t]
       ·rcases plusaug195 with plusaug195|plusaug195
        ·rcases pluscut1 with pluscut1|pluscut1
         ·rcases n4 with n4|n4
          ·rcases f6 with f6|f6|f6
           ·rcases p with p|p
            ·linarith only[J,b4,bad62,f6,g0,g3,j,p,plusaug30,plusred,r,u,y]
            ·rcases b2 with b2|b2
             ·rcases Q with Q|Q
              ·linarith only[I,Q,U,b2,b4,bad62,f,f6,g0,j,p,plusaug30,r,t,u,y]
              ·linarith only[A,N,Q,U,a0,b2,b4,b6,bad62,c6,f,f6,g0,h7,p,p8,plusaug26,pluscut1,r,y]
             ·rcases Q with Q|Q
              ·linarith only[I,L,N,Q,b2,bad62,f6,g3,j,n4,p,plusaug26,pluscut1,plusred,r,u,y]
              ·linarith only[A,N,Q,b2,p8,plusaug26,pluscut1]
           ·rcases S with S|S
            ·linarith only[S,U,a0,b1,c6,f6,h7,n4,plusaug30,t,y]
            ·linarith only[D,S,U,a0,b1,b3,c6,f6,h7,n4,y]
           ·rcases S with S|S
            ·linarith only[S,U,a0,b1,b4,bad62,c6,f6,g0,g3,h,n4,plusaug26,plusaug29,plusred,r,t,y]
            ·rcases p with p|p
             ·linarith only[D,J,S,b1,b4,bad62,f6,g0,g3,j,p,plusaug29,plusaug30,plusred,r,y]
             ·rcases b2 with b2|b2
              ·rcases Q with Q|Q
               ·linarith only[D,I,Q,S,U,b1,b2,b4,bad62,f,f6,g0,j,p,plusaug29,plusaug30,r,t,y]
               ·linarith only[A,N,Q,U,a0,b2,b4,b6,bad62,c6,f,g0,h7,p,p8,plusaug26,plusaug29,pluscut1,r,y]
              ·rcases Q with Q|Q
               ·linarith only[D,I,L,N,Q,S,b1,b2,bad62,f6,g3,j,n4,p,plusaug26,plusaug29,pluscut1,plusred,r,y]
               ·linarith only[A,N,Q,b2,p8,plusaug26,pluscut1]
          ·rcases p with p|p
           ·linarith only[I,L,bad62,e0,f7,h7,j,n4,p,plusaug29,plusaug30,r,u]
           ·linarith only[I,L,bad62,e0,f7,h,h7,j,n4,p,plusaug29,plusaug30,plusred,r,u]
         ·rcases S with S|S
          ·linarith only[C,S,U,a0,b1,b4,bad62,g0,g3,h,h7,j,plusaug29,plusaug30,plusred,r,t,y]
          ·rcases p with p|p
           ·rcases f6 with f6|f6|f6
            ·linarith only[J,U,a0,b4,bad62,c0,e8,f6,g0,h7,p,plusaug30,pluscut1,r,t,u,y]
            ·linarith only[S,U,a0,b1,b3,b4,bad62,c6,e0,f6,g0,h7,p,plusaug29,plusaug30,r,y]
            ·linarith only[D,J,S,U,b1,b4,bad62,c0,e8,f6,g0,j,p,plusaug29,plusaug30,pluscut1,r,t,y]
           ·rcases n4 with n4|n4
            ·rcases plusaug123 with plusaug123|plusaug123
             ·rcases b2 with b2|b2
              ·rcases f6 with f6|f6|f6
               ·linarith only[L,b2,bad62,c0,d6,f,f6,j,p,plusaug195,plusaug30,pluscut1,plushirestG,t,u]
               ·linarith only[D,S,U,a0,b1,b3,c6,f6,h7,n4,y]
               ·linarith only[D,L,S,b1,b2,bad62,c0,d6,f,f6,j,p,plusaug195,plusaug29,plusaug30,pluscut1,plushirestG,t]
              ·rcases f6 with f6|f6|f6
               ·linarith only[L,b2,bad62,c0,d6,f,f6,j,p,plusaug123,plusaug195,plusaug30,pluscut1,plushirestG,t,u]
               ·linarith only[D,S,U,a0,b1,b3,c6,f6,h7,n4,y]
               ·linarith only[D,L,S,b1,b2,bad62,c0,d6,f,f6,j,p,plusaug123,plusaug195,plusaug29,plusaug30,pluscut1,plushirestG,t]
             ·rcases Q with Q|Q
              ·linarith only[Q,a0,c6,n4,plusaug123,plusaug26,t,u,y]
              ·rcases f6 with f6|f6|f6
               ·linarith only[A,J,L,Q,b6,bad62,f,f6,j,plusaug195,plusaug30,plushirestG,r,score62,t,u,y]
               ·linarith only[D,S,a0,b1,b3,c6,f6,h7,n4,plusaug123,y]
               ·rcases e7 with e7|e7
                ·linarith only[a0,c1,c6,e7,f6,t]
                ·linarith only[A,D,I,L,Q,S,b1,bad62,e0,e7,f6,h,j,p,p8,plusaug123,plusaug195,plusaug29,plusaug30,plushirestG,plusred,r]
            ·linarith only[I,L,bad62,e0,f7,h,h7,j,n4,p,plusaug29,plusaug30,plusred,r,u]
        ·linarith only[J,b4,bad62,e8,g0,h,j,plusaug195,plusaug30,pluslorestG,plusred,t]
    ·rcases plusred with plusred|plusred
     ·rcases p with p|p
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut16 with pluscut16|pluscut16
        ·linarith only[C,N,a0,b4,bad62,c1,g0,h7,p,p9,plusaug30,pluscut16,plusred,r,t,w,y]
        ·linarith only[J,a0,b4,bad62,c0,e8,g0,h7,p,plusaug30,pluscut16,t,u,w,x,y]
       ·linarith only[C,J,a0,b4,bad62,c1,e8,g0,h7,p,p9,plusaug29,plusaug30,plusred,r,t,y]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut16 with pluscut16|pluscut16
        ·rcases b2 with b2|b2
         ·linarith only[C,N,a0,b2,b4,bad62,c1,g0,g3,h7,p,p9,plusaug30,pluscut16,plusred,r,t,w,y]
         ·linarith only[C,N,a0,b2,b4,bad62,c1,g0,h7,p,p9,plusaug30,pluscut16,plusred,r,t,w,y]
        ·rcases S with S|S
         ·rcases rowX63 with rowX63|rowX63
          ·linarith only[C,J,S,rowX63,a0,a5,a8,b1,b4,bad62,e8,g0,h7,plusaug30,plusred,t,u,w,y]
          ·rcases U with U|U
           ·rcases e7 with e7|e7
            ·rcases b2 with b2|b2
             ·linarith only[C,J,S,a0,b2,b3,b4,b7,bad62,c0,c1,e7,e8,g0,h,plusaug30,pluscut16,plusred,t,u,y]
             ·linarith only[C,D,U,rowX63,a0,b2,b3,b4,bad62,c0,c1,e7,g0,p,plusaug30,pluscut16,t,u,y]
            ·rcases b2 with b2|b2
             ·linarith only[I,U,b2,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,u,w]
             ·linarith only[I,U,b2,b4,bad62,c0,e7,g0,h7,j,p,plusaug30,pluscut16,u,w,x,y]
           ·rcases b2 with b2|b2
            ·linarith only[U,b2,e8,f,plusred]
            ·linarith only[C,S,U,a0,b1,b2,b4,bad62,c6,g0,h7,p,plusaug30,r,t,w,x,y]
         ·rcases n4 with n4|n4
          ·rcases U with U|U
           ·rcases e7 with e7|e7
            ·rcases Q with Q|Q
             ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
             ·linarith only[A,J,Q,U,a0,a5,a8,b4,bad62,c0,c6,e7,e8,g0,plusaug30,pluscut16,t,u]
            ·rcases b2 with b2|b2
             ·linarith only[I,U,b2,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,u,w]
             ·linarith only[I,U,b2,b4,bad62,c0,e7,g0,h7,j,p,plusaug30,pluscut16,u,w,x,y]
           ·rcases rowX63 with rowX63|rowX63
            ·rcases pluscut26 with pluscut26|pluscut26
             ·linarith only[J,N,S,U,rowX63,a5,b1,b3,b4,bad62,c6,e8,f3,g0,plusaug30,pluscut26,plusred,r,w,y]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·linarith only[J,L,rowX63,a0,a5,bad62,c0,c6,d6,e8,n4,plusaug30,pluscut26,plusparA2,t,w,x]
              ·linarith only[J,L,rowX63,a0,a5,b4,bad62,d6,e8,g0,n4,plusaug30,plusparA2,plusred,t,u,w]
              ·linarith only[J,L,rowX63,a0,a5,b4,bad62,c0,d6,e8,g0,n4,plusaug30,pluscut26,plusparA2,score62,u,w]
            ·rcases pluscut26 with pluscut26|pluscut26
             ·linarith only[D,N,S,U,rowX63,a0,b1,c6,h7,n4,pluscut26,plusred,r,u,y]
             ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
              ·rcases plusaug123 with plusaug123|plusaug123
               ·linarith only[a0,c0,c6,d6,n4,plusaug123,pluscut26,plusparA2,t,u,w,x]
               ·linarith only[D,S,rowX63,a0,b1,b3,c6,d6,n4,plusaug123,plusred,t,u,y]
              ·rcases b2 with b2|b2
               ·linarith only[U,b2,e8,f,plusred]
               ·linarith only[D,L,S,rowX63,a0,b1,b2,b3,b4,bad62,d6,g0,n4,p,plusaug30,plusparA2,plusred,t,u]
              ·linarith only[D,S,rowX63,a0,b1,b3,c0,c6,d6,n4,pluscut26,plusparA2,u]
          ·rcases pluscut26 with pluscut26|pluscut26
           ·rcases b2 with b2|b2
            ·linarith only[I,b2,b4,bad62,e8,f,f7,g0,h7,j,n4,p,plusaug30,plusred,r,u,w]
            ·linarith only[I,L,N,b2,bad62,e0,f7,h7,j,n4,p,plusaug30,pluscut26,plusred,r,w]
           ·rcases plusaug123 with plusaug123|plusaug123
            ·rcases b2 with b2|b2
             ·linarith only[I,b2,b4,bad62,c0,d6,e8,f,g0,h7,j,n4,p,plusaug30,pluscut26,u,w,x]
             ·linarith only[I,L,b2,bad62,c0,d6,h7,j,n4,p,plusaug123,plusaug30,pluscut26,u,w,x]
            ·rcases b2 with b2|b2
             ·linarith only[b2,e8,f,plusaug123,plusred]
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[J,L,rowX63,a0,a5,bad62,d6,e8,h7,plusaug123,plusaug30,plusred,t,u,w,y]
              ·linarith only[D,L,S,rowX63,b1,b2,bad62,j,p,plusaug123,plusaug30,plusred,r,t,u,w,y]
       ·rcases n4 with n4|n4
        ·rcases U with U|U
         ·rcases e7 with e7|e7
          ·rcases b2 with b2|b2
           ·rcases S with S|S
            ·linarith only[C,D,J,S,a0,b2,b4,b7,bad62,c1,e8,g0,h,h7,j,plusaug29,plusaug30,plusred,r,t]
            ·linarith only[C,D,J,S,b2,b4,b7,bad62,c1,e8,g0,h,j,plusaug29,plusaug30,plusred,r,t,y]
           ·rcases pluscut16 with pluscut16|pluscut16
            ·linarith only[C,N,a0,b2,b4,bad62,c1,g0,h7,p,p9,plusaug29,plusaug30,pluscut16,plusred,r,t,y]
            ·rcases S with S|S
             ·rcases f6 with f6|f6|f6
              ·linarith only[C,U,b2,b4,bad62,c0,c1,f6,g0,j,p,plusaug30,pluscut16,t,u,x,y]
              ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
               ·linarith only[plusaug29,plusone62]
               ·linarith only[U,a0,b2,b4,bad62,c0,c1,e7,f6,g0,p,plusaug30,pluscut16,plusone62,t,u,x,y]
               ·linarith only[D,S,a0,b7,c6,e7,f6,h7,plusaug30,plusone62,t]
               ·linarith only[C,a0,c1,c6,e7,plusone62,y]
               ·linarith only[a0,c1,c6,e7,f6,plusaug30,plusone62,t]
               ·linarith only[C,p9,plusaug26,plusone62]
               ·linarith only[a0,c6,e7,h7,plusaug30,plusone62,y]
              ·linarith only[a0,c1,c6,e7,f6,t]
             ·rcases f6 with f6|f6|f6
              ·linarith only[C,D,S,U,b2,b4,b7,bad62,c0,c1,f6,g0,j,p,plusaug30,pluscut16,t,x,y]
              ·linarith only[C,D,S,a0,b7,c6,e7,f6,t,y]
              ·linarith only[a0,c1,c6,e7,f6,t]
          ·rcases b2 with b2|b2
           ·linarith only[I,J,b2,b4,bad62,e7,e8,f7,g0,h,h7,j,plusaug29,plusaug30,plusred,r,u]
           ·linarith only[I,U,b2,b4,bad62,e7,f7,g0,h7,j,p,plusaug29,plusaug30,r,u,x]
         ·rcases rowX63 with rowX63|rowX63
          ·rcases pluscut26 with pluscut26|pluscut26
           ·linarith only[N,U,rowX63,a0,c6,e8,f3,h6,h7,n4,plusaug30,pluscut26,plusred,r,t]
           ·rcases f6 with f6|f6|f6
            ·linarith only[J,L,rowX63,a0,a5,b4,bad62,c0,d6,e8,f6,g0,h7,j,plusaug30,pluscut26,t,u]
            ·linarith only[U,rowX63,a0,c6,d6,e8,f6,h6,h7,n4,plusaug30,plusred,t]
            ·rcases S with S|S
             ·linarith only[S,U,rowX63,a0,a5,b1,b4,bad62,c0,c6,f6,g0,h7,n4,p,plusaug29,pluscut26,t,x,y]
             ·linarith only[D,L,S,rowX63,a0,b1,bad62,c0,d6,f6,h6,n4,p,plusaug29,plusaug30,pluscut26,t,x]
          ·rcases pluscut26 with pluscut26|pluscut26
           ·rcases S with S|S
            ·linarith only[C,D,N,S,U,rowX63,a0,b1,c6,n4,plusaug26,pluscut26,plusred,t,y]
            ·linarith only[D,N,S,U,rowX63,a0,b1,c6,h7,n4,plusaug30,pluscut26,plusred,y]
           ·rcases plusaug123 with plusaug123|plusaug123
            ·rcases S with S|S
             ·linarith only[C,D,S,U,rowX63,a0,b1,c0,c6,d6,n4,plusaug30,pluscut26,t,x]
             ·rcases f6 with f6|f6|f6
              ·rcases b2 with b2|b2
               ·linarith only[U,b2,e8,f,plusred]
               ·linarith only[D,L,S,rowX63,a0,b1,b2,bad62,c0,d6,f6,h7,p,plusaug123,plusaug30,pluscut26,t,u,x]
              ·linarith only[D,S,U,a0,b1,b3,c6,f6,h7,n4,y]
              ·linarith only[D,S,rowX63,a0,b1,c0,c6,d6,f6,n4,plusaug30,pluscut26,t]
            ·rcases S with S|S
             ·linarith only[C,D,S,rowX63,a0,b1,c6,d6,n4,plusaug123,plusred,t,y]
             ·linarith only[D,S,rowX63,a0,b1,c6,d6,n4,plusaug123,plusaug30,plusred,t,u,y]
        ·rcases S with S|S
         ·rcases b2 with b2|b2
          ·linarith only[I,b2,b4,bad62,e8,f,f7,g0,h7,j,n4,p,plusaug29,plusaug30,plusred,r,u]
          ·linarith only[C,I,L,S,b1,b2,b4,bad62,f7,g0,h7,j,n4,p,plusaug29,plusaug30,r,x]
         ·rcases rowX63 with rowX63|rowX63
          ·linarith only[I,L,rowX63,bad62,f7,h7,j,n4,plusaug29,plusaug30,plusred,r,score62,u]
          ·rcases b2 with b2|b2
           ·linarith only[I,b2,b4,bad62,e8,f,f7,g0,h7,j,n4,p,plusaug29,plusaug30,plusred,r,u]
           ·linarith only[D,I,L,S,rowX63,b1,b2,bad62,e0,f7,h7,j,n4,p,plusaug29,plusaug30,plusred,u]
     ·rcases pluscut16 with pluscut16|pluscut16
      ·rcases U with U|U
       ·linarith only[C,J,N,U,b4,bad62,c1,e8,g0,g3,h,j,plusaug29,pluscut16,plusred,r,y]
       ·rcases plusaug195 with plusaug195|plusaug195
        ·rcases S with S|S
         ·rcases p with p|p
          ·linarith only[C,S,U,a0,b1,b4,bad62,c6,g0,h7,p,plusaug29,r,t,w,y]
          ·linarith only[C,S,U,a0,b1,b4,bad62,g0,h,h7,j,p,plusaug29,plusred,r,t,w,y]
         ·rcases n4 with n4|n4
          ·rcases f6 with f6|f6|f6
           ·rcases p with p|p
            ·linarith only[J,U,a0,b4,bad62,e8,f6,g0,g3,n4,p,plusred,r,t,u,w,y]
            ·rcases b2 with b2|b2
             ·rcases Q with Q|Q
              ·linarith only[I,Q,U,b2,b4,bad62,f,f6,g0,j,n4,p,r,t,u,y]
              ·linarith only[A,Q,a0,a8,b2,b4,b6,bad62,c6,e8,f,f6,g0,h7,p,p8,plusaug195,plushirestG,r,u]
             ·rcases Q with Q|Q
              ·linarith only[I,L,Q,b2,b4,bad62,f,f6,g0,j,n4,p,plusaug195,plushirestG,r,t,u,y]
              ·linarith only[A,J,L,N,Q,b2,b6,bad62,f,f6,j,plusaug195,pluscut16,plushirestG,r,score62,u,y]
           ·linarith only[D,S,U,a0,b1,b3,c6,f6,h7,n4,y]
           ·rcases p with p|p
            ·linarith only[J,L,S,U,a0,b1,b3,bad62,e8,f6,g3,n4,p,plusaug29,plusred,r,t,w,y]
            ·rcases b2 with b2|b2
             ·rcases Q with Q|Q
              ·linarith only[D,I,Q,S,U,b1,b2,b4,bad62,f,f6,g0,j,n4,p,plusaug29,r,t,y]
              ·linarith only[A,N,Q,U,a0,a8,b2,b6,c6,f,h7,n4,plusaug195,pluscut16,plushirestG,r]
             ·rcases Q with Q|Q
              ·linarith only[D,I,Q,S,U,b1,b2,b4,bad62,f,f6,g0,j,n4,p,plusaug195,plusaug29,plushirestG,r,t,y]
              ·linarith only[A,D,L,N,Q,S,b1,b2,b6,bad62,f,f6,h,j,p8,plusaug195,plusaug29,pluscut16,plushirestG,r,y]
          ·rcases plusaug30 with plusaug30|plusaug30
           ·rcases p with p|p
            ·linarith only[I,L,bad62,e0,f7,h7,j,n4,p,plusaug30,r,u,w]
            ·rcases b2 with b2|b2
             ·linarith only[I,L,b2,bad62,f,f7,h7,j,n4,p,plusaug30,r,u,w]
             ·linarith only[I,L,b2,bad62,e0,f,f7,h7,j,n4,p,plusaug195,plusaug30,plushirestG,r,u,w]
           ·rcases p with p|p
            ·linarith only[I,L,bad62,e0,f7,h7,j,n4,p,plusaug29,plusaug30,r,u]
            ·linarith only[I,L,bad62,e0,f7,h,h7,j,n4,p,plusaug29,plusaug30,plusred,r,u]
        ·linarith only[C,N,U,b4,bad62,c1,e0,e8,g0,h,j,plusaug195,plusaug26,plusaug29,pluscut16,pluslorestG,plusred,r,y]
      ·rcases S with S|S
       ·rcases n4 with n4|n4
        ·rcases U with U|U
         ·rcases plusaug30 with plusaug30|plusaug30
          ·rcases e7 with e7|e7
           ·linarith only[C,J,U,a0,b4,bad62,c1,e7,e8,g0,g3,h,plusred,t]
           ·linarith only[I,J,U,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,plusred,r,u,w]
          ·linarith only[J,U,b4,bad62,e8,g0,g3,h,j,plusaug30,plusred,t]
         ·linarith only[C,S,U,a0,b1,b4,bad62,c0,c6,e8,g0,h,n4,plusaug26,plusaug29,pluscut16,plusred,r,t,y]
        ·linarith only[C,I,L,S,b1,b4,bad62,c0,e8,g0,h,h7,j,n4,plusaug29,pluscut16,plusred,r,w,y]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases plusaug195 with plusaug195|plusaug195
         ·rcases p with p|p
          ·linarith only[J,L,a0,bad62,c0,d6,e8,f,h7,p,plusaug195,plusaug30,pluscut16,plushirestG,t,u,w,y]
          ·rcases Q with Q|Q
           ·linarith only[I,L,Q,bad62,c0,d6,f,h,j,p,plusaug195,plusaug30,pluscut16,plushirestG,t,u,w,y]
           ·linarith only[A,J,L,Q,a5,a8,bad62,c0,f,j,plusaug195,plusaug30,pluscut16,plushirestG,r,u,y]
         ·rcases e7 with e7|e7
          ·linarith only[C,J,a0,b4,bad62,c1,e7,e8,g0,h,plusaug195,pluslorestG,plusred,t]
          ·rcases U with U|U
           ·linarith only[I,J,U,b4,bad62,c0,e7,e8,g0,h,h7,j,plusaug30,pluscut16,plusred,r,u,w]
           ·rcases rowX63 with rowX63|rowX63
            ·linarith only[J,rowX63,a0,a5,b4,bad62,d6,e8,g0,h,h7,plusaug195,plusaug30,pluslorestG,plusred,t,u,w]
            ·rcases n4 with n4|n4
             ·linarith only[D,J,S,U,rowX63,a0,b1,b3,b4,bad62,d6,e8,g0,h,n4,plusaug195,pluslorestG,plusred,t,u,y]
             ·linarith only[I,J,L,b4,bad62,e8,g0,h,h7,j,n4,plusaug195,plusaug30,pluslorestG,plusred,r,u,w]
        ·rcases plusaug195 with plusaug195|plusaug195
         ·rcases f6 with f6|f6|f6
          ·linarith only[L,bad62,c0,d6,e8,f,f6,h,j,plusaug195,plusaug30,pluscut16,plushirestG,t,u]
          ·linarith only[S,a0,b1,b3,b4,bad62,c0,c6,d6,e8,f,f6,g0,g3,h,h7,plusaug195,plusaug29,plusaug30,pluscut16,plushirestG,y]
          ·linarith only[D,L,S,b1,bad62,c0,d6,e8,f,f6,h,j,plusaug195,plusaug29,plusaug30,pluscut16,plushirestG,t]
         ·linarith only[J,b4,bad62,e8,g0,h,j,plusaug195,plusaug30,pluslorestG,plusred,t]
  ·rcases plusaug195 with plusaug195|plusaug195
   ·rcases Q with Q|Q
    ·rcases p with p|p
     ·rcases b2 with b2|b2
      ·rcases n4 with n4|n4
       ·rcases g3 with g3|g3
        ·rcases pluscut1 with pluscut1|pluscut1
         ·rcases f6 with f6|f6|f6
          ·rcases U with U|U
           ·rcases plusred with plusred|plusred
            ·linarith only[f,plusaug195,plushirestG,plusred]
            ·rcases e7 with e7|e7
             ·linarith only[C,J,Q,a0,c6,e7,g3,p,p9,plusred,t,y]
             ·linarith only[C,I,J,U,b4,bad62,e7,f6,g0,g3,h,j,p9,plusred,r,u,w]
           ·linarith only[I,L,Q,U,bad62,f6,j,n4,p,r,t,u,y]
          ·rcases S with S|S
           ·rcases U with U|U
            ·rcases plusred with plusred|plusred
             ·linarith only[f,plusaug195,plushirestG,plusred]
             ·rcases h7 with h7|h7
              ·linarith only[A,J,N,Q,U,a0,a8,b2,b4,b6,bad62,g0,h,h7,plusaug195,plusaug29,pluscut1,plushirestG,r]
              ·linarith only[J,U,a0,b4,bad62,g0,g3,h,h7,p,plusaug29,plusred,r,t,w,y]
            ·linarith only[S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
           ·rcases plusred with plusred|plusred
            ·linarith only[f,plusaug195,plushirestG,plusred]
            ·rcases U with U|U
             ·rcases h7 with h7|h7
              ·linarith only[A,J,N,Q,U,a0,a8,b2,b4,b6,bad62,g0,h,h7,plusaug195,plusaug29,pluscut1,plushirestG,r]
              ·linarith only[J,U,a0,b4,bad62,g0,g3,h,h7,p,plusaug29,plusred,r,t,w,y]
             ·linarith only[D,S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
          ·rcases S with S|S
           ·rcases plusaug30 with plusaug30|plusaug30
            ·linarith only[I,Q,S,b1,b4,bad62,f6,g0,j,p,p9,plusaug30,r,t,w,y]
            ·linarith only[I,Q,S,b1,b4,bad62,f6,g0,j,p,p9,plusaug29,plusaug30,r,t,y]
           ·rcases plusaug30 with plusaug30|plusaug30
            ·linarith only[D,I,Q,S,b1,b4,b7,bad62,f6,g0,j,p,plusaug30,r,t,w,y]
            ·linarith only[D,I,Q,S,b1,b4,b7,bad62,f6,g0,j,p,plusaug29,plusaug30,r,t,y]
         ·rcases plusaug30 with plusaug30|plusaug30
          ·linarith only[Q,a0,b4,bad62,c0,f,g0,j,n4,p,plusaug195,plusaug30,pluscut1,plushirestG,r,t,u,y]
          ·rcases U with U|U
           ·linarith only[C,J,U,b4,bad62,c0,d6,f,g0,g3,j,p,p9,plusaug195,plusaug29,plusaug30,pluscut1,plushirestG,t]
           ·rcases plusaug24 with plusaug24|plusaug24
            ·rcases S with S|S
             ·linarith only[C,S,U,a0,b1,b4,bad62,c6,g0,n4,p,plusaug24,plusaug26,plusaug29,t,y]
             ·rcases f6 with f6|f6|f6
              ·linarith only[I,Q,U,b4,bad62,f6,g0,j,p,plusaug24,plusaug30,t,u,y]
              ·linarith only[D,S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
              ·linarith only[D,I,Q,S,U,b1,b4,bad62,f6,g0,j,p,plusaug24,plusaug29,plusaug30,t,y]
            ·rcases h7 with h7|h7
             ·linarith only[A,J,L,Q,U,a0,b2,b6,bad62,c6,e8,f,h7,p,plusaug29,plusaug30,r,t]
             ·linarith only[J,U,a0,b4,bad62,c0,c6,e8,f,g0,g3,h7,p,plusaug24,plusaug29,plusaug30,pluscut1,y]
        ·rcases S with S|S
         ·linarith only[C,S,a0,b1,b4,bad62,c6,g0,g3,n4,p,plusaug195,plusaug26,plusaug29,plushirestG,r,t,y]
         ·rcases f6 with f6|f6|f6
          ·linarith only[I,Q,b4,bad62,f6,g0,g3,j,n4,p,plusaug195,plushirestG,r,t,u,y]
          ·linarith only[D,S,a0,b1,c6,f6,g3,n4,plusaug195,plusaug26,plushirestG,t,u,y]
          ·linarith only[D,Q,S,a0,b1,b4,bad62,f6,g0,g3,j,n4,p,plusaug195,plusaug29,plushirestG,r,t,y]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[I,L,b4,bad62,e0,g0,j,n4,p,plusaug30,r,u,w,y]
        ·linarith only[I,L,b4,bad62,e0,g0,j,n4,p,plusaug29,plusaug30,r,u,y]
      ·rcases n4 with n4|n4
       ·rcases g3 with g3|g3
        ·rcases S with S|S
         ·linarith only[C,S,a0,b1,b2,b4,bad62,c6,g0,g3,n4,p,plusaug195,plusaug26,plusaug29,plushirestG,r,t,y]
         ·rcases f6 with f6|f6|f6
          ·linarith only[I,Q,b2,b4,bad62,f6,g0,g3,j,n4,p,plusaug195,plushirestG,r,t,u,y]
          ·linarith only[D,S,a0,b1,b2,c6,f6,g3,n4,plusaug195,plusaug26,plushirestG,t,u,y]
          ·linarith only[D,Q,S,a0,b1,b2,b4,bad62,f6,g0,g3,j,n4,p,plusaug195,plusaug29,plushirestG,r,t,y]
        ·rcases S with S|S
         ·linarith only[C,S,a0,b1,b4,bad62,c6,g0,g3,n4,p,plusaug195,plusaug26,plusaug29,plushirestG,r,t,y]
         ·rcases f6 with f6|f6|f6
          ·linarith only[I,Q,b4,bad62,f6,g0,g3,j,n4,p,plusaug195,plushirestG,r,t,u,y]
          ·linarith only[D,S,a0,b1,c6,f6,g3,n4,plusaug195,plusaug26,plushirestG,t,u,y]
          ·linarith only[D,Q,S,a0,b1,b4,bad62,f6,g0,g3,j,n4,p,plusaug195,plusaug29,plushirestG,r,t,y]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[I,L,b4,bad62,e0,g0,j,n4,p,plusaug30,r,u,w,y]
        ·linarith only[I,L,b4,bad62,e0,g0,j,n4,p,plusaug29,plusaug30,r,u,y]
     ·rcases plusred with plusred|plusred
      ·linarith only[f,plusaug195,plushirestG,plusred]
      ·rcases b2 with b2|b2
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases U with U|U
         ·rcases e7 with e7|e7
          ·linarith only[C,Q,U,a0,b4,bad62,c1,e7,g0,h,p,plusaug30,plusred,r,t,u,y]
          ·linarith only[C,I,U,b4,bad62,c1,e7,g0,h,j,p,plusaug30,plusred,r,u,w,y]
         ·linarith only[I,Q,U,b2,b4,bad62,f,g0,j,p,plusaug30,r,t,u,w,y]
        ·rcases n4 with n4|n4
         ·rcases pluscut1 with pluscut1|pluscut1
          ·rcases g3 with g3|g3
           ·rcases U with U|U
            ·linarith only[J,U,b4,bad62,g0,g3,h,j,plusaug30,plusred,t]
            ·rcases f6 with f6|f6|f6
             ·linarith only[I,Q,U,b2,b4,bad62,f,f6,g0,j,p,plusaug30,r,t,u,y]
             ·rcases S with S|S
              ·linarith only[S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
              ·linarith only[D,S,U,a0,b1,c6,f6,n4,plusaug26,t,u,y]
             ·rcases S with S|S
              ·linarith only[S,U,a0,b1,b2,b4,bad62,c6,f,f6,g0,n4,p,plusaug26,plusaug29,r,t,y]
              ·linarith only[D,I,Q,S,U,b1,b2,b4,bad62,f,f6,g0,j,p,plusaug29,plusaug30,r,t,y]
           ·linarith only[N,Q,g3,n4,plusaug26,pluscut1,plusred,r,t,u,y]
          ·rcases h7 with h7|h7
           ·linarith only[A,Q,a0,b2,b6,c6,f,h7,n4,plusaug195,plusaug30,plushirestG,r,t]
           ·rcases S with S|S
            ·linarith only[C,S,a0,b1,b2,b4,bad62,c0,c6,d6,f,g0,h7,p,plusaug195,plusaug29,plusaug30,pluscut1,plushirestG,t,u]
            ·rcases f6 with f6|f6|f6
             ·linarith only[I,Q,b2,b4,bad62,c0,f,f6,g0,j,p,plusaug195,plusaug30,pluscut1,plushirestG,r,t,u,y]
             ·linarith only[D,S,a0,b1,b2,b4,bad62,c0,c6,d6,f,f6,g0,h7,p,plusaug195,plusaug29,plusaug30,pluscut1,plushirestG,t,y]
             ·linarith only[D,I,Q,S,b1,b2,b4,bad62,c0,f,f6,g0,j,p,plusaug195,plusaug29,plusaug30,pluscut1,plushirestG,r,t,y]
         ·linarith only[I,L,b2,b4,bad62,e0,f,f7,g0,j,n4,p,plusaug29,plusaug30,r,u]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·linarith only[I,Q,b2,b4,bad62,e8,f,g0,j,p,plusaug195,plusaug30,plushirestG,r,t,u,w,y]
        ·rcases g3 with g3|g3
         ·rcases n4 with n4|n4
          ·rcases S with S|S
           ·linarith only[C,S,a0,b1,b2,b4,bad62,c6,f,g0,g3,n4,p,plusaug195,plusaug26,plusaug29,plushirestG,r,t,y]
           ·rcases f6 with f6|f6|f6
            ·linarith only[I,Q,b2,b4,bad62,e8,f,f6,g0,j,p,plusaug195,plusaug30,plushirestG,r,t,u,y]
            ·linarith only[D,S,a0,b1,b2,c6,f6,g3,n4,plusaug195,plusaug26,plushirestG,t,u,y]
            ·linarith only[D,I,Q,S,b1,b2,b4,bad62,e8,f,f6,g0,j,p,plusaug195,plusaug29,plusaug30,plushirestG,r,t,y]
          ·linarith only[I,L,b2,b4,bad62,e0,e8,f,f7,g0,j,n4,p,plusaug29,plusaug30,r,u]
         ·rcases n4 with n4|n4
          ·rcases S with S|S
           ·linarith only[C,S,a0,b1,b2,b4,bad62,c6,f,g0,g3,n4,p,plusaug195,plusaug26,plusaug29,plushirestG,r,t,y]
           ·rcases f6 with f6|f6|f6
            ·linarith only[I,Q,b2,b4,bad62,e8,f,f6,g0,j,p,plusaug195,plusaug30,plushirestG,r,t,u,y]
            ·linarith only[D,S,a0,b1,c6,f6,g3,n4,plusaug195,plusaug26,plushirestG,t,u,y]
            ·linarith only[D,I,Q,S,b1,b2,b4,bad62,e8,f,f6,g0,j,p,plusaug195,plusaug29,plusaug30,plushirestG,r,t,y]
          ·linarith only[I,L,b2,b4,bad62,e0,e8,f,f7,g0,j,n4,p,plusaug29,plusaug30,r,u]
    ·rcases U with U|U
     ·linarith only[A,C,J,Q,U,b4,b6,bad62,f,g0,h,j,p9,plusaug195,plusaug29,plushirestG,r,t,u,w]
     ·rcases b2 with b2|b2
      ·rcases h7 with h7|h7<;>linarith only[A,Q,U,a0,a5,b2,b4,b6,bad62,c6,e8,f,g0,h7,plusaug29,r,t,u,w]
      ·rcases h7 with h7|h7<;>linarith only[A,Q,U,a0,a5,b2,b4,b6,bad62,c6,e8,f,g0,h7,plusaug29,r,t,u,w]
   ·rcases p with p|p
    ·rcases e7 with e7|e7
     ·rcases pluscut16 with pluscut16|pluscut16
      ·rcases plusred with plusred|plusred
       ·linarith only[C,N,a0,b4,bad62,c1,e7,g0,p,p9,plusaug29,pluscut16,plusred,r,t,w,y]
       ·linarith only[C,N,a0,b4,bad62,c1,e7,g0,p,p9,plusaug195,plusaug29,pluscut16,pluslorestG,plusred,r,t,w,y]
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·linarith only[plusaug29,plusone62]
       ·linarith only[C,a0,b4,bad62,c0,c1,e7,e8,f,g0,p,pluscut16,plusone62,t,u,w,x,y]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[plusone62,plusparA2]
        ·rcases Q with Q|Q
         ·linarith only[Q,a0,b4,bad62,c0,e7,g0,p,plusaug26,plusaug29,pluscut16,plusparA2,t,u,x]
         ·linarith only[A,C,J,Q,a0,a8,b6,c0,c6,e7,p,p9,pluscut16,plusparA2,t,u,x]
        ·linarith only[C,a0,c1,c6,e7,plusparA2]
       ·linarith only[C,a0,c1,c6,e7,plusone62,y]
       ·rcases Q with Q|Q
        ·linarith only[Q,e7,plusone62,t]
        ·linarith only[A,J,Q,a0,a8,c0,c6,e7,f3,p,p9,pluscut16,plusone62,t,u,x]
       ·linarith only[C,p9,plusaug26,plusone62]
       ·linarith only[C,a0,c6,e7,p9,plusone62,t,w,y]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases pluscut16 with pluscut16|pluscut16
       ·rcases plusred with plusred|plusred
        ·linarith only[C,I,N,b4,bad62,c1,e7,g0,j,p,p9,plusaug30,pluscut16,plusred,r,w,y]
        ·linarith only[C,I,N,b4,bad62,c1,e7,g0,j,p,p9,plusaug195,plusaug30,pluscut16,pluslorestG,plusred,r,w,y]
       ·linarith only[C,I,b4,bad62,c0,e7,e8,f,g0,j,p,p9,plusaug195,plusaug30,pluscut16,pluslorestG,u,w]
      ·linarith only[C,I,b4,bad62,e7,e8,f7,g0,j,p,p9,plusaug195,plusaug29,plusaug30,pluslorestG,r,u]
    ·rcases pluscut16 with pluscut16|pluscut16
     ·rcases plusred with plusred|plusred
      ·rcases e7 with e7|e7
       ·linarith only[C,N,a0,b4,bad62,c1,e7,e8,g0,h,j,p,p9,plusaug29,pluscut16,plusred,r,t,y]
       ·linarith only[C,I,N,b4,bad62,c1,e7,e8,g0,h,j,p,p9,plusaug29,pluscut16,plusred,r,w,y]
      ·linarith only[C,N,b4,bad62,c1,g0,h,j,p,p9,plusaug195,plusaug29,pluscut16,pluslorestG,plusred,r,t,w,y]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases e7 with e7|e7
       ·linarith only[C,a0,b4,bad62,c0,c1,e7,e8,f,g0,h,p,plusaug195,plusaug30,pluscut16,pluslorestG,t,u,w,y]
       ·linarith only[C,I,b4,bad62,c0,e7,e8,f,g0,h,j,p,p9,plusaug195,plusaug30,pluscut16,pluslorestG,r,u,w]
      ·rcases e7 with e7|e7
       ·rcases Q with Q|Q
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·linarith only[plusaug29,plusone62]
         ·linarith only[C,Q,b4,bad62,c0,c1,e7,e8,f,g0,h,j,p,plusaug30,pluscut16,plusone62,t,u,y]
         ·rcases S with S|S<;>linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,plusone62,t]
         ·linarith only[C,a0,c1,c6,e7,plusone62,y]
         ·linarith only[Q,e7,plusone62,t]
         ·linarith only[C,p9,plusaug26,plusone62]
         ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
        ·linarith only[A,J,Q,a0,b4,b6,bad62,c0,c6,e7,e8,f,g0,h,pluscut16,t,u,x]
       ·linarith only[C,I,b4,bad62,c0,e7,e8,f7,g0,h,j,p,p9,plusaug195,plusaug29,plusaug30,pluscut16,pluslorestG,r,u]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65fourM (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four true (k+4*H) o l a g yy R T v fee):
 0≤4*k-1*s+2*a+2*d-1*o-2*(a%2)+14*i-4*b+1*R+1*H+2*v:=by
 have score62:=row62k r pr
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine tree65fourM (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restG:=((g-yy)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r47;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
