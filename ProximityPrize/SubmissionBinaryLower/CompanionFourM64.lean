import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64fourM {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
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
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (a8:0≤ -d+o-z+i)
 (u:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (b1:0≤ 1+4*T+π₀)
 (S:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (h6:0≤ -2*l+4*i+3*m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (m3:0≤ -xr+yr∨0≤ yr)
 (Q:0≤ -xr∨0≤ -yr)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (g3:0≤ l+o+2*yy+2*R∨0≤ 2*yy+2*R-2*T-2*g)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (a4:0≤ -1-d∨0≤ d)
 (d5:0≤ 2-d∨0≤ -3+d)
 (n4:0≤ -k+2*z+xr∨0≤ -4+k-2*z-xr)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (f5:0≤ -d∨0≤ -1+d)
 (k3:0≤ -4-yy+g-yr∨0≤ yy-g+yr)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug122:0≤ -(R-T)+(0)∨0≤ (R-T)-(4))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(2*yy-2*g+zz)∨0≤ (2*yy-2*g+zz)-(0))
 (pluscut5:0≤ (-4)-(4*g-2*zz)∨0≤ (4*g-2*zz)-(0))
 (plusintA:0≤ -a∨0≤ a-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusuu0:0≤ -uu∨0≤ uu-4):
 0≤2*k-2*s+2*a+1*d-2*z+8*i-8*b+2*R:=by
 by_contra! bad62
 rcases plusaug122 with plusaug122|plusaug122
 ·rcases k3 with k3|k3
  ·rcases n with n|n|n
   ·rcases h7 with h7|h7
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[A,C,a8,b6,bad62,c6,d3,f,h6,k3,n,plusaug30,r,w,y]
     ·linarith only[A,J,a0,b6,bad62,c6,f,f3,h7,k3,n,p9,plusaug14,plusaug29,plusaug30,r,y]
    ·linarith only[A,J,a0,b6,bad62,c6,e0,f,h7,k3,n,plusaug29,r,w,y]
   ·linarith only[A,C,J,a8,b6,bad62,f,k3,n,p9,plusaug29,r,t,w]
   ·linarith only[A,C,J,a8,b6,bad62,f,k3,n,p9,plusaug122,plusaug29,r,t,w,x]
  ·rcases e7 with e7|e7
   ·rcases S with S|S
    ·rcases Q with Q|Q
     ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
      ·linarith only[plusaug29,plusone62]
      ·linarith only[C,D,I,Q,S,b6,b7,bad62,d3,e7,p9,plusone62,r,t,y]
      ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,plusone62,t]
      ·linarith only[C,Q,e7,p9,plusaug26,plusone62,y]
      ·linarith only[Q,e7,plusone62,t]
      ·linarith only[C,p9,plusaug26,plusone62]
      ·linarith only[C,Q,a0,c6,e7,p9,plusone62,t,y]
     ·rcases a4 with a4|a4
      ·linarith only[A,C,Q,a0,a4,b6,c6,e7,f3,h6,plusaug26,r,y]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[A,J,Q,a0,a4,a8,bad62,c6,d3,e7,f3,h6,plusaug30,t]
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·linarith only[plusaug29,plusone62]
        ·linarith only[A,J,Q,a4,a8,bad62,c6,d3,f3,h6,plusaug30,plusone62,t,y]
        ·rcases n with n|n|n
         ·linarith only[A,C,J,Q,a0,a4,b6,c6,e7,n,p9,plusaug30,plusone62,t,x]
         ·linarith only[A,C,D,J,Q,S,a0,b7,c6,e7,f3,k3,n,plusaug30,plusone62,t]
         ·linarith only[A,C,D,J,Q,S,a0,b7,c6,e7,f3,n,plusaug122,plusaug30,plusone62,t]
        ·linarith only[A,C,Q,a0,c6,e7,f3,h6,plusone62,y]
        ·rcases n with n|n|n
         ·linarith only[A,J,Q,a0,a4,a8,c6,e7,f3,n,p9,plusaug30,plusone62,t]
         ·linarith only[A,C,D,J,Q,S,a0,b7,c6,e7,f3,k3,n,plusaug30,plusone62,t]
         ·linarith only[A,C,D,J,Q,S,a0,b7,c6,e7,f3,n,plusaug122,plusaug30,plusone62,t]
        ·linarith only[C,p9,plusaug26,plusone62]
        ·linarith only[C,a0,c6,e7,p9,plusaug30,plusone62,t,y]
    ·rcases Q with Q|Q
     ·linarith only[C,D,Q,S,a0,b7,c6,e7,plusaug26,t,y]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[A,J,Q,a0,a8,bad62,c6,d3,e7,f3,h6,plusaug30,r,t,y]
      ·rcases n with n|n|n
       ·linarith only[A,C,D,J,Q,S,a0,b6,b7,c6,e7,f3,n,plusaug30,r,t,y]
       ·linarith only[A,C,D,J,Q,S,a0,b7,c6,e7,f3,k3,n,plusaug30,t]
       ·linarith only[A,C,D,J,Q,S,a0,b7,c6,e7,f3,n,plusaug122,plusaug30,t]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[I,b6,bad62,d3,e0,e7,f7,j,plusaug30,r,w]
    ·rcases pluscut5 with pluscut5|pluscut5
     ·rcases g6 with g6|g6
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[D,plusaug2,plusaug30]
       ·rcases rowX63 with rowX63|rowX63
        ·rcases h7 with h7|h7
         ·rcases n with n|n|n
          ·linarith only[A,J,a0,bad62,c6,e0,e7,f3,g6,h7,n,p9,plusaug2,plusaug29,plusaug30]
          ·linarith only[A,I,J,rowX63,bad62,e4,e7,f,f7,h7,j,n,plusaug29,plusaug30,pluscut5,x]
          ·linarith only[A,I,J,b6,bad62,e7,f3,f7,h7,j,n,p9,plusaug122,plusaug2,plusaug29,plusaug30,x]
         ·rcases n with n|n|n
          ·linarith only[I,bad62,e0,e7,f3,f7,g6,h7,j,n,p9,plusaug2,plusaug29,plusaug30]
          ·linarith only[I,rowX63,bad62,e4,e7,f,f7,h7,j,n,plusaug29,plusaug30,pluscut5]
          ·linarith only[I,bad62,e7,f3,f7,h7,j,n,p9,plusaug122,plusaug2,plusaug29,plusaug30,x]
        ·rcases h7 with h7|h7
         ·rcases n with n|n|n
          ·linarith only[A,J,a0,bad62,c6,e0,e7,f3,g6,h7,n,p9,plusaug2,plusaug29,plusaug30]
          ·linarith only[A,D,I,J,rowX63,bad62,d6,e0,e4,e7,f,f7,h7,j,n,p9,plusaug29,plusaug30,pluscut5]
          ·linarith only[A,I,J,b6,bad62,e7,f3,f7,h7,j,n,p9,plusaug122,plusaug2,plusaug29,plusaug30,x]
         ·rcases n with n|n|n
          ·linarith only[I,bad62,e0,e7,f3,f7,g6,h7,j,n,p9,plusaug2,plusaug29,plusaug30]
          ·linarith only[I,bad62,e0,e4,e7,f,f7,h7,j,n,plusaug2,plusaug29,plusaug30,pluscut5,x]
          ·linarith only[I,bad62,e7,f3,f7,h7,j,n,p9,plusaug122,plusaug2,plusaug29,plusaug30,x]
       ·linarith only[g6,plusaug2]
      ·rcases plusuu0 with plusuu0|plusuu0
       ·linarith only[c0,e4,g6,plusaug122,pluscut5,plusuu0,x]
       ·rcases h7 with h7|h7
        ·rcases n with n|n|n
         ·linarith only[A,I,J,bad62,e0,e4,e7,f7,g6,h7,j,n,plusaug29,plusaug30,pluscut5,r,x]
         ·linarith only[A,I,J,bad62,e0,e4,e7,f,f7,h7,j,n,plusaug29,plusaug30,pluscut5,r,x]
         ·linarith only[A,I,J,N,bad62,e0,e7,f7,h7,j,n,plusaug122,plusaug29,plusaug30,plusuu0,r,x]
        ·rcases n with n|n|n
         ·linarith only[I,bad62,e0,e4,e7,f7,g6,h7,j,n,plusaug29,plusaug30,pluscut5,r,x]
         ·linarith only[I,bad62,e0,e4,e7,f,f7,h7,j,n,plusaug29,plusaug30,pluscut5,r,x]
         ·linarith only[I,N,bad62,e0,e7,f7,h7,j,n,plusaug122,plusaug29,plusaug30,plusuu0,r,x]
     ·rcases g6 with g6|g6
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[D,plusaug2,plusaug30]
       ·rcases n with n|n|n
        ·rcases h7 with h7|h7
         ·linarith only[bad62,e7,f3,f7,g6,h7,k3,k6,n,p9,plusaug2,plusaug29,plusaug30,pluscut5]
         ·linarith only[I,bad62,e0,e7,f3,f7,g6,h7,j,n,p9,plusaug2,plusaug29,plusaug30]
        ·rcases h7 with h7|h7
         ·linarith only[I,bad62,e7,f,f3,f7,h7,j,k3,n,p9,plusaug2,plusaug29,plusaug30]
         ·linarith only[I,bad62,e7,f,f3,f7,g6,h7,j,n,p9,plusaug2,plusaug29,plusaug30]
        ·rcases h7 with h7|h7
         ·linarith only[I,b6,bad62,e7,f3,f7,h7,j,k3,k6,n,p9,plusaug122,plusaug2,plusaug29,plusaug30,pluscut5,x]
         ·linarith only[I,bad62,e7,f3,f7,h7,j,n,p9,plusaug122,plusaug2,plusaug29,plusaug30,x]
       ·linarith only[g6,plusaug2]
      ·rcases h7 with h7|h7
       ·rcases n with n|n|n
        ·linarith only[A,I,J,bad62,e0,e7,f3,f7,g6,h7,j,k3,n,p9,plusaug29,plusaug30,r]
        ·linarith only[I,bad62,e7,f,f3,f7,h7,j,k3,n,p9,plusaug29,plusaug30,r]
        ·linarith only[I,bad62,e7,f3,f7,g6,h7,j,k3,n,p9,plusaug122,plusaug29,plusaug30,r,x]
       ·rcases n with n|n|n
        ·rcases g3 with g3|g3
         ·linarith only[I,P,bad62,e0,e7,f7,g3,g6,h7,j,k3,n,plusaug29,plusaug30,r]
         ·linarith only[I,bad62,e0,e7,f3,f7,g3,g6,h7,j,n,p9,plusaug122,plusaug29,plusaug30,r]
        ·rcases g3 with g3|g3
         ·linarith only[I,P,bad62,e0,e7,f,f7,g3,h7,j,k3,n,plusaug29,plusaug30,r]
         ·linarith only[I,bad62,e7,f,f3,f7,g3,h7,j,n,p9,plusaug122,plusaug29,plusaug30,r]
        ·linarith only[I,bad62,e7,f3,f7,h7,j,n,p9,plusaug122,plusaug29,plusaug30,r,x]
 ·rcases S with S|S
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases n with n|n|n
    ·linarith only[C,S,a8,b1,b6,bad62,c6,d3,n,plusaug122,plusaug30,r,w,y]
    ·linarith only[C,S,a8,b1,bad62,f,n,plusaug122,plusaug30,r,y]
    ·linarith only[C,S,b1,bad62,c6,d3,f3,n,plusaug122,plusaug30,r,t,w,x,y]
   ·rcases n4 with n4|n4
    ·rcases n with n|n|n
     ·linarith only[C,S,a0,b1,b6,bad62,c6,n,n4,plusaug122,plusaug29,plusaug30,r,t,y]
     ·linarith only[C,S,b1,b6,bad62,f,n,plusaug122,plusaug29,plusaug30,r,t,y]
     ·linarith only[C,S,a0,b1,bad62,c6,f3,n,n4,plusaug122,plusaug29,plusaug30,r,t,x,y]
    ·rcases n with n|n|n
     ·linarith only[bad62,n,plusaug122,plusaug14,plusaug29,plusaug30,r,u,y]
     ·linarith only[C,I,S,b1,b6,bad62,f,j,n,n4,plusaug122,plusaug29,plusaug30,r,u,y]
     ·linarith only[C,I,S,b1,bad62,d3,f3,j,n,n4,plusaug122,plusaug29,plusaug30,r,x,y]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases e7 with e7|e7
    ·rcases Q with Q|Q
     ·linarith only[Q,a0,c6,e7,plusaug122,plusaug26,t,u,y]
     ·linarith only[A,J,Q,a0,a8,bad62,c6,d3,e7,f3,h6,plusaug30,r,t,y]
    ·linarith only[I,b6,bad62,d3,e0,e7,f7,j,plusaug30,r,w]
   ·rcases m3 with m3|m3
    ·rcases n with n|n|n
     ·linarith only[bad62,n,plusaug122,plusaug14,plusaug29,plusaug30,r,u,y]
     ·rcases Q with Q|Q
      ·linarith only[I,Q,b6,bad62,f,j,n,plusaug122,plusaug29,plusaug30,r,t,u,y]
      ·linarith only[I,Q,b6,bad62,f,j,m3,n,plusaug122,plusaug29,plusaug30,r,t,u,y]
     ·rcases e8 with e8|e8
      ·rcases n4 with n4|n4
       ·rcases h7 with h7|h7
        ·rcases k3 with k3|k3
         ·linarith only[A,J,a0,b6,c6,f,k3,m3,n,n4,plusaug122,plusaug26,r,t,u,y]
         ·rcases g6 with g6|g6
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[D,plusaug2,plusaug30]
           ·rcases plusuu0 with plusuu0|plusuu0
            ·rcases d5 with d5|d5
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[P,S,a0,b1,c6,d5,e8,g6,g9,m3,n4,plusadv12,plusaug122,plusaug2,plusaug26,t,u]
              ·linarith only[D,S,a0,b1,c6,n4,plusadv12,plusaug122,plusaug26,t,u,y]
              ·linarith only[P,S,b1,d5,e8,g6,g9,m3,n4,plusadv12,plusaug122,plusaug2,plusaug26,t,y]
              ·linarith only[C,D,P,a0,c0,c6,e8,m3,n4,plusadv12,plusaug122,plusaug26,plusuu0,u,y]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[P,S,a0,b1,bad62,c6,e8,g9,m3,n,n4,plusadv12,plusaug122,plusaug2,plusaug29,plusaug30,t,u,x]
              ·linarith only[A,D,J,S,a0,b1,c6,d3,d5,d6,h7,n4,plusadv12,plusaug122,plusaug30,t,x,y]
              ·linarith only[P,S,a0,b1,c0,c6,d5,d6,e8,g9,m3,n4,plusadv12,plusuu0,t,x]
              ·linarith only[C,D,P,a0,c0,c6,d5,d6,e8,m3,n4,plusadv12,plusaug26,plusuu0,u,x]
            ·rcases rowX63 with rowX63|rowX63
             ·linarith only[N,rowX63,bad62,d6,g6,n,plusaug122,plusaug29,plusaug30,plusuu0,t,u]
             ·linarith only[A,D,J,N,S,rowX63,a0,b1,bad62,c6,d6,g6,h7,n,plusaug122,plusaug29,plusaug30,plusuu0,t,y]
           ·linarith only[g6,plusaug2]
          ·rcases rowX63 with rowX63|rowX63
           ·rcases Q with Q|Q
            ·linarith only[P,Q,rowX63,bad62,d6,e8,g6,h7,k3,n,plusaug122,plusaug29,plusaug30,t,u]
            ·linarith only[P,Q,rowX63,bad62,d6,e8,g6,k3,n,plusaug122,plusaug29,plusaug30,t,u]
           ·rcases Q with Q|Q
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[D,plusaug2,plusaug30]
             ·rcases d5 with d5|d5
              ·linarith only[I,P,Q,d5,e8,g6,h7,j,k3,n4,plusaug122,plusaug2,plusaug26,u,y]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[P,S,rowX63,a0,b1,bad62,c6,e8,g9,m3,n,n4,plusadv12,plusaug122,plusaug2,plusaug29,plusaug30,t,u]
               ·linarith only[D,S,a0,b1,c6,g6,h7,k3,n4,plusadv12,plusaug122,plusaug30,x,y]
               ·linarith only[A,J,Q,S,a0,b1,c6,d5,d6,g9,h7,n,n4,plusadv12,t,x]
               ·linarith only[A,C,D,J,Q,rowX63,a0,c6,d3,d5,d6,h7,n,n4,plusadv12,plusaug122,u]
             ·linarith only[Q,g6,h7,k3,plusaug2]
            ·rcases plusintA with plusintA|plusintA
             ·linarith only[Q,a0,c6,m3,n4,plusaug122,plusaug26,plusintA,u,y]
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[D,plusaug2,plusaug30]
              ·rcases d5 with d5|d5
               ·linarith only[I,P,Q,d5,e8,g6,j,k3,m3,plusaug122,plusaug2,plusaug26,plusintA,u]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[P,S,rowX63,a0,b1,bad62,c6,e8,g9,m3,n,n4,plusadv12,plusaug122,plusaug2,plusaug29,plusaug30,t,u]
                ·linarith only[D,S,a0,b1,c6,g6,h7,k3,n4,plusadv12,plusaug122,plusaug30,x,y]
                ·linarith only[A,J,Q,S,a0,b1,c6,d5,d6,g9,m3,n,n4,plusadv12,t,x]
                ·linarith only[A,C,D,J,Q,rowX63,a0,c6,d3,d5,d6,m3,n,n4,plusadv12,plusaug122,u]
              ·linarith only[Q,g6,k3,plusaug2]
        ·rcases rowX63 with rowX63|rowX63
         ·rcases k3 with k3|k3
          ·linarith only[A,J,b6,bad62,f,h7,k3,m3,n,n4,plusaug26,plusaug29,r,t,u,y]
          ·rcases g6 with g6|g6
           ·linarith only[P,rowX63,bad62,d6,e8,g6,h7,m3,n,plusaug122,plusaug29,plusaug30,t,u]
           ·rcases Q with Q|Q
            ·rcases plusuu0 with plusuu0|plusuu0
             ·linarith only[P,rowX63,bad62,c0,d6,e8,g6,k3,n,plusaug122,plusaug29,plusaug30,plusuu0,t,u]
             ·linarith only[I,N,Q,rowX63,bad62,j,n,plusaug122,plusaug29,plusaug30,plusuu0,r,t,u,y]
            ·linarith only[P,Q,rowX63,bad62,d6,e8,g6,k3,n,plusaug122,plusaug29,plusaug30,t,u]
         ·rcases k3 with k3|k3
          ·linarith only[A,J,b6,bad62,f,h7,k3,m3,n,n4,plusaug26,plusaug29,r,t,u,y]
          ·rcases g6 with g6|g6
           ·rcases plusintA with plusintA|plusintA
            ·linarith only[D,S,rowX63,a0,b1,c6,d6,g6,n4,plusaug122,plusaug30,plusintA,u,y]
            ·rcases d5 with d5|d5
             ·linarith only[D,P,S,rowX63,a0,b1,c6,d5,e8,g6,h7,m3,n4,plusaug122,plusaug30,y]
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[P,S,rowX63,a0,b1,bad62,c6,d5,e8,g9,m3,n,n4,plusadv12,plusaug122,plusaug29,plusaug30,t,u]
              ·linarith only[D,S,a0,b1,c6,h7,n4,plusadv12,plusaug122,plusaug30,y]
              ·rcases plusuu0 with plusuu0|plusuu0
               ·linarith only[P,S,a0,b1,c0,c6,d5,d6,e8,g9,m3,n4,plusadv12,plusuu0,t,x]
               ·linarith only[N,S,rowX63,b1,bad62,d6,g6,g9,n,plusadv12,plusaug122,plusaug29,plusaug30,plusuu0,t,y]
              ·linarith only[C,D,rowX63,a0,c6,d6,g6,n4,plusadv12,plusaug122,plusaug30,plusintA,u]
           ·rcases plusuu0 with plusuu0|plusuu0
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·linarith only[D,plusaug2,plusaug30]
             ·rcases d5 with d5|d5
              ·linarith only[I,P,c0,d5,e8,g6,j,k3,m3,n4,plusaug122,plusaug2,plusaug26,plusuu0,u,y]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[P,S,rowX63,a0,b1,bad62,c6,e8,g9,m3,n,n4,plusadv12,plusaug122,plusaug2,plusaug29,plusaug30,t,u]
               ·linarith only[D,S,a0,b1,c6,h7,n4,plusadv12,plusaug122,plusaug30,y]
               ·linarith only[P,S,a0,b1,c0,c6,d5,d6,e8,g9,m3,n4,plusadv12,plusuu0,t,x]
               ·linarith only[C,D,rowX63,a0,c0,c6,d5,d6,n4,plusadv12,plusaug30,plusuu0,u]
             ·linarith only[P,c0,e8,g6,k3,plusaug2,plusuu0]
            ·rcases Q with Q|Q
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[N,S,rowX63,a0,b1,bad62,c6,g9,h7,n,plusadv12,plusaug122,plusaug29,plusaug30,plusuu0,r,t,u]
              ·linarith only[D,S,a0,b1,c6,h7,n4,plusadv12,plusaug122,plusaug30,y]
              ·linarith only[I,N,Q,S,rowX63,b1,bad62,g9,j,n,plusadv12,plusaug122,plusaug29,plusaug30,plusuu0,r,t,y]
              ·linarith only[C,D,Q,a0,c6,n4,plusadv12,plusaug122,plusaug26,u,y]
             ·linarith only[A,J,N,Q,n,plusuu0]
       ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
        ·linarith only[plusaug29,plusboost62]
        ·linarith only[I,b6,bad62,d3,e0,f7,j,n4,plusaug30,plusboost62,r]
        ·linarith only[I,P,b6,bad62,d3,e8,j,m3,n,n4,plusaug122,plusaug29,plusaug30,plusboost62,r,u]
        ·linarith only[D,I,P,S,b1,bad62,e0,e8,j,m3,n,n4,plusaug122,plusaug29,plusaug30,plusboost62,r,x,y]
      ·rcases Q with Q|Q
       ·linarith only[I,Q,b6,bad62,e8,f,j,n,plusaug122,plusaug29,plusaug30,r,t,u,y]
       ·linarith only[A,J,Q,b6,bad62,e8,f,n,plusaug122,plusaug29,plusaug30,r,t,u,y]
    ·rcases e8 with e8|e8
     ·rcases h7 with h7|h7
      ·rcases rowX63 with rowX63|rowX63
       ·rcases k3 with k3|k3
        ·rcases n with n|n|n
         ·linarith only[A,J,a0,b6,bad62,c6,e0,f,h7,k3,m3,n,plusaug29,plusaug30,r,y]
         ·linarith only[A,J,a0,b6,bad62,c6,f,h7,k3,m3,n,plusaug29,plusaug30,r,t,y]
         ·rcases e7 with e7|e7
          ·rcases pluscut0 with pluscut0|pluscut0
           ·rcases Q with Q|Q
            ·linarith only[A,J,Q,a0,b6,c6,e7,f,k3,m3,n,plusaug26,r,t,u,y]
            ·linarith only[A,J,Q,a0,b6,c6,e7,f,k6,n,plusaug26,pluscut0,r,t,u,y]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[A,J,S,b1,bad62,e4,f,g9,k3,m3,n,plusadv12,plusaug29,plusaug30,pluscut0,r,t,u]
            ·linarith only[A,D,J,S,a0,b1,c6,e4,e7,h7,k3,m3,n,plusadv12,pluscut0,t,u,y]
            ·rcases Q with Q|Q
             ·linarith only[A,J,Q,S,a0,b1,c6,e4,e7,g9,k3,m3,n,plusadv12,plusaug26,pluscut0,t,y]
             ·linarith only[A,Q,a0,c6,e7,f3,g9,h6,plusadv12,plusaug30,t]
            ·rcases Q with Q|Q
             ·linarith only[A,J,Q,a0,c6,e4,e7,k3,m3,n,plusaug26,pluscut0,t,u,y]
             ·linarith only[A,C,D,Q,a0,c6,e7,f3,h6,plusadv12]
          ·rcases plusintA with plusintA|plusintA
           ·rcases n4 with n4|n4
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[D,plusaug0,plusaug30]
             ·linarith only[f,k3,m3,plusaug0]
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·linarith only[I,bad62,d3,e0,e7,f7,j,plusaug14,plusaug30,plusboost62,r]
              ·linarith only[plusboost62,plusintA]
              ·rcases pluscut0 with pluscut0|pluscut0
               ·linarith only[D,S,b1,b6,bad62,f,k6,n,plusaug29,plusaug30,plusboost62,pluscut0,plusintA,r,y]
               ·rcases g6 with g6|g6
                ·linarith only[f,g6,k3,m3]
                ·rcases Q with Q|Q
                 ·linarith only[A,D,J,Q,S,a0,b1,c6,e4,k3,m3,n,n4,plusaug26,plusboost62,pluscut0,plusintA,y]
                 ·linarith only[A,D,J,Q,S,rowX63,a0,b1,c6,e4,g6,n,n4,plusaug0,plusaug30,plusboost62,pluscut0,plusintA,y]
            ·linarith only[I,P,rowX63,bad62,e0,e8,f7,j,m3,n,n4,plusaug29,plusaug30,r,u]
           ·rcases a4 with a4|a4
            ·linarith only[a4,b6,plusaug26,plusintA,r]
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[D,plusaug0,plusaug30]
             ·linarith only[f,k3,m3,plusaug0]
             ·rcases pluscut0 with pluscut0|pluscut0
              ·linarith only[a4,bad62,f,k6,n,plusaug0,plusaug29,plusaug30,pluscut0,t,u]
              ·rcases g6 with g6|g6
               ·linarith only[f,g6,k3,m3]
               ·rcases n4 with n4|n4
                ·rcases f5 with f5|f5
                 ·rcases c2 with c2|c2
                  ·linarith only[I,P,bad62,c2,e4,e7,e8,f5,g6,j,m3,n,plusaug29,plusaug30,pluscut0,plusintA,r]
                  ·linarith only[I,P,bad62,c2,e4,e7,e8,f5,f7,g6,j,m3,n,plusaug29,plusaug30,pluscut0,r]
                 ·rcases pluscut5 with pluscut5|pluscut5
                  ·linarith only[rowX63,bad62,e4,g6,n,plusaug0,plusaug29,plusaug30,pluscut5,t,u]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,J,S,b1,bad62,e4,g9,k3,m3,n,plusadv12,plusaug29,plusaug30,pluscut0,pluscut5,r,t,u]
                   ·linarith only[A,D,J,S,a0,b1,c6,e4,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut0,y]
                   ·linarith only[S,b1,bad62,f5,g9,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,t]
                   ·linarith only[C,D,bad62,f5,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,u]
                ·linarith only[I,P,rowX63,bad62,e8,f7,j,m3,n,n4,plusaug29,plusaug30,plusintA,r,u]
        ·rcases g6 with g6|g6
         ·linarith only[P,rowX63,a0,bad62,c6,d3,d6,e8,g6,h7,m3,plusaug122,plusaug29,plusaug30,t,u]
         ·rcases Q with Q|Q<;>linarith only[P,Q,rowX63,a0,bad62,c6,d3,d6,e8,g6,h7,k3,plusaug122,plusaug29,plusaug30,t,u]
       ·rcases n4 with n4|n4
        ·rcases plusintA with plusintA|plusintA
         ·rcases k3 with k3|k3
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·linarith only[D,plusaug0,plusaug30]
           ·linarith only[f,k3,m3,plusaug0]
           ·rcases n with n|n|n
            ·linarith only[A,J,a0,b6,c6,f,h7,k3,m3,n,n4,plusaug30,plusintA,r,y]
            ·linarith only[A,J,a0,b6,c6,f,h7,k3,m3,n,n4,plusaug30,plusintA,r,y]
            ·rcases pluscut0 with pluscut0|pluscut0
             ·rcases Q with Q|Q
              ·linarith only[A,J,Q,a0,b6,c6,f,k3,m3,n,n4,plusaug26,plusintA,r,u,y]
              ·linarith only[A,J,Q,a0,b6,c6,f,k6,n,n4,plusaug26,pluscut0,plusintA,r,u,y]
             ·rcases g6 with g6|g6
              ·linarith only[f,g6,k3,m3]
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·linarith only[plusaug29,plusboost62]
               ·rcases Q with Q|Q
                ·linarith only[A,I,J,Q,bad62,d3,e4,j,k3,m3,n,n4,plusboost62,pluscut0,plusintA,r,u,y]
                ·linarith only[A,C,Q,bad62,c6,d3,e4,f3,g6,h6,plusaug30,plusboost62,pluscut0,plusintA,r,y]
               ·linarith only[plusboost62,plusintA]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[A,J,S,a0,b1,c6,e4,g9,k3,m3,n,n4,plusadv12,plusaug30,plusboost62,pluscut0,plusintA,y]
                ·linarith only[A,D,J,S,a0,b1,c6,e4,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut0,y]
                ·rcases a4 with a4|a4
                 ·rcases Q with Q|Q
                  ·linarith only[A,I,J,Q,S,a4,b1,e4,g6,g9,j,k3,m3,n,n4,plusadv12,plusaug26,pluscut0,r,y]
                  ·linarith only[A,Q,a4,e0,e4,f3,g6,h6,plusaug26,pluscut0,r]
                 ·rcases pluscut5 with pluscut5|pluscut5
                  ·rcases Q with Q|Q
                   ·linarith only[A,J,Q,S,a0,b1,c6,e4,f,k3,m3,n,n4,plusadv12,plusaug26,plusboost62,pluscut5,plusintA,y]
                   ·linarith only[A,D,J,Q,S,rowX63,a0,b1,c6,e4,g6,n,n4,plusadv12,plusaug0,plusaug30,pluscut5,plusintA,y]
                  ·linarith only[S,a4,b1,bad62,g9,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,plusintA,y]
                ·linarith only[D,f7,plusadv12,plusboost62]
          ·rcases g6 with g6|g6
           ·linarith only[D,S,rowX63,a0,b1,c6,d6,g6,n4,plusaug122,plusaug30,plusintA,u,y]
           ·rcases Q with Q|Q
            ·linarith only[Q,a0,c6,n4,plusaug122,plusaug26,plusintA,u,y]
            ·linarith only[D,Q,S,rowX63,a0,b1,c6,d6,g6,k3,n4,plusaug122,plusaug30,plusintA,u,y]
         ·rcases a4 with a4|a4
          ·linarith only[a4,b6,plusaug26,plusintA,r]
          ·rcases k3 with k3|k3
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[D,plusaug0,plusaug30]
            ·linarith only[f,k3,m3,plusaug0]
            ·rcases n with n|n|n
             ·linarith only[A,J,a0,a4,bad62,c6,f,h7,k3,m3,n,plusaug0,plusaug29,plusaug30,t,y]
             ·linarith only[A,J,a0,a4,b6,bad62,c6,f,h7,k3,m3,n,plusaug122,plusaug29,plusaug30,t,u]
             ·rcases pluscut0 with pluscut0|pluscut0
              ·linarith only[a4,bad62,f,k6,n,plusaug0,plusaug29,plusaug30,pluscut0,t,u]
              ·rcases f5 with f5|f5
               ·rcases g6 with g6|g6
                ·linarith only[f,g6,k3,m3]
                ·rcases c2 with c2|c2
                 ·rcases e7 with e7|e7
                  ·rcases Q with Q|Q
                   ·linarith only[A,J,Q,a0,c6,e4,e7,k3,m3,n,plusaug26,pluscut0,t,u,y]
                   ·linarith only[A,D,J,Q,S,rowX63,a0,a4,b1,c2,c6,d3,e7,n,plusaug0,plusaug30,t]
                  ·linarith only[I,P,bad62,c2,e4,e7,e8,f5,g6,j,m3,n,plusaug29,plusaug30,pluscut0,plusintA,r]
                 ·rcases e7 with e7|e7
                  ·rcases Q with Q|Q
                   ·linarith only[A,J,Q,a0,c2,c6,e4,e7,k3,m3,n,plusaug26,pluscut0,t,u]
                   ·linarith only[A,D,J,Q,S,rowX63,a0,b1,c2,c6,e4,e7,g6,n,plusaug0,plusaug30,pluscut0,t,u]
                  ·linarith only[I,P,bad62,c2,e4,e7,e8,f5,f7,g6,j,m3,n,plusaug29,plusaug30,pluscut0,r]
               ·rcases pluscut5 with pluscut5|pluscut5
                ·rcases c2 with c2|c2
                 ·rcases plusaug93 with plusaug93|plusaug93
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,J,S,b1,e4,f,g9,k3,m3,n,plusadv12,plusaug93,pluscut5,r]
                   ·linarith only[A,D,J,S,a0,b1,c6,e4,f,h7,k3,m3,n,n4,plusadv12,plusaug93,pluscut5,plusintA,r,y]
                   ·rcases e7 with e7|e7
                    ·rcases Q with Q|Q
                     ·linarith only[A,J,Q,a0,c6,d3,e4,e7,f,k3,m3,plusaug26,plusaug93,pluscut5,t,y]
                     ·linarith only[A,J,Q,S,rowX63,a0,b1,c6,e7,f5,n,plusadv12,plusaug0,plusaug30,t]
                    ·rcases g6 with g6|g6
                     ·linarith only[f,g6,k3,m3]
                     ·linarith only[I,P,bad62,c2,e4,e7,e8,g6,j,m3,n,plusaug29,plusaug30,plusaug93,pluscut5,plusintA,r]
                   ·linarith only[C,D,c2,plusadv12,plusintA]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,J,S,a0,b1,c2,c6,e4,f,g9,k3,m3,n,n4,plusadv12,plusaug30,pluscut5,t,u]
                   ·linarith only[A,D,J,S,a0,b1,c6,e4,f,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut5,y]
                   ·rcases Q with Q|Q
                    ·linarith only[A,J,Q,S,a0,b1,c6,e4,f,g9,k3,m3,n,n4,plusadv12,plusaug26,pluscut5,t,y]
                    ·linarith only[A,J,Q,S,rowX63,a0,b1,c6,n,n4,plusadv12,plusaug0,plusaug30,plusaug93,t]
                   ·linarith only[C,D,c2,plusadv12,plusintA]
                 ·rcases plusaug93 with plusaug93|plusaug93
                  ·rcases g6 with g6|g6
                   ·linarith only[f,g6,k3,m3]
                   ·rcases Q with Q|Q
                    ·linarith only[A,I,J,Q,c2,d3,e4,f,j,k3,m3,n4,plusaug26,plusaug93,pluscut5,r]
                    ·linarith only[A,D,J,Q,S,rowX63,a0,b1,c2,c6,e4,g6,n,n4,plusaug26,plusaug93,pluscut5,r,u]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,J,S,b1,bad62,e4,f,g9,k3,m3,n,plusadv12,plusaug29,plusaug30,pluscut5,r,t,u]
                   ·linarith only[A,D,J,S,a0,b1,c2,c6,e4,f,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut5]
                   ·rcases Q with Q|Q
                    ·linarith only[A,J,Q,S,a0,b1,c2,c6,e4,f,g9,k3,m3,n,n4,plusadv12,plusaug26,pluscut5,t]
                    ·linarith only[A,J,Q,S,rowX63,b1,bad62,c2,g9,n,plusadv12,plusaug0,plusaug29,plusaug30,plusaug93,t]
                   ·rcases Q with Q|Q
                    ·linarith only[A,J,Q,a0,c2,c6,e4,f,k3,m3,n,n4,plusaug26,pluscut5,t,u]
                    ·linarith only[A,C,D,J,Q,rowX63,a0,c6,n,n4,plusadv12,plusaug0,plusaug30,plusaug93,u]
                ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                 ·linarith only[A,J,S,b1,bad62,e4,g9,k3,m3,n,plusadv12,plusaug29,plusaug30,pluscut0,pluscut5,r,t,u]
                 ·linarith only[A,D,J,S,a0,b1,c6,e4,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut0,y]
                 ·linarith only[S,b1,bad62,f5,g9,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,t]
                 ·linarith only[C,D,bad62,f5,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,u]
           ·rcases g6 with g6|g6
            ·rcases d5 with d5|d5
             ·linarith only[D,P,S,rowX63,a0,b1,c6,d5,e8,g6,h7,m3,n4,plusaug122,plusaug30,y]
             ·rcases n with n|n|n
              ·linarith only[J,a0,c6,e8,g6,h7,m3,n,n4,plusaug122,plusaug30,y]
              ·linarith only[J,e8,f,g6,n,plusaug122]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[P,S,rowX63,a0,b1,bad62,c6,d5,e8,g9,m3,n,n4,plusadv12,plusaug122,plusaug29,plusaug30,t,u]
               ·linarith only[D,S,a0,b1,c6,h7,m3,n4,plusadv12,plusaug122,plusaug30,y]
               ·linarith only[A,D,J,S,rowX63,a0,b1,c6,d5,d6,g6,h7,n,n4,plusadv12,plusaug30,t]
               ·linarith only[A,C,D,J,rowX63,a0,c6,d5,d6,g6,h7,n,n4,plusadv12,plusaug30,u]
            ·rcases c2 with c2|c2
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[S,a0,b1,c2,c6,g9,h7,m3,n4,plusadv12,plusaug122,plusaug30,t]
              ·linarith only[D,S,a0,b1,c6,h7,m3,n4,plusadv12,plusaug122,plusaug30,y]
              ·rcases d5 with d5|d5
               ·rcases plusuu0 with plusuu0|plusuu0
                ·linarith only[D,P,S,rowX63,a0,b1,c0,c6,d5,e8,g6,h7,k3,n4,plusaug122,plusaug30,plusuu0,y]
                ·rcases Q with Q|Q
                 ·linarith only[A,I,J,N,Q,d3,d5,g6,h7,j,k3,n4,plusaug122,plusaug26,plusintA,plusuu0,r]
                 ·linarith only[A,D,N,Q,rowX63,d5,g6,h6,k3,plusaug122,plusaug26,plusintA,plusuu0,r]
               ·rcases plusuu0 with plusuu0|plusuu0
                ·linarith only[S,rowX63,a0,b1,c0,c6,d5,d6,n4,plusadv12,plusaug30,plusuu0,t]
                ·rcases Q with Q|Q
                 ·linarith only[A,J,N,Q,a0,c6,d3,d6,g6,h7,k3,n4,plusaug122,plusaug26,plusuu0,t,y]
                 ·linarith only[A,D,J,N,Q,rowX63,a0,c6,d3,d6,g6,h6,k3,n4,plusaug122,plusaug30,plusuu0,t,y]
              ·linarith only[C,D,c2,plusadv12,plusintA]
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·linarith only[D,plusaug2,plusaug30]
              ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
               ·linarith only[D,plusaug0,plusaug30]
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[S,rowX63,a0,b1,c6,d6,g9,n4,plusadv12,plusaug0,plusaug122,t,u]
                ·linarith only[D,S,a0,b1,c2,c6,h7,m3,n4,plusadv12,plusaug122,plusaug30]
                ·linarith only[D,S,rowX63,a0,b1,c2,c6,d6,n4,plusadv12,plusaug0,plusaug122,plusaug30,t]
                ·linarith only[C,D,rowX63,a0,c2,c6,d6,n4,plusadv12,plusaug0,plusaug122,plusaug30,u]
               ·linarith only[plusaug0,plusaug2]
              ·rcases Q with Q|Q
               ·linarith only[Q,g6,h7,k3,plusaug2]
               ·linarith only[Q,g6,k3,plusaug2]
        ·rcases n with n|n|n
         ·linarith only[I,bad62,e0,f7,h7,j,m3,n,n4,plusaug14,plusaug29,plusaug30,r]
         ·linarith only[A,I,J,b6,bad62,e8,f,f7,h7,j,n,n4,plusaug122,plusaug14,plusaug29,plusaug30,r]
         ·linarith only[I,P,bad62,d3,e0,e8,f7,j,m3,n,n4,plusaug29,plusaug30,r,u]
      ·rcases n4 with n4|n4
       ·rcases k3 with k3|k3
        ·rcases n with n|n|n
         ·linarith only[A,J,a0,b6,bad62,c6,f,h7,k3,n,n4,plusaug29,plusaug30,r,y]
         ·linarith only[A,J,a0,b6,bad62,c6,f,h7,k3,n,plusaug29,plusaug30,r,t,y]
         ·rcases e7 with e7|e7
          ·rcases pluscut0 with pluscut0|pluscut0
           ·rcases Q with Q|Q
            ·linarith only[A,J,Q,a0,b6,c6,e7,f,k3,m3,n,plusaug26,r,t,u,y]
            ·linarith only[A,J,Q,a0,b6,c6,e7,f,k6,n,plusaug26,pluscut0,r,t,u,y]
           ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
            ·linarith only[A,J,S,b1,bad62,e4,f,g9,k3,m3,n,plusadv12,plusaug29,plusaug30,pluscut0,r,t,u]
            ·linarith only[A,D,J,S,a0,b1,c6,e4,e7,h7,k3,m3,n,plusadv12,pluscut0,t,u,y]
            ·rcases Q with Q|Q
             ·linarith only[A,J,Q,S,a0,b1,c6,e4,e7,g9,k3,m3,n,plusadv12,plusaug26,pluscut0,t,y]
             ·linarith only[A,Q,a0,c6,e7,f3,g9,h6,plusadv12,plusaug30,t]
            ·rcases Q with Q|Q
             ·linarith only[A,J,Q,a0,c6,e4,e7,k3,m3,n,plusaug26,pluscut0,t,u,y]
             ·linarith only[A,C,D,Q,a0,c6,e7,f3,h6,plusadv12]
          ·rcases plusintA with plusintA|plusintA
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[D,plusaug0,plusaug30]
            ·linarith only[f,k3,m3,plusaug0]
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[I,bad62,d3,e0,e7,f7,j,plusaug14,plusaug30,plusboost62,r]
             ·linarith only[plusboost62,plusintA]
             ·rcases pluscut0 with pluscut0|pluscut0
              ·linarith only[D,S,b1,b6,bad62,f,k6,n,plusaug29,plusaug30,plusboost62,pluscut0,plusintA,r,y]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[A,J,S,a0,b1,c6,e4,g9,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut0,plusintA,y]
               ·linarith only[A,D,J,S,a0,b1,c6,e4,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut0,y]
               ·rcases g6 with g6|g6
                ·linarith only[f,g6,k3,m3]
                ·rcases a4 with a4|a4
                 ·linarith only[I,a4,bad62,e0,e4,e7,e8,f3,f7,g6,h6,j,n,plusaug29,plusaug30,pluscut0,r]
                 ·rcases pluscut5 with pluscut5|pluscut5
                  ·rcases rowX63 with rowX63|rowX63
                   ·linarith only[S,rowX63,b1,bad62,e4,g6,g9,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut5,plusintA,y]
                   ·rcases Q with Q|Q
                    ·linarith only[A,J,Q,S,a0,b1,c6,e4,f,k3,m3,n,n4,plusadv12,plusaug26,plusboost62,pluscut5,plusintA,y]
                    ·linarith only[A,D,J,Q,S,rowX63,a0,b1,c6,e4,g6,n,n4,plusadv12,plusaug0,plusaug30,pluscut5,plusintA,y]
                  ·linarith only[S,a4,b1,bad62,g9,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,plusintA,y]
               ·linarith only[D,f7,plusadv12,plusboost62]
           ·rcases a4 with a4|a4
            ·linarith only[a4,b6,plusaug26,plusintA,r]
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[D,plusaug0,plusaug30]
             ·linarith only[f,k3,m3,plusaug0]
             ·rcases pluscut0 with pluscut0|pluscut0
              ·linarith only[a4,bad62,f,k6,n,plusaug0,plusaug29,plusaug30,pluscut0,t,u]
              ·rcases g6 with g6|g6
               ·linarith only[f,g6,k3,m3]
               ·rcases f5 with f5|f5
                ·rcases c2 with c2|c2
                 ·linarith only[I,P,bad62,c2,e4,e7,e8,f5,g6,j,m3,n,plusaug29,plusaug30,pluscut0,plusintA,r]
                 ·linarith only[I,P,bad62,c2,e4,e7,e8,f5,f7,g6,j,m3,n,plusaug29,plusaug30,pluscut0,r]
                ·rcases pluscut5 with pluscut5|pluscut5
                 ·rcases plusaug93 with plusaug93|plusaug93
                  ·rcases c2 with c2|c2
                   ·linarith only[I,P,bad62,c2,e4,e7,e8,g6,j,m3,n,plusaug29,plusaug30,plusaug93,pluscut5,plusintA,r]
                   ·rcases rowX63 with rowX63|rowX63
                    ·linarith only[rowX63,e4,g6,plusaug93,pluscut5]
                    ·linarith only[D,I,S,rowX63,b1,bad62,c2,e4,e7,f7,g6,j,n,plusaug29,plusaug30,plusaug93,pluscut5,r]
                  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                   ·linarith only[A,J,S,b1,bad62,e4,f,g9,k3,m3,n,plusadv12,plusaug29,plusaug30,pluscut5,r,t,u]
                   ·linarith only[A,D,J,S,a0,b1,c6,e4,f,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut5,y]
                   ·rcases rowX63 with rowX63|rowX63
                    ·linarith only[S,rowX63,b1,bad62,g9,n,plusadv12,plusaug0,plusaug29,plusaug30,plusaug93,t]
                    ·rcases Q with Q|Q
                     ·linarith only[A,J,Q,S,a0,b1,c6,e4,f,g9,k3,m3,n,n4,plusadv12,plusaug26,pluscut5,t,y]
                     ·linarith only[A,J,Q,S,rowX63,a0,b1,c6,n,n4,plusadv12,plusaug0,plusaug30,plusaug93,t]
                   ·rcases c2 with c2|c2
                    ·linarith only[C,D,c2,plusadv12,plusintA]
                    ·rcases rowX63 with rowX63|rowX63
                     ·linarith only[C,D,rowX63,bad62,n,plusadv12,plusaug0,plusaug29,plusaug30,plusaug93,u]
                     ·rcases Q with Q|Q
                      ·linarith only[A,J,Q,a0,c2,c6,e4,f,k3,m3,n,n4,plusaug26,pluscut5,t,u]
                      ·linarith only[A,C,D,J,Q,rowX63,a0,c6,n,n4,plusadv12,plusaug0,plusaug30,plusaug93,u]
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·linarith only[A,J,S,b1,bad62,e4,g9,k3,m3,n,plusadv12,plusaug29,plusaug30,pluscut0,pluscut5,r,t,u]
                  ·linarith only[A,D,J,S,a0,b1,c6,e4,h7,k3,m3,n,n4,plusadv12,plusaug30,pluscut0,y]
                  ·linarith only[S,b1,bad62,f5,g9,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,t]
                  ·linarith only[C,D,bad62,f5,k6,n,plusadv12,plusaug0,plusaug29,plusaug30,pluscut0,pluscut5,u]
        ·rcases g6 with g6|g6
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[D,plusaug2,plusaug30]
          ·rcases plusintA with plusintA|plusintA
           ·rcases rowX63 with rowX63|rowX63
            ·linarith only[P,rowX63,a0,c6,d6,e8,g6,h7,m3,n4,plusaug122,plusaug30,plusintA,y]
            ·linarith only[D,S,rowX63,a0,b1,c6,d6,g6,n4,plusaug122,plusaug30,plusintA,u,y]
           ·rcases n with n|n|n
            ·linarith only[J,a0,c6,e8,g6,h7,n,n4,plusaug122,plusaug30,y]
            ·linarith only[J,e8,f,g6,n,plusaug122]
            ·rcases d5 with d5|d5
             ·rcases rowX63 with rowX63|rowX63
              ·linarith only[P,rowX63,d5,e8,g6,m3,plusaug122]
              ·linarith only[D,P,S,rowX63,b1,d5,e8,g6,m3,plusaug122,plusaug2,plusaug26,plusintA]
             ·rcases plusuu0 with plusuu0|plusuu0
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[P,S,b1,bad62,e8,g9,m3,n,plusadv12,plusaug122,plusaug2,plusaug29,plusaug30,t,u,x]
               ·linarith only[D,S,a0,b1,c6,h7,n4,plusadv12,plusaug122,plusaug30,y]
               ·rcases rowX63 with rowX63|rowX63
                ·linarith only[P,S,rowX63,b1,bad62,d6,e8,g6,g9,m3,n,plusadv12,plusaug122,plusaug29,plusaug30,t]
                ·linarith only[S,rowX63,a0,b1,c0,c6,d5,d6,n4,plusadv12,plusaug30,plusuu0,t]
               ·rcases rowX63 with rowX63|rowX63
                ·linarith only[C,D,P,rowX63,bad62,d6,e8,g6,m3,n,plusadv12,plusaug122,plusaug29,plusaug30,u]
                ·linarith only[C,D,rowX63,a0,c0,c6,d5,d6,n4,plusadv12,plusaug30,plusuu0,u]
              ·rcases c2 with c2|c2
               ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                ·linarith only[N,S,a0,b1,bad62,c2,c6,g9,h7,n,plusadv12,plusaug122,plusaug2,plusaug29,plusaug30,plusuu0,t,x]
                ·linarith only[D,S,a0,b1,c6,h7,n4,plusadv12,plusaug122,plusaug30,y]
                ·rcases rowX63 with rowX63|rowX63
                 ·linarith only[N,rowX63,a0,bad62,c2,c6,d6,g6,h7,n,plusaug122,plusaug29,plusaug30,plusuu0,t]
                 ·linarith only[N,S,rowX63,b1,bad62,d6,g6,g9,n,plusadv12,plusaug122,plusaug29,plusaug30,plusuu0,t,y]
                ·linarith only[C,D,c2,plusadv12,plusintA]
               ·rcases rowX63 with rowX63|rowX63
                ·linarith only[N,rowX63,bad62,d6,g6,n,plusaug122,plusaug29,plusaug30,plusuu0,t,u]
                ·linarith only[D,N,S,rowX63,b1,bad62,c2,d6,g6,n,plusaug122,plusaug29,plusaug30,plusuu0,t,u]
          ·linarith only[g6,plusaug2]
         ·rcases rowX63 with rowX63|rowX63
          ·rcases e7 with e7|e7
           ·rcases Q with Q|Q
            ·linarith only[Q,a0,c6,e7,plusaug122,plusaug26,t,u,y]
            ·linarith only[P,Q,rowX63,a0,bad62,c6,d3,d6,e7,e8,g6,k3,plusaug122,plusaug29,plusaug30,t,u]
           ·rcases Q with Q|Q
            ·rcases plusintA with plusintA|plusintA
             ·linarith only[Q,a0,c6,n4,plusaug122,plusaug26,plusintA,u,y]
             ·rcases n with n|n|n
              ·linarith only[I,b6,bad62,e7,h7,j,n,plusaug122,plusaug29,plusaug30,plusintA,r,u]
              ·linarith only[I,Q,b6,bad62,e7,f,j,n,plusaug122,plusaug29,plusaug30,plusintA,r,u]
              ·rcases plusuu0 with plusuu0|plusuu0
               ·linarith only[P,rowX63,bad62,c0,d6,e8,g6,k3,n,plusaug122,plusaug29,plusaug30,plusuu0,t,u]
               ·linarith only[I,N,Q,rowX63,bad62,e7,j,n,plusaug122,plusaug29,plusaug30,plusintA,plusuu0,r,u]
            ·linarith only[P,Q,rowX63,a0,bad62,c6,d3,d6,e8,g6,k3,n4,plusaug122,plusaug29,plusaug30,t,u]
          ·rcases e7 with e7|e7
           ·rcases Q with Q|Q
            ·linarith only[Q,a0,c6,e7,plusaug122,plusaug26,t,u,y]
            ·linarith only[D,Q,S,rowX63,a0,b1,c6,d6,e7,g6,k3,plusaug122,plusaug30,t,u,y]
           ·rcases n with n|n|n
            ·linarith only[b6,bad62,e0,n,plusaug122,plusaug29,plusaug30,r,u,y]
            ·linarith only[I,b6,bad62,e0,e7,f,f7,j,n,plusaug122,plusaug29,plusaug30,r,u]
            ·rcases d5 with d5|d5
             ·rcases plusuu0 with plusuu0|plusuu0
              ·linarith only[D,P,S,rowX63,a0,b1,c0,c6,d5,e8,g6,h7,k3,n4,plusaug122,plusaug30,plusuu0,y]
              ·rcases Q with Q|Q
               ·linarith only[I,N,Q,bad62,d5,e7,j,n,plusaug122,plusaug29,plusaug30,plusuu0,r,u,y]
               ·linarith only[A,J,N,Q,n,plusuu0]
             ·rcases plusuu0 with plusuu0|plusuu0
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[P,S,rowX63,a0,b1,bad62,c6,d5,e8,g9,m3,n,n4,plusadv12,plusaug122,plusaug29,plusaug30,t,u]
               ·linarith only[D,S,a0,b1,c6,h7,n4,plusadv12,plusaug122,plusaug30,y]
               ·linarith only[S,rowX63,a0,b1,c0,c6,d5,d6,n4,plusadv12,plusaug30,plusuu0,t]
               ·linarith only[C,D,rowX63,a0,c0,c6,d5,d6,n4,plusadv12,plusaug30,plusuu0,u]
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[N,S,rowX63,b1,bad62,e7,g9,h7,n,plusadv12,plusaug122,plusaug29,plusaug30,plusuu0,r,t,u]
               ·linarith only[D,S,a0,b1,c6,h7,n4,plusadv12,plusaug122,plusaug30,y]
               ·linarith only[I,N,S,rowX63,b1,bad62,d5,e7,g9,j,n,plusadv12,plusaug29,plusaug30,plusuu0,r,y]
               ·rcases Q with Q|Q
                ·linarith only[C,D,Q,a0,c6,n4,plusadv12,plusaug122,plusaug26,u,y]
                ·linarith only[A,J,N,Q,n,plusuu0]
       ·rcases n with n|n|n
        ·linarith only[I,bad62,e0,f7,h7,j,n,n4,plusaug14,plusaug29,plusaug30,r]
        ·linarith only[I,bad62,f,f7,h7,j,n,n4,plusaug14,plusaug29,plusaug30,r]
        ·linarith only[I,P,bad62,d3,e0,e8,f7,j,m3,n,n4,plusaug29,plusaug30,r,u]
     ·rcases h7 with h7|h7
      ·rcases Q with Q|Q
       ·rcases n with n|n|n
        ·linarith only[A,J,Q,a0,b6,bad62,c6,e8,f,h7,n,plusaug122,plusaug14,plusaug29,plusaug30,r,y]
        ·linarith only[A,J,Q,a0,b6,bad62,c6,e8,f,h7,n,plusaug122,plusaug29,plusaug30,r,t,y]
        ·linarith only[A,J,Q,a0,b6,bad62,c6,e8,f,h7,n,plusaug122,plusaug29,plusaug30,r,t,y]
       ·rcases n with n|n|n
        ·linarith only[A,J,Q,a0,b6,bad62,c6,e8,f,h7,n,plusaug122,plusaug14,plusaug29,plusaug30,r,y]
        ·linarith only[A,J,Q,a0,b6,bad62,c6,e8,f,h7,n,plusaug122,plusaug29,plusaug30,r,t,y]
        ·linarith only[A,J,Q,a0,b6,bad62,c6,e8,f,h7,n,plusaug122,plusaug29,plusaug30,r,t,y]
      ·rcases plusuu0 with plusuu0|plusuu0
       ·linarith only[a0,b6,bad62,c0,c6,d3,e8,f,h7,plusaug122,plusaug29,plusaug30,plusuu0,r,t,y]
       ·rcases n with n|n|n
        ·linarith only[b6,bad62,e0,n,plusaug122,plusaug29,plusaug30,r,u,y]
        ·rcases Q with Q|Q
         ·linarith only[I,Q,b6,bad62,f,j,n,plusaug122,plusaug29,plusaug30,r,t,u,y]
         ·linarith only[A,J,N,Q,a0,a8,b6,bad62,c6,f,h7,n,plusaug122,plusaug29,plusaug30,plusuu0,r,t]
        ·rcases Q with Q|Q
         ·linarith only[I,N,Q,bad62,e8,f,j,n,plusaug122,plusaug29,plusaug30,plusuu0,r,t,u,y]
         ·linarith only[A,J,N,Q,n,plusuu0]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64fourM (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four true (k+4*H) o l a g yy R T v fee):
 0≤2*k-2*s+2*a+1*d-2*(a%2)+8*i-8*b+2*R:=by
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
 refine tree64fourM (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - pc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
