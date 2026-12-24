import Mathlib.Tactic.Linarith
import ProximityPrize.Benchmark.BinaryTargetLower
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 19000
private theorem oddGap64 (x n:ℤ):x≤n∨n+1≤x:=by omega
/- The residue-one branch uses the bounds from the earlier grade
    together with integer splits on linear forms in the local orders. -/
set_option maxHeartbeats 84000000 in
theorem treeOddNq64 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (q3:0≤ -xr+2*P-rB∨0≤ -2+xr-2*P+rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusex0:0≤ exc)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (xrOdd:0≤rB-1)
 (first63:0≤5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w)
 (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB):
 0≤8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*exc:=by
 by_contra! bad62
 rcases a8 with a8|a8
 ·rcases pluspolar62 with pluspolar62|pluspolar62
  ·rcases c0 with c0|c0
   ·rcases Q9 with Q9|Q9
    ·rcases v with v|v
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·linarith only[C,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v]
       ·linarith only[C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x]
       ·rcases oddGap64 (l) (1) with stepO0|stepO0
        ·linarith only[C,Q9,V,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62,stepO0,v]
        ·linarith only[C,Q9,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,n,old62,plusex0,pluspolar62,stepO0,v]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
       ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
       ·linarith only[A,C,E,G,I,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62,v]
     ·rcases c with c|c|c
      ·linarith only[A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v]
      ·linarith only[Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0]
      ·rcases U4 with U4|U4
       ·rcases B with B|B|B
        ·linarith only[A,B,E,F,G,I,Q9,U,U4,V,W,a0,a8,b8,bad62,c,d9,e2,h,n,p,plusex0,score62,v]
        ·linarith only[A,B,E,G,I,Q9,U,U4,V,W,a5,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,score62,v]
        ·linarith only[A,B,E,G,I,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,v,x]
       ·linarith only[A,E,G,I,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,score62,v,xrOdd]
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·linarith only[A,C,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,h,n,old62,plusex0,q3,score62,v,x,xrOdd]
         ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·linarith only[A,C,I,M,U4,V,W,a8,b1,b3,b8,bad62,c,d9,h,h3,n,old62,p,plusex0,q3,score62,stepO0,v,x]
          ·linarith only[A,C,I,Q9,V,Xh,a5,a8,b1,b3,b8,bad62,c,d9,h,h3,n,old62,plusex0,q3,stepO0,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd]
         ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
         ·rcases oddGap64 (d) (-1) with stepO0|stepO0
          ·linarith only[A,C,E,G,I,Q9,U,a5,a8,b3,b8,bad62,c,d9,e7,h,n,plusex0,pluspolar62,stepO0,v,x,xrOdd]
          ·rcases oddGap64 (i) (0) with stepO1|stepO1
           ·rcases oddGap64 (4*d-1*z+i+y) (0) with stepO2|stepO2
            ·rcases oddGap64 (2*o+y) (1) with stepO3|stepO3
             ·rcases oddGap64 (o-2*P) (-1) with stepO4|stepO4
              ·linarith only[A,C,E,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,score62,stepO0,stepO1,stepO4,v]
              ·rcases oddGap64 (z-1*i-1*y-4*P) (0) with stepO5|stepO5
               ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO6|stepO6
                ·linarith only[A,C,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,score62,stepO1,stepO5,stepO6,v,x]
                ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (0) with stepO7|stepO7
                 ·rcases oddGap64 (s) (0) with stepO8|stepO8
                  ·linarith only[E,G,U,V,a5,bad62,c,d9,n,p,plusex0,score62,stepO1,stepO4,stepO8,v,x]
                  ·rcases oddGap64 (2*m+y-4*P-4*rB) (-2) with stepO9|stepO9
                   ·linarith only[A,E,G,U,V,W,a5,a8,b8,bad62,c,d9,n,p,plusex0,score62,stepO1,stepO4,stepO8,stepO9,v]
                   ·rcases oddGap64 (l) (0) with stepO10|stepO10
                    ·rcases oddGap64 (2*a-1*o+4*R-2*g+2*yr) (0) with stepO11|stepO11
                     ·rcases oddGap64 (3*z-3*i+2*m+y-4*P-4*rB) (1) with stepO12|stepO12
                      ·linarith only[E,G,L,U,a5,a8,b8,bad62,c,h,n,p,plusex0,stepO10,stepO12,stepO2,stepO4,stepO9,v,x,xrOdd]
                      ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO13|stepO13
                       ·rcases oddGap64 (8*R-4*g+4*yr+y) (-4) with stepO14|stepO14
                        ·linarith only[A,bad62,h,stepO1,stepO10,stepO13,stepO14,stepO3]
                        ·rcases oddGap64 (2*l+8*R-4*g+4*yr+y) (-4) with stepO15|stepO15
                         ·linarith only[bad62,h,stepO11,stepO13,stepO14,stepO15]
                         ·rcases oddGap64 (R+zz) (0) with stepO16|stepO16
                          ·rcases oddGap64 (w+zz-4*exc) (-2) with stepO17|stepO17
                           ·linarith only[A,E,G,I,U,V,a5,a8,b8,bad62,c,d9,n,p,pluspolar62,score62,stepO1,stepO11,stepO12,stepO17,stepO5,v,x,xrOdd]
                           ·rcases oddGap64 (5*s-12*exc) (4) with stepO18|stepO18
                            ·linarith only[V,a5,bad62,c,d9,p,score62,stepO1,stepO10,stepO16,stepO17,stepO18,stepO8,x]
                            ·rcases oddGap64 (π₀+2*y-8*P-14*rB+14*exc) (-9) with stepO19|stepO19
                             ·rcases oddGap64 (5*s-11*P-12*exc) (4) with stepO20|stepO20
                              ·linarith only[L,a5,b8,bad62,c,d9,h,stepO0,stepO10,stepO16,stepO17,stepO18,stepO19,stepO20,stepO3,stepO4,stepO9,xrOdd]
                              ·rcases oddGap64 (yr-2*zz) (0) with stepO21|stepO21
                               ·rcases oddGap64 (w+zz-4*P-4*exc) (-1) with stepO22|stepO22
                                ·rcases oddGap64 (k) (1) with stepO23|stepO23
                                 ·linarith only[E,V,a5,c,d9,h,pluspolar62,score62,stepO1,stepO11,stepO12,stepO15,stepO18,stepO2,stepO20,stepO21,stepO22,stepO23,stepO4,stepO7,stepO8,xrOdd]
                                 ·linarith only[E,G,I,L,U,a5,a8,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO10,stepO14,stepO16,stepO21,stepO23,stepO5,v,x]
                                ·linarith only[A,I,V,a5,a8,b8,bad62,c,d9,h,plusex0,score62,stepO10,stepO12,stepO16,stepO22,stepO5,stepO9,x,xrOdd]
                               ·linarith only[A,E,G,I,pluspolar62,stepO1,stepO11,stepO12,stepO14,stepO21,stepO5,stepO9,xrOdd]
                             ·linarith only[I,a5,a8,b8,bad62,c,h,n,stepO1,stepO10,stepO14,stepO16,stepO17,stepO18,stepO19,stepO2,stepO5,x,xrOdd]
                          ·linarith only[A,C,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,plusex0,score62,stepO10,stepO12,stepO16,stepO5,stepO9,v,x,xrOdd]
                       ·linarith only[A,C,E,G,I,U,a5,a8,b3,b8,c,plusex0,pluspolar62,stepO12,stepO13,stepO5,stepO9,v,x,xrOdd]
                     ·linarith only[A,E,G,I,L,U,a5,a8,b8,bad62,c,d9,h,n,plusex0,stepO11,stepO5,stepO8,stepO9,v,x,xrOdd]
                    ·linarith only[A,C,I,a8,b3,b8,n,pluspolar62,stepO1,stepO10,stepO2,stepO3,stepO5,stepO9,x,xrOdd]
                 ·linarith only[C,G,Q9,U,a5,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,stepO0,stepO2,stepO3,stepO6,stepO7,v,x,xrOdd]
               ·linarith only[A,C,E,G,U,V,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO5,v,x]
             ·linarith only[C,E,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO3,v,x]
            ·linarith only[C,E,G,I,Q9,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,score62,stepO1,stepO2,v,xrOdd]
           ·linarith only[C,E,G,Q9,U,a5,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,stepO0,stepO1,v,x,xrOdd]
       ·rcases c with c|c|c
        ·linarith only[C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x]
        ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
        ·rcases oddGap64 (T) (-1) with stepO0|stepO0
         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
          ·rcases oddGap64 (4*s-5*a+o+z-8*i+4*b-8*R-2*w+4*g-5*m-4*yr-2*P) (-1) with stepO2|stepO2
           ·linarith only[C,U4,V,W,a5,a7,a8,b3,b8,bad62,c,c3,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,stepO2,x]
           ·rcases oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (0) with stepO3|stepO3
            ·rcases oddGap64 (a) (1) with stepO4|stepO4
             ·rcases oddGap64 (l) (1) with stepO5|stepO5
              ·rcases oddGap64 (w) (-1) with stepO6|stepO6
               ·linarith only[C,U4,V,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,h3,plusex0,pluspolar62,q,q3,score62,stepO2,stepO6,x]
               ·rcases oddGap64 (i) (0) with stepO7|stepO7
                ·linarith only[C,U4,W,a7,a8,b3,b8,bad62,c,c3,h,h3,p,plusex0,pluspolar62,q,q3,score62,stepO0,stepO2,stepO4,stepO6,stepO7,x]
                ·linarith only[W,a7,a8,b8,bad62,c,c0,c1,c3,h,h3,p,plusex0,pluspolar62,q,q3,stepO4,stepO5,stepO6,stepO7,x]
              ·linarith only[C,V,W,a7,a8,b3,b8,bad62,c,c0,c1,c3,first63,h3,n,p,plusex0,pluspolar62,q,q3,stepO3,stepO4,stepO5,x]
             ·linarith only[C,V,W,a5,a7,a8,b3,b8,bad62,c,c1,c3,first63,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO2,stepO4,x]
            ·linarith only[bad62,first63,n,stepO1,stepO3]
          ·linarith only[C,U4,V,W,a5,a7,a8,b3,b8,bad62,c,c3,first63,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,stepO1,x]
         ·linarith only[C,U4,V,W,a5,a7,a8,b3,b8,bad62,c,c1,c3,d9,first63,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,x]
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·linarith only[A,C,I,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,c0,d9,n,old62,plusex0,pluspolar62,q3,v,x,xrOdd]
         ·linarith only[A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,j,n,old62,plusex0,q3,v,x,xrOdd]
         ·linarith only[C,L,Q9,U4,a5,a8,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,e2,n,p,plusex0,pluspolar62,v,x,xrOdd]
         ·linarith only[A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,first63,old62,plusex0,pluspolar62,q3,x,xrOdd]
         ·linarith only[A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,v,x,xrOdd]
       ·rcases c with c|c|c
        ·linarith only[C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,e2,n,p,plusex0,pluspolar62,q,q3,x,xrOdd]
        ·linarith only[L,Q9,U4,V,Xh,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,pluspolar62,x,xrOdd]
        ·linarith only[C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c0,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd]
     ·rcases c with c|c|c
      ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
      ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
      ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
       ·rcases oddGap64 (b) (0) with stepO1|stepO1
        ·rcases oddGap64 (g₁) (0) with stepO2|stepO2
         ·rcases oddGap64 (yy) (0) with stepO3|stepO3
          ·rcases oddGap64 (exc) (0) with stepO4|stepO4
           ·rcases oddGap64 (d+P) (0) with stepO5|stepO5
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO6|stepO6
             ·linarith only[bad62,h,n,stepO6]
             ·rcases oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (-1) with stepO7|stepO7
              ·linarith only[A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,h,h3,p,plusex0,score62,stepO6,stepO7,x]
              ·rcases oddGap64 (o) (-1) with stepO8|stepO8
               ·linarith only[A,C,E,G,I,V,a5,a8,b8,bad62,c,d9,e2,first63,plusex0,stepO6,stepO7,stepO8,x]
               ·rcases oddGap64 (s) (0) with stepO9|stepO9
                ·linarith only[C,E,G,M,V,a5,bad62,c,d9,e2,first63,n,p,plusex0,score62,stepO6,stepO8,stepO9,x]
                ·rcases oddGap64 (i) (0) with stepO10|stepO10
                 ·linarith only[A,C,E,G,I,V,a5,a8,b8,bad62,c,first63,h3,plusex0,stepO10,stepO6,stepO7,stepO9,x]
                 ·linarith only[C,E,G,V,a5,a8,b8,bad62,c,e2,first63,h3,plusex0,stepO10,stepO6,stepO7,stepO8,x]
            ·linarith only[A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO5]
           ·linarith only[A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,score62,stepO4,x]
          ·linarith only[A,C,E,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO3,x]
         ·linarith only[A,C,E,G,I,M,V,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO2,x]
        ·linarith only[A,C,E,G,I,M,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO1,x]
       ·linarith only[A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,p,plusex0,score62,stepO0,x]
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases U4 with U4|U4
      ·rcases C with C|C
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·linarith only[C,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v]
         ·linarith only[C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x]
         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO0|stepO0
          ·linarith only[bad62,h,n,stepO0]
          ·linarith only[C,F,Q9,U4,W,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,e7,h,old62,plusex0,pluspolar62,stepO0,v]
        ·rcases c with c|c|c
         ·linarith only[C,D,E,G,Q9,U,V,W,a0,a8,b3,b8,bad62,c,d9,e2,h,n,p,plusex0,pluspolar62,score62,v]
         ·linarith only[C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x]
         ·rcases oddGap64 (d) (-1) with stepO0|stepO0
          ·linarith only[D,e2,e7,pluspolar62,stepO0]
          ·linarith only[C,E,G,Q9,U,U4,W,a5,a8,b3,b8,bad62,c,c3,e2,h,n,old62,plusex0,pluspolar62,stepO0,v]
       ·rcases c with c|c|c
        ·linarith only[C,D,E,G,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,pluspolar62]
        ·linarith only[C,D,E,G,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62]
        ·linarith only[C,D,E,F,G,M,Q9,U4,V,W,a0,a5,a8,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62]
      ·rcases c with c|c|c
       ·linarith only[L,Q9,U4,a0,a5,bad62,c,c3,d9,e7,old62,plusex0,xrOdd]
       ·linarith only[L,Q9,U4,V,Xh,a0,a1,a5,bad62,c,c1,d9,first63,h,p,plusex0,xrOdd]
       ·rcases v with v|v
        ·linarith only[D,Q9,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,first63,n,p,plusex0,pluspolar62,q,score62,v,xrOdd]
        ·linarith only[D,E,G,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,n,p,plusex0,pluspolar62,q,score62,v,xrOdd]
     ·rcases C with C|C
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·linarith only[A,C,D,I,Q9,V,Xh,b1,b3,bad62,c,d9,e2,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd]
         ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·linarith only[D,Q9,V,a5,a8,b1,b8,bad62,c,d9,h3,j,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,v,x]
          ·linarith only[D,Q9,V,Xh,a5,a8,b1,b8,bad62,c,d9,h,h3,j,n,plusex0,pluspolar62,q,q3,stepO0,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,D,E,G,Q9,U,V,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd]
         ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
         ·rcases oddGap64 (P-1*exc) (-1) with stepO0|stepO0
          ·linarith only[C,D,E,G,Q9,U,V,a5,a8,b3,b8,bad62,c,d9,e2,h3,n,pluspolar62,q,score62,stepO0,v,x,xrOdd]
          ·rcases oddGap64 (T) (-1) with stepO1|stepO1
           ·rcases oddGap64 (i) (0) with stepO2|stepO2
            ·linarith only[D,E,G,U,V,a5,a8,b8,bad62,c,d9,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO2,v,x]
            ·linarith only[A,C,D,E,G,I,Q9,U,V,a5,a8,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,q,score62,stepO2,v,x,xrOdd]
           ·linarith only[C,D,E,G,Q9,U,V,a5,b3,bad62,c,d9,e2,h3,n,plusex0,pluspolar62,q,score62,stepO1,v,x,xrOdd]
       ·rcases c with c|c|c
        ·linarith only[C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x]
        ·linarith only[C,D,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h3,n,p,plusex0,pluspolar62,q,score62,x,xrOdd]
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·linarith only[C,D,M,Q9,V,W,a5,a7,a8,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q,q3,score62,stepO0,x]
         ·linarith only[C,D,F,Q9,V,a5,a7,a8,b3,b8,bad62,c,c0,c3,d9,first63,h3,n,plusex0,pluspolar62,q,q3,stepO0,x,xrOdd]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·rcases oddGap64 (s) (0) with stepO0|stepO0
        ·linarith only[A,C,E,G,I,M,Q9,V,a5,bad62,c,d9,first63,h3,n,plusex0,q,score62,stepO0,x,xrOdd]
        ·linarith only[C,D,E,G,M,Q9,V,a5,a8,b8,bad62,c,first63,h,h3,n,plusex0,pluspolar62,q,score62,stepO0,x,xrOdd]
    ·rcases Q9 with Q9|Q9
     ·rcases v with v|v
      ·rcases C with C|C
       ·rcases c with c|c|c
        ·linarith only[C,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v]
        ·linarith only[C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x]
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO0|stepO0
         ·linarith only[bad62,h,n,stepO0]
         ·linarith only[C,D,M,Q9,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,old62,plusex0,pluspolar62,q,stepO0,v]
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
        ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
        ·linarith only[A,C,D,E,G,I,M,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0]
      ·rcases c with c|c|c
       ·linarith only[A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v]
       ·linarith only[Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0]
       ·rcases U4 with U4|U4
        ·rcases B with B|B|B
         ·linarith only[A,B,E,F,G,I,Q9,U,U4,V,W,a0,a8,b8,bad62,c,d9,e2,h,n,p,plusex0,score62,v]
         ·linarith only[A,B,E,G,I,Q9,U,U4,V,W,a5,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,score62,v]
         ·linarith only[A,B,E,G,I,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,v,x]
        ·linarith only[A,E,G,I,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,score62,v,xrOdd]
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[A,C,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,h,n,old62,plusex0,q3,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases oddGap64 (i) (0) with stepO0|stepO0
           ·linarith only[C,M,U4,V,W,a8,b3,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,score62,stepO0,v,x]
           ·linarith only[C,M,Q9,a5,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,stepO0,v,x,xrOdd]
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases oddGap64 (i) (0) with stepO0|stepO0
           ·rcases oddGap64 (a) (0) with stepO1|stepO1
            ·linarith only[A,C,E,G,I,Q9,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,score62,stepO1,v,x,xrOdd]
            ·rcases oddGap64 (s) (0) with stepO2|stepO2
             ·linarith only[A,E,G,I,U,V,a5,bad62,c,d9,n,p,plusex0,score62,stepO0,stepO1,stepO2,v,x]
             ·rcases oddGap64 (l) (-1) with stepO3|stepO3
              ·linarith only[A,E,G,I,U,V,a5,a8,b8,bad62,c,h,h3,n,p,plusex0,score62,stepO0,stepO2,stepO3,v,x]
              ·rcases oddGap64 (R+zz) (-1) with stepO4|stepO4
               ·linarith only[A,E,G,I,U,V,a5,a8,b8,bad62,c,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO2,stepO4,v,x]
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
                ·linarith only[bad62,h,n,stepO5]
                ·rcases oddGap64 (T+g-1*uu+2*zz) (0) with stepO6|stepO6
                 ·rcases oddGap64 (T-1*uu+2*zz+2*P) (-1) with stepO7|stepO7
                  ·rcases oddGap64 (4*a-1*π₀-4*uu+8*zz+8*P) (0) with stepO8|stepO8
                   ·linarith only[C,E,G,U,V,a5,a8,b8,bad62,c,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO2,stepO4,stepO5,stepO8,v,x]
                   ·rcases oddGap64 (w+zz-3*exc) (-1) with stepO9|stepO9
                    ·rcases oddGap64 (k) (1) with stepO10|stepO10
                     ·linarith only[C,E,G,U,V,a5,a8,b8,bad62,c,d9,h3,p,score62,stepO0,stepO10,stepO2,stepO3,stepO4,stepO5,stepO7,stepO9,v]
                     ·linarith only[A,C,E,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h3,n,p,pluspolar62,score62,stepO10,stepO6,stepO8,stepO9,v]
                    ·linarith only[C,V,a5,a8,b3,b8,bad62,c,d9,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO5,stepO6,stepO8,stepO9,x]
                  ·linarith only[C,U,V,a5,a8,b8,bad62,c,d9,n,plusex0,score62,stepO0,stepO1,stepO2,stepO4,stepO5,stepO6,stepO7,v]
                 ·linarith only[A,C,I,U,V,a5,a8,b3,b8,bad62,c,d9,n,p,plusex0,pluspolar62,score62,stepO0,stepO1,stepO5,stepO6,v,x]
           ·linarith only[A,C,E,G,I,Q9,U,a5,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,stepO0,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x]
         ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
         ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO0|stepO0
          ·linarith only[C,V,W,Xh,a5,a7,a8,b8,bad62,c,c3,d9,first63,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,x]
          ·rcases oddGap64 (z+3*i+2*m-1*π₀) (0) with stepO1|stepO1
           ·rcases oddGap64 (s) (0) with stepO2|stepO2
            ·linarith only[U4,V,W,Xh,a5,a7,a8,b8,bad62,c,c3,d9,first63,h,p,plusex0,q,q3,score62,stepO2,x]
            ·rcases oddGap64 (i) (0) with stepO3|stepO3
             ·linarith only[C,U4,V,W,a7,a8,b3,b8,bad62,c,c3,first63,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO2,stepO3,x]
             ·linarith only[C,F,V,W,Xh,a7,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62,q,q3,stepO3,x]
           ·linarith only[C,V,W,Xh,a5,a7,b3,b8,bad62,c,c3,d9,first63,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO1,x]
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[A,C,D,I,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,c0,d9,n,old62,p,plusex0,pluspolar62,q3,v,x,xrOdd]
          ·linarith only[A,C,D,I,L,Q9,U4,V,Xh,a1,a5,a8,b1,b3,b8,bad62,c,c0,d9,e2,n,old62,plusex0,q3,v,x,xrOdd]
          ·linarith only[C,D,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,c0,d9,h,j,n,p,plusex0,pluspolar62,q3,v,x,xrOdd]
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,e2,n,p,plusex0,pluspolar62,v,x,xrOdd]
          ·linarith only[A,D,I,L,M,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,old62,plusex0,q3,x,xrOdd]
          ·linarith only[A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,e2,n,p,plusex0,pluspolar62,q,q3,x,xrOdd]
         ·linarith only[D,L,Q9,U4,V,Xh,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd]
         ·linarith only[C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,x,xrOdd]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·rcases oddGap64 (a) (1) with stepO0|stepO0
        ·rcases oddGap64 (rB-1*exc) (1) with stepO1|stepO1
         ·rcases oddGap64 (s) (0) with stepO2|stepO2
          ·linarith only[A,C,E,G,I,M,Q9,V,a5,bad62,c,d9,first63,h3,n,plusex0,q,score62,stepO2,x,xrOdd]
          ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO3|stepO3
           ·linarith only[bad62,h,n,stepO3]
           ·linarith only[A,C,E,G,I,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,plusex0,stepO2,stepO3,x,xrOdd]
         ·linarith only[A,C,E,G,I,M,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,q,score62,stepO1,x]
        ·linarith only[A,C,E,G,I,M,Q9,V,a5,a8,b8,bad62,c,first63,h,h3,n,plusex0,q,score62,stepO0,x,xrOdd]
  ·rcases c0 with c0|c0
   ·rcases C with C|C
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·linarith only[C,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62]
       ·linarith only[C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x]
       ·linarith only[C,Q9,U4,V,W,a8,b3,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62]
      ·rcases c with c|c|c
       ·linarith only[C,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62,x,xrOdd]
       ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
       ·rcases oddGap64 (b) (0) with stepO0|stepO0
        ·rcases oddGap64 (z) (0) with stepO1|stepO1
         ·linarith only[A,C,I,M,Q9,U4,V,a5,a8,b3,b8,bad62,c,c1,h,n,plusex0,pluspolar62,q,score62,stepO1,x,xrOdd]
         ·rcases oddGap64 (g₁) (0) with stepO2|stepO2
          ·rcases oddGap64 (i) (0) with stepO3|stepO3
           ·rcases oddGap64 (l) (-3) with stepO4|stepO4
            ·linarith only[A,C,I,M,Q9,V,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q,score62,stepO4,x,xrOdd]
            ·linarith only[A,C,I,M,U4,V,W,a8,b3,b8,bad62,c,h3,n,p,plusex0,pluspolar62,q,score62,stepO2,stepO3,stepO4,x]
           ·linarith only[A,C,I,M,Q9,a5,a8,b3,b8,bad62,c,c1,h,h3,n,plusex0,pluspolar62,q,stepO3,x,xrOdd]
          ·linarith only[C,M,Q9,V,a8,b3,b8,bad62,c,c1,d9,h,h3,n,p,plusex0,pluspolar62,score62,stepO2,x,xrOdd]
        ·linarith only[C,M,Q9,a5,a8,b3,b8,bad62,c,c1,d9,h,h3,n,p,plusex0,pluspolar62,score62,stepO0,x,xrOdd]
     ·rcases c with c|c|c
      ·linarith only[C,L,U4,V,a0,a8,b3,b8,bad62,c,c0,d9,e2,first63,n,p,plusex0,pluspolar62,x,xrOdd]
      ·linarith only[L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62,x,xrOdd]
      ·linarith only[C,L,U4,V,a0,a8,b3,b8,bad62,c,c0,d9,e2,first63,n,p,plusex0,pluspolar62,x,xrOdd]
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
       ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
       ·linarith only[A,C,E,G,I,Q9,U4,V,W,a8,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (3) with stepO0|stepO0
        ·linarith only[A,C,E,G,I,M,Q9,U4,V,a5,a8,b8,bad62,c,first63,h,n,plusex0,q,score62,stepO0,x,xrOdd]
        ·rcases oddGap64 (3*i+2*m-1*π₀) (-1) with stepO1|stepO1
         ·rcases oddGap64 (m-4*g₁-2*rB) (-3) with stepO2|stepO2
          ·linarith only[A,C,E,G,I,M,Q9,V,a8,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,score62,stepO2,x,xrOdd]
          ·rcases oddGap64 (T-1*P-2*exc) (-1) with stepO3|stepO3
           ·rcases oddGap64 (i) (0) with stepO4|stepO4
            ·linarith only[A,C,E,G,I,M,U4,V,W,a8,b8,bad62,c,d9,first63,h,h3,n,p,score62,stepO3,stepO4,x]
            ·linarith only[A,C,E,G,I,Q9,V,a8,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62,stepO4,x,xrOdd]
           ·linarith only[A,C,E,G,I,M,U4,V,W,a5,bad62,c,e2,first63,h,h3,n,plusex0,q,score62,stepO3,x]
         ·linarith only[A,C,E,G,I,M,Q9,V,a5,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,score62,stepO1,x,xrOdd]
     ·rcases c with c|c|c
      ·linarith only[A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd]
      ·linarith only[L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62,x,xrOdd]
      ·linarith only[A,C,E,G,I,L,U4,V,a0,a5,a8,b8,bad62,c,c0,d9,first63,n,p,plusex0,pluspolar62,x,xrOdd]
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases c with c|c|c
      ·linarith only[D,L,Q9,V,W,Xh,a0,bad62,c,d9,e2,first63,h,plusex0,pluspolar62,q]
      ·linarith only[Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0]
      ·rcases C with C|C
       ·linarith only[C,F,M,Q9,V,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62]
       ·linarith only[C,D,E,F,G,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c1,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62]
     ·rcases c with c|c|c
      ·linarith only[D,L,Q9,V,Xh,bad62,c,d9,e2,first63,h,plusex0,pluspolar62,q,x,xrOdd]
      ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
      ·linarith only[D,F,Q9,V,Xh,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,plusex0,pluspolar62,q,x,xrOdd]
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·linarith only[C,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62]
        ·linarith only[C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x]
        ·linarith only[C,F,M,Q9,U4,V,W,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62]
       ·rcases c with c|c|c
        ·linarith only[C,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62,x,xrOdd]
        ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
         ·rcases oddGap64 (s) (0) with stepO1|stepO1
          ·linarith only[C,M,Q9,V,a8,b3,b8,bad62,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62,stepO1,x,xrOdd]
          ·rcases oddGap64 (m) (0) with stepO2|stepO2
           ·linarith only[C,M,Q9,V,a5,a8,b3,b8,bad62,c,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO1,stepO2,x,xrOdd]
           ·linarith only[C,U4,V,W,a5,a8,b3,b8,bad62,c,first63,h,h3,n,plusex0,pluspolar62,stepO2,x]
         ·linarith only[C,M,Q9,V,a5,a8,b3,b8,bad62,c,d9,e2,first63,h3,p,plusex0,pluspolar62,score62,stepO0,x,xrOdd]
      ·rcases c with c|c|c
       ·linarith only[C,L,U4,V,a0,a5,a8,b3,b8,bad62,c,d9,first63,n,plusex0,pluspolar62,x,xrOdd]
       ·linarith only[D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd]
       ·linarith only[C,D,L,M,U4,a0,a5,a8,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,q,x,xrOdd]
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
        ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
        ·linarith only[A,C,D,E,G,I,M,Q9,U4,V,W,a5,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0]
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
        ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
        ·rcases oddGap64 (k-2*exc) (0) with stepO0|stepO0
         ·rcases oddGap64 (m-2*exc) (0) with stepO1|stepO1
          ·rcases oddGap64 (s) (0) with stepO2|stepO2
           ·linarith only[A,C,E,G,I,M,Q9,V,a5,bad62,c,d9,first63,h3,n,p,plusex0,score62,stepO2,x,xrOdd]
           ·linarith only[A,C,E,G,I,M,Q9,V,a5,a8,b8,bad62,c,first63,h,h3,n,p,score62,stepO1,stepO2,x,xrOdd]
          ·linarith only[A,C,E,G,I,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,stepO0,stepO1,x]
         ·linarith only[A,C,E,G,I,M,U4,V,W,a5,a8,b8,bad62,c,first63,h,h3,n,p,plusex0,score62,stepO0,x]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd]
       ·linarith only[D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd]
       ·linarith only[A,C,D,E,G,I,L,M,U4,a0,a5,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,x,xrOdd]
 ·rcases pluspolar62 with pluspolar62|pluspolar62
  ·rcases c0 with c0|c0
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases U4 with U4|U4
      ·rcases C with C|C
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·linarith only[C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v]
         ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
         ·linarith only[C,F,Q9,U4,W,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,n,old62,plusex0,pluspolar62,v,x]
        ·rcases c with c|c|c
         ·linarith only[C,D,E,F,G,Q9,U,V,W,a0,a8,b3,b8,bad62,c,d9,e2,h,n,p,plusex0,pluspolar62,score62,v]
         ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
         ·rcases oddGap64 (P) (0) with stepO0|stepO0
          ·linarith only[C,E,F,G,Q9,U,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,pluspolar62,stepO0,v]
          ·linarith only[C,D,E,F,G,U,V,Xh,a5,a8,b3,b8,bad62,c,d9,e2,h,n,plusex0,pluspolar62,score62,stepO0,v]
       ·rcases c with c|c|c
        ·linarith only[C,D,E,G,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,pluspolar62]
        ·linarith only[C,D,E,G,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62]
        ·linarith only[C,D,E,F,G,M,Q9,U4,V,W,a0,a5,a8,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62]
      ·rcases c with c|c|c
       ·linarith only[L,Q9,U4,a0,a5,bad62,c,c3,d9,e7,old62,plusex0,xrOdd]
       ·linarith only[L,Q9,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,pluspolar62,xrOdd]
       ·rcases v with v|v
        ·linarith only[D,F,U4,V,Xh,a0,a5,a8,b8,bad62,c,c0,c3,d9,h,n,old62,plusex0,pluspolar62,q,score62,v,xrOdd]
        ·linarith only[D,E,F,G,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,n,p,plusex0,pluspolar62,q,score62,v,xrOdd]
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[A,C,D,I,Q9,V,Xh,b1,b3,bad62,c,d9,e2,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases oddGap64 (m) (0) with stepO0|stepO0
           ·linarith only[D,F,Q9,V,Xh,a5,a8,b1,b8,bad62,c,d9,h3,j,n,plusex0,pluspolar62,q,q3,score62,stepO0,v,x,xrOdd]
           ·linarith only[D,F,Q9,V,Xh,a5,a8,b1,b8,bad62,c,d9,e7,h3,j,n,plusex0,pluspolar62,q,q3,score62,stepO0,v,xrOdd]
         ·rcases c with c|c|c
          ·linarith only[C,D,E,G,Q9,U,V,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases oddGap64 (i) (0) with stepO0|stepO0
           ·linarith only[D,E,F,G,U,V,a5,a8,b8,bad62,c,d9,e2,n,plusex0,pluspolar62,q,score62,stepO0,v,x]
           ·linarith only[D,F,Q9,a5,a8,b8,bad62,c,c3,d9,e7,h3,old62,plusex0,pluspolar62,q,stepO0,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x]
         ·linarith only[C,D,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h3,n,p,plusex0,pluspolar62,q,score62,x,xrOdd]
         ·rcases oddGap64 (m) (0) with stepO0|stepO0
          ·linarith only[C,D,F,Q9,V,a5,a7,a8,b3,b8,bad62,c,c3,d9,first63,h3,n,plusex0,pluspolar62,q,q3,score62,stepO0,x,xrOdd]
          ·linarith only[C,D,F,Q9,U4,V,a7,a8,b3,b8,bad62,c,c3,d9,e7,first63,h3,n,plusex0,pluspolar62,q,q3,score62,stepO0,xrOdd]
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[D,L,Q9,U4,V,Xh,a5,b1,bad62,c,d9,n,old62,p,plusex0,q3,v,x,xrOdd]
          ·linarith only[A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,j,n,old62,plusex0,q3,v,x,xrOdd]
          ·linarith only[D,F,L,Q9,U4,V,Xh,a5,a8,b8,bad62,c,c0,d9,n,plusex0,pluspolar62,q,score62,v,x,xrOdd]
         ·rcases c with c|c|c
          ·linarith only[C,D,E,F,G,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,e2,n,p,plusex0,pluspolar62,v,x,xrOdd]
          ·linarith only[A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,first63,old62,plusex0,pluspolar62,q3,x,xrOdd]
          ·linarith only[D,E,F,G,L,Q9,U,U4,V,Xh,a5,a8,b8,bad62,c,d9,n,plusex0,pluspolar62,q,score62,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,D,F,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,n,plusex0,pluspolar62,q,q3,x,xrOdd]
         ·linarith only[L,Q9,U4,V,Xh,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,pluspolar62,x,xrOdd]
         ·linarith only[C,D,F,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c0,c3,d9,n,plusex0,pluspolar62,q,q3,x,xrOdd]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·linarith only[C,D,E,F,G,M,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,q,score62,x,xrOdd]
    ·rcases Q9 with Q9|Q9
     ·rcases v with v|v
      ·rcases C with C|C
       ·rcases c with c|c|c
        ·linarith only[C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v]
        ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·linarith only[F,Q9,V,W,a0,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,score62,stepO0,v]
         ·linarith only[C,F,Q9,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,h,n,old62,plusex0,pluspolar62,stepO0,v]
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
        ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
        ·linarith only[C,D,E,F,G,Q9,V,W,a0,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,p,plusex0,pluspolar62,v]
      ·rcases c with c|c|c
       ·linarith only[A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v]
       ·linarith only[Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0]
       ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (0) with stepO0|stepO0
        ·rcases oddGap64 (H) (0) with stepO1|stepO1
         ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO2|stepO2
          ·linarith only[D,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO2,v]
          ·rcases oddGap64 (2*z+2*i+4*R-4*H-1*m+2*xr) (-1) with stepO3|stepO3
           ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b1,b8,bad62,c,c3,h,n,old62,p,plusex0,q,stepO1,stepO3,v]
           ·rcases oddGap64 (b) (0) with stepO4|stepO4
            ·rcases oddGap64 (g₁) (0) with stepO5|stepO5
             ·rcases oddGap64 (yy) (0) with stepO6|stepO6
              ·rcases oddGap64 (8*k-3*l-8*s+2*a+2*d+o-2*z+28*i-2*R+2*w+4*P+2*exc) (-2) with stepO7|stepO7
               ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO7,v]
               ·rcases oddGap64 (7*k-3*l-6*s-1*d+2*o+24*i-2*R+2*H+2*w+3*P) (0) with stepO8|stepO8
                ·rcases oddGap64 (rC) (0) with stepO9|stepO9
                 ·linarith only[D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO9,v]
                 ·rcases oddGap64 (i) (0) with stepO10|stepO10
                  ·linarith only[D,E,F,G,Q9,U,V,W,a0,a5,a8,b8,bad62,c,d9,h,n,old62,p,plusex0,score62,stepO1,stepO10,v]
                  ·rcases oddGap64 (exc) (0) with stepO11|stepO11
                   ·rcases oddGap64 (H) (-1) with stepO12|stepO12
                    ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,d9,h,n,old62,p,plusaug20,plusex0,q,stepO12,v]
                    ·rcases oddGap64 (a-1*z) (0) with stepO13|stepO13
                     ·rcases oddGap64 (d-1*P) (-1) with stepO14|stepO14
                      ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,stepO1,stepO14,v]
                      ·rcases oddGap64 (s+T+g₁) (-1) with stepO15|stepO15
                       ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO15,v]
                       ·rcases oddGap64 (w+yr-1*zz) (-1) with stepO16|stepO16
                        ·rcases oddGap64 (k+2*i-1*m) (0) with stepO17|stepO17
                         ·rcases oddGap64 (4*T+π₀) (-1) with stepO18|stepO18
                          ·rcases oddGap64 (4*i-1*e+4*m-1*π₀) (0) with stepO19|stepO19
                           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO20|stepO20
                            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO21|stepO21
                             ·linarith only[bad62,h,n,stepO21]
                             ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO22|stepO22
                              ·linarith only[bad62,h,stepO20,stepO22]
                              ·linarith only[stepO17,stepO21,stepO22,stepO7]
                            ·rcases oddGap64 (P) (1) with stepO21|stepO21
                             ·rcases oddGap64 (s) (3) with stepO22|stepO22
                              ·linarith only[D,E,G,Q9,U,V,W,Xh,a0,a8,b8,bad62,c,c3,d9,h,old62,plusex0,q,stepO1,stepO20,stepO22,v]
                              ·rcases oddGap64 (k-8*P) (-7) with stepO23|stepO23
                               ·linarith only[D,Q9,W,a7,a8,b8,c,h,plusaug20,q,stepO21,stepO22,stepO23,stepO3]
                               ·rcases oddGap64 (R+yr-1*zz) (-6) with stepO24|stepO24
                                ·rcases oddGap64 (s) (4) with stepO25|stepO25
                                 ·linarith only[D,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,old62,plusex0,q,stepO1,stepO23,stepO24,stepO25,v]
                                 ·linarith only[D,Q9,W,a0,a7,a8,b8,c,p,plusaug20,q,stepO11,stepO12,stepO21,stepO25,stepO3,stepO7,stepO8]
                                ·linarith only[D,E,G,Q9,U,W,a0,a7,a8,b8,c,h,p,plusaug20,plusex0,q,stepO20,stepO22,stepO24,stepO3,v]
                             ·linarith only[D,E,F,G,U,V,Xh,a5,a7,a8,b8,c,h,h3,p,plusaug20,plusex0,stepO12,stepO14,stepO20,stepO21,stepO3,stepO8,v]
                           ·linarith only[D,E,G,Q9,U,V,W,Xh,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO19,v]
                          ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO18,v]
                         ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,n,old62,p,plusex0,q,stepO1,stepO17,v]
                        ·linarith only[D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO16]
                     ·linarith only[D,E,G,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,c3,n,old62,p,plusex0,q,stepO1,stepO13,stepO3,v]
                   ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,q,stepO1,stepO11,v]
                ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,p,plusex0,q,stepO1,stepO8,v]
              ·linarith only[D,E,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO6,v]
             ·linarith only[D,E,F,G,Q9,U,V,W,Xh,a0,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,stepO5,v]
            ·linarith only[D,E,G,Q9,U,W,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,q,score62,stepO4,v]
         ·linarith only[A,D,E,G,I,Q9,U,V,W,a0,a5,a8,b8,bad62,c,c3,d9,e2,h,n,p,plusex0,score62,stepO1,v]
        ·linarith only[E,G,Q9,U,V,W,Xh,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,score62,stepO0,v]
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[A,C,F,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,first63,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases B with B|B|B
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO1|stepO1
             ·linarith only[A,B,C,F,I,U4,W,a8,b1,b3,b8,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO1,v,x]
             ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO2|stepO2
              ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO3|stepO3
               ·linarith only[bad62,h,stepO0,stepO3]
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO4|stepO4
                ·linarith only[bad62,h,n,stepO4]
                ·rcases oddGap64 (w+uu+rB) (0) with stepO5|stepO5
                 ·rcases oddGap64 (d) (-1) with stepO6|stepO6
                  ·linarith only[A,C,F,I,U4,W,a8,b3,b8,c,c0,d9,h,h3,plusex0,pluspolar62,stepO4,stepO6,v,x]
                  ·rcases oddGap64 (z) (0) with stepO7|stepO7
                   ·linarith only[A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,j,plusex0,pluspolar62,q,q3,stepO4,stepO7,v,x]
                   ·rcases oddGap64 (exc) (0) with stepO8|stepO8
                    ·rcases oddGap64 (d) (0) with stepO9|stepO9
                     ·rcases oddGap64 (P) (0) with stepO10|stepO10
                      ·rcases oddGap64 (yr-1*uu) (0) with stepO11|stepO11
                       ·rcases oddGap64 (k-1*m) (0) with stepO12|stepO12
                        ·rcases oddGap64 (4*T+π₀) (-1) with stepO13|stepO13
                         ·rcases oddGap64 (4*m-1*π₀) (0) with stepO14|stepO14
                          ·rcases oddGap64 (R-1*g₁) (0) with stepO15|stepO15
                           ·rcases oddGap64 (H) (0) with stepO16|stepO16
                            ·rcases oddGap64 (xr) (-2) with stepO17|stepO17
                             ·linarith only[A,B,C,F,I,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,stepO15,stepO17,stepO4,v,x]
                             ·rcases oddGap64 (R-1*g₁-1*rB) (-2) with stepO18|stepO18
                              ·linarith only[A,B,C,F,I,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q3,stepO10,stepO18,stepO4,stepO6,v]
                              ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (0) with stepO19|stepO19
                               ·rcases oddGap64 (a) (1) with stepO20|stepO20
                                ·linarith only[B,C,F,U4,W,a8,b3,b8,c,h,plusex0,stepO18,stepO19,stepO20,stepO4,v,x]
                                ·linarith only[B,F,a7,c0,stepO1,stepO10,stepO11,stepO12,stepO13,stepO14,stepO16,stepO17,stepO18,stepO2,stepO20,stepO5,stepO7,stepO8,stepO9,xrOdd]
                               ·linarith only[B,F,a7,d9,stepO1,stepO10,stepO11,stepO12,stepO13,stepO14,stepO16,stepO17,stepO18,stepO19,stepO2,stepO5,stepO7,stepO8,stepO9,xrOdd]
                            ·linarith only[A,B,C,F,I,a8,b1,b3,b8,c,c0,h,h3,plusex0,pluspolar62,q3,stepO10,stepO15,stepO16,stepO4,stepO6,v,xrOdd]
                           ·rcases oddGap64 (l-2*g₁) (3) with stepO16|stepO16
                            ·rcases oddGap64 (s-3*g₁) (4) with stepO17|stepO17
                             ·linarith only[A,B,C,F,I,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,q,stepO15,stepO17,stepO4,v,x]
                             ·rcases oddGap64 (a) (3) with stepO18|stepO18
                              ·linarith only[B,F,U4,W,a8,b8,c,h,stepO17,stepO18]
                              ·linarith only[A,F,I,L,W,a8,b8,c,c0,h3,plusex0,q,stepO16,stepO18,stepO3,stepO4,v,x]
                            ·linarith only[A,B,C,F,I,U4,W,a8,b3,b8,c,c0,h,h3,n,plusex0,pluspolar62,q,stepO16,stepO4,v,x]
                          ·linarith only[A,C,I,L,U4,W,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO14,stepO4,v,x]
                         ·linarith only[A,B,C,F,I,U4,W,a8,b1,b3,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO13,stepO4,v,x]
                        ·linarith only[L,bad62,n,stepO0,stepO12]
                       ·linarith only[A,B,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO11,stepO4,v,x]
                      ·linarith only[A,C,F,I,U4,W,a8,b3,b8,c,c0,d9,h,h3,plusex0,pluspolar62,stepO10,stepO4,v]
                     ·linarith only[A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO4,stepO9,v]
                    ·linarith only[A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,pluspolar62,q,q3,stepO4,stepO8,v,x]
                 ·linarith only[A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO4,stepO5,x]
              ·linarith only[A,B,C,F,I,U4,W,a8,b1,b8,bad62,c,c0,h,h3,j,n,plusex0,pluspolar62,q,q3,stepO2,v,x]
            ·linarith only[A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO0,v,x]
           ·rcases oddGap64 (H) (0) with stepO0|stepO0
            ·rcases oddGap64 (o) (0) with stepO1|stepO1
             ·rcases oddGap64 (P+rB-2*exc) (0) with stepO2|stepO2
              ·linarith only[B,D,U4,a8,b8,bad62,c,c3,d9,h,h3,old62,stepO0,stepO1,stepO2,x]
              ·rcases oddGap64 (z) (0) with stepO3|stepO3
               ·linarith only[B,D,Q9,U4,W,a8,b8,bad62,c,c3,h,old62,plusex0,q,stepO0,stepO3,x]
               ·rcases oddGap64 (i) (0) with stepO4|stepO4
                ·linarith only[B,F,U4,W,a8,b8,bad62,c,h,h3,old62,plusex0,stepO0,stepO4,x]
                ·rcases oddGap64 (exc) (0) with stepO5|stepO5
                 ·rcases oddGap64 (H) (-1) with stepO6|stepO6
                  ·linarith only[B,D,U4,W,a8,b8,bad62,c,d9,h,h3,old62,plusaug20,plusex0,q,stepO6,x]
                  ·rcases oddGap64 (o) (-1) with stepO7|stepO7
                   ·linarith only[A,I,d9,plusaug20,stepO3,stepO7]
                   ·rcases oddGap64 (7*k-3*l-6*s-1*d+2*o+24*i-2*R+2*H+2*w+3*P) (0) with stepO8|stepO8
                    ·rcases oddGap64 (P) (0) with stepO9|stepO9
                     ·rcases oddGap64 (s+T+g₁) (-1) with stepO10|stepO10
                      ·linarith only[B,D,U4,W,a8,b8,bad62,c3,d9,h,h3,old62,plusex0,stepO0,stepO1,stepO10,x]
                      ·rcases oddGap64 (k+2*i-1*m) (0) with stepO11|stepO11
                       ·rcases oddGap64 (k-2*a-4*g₁-2*rB) (-5) with stepO12|stepO12
                        ·linarith only[B,D,Q9,W,a8,b8,bad62,c,c3,h,h3,old62,plusex0,stepO0,stepO1,stepO12,x]
                        ·rcases oddGap64 (3*l+8*s-2*a-2*d-1*o+2*z-12*i+2*R-2*w-8*m-4*P-2*exc) (1) with stepO13|stepO13
                         ·rcases oddGap64 (T) (-4) with stepO14|stepO14
                          ·rcases oddGap64 (s+2*y-2*g₁+6*P-1*exc) (6) with stepO15|stepO15
                           ·rcases oddGap64 (a) (1) with stepO16|stepO16
                            ·linarith only[B,D,U4,W,a8,b8,h,p,plusaug20,stepO1,stepO14,stepO16]
                            ·linarith only[A,B,bad62,h3,old62,q,stepO0,stepO1,stepO12,stepO15,stepO16,xrOdd]
                           ·linarith only[A,B,D,I,U4,W,a8,b8,c,h,p,plusaug20,plusex0,stepO1,stepO15,stepO9]
                          ·rcases oddGap64 (T) (-3) with stepO15|stepO15
                           ·rcases oddGap64 (a) (1) with stepO16|stepO16
                            ·linarith only[B,U4,W,h,p,plusaug20,stepO1,stepO10,stepO13,stepO15,stepO16,stepO3,stepO5,stepO6,stepO8,stepO9]
                            ·linarith only[B,a5,bad62,c,h3,old62,plusex0,stepO0,stepO12,stepO14,stepO16,stepO4,x,xrOdd]
                           ·linarith only[B,Q9,a5,bad62,c,d9,h3,old62,plusex0,stepO0,stepO15,stepO4,x,xrOdd]
                         ·linarith only[B,D,U4,W,a8,b8,c,c3,d9,h3,old62,plusex0,stepO0,stepO1,stepO11,stepO13,x]
                       ·linarith only[B,D,U4,W,a8,b8,bad62,c,c3,d9,h3,old62,plusex0,stepO0,stepO1,stepO11,x]
                     ·linarith only[B,D,Q9,U4,W,a8,b8,bad62,c,c3,h,h3,old62,plusex0,stepO0,stepO7,stepO9]
                    ·linarith only[B,D,U4,W,a8,b8,bad62,c,c3,d9,h,h3,plusex0,q,stepO0,stepO8,x]
                 ·linarith only[A,B,D,I,Q9,U4,W,a8,b8,bad62,c,c3,h,h3,old62,stepO0,stepO2,stepO5]
             ·linarith only[B,D,Q9,U4,W,a8,b8,bad62,c,c3,h,h3,old62,plusex0,q,stepO0,stepO1]
            ·linarith only[A,B,C,F,I,M,U4,V,W,a8,b3,b8,bad62,c,c3,h,h3,n,p,plusex0,q,score62,stepO0,v,x]
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO1|stepO1
             ·rcases oddGap64 (3*k-11*m+2*π₀) (-1) with stepO2|stepO2
              ·linarith only[B,C,L,U4,W,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO2,v,x]
              ·rcases oddGap64 (w+uu+rB) (0) with stepO3|stepO3
               ·rcases oddGap64 (d-1*R+T+g-1*uu+2*g₁) (0) with stepO4|stepO4
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
                 ·linarith only[bad62,h,n,stepO5]
                 ·rcases oddGap64 (i) (0) with stepO6|stepO6
                  ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO7|stepO7
                   ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO7,v,x]
                   ·rcases oddGap64 (z) (0) with stepO8|stepO8
                    ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c0,h,plusex0,pluspolar62,stepO1,stepO8,v,x]
                    ·rcases oddGap64 (d-1*R+T+g-1*uu+2*g₁) (-1) with stepO9|stepO9
                     ·linarith only[B,C,F,L,U4,W,a8,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO9,v,x]
                     ·rcases oddGap64 (exc) (0) with stepO10|stepO10
                      ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO11|stepO11
                       ·linarith only[bad62,h,stepO0,stepO11]
                       ·rcases oddGap64 (e) (0) with stepO12|stepO12
                        ·rcases oddGap64 (d+P) (0) with stepO13|stepO13
                         ·rcases oddGap64 (yr-1*uu) (0) with stepO14|stepO14
                          ·rcases oddGap64 (k+2*i-1*m) (0) with stepO15|stepO15
                           ·rcases oddGap64 (4*T+π₀) (-1) with stepO16|stepO16
                            ·rcases oddGap64 (a+d-1*o+R-1*g+2*g₁) (0) with stepO17|stepO17
                             ·rcases oddGap64 (w) (-1) with stepO18|stepO18
                              ·rcases oddGap64 (s-3*g₁) (0) with stepO19|stepO19
                               ·rcases oddGap64 (R-1*g₁) (-1) with stepO20|stepO20
                                ·rcases oddGap64 (w) (-2) with stepO21|stepO21
                                 ·linarith only[B,C,F,L,W,a8,b3,b8,c0,d9,h3,plusex0,pluspolar62,stepO1,stepO21,v,x]
                                 ·linarith only[F,a8,b8,e7,pluspolar62,stepO19,stepO20,stepO21,stepO3,stepO4,stepO5,stepO6,stepO7,xrOdd]
                                ·linarith only[B,C,F,L,W,a8,b3,b8,d9,plusex0,stepO1,stepO18,stepO19,stepO20,stepO5,stepO8,v,x]
                               ·linarith only[B,C,F,L,W,a8,b3,b8,c0,h3,plusex0,pluspolar62,stepO0,stepO1,stepO18,stepO19,v,x]
                              ·rcases oddGap64 (R-1*g₁) (-1) with stepO19|stepO19
                               ·linarith only[B,C,F,L,a8,b3,b8,c0,h3,plusex0,pluspolar62,stepO1,stepO18,stepO19,x]
                               ·rcases oddGap64 (m-4*g₁) (2) with stepO20|stepO20
                                ·rcases oddGap64 (l+2*yr-2*g₁+3*P) (-2) with stepO21|stepO21
                                 ·linarith only[C,D,F,U4,W,a8,b8,e7,h,h3,plusex0,q,stepO1,stepO11,stepO17,stepO21,stepO4,stepO6,v,x]
                                 ·rcases oddGap64 (4*s+6*uu-12*g₁+P+rB-1*exc) (2) with stepO22|stepO22
                                  ·linarith only[F,U4,W,a8,b8,e7,h,n,stepO10,stepO13,stepO14,stepO17,stepO18,stepO21,stepO22,stepO3,stepO4,stepO5,stepO6,stepO7,stepO8]
                                  ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO23|stepO23
                                   ·linarith only[B,D,stepO0,stepO10,stepO12,stepO13,stepO14,stepO15,stepO16,stepO17,stepO19,stepO2,stepO20,stepO22,stepO23,stepO3,stepO7,stepO8,stepO9,xrOdd]
                                   ·linarith only[B,C,D,F,L,W,a8,b3,b8,c0,h3,n,plusex0,stepO0,stepO1,stepO21,stepO22,stepO23,v,x]
                                ·linarith only[C,D,L,W,a8,b3,b8,h3,plusex0,q,stepO1,stepO12,stepO13,stepO19,stepO20,stepO4,v]
                             ·linarith only[B,C,F,L,U4,W,a8,b8,h,h3,plusex0,pluspolar62,stepO1,stepO17,stepO4,v,x]
                            ·linarith only[B,C,F,L,U4,W,a8,b3,c0,h,h3,plusex0,pluspolar62,stepO1,stepO16,v,x]
                           ·linarith only[bad62,n,stepO0,stepO15]
                          ·linarith only[B,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO14,v,x]
                         ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO13,v]
                        ·linarith only[a8,bad62,n,stepO0,stepO12,stepO2,stepO6]
                      ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c0,h,h3,pluspolar62,stepO1,stepO10,v,x]
                  ·linarith only[B,C,D,F,W,a8,b3,b8,c0,d9,h3,plusex0,pluspolar62,q,stepO1,stepO6,v,x]
                ·linarith only[B,C,F,L,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,stepO1,stepO4,v,x]
               ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO3,x]
             ·linarith only[bad62,c,h,n,stepO1]
            ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c,c0,h,h3,plusex0,pluspolar62,stepO0,v,x]
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases oddGap64 (s+T+g₁) (-1) with stepO0|stepO0
           ·linarith only[A,C,D,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c3,d9,h,h3,n,old62,plusex0,pluspolar62,score62,stepO0,v,x]
           ·rcases oddGap64 (k+2*i-1*m) (0) with stepO1|stepO1
            ·rcases oddGap64 (d) (-1) with stepO2|stepO2
             ·rcases oddGap64 (i) (0) with stepO3|stepO3
              ·linarith only[A,C,D,E,F,G,I,U,V,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO2,stepO3,v,x]
              ·linarith only[C,D,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,stepO2,stepO3,v,x]
             ·rcases oddGap64 (d) (0) with stepO3|stepO3
              ·rcases oddGap64 (i) (0) with stepO4|stepO4
               ·rcases oddGap64 (2*R-1*T-2*g+uu-2*P) (-2) with stepO5|stepO5
                ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO4,stepO5,v]
                ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO6|stepO6
                 ·linarith only[A,C,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,p,plusex0,pluspolar62,score62,stepO4,stepO6,v,x]
                 ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO7|stepO7
                  ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,d9,h,h3,n,p,plusex0,pluspolar62,score62,stepO4,stepO7,v,x]
                  ·rcases oddGap64 (a) (1) with stepO8|stepO8
                   ·rcases oddGap64 (g₁+5*P-1*exc) (0) with stepO9|stepO9
                    ·linarith only[E,F,G,U,U4,V,W,a8,b8,bad62,c,h,h3,n,p,plusex0,q,score62,stepO4,stepO9,v,x]
                    ·rcases oddGap64 (e+y+4*P) (1) with stepO10|stepO10
                     ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (4) with stepO11|stepO11
                      ·rcases oddGap64 (s-2*g₁+6*P-1*exc) (1) with stepO12|stepO12
                       ·rcases oddGap64 (i+y) (0) with stepO13|stepO13
                        ·linarith only[A,C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO12,stepO13,stepO2,stepO4,stepO9,v]
                        ·linarith only[C,E,F,G,I,U,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO10,stepO12,stepO13,stepO2,stepO9,v]
                       ·linarith only[C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO12,stepO2,stepO4,stepO5,stepO8,v]
                      ·linarith only[C,E,F,G,U,V,W,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO11,stepO2,stepO4,stepO5,stepO9,v]
                     ·linarith only[C,E,G,I,U,U4,V,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO10,stepO2,stepO4,stepO5,stepO7,stepO9,v]
                   ·linarith only[A,C,D,E,F,G,I,U,V,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,score62,stepO4,stepO5,stepO8,v,x]
               ·rcases oddGap64 (a) (1) with stepO5|stepO5
                ·rcases oddGap64 (T+4*g₁-1*P) (-3) with stepO6|stepO6
                 ·linarith only[C,D,E,G,U,U4,W,a8,b3,b8,bad62,c,c3,h,h3,n,old62,plusex0,pluspolar62,q,stepO3,stepO5,stepO6,v]
                 ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO7|stepO7
                  ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO8|stepO8
                   ·linarith only[C,D,E,F,G,U,a8,b8,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO4,stepO8,v,x]
                   ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (0) with stepO9|stepO9
                    ·rcases oddGap64 (m-4*g₁-2*P) (0) with stepO10|stepO10
                     ·linarith only[C,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,n,old62,plusex0,pluspolar62,stepO10,stepO2,stepO4,v]
                     ·rcases oddGap64 (π₀-16*g₁+4*P) (6) with stepO11|stepO11
                      ·linarith only[C,E,G,U,b3,b8,bad62,c,c3,d9,h,n,old62,plusex0,pluspolar62,q,stepO10,stepO11,stepO4,v,x]
                      ·rcases oddGap64 (k-4*g₁-10*P) (-2) with stepO12|stepO12
                       ·linarith only[C,E,G,U,b3,bad62,c,c3,d9,h,n,old62,plusex0,pluspolar62,stepO10,stepO12,stepO2,stepO4,stepO6,v]
                       ·rcases oddGap64 (28*P-1*exc) (0) with stepO13|stepO13
                        ·rcases oddGap64 (8*k-3*l-8*s+2*a+2*d+o-2*z+28*i-2*R+2*w+4*P+2*exc) (-2) with stepO14|stepO14
                         ·linarith only[C,D,E,G,U,a8,b3,b8,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO11,stepO14,stepO4,v,x]
                         ·rcases oddGap64 (4*T+π₀) (-1) with stepO15|stepO15
                          ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO16|stepO16
                           ·linarith only[bad62,h,stepO16,stepO7]
                           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO17|stepO17
                            ·linarith only[bad62,h,n,stepO17]
                            ·linarith only[stepO1,stepO14,stepO16,stepO17]
                          ·linarith only[C,D,E,G,U,a8,b3,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO11,stepO15,stepO4,v,x]
                        ·linarith only[C,E,G,U,b3,bad62,c,c3,d9,n,old62,plusex0,pluspolar62,stepO1,stepO12,stepO13,stepO2,stepO4,stepO6,v]
                    ·linarith only[C,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO4,stepO9,v,x]
                  ·linarith only[C,D,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,h3,old62,plusex0,pluspolar62,q,stepO4,stepO7,v,x]
                ·linarith only[C,D,E,F,G,U,a8,b3,b8,bad62,c,c3,h,h3,n,old62,plusex0,pluspolar62,q,stepO4,stepO5,v,x]
              ·linarith only[C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,q,score62,stepO3,v]
            ·linarith only[A,C,D,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,c3,d9,h3,n,old62,plusex0,pluspolar62,score62,stepO1,v,x]
        ·rcases c with c|c|c
         ·linarith only[C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x]
         ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
         ·rcases b0 with b0|b0
          ·rcases oddGap64 (o) (0) with stepO0|stepO0
           ·linarith only[C,F,L,Q9,U4,V,W,a7,a8,b0,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q,q3,score62,stepO0,x]
           ·rcases oddGap64 (i) (0) with stepO1|stepO1
            ·linarith only[C,F,M,U4,V,W,Xh,a0,a7,a8,b0,b3,b8,bad62,c,c3,d9,n,plusex0,pluspolar62,q,q3,score62,stepO0,stepO1]
            ·linarith only[C,F,M,Q9,V,W,Xh,a7,a8,b0,b3,b8,bad62,c,c0,c3,d9,h3,n,plusex0,pluspolar62,q,q3,stepO1,x]
          ·rcases v with v|v
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·linarith only[A,C,F,I,M,W,a0,a7,a8,b3,b8,bad62,c,c0,c3,d9,e7,h,n,plusex0,pluspolar62,q3,stepO0,x]
            ·rcases oddGap64 (i) (0) with stepO1|stepO1
             ·rcases oddGap64 (d) (0) with stepO2|stepO2
              ·rcases oddGap64 (H) (0) with stepO3|stepO3
               ·linarith only[A,C,F,M,U4,W,a7,a8,b0,b3,b8,bad62,c,d9,h,h9,n,plusex0,pluspolar62,q,q3,stepO1,stepO3,x]
               ·rcases oddGap64 (P) (0) with stepO4|stepO4
                ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO5|stepO5
                 ·rcases oddGap64 (yr-1*uu) (0) with stepO6|stepO6
                  ·rcases oddGap64 (k-1*m) (0) with stepO7|stepO7
                   ·rcases oddGap64 (s+T+g₁) (-1) with stepO8|stepO8
                    ·linarith only[A,C,F,U4,W,a8,b0,b3,b8,bad62,h,h3,n,plusex0,pluspolar62,stepO1,stepO8,v,x]
                    ·rcases oddGap64 (yr) (-1) with stepO9|stepO9
                     ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO10|stepO10
                      ·rcases oddGap64 (yr) (-2) with stepO11|stepO11
                       ·linarith only[C,F,L,W,a7,a8,b3,b8,c3,pluspolar62,q,q3,stepO11,stepO7,x]
                       ·rcases oddGap64 (e) (0) with stepO12|stepO12
                        ·rcases oddGap64 (xr) (1) with stepO13|stepO13
                         ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO14|stepO14
                          ·linarith only[A,D,I,U4,W,b1,bad62,c,h,h3,n,plusex0,q,stepO1,stepO11,stepO12,stepO13,stepO14,stepO3,stepO5,stepO6,v,x]
                          ·linarith only[C,F,L,W,a7,a8,b3,b8,c3,q,q3,stepO14,stepO7,stepO9,x]
                         ·linarith only[C,F,L,a7,a8,b3,b8,c3,pluspolar62,stepO13,stepO7,stepO9]
                        ·linarith only[A,C,I,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,plusex0,pluspolar62,q,stepO1,stepO12,stepO9,v,x]
                      ·linarith only[A,C,D,F,I,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,q,stepO1,stepO10,stepO9,v,x]
                     ·rcases oddGap64 (yr) (0) with stepO10|stepO10
                      ·rcases oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (1) with stepO11|stepO11
                       ·rcases oddGap64 (o) (0) with stepO12|stepO12
                        ·rcases oddGap64 (a+d-1*o+R-1*g+2*g₁) (0) with stepO13|stepO13
                         ·linarith only[A,C,F,I,U4,W,a8,b3,b8,h,stepO0,stepO1,stepO10,stepO12,stepO13]
                         ·linarith only[A,F,I,L,M,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO0,stepO11,stepO13,stepO5,stepO6,stepO9,x]
                        ·linarith only[F,L,W,b0,bad62,c,c0,d9,h,h3,h9,n,plusex0,stepO11,stepO12,stepO2,stepO5,stepO6,stepO9,v]
                       ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (2) with stepO12|stepO12
                        ·rcases oddGap64 (o+z-1*i+e-1*m+4*g₁) (2) with stepO13|stepO13
                         ·rcases oddGap64 (R-1*g₁) (-1) with stepO14|stepO14
                          ·linarith only[A,C,F,M,a8,b0,b3,b8,bad62,c,h,n,plusex0,pluspolar62,stepO1,stepO11,stepO13,stepO14,stepO2,stepO4]
                          ·linarith only[A,C,I,L,M,U4,W,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,q,stepO11,stepO14,stepO9,x]
                         ·linarith only[C,F,L,M,a8,b0,b3,b8,bad62,c,d9,h,h3,h9,n,plusex0,stepO0,stepO12,stepO13,stepO9]
                        ·linarith only[A,C,F,L,W,a8,b0,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,q,stepO12,v]
                      ·linarith only[A,C,F,M,U4,W,a8,b0,b3,b8,bad62,c,c0,d9,h,n,plusex0,stepO1,stepO10]
                   ·linarith only[A,C,F,L,U4,W,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO7,v,x]
                  ·linarith only[A,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO1,stepO6,v,x]
                 ·linarith only[A,C,D,F,I,M,U4,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO1,stepO5,v,x]
                ·linarith only[A,C,F,I,L,M,U4,W,a7,a8,b3,b8,bad62,c,c0,c3,h,h3,n,plusex0,pluspolar62,q3,stepO0,stepO4]
              ·linarith only[C,F,L,M,U4,W,a7,a8,b3,b8,bad62,c,c0,c3,h,h3,n,p,plusex0,pluspolar62,q,q3,stepO2]
             ·linarith only[C,F,M,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,h,h3,n,p,plusex0,pluspolar62,q,q3,stepO1,x]
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·linarith only[A,C,E,F,G,I,M,U,U4,V,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,h,n,plusex0,pluspolar62,q3,score62,stepO0,v,x]
            ·rcases oddGap64 (i) (0) with stepO1|stepO1
             ·rcases oddGap64 (R-1*g+zz-2*P) (-1) with stepO2|stepO2
              ·rcases oddGap64 (2*R-1*T-2*g+uu-2*P) (-2) with stepO3|stepO3
               ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO1,stepO3,v]
               ·rcases oddGap64 (4*d+i+y) (1) with stepO4|stepO4
                ·rcases oddGap64 (i-2*yy+2*R-2*g+2*zz+y) (-1) with stepO5|stepO5
                 ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO6|stepO6
                  ·linarith only[A,C,F,I,M,U4,W,a7,a8,b8,bad62,c,c3,d9,h,h3,n,plusex0,pluspolar62,q,q3,stepO6,x]
                  ·rcases oddGap64 (i+4*R-2*T-4*g+2*uu+y) (-1) with stepO7|stepO7
                   ·rcases oddGap64 (z-1*i-1*y-4*P) (-1) with stepO8|stepO8
                    ·linarith only[C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,h,n,p,plusex0,pluspolar62,score62,stepO0,stepO1,stepO3,stepO5,stepO7,stepO8,v]
                    ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO9|stepO9
                     ·rcases oddGap64 (y+4*P) (0) with stepO10|stepO10
                      ·linarith only[A,C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO10,stepO2,v,x]
                      ·rcases oddGap64 (i+4*P) (0) with stepO11|stepO11
                       ·rcases oddGap64 (i+4*R-2*T-4*g+2*uu+y) (-2) with stepO12|stepO12
                        ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO10,stepO12,stepO3,v]
                        ·rcases oddGap64 (z+i+4*R-2*T-4*g+2*uu+y) (-1) with stepO13|stepO13
                         ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,h,n,plusex0,pluspolar62,score62,stepO10,stepO12,stepO13,stepO2,stepO8,v]
                         ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (0) with stepO14|stepO14
                          ·rcases oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (-1) with stepO15|stepO15
                           ·linarith only[A,bad62,h,h3,stepO14,stepO15,stepO7,stepO9]
                           ·rcases oddGap64 (4*d-1*z+i+y) (-1) with stepO16|stepO16
                            ·linarith only[A,C,E,F,G,U,U4,V,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO0,stepO10,stepO11,stepO12,stepO16,stepO2,v]
                            ·rcases oddGap64 (b) (0) with stepO17|stepO17
                             ·rcases oddGap64 (rB) (0) with stepO18|stepO18
                              ·linarith only[A,C,E,F,G,I,U,U4,V,a8,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO18,v]
                              ·rcases oddGap64 (rC) (0) with stepO19|stepO19
                               ·linarith only[C,E,F,G,I,U4,V,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO19,stepO6,v]
                               ·rcases oddGap64 (exc) (0) with stepO20|stepO20
                                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO21|stepO21
                                 ·linarith only[bad62,h,n,stepO21]
                                 ·rcases oddGap64 (g₁) (0) with stepO22|stepO22
                                  ·linarith only[A,E,G,I,M,U,U4,V,W,a7,bad62,c,c3,d9,h3,n,plusex0,q3,score62,stepO1,stepO10,stepO22,stepO4,v]
                                  ·linarith only[C,E,F,G,I,U,U4,W,a8,b3,b8,c,d9,h,plusex0,pluspolar62,stepO10,stepO12,stepO21,stepO22,v,x]
                                ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,d9,h,h3,n,pluspolar62,score62,stepO1,stepO10,stepO12,stepO20,v]
                             ·linarith only[C,E,F,G,I,U,U4,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO17,stepO6,v]
                          ·linarith only[C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,h,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO14,v]
                       ·linarith only[C,E,F,G,U,U4,V,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO11,stepO3,stepO6,v]
                     ·linarith only[C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,p,plusex0,pluspolar62,score62,stepO1,stepO3,stepO9,v,x]
                   ·linarith only[C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,h,n,plusex0,pluspolar62,score62,stepO1,stepO4,stepO5,stepO6,stepO7,v,x]
                 ·linarith only[C,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO2,stepO3,stepO5,v]
                ·linarith only[C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,p,plusex0,pluspolar62,q,score62,stepO1,stepO4,v]
              ·linarith only[C,F,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,p,plusex0,pluspolar62,q,score62,stepO1,stepO2,v,x]
             ·linarith only[C,E,F,G,U,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,h,h3,n,old62,p,plusex0,pluspolar62,q,q3,stepO1,v,x]
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[C,D,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,d9,h,n,old62,plusex0,pluspolar62,q3,v,x,xrOdd]
          ·linarith only[A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,j,n,old62,plusex0,q3,v,x,xrOdd]
          ·rcases oddGap64 (w) (0) with stepO0|stepO0
           ·linarith only[D,L,U4,a0,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd]
           ·linarith only[C,D,L,U4,a0,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd]
         ·rcases c with c|c|c
          ·linarith only[C,D,E,G,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,n,p,plusex0,pluspolar62,v,x,xrOdd]
          ·linarith only[A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,first63,old62,plusex0,pluspolar62,q3,x,xrOdd]
          ·rcases oddGap64 (l) (0) with stepO0|stepO0
           ·linarith only[D,E,G,L,U,U4,a0,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,q,stepO0,v,x,xrOdd]
           ·linarith only[C,D,E,G,L,U,U4,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,D,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd]
         ·linarith only[C,D,L,Q9,U4,V,a1,a5,a8,b3,b8,bad62,c,c0,c1,d9,first63,n,p,plusex0,pluspolar62,q,x,xrOdd]
         ·linarith only[C,D,L,M,U4,a0,a7,a8,b3,b8,bad62,c,c0,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·rcases oddGap64 (R) (0) with stepO0|stepO0
        ·rcases oddGap64 (g) (0) with stepO1|stepO1
         ·linarith only[C,E,F,G,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,q,score62,stepO0,stepO1,x,xrOdd]
         ·rcases oddGap64 (g₁-2*P-2*exc) (-1) with stepO2|stepO2
          ·linarith only[A,C,D,E,G,I,V,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO2]
          ·rcases oddGap64 (y+4*P) (1) with stepO3|stepO3
           ·rcases oddGap64 (z-1*i-1*y-4*P) (-1) with stepO4|stepO4
            ·linarith only[A,C,D,E,F,G,I,M,Q9,V,a8,b8,bad62,c,c0,h,n,p,plusex0,pluspolar62,score62,stepO3,stepO4,x,xrOdd]
            ·rcases oddGap64 (a) (1) with stepO5|stepO5
             ·rcases oddGap64 (2*o+i+y) (1) with stepO6|stepO6
              ·rcases oddGap64 (zz-2*g₁-1*P) (-1) with stepO7|stepO7
               ·linarith only[A,C,E,F,G,I,V,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,stepO0,stepO1,stepO3,stepO4,stepO7,x]
               ·rcases oddGap64 (o-2*z-2*R+2*g-4*g₁) (0) with stepO8|stepO8
                ·rcases oddGap64 (g-3*exc) (1) with stepO9|stepO9
                 ·rcases oddGap64 (m-4*exc) (0) with stepO10|stepO10
                  ·linarith only[C,E,F,G,Q9,V,a8,b8,bad62,c,d9,first63,h,h3,n,p,q,score62,stepO0,stepO10,stepO2,x,xrOdd]
                  ·rcases oddGap64 (rB-2*exc) (1) with stepO11|stepO11
                   ·rcases oddGap64 (yr-1*zz+y+7*P+rB-1*exc) (1) with stepO12|stepO12
                    ·linarith only[A,C,E,F,G,M,V,a8,b8,bad62,c,c0,d9,h,n,pluspolar62,q,score62,stepO0,stepO1,stepO10,stepO12,stepO2,x,xrOdd]
                    ·rcases oddGap64 (m+2*y+4*P-2*rB) (1) with stepO13|stepO13
                     ·rcases oddGap64 (s+yr-1*zz+4*y+16*P-2*exc) (4) with stepO14|stepO14
                      ·linarith only[A,E,F,G,L,M,V,a8,b8,bad62,c,c0,d9,first63,h,n,stepO0,stepO1,stepO10,stepO11,stepO12,stepO14,stepO2,stepO7,stepO8]
                      ·rcases oddGap64 (3*i-2*m-1*y+4*P+4*rB) (1) with stepO15|stepO15
                       ·rcases oddGap64 (3*z-3*i+2*m+y-4*P-4*rB) (2) with stepO16|stepO16
                        ·rcases oddGap64 (m-4*g₁-2*P) (0) with stepO17|stepO17
                         ·linarith only[A,C,F,V,a8,b8,bad62,c,c0,d9,first63,h,n,score62,stepO1,stepO11,stepO13,stepO14,stepO15,stepO17,stepO4,stepO7,stepO9,x]
                         ·rcases oddGap64 (yr-1*zz+2*y+9*P+exc) (2) with stepO18|stepO18
                          ·rcases oddGap64 (2*yr-1*zz+6*y+25*P-2*exc) (5) with stepO19|stepO19
                           ·linarith only[A,D,E,G,M,a8,b8,bad62,c,h,n,pluspolar62,q,stepO11,stepO12,stepO14,stepO15,stepO16,stepO19,stepO2,stepO5,stepO7,stepO9]
                           ·rcases oddGap64 (T-3*yr+3*zz-15*y-65*P+exc) (-16) with stepO20|stepO20
                            ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO21|stepO21
                             ·linarith only[A,C,F,G,I,L,M,a8,b8,bad62,c,c0,d9,h,n,p,stepO1,stepO11,stepO12,stepO15,stepO16,stepO21,stepO9]
                             ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (-1) with stepO22|stepO22
                              ·linarith only[A,E,F,L,M,V,a8,b8,bad62,c,h,n,pluspolar62,score62,stepO0,stepO1,stepO18,stepO20,stepO22,stepO4,stepO5,stepO7,stepO8,stepO9]
                              ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (0) with stepO23|stepO23
                               ·rcases oddGap64 (k-2*d+2*z-2*P-2*rB) (1) with stepO24|stepO24
                                ·rcases oddGap64 (4*l+10*s-1*a-4*d+z-25*i+8*b+2*R-1*T-2*w-12*m-4*P) (-1) with stepO25|stepO25
                                 ·linarith only[D,F,M,V,a8,b8,bad62,c,d9,h,p,stepO1,stepO11,stepO13,stepO15,stepO17,stepO18,stepO2,stepO20,stepO23,stepO25,stepO4,stepO9]
                                 ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO26|stepO26
                                  ·rcases oddGap64 (4*s-5*a+o+z-8*i+4*b-8*R-2*w+4*g-5*m-4*yr-2*P) (-1) with stepO27|stepO27
                                   ·linarith only[D,E,G,V,a8,b8,bad62,c,d9,n,p,score62,stepO1,stepO11,stepO13,stepO15,stepO18,stepO19,stepO2,stepO22,stepO25,stepO27,stepO4,stepO8,stepO9]
                                   ·rcases oddGap64 (w+2*g+2*m+3*yr-5*zz+2*y+15*P-3*exc) (5) with stepO28|stepO28
                                    ·rcases oddGap64 (yy) (0) with stepO29|stepO29
                                     ·linarith only[I,L,V,bad62,first63,score62,stepO0,stepO1,stepO10,stepO11,stepO12,stepO17,stepO19,stepO21,stepO25,stepO26,stepO28,stepO29,stepO4,stepO5,stepO6,stepO8,x]
                                     ·linarith only[A,C,D,F,I,L,M,a8,b8,bad62,c,c0,d9,first63,stepO1,stepO11,stepO12,stepO15,stepO16,stepO22,stepO25,stepO27,stepO29,stepO8,stepO9]
                                    ·linarith only[A,F,a8,b8,bad62,c,d9,p,score62,stepO1,stepO11,stepO13,stepO15,stepO16,stepO17,stepO18,stepO19,stepO2,stepO20,stepO24,stepO27,stepO28,stepO8,stepO9]
                                  ·linarith only[C,E,F,G,I,L,a8,b8,c,c0,first63,p,stepO0,stepO1,stepO11,stepO15,stepO17,stepO19,stepO24,stepO25,stepO26,stepO4,stepO6,stepO8]
                                ·linarith only[A,C,D,I,L,M,a8,b8,bad62,c,c0,n,stepO1,stepO11,stepO15,stepO16,stepO17,stepO19,stepO24,stepO7,stepO9,x]
                               ·linarith only[F,I,M,a8,b8,bad62,c,d9,h,n,p,pluspolar62,stepO0,stepO1,stepO15,stepO16,stepO17,stepO18,stepO20,stepO23,stepO7,stepO9,x]
                            ·linarith only[A,D,L,M,a8,b8,bad62,c,c0,d9,h,n,q,stepO1,stepO11,stepO12,stepO14,stepO16,stepO17,stepO19,stepO20,stepO9,x]
                          ·linarith only[A,D,E,F,G,I,L,M,a8,b8,bad62,c,c0,d9,h,n,p,stepO1,stepO11,stepO16,stepO17,stepO18,stepO2,stepO3]
                        ·linarith only[A,D,E,F,G,L,M,a8,b8,bad62,c,c0,h,h3,n,pluspolar62,q,stepO13,stepO14,stepO16,stepO5,stepO9,x,xrOdd]
                       ·linarith only[A,F,M,V,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,stepO1,stepO10,stepO11,stepO14,stepO15,stepO2,stepO4,stepO7,stepO9]
                     ·linarith only[A,E,F,G,I,L,M,a8,b8,bad62,c,c0,h,h3,n,p,pluspolar62,stepO12,stepO13,stepO3,stepO8,stepO9,xrOdd]
                   ·linarith only[C,D,E,F,G,L,M,Q9,V,a8,b8,bad62,c,c0,first63,h3,n,pluspolar62,q,stepO1,stepO11,stepO5,stepO9,x]
                 ·linarith only[A,C,E,F,G,I,L,M,a8,b8,bad62,c,c0,d9,h,n,plusex0,q,stepO9,x]
                ·linarith only[A,C,D,E,F,G,M,V,a8,b8,bad62,c,c0,h,n,plusex0,pluspolar62,q,score62,stepO1,stepO4,stepO5,stepO8,x]
              ·linarith only[C,E,F,G,I,L,M,a8,b8,bad62,c,c0,h,h3,n,plusex0,q,stepO1,stepO5,stepO6,x]
             ·linarith only[A,C,E,F,G,M,V,a5,a8,b8,bad62,c,c0,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO4,stepO5,x]
           ·linarith only[A,C,E,F,G,I,L,M,V,a8,b8,bad62,c,c0,d9,first63,h,n,plusex0,pluspolar62,stepO0,stepO2,stepO3,x]
        ·linarith only[A,C,D,E,F,G,I,L,M,Q9,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,stepO0,x,xrOdd]
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases U4 with U4|U4
      ·rcases C with C|C
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·linarith only[C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v]
         ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO0|stepO0
          ·linarith only[bad62,h,n,stepO0]
          ·linarith only[C,F,Q9,U4,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,old62,plusaug20,plusex0,pluspolar62,stepO0,v]
        ·rcases c with c|c|c
         ·linarith only[C,D,E,F,G,Q9,U,V,W,a0,a8,b3,b8,bad62,c,d9,e2,h,n,p,plusex0,pluspolar62,score62,v]
         ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
         ·rcases oddGap64 (P) (0) with stepO0|stepO0
          ·linarith only[C,E,F,G,Q9,U,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,pluspolar62,stepO0,v]
          ·linarith only[C,D,E,F,G,U,V,Xh,a5,a8,b3,b8,bad62,c,d9,e2,h,n,plusex0,pluspolar62,score62,stepO0,v]
       ·rcases c with c|c|c
        ·linarith only[C,D,E,G,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,pluspolar62]
        ·linarith only[C,D,E,G,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62]
        ·linarith only[C,D,E,F,G,M,Q9,U4,V,W,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62,x]
      ·rcases c with c|c|c
       ·linarith only[L,Q9,U4,a0,a5,bad62,c,c3,d9,e7,old62,plusex0,xrOdd]
       ·linarith only[L,Q9,U4,V,Xh,a0,a1,a5,bad62,c,c1,d9,first63,h,p,plusex0,xrOdd]
       ·rcases v with v|v
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·linarith only[D,F,M,Q9,V,W,a0,a5,a8,b8,bad62,c,c1,d9,n,p,plusex0,pluspolar62,q,score62,stepO0,v]
         ·linarith only[D,F,U4,a0,a5,a8,b8,bad62,c,c3,d9,e7,h,old62,plusex0,pluspolar62,q,stepO0,xrOdd]
        ·linarith only[D,E,F,G,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,n,p,plusex0,pluspolar62,q,score62,v,xrOdd]
     ·rcases C with C|C
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·linarith only[A,C,D,I,Q9,V,Xh,b1,b3,bad62,c,d9,e2,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd]
         ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·linarith only[D,F,Q9,V,W,a0,a5,a8,b8,bad62,c,c1,c3,d9,n,old62,plusex0,pluspolar62,q,score62,stepO0,v,x]
          ·linarith only[D,F,Q9,a5,a8,b8,bad62,c,c3,d9,e7,h3,old62,plusex0,pluspolar62,q,stepO0,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,D,E,G,Q9,U,V,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd]
         ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·linarith only[D,E,F,G,U,V,a5,a8,b8,bad62,c,d9,e2,n,plusex0,pluspolar62,q,score62,stepO0,v,x]
          ·linarith only[C,D,E,F,G,Q9,U,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q,stepO0,v,x,xrOdd]
       ·rcases c with c|c|c
        ·linarith only[C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x]
        ·linarith only[C,D,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h3,n,p,plusex0,pluspolar62,q,score62,x,xrOdd]
        ·rcases oddGap64 (2*z+2*i+4*R-4*H-1*m+2*xr) (-1) with stepO0|stepO0
         ·linarith only[D,F,M,Q9,V,W,Xh,a8,b1,b8,bad62,c,c0,c3,first63,h,plusex0,pluspolar62,q,q3,score62,stepO0,x]
         ·rcases oddGap64 (2*z-2*i+m-4*P-2*rB) (-1) with stepO1|stepO1
          ·linarith only[C,D,F,M,Q9,V,Xh,a5,a7,a8,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q3,score62,stepO1,x]
          ·rcases oddGap64 (i) (0) with stepO2|stepO2
           ·linarith only[D,F,M,V,Xh,a5,a7,a8,b8,bad62,c,c3,d9,first63,plusex0,pluspolar62,q,q3,score62,stepO1,stepO2,x]
           ·linarith only[C,D,F,M,Q9,V,Xh,a7,a8,b3,b8,bad62,c,c0,c3,d9,h3,n,plusex0,pluspolar62,q,q3,stepO2,x,xrOdd]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·linarith only[C,D,E,F,G,M,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,q,score62,x,xrOdd]
    ·rcases Q9 with Q9|Q9
     ·rcases v with v|v
      ·rcases C with C|C
       ·rcases c with c|c|c
        ·linarith only[C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v]
        ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
        ·rcases oddGap64 (g) (0) with stepO0|stepO0
         ·rcases oddGap64 (s) (1) with stepO1|stepO1
          ·rcases oddGap64 (3*l+6*s+d-2*o-10*i+2*R-2*H-2*w-7*m-3*P) (-1) with stepO2|stepO2
           ·linarith only[C,F,Q9,V,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO2,v]
           ·rcases oddGap64 (g+P) (0) with stepO3|stepO3
            ·rcases oddGap64 (g) (-1) with stepO4|stepO4
             ·linarith only[C,F,V,W,Xh,a0,a5,a8,b3,b8,bad62,c,c0,d9,e2,n,old62,plusex0,pluspolar62,q,score62,stepO2,stepO4,v]
             ·linarith only[C,D,F,M,Q9,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,n,old62,plusex0,q,stepO2,stepO3,stepO4,v]
            ·linarith only[C,D,F,M,V,W,a5,a8,b3,b8,bad62,c,c3,d9,e2,n,old62,plusex0,pluspolar62,score62,stepO0,stepO2,stepO3,v]
          ·linarith only[C,D,F,Q9,V,W,a5,a8,b3,b8,bad62,c,c0,d9,h,n,plusex0,pluspolar62,q,score62,stepO0,stepO1,v]
         ·linarith only[C,D,F,M,Q9,W,a0,a8,b3,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,pluspolar62,q,stepO0,v]
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
        ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
        ·linarith only[C,D,E,G,Q9,V,W,a0,a8,b8,bad62,c,c3,d9,e2,first63,h,n,old62,p,plusex0,q]
      ·rcases c with c|c|c
       ·linarith only[A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v]
       ·linarith only[Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0]
       ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (0) with stepO0|stepO0
        ·rcases oddGap64 (H) (0) with stepO1|stepO1
         ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO2|stepO2
          ·linarith only[D,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO2,v]
          ·rcases oddGap64 (2*z+2*i+4*R-4*H-1*m+2*xr) (-1) with stepO3|stepO3
           ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b1,b8,bad62,c,c3,h,n,old62,p,plusex0,q,stepO1,stepO3,v]
           ·rcases oddGap64 (7*k-3*l-6*s-1*d+2*o+24*i-2*R+2*H+2*w+3*P) (0) with stepO4|stepO4
            ·rcases oddGap64 (4*i-1*e+4*m-1*π₀) (0) with stepO5|stepO5
             ·rcases oddGap64 (b) (0) with stepO6|stepO6
              ·rcases oddGap64 (g₁) (0) with stepO7|stepO7
               ·rcases oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (0) with stepO8|stepO8
                ·rcases oddGap64 (yy) (0) with stepO9|stepO9
                 ·rcases oddGap64 (rC) (0) with stepO10|stepO10
                  ·linarith only[D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO10,v]
                  ·rcases oddGap64 (i) (0) with stepO11|stepO11
                   ·linarith only[D,E,F,G,Q9,U,V,W,a0,a5,a8,b8,bad62,c,d9,h,n,old62,p,plusex0,score62,stepO1,stepO11,v]
                   ·rcases oddGap64 (exc) (0) with stepO12|stepO12
                    ·rcases oddGap64 (H) (-1) with stepO13|stepO13
                     ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,d9,h,n,old62,p,plusaug20,plusex0,q,stepO13,v]
                     ·rcases oddGap64 (a-1*z) (0) with stepO14|stepO14
                      ·rcases oddGap64 (8*k-3*l-8*s+2*a+2*d+o-2*z+28*i-2*R+2*w+4*P+2*exc) (-2) with stepO15|stepO15
                       ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO15,v]
                       ·rcases oddGap64 (d-1*P) (-1) with stepO16|stepO16
                        ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,stepO1,stepO16,v]
                        ·rcases oddGap64 (s+T+g₁) (-1) with stepO17|stepO17
                         ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO17,v]
                         ·rcases oddGap64 (w+yr-1*zz) (-1) with stepO18|stepO18
                          ·rcases oddGap64 (k+2*i-1*m) (0) with stepO19|stepO19
                           ·rcases oddGap64 (4*T+π₀) (-1) with stepO20|stepO20
                            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO21|stepO21
                             ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO22|stepO22
                              ·linarith only[bad62,h,stepO21,stepO22]
                              ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO23|stepO23
                               ·linarith only[bad62,h,n,stepO23]
                               ·linarith only[stepO15,stepO19,stepO22,stepO23]
                             ·rcases oddGap64 (P) (1) with stepO22|stepO22
                              ·rcases oddGap64 (T) (-4) with stepO23|stepO23
                               ·rcases oddGap64 (l-1*xr+2*yr-2*zz+2*P) (-2) with stepO24|stepO24
                                ·rcases oddGap64 (s-1*P-1*exc) (3) with stepO25|stepO25
                                 ·linarith only[D,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,d9,h,old62,plusex0,q,stepO1,stepO11,stepO23,stepO24,stepO25,stepO7,v]
                                 ·linarith only[Q9,W,a0,p,plusaug20,q,stepO13,stepO14,stepO15,stepO22,stepO25,stepO4]
                                ·linarith only[D,E,G,Q9,W,a8,b1,b8,bad62,c,d9,old62,plusaug20,plusex0,q,stepO19,stepO21,stepO22,stepO23,stepO24,stepO7]
                               ·linarith only[D,E,G,Q9,U,V,W,Xh,a0,a5,a8,b8,bad62,c,c3,d9,h,old62,plusex0,q,stepO1,stepO21,stepO23,v]
                              ·linarith only[D,E,F,G,U,V,Xh,a5,a7,a8,b8,c,h,h3,p,plusaug20,plusex0,stepO13,stepO16,stepO21,stepO22,stepO3,stepO4,v]
                            ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO20,v]
                           ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,n,old62,p,plusex0,q,stepO1,stepO19,v]
                          ·linarith only[D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO18]
                      ·linarith only[D,E,G,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,c3,n,old62,p,plusex0,q,stepO1,stepO14,stepO3,v]
                    ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,q,stepO1,stepO12,v]
                 ·linarith only[D,E,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO9,v]
                ·linarith only[E,G,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,c3,n,old62,p,plusex0,q,stepO0,stepO1,stepO3,stepO8,v]
               ·linarith only[D,E,F,G,Q9,U,V,W,Xh,a0,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,stepO7,v]
              ·linarith only[D,E,G,Q9,U,W,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,q,score62,stepO6,v]
             ·linarith only[D,E,G,Q9,U,V,W,Xh,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO5,v]
            ·linarith only[D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,p,plusex0,q,stepO1,stepO4,v]
         ·linarith only[D,E,G,Q9,U,V,W,a0,a5,a8,b8,bad62,c,c3,d9,e2,h,n,old62,p,plusex0,score62,stepO1,v]
        ·linarith only[E,G,Q9,U,V,W,Xh,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,score62,stepO0,v]
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[A,C,F,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,first63,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases B with B|B|B
           ·rcases oddGap64 (d) (0) with stepO0|stepO0
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
             ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO2|stepO2
              ·linarith only[A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,pluspolar62,q,q3,stepO2,v,x]
              ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO3|stepO3
               ·rcases oddGap64 (R-1*g₁) (0) with stepO4|stepO4
                ·rcases oddGap64 (H) (0) with stepO5|stepO5
                 ·rcases oddGap64 (z) (0) with stepO6|stepO6
                  ·linarith only[A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,j,plusex0,pluspolar62,q,q3,stepO3,stepO6,v,x]
                  ·rcases oddGap64 (exc) (0) with stepO7|stepO7
                   ·rcases oddGap64 (d) (-1) with stepO8|stepO8
                    ·linarith only[A,B,F,I,d9,e7,stepO6,stepO8]
                    ·rcases oddGap64 (2*R-2*g₁+2*P-1*rB) (-1) with stepO9|stepO9
                     ·rcases oddGap64 (s+T+g₁) (-1) with stepO10|stepO10
                      ·linarith only[bad62,h,n,stepO10,stepO2]
                      ·rcases oddGap64 (P) (0) with stepO11|stepO11
                       ·rcases oddGap64 (xr) (-2) with stepO12|stepO12
                        ·linarith only[A,B,C,F,I,W,a8,b1,b3,b8,e7,h,h3,j,plusex0,pluspolar62,q,stepO12,stepO3,stepO4,v,x]
                        ·rcases oddGap64 (yr-1*uu) (0) with stepO13|stepO13
                         ·rcases oddGap64 (R-1*g₁) (-1) with stepO14|stepO14
                          ·linarith only[A,B,C,F,I,a8,b1,b3,b8,e7,h,h3,j,plusex0,pluspolar62,q3,stepO11,stepO14,stepO3,v,xrOdd]
                          ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO15|stepO15
                           ·linarith only[bad62,h,stepO1,stepO15]
                           ·rcases oddGap64 (k-1*m) (0) with stepO16|stepO16
                            ·rcases oddGap64 (w+yr+rB) (0) with stepO17|stepO17
                             ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO18|stepO18
                              ·rcases oddGap64 (4*l+2*m-1*π₀-4*xr+8*yr-4*uu) (0) with stepO19|stepO19
                               ·linarith only[A,C,D,F,I,L,a7,a8,h3,plusex0,pluspolar62,q3,stepO15,stepO16,stepO18,stepO19,stepO3,stepO4,stepO5,stepO8,stepO9,v]
                               ·rcases oddGap64 (8*l-1*π₀-8*xr+16*yr-8*uu) (1) with stepO20|stepO20
                                ·linarith only[A,B,C,D,I,L,U4,W,b3,b8,h,h3,plusex0,pluspolar62,q3,stepO15,stepO19,stepO20,stepO3,stepO4,v,x]
                                ·rcases oddGap64 (l-2*g₁) (-1) with stepO21|stepO21
                                 ·linarith only[A,F,I,M,U4,a8,b3,b8,d9,h,plusex0,q,stepO12,stepO13,stepO15,stepO16,stepO17,stepO20,stepO21,stepO3,stepO6,x]
                                 ·rcases oddGap64 (o) (0) with stepO22|stepO22
                                  ·linarith only[B,F,U4,b1,b3,b8,h,j,n,stepO0,stepO11,stepO12,stepO13,stepO14,stepO17,stepO2,stepO20,stepO21,stepO22,stepO6,stepO7]
                                  ·rcases oddGap64 (l-2*g₁) (0) with stepO23|stepO23
                                   ·linarith only[C,F,L,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,q3,stepO15,stepO22,stepO23,stepO3,v,x]
                                   ·linarith only[B,F,b1,b3,b8,e7,h,j,n,stepO0,stepO12,stepO13,stepO14,stepO17,stepO2,stepO20,stepO23,stepO6,stepO7,stepO9]
                              ·linarith only[A,B,C,D,F,I,U4,W,a8,b1,b8,h,h3,j,plusex0,pluspolar62,q3,stepO12,stepO18,stepO3,v,x]
                             ·linarith only[A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,pluspolar62,q3,stepO12,stepO17,stepO3,x]
                            ·linarith only[L,bad62,n,stepO1,stepO16]
                         ·linarith only[A,B,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,pluspolar62,q3,stepO12,stepO13,stepO3,v,x]
                       ·linarith only[A,B,C,D,F,I,M,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,stepO11,stepO3,stepO8,stepO9]
                     ·linarith only[A,B,C,D,F,I,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,stepO3,stepO4,stepO8,stepO9,v]
                   ·linarith only[A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,pluspolar62,q,q3,stepO3,stepO7,v,x]
                 ·linarith only[A,C,D,F,I,U4,W,a8,b1,b3,b8,c3,d9,h,h3,plusex0,pluspolar62,q3,stepO3,stepO4,stepO5,v]
                ·linarith only[A,B,C,D,F,I,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,q,stepO3,stepO4,v,x]
               ·linarith only[bad62,c,h,n,stepO3]
             ·linarith only[A,B,C,D,F,I,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,pluspolar62,q,q3,stepO1,v,x]
            ·linarith only[A,B,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO0,v]
           ·rcases oddGap64 (H) (0) with stepO0|stepO0
            ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO1|stepO1
             ·linarith only[B,C,D,F,U4,V,W,a8,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,pluspolar62,q,stepO1,v,x]
             ·rcases oddGap64 (o+z-1*i+e-1*m+4*g₁) (-1) with stepO2|stepO2
              ·linarith only[A,B,C,D,I,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,old62,plusex0,pluspolar62,q,stepO0,stepO2,v]
              ·rcases oddGap64 (i+4*P) (1) with stepO3|stepO3
               ·rcases oddGap64 (T) (-3) with stepO4|stepO4
                ·linarith only[B,C,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,plusaug20,plusex0,pluspolar62,q,stepO2,stepO3,stepO4,v]
                ·rcases oddGap64 (i) (0) with stepO5|stepO5
                 ·linarith only[B,F,U4,W,a8,b8,bad62,c,h,h3,old62,plusex0,stepO0,stepO5,x]
                 ·linarith only[C,D,Q9,a8,b3,b8,bad62,c,c0,d9,h3,n,old62,plusex0,pluspolar62,q,stepO0,stepO4,stepO5,v,x,xrOdd]
               ·linarith only[A,B,C,I,Q9,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,old62,plusex0,pluspolar62,stepO0,stepO2,stepO3,v]
            ·linarith only[A,B,C,F,I,U4,V,W,a8,b3,b8,bad62,c,c3,first63,h,h3,n,plusex0,q,score62,stepO0,v]
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·linarith only[A,C,D,F,I,U4,W,a8,b1,b3,b8,bad62,c,d9,e7,h,j,n,plusex0,pluspolar62,q3,stepO0,v,x]
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO1|stepO1
             ·linarith only[bad62,h,n,stepO1]
             ·rcases oddGap64 (R-1*g₁) (-1) with stepO2|stepO2
              ·linarith only[B,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,pluspolar62,q3,stepO0,stepO1,stepO2,v]
              ·rcases oddGap64 (w+uu+rB) (0) with stepO3|stepO3
               ·rcases oddGap64 (i) (0) with stepO4|stepO4
                ·rcases oddGap64 (l-2*g₁) (1) with stepO5|stepO5
                 ·rcases oddGap64 (2*a-1*o+4*R-2*g+2*yr+2*g₁) (-2) with stepO6|stepO6
                  ·linarith only[B,C,D,F,W,a8,b3,b8,bad62,c,h,h3,plusex0,pluspolar62,q,stepO2,stepO4,stepO5,stepO6,v]
                  ·rcases oddGap64 (w) (0) with stepO7|stepO7
                   ·rcases oddGap64 (uu-4*P+2*rB-2*exc) (1) with stepO8|stepO8
                    ·rcases oddGap64 (xr) (-2) with stepO9|stepO9
                     ·linarith only[B,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,stepO0,stepO1,stepO4,stepO7,stepO8,stepO9,v]
                     ·rcases oddGap64 (uu) (-1) with stepO10|stepO10
                      ·rcases oddGap64 (w+2*P) (0) with stepO11|stepO11
                       ·rcases oddGap64 (a) (1) with stepO12|stepO12
                        ·linarith only[B,C,F,U4,W,a8,b1,b3,b8,c,h,h3,j,q3,stepO0,stepO1,stepO11,stepO12,stepO4,stepO8,v]
                        ·rcases oddGap64 (k-4*g₁) (2) with stepO13|stepO13
                         ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (2) with stepO14|stepO14
                          ·rcases oddGap64 (s-3*g₁) (2) with stepO15|stepO15
                           ·linarith only[B,F,L,a8,b3,b8,c,plusex0,stepO1,stepO10,stepO12,stepO14,stepO15,stepO6,v,x]
                           ·linarith only[F,a8,b8,c,h,stepO13,stepO15,stepO4]
                          ·linarith only[B,C,F,W,a8,b3,b8,c,h3,stepO1,stepO11,stepO12,stepO14,stepO2,stepO4,stepO8,v,x]
                         ·linarith only[B,D,L,U4,W,a8,b3,b8,bad62,c,h3,plusex0,q,stepO1,stepO10,stepO13,stepO5,stepO6,stepO8,v]
                       ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c,h,h3,plusex0,stepO0,stepO1,stepO11,stepO2,stepO6,stepO7,v]
                      ·linarith only[B,C,D,F,U4,W,a8,b3,b8,c,h,h3,stepO0,stepO1,stepO10,stepO2,stepO4,stepO8,v]
                    ·linarith only[B,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,q,q3,stepO1,stepO4,stepO8,v,x]
                   ·linarith only[B,C,F,L,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,stepO1,stepO6,stepO7,v,x]
                 ·linarith only[B,C,D,F,W,a8,b3,b8,c,h3,n,plusex0,pluspolar62,q,stepO1,stepO2,stepO4,stepO5,v]
                ·linarith only[B,C,D,F,W,a8,b3,b8,c,d9,h3,plusex0,pluspolar62,q,stepO1,stepO2,stepO4,v,x]
               ·linarith only[B,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,pluspolar62,q3,stepO1,stepO3,x]
         ·rcases c with c|c|c
          ·linarith only[A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd]
          ·linarith only[A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd]
          ·rcases oddGap64 (d+P) (0) with stepO0|stepO0
           ·rcases oddGap64 (s+T+g₁) (-1) with stepO1|stepO1
            ·linarith only[A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c3,h,h3,n,old62,plusex0,pluspolar62,score62,stepO1,v,x]
            ·rcases oddGap64 (k+2*i-1*m) (0) with stepO2|stepO2
             ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO3|stepO3
              ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO4|stepO4
               ·linarith only[bad62,h,stepO3,stepO4]
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
                ·linarith only[bad62,h,n,stepO5]
                ·rcases oddGap64 (i) (0) with stepO6|stepO6
                 ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,c,d9,h3,p,plusex0,pluspolar62,score62,stepO2,stepO4,stepO5,stepO6,v,x]
                 ·linarith only[C,D,E,F,G,U,a8,b3,b8,c,c3,d9,h3,old62,plusex0,pluspolar62,q,stepO2,stepO4,stepO5,stepO6,v,x]
              ·rcases oddGap64 (i) (0) with stepO4|stepO4
               ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,p,plusex0,pluspolar62,score62,stepO3,stepO4,v,x]
               ·linarith only[C,D,E,F,G,Q9,U,U4,a8,b3,b8,bad62,c,c3,h,h3,old62,p,plusex0,pluspolar62,q,stepO3,stepO4,v,x]
             ·linarith only[A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c,c3,h3,n,old62,plusex0,pluspolar62,score62,stepO2,v,x]
           ·linarith only[C,D,E,F,G,Q9,U,U4,V,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,q,score62,stepO0,v]
        ·rcases c with c|c|c
         ·linarith only[C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x]
         ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
         ·rcases b0 with b0|b0
          ·rcases oddGap64 (z+2*R-1*T-2*g+uu-2*P) (1) with stepO0|stepO0
           ·rcases oddGap64 (o) (0) with stepO1|stepO1
            ·linarith only[C,F,L,Q9,U4,V,W,a7,a8,b0,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q,q3,score62,stepO1,x]
            ·rcases oddGap64 (i) (0) with stepO2|stepO2
             ·linarith only[C,F,M,U4,V,W,Xh,a0,a7,a8,b0,b3,b8,bad62,c,c3,d9,n,plusex0,pluspolar62,q,q3,score62,stepO1,stepO2]
             ·linarith only[C,D,F,M,Q9,a7,a8,b0,b3,b8,bad62,c,c3,d9,h3,n,plusex0,pluspolar62,q3,stepO0,stepO2,x,xrOdd]
           ·linarith only[C,F,M,Q9,U4,V,W,a7,a8,b0,b8,bad62,c,c3,d9,e7,h3,n,plusex0,pluspolar62,q,q3,score62,stepO0,x]
          ·rcases v with v|v
           ·rcases B with B|B|B
            ·rcases oddGap64 (d) (-1) with stepO0|stepO0
             ·linarith only[A,C,D,F,I,L,M,W,a7,a8,b3,b8,bad62,c,c3,d9,h,h3,n,plusex0,pluspolar62,q3,stepO0,x]
             ·rcases oddGap64 (d) (0) with stepO1|stepO1
              ·rcases oddGap64 (P) (0) with stepO2|stepO2
               ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO3|stepO3
                ·rcases oddGap64 (yr-1*uu) (0) with stepO4|stepO4
                 ·rcases oddGap64 (k-1*m) (0) with stepO5|stepO5
                  ·rcases oddGap64 (s+T+g₁) (-1) with stepO6|stepO6
                   ·linarith only[A,B,C,F,U4,W,a8,b0,b3,b8,bad62,h,h3,n,plusex0,pluspolar62,stepO6,v,x]
                   ·rcases oddGap64 (z) (0) with stepO7|stepO7
                    ·rcases oddGap64 (2*R+uu-2*g₁-1*P) (-1) with stepO8|stepO8
                     ·rcases oddGap64 (z) (-1) with stepO9|stepO9
                      ·linarith only[A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,n,plusex0,pluspolar62,stepO9,v,x]
                      ·rcases oddGap64 (exc) (0) with stepO10|stepO10
                       ·rcases oddGap64 (H) (0) with stepO11|stepO11
                        ·linarith only[A,B,C,F,M,U4,W,a7,a8,b0,b3,b8,bad62,c,h,n,plusex0,pluspolar62,q,q3,stepO11,stepO7,x]
                        ·rcases oddGap64 (xr-1*uu) (2) with stepO12|stepO12
                         ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO13|stepO13
                          ·linarith only[A,B,C,F,U4,W,b0,b1,bad62,c,h,n,plusex0,stepO11,stepO12,stepO13,stepO3,stepO7,v,x]
                          ·linarith only[A,C,F,W,a8,b0,b3,b8,bad62,c,c3,h,n,plusex0,stepO0,stepO11,stepO13,stepO2,stepO7,stepO8,v]
                         ·linarith only[F,L,a7,a8,b3,b8,c3,pluspolar62,stepO12,stepO5]
                       ·linarith only[A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,n,pluspolar62,stepO10,stepO7,v,x]
                     ·linarith only[A,B,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,n,plusex0,q,stepO7,stepO8,v,x]
                    ·rcases oddGap64 (exc) (1) with stepO8|stepO8
                     ·rcases oddGap64 (exc) (0) with stepO9|stepO9
                      ·rcases oddGap64 (H) (0) with stepO10|stepO10
                       ·rcases oddGap64 (yr) (1) with stepO11|stepO11
                        ·rcases oddGap64 (w+yr+rB) (1) with stepO12|stepO12
                         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO13|stepO13
                          ·linarith only[bad62,h,n,stepO13]
                          ·rcases oddGap64 (2*R+uu-2*g₁-1*P) (-2) with stepO14|stepO14
                           ·linarith only[A,B,C,F,M,W,a7,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,q3,stepO10,stepO13,stepO14,x]
                           ·linarith only[A,B,C,F,M,U4,W,a7,a8,b0,b3,b8,c,h,h3,plusex0,q,q3,stepO10,stepO13,stepO14,x]
                         ·linarith only[A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,stepO12,x]
                        ·linarith only[A,B,C,F,M,U4,W,a8,b0,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,stepO11,x]
                       ·rcases oddGap64 (2*R+xr-2*g₁-1*P) (0) with stepO11|stepO11
                        ·linarith only[A,C,F,W,a8,b0,b1,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,stepO0,stepO10,stepO11,stepO2,v]
                        ·rcases oddGap64 (l-1*xr+2*yr-1*uu-2*g₁-1*P) (-2) with stepO12|stepO12
                         ·rcases oddGap64 (a) (1) with stepO13|stepO13
                          ·rcases oddGap64 (s-3*g₁) (0) with stepO14|stepO14
                           ·rcases oddGap64 (R-1*g₁) (-1) with stepO15|stepO15
                            ·linarith only[A,C,L,M,a7,b0,b3,bad62,c3,d9,plusex0,pluspolar62,q,stepO11,stepO12,stepO14,stepO15,stepO5,stepO6,stepO7,x]
                            ·linarith only[A,C,I,L,W,a7,b3,bad62,c3,d9,plusex0,pluspolar62,q,stepO11,stepO12,stepO14,stepO15,stepO5,stepO6,stepO7,v,x]
                           ·linarith only[F,U4,W,a8,b8,c,c3,h,stepO10,stepO13,stepO14]
                          ·linarith only[A,C,D,F,L,W,a7,a8,b0,b3,b8,bad62,c,c3,h,h3,plusex0,pluspolar62,stepO0,stepO12,stepO13,stepO2,v]
                         ·rcases oddGap64 (s-3*g₁) (2) with stepO13|stepO13
                          ·rcases oddGap64 (l-1*o+2*z+4*R-2*g+2*yr) (-2) with stepO14|stepO14
                           ·rcases oddGap64 (R-1*g₁) (-1) with stepO15|stepO15
                            ·linarith only[A,C,L,M,a7,b0,b3,bad62,c3,plusex0,pluspolar62,q,stepO11,stepO12,stepO13,stepO14,stepO15,stepO5,stepO6,stepO7,x]
                            ·linarith only[A,C,I,L,W,a7,b3,bad62,c3,plusex0,pluspolar62,q,stepO11,stepO12,stepO13,stepO14,stepO15,stepO5,stepO6,stepO7,v,x]
                           ·linarith only[F,U4,W,a8,b1,b3,b8,c3,h,h3,n,q,stepO10,stepO12,stepO14,x]
                          ·linarith only[B,D,L,a7,a8,b8,c,c3,q,stepO1,stepO11,stepO13,stepO5]
                      ·rcases oddGap64 (2*R+uu-2*g₁-1*P) (-1) with stepO10|stepO10
                       ·rcases oddGap64 (H) (0) with stepO11|stepO11
                        ·linarith only[A,B,C,F,M,U4,W,a7,a8,b0,b3,b8,bad62,c,h,h3,n,pluspolar62,q,q3,stepO11,stepO9,x]
                        ·rcases oddGap64 (xr-1*uu) (2) with stepO12|stepO12
                         ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO13|stepO13
                          ·linarith only[A,B,C,F,U4,W,b0,b1,bad62,c,h,h3,n,stepO11,stepO12,stepO13,stepO3,stepO9,v,x]
                          ·linarith only[A,C,F,W,a8,b0,b3,b8,bad62,c,c3,h,h3,n,stepO0,stepO10,stepO11,stepO13,stepO2,stepO9,v]
                         ·linarith only[F,L,a7,a8,b3,b8,c3,pluspolar62,stepO12,stepO5]
                       ·linarith only[A,B,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,q,stepO10,stepO9,v,x]
                     ·linarith only[A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,h3,n,pluspolar62,stepO8,v,x]
                  ·linarith only[A,C,F,L,U4,W,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO5,v,x]
                 ·linarith only[A,B,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO4,v,x]
                ·linarith only[A,B,C,D,F,I,M,U4,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO3,v,x]
               ·linarith only[A,C,D,F,I,L,M,U4,W,a7,a8,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,q3,stepO0,stepO2]
              ·linarith only[A,C,F,L,M,U4,W,a7,a8,b0,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,q,q3,stepO1]
            ·rcases oddGap64 (i) (0) with stepO0|stepO0
             ·linarith only[A,B,F,I,M,U4,V,W,a7,a8,b8,bad62,c,c3,first63,h,h3,plusex0,q,q3,score62,stepO0]
             ·linarith only[B,F,U4,W,a7,a8,b8,bad62,c,c0,c3,h3,old62,p,plusex0,q,q3,stepO0,x]
            ·rcases oddGap64 (d) (-1) with stepO0|stepO0
             ·linarith only[B,C,D,F,L,M,W,a7,a8,b3,b8,bad62,c,c3,d9,h,h3,n,plusex0,pluspolar62,q3,stepO0,x]
             ·rcases oddGap64 (i) (0) with stepO1|stepO1
              ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO2|stepO2
               ·rcases oddGap64 (d) (0) with stepO3|stepO3
                ·rcases oddGap64 (H) (0) with stepO4|stepO4
                 ·linarith only[A,B,C,F,U4,W,a7,a8,b0,b3,b8,bad62,c,h3,h9,n,plusex0,pluspolar62,q3,stepO0,stepO1,stepO4,v,x]
                 ·rcases oddGap64 (P) (0) with stepO5|stepO5
                  ·rcases oddGap64 (yr-1*uu) (0) with stepO6|stepO6
                   ·rcases oddGap64 (k-1*m) (0) with stepO7|stepO7
                    ·rcases oddGap64 (R-1*g₁) (-1) with stepO8|stepO8
                     ·linarith only[A,B,C,F,W,a8,b0,b3,b8,bad62,c,h,h3,h9,n,plusex0,pluspolar62,stepO0,stepO1,stepO5,stepO8,v]
                     ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO9|stepO9
                      ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO10|stepO10
                       ·rcases oddGap64 (w) (0) with stepO11|stepO11
                        ·rcases oddGap64 (l-2*g₁) (0) with stepO12|stepO12
                         ·linarith only[B,C,F,L,U4,W,a8,b3,b8,bad62,h,h3,plusex0,stepO10,stepO12,stepO8,stepO9,v,x]
                         ·rcases oddGap64 (k-4*g₁) (2) with stepO13|stepO13
                          ·rcases oddGap64 (2*g-6*g₁-1*P) (2) with stepO14|stepO14
                           ·rcases oddGap64 (a) (1) with stepO15|stepO15
                            ·linarith only[C,F,U4,W,a8,b3,b8,h,n,stepO1,stepO11,stepO12,stepO15,stepO8,v]
                            ·linarith only[L,W,a7,c3,e7,h3,plusex0,q,q3,stepO10,stepO11,stepO14,stepO15,stepO2,stepO6,stepO7,stepO8,v,x]
                           ·linarith only[B,C,D,F,W,a7,a8,b3,b8,c3,h,n,q3,stepO1,stepO12,stepO13,stepO14,stepO8,x]
                          ·linarith only[B,C,D,U4,W,a8,b3,b8,h,h3,plusex0,q,stepO10,stepO11,stepO13,stepO7,stepO8,v,x]
                        ·linarith only[B,C,D,F,L,U4,W,a7,a8,b3,b8,c3,h,h3,plusex0,pluspolar62,q,q3,stepO10,stepO11,x]
                       ·linarith only[bad62,c,h,n,stepO10]
                      ·linarith only[B,C,D,F,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,q,stepO8,stepO9,v,x]
                    ·linarith only[A,C,F,L,U4,W,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO7,v,x]
                   ·linarith only[B,D,F,L,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO6,v,x]
                  ·linarith only[B,C,D,F,L,M,U4,W,a7,a8,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,q3,stepO0,stepO5]
                ·linarith only[B,C,D,F,L,U4,W,a7,a8,b0,b3,b8,bad62,c,c3,h3,h9,n,plusex0,pluspolar62,q,q3,stepO3,v]
               ·linarith only[B,C,D,F,L,M,U4,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO2,v,x]
              ·linarith only[B,C,D,F,M,W,a7,a8,b0,b3,b8,bad62,c,c3,d9,h3,h9,n,plusex0,pluspolar62,q3,stepO0,stepO1,x]
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·linarith only[A,C,D,E,F,G,I,Q9,U,V,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO0,v,x,xrOdd]
            ·rcases oddGap64 (d) (0) with stepO1|stepO1
             ·rcases oddGap64 (P) (0) with stepO2|stepO2
              ·rcases oddGap64 (k+2*i-1*m) (0) with stepO3|stepO3
               ·rcases oddGap64 (s+T+g₁) (-1) with stepO4|stepO4
                ·linarith only[A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c3,h,h3,n,old62,plusex0,pluspolar62,score62,stepO4,v,x]
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO5|stepO5
                 ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO6|stepO6
                  ·linarith only[bad62,h,stepO5,stepO6]
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO7|stepO7
                   ·linarith only[bad62,h,n,stepO7]
                   ·rcases oddGap64 (i) (0) with stepO8|stepO8
                    ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,c,d9,h3,p,plusex0,pluspolar62,score62,stepO3,stepO6,stepO7,stepO8,v,x]
                    ·linarith only[C,D,E,F,G,U,a8,b3,b8,c,c3,d9,h3,old62,plusex0,pluspolar62,q,stepO3,stepO6,stepO7,stepO8,v,x]
                 ·rcases oddGap64 (i) (0) with stepO6|stepO6
                  ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,p,plusex0,pluspolar62,score62,stepO5,stepO6,v,x]
                  ·linarith only[C,D,E,F,G,Q9,U,a8,b3,b8,c,h3,p,plusex0,pluspolar62,q,stepO3,stepO5,stepO6,v,x,xrOdd]
               ·linarith only[A,C,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c,c3,h3,n,old62,plusex0,pluspolar62,score62,stepO0,stepO3,v,x]
              ·linarith only[A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO0,stepO2,v]
             ·linarith only[C,D,E,F,G,Q9,U,U4,V,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,q,score62,stepO1,v]
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·linarith only[C,D,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,d9,h,n,old62,plusex0,pluspolar62,q3,v,x,xrOdd]
          ·linarith only[A,C,D,I,L,Q9,U4,V,Xh,a1,a5,a8,b1,b3,b8,bad62,c,c0,d9,e2,n,old62,plusex0,q3,v,x,xrOdd]
          ·rcases oddGap64 (R-1*g₁) (0) with stepO0|stepO0
           ·linarith only[C,D,L,M,U4,a0,a8,b1,b3,b8,bad62,c,d9,h,j,n,p,plusex0,pluspolar62,q,q3,stepO0,xrOdd]
           ·rcases oddGap64 (d-1*o-1*z+2*i-3*R+8*H+4*T+w-3*g+6*m-4*xr+3*yr+4*g₁+2*P+exc) (-1) with stepO1|stepO1
            ·rcases oddGap64 (4*g-3*m+4*P) (-1) with stepO2|stepO2
             ·linarith only[C,D,L,U4,a7,a8,b3,b8,bad62,c,d9,j,n,plusex0,pluspolar62,q,q3,stepO0,stepO1,stepO2,v,x]
             ·rcases oddGap64 (4*R+2*uu-4*g₁+P-3*rB) (-1) with stepO3|stepO3
              ·linarith only[C,D,L,U4,a0,a8,b1,b3,b8,bad62,c,d9,j,n,p,plusex0,pluspolar62,q3,stepO0,stepO2,stepO3,v,x]
              ·rcases oddGap64 (w) (-1) with stepO4|stepO4
               ·linarith only[C,D,L,U4,W,a7,a8,b3,b8,bad62,c,d9,h3,j,n,p,plusex0,q,q3,stepO0,stepO1,stepO4,v]
               ·linarith only[C,D,L,a7,a8,b3,b8,bad62,c,d9,h3,n,p,plusex0,q,stepO1,stepO2,stepO3,stepO4,v,x,xrOdd]
            ·linarith only[b1,bad62,c,h,n,stepO1]
         ·rcases c with c|c|c
          ·linarith only[C,D,E,G,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,n,p,plusex0,pluspolar62,v,x,xrOdd]
          ·linarith only[A,D,I,L,M,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,old62,plusex0,q3,x,xrOdd]
          ·rcases oddGap64 (l) (0) with stepO0|stepO0
           ·linarith only[D,E,G,L,Q9,U,U4,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,q,stepO0,v,x,xrOdd]
           ·linarith only[C,D,E,G,L,U,U4,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd]
        ·rcases c with c|c|c
         ·linarith only[C,D,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd]
         ·linarith only[C,D,L,Q9,U4,V,a1,a5,a8,b3,b8,bad62,c,c0,c1,d9,first63,n,p,plusex0,pluspolar62,q,x,xrOdd]
         ·rcases oddGap64 (k-1*m) (-1) with stepO0|stepO0
          ·linarith only[C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO0,x,xrOdd]
          ·rcases oddGap64 (e-4*m+π₀) (-1) with stepO1|stepO1
           ·linarith only[C,D,L,M,U4,a0,a7,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO1,x,xrOdd]
           ·rcases oddGap64 (d) (0) with stepO2|stepO2
            ·rcases oddGap64 (i) (0) with stepO3|stepO3
             ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO4|stepO4
              ·linarith only[C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,p,plusex0,pluspolar62,q,q3,stepO1,stepO4,x,xrOdd]
              ·rcases oddGap64 (d) (-1) with stepO5|stepO5
               ·linarith only[A,C,D,I,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,e7,h,n,plusex0,pluspolar62,q3,stepO5,x,xrOdd]
               ·rcases oddGap64 (P) (0) with stepO6|stepO6
                ·rcases oddGap64 (yr-1*uu) (0) with stepO7|stepO7
                 ·rcases oddGap64 (k-1*m) (0) with stepO8|stepO8
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO9|stepO9
                   ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO10|stepO10
                    ·linarith only[C,D,M,U4,a0,a7,a8,b3,b8,c3,d9,p,plusex0,pluspolar62,q,q3,stepO1,stepO10,stepO8,x,xrOdd]
                    ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO11|stepO11
                     ·linarith only[bad62,h,n,stepO11]
                     ·rcases oddGap64 (xr-1*uu) (1) with stepO12|stepO12
                      ·rcases oddGap64 (R-1*g₁) (0) with stepO13|stepO13
                       ·linarith only[C,D,M,U4,a0,a8,b3,b8,c,d9,p,plusex0,pluspolar62,q,stepO1,stepO11,stepO13,stepO8,x,xrOdd]
                       ·linarith only[A,C,D,I,M,W,a8,b3,b8,c,d9,p,plusex0,pluspolar62,q,q3,stepO1,stepO11,stepO12,stepO13,x]
                      ·linarith only[D,U4,a0,a7,a8,b3,b8,c3,d9,pluspolar62,stepO1,stepO12,stepO2,stepO8,xrOdd]
                   ·linarith only[C,D,M,U4,a0,a7,a8,b3,b8,c,c3,d9,p,plusex0,pluspolar62,q,q3,stepO1,stepO8,stepO9,x,xrOdd]
                  ·linarith only[C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,stepO1,stepO8,x,xrOdd]
                 ·linarith only[D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO1,stepO7,x,xrOdd]
                ·linarith only[C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q3,stepO1,stepO2,stepO6,xrOdd]
             ·linarith only[C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,stepO0,stepO3,x,xrOdd]
            ·linarith only[C,D,F,M,U4,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO1,stepO2,xrOdd]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·rcases U4 with U4|U4
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
         ·rcases oddGap64 (4*s-5*a+o+z-8*i+4*b-8*R-2*w+4*g-5*m-4*yr-2*P) (-1) with stepO1|stepO1
          ·linarith only[A,C,D,E,F,G,I,U4,V,W,a8,b8,bad62,c,d9,h,h3,n,plusex0,q,stepO1,x]
          ·rcases oddGap64 (a-1*d+2*i-4*b+3*R+w-1*g+m+yr-1*exc) (0) with stepO2|stepO2
           ·linarith only[bad62,first63,h,stepO0,stepO2]
           ·linarith only[A,C,D,E,F,G,I,U4,V,W,a8,b8,c,d9,h,h3,plusex0,q,stepO1,stepO2,x]
         ·linarith only[A,C,D,E,F,G,I,U4,V,W,a8,b8,bad62,c,d9,first63,h,h3,plusex0,q,stepO0,x]
        ·linarith only[C,D,E,G,L,M,Q9,U4,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,q,x,xrOdd]
  ·rcases c0 with c0|c0
   ·rcases C with C|C
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·linarith only[C,F,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62]
       ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
       ·linarith only[C,F,Q9,U4,V,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,n,old62,plusex0,pluspolar62]
      ·rcases c with c|c|c
       ·linarith only[C,F,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62,x,xrOdd]
       ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
       ·rcases b0 with b0|b0
        ·linarith only[C,F,M,Q9,V,a8,b0,b3,b8,bad62,c,c0,d9,e7,first63,h3,n,plusex0,pluspolar62,score62,xrOdd]
        ·rcases v with v|v
         ·rcases q3 with q3|q3
          ·rcases oddGap64 (uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (yr) (0) with stepO1|stepO1
            ·rcases oddGap64 (H) (0) with stepO2|stepO2
             ·rcases oddGap64 (uu) (-1) with stepO3|stepO3
              ·linarith only[F,L,a8,b3,b8,pluspolar62,stepO3]
              ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO4|stepO4
               ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO5|stepO5
                ·rcases oddGap64 (T+m-1*uu) (-1) with stepO6|stepO6
                 ·linarith only[A,C,F,I,a8,b1,b3,b8,c0,d9,h,j,p,plusex0,q3,stepO5,stepO6,v]
                 ·linarith only[A,C,I,L,b1,c0,d9,h,j,p,plusex0,pluspolar62,q3,stepO3,stepO5,stepO6,v]
                ·linarith only[bad62,c,h,n,stepO5]
               ·linarith only[A,C,F,I,L,a8,b1,b8,c,c0,d9,h,j,p,plusex0,pluspolar62,q3,stepO3,stepO4,v]
             ·linarith only[A,C,F,I,L,a8,b1,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,q3,stepO2,v]
            ·linarith only[A,F,I,L,a8,b1,b8,bad62,c,c0,d9,h,j,n,p,plusex0,pluspolar62,q3,stepO1,v]
           ·linarith only[A,C,F,I,L,a8,b1,b8,bad62,c,c0,d9,h,j,n,p,plusex0,pluspolar62,q3,stepO0,v]
          ·rcases oddGap64 (uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (yr) (0) with stepO1|stepO1
            ·rcases oddGap64 (uu) (-1) with stepO2|stepO2
             ·linarith only[F,L,a8,b3,b8,pluspolar62,stepO2]
             ·rcases oddGap64 (s+T+g₁) (-1) with stepO3|stepO3
              ·linarith only[A,C,F,U4,W,a0,a8,b0,b8,bad62,c0,d9,h,n,p,plusex0,pluspolar62,stepO2,stepO3,v]
              ·rcases oddGap64 (k+2*i-1*m) (0) with stepO4|stepO4
               ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO5|stepO5
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO6|stepO6
                 ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO7|stepO7
                  ·linarith only[bad62,h,stepO6,stepO7]
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO8|stepO8
                   ·linarith only[bad62,h,n,stepO8]
                   ·rcases oddGap64 (a+d-1*o+R-1*g+2*g₁) (0) with stepO9|stepO9
                    ·rcases oddGap64 (R-1*g₁+P) (-2) with stepO10|stepO10
                     ·linarith only[A,b0,e7,h9,plusaug20,pluspolar62,stepO10,stepO9]
                     ·rcases oddGap64 (o) (-1) with stepO11|stepO11
                      ·linarith only[A,I,W,a0,a7,c0,c3,d9,p,pluspolar62,q3,stepO10,stepO11,stepO4]
                      ·rcases oddGap64 (2*o+i+y) (1) with stepO12|stepO12
                       ·rcases oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (1) with stepO13|stepO13
                        ·rcases oddGap64 (z+3*i+4*R-4*g+2*m+y) (-1) with stepO14|stepO14
                         ·linarith only[A,C,U4,W,a0,a7,b0,c,c0,plusex0,pluspolar62,stepO13,stepO14,stepO2,stepO4,stepO8,v]
                         ·rcases oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (-1) with stepO15|stepO15
                          ·linarith only[C,U4,W,a0,a7,b0,c,c0,plusex0,pluspolar62,stepO13,stepO14,stepO15,stepO2,stepO4,stepO7,stepO8,v]
                          ·rcases oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (0) with stepO16|stepO16
                           ·rcases oddGap64 (s-3*g₁) (-1) with stepO17|stepO17
                            ·linarith only[U4,W,a0,b3,e7,h,h9,pluspolar62,stepO0,stepO11,stepO16,stepO17,stepO3,stepO7,stepO9]
                            ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (4) with stepO18|stepO18
                             ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (0) with stepO19|stepO19
                              ·rcases oddGap64 (i+4*R-4*g+y+8*g₁) (-1) with stepO20|stepO20
                               ·rcases oddGap64 (i+4*R-4*g+y+8*g₁) (-2) with stepO21|stepO21
                                ·linarith only[A,U4,W,a7,b3,c0,p,stepO13,stepO14,stepO18,stepO21,stepO4]
                                ·rcases oddGap64 (d) (-1) with stepO22|stepO22
                                 ·linarith only[e7,stepO11,stepO22]
                                 ·linarith only[U4,W,a7,h9,pluspolar62,stepO11,stepO13,stepO16,stepO19,stepO21,stepO22,stepO5,stepO7,stepO9]
                               ·linarith only[U4,W,c,h,h9,pluspolar62,stepO11,stepO16,stepO17,stepO19,stepO2,stepO20,stepO5,stepO7]
                              ·linarith only[a0,b3,n,stepO12,stepO15,stepO19]
                             ·linarith only[A,W,a7,b3,c,d9,h9,stepO11,stepO13,stepO14,stepO17,stepO18,stepO2,stepO4]
                           ·linarith only[U4,W,a0,a7,b3,d9,e7,n,pluspolar62,stepO13,stepO16,stepO4,stepO9]
                        ·linarith only[W,a0,b1,c0,c3,d9,h,p,pluspolar62,q3,stepO10,stepO12,stepO13,stepO5]
                       ·linarith only[C,W,a7,b0,c,c0,c3,d9,h3,h9,p,plusex0,pluspolar62,q3,stepO12,stepO2,stepO4,stepO5,stepO8,v]
                    ·linarith only[A,C,F,W,a0,a8,b0,b8,c,d9,p,plusex0,pluspolar62,stepO2,stepO5,stepO8,stepO9,v]
                 ·rcases oddGap64 (z+3*i+4*R-4*g+2*m+y) (0) with stepO7|stepO7
                  ·rcases oddGap64 (R-1*g₁+P) (-2) with stepO8|stepO8
                   ·linarith only[A,C,F,W,a0,a8,b0,b3,b8,c,d9,e7,h9,plusaug20,plusex0,stepO2,stepO6,stepO8,v]
                   ·rcases oddGap64 (i) (0) with stepO9|stepO9
                    ·linarith only[A,C,U4,W,b0,c,c0,d9,h,plusex0,pluspolar62,stepO2,stepO5,stepO6,stepO9,v]
                    ·linarith only[A,W,a0,a7,c0,c3,d9,p,q3,stepO4,stepO7,stepO8,stepO9]
                  ·linarith only[C,F,W,a0,a8,b0,b8,c,c0,d9,p,plusex0,pluspolar62,stepO2,stepO5,stepO6,stepO7,v]
                ·linarith only[F,L,a8,b8,pluspolar62,stepO0,stepO5]
               ·linarith only[A,C,F,U4,W,a0,a8,b0,b3,b8,bad62,c,c0,d9,n,p,plusex0,stepO2,stepO4,v]
            ·linarith only[A,F,M,U4,W,a0,a8,b0,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,stepO1]
           ·linarith only[A,C,F,M,U4,W,a0,a8,b0,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,stepO0]
         ·rcases oddGap64 (uu) (0) with stepO0|stepO0
          ·rcases oddGap64 (yr) (0) with stepO1|stepO1
           ·rcases oddGap64 (uu) (-1) with stepO2|stepO2
            ·linarith only[F,L,a8,b3,b8,pluspolar62,stepO2]
            ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO3|stepO3
             ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (-1) with stepO4|stepO4
              ·linarith only[A,C,E,G,I,U,U4,V,W,b0,bad62,c,c0,c3,first63,h,h3,n,old62,plusex0,pluspolar62,stepO2,stepO3,stepO4,v,x]
              ·rcases oddGap64 (H) (0) with stepO5|stepO5
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO6|stepO6
                ·linarith only[bad62,h,n,stepO6]
                ·rcases oddGap64 (6*s+o-6*z-10*i-10*R-2*H-2*w+6*g-7*m-6*yr-4*P) (1) with stepO7|stepO7
                 ·rcases oddGap64 (11*z+21*i+20*R+4*H+12*T+4*w-12*g+14*m+12*yr+y+12*g₁+8*P) (-2) with stepO8|stepO8
                  ·rcases oddGap64 (T+4*g₁-2*P) (-2) with stepO9|stepO9
                   ·linarith only[A,C,E,F,G,I,U,a8,b0,b8,bad62,c0,h,h3,old62,plusex0,pluspolar62,stepO2,stepO3,stepO4,stepO5,stepO7,stepO8,stepO9,v]
                   ·rcases oddGap64 (z+i+2*R-2*g+y+4*g₁-2*P) (0) with stepO10|stepO10
                    ·rcases oddGap64 (6*a-1*d-1*o+10*i+10*R+2*H+6*T+2*w-6*g+7*m+6*yr+6*g₁+3*P) (-2) with stepO11|stepO11
                     ·linarith only[A,C,E,G,U,U4,V,W,b0,bad62,c0,d9,first63,h,h3,old62,plusex0,pluspolar62,stepO11,stepO2,stepO3,stepO5,stepO7,stepO9,v,x]
                     ·rcases oddGap64 (6*s+d+o-6*z-10*i-10*R-2*H-2*w+6*g-7*m-6*yr-3*P) (0) with stepO12|stepO12
                      ·linarith only[A,C,E,G,U,U4,V,W,b0,bad62,c0,first63,h,h3,plusex0,pluspolar62,stepO11,stepO12,stepO2,stepO3,stepO5,stepO6,stepO8,stepO9,v,x]
                      ·rcases oddGap64 (2*o-2*z-2*i-4*R+m+2*y-4*P) (1) with stepO13|stepO13
                       ·linarith only[A,C,E,G,U,U4,V,W,bad62,c0,first63,h,h3,old62,plusex0,pluspolar62,stepO11,stepO13,stepO2,stepO3,stepO5,stepO7,stepO8,stepO9,v,x]
                       ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO14|stepO14
                        ·linarith only[A,C,G,U,U4,V,W,b0,bad62,c0,first63,h,h3,old62,plusex0,pluspolar62,stepO11,stepO14,stepO2,stepO3,stepO5,stepO7,stepO8,stepO9,v,x]
                        ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (0) with stepO15|stepO15
                         ·rcases oddGap64 (z+3*i+4*R-1*m-1*y+4*P) (-2) with stepO16|stepO16
                          ·rcases oddGap64 (zz-2*g₁+P) (0) with stepO17|stepO17
                           ·rcases oddGap64 (5*d-1*o-3*z-2*i-5*R-4*H-1*w+3*g-2*m-3*yr+3*exc) (-2) with stepO18|stepO18
                            ·linarith only[A,C,E,G,U,U4,V,W,b0,bad62,first63,h,h3,plusex0,pluspolar62,stepO10,stepO18,stepO2,stepO3,stepO4,stepO5,stepO7,stepO8,stepO9,v,x]
                            ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO19|stepO19
                             ·linarith only[A,bad62,h,stepO11,stepO18,stepO19,stepO7,stepO8,x]
                             ·linarith only[A,bad62,old62,stepO11,stepO18,stepO19,stepO7,stepO8,x]
                           ·linarith only[A,C,U,U4,V,W,b0,bad62,c0,first63,h,h3,old62,plusex0,pluspolar62,stepO11,stepO17,stepO2,stepO3,stepO5,stepO7,stepO8,stepO9,v,x]
                          ·linarith only[C,E,G,L,U,plusex0,pluspolar62,stepO10,stepO13,stepO15,stepO16,stepO2,stepO3,stepO4,stepO5,stepO6,stepO7,stepO8,stepO9,v]
                         ·linarith only[C,G,U,U4,V,W,b0,bad62,first63,h,h3,plusex0,pluspolar62,stepO10,stepO11,stepO14,stepO15,stepO2,stepO3,stepO4,stepO5,stepO6,stepO7,stepO8,stepO9,v]
                    ·linarith only[A,C,E,G,I,U,U4,V,W,b0,bad62,d9,first63,h,h3,old62,plusex0,pluspolar62,stepO10,stepO2,stepO3,stepO5,stepO7,stepO8,v,x]
                  ·linarith only[A,C,E,G,I,U,U4,V,W,b0,bad62,c,c0,d9,first63,h,h3,plusex0,pluspolar62,stepO2,stepO3,stepO5,stepO6,stepO8,v,x]
                 ·linarith only[A,C,E,G,I,U,U4,V,W,b0,bad62,c,c0,first63,h,h3,old62,plusex0,pluspolar62,stepO2,stepO3,stepO4,stepO5,stepO7,v,x]
               ·linarith only[A,C,E,G,I,U,U4,V,W,b0,bad62,c,c3,d9,first63,h,h3,n,plusex0,pluspolar62,score62,stepO2,stepO3,stepO5,v,x]
             ·linarith only[F,L,a8,b8,pluspolar62,stepO0,stepO3]
           ·linarith only[A,E,F,G,I,U,U4,V,W,a8,b0,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62,stepO1,v,x]
          ·linarith only[A,C,E,F,G,I,U,U4,V,W,a8,b0,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62,stepO0,v,x]
     ·rcases c with c|c|c
      ·linarith only[C,F,L,U4,V,a0,a8,b3,b8,bad62,c,c0,d9,e2,first63,n,p,plusex0,pluspolar62,x,xrOdd]
      ·linarith only[L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62,x,xrOdd]
      ·rcases b0 with b0|b0
       ·linarith only[C,F,L,U4,V,a0,a8,b0,b3,b8,bad62,c,c0,d9,first63,n,p,plusex0,pluspolar62,xrOdd]
       ·linarith only[A,C,F,L,M,U4,a0,a8,b0,b3,b8,bad62,c,c0,d9,n,p,plusex0,pluspolar62,xrOdd]
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
       ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
       ·linarith only[A,C,E,F,G,I,Q9,U4,V,W,a0,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
       ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
       ·rcases oddGap64 (o) (0) with stepO0|stepO0
        ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (-1) with stepO1|stepO1
         ·linarith only[A,C,E,F,G,I,U4,V,W,a8,b8,bad62,c,c0,first63,h,n,plusex0,pluspolar62,q,stepO0,stepO1,x]
         ·rcases oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (0) with stepO2|stepO2
          ·rcases oddGap64 (2*o+i+y) (1) with stepO3|stepO3
           ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (0) with stepO4|stepO4
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
             ·linarith only[bad62,h,n,stepO5]
             ·rcases oddGap64 (i) (0) with stepO6|stepO6
              ·linarith only[C,E,F,G,I,U4,V,W,a8,b8,bad62,c,first63,h,h3,plusex0,stepO1,stepO5,stepO6,x]
              ·linarith only[C,E,F,G,I,V,a8,b8,bad62,c,c0,d9,first63,h,h3,p,plusex0,pluspolar62,stepO1,stepO5,stepO6,x]
            ·linarith only[C,F,G,I,L,V,a8,b8,bad62,c,d9,first63,h,n,plusex0,pluspolar62,q,stepO1,stepO4,x]
           ·linarith only[C,E,F,G,I,V,a8,b8,bad62,c,c0,first63,h,h3,n,plusex0,pluspolar62,q,stepO0,stepO3,x]
          ·linarith only[C,E,F,G,I,U4,V,W,a8,b8,bad62,c,c0,d9,first63,h3,n,p,plusex0,pluspolar62,stepO1,stepO2,x]
        ·linarith only[C,E,F,G,M,U4,V,W,a8,b8,bad62,c,c0,c1,first63,h,h3,n,plusex0,pluspolar62,q,score62,stepO0,x]
     ·rcases c with c|c|c
      ·linarith only[A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd]
      ·linarith only[L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62,x,xrOdd]
      ·linarith only[A,C,E,F,G,I,L,U4,V,a0,a8,b8,bad62,c,c0,d9,first63,n,p,plusex0,pluspolar62,x,xrOdd]
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases c with c|c|c
      ·linarith only[D,L,Q9,V,W,Xh,a0,bad62,c,d9,e2,first63,h,plusex0,pluspolar62,q]
      ·linarith only[Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0]
      ·rcases C with C|C
       ·rcases oddGap64 (i) (0) with stepO0|stepO0
        ·linarith only[C,D,F,Q9,V,W,a0,a8,b3,b8,bad62,c,c0,d9,first63,n,plusex0,pluspolar62,q,score62,stepO0]
        ·linarith only[C,D,F,M,Q9,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,h,n,old62,plusex0,pluspolar62,q,stepO0]
       ·linarith only[C,D,E,F,G,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c1,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62]
     ·rcases c with c|c|c
      ·linarith only[D,L,Q9,V,Xh,bad62,c,d9,e2,first63,h,plusex0,pluspolar62,q,x,xrOdd]
      ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
      ·rcases oddGap64 (z) (0) with stepO0|stepO0
       ·linarith only[D,F,Q9,V,Xh,a8,b8,bad62,c,c0,c1,d9,e7,first63,plusex0,pluspolar62,q,score62,stepO0,xrOdd]
       ·linarith only[D,F,Q9,V,Xh,a8,b8,bad62,c,c0,c1,d9,e7,first63,h,plusex0,pluspolar62,q,stepO0,xrOdd]
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·linarith only[C,F,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62]
        ·linarith only[C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x]
        ·linarith only[C,F,M,Q9,U4,V,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,n,old62,plusex0,pluspolar62]
       ·rcases c with c|c|c
        ·linarith only[C,F,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62,score62,x,xrOdd]
        ·linarith only[C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd]
        ·rcases b0 with b0|b0
         ·linarith only[C,F,M,Q9,U4,V,a8,b0,b3,b8,bad62,c,d9,e7,first63,h3,n,plusex0,pluspolar62,score62,xrOdd]
         ·rcases q3 with q3|q3
          ·rcases oddGap64 (R-1*g₁+P) (0) with stepO0|stepO0
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO2|stepO2
             ·linarith only[A,C,D,F,I,M,U4,a8,b1,b3,b8,d9,h,h3,j,plusex0,pluspolar62,q3,stepO2]
             ·rcases oddGap64 (uu) (0) with stepO3|stepO3
              ·rcases oddGap64 (yr) (0) with stepO4|stepO4
               ·rcases oddGap64 (H) (0) with stepO5|stepO5
                ·rcases oddGap64 (uu) (-1) with stepO6|stepO6
                 ·linarith only[F,L,a8,b3,b8,pluspolar62,stepO6]
                 ·rcases oddGap64 (w) (-1) with stepO7|stepO7
                  ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO8|stepO8
                   ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO9|stepO9
                    ·rcases oddGap64 (o+z-1*i+e-1*m+4*g₁) (0) with stepO10|stepO10
                     ·rcases oddGap64 (a) (1) with stepO11|stepO11
                      ·rcases oddGap64 (g-3*g₁+P) (1) with stepO12|stepO12
                       ·linarith only[A,C,D,I,M,a8,b1,b8,d9,h,j,p,plusex0,pluspolar62,q3,stepO12,stepO6,stepO8,stepO9,xrOdd]
                       ·linarith only[D,a8,b3,b8,p,pluspolar62,stepO0,stepO11,stepO12,stepO3]
                      ·linarith only[A,C,D,I,M,U4,a8,b1,b8,h,h3,j,p,plusex0,pluspolar62,q3,stepO11,stepO6,stepO8,stepO9,xrOdd]
                     ·linarith only[A,C,D,I,M,U4,a8,b1,b8,d9,h,h3,j,plusex0,pluspolar62,q3,stepO10,stepO6,stepO8,stepO9,xrOdd]
                    ·linarith only[bad62,c,h,n,stepO9]
                   ·linarith only[F,L,a8,b8,pluspolar62,stepO3,stepO8]
                  ·linarith only[A,C,D,F,I,U4,a8,b1,b8,bad62,c,d9,h,h3,j,n,p,plusex0,pluspolar62,q3,stepO6,stepO7,xrOdd]
                ·linarith only[A,C,D,F,I,M,a8,b1,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q3,stepO0,stepO5,xrOdd]
               ·linarith only[A,D,F,I,M,U4,a8,b1,b8,bad62,c,d9,h,h3,j,n,p,plusex0,pluspolar62,q3,stepO4,xrOdd]
              ·linarith only[A,C,D,F,I,M,U4,a8,b1,b8,bad62,c,d9,h,h3,j,n,p,plusex0,pluspolar62,q3,stepO3,xrOdd]
            ·linarith only[A,C,D,F,I,M,U4,a8,b1,b3,b8,c,d9,h,h3,j,plusex0,pluspolar62,q3,stepO1]
           ·linarith only[A,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,stepO0]
          ·rcases oddGap64 (uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (yr) (0) with stepO1|stepO1
            ·rcases oddGap64 (uu) (-1) with stepO2|stepO2
             ·linarith only[F,L,a8,b3,b8,pluspolar62,stepO2]
             ·rcases oddGap64 (s+T+g₁) (-1) with stepO3|stepO3
              ·linarith only[A,C,D,M,a8,b0,b8,bad62,d9,h,h9,n,p,plusex0,pluspolar62,stepO2,stepO3]
              ·rcases oddGap64 (k+2*i-1*m) (0) with stepO4|stepO4
               ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO5|stepO5
                ·rcases oddGap64 (R-1*g₁+P) (-2) with stepO6|stepO6
                 ·rcases oddGap64 (d) (-1) with stepO7|stepO7
                  ·linarith only[A,C,F,M,a0,a8,b0,b3,b8,bad62,c,d9,e7,h,n,plusaug20,plusex0,stepO2,stepO6,stepO7]
                  ·linarith only[A,C,F,M,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusaug20,plusex0,stepO2,stepO6,stepO7]
                 ·rcases oddGap64 (d) (-1) with stepO7|stepO7
                  ·linarith only[A,D,I,W,a0,a7,a8,b3,b8,c3,d9,e7,pluspolar62,q3,stepO0,stepO4,stepO6,stepO7]
                  ·rcases oddGap64 (d) (0) with stepO8|stepO8
                   ·rcases oddGap64 (i+H) (0) with stepO9|stepO9
                    ·linarith only[A,C,M,U4,W,a7,b0,bad62,c,d9,h,h9,j,n,plusex0,pluspolar62,q3,stepO2,stepO5,stepO7,stepO9]
                    ·rcases oddGap64 (R-1*g₁+P) (-1) with stepO10|stepO10
                     ·rcases oddGap64 (i+y) (0) with stepO11|stepO11
                      ·linarith only[A,C,M,U4,W,b0,bad62,c,d9,h,h9,n,plusex0,pluspolar62,stepO10,stepO11,stepO2,stepO5,stepO7]
                      ·rcases oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (1) with stepO12|stepO12
                       ·linarith only[A,C,M,a7,b0,b3,bad62,c,d9,n,p,plusex0,pluspolar62,stepO10,stepO11,stepO12,stepO2,stepO4,stepO7]
                       ·rcases oddGap64 (2*o-1*z+i+y) (0) with stepO13|stepO13
                        ·linarith only[D,W,a8,b1,b8,c3,d9,h,h3,pluspolar62,q3,stepO0,stepO12,stepO13,stepO5,stepO6,stepO8]
                        ·rcases oddGap64 (z-1*i-1*y) (-1) with stepO14|stepO14
                         ·rcases oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (2) with stepO15|stepO15
                          ·rcases oddGap64 (i) (0) with stepO16|stepO16
                           ·linarith only[A,C,M,b0,b1,bad62,c,h,n,plusex0,pluspolar62,stepO10,stepO11,stepO12,stepO14,stepO16,stepO2,stepO5,stepO7]
                           ·rcases oddGap64 (g-3*g₁+P) (-1) with stepO17|stepO17
                            ·linarith only[W,a0,a7,b3,c3,d9,pluspolar62,q3,stepO11,stepO15,stepO16,stepO17,stepO4,stepO6]
                            ·linarith only[D,W,a7,a8,b3,b8,c3,p,pluspolar62,q3,stepO0,stepO16,stepO17,stepO4,stepO6,stepO8]
                          ·linarith only[A,C,M,W,b0,b1,bad62,c,c3,h,n,plusex0,pluspolar62,q3,stepO10,stepO11,stepO14,stepO15,stepO2,stepO5,stepO7]
                         ·linarith only[A,C,M,W,a7,b0,bad62,c,c3,h,n,plusex0,pluspolar62,q3,stepO10,stepO11,stepO13,stepO14,stepO2,stepO5,stepO7]
                     ·linarith only[A,C,D,I,M,U4,W,a7,a8,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,q3,stepO10,stepO2,stepO5,stepO7]
                   ·linarith only[A,C,M,U4,W,a7,b0,bad62,c,c3,h,h3,h9,n,p,plusex0,pluspolar62,q3,stepO2,stepO5,stepO8]
                ·linarith only[F,L,a8,b8,pluspolar62,stepO0,stepO5]
               ·linarith only[A,C,D,M,a8,b0,b8,bad62,c,d9,h9,n,p,plusex0,pluspolar62,stepO2,stepO4]
            ·linarith only[A,D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO1]
           ·linarith only[A,C,D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO0]
      ·rcases c with c|c|c
       ·linarith only[C,D,L,U4,V,a0,a5,a8,b3,b8,bad62,c,d9,first63,h,n,plusex0,pluspolar62,q,x,xrOdd]
       ·linarith only[D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd]
       ·rcases b0 with b0|b0
        ·rcases v with v|v
         ·rcases Q9 with Q9|Q9
          ·rcases oddGap64 (2*d-2*R+T+2*g-1*uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO2|stepO2
             ·rcases oddGap64 (s-1*e-1*m+uu+g₁) (-1) with stepO3|stepO3
              ·linarith only[C,Q9,W,a0,a8,b3,b8,bad62,c0,d9,h,n,p,plusex0,pluspolar62,stepO2,stepO3,v]
              ·rcases oddGap64 (7*o-2*z+12*i-6*R+8*T+2*w+10*g-8*e+6*yr+8*g₁+4*P+2*exc) (-3) with stepO4|stepO4
               ·linarith only[C,Q9,W,a0,a8,b8,c0,d9,h,p,plusex0,pluspolar62,stepO1,stepO2,stepO3,stepO4,v]
               ·rcases oddGap64 (o-2*R+T+2*g-1*uu) (-1) with stepO5|stepO5
                ·linarith only[C,F,L,M,Q9,W,a0,a8,b8,c0,d9,h,p,plusex0,pluspolar62,stepO2,stepO5]
                ·rcases oddGap64 (yr+rB) (0) with stepO6|stepO6
                 ·linarith only[C,F,L,a8,b3,b8,pluspolar62,stepO6,xrOdd]
                 ·rcases oddGap64 (uu+rB) (0) with stepO7|stepO7
                  ·linarith only[F,L,a8,b3,b8,pluspolar62,stepO7,xrOdd]
                  ·rcases oddGap64 (4*s-1*π₀+4*uu+4*g₁) (0) with stepO8|stepO8
                   ·linarith only[F,Q9,W,a0,a8,bad62,c0,h,n,p,plusex0,pluspolar62,stepO2,stepO3,stepO5,stepO6,stepO7,stepO8,v]
                   ·rcases oddGap64 (4*e+4*m-1*π₀) (0) with stepO9|stepO9
                    ·linarith only[F,Q9,W,a0,a8,b8,c0,h,p,plusex0,pluspolar62,stepO1,stepO2,stepO5,stepO6,stepO8,stepO9,v]
                    ·rcases oddGap64 (8*s-7*o+2*z-12*i+6*R-8*T-2*w-10*g-8*m-6*yr+8*uu-4*P-2*exc) (2) with stepO10|stepO10
                     ·rcases oddGap64 (7*o-2*z+12*i-6*R+16*T+2*w+10*g+8*m+6*yr-8*uu+8*g₁+4*P+2*exc) (-3) with stepO11|stepO11
                      ·linarith only[C,M,Q9,W,a0,a8,b8,c0,h,p,plusaug20,plusex0,stepO10,stepO11,stepO2,stepO5,stepO8,stepO9]
                      ·rcases oddGap64 (d+3*o-1*z+6*i-3*R+4*T+w+5*g+4*m-1*π₀+3*yr+4*g₁+2*P+exc) (0) with stepO12|stepO12
                       ·rcases oddGap64 (T+m-1*uu) (-1) with stepO13|stepO13
                        ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (0) with stepO14|stepO14
                         ·rcases oddGap64 (8*R+T+2*w-4*g+12*e+8*m-2*π₀+6*yr+7*uu+8*g₁+4*P+2*exc) (0) with stepO15|stepO15
                          ·rcases oddGap64 (s-1*m+uu+g₁) (1) with stepO16|stepO16
                           ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+w-3*g+3*yr+4*uu+4*g₁+2*P+exc) (3) with stepO17|stepO17
                            ·rcases oddGap64 (7*o-2*z+12*i-6*R+8*T+2*w+10*g-8*e+6*yr+8*g₁+4*P+2*exc) (-2) with stepO18|stepO18
                             ·rcases oddGap64 (5*z+12*i+8*R+T+2*w-4*g+6*yr+7*uu+8*g₁+4*P+2*exc) (6) with stepO19|stepO19
                              ·rcases oddGap64 (4*e+4*m-1*π₀) (1) with stepO20|stepO20
                               ·rcases oddGap64 (w) (-1) with stepO21|stepO21
                                ·rcases oddGap64 (exc) (0) with stepO22|stepO22
                                 ·rcases oddGap64 (l+o+2*T+2*g+2*yr-2*uu) (-1) with stepO23|stepO23
                                  ·linarith only[C,Q9,W,a0,a8,b8,bad62,c0,h,plusex0,pluspolar62,stepO1,stepO10,stepO15,stepO17,stepO18,stepO23,stepO9,v]
                                  ·rcases oddGap64 (4*T+π₀) (-1) with stepO24|stepO24
                                   ·rcases oddGap64 (k+2*e-1*m) (0) with stepO25|stepO25
                                    ·rcases oddGap64 (o-1*m+3*yr+4*uu+2*P+exc) (0) with stepO26|stepO26
                                     ·rcases oddGap64 (z-1*i-1*R+g-1*P-1*rB) (-2) with stepO27|stepO27
                                      ·linarith only[W,a0,b8,plusaug20,plusex0,pluspolar62,stepO1,stepO12,stepO2,stepO26,stepO27,stepO5,stepO6,stepO8]
                                      ·linarith only[Q9,h,stepO0,stepO11,stepO14,stepO19,stepO27]
                                     ·linarith only[M,a8,c0,d9,stepO0,stepO11,stepO13,stepO15,stepO18,stepO2,stepO26,stepO9]
                                    ·linarith only[a8,bad62,n,stepO1,stepO11,stepO13,stepO18,stepO20,stepO25]
                                   ·linarith only[C,M,Q9,W,a0,a8,c0,h,p,plusex0,stepO1,stepO15,stepO18,stepO19,stepO2,stepO24,stepO8,stepO9]
                                 ·linarith only[Q9,W,a0,a8,b8,c0,h,p,stepO1,stepO15,stepO18,stepO19,stepO2,stepO22,stepO6,stepO8,stepO9,v]
                                ·linarith only[Q9,W,a0,a8,b8,c0,h,p,plusex0,stepO1,stepO15,stepO18,stepO19,stepO2,stepO21,stepO6,stepO8,stepO9]
                               ·linarith only[C,Q9,W,b8,c0,h,plusex0,pluspolar62,stepO1,stepO12,stepO14,stepO15,stepO19,stepO2,stepO20,stepO3,stepO4,v]
                              ·linarith only[C,Q9,W,a8,b8,c0,d9,h,plusex0,pluspolar62,stepO1,stepO15,stepO17,stepO18,stepO19,stepO6,stepO8,v]
                             ·linarith only[F,Q9,W,b8,c0,h,plusaug20,plusex0,stepO1,stepO12,stepO14,stepO15,stepO18,stepO2,stepO6,stepO8,stepO9,v]
                            ·linarith only[C,M,Q9,W,a8,b8,c0,h,plusaug20,plusex0,stepO11,stepO12,stepO14,stepO15,stepO17,stepO2,stepO9]
                           ·linarith only[C,M,Q9,W,a8,b8,c0,h,plusaug20,plusex0,stepO1,stepO10,stepO12,stepO14,stepO15,stepO16,stepO2,stepO9]
                          ·linarith only[C,M,Q9,W,a8,b8,c0,d9,h,plusex0,stepO1,stepO12,stepO13,stepO15,stepO2,stepO3,stepO4,stepO5]
                         ·linarith only[Q9,W,a0,a8,b8,c0,h,plusaug20,plusex0,stepO0,stepO1,stepO12,stepO14,stepO2,stepO6,stepO8,stepO9,v]
                        ·linarith only[Q9,W,a0,b8,c0,h,p,plusex0,pluspolar62,stepO1,stepO13,stepO2,stepO5,stepO6,stepO8,stepO9,v]
                       ·linarith only[C,F,M,Q9,W,a0,b3,b8,c0,h,p,plusaug20,plusex0,pluspolar62,stepO12,stepO2,stepO5]
                     ·linarith only[C,M,Q9,W,a0,a8,b8,c0,h,p,plusaug20,plusex0,stepO1,stepO10,stepO2,stepO4,stepO5,stepO9]
             ·linarith only[bad62,c,h,n,stepO2]
            ·linarith only[C,F,Q9,W,a0,a8,b3,b8,c,c0,d9,h,p,plusex0,pluspolar62,stepO1,v]
           ·linarith only[C,F,Q9,W,a0,a8,b3,b8,bad62,c,c0,h,n,p,plusex0,pluspolar62,stepO0,v]
          ·rcases oddGap64 (4*d+2*i-4*H+2*T+4*g-1*m+2*xr-2*uu) (-2) with stepO0|stepO0
           ·rcases oddGap64 (2*o-4*H+2*T+4*g+2*e-1*m+2*xr-2*uu) (-1) with stepO1|stepO1
            ·linarith only[C,F,L,M,Q9,a8,b0,b1,b8,bad62,c,c0,d9,e7,h,n,plusex0,pluspolar62,stepO1,xrOdd]
            ·rcases oddGap64 (4*H-4*g+2*e+m-2*xr+4*P) (1) with stepO2|stepO2
             ·linarith only[C,F,L,Q9,a7,a8,b0,b8,bad62,c,c0,d9,e7,n,plusex0,pluspolar62,stepO0,stepO2,v,xrOdd]
             ·rcases oddGap64 (4*k-1*π₀) (-1) with stepO3|stepO3
              ·linarith only[C,Q9,a8,b0,b1,b8,bad62,c,c0,d9,e7,h3,n,plusex0,pluspolar62,stepO0,stepO2,stepO3,v,xrOdd]
              ·rcases oddGap64 (3*s+m-1*π₀+3*uu+3*g₁) (0) with stepO4|stepO4
               ·rcases oddGap64 (uu) (-1) with stepO5|stepO5
                ·linarith only[F,L,a8,b3,b8,pluspolar62,stepO5]
                ·linarith only[C,Q9,a8,b1,b3,bad62,c0,d9,h,h3,n,plusex0,stepO1,stepO2,stepO4,stepO5,v]
               ·linarith only[C,L,M,Q9,a7,a8,b0,b8,bad62,c,c0,d9,e7,h,n,plusex0,pluspolar62,stepO1,stepO4,xrOdd]
           ·linarith only[C,F,L,Q9,a7,a8,b0,b3,b8,bad62,c,c0,d9,h3,n,plusex0,pluspolar62,stepO0,v,xrOdd]
         ·linarith only[C,D,E,G,U,U4,V,a0,a8,b0,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,q,score62,v,xrOdd]
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·rcases oddGap64 (yr-1*uu) (0) with stepO1|stepO1
          ·rcases oddGap64 (k-1*m) (0) with stepO2|stepO2
           ·rcases oddGap64 (s+T+g₁) (-1) with stepO3|stepO3
            ·linarith only[A,C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,d9,h,h9,n,p,plusex0,pluspolar62,stepO3,xrOdd]
            ·rcases oddGap64 (T+m-1*uu) (-1) with stepO4|stepO4
             ·linarith only[A,C,D,M,U4,a0,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO0,stepO4,xrOdd]
             ·rcases oddGap64 (yr) (-1) with stepO5|stepO5
              ·rcases oddGap64 (d) (3) with stepO6|stepO6
               ·rcases oddGap64 (R-1*g₁+P) (2) with stepO7|stepO7
                ·linarith only[C,D,U4,a0,a8,b0,b3,b8,d9,h9,p,pluspolar62,stepO2,stepO5,stepO7,xrOdd]
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO8|stepO8
                 ·linarith only[bad62,h,n,stepO8]
                 ·linarith only[C,D,L,M,U4,a0,a8,b0,b3,b8,c,d9,h9,p,plusex0,pluspolar62,stepO2,stepO7,stepO8,xrOdd]
               ·linarith only[C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO6,xrOdd]
              ·rcases oddGap64 (yr) (0) with stepO6|stepO6
               ·rcases oddGap64 (e) (0) with stepO7|stepO7
                ·linarith only[D,L,M,U4,a0,b0,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO1,stepO4,stepO5,stepO7,xrOdd]
                ·rcases oddGap64 (rB) (1) with stepO8|stepO8
                 ·rcases oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (0) with stepO9|stepO9
                  ·rcases oddGap64 (y) (1) with stepO10|stepO10
                   ·rcases oddGap64 (y) (0) with stepO11|stepO11
                    ·rcases oddGap64 (w) (0) with stepO12|stepO12
                     ·rcases oddGap64 (w) (-1) with stepO13|stepO13
                      ·rcases oddGap64 (exc) (1) with stepO14|stepO14
                       ·rcases oddGap64 (exc) (0) with stepO15|stepO15
                        ·rcases oddGap64 (d) (1) with stepO16|stepO16
                         ·rcases oddGap64 (R-1*g₁+P) (1) with stepO17|stepO17
                          ·rcases oddGap64 (d) (0) with stepO18|stepO18
                           ·linarith only[C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62,stepO18,stepO2,stepO6,xrOdd]
                           ·rcases oddGap64 (g-3*g₁+P) (2) with stepO19|stepO19
                            ·linarith only[b0,h9,p,pluspolar62,stepO0,stepO17,stepO18,stepO19,stepO7,stepO9]
                            ·linarith only[C,D,L,U4,a8,b3,b8,p,pluspolar62,stepO16,stepO17,stepO19,stepO2,stepO6,xrOdd]
                          ·linarith only[C,D,L,M,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO16,stepO17,stepO5]
                         ·rcases oddGap64 (g-3*g₁+P) (5) with stepO17|stepO17
                          ·linarith only[D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO16,stepO17,stepO5,stepO7]
                          ·linarith only[C,D,L,M,U4,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO17,stepO6,xrOdd]
                        ·rcases oddGap64 (d) (0) with stepO16|stepO16
                         ·linarith only[C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62,stepO16,stepO2,stepO6,xrOdd]
                         ·rcases oddGap64 (g-3*g₁+P) (2) with stepO17|stepO17
                          ·linarith only[D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,pluspolar62,stepO15,stepO16,stepO17,stepO5,stepO7]
                          ·linarith only[C,D,L,M,U4,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,pluspolar62,stepO15,stepO17,stepO6,xrOdd]
                       ·linarith only[C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,pluspolar62,stepO14,stepO6,xrOdd]
                      ·rcases oddGap64 (exc) (0) with stepO14|stepO14
                       ·rcases oddGap64 (d) (0) with stepO15|stepO15
                        ·linarith only[C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62,stepO15,stepO2,stepO6,xrOdd]
                        ·rcases oddGap64 (g-3*g₁+P) (2) with stepO16|stepO16
                         ·linarith only[D,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO13,stepO15,stepO16,stepO5,stepO7]
                         ·linarith only[C,D,L,U4,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO13,stepO16,stepO6,xrOdd]
                       ·linarith only[C,D,L,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,pluspolar62,stepO13,stepO14,stepO6,xrOdd]
                     ·linarith only[C,D,L,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO12,stepO6,xrOdd]
                    ·rcases oddGap64 (w) (-1) with stepO12|stepO12
                     ·rcases oddGap64 (exc) (0) with stepO13|stepO13
                      ·rcases oddGap64 (d) (0) with stepO14|stepO14
                       ·linarith only[C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62,stepO14,stepO2,stepO6,xrOdd]
                       ·rcases oddGap64 (R-1*g₁+P) (1) with stepO15|stepO15
                        ·linarith only[U4,b0,p,stepO0,stepO11,stepO14,stepO15,stepO2,xrOdd]
                        ·linarith only[C,D,L,M,U4,a8,b0,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO11,stepO15,stepO5,xrOdd]
                      ·linarith only[C,D,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,n,p,pluspolar62,stepO11,stepO13,stepO2,stepO6,xrOdd]
                     ·linarith only[C,D,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO11,stepO12,stepO2,stepO6,xrOdd]
                   ·linarith only[C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO10,stepO6,xrOdd]
                  ·linarith only[C,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO6,stepO9,xrOdd]
                 ·linarith only[C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO6,stepO8]
               ·linarith only[A,D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO6]
           ·linarith only[A,C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h9,n,p,plusex0,pluspolar62,stepO2,xrOdd]
          ·linarith only[A,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO1,xrOdd]
         ·linarith only[A,C,D,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62,stepO0,xrOdd]
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0]
        ·linarith only[A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x]
        ·linarith only[C,D,E,F,G,Q9,U4,V,W,a0,a8,b8,bad62,c,c3,d9,e2,first63,h,n,old62,plusex0,x]
       ·rcases c with c|c|c
        ·linarith only[A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd]
        ·linarith only[Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd]
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
         ·rcases oddGap64 (b) (0) with stepO1|stepO1
          ·rcases oddGap64 (yy) (0) with stepO2|stepO2
           ·rcases oddGap64 (exc) (0) with stepO3|stepO3
            ·rcases oddGap64 (i-1*e) (-1) with stepO4|stepO4
             ·linarith only[A,C,E,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO4,x]
             ·rcases oddGap64 (d+P) (0) with stepO5|stepO5
              ·rcases oddGap64 (yr-1*zz) (0) with stepO6|stepO6
               ·rcases oddGap64 (s+T+g₁) (-1) with stepO7|stepO7
                ·linarith only[A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c0,d9,first63,h,h3,n,p,plusex0,stepO7,x]
                ·rcases oddGap64 (k+2*i-1*m) (0) with stepO8|stepO8
                 ·rcases oddGap64 (a-1*o-1*yy+R-1*g+zz) (0) with stepO9|stepO9
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO10|stepO10
                   ·linarith only[bad62,h,n,stepO10]
                   ·rcases oddGap64 (5*a-1*o-1*z+8*i-4*b+8*R+4*T+2*w-4*g+5*m+4*yr+4*g₁+2*P) (-1) with stepO11|stepO11
                    ·linarith only[bad62,first63,h,stepO0,stepO11,stepO7]
                    ·rcases oddGap64 (T) (-3) with stepO12|stepO12
                     ·rcases oddGap64 (i) (0) with stepO13|stepO13
                      ·linarith only[A,C,E,F,G,I,M,U4,V,W,a8,b8,c,c0,h,h3,plusex0,q,stepO10,stepO11,stepO12,stepO13,x]
                      ·linarith only[A,C,E,F,G,I,M,a8,b8,c,c0,d9,h3,p,plusex0,stepO10,stepO12,stepO13,x]
                     ·linarith only[A,C,E,F,G,I,U4,V,W,a5,a8,b8,c,d9,h,h3,plusex0,stepO10,stepO11,stepO12,x]
                  ·linarith only[A,C,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO9,x]
                 ·linarith only[bad62,n,stepO0,stepO8]
               ·linarith only[A,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO6,x]
              ·linarith only[A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO5]
            ·linarith only[A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,stepO3,x]
           ·linarith only[A,C,E,F,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO2,x]
          ·linarith only[A,C,E,F,G,I,M,U4,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO1,x]
         ·linarith only[A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,p,plusex0,stepO0,x]
      ·rcases c with c|c|c
       ·linarith only[A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd]
       ·linarith only[D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd]
       ·linarith only[C,D,E,G,L,M,U4,a0,a5,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,q,x,xrOdd]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
