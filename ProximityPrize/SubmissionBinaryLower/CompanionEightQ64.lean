import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64eightQ {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz fee creditW restG restX restE:ℤ}
 (d4:0≤ b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (c1:0≤ -H+e)
 (a1:0≤ a)
 (V:0≤ z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (b8:0≤ 1+2*d-o)
 (a7:0≤ -a-2*d+3*o+i)
 (b4:0≤ g)
 (a9:0≤ yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (b1:0≤ -2*l+4*i+3*m)
 (c2:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (D:0≤ 2*a+2*i+4*R+m)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (M:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (d3:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (c9:0≤ 17*k-l-20*s+5*a+10*d-3*o-3*z+56*i-8*b+yy+2*R+4*H)
 (K:0≤ 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+yy+4*R+4*H)
 (I:0≤ -R+T∨0≤ -8+R-T)
 (b5:0≤ -1-d∨0≤ d)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(8)∨0≤ (R-T)-(16))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug21:0≤ a+R+zz-o-g-yy)
 (plusaug26:0≤ 1-i)
 (pluscongrestG2:0≤ restG-(g-yy)+(-8)∨0≤ (g-yy)-restG-(0))
 (pluscongrestG3:0≤ restG-(g-yy)+(0)∨0≤ (g-yy)-restG-(8))
 (plusex8152:0≤ (-8)-(xr+yr+g-yy-restE+(-2)*(g-yy))∨0≤ (xr+yr+g-yy-restE+(-2)*(g-yy))-(0))
 (plusex822:0≤ (4)-(zz)∨0≤ (zz)-(8))
 (plusex860:0≤ (-8)-(xr-restX+(-2)*(xr))∨0≤ (xr-restX+(-2)*(xr))-(0))
 (plusex872:0≤ (-8)-(xr-restX+(-2)*(zz))∨0≤ (xr-restX+(-2)*(zz))-(0))
 (plusex88:0≤ (-4)-(yr)∨0≤ (yr)-(0))
 (plusex881:0≤ (0)-(xr-restX+(-2)*(g-yy))∨0≤ (xr-restX+(-2)*(g-yy))-(8))
 (plushirestE:0≤ 4-restE)
 (plushirestG:0≤ 4-restG)
 (plushirestX:0≤ 4-restX)
 (pluslorestE:0≤ restE)
 (pluslorestG:0≤ restG)
 (pluslorestX:0≤ restX)
 (plusmixB:0≤ 4*fee+restX+yr∨0≤ 4*fee-zz+yr+restG)
 (plusmixE:0≤ 4*fee+restE∨0≤ 4*fee-uu+yr+restG)
 (plusnewg:0≤ creditW-g+yy+restG)
 (plusnnI:0≤ i)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusred:0≤ -g∨0≤ -yy)
 (pluszz0:0≤ -zz∨0≤ zz-4):
 0≤2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*creditW+4*fee:=by
 by_contra! bad62
 rcases plusex8152 with plusex8152|plusex8152
 ·rcases plusex88 with plusex88|plusex88
  ·rcases I with I|I
   ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
    ·rcases plusred with plusred|plusred
     ·rcases b5 with b5|b5
      ·linarith only[b5,b6,b8,d2,plusred]
      ·rcases plusmixB with plusmixB|plusmixB
       ·rcases pluszz0 with pluszz0|pluszz0
        ·linarith only[V,a7,b1,b4,b5,b8,bad62,c3,d2,d3,d4,plusaug21,plusaug26,pluscongrestG2,plushirestG,plushirestX,plusmixB,plusnewg,pluszz0,y]
        ·rcases S with S|S|S
         ·linarith only[S,V,a1,a4,b2,b8,bad62,c3,d1,d2,plusex8152,plusex88,plushirestE,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,plusred,pluszz0,v,y]
         ·linarith only[S,d0,d1,plusex88,pluszz0,v]
         ·linarith only[I,S,W,a4,b4,b8,bad62,d0,d1,d2,plusex8152,plusex88,plushirestE,plushirestG,plushirestX,plusmixB,plusnewg,pluszz0,v,w,y]
       ·linarith only[V,a7,b1,b4,b5,b8,bad62,c3,d2,d3,d4,plusaug21,plusaug26,pluscongrestG2,plushirestG,plusmixB,plusnewg,y]
     ·linarith only[b4,pluscongrestG2,plushirestG,plusred]
    ·rcases plusmixB with plusmixB|plusmixB
     ·rcases plusex872 with plusex872|plusex872
      ·rcases S with S|S|S
       ·rcases plusred with plusred|plusred
        ·linarith only[S,a1,a4,a9,b8,bad62,c3,d1,d2,pluscongrestG2,plusex872,plusex88,plushirestX,plusmixB,plusnewg,plusnnI,plusred,v,w,y]
        ·rcases P with P|P
         ·linarith only[P,S,a0,a1,a4,a7,b8,bad62,c1,d0,d1,plusex872,plusex88,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,plusred,v]
         ·linarith only[P,S,a0,a1,a4,a7,b8,bad62,c1,c3,d1,plusex872,plusex88,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,plusred,v]
       ·linarith only[S,a4,a7,a9,b1,b8,bad62,d0,d1,d2,pluscongrestG2,plusex872,plusex88,plushirestX,plusmixB,plusnewg,v,w,y]
       ·linarith only[I,S,W,a4,b4,b8,bad62,d0,d1,d2,pluscongrestG2,plusex872,plusex88,plushirestX,pluslorestG,plusmixB,plusnewg,v,w,y]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[E,V,a7,a9,b1,b2,b6,b8,bad62,c1,c3,n,plusaug2,plusaug21,pluscongrestG2,plusex872,plusex88,plusmixB,plusnewg,y]
       ·linarith only[E,V,a7,a9,b1,b4,b6,bad62,c3,d3,d4,plusaug2,plusaug21,pluscongrestG2,plusex8152,plusex872,plusex88,plushirestE,plusmixB,plusnewg,plusnnI,r,y]
       ·linarith only[E,V,a1,a7,a9,b1,b6,b8,bad62,c3,d3,d4,plusaug2,plusaug21,pluscongrestG2,plusex8152,plusex872,plushirestE,plusmixB,plusnewg,plusnnI,r,v]
     ·rcases b5 with b5|b5
      ·rcases P with P|P
       ·rcases S with S|S|S
        ·linarith only[P,S,a0,a1,a7,a9,b1,b6,b8,bad62,c1,d0,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,plusnnI,v]
        ·linarith only[P,S,a0,a7,a9,b5,b6,b8,bad62,c1,d0,d2,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v]
        ·linarith only[I,P,S,a0,a7,a9,b5,b6,b8,bad62,c1,d0,d2,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v]
       ·rcases S with S|S|S
        ·linarith only[P,S,a1,a7,a9,b5,b6,b8,bad62,c3,d2,plusaug21,pluscongrestG2,plusmixB,plusnewg,r,v]
        ·linarith only[S,a7,a9,b5,b6,b8,bad62,d0,d2,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v,y]
        ·linarith only[I,S,a7,a9,b5,b6,b8,bad62,d0,d2,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v,y]
      ·rcases P with P|P
       ·rcases S with S|S|S
        ·linarith only[P,S,a0,a1,a7,a9,b1,b5,b6,bad62,c1,d0,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,plusnnI,v]
        ·linarith only[P,S,a0,a7,a9,b1,b4,b8,bad62,c1,d0,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v,y]
        ·linarith only[I,P,S,W,a0,a7,a9,b4,b8,bad62,c1,d0,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v]
       ·rcases plusex872 with plusex872|plusex872
        ·rcases S with S|S|S
         ·linarith only[P,S,V,a0,a1,a4,a7,b5,bad62,c1,c3,d1,d3,d4,pluscongrestG2,plusex872,plushirestX,plusmixB,plusnewg,plusnnI,v]
         ·linarith only[P,S,a4,d0,d1,plusex872,plusex88,plushirestX,v]
         ·linarith only[I,P,S,V,a4,b1,b4,b6,b8,bad62,d0,d1,d2,d3,d4,pluscongrestG2,plusex872,plusex88,plushirestX,plusmixB,plusnewg,r,v]
        ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
         ·linarith only[E,P,V,a7,a9,b1,b2,b5,b8,bad62,c1,c3,n,plusaug0,plusaug21,pluscongrestG2,plusex872,pluslorestX,plusmixB,plusnewg,y]
         ·linarith only[P,V,a7,a9,b1,b5,b8,bad62,c3,d2,d3,d4,plusaug0,plusaug21,pluscongrestG2,plusmixB,plusnewg,r,y]
         ·rcases S with S|S|S
          ·linarith only[P,S,a9,b5,bad62,c3,d2,plusaug0,plusaug21,pluscongrestG2,plusmixB,plusnewg,plusnnI,r,v,y]
          ·linarith only[S,a7,a9,b1,b8,bad62,d2,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v,y]
          ·linarith only[I,S,W,a7,a9,b4,b8,bad62,d0,d2,plusaug21,pluscongrestG2,plusex88,plusmixB,plusnewg,v,y]
   ·rcases plusmixB with plusmixB|plusmixB
    ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
     ·linarith only[I,V,W,a1,a4,b1,b2,b4,b6,b8,bad62,c3,plusaug26,pluscongrestG2,plusex8152,plushirestE,plushirestG,plushirestX,plusmixB,plusnewg,r,v]
     ·rcases S with S|S|S
      ·linarith only[I,S,W,a1,a9,b1,b8,bad62,c3,d2,plushirestG,plushirestX,plusmixB,plusnewg,y]
      ·linarith only[I,S,W,a9,b8,bad62,plusaug14,pluscongrestG2,plusex88,plushirestX,plusmixB,plusnewg,v]
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·linarith only[I,S,W,a1,a9,b1,b8,bad62,c3,plusaug26,pluscongrestG2,plusex88,plushirestX,plusmixB,plusnewg,pluspolar62,v]
       ·linarith only[S,W,a1,a9,b1,b8,bad62,d0,plusaug26,pluscongrestG2,plusex88,plushirestX,plusmixB,plusnewg,pluspolar62,v]
    ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
     ·linarith only[V,a7,b1,b4,b6,b8,bad62,c3,d2,d3,d4,plusaug21,plusaug26,pluscongrestG2,plushirestG,plusmixB,plusnewg,y]
     ·rcases pluszz0 with pluszz0|pluszz0
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases plusex872 with plusex872|plusex872
        ·rcases P with P|P
         ·linarith only[P,a4,plusex872,plushirestX,pluszz0]
         ·rcases S with S|S|S
          ·linarith only[P,S,V,a0,a1,a4,a7,b8,bad62,c1,c3,d1,d3,d4,pluscongrestG2,plusex872,plushirestX,plusmixB,plusnewg,plusnnI,v]
          ·linarith only[P,S,a4,d0,d1,plusex872,plusex88,plushirestX,v]
          ·linarith only[P,S,W,a1,a4,a9,b8,bad62,c3,d1,plusaug14,plusaug26,pluscongrestG2,plusex872,plushirestX,plusmixB,plusnewg,v,w]
        ·rcases P with P|P
         ·linarith only[E,I,P,V,W,a1,a7,a9,b1,b8,bad62,c3,d3,d4,plusaug21,pluscongrestG2,plusex872,pluslorestX,plusmixB,plusnewg,plusnnI,pluspolar62,r]
         ·rcases b5 with b5|b5
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[a1,a7,b5,b8,n,plusaug2]
           ·linarith only[a1,a7,b5,plusaug2,plusaug26]
           ·linarith only[E,V,a1,a7,a9,b1,b5,b8,bad62,c3,d3,d4,plusaug2,plusaug21,pluscongrestG2,plusex872,pluslorestX,plusmixB,plusnewg,pluspolar62,r]
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·linarith only[E,P,V,a7,a9,b1,b2,b5,b8,bad62,c1,c3,n,plusaug0,plusaug21,pluscongrestG2,plusex872,pluslorestX,plusmixB,plusnewg,y]
           ·linarith only[P,V,a7,a9,b1,b5,b8,bad62,c3,d2,d3,d4,plusaug0,plusaug21,pluscongrestG2,plusmixB,plusnewg,r,y]
           ·rcases S with S|S|S
            ·linarith only[P,S,a0,a9,b5,bad62,c1,c3,d2,plusaug0,plusaug21,pluscongrestG2,plusmixB,plusnewg,plusnnI,v,y]
            ·linarith only[I,P,S,W,a1,a7,a9,b5,bad62,c3,plusaug21,pluscongrestG2,plusex88,plushirestG,plusmixB,plusnewg,r,v]
            ·linarith only[S,W,a9,b4,b5,bad62,c3,plusaug0,plusaug21,pluscongrestG2,plusmixB,plusnewg,v]
       ·rcases P with P|P
        ·linarith only[I,P,V,W,a0,a7,a9,b1,b8,bad62,c1,d0,d3,d4,plusaug21,plusex88,plushirestG,plusmixB,plusnewg,pluspolar62,pluszz0,r]
        ·linarith only[I,P,V,W,a1,a7,a9,b1,b8,bad62,c3,d3,d4,plusaug21,plusex88,plushirestG,plusmixB,plusnewg,pluspolar62,pluszz0,r]
      ·linarith only[V,a1,a4,a9,b8,bad62,c3,d1,d3,d4,plusaug26,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestG,plusmixB,plusnewg,pluszz0,v,w]
  ·rcases plusmixB with plusmixB|plusmixB
   ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
    ·linarith only[V,a1,a4,b2,b4,b8,bad62,c3,d2,plusaug26,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestG,plushirestX,plusmixB,plusnewg,v,w,y]
    ·rcases P with P|P
     ·rcases pluszz0 with pluszz0|pluszz0
      ·linarith only[P,V,a0,a4,a7,a9,b2,b8,bad62,c1,c3,d3,d4,plusaug21,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestX,plusmixB,plusnewg,pluszz0,r]
      ·rcases S with S|S|S
       ·rcases plusex860 with plusex860|plusex860
        ·linarith only[E,S,a1,a7,a9,b8,bad62,d0,plusex8152,plusex860,plushirestE,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,r,v]
        ·linarith only[P,S,a1,a4,a7,a9,b8,bad62,d0,plusex8152,plusex860,plushirestE,plushirestG,plusmixB,plusnewg,plusnnI,r,v]
       ·linarith only[P,S,a4,a7,a9,b1,b8,bad62,d0,plusex8152,plushirestE,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,r,v,y]
       ·linarith only[P,S,W,a1,a4,a9,b8,bad62,c3,d1,plusaug26,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestX,plusmixB,plusnewg,pluszz0,v,w]
     ·rcases pluszz0 with pluszz0|pluszz0
      ·linarith only[P,V,a4,a7,a9,b2,b8,bad62,c3,d3,d4,plusaug21,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestX,plusmixB,plusnewg,plusnnI,pluszz0,r]
      ·rcases S with S|S|S
       ·linarith only[P,S,a1,a4,a7,b8,bad62,c3,d1,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestX,plusmixB,plusnewg,plusnnI,pluszz0,r,v]
       ·linarith only[P,S,a4,a7,a9,b1,b8,bad62,d0,d1,plusex8152,plushirestE,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,pluszz0,r,v,y]
       ·linarith only[P,S,W,a1,a4,a9,b8,bad62,c3,d1,plusaug26,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestX,plusmixB,plusnewg,pluszz0,v,w]
   ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
    ·linarith only[V,a4,a7,b2,b4,b8,bad62,c3,d2,d3,d4,plusaug21,plusaug26,pluscongrestG2,plusex8152,plusex88,plushirestE,plushirestG,plusmixB,plusnewg,w,y]
    ·rcases pluscongrestG3 with pluscongrestG3|pluscongrestG3
     ·rcases I with I|I
      ·rcases plusred with plusred|plusred
       ·linarith only[V,a4,a7,a9,b8,bad62,c3,c9,d2,d3,d4,plusaug21,plusaug26,pluscongrestG2,plusex8152,plusex88,plushirestE,plusmixB,plusnewg,plusred,w,y]
       ·rcases plusex872 with plusex872|plusex872
        ·rcases plusex860 with plusex860|plusex860
         ·linarith only[pluscongrestG3,plusex8152,plusex860,plusex88,plushirestE,plushirestG,plushirestX]
         ·rcases P with P|P
          ·rcases S with S|S|S
           ·linarith only[P,S,a0,a1,a4,b8,bad62,c1,d0,d1,pluscongrestG3,plusex8152,plusex860,plusex872,plushirestE,plushirestG,plusmixB,plusnewg,plusnnI,plusred,v]
           ·linarith only[P,S,a4,d0,d1,pluscongrestG3,plusex8152,plusex860,plusex872,plushirestE,plushirestG,v]
           ·linarith only[I,P,S,a4,d0,d1,plusex8152,plusex860,plusex872,plushirestE,v]
          ·rcases S with S|S|S
           ·linarith only[P,S,a0,a1,a4,b8,bad62,c1,c3,d1,pluscongrestG3,plusex860,plusex872,plusex88,plushirestG,plusmixB,plusnewg,plusnnI,plusred,v]
           ·linarith only[P,S,a4,d1,plusex860,plusex872,v]
           ·linarith only[I,P,S,a4,c3,d1,plusex8152,plusex860,plusex872,plusex88,plushirestE,v]
        ·linarith only[E,V,a7,a9,b1,b8,bad62,c3,d2,d3,d4,plusaug21,pluscongrestG2,plusex8152,plusex872,plusex88,plushirestE,pluslorestX,plusmixB,plusnewg,plusnnI,r,y]
      ·linarith only[I,V,W,a1,a4,a9,b8,bad62,c3,d3,d4,plusaug14,plusaug21,plusaug26,pluscongrestG3,plusex8152,plusex88,plushirestE,plushirestG,plusmixB,plusnewg,w]
     ·linarith only[V,a7,a9,b1,b8,bad62,c3,d2,d3,d4,plusaug14,plusaug21,plusaug26,pluscongrestG3,plushirestG,plusmixB,plusnewg,y]
 ·rcases plusmixB with plusmixB|plusmixB
  ·rcases plusex872 with plusex872|plusex872
   ·rcases pluszz0 with pluszz0|pluszz0
    ·linarith only[V,a4,a9,b4,b8,bad62,c3,c9,d2,d3,d4,plusaug21,plusaug26,plusex8152,plusex872,plushirestG,plushirestX,pluslorestE,plusmixB,plusnewg,pluszz0,w,y]
    ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
     ·rcases plusred with plusred|plusred
      ·rcases plusex860 with plusex860|plusex860
       ·rcases I with I|I
        ·rcases plusex822 with plusex822|plusex822
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[E,V,a7,b1,b2,b4,b6,b8,bad62,c1,c3,n,plusaug2,plusaug21,pluscongrestG2,plusex822,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,y]
          ·rcases S with S|S|S
           ·linarith only[D,E,S,a0,b6,bad62,c1,c3,plusaug2,plusaug21,pluscongrestG2,plusex822,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,v,y]
           ·linarith only[D,E,S,a0,b1,b4,bad62,c1,c3,plusaug2,pluscongrestG2,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,y]
           ·linarith only[E,I,S,W,a7,b4,bad62,c3,plusaug2,plusaug21,pluscongrestG2,plusex822,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,r,v]
          ·linarith only[plusaug2,plusred]
         ·rcases M with M|M
          ·linarith only[A,D,E,M,V,a0,bad62,c1,c3,d1,d4,old62,pluscongrestG2,plusex822,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,plusred,r,v,y]
          ·linarith only[A,D,E,M,V,a1,b1,bad62,c1,c3,c9,d4,pluscongrestG2,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,plusnnI,plusred,r,v]
        ·rcases M with M|M
         ·linarith only[A,E,I,M,V,W,a1,b1,b6,bad62,c3,d3,d4,pluscongrestG2,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,plusred,r,v]
         ·linarith only[A,E,I,M,V,W,a1,b1,b2,bad62,c1,c3,n,pluscongrestG2,plusex860,plushirestG,plushirestX,plusmixB,plusnewg,plusred,r,v]
       ·rcases plusex881 with plusex881|plusex881
        ·rcases P with P|P
         ·linarith only[P,a4,pluscongrestG2,plusex860,plusex881,plushirestG]
         ·linarith only[P,a4,c3,pluscongrestG2,plusex8152,plusex860,plusex881,plushirestG,pluslorestE]
        ·linarith only[D,K,V,a1,a4,b4,b6,b8,bad62,c3,d2,d3,d4,plusaug26,plusex860,plusex881,plushirestG,plusmixB,plusnewg,r,y]
      ·linarith only[b4,pluscongrestG2,plushirestG,plusred]
     ·rcases plusmixE with plusmixE|plusmixE
      ·rcases plusex860 with plusex860|plusex860
       ·rcases c2 with c2|c2
        ·linarith only[D,E,V,a1,a9,b1,b8,bad62,c2,c3,d3,d4,pluscongrestG2,plusex8152,plusex860,plushirestE,plushirestX,plusmixE,plusnewg,plusnnI,r]
        ·rcases S with S|S|S
         ·linarith only[E,S,a0,a1,b8,bad62,c1,c2,c3,d1,pluscongrestG2,plusex860,plushirestX,pluslorestG,plusmixB,plusnewg,plusnnI,pluszz0,v,y]
         ·linarith only[D,S,a1,a9,b8,bad62,c2,d1,plusaug26,pluscongrestG2,plushirestE,plusmixE,plusnewg,pluszz0,v,y]
         ·rcases I with I|I
          ·linarith only[D,E,I,S,a1,b4,b8,bad62,c2,d1,pluscongrestG2,plusex860,plushirestE,plushirestX,pluslorestG,plusmixE,plusnewg,pluszz0,r,v,y]
          ·rcases plusex822 with plusex822|plusex822
           ·linarith only[I,K,S,V,W,a1,a4,a9,b8,bad62,c3,c9,d1,d4,plusaug26,pluscongrestG2,plusex8152,plusex822,plusex872,plushirestX,plusmixE,plusnewg,w]
           ·rcases plusaug105 with plusaug105|plusaug105
            ·linarith only[A,D,K,S,a1,a9,bad62,c2,d1,d4,plusaug105,plusaug26,pluscongrestG2,plusex822,plushirestE,plusmixE,plusnewg,r,v,y]
            ·rcases pluspolar62 with pluspolar62|pluspolar62
             ·linarith only[E,V,W,a0,a1,a9,b1,b2,b8,bad62,c1,c2,c3,plusaug105,pluscongrestG2,plusex8152,plushirestX,plusmixB,plusmixE,plusnewg,pluspolar62,r,v]
             ·rcases plusex88 with plusex88|plusex88
              ·linarith only[S,W,a1,a9,b1,b8,bad62,d0,plusaug26,pluscongrestG2,plusex88,plushirestX,plusmixB,plusnewg,pluspolar62,v]
              ·rcases plusex881 with plusex881|plusex881
               ·linarith only[S,W,a1,a4,a9,b8,bad62,c3,d1,plusaug105,plusaug26,plusex872,plusex88,plusex881,plushirestG,plushirestX,plusmixB,plusnewg,v,w]
               ·rcases plusred with plusred|plusred
                ·linarith only[K,V,W,a1,a9,b1,b6,b8,bad62,c3,c9,d4,plusaug105,plusaug26,pluscongrestG2,plushirestE,plushirestX,plusmixB,plusmixE,plusnewg,plusred,r]
                ·rcases M with M|M
                 ·linarith only[A,M,S,W,a1,a4,bad62,c2,c3,d1,plusaug26,plusex872,plusex881,plushirestG,plushirestX,plusmixB,plusnewg,plusred,v,w,y]
                 ·rcases pluscongrestG3 with pluscongrestG3|pluscongrestG3
                  ·linarith only[A,E,M,S,V,W,a1,bad62,c1,c2,c3,c9,d1,d4,pluscongrestG3,plusex872,plusex88,plusex881,plushirestG,plusmixB,plusnewg,plusred,r,v]
                  ·linarith only[K,S,W,a1,a4,a9,b8,bad62,c3,d1,d4,plusaug26,pluscongrestG3,plusex872,plushirestE,plushirestX,plusmixB,plusmixE,plusnewg,v,w]
       ·linarith only[D,E,K,V,a1,a9,b8,bad62,c3,c9,d1,d2,d4,pluscongrestG2,plusex8152,plusex860,plusex872,plushirestG,pluslorestX,plusmixE,plusnewg,r,y]
      ·rcases I with I|I
       ·linarith only[D,I,K,V,a1,a9,b8,bad62,c3,c9,d1,d2,d4,d6,plusaug26,pluscongrestG2,plushirestG,plusmixE,plusnewg,pluszz0,r,y]
       ·rcases plusex860 with plusex860|plusex860
        ·rcases S with S|S|S
         ·linarith only[E,I,S,W,a0,a1,a9,b8,bad62,c1,c3,d1,d6,plusex8152,plushirestG,plushirestX,pluslorestE,plusmixB,plusmixE,plusnewg,plusnnI,pluszz0,v]
         ·linarith only[I,S,W,a9,b8,bad62,c3,d6,plusaug14,pluscongrestG2,plusmixE,plusnewg,v]
         ·rcases c2 with c2|c2
          ·linarith only[E,I,S,W,a0,a1,a9,b1,b8,bad62,c1,c2,c3,pluscongrestG2,plusex860,plushirestX,plusmixB,plusnewg,r]
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[E,I,S,W,a0,a1,a9,b1,b8,bad62,c1,c2,c3,pluscongrestG2,plusex860,plushirestX,plusmixB,plusnewg,pluspolar62,r]
           ·rcases plusex88 with plusex88|plusex88
            ·linarith only[S,W,a1,a9,b1,b8,bad62,d0,plusaug26,pluscongrestG2,plusex88,plushirestX,plusmixB,plusnewg,pluspolar62,v]
            ·rcases b5 with b5|b5
             ·rcases plusred with plusred|plusred
              ·linarith only[D,I,V,W,a1,b1,b5,b6,b8,bad62,c3,d1,d3,d4,plusaug26,pluscongrestG2,plushirestX,plusmixB,plusnewg,plusred,pluszz0]
              ·linarith only[S,W,a1,a4,b5,b8,bad62,c2,c3,d1,d6,plusaug26,plusex8152,plusex872,plushirestG,plushirestX,pluslorestE,plusmixE,plusnewg,plusred,v,w,y]
             ·rcases plusex822 with plusex822|plusex822
              ·linarith only[I,S,W,a1,a4,a9,b5,bad62,c3,d6,plusaug26,pluscongrestG2,plusex822,plusex872,plusex88,plushirestX,plusmixE,plusnewg,w]
              ·rcases plusaug105 with plusaug105|plusaug105
               ·linarith only[D,K,S,a1,a9,b8,bad62,c2,c3,d1,d4,d6,plusaug105,plusaug26,pluscongrestG2,plusex822,plusmixE,plusnewg,r,v,y]
               ·rcases plusex881 with plusex881|plusex881
                ·linarith only[S,W,a1,a4,a9,b5,b8,bad62,c3,plusaug105,plusaug26,plusex88,plusex881,plushirestG,plushirestX,plusmixB,plusnewg,v,w]
                ·rcases M with M|M
                 ·rcases plusred with plusred|plusred
                  ·linarith only[A,E,M,V,W,a9,bad62,c3,c9,d1,d3,d4,plusaug105,pluscongrestG2,plusex872,plusex88,plusex881,plushirestX,plusmixB,plusnewg,plusred,r]
                  ·linarith only[A,M,S,W,a1,a4,bad62,c3,d1,d6,plusaug26,plusex872,plusex881,plushirestG,plushirestX,plusmixB,plusmixE,plusnewg,plusred,v,w]
                 ·rcases plusred with plusred|plusred
                  ·linarith only[A,E,M,V,W,a1,b2,bad62,c1,c2,c3,d3,d4,n,plusaug105,pluscongrestG2,plusex88,plusex881,plusmixB,plusnewg,plusred,r]
                  ·rcases pluscongrestG3 with pluscongrestG3|pluscongrestG3
                   ·linarith only[A,E,M,S,V,W,a1,bad62,c1,c2,c3,c9,d1,d4,pluscongrestG3,plusex872,plusex88,plusex881,plushirestG,plusmixB,plusnewg,plusred,r,v]
                   ·linarith only[K,S,V,W,a1,a4,a9,b1,b5,bad62,c3,d1,d3,d4,d6,plusaug26,pluscongrestG3,plusex872,plushirestG,plushirestX,plusmixB,plusmixE,plusnewg,y]
        ·linarith only[I,V,W,a1,a4,a9,b8,bad62,c3,c9,d4,d6,plusaug26,pluscongrestG2,plusex8152,plusex860,plushirestG,pluslorestE,pluslorestX,plusmixB,plusmixE,plusnewg,w]
   ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
    ·linarith only[D,E,V,a0,a7,b1,b4,b6,b8,bad62,c1,c3,d3,d4,plusaug21,pluscongrestG2,plusex872,plushirestG,plushirestX,plusmixB,plusnewg,r,y]
    ·rcases b5 with b5|b5
     ·linarith only[D,E,K,V,a1,a7,a9,b1,b5,b6,b8,bad62,c3,d3,d4,plusaug21,pluscongrestG2,plusex872,plusmixB,plusnewg,r]
     ·rcases plusex860 with plusex860|plusex860
      ·rcases pluscongrestG3 with pluscongrestG3|pluscongrestG3
       ·rcases plusmixE with plusmixE|plusmixE
        ·rcases I with I|I
         ·rcases plusex881 with plusex881|plusex881
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·linarith only[E,V,a7,a9,b1,b2,b4,b6,b8,bad62,c1,c3,n,plusaug2,plusaug21,pluscongrestG2,plusex860,plusex872,plusex881,plusmixB,plusnewg,y]
           ·rcases S with S|S|S
            ·linarith only[D,E,S,a0,a7,a9,b5,b6,bad62,c1,c3,plusaug2,plusaug21,pluscongrestG2,plusex8152,plusex860,plusex872,plushirestE,plusmixE,plusnewg,plusnnI,v]
            ·linarith only[E,S,a0,a7,a9,b1,b4,bad62,c1,c3,plusaug2,plusaug21,pluscongrestG2,plusex860,plusex872,plusex881,plusmixB,plusnewg,y]
            ·linarith only[E,I,S,W,a7,a9,b4,bad62,c3,plusaug2,plusaug21,pluscongrestG2,plusex860,plusex872,plusex881,plusmixB,plusnewg,plusnnI,r,v]
           ·rcases S with S|S|S
            ·linarith only[D,E,S,a0,a1,a7,a9,b5,bad62,c1,plusaug2,plusaug21,pluscongrestG2,plusex860,plusex872,plushirestE,plusmixE,plusnewg,plusnnI,v,y]
            ·linarith only[E,S,a0,a7,a9,b1,b8,bad62,c1,c3,plusaug2,plusaug21,pluscongrestG2,plusex860,plusex872,plusex881,plusmixB,plusnewg,y]
            ·linarith only[D,E,I,S,W,a7,a9,b8,bad62,plusaug2,plusaug21,pluscongrestG2,plusex860,plusex872,plushirestE,plusmixE,plusnewg,plusnnI,r,v,y]
          ·rcases S with S|S|S
           ·linarith only[D,E,S,a1,b6,b8,bad62,c3,pluscongrestG2,plusex860,plusex881,pluslorestG,plusmixB,plusnewg,plusnnI,r,v,y]
           ·linarith only[D,E,S,a7,a9,b1,b4,b8,bad62,c3,pluscongrestG2,plusex881,plushirestE,plusmixB,plusmixE,plusnewg,plusnnI,r,v,y]
           ·linarith only[D,E,I,S,a0,a7,a9,b1,b4,b8,bad62,c1,c3,pluscongrestG2,plusex881,plushirestE,plusmixB,plusmixE,plusnewg,v,y]
         ·rcases S with S|S|S
          ·linarith only[E,I,S,W,a1,a7,a9,b5,bad62,c3,pluscongrestG2,plusex8152,plushirestE,plusmixE,plusnewg,plusnnI,r,v]
          ·linarith only[I,S,W,a1,a7,a9,b5,bad62,plusaug26,pluscongrestG2,plushirestE,plusmixE,plusnewg,v]
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·linarith only[E,I,S,V,W,a0,a1,a7,a9,b1,b5,bad62,c1,c3,d3,d4,plusaug21,pluscongrestG2,plusex872,plushirestE,plusmixB,plusmixE,plusnewg,pluspolar62,r]
           ·rcases plusex881 with plusex881|plusex881
            ·linarith only[E,I,S,W,a0,a7,a9,b1,b5,b8,bad62,c1,c3,plusaug21,pluscongrestG2,plusex872,plusex881,plushirestX,plusmixB,plusnewg,pluspolar62]
            ·rcases plusex822 with plusex822|plusex822
             ·linarith only[E,I,V,W,a0,a7,a9,b1,b6,b8,bad62,c1,c3,d3,d4,plusaug21,pluscongrestG2,plusex822,plusex881,plushirestX,plusmixB,plusnewg,pluspolar62,r]
             ·rcases plusaug105 with plusaug105|plusaug105
              ·linarith only[D,E,S,V,a0,a9,b8,bad62,c1,c3,c9,d1,d4,plusaug105,pluscongrestG2,plusex822,plusex872,plushirestE,plusmixB,plusmixE,plusnewg,pluspolar62,r,v,y]
              ·linarith only[E,V,W,a9,b1,b6,b8,bad62,c3,c9,d4,plusaug105,plusaug21,pluscongrestG3,plusex872,plushirestE,plushirestG,plushirestX,plusmixB,plusmixE,plusnewg,plusnnI,r,v]
        ·rcases I with I|I
         ·linarith only[D,E,I,V,W,a0,a7,a9,b5,bad62,c1,c3,d3,d4,d6,pluscongrestG2,plusex860,plushirestX,plusmixE,plusnewg,r,v,y]
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·linarith only[D,E,I,V,W,a0,a1,a7,a9,b1,b5,bad62,c1,c3,d3,d4,plusaug21,pluscongrestG2,plusex872,plushirestG,plusmixB,plusnewg,pluspolar62,r]
          ·rcases plusex881 with plusex881|plusex881
           ·linarith only[E,I,V,W,a0,a7,a9,b1,b5,b8,bad62,c1,c3,d3,d4,plusaug21,pluscongrestG2,plusex872,plusex881,plusmixB,plusnewg,pluspolar62,r,y]
           ·rcases plusaug105 with plusaug105|plusaug105
            ·rcases plusex822 with plusex822|plusex822
             ·linarith only[E,I,V,W,a0,a7,a9,b1,b6,b8,bad62,c1,c3,d3,d4,d6,plusaug21,pluscongrestG2,plusex822,plusex881,plusmixB,plusmixE,plusnewg,pluspolar62,r]
             ·linarith only[A,E,K,V,a1,a9,b1,b5,bad62,c3,d1,d3,d4,d6,plusaug105,pluscongrestG2,plusex822,plusex881,plusmixB,plusmixE,plusnewg,pluspolar62,r,y]
            ·linarith only[D,E,V,W,a0,a9,b1,b6,b8,bad62,c1,c3,c9,d4,plusaug105,plusaug21,pluscongrestG3,plusex872,plushirestG,plushirestX,plusmixB,plusnewg,r,v]
       ·linarith only[D,E,V,a7,a9,b5,b8,bad62,c3,d3,d4,plusaug21,pluscongrestG3,plusex872,plushirestX,plusmixB,plusnewg,plusnnI,r,v,y]
      ·linarith only[E,V,a7,a9,b1,b5,bad62,c3,c9,d2,d3,d4,plusaug21,plusaug26,pluscongrestG2,plusex8152,plusex860,plusex872,pluslorestE,plusmixB,plusnewg,r,y]
  ·rcases pluscongrestG2 with pluscongrestG2|pluscongrestG2
   ·linarith only[V,a7,b1,b4,b6,b8,bad62,c3,d2,d3,d4,plusaug21,plusaug26,pluscongrestG2,plushirestG,plusmixB,plusnewg,y]
   ·rcases plusex88 with plusex88|plusex88
    ·linarith only[E,V,a1,a7,a9,b8,bad62,c3,d3,d4,plusaug21,pluscongrestG2,plusex8152,plusex88,plushirestG,pluslorestE,plusmixB,plusnewg,plusnnI,r,v]
    ·rcases I with I|I
     ·rcases plusmixE with plusmixE|plusmixE
      ·rcases plusex860 with plusex860|plusex860
       ·rcases c2 with c2|c2
        ·linarith only[D,E,V,a0,a1,a9,b1,b8,bad62,c1,c2,c3,d3,d4,pluscongrestG2,plusex8152,plusex860,plushirestE,plushirestX,plusmixE,plusnewg,r]
        ·linarith only[E,K,V,a1,a7,a9,b8,bad62,c2,c3,d3,d4,plusaug14,plusaug21,pluscongrestG2,plusex860,plusex88,plushirestX,plusmixB,plusnewg,r,y]
       ·linarith only[D,E,K,V,a1,a9,b8,bad62,c3,d2,d3,d4,pluscongrestG2,plusex8152,plusex860,pluslorestE,pluslorestX,plusmixE,plusnewg,r,y]
      ·linarith only[E,I,K,V,a1,a7,a9,b1,b8,bad62,c3,d2,d3,d4,d6,pluscongrestG2,plusex8152,pluslorestE,plusmixE,plusnewg,r,y]
     ·linarith only[I,K,V,W,a1,a9,b8,bad62,c3,d3,d4,plusaug14,plusaug21,plusaug26,pluscongrestG2,plusex88,plushirestG,plusmixB,plusnewg,r]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64eightQ (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 (det0:BonusSite64 .eight true true (k+4*H) o l a g yy R T v w fee):
 0≤2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*w+4*fee:=by
 have old62:=row_l r pr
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail64,Bool.false_eq_true,ite_false,ite_true] at det
 obtain ⟨a₀,a₁,a₂,⟨a₃,a₄,a₅,a₆,a₇⟩⟩:=det
 refine tree64eightQ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (fee:=fee) (creditW:=w) (restG:=((g-yy)%8)) (restX:=((xr)%8)) (restE:=((xr+yr+g-yy)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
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
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ez;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
