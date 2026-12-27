import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64eightB {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz fee creditW restG restX restY:ℤ}
 (d4:0≤ b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (c1:0≤ -H+e)
 (G:0≤ a-z)
 (V:0≤ z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (b8:0≤ 1+2*d-o)
 (a7:0≤ -a-2*d+3*o+i)
 (b4:0≤ g)
 (a9:0≤ yy)
 (a2:0≤ -g∨0≤ -yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (D:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (a6:0≤ yy-g∨0≤ -4-yy+g)
 (score62:0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug20:0≤ -a-2*R-uu+o+2*g+T)
 (plusaug21:0≤ a+R+zz-o-g-yy)
 (plusaug26:0≤ 1-i)
 (pluscongrestY2:0≤ restY-(yr)+(-8)∨0≤ (yr)-restY-(0))
 (plusex856:0≤ (-8)-(g-yy-restG+(-2)*(g-yy))∨0≤ (g-yy-restG+(-2)*(g-yy))-(0))
 (plusex878:0≤ (-8)-(xr-restX+(2)*(R-T))∨0≤ (xr-restX+(2)*(R-T))-(0))
 (plushirestG:0≤ 4-restG)
 (plushirestX:0≤ 4-restX)
 (plushirestY:0≤ 4-restY)
 (plusintH:0≤ -H∨0≤ H-1)
 (plusintrestX:0≤ -restX∨0≤ restX-4)
 (plusnewg:0≤ creditW-g+yy+restG)
 (plusnewx:0≤ creditW-g+yy+zz+restX)
 (plusnewy:0≤ creditW-g+yy+zz-yr+xr+restY)
 (plusnnI:0≤ i)
 (plusplusE389:0≤ (-4)-(k-2*z+4*i)∨0≤ (k-2*z+4*i)-(0))
 (plusplusE390:0≤ (0)-(k-2*z+4*i)∨0≤ (k-2*z+4*i)-(4))
 (plusplusE429:0≤ xr-yr∧0≤ yr-xr∧0≤ -xr∧0≤ restX-restY∧0≤ restY-restX∨0≤ -yr∧0≤ yr∧0≤ xr∧0≤ -restY∨0≤ -xr∧0≤ xr∧0≤ yr∧0≤ -restX)
 (plusplusE430:0≤ uu-zz∧0≤ zz-uu∧0≤ yr-uu∨0≤ zz-yr∧0≤ yr-zz∧0≤ uu-yr∨0≤ uu-yr∧0≤ yr-uu∧0≤ zz-yr)
 (plusplusE454:0≤ (0)-(xr+uu-4*(R-T)+8*g)∨0≤ (xr+uu-4*(R-T)+8*g)-(8)):
 0≤2*k-2*l+1*s-1*a+1*d-1*z+8*i+2*yy-1*R+1*creditW:=by
 by_contra! bad62
 rcases plusex856 with plusex856|plusex856
 ·rcases U with U|U
  ·rcases plusplusE389 with plusplusE389|plusplusE389
   ·linarith only[B,d2,plusnnI,plusplusE389,y]
   ·rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429
    ·linarith only[E,G,U,a0,a7,a9,b8,bad62,c1,d0,d1,plusex856,plushirestG,plushirestY,plusnewy,plusplusE429,v]
    ·linarith only[E,G,U,a0,a7,a9,b8,bad62,c1,d0,d1,plusex856,plushirestG,plusnewy,plusplusE429,v]
    ·linarith only[U,b8,bad62,d1,d2,plusnewx,plusplusE389,plusplusE429,v,y]
  ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
   ·linarith only[B,G,U,a7,a9,b8,bad62,c3,plusaug21,plusex856,plushirestG,plusnewg,plusnnI,plusplusE430,v,y]
   ·linarith only[B,G,U,a7,a9,b8,bad62,c3,plusaug21,plusex856,plushirestG,plusnewg,plusnnI,plusplusE430,v,y]
   ·rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429
    ·linarith only[B,G,U,a4,a7,a9,b8,bad62,c3,d1,plusex856,plushirestG,plushirestX,plusnewx,plusnnI,plusplusE429,v,w,y]
    ·rcases plusplusE454 with plusplusE454|plusplusE454
     ·linarith only[B,a4,a9,b2,bad62,plusaug20,plusex856,plushirestG,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,v,w]
     ·linarith only[B,E,U,a7,a9,b8,bad62,c3,d6,plusex856,plushirestG,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,r,v,y]
    ·linarith only[B,G,U,a4,a7,a9,b8,bad62,c3,d1,plusex856,plushirestG,plusnewx,plusnnI,plusplusE429,v,w,y]
 ·rcases U with U|U
  ·rcases pluscongrestY2 with pluscongrestY2|pluscongrestY2
   ·rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429
    ·rcases plusintH with plusintH|plusintH
     ·rcases plusex878 with plusex878|plusex878
      ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
       ·linarith only[B,E,U,a7,a9,b4,b8,bad62,d6,plusaug21,plusex856,plusex878,plushirestX,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·linarith only[B,E,U,a7,a9,b4,b8,bad62,plusaug21,pluscongrestY2,plusex856,plushirestY,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·linarith only[B,E,U,a7,b4,b8,bad62,d1,d6,plusex878,plushirestX,plushirestY,plusintH,plusnewy,plusnnI,plusplusE429,plusplusE430,v]
      ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
       ·linarith only[B,E,U,a7,a9,b8,bad62,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plushirestY,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·linarith only[B,E,U,a7,a9,b8,bad62,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plushirestY,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·linarith only[E,G,U,W,b8,bad62,d0,d1,plusaug20,plusex878,plusintH,plusnewy,plusplusE429,plusplusE430,v]
     ·rcases plusex878 with plusex878|plusex878
      ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
       ·linarith only[B,E,W,a0,a7,a9,b4,b8,bad62,c1,c3,d6,plusaug21,plusex856,plusex878,plushirestX,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[c1,plusaug2,plusintH]
        ·linarith only[B,E,U,a0,a7,a9,b4,bad62,c1,plusaug2,plusaug21,pluscongrestY2,plusex856,plushirestY,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
        ·linarith only[B,E,U,a0,a7,a9,b8,bad62,c1,plusaug2,plusaug21,pluscongrestY2,plusex856,plushirestY,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·linarith only[B,E,W,a0,a7,b4,b8,bad62,c1,c3,d1,d6,plusex878,plushirestX,plushirestY,plusnewy,plusnnI,plusplusE429,plusplusE430,v]
      ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
       ·linarith only[B,G,W,a7,a9,b8,bad62,c3,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·linarith only[B,G,W,a7,a9,b8,bad62,c3,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plusnewg,plusnnI,plusplusE429,plusplusE430,v]
       ·rcases plusplusE389 with plusplusE389|plusplusE389
        ·linarith only[B,d2,plusnnI,plusplusE389,y]
        ·linarith only[G,W,a4,b8,bad62,c3,d1,d6,plusex878,plushirestX,plusintH,plusnewx,plusplusE389,plusplusE429,plusplusE430,v]
    ·linarith only[pluscongrestY2,plusplusE429]
    ·linarith only[pluscongrestY2,plushirestY,plusplusE429]
   ·rcases plusintH with plusintH|plusintH
    ·linarith only[B,D,E,U,a7,b2,b8,bad62,d1,d4,pluscongrestY2,plusintH,plusnewy,score62,v,y]
    ·rcases plusplusE389 with plusplusE389|plusplusE389
     ·linarith only[B,d2,plusnnI,plusplusE389,y]
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·linarith only[c1,plusaug2,plusintH]
      ·linarith only[E,U,V,a7,b4,bad62,d1,d2,plusaug2,pluscongrestY2,plusex856,plusnewg,plusnewy,plusplusE389,r,v,y]
      ·linarith only[E,U,V,a7,b8,bad62,d1,d2,plusaug2,pluscongrestY2,plusex856,plusnewg,plusnewy,plusplusE389,r,v,y]
  ·rcases plusplusE389 with plusplusE389|plusplusE389
   ·linarith only[B,d2,plusnnI,plusplusE389,y]
   ·rcases plusex878 with plusex878|plusex878
    ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
     ·linarith only[U,a4,a7,a9,b4,b8,bad62,c3,d2,d6,plusaug21,plusex856,plusex878,plushirestX,plusnewg,plusplusE389,plusplusE430,v,w,y]
     ·rcases pluscongrestY2 with pluscongrestY2|pluscongrestY2
      ·linarith only[U,a7,a9,b4,b8,bad62,c3,plusaug21,pluscongrestY2,plusex856,plushirestY,plusnewg,plusplusE389,plusplusE430,v,y]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·rcases plusplusE390 with plusplusE390|plusplusE390
        ·linarith only[D,E,a7,b4,b8,bad62,c1,d1,d4,n,plusaug2,pluscongrestY2,plusex856,plusnewg,plusnewy,plusplusE390,score62,v,y]
        ·linarith only[D,U,a7,a9,b4,b8,bad62,c1,c3,d4,n,plusaug2,plusaug21,plusex856,plusnewg,plusplusE390,plusplusE430,score62,v,y]
       ·linarith only[B,D,U,a7,a9,b4,bad62,c3,plusaug2,plusaug21,plusex856,plusnewg,plusnnI,plusplusE389,plusplusE430,v,y]
       ·linarith only[B,D,U,a7,a9,b8,bad62,c3,plusaug2,plusaug21,plusex856,plusnewg,plusnnI,plusplusE389,plusplusE430,v,y]
     ·linarith only[U,a4,a7,b4,b8,bad62,c3,d1,d2,d6,plusex878,plushirestX,plushirestY,plusnewy,plusplusE389,plusplusE430,v,w,y]
    ·rcases plusplusE390 with plusplusE390|plusplusE390
     ·rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429
      ·rcases plusintrestX with plusintrestX|plusintrestX
       ·linarith only[U,a4,a7,b2,b8,bad62,c3,d1,plusintrestX,plusnewx,plusplusE389,plusplusE429,v,w,y]
       ·rcases a2 with a2|a2
        ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
         ·linarith only[a2,a9,plusaug20,plusaug21,plusex878,plusintrestX,plusplusE429,plusplusE430]
         ·linarith only[B,W,a2,a4,a9,b2,b8,bad62,c3,d4,plusaug20,plusaug21,plusex856,plusex878,plusintrestX,plusnewg,plusplusE429,plusplusE430,score62,v,w]
         ·rcases plusintH with plusintH|plusintH
          ·linarith only[A,B,E,G,a2,b2,d0,plusaug20,plusex878,plusintH,plusintrestX,plusnnI,plusplusE390,plusplusE429,plusplusE430,v]
          ·linarith only[G,U,W,a4,b8,bad62,c3,d1,plusex878,plushirestX,plusintH,plusnewx,plusplusE389,plusplusE429,v,y]
        ·rcases a6 with a6|a6
         ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
          ·linarith only[a6,plusaug20,plusaug21,plusex878,plusintrestX,plusplusE429,plusplusE430]
          ·linarith only[a6,plusaug20,plusaug21,plusex878,plusintrestX,plusplusE429,plusplusE430]
          ·rcases plusintH with plusintH|plusintH
           ·linarith only[A,B,E,G,a2,a6,b2,d0,plusaug20,plusex878,plusintH,plusintrestX,plusnnI,plusplusE390,plusplusE429,plusplusE430,v]
           ·linarith only[G,U,W,a4,b8,bad62,c3,d1,plusex878,plushirestX,plusintH,plusnewx,plusplusE389,plusplusE429,v,y]
         ·linarith only[B,G,U,a6,a7,a9,b8,bad62,d1,plushirestX,plusnewx,plusnnI,plusplusE390,v,y]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[E,U,W,a7,b4,b6,b8,bad62,c1,c3,d1,d4,n,plusaug2,plusex856,plusex878,plusnewg,plusnewx,plusplusE390,plusplusE429,score62,v]
       ·linarith only[U,a0,a7,b4,b6,bad62,c1,c3,d4,plusaug2,plusex856,plusnewg,plusplusE390,plusplusE429,r,score62,v,y]
       ·linarith only[B,G,U,a7,b8,bad62,c3,plusaug2,plusex856,plusnewg,plusnnI,plusplusE390,plusplusE429,v,y]
      ·linarith only[U,a4,a7,b2,b8,bad62,c3,d1,plusnewx,plusplusE389,plusplusE429,v,w,y]
     ·rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430
      ·linarith only[B,D,U,a7,a9,b4,b8,bad62,c3,plusaug21,plusex856,plusnewg,plusnnI,plusplusE390,plusplusE430,v,y]
      ·linarith only[B,D,U,a7,a9,b4,b8,bad62,c3,plusaug21,plusex856,plusnewg,plusnnI,plusplusE390,plusplusE430,v,y]
      ·rcases plusintrestX with plusintrestX|plusintrestX
       ·rcases plusplusE454 with plusplusE454|plusplusE454
        ·rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429
         ·linarith only[U,V,a4,b8,bad62,c3,d1,plusaug26,plusintrestX,plusnewx,plusplusE390,plusplusE429,v,w,y]
         ·linarith only[B,a4,b2,b4,bad62,plusaug20,plusex856,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,v,w]
         ·linarith only[U,V,a4,b8,bad62,c3,d1,plusaug26,plusintrestX,plusnewx,plusplusE390,plusplusE429,v,w,y]
        ·linarith only[B,D,E,U,a0,a7,b4,b8,bad62,c1,c3,d6,plusex856,plusnewg,plusnnI,plusplusE430,plusplusE454,v,y]
       ·rcases pluscongrestY2 with pluscongrestY2|pluscongrestY2
        ·rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[U,V,a4,b8,bad62,c3,d1,n,plusaug2,plushirestX,plusnewx,plusplusE390,plusplusE429,v,w,y]
          ·linarith only[U,V,a4,bad62,c3,d1,plusaug2,plusaug26,plushirestX,plusnewx,plusplusE390,plusplusE429,v,w,y]
          ·rcases a2 with a2|a2
           ·linarith only[a2,plusaug2]
           ·rcases a6 with a6|a6
            ·linarith only[a2,a6,plusaug2]
            ·linarith only[G,U,a4,a6,a7,a9,b8,bad62,c3,d1,plushirestX,plusnewx,plusplusE390,plusplusE429,v,w,y]
         ·linarith only[pluscongrestY2,plusplusE429]
         ·linarith only[plusintrestX,plusplusE429]
        ·rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429
         ·linarith only[pluscongrestY2,plusintrestX,plusplusE429]
         ·rcases plusplusE454 with plusplusE454|plusplusE454
          ·linarith only[B,a4,b2,b4,bad62,plusaug20,plusex856,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,v,w]
          ·linarith only[B,E,U,a7,b4,b8,bad62,c3,d6,plusex856,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,r,v,y]
         ·linarith only[plusintrestX,plusplusE429]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64eightB (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 (det0:BonusSite64 .eight false true (k+4*H) o l a g yy R T v w fee):
 0≤2*k-2*l+1*s-1*a+1*d-1*(a%2)+8*i+2*yy-1*R+1*w:=by
 have score62:=row62l r pr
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
 obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅⟩:=det
 refine tree64eightB (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (fee:=fee) (creditW:=w) (restG:=((g-yy)%8)) (restX:=((xr)%8)) (restY:=((yr)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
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
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear * - tx ty tz;omega
 ·clear * - tu tv tw;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
