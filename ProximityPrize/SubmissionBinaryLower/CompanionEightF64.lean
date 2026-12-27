import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionEightF64
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64eightF {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz fee:ℤ}
 (w:0≤ H)
 (G:0≤ a-z)
 (V:0≤ z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (b8:0≤ 1+2*d-o)
 (a7:0≤ -a-2*d+3*o+i)
 (a2:0≤ -g∨0≤ -yy)
 (p:0≤ -s∨0≤ l-2*s+o)
 (W:0≤ k+3*i+T)
 (D:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (b9:0≤ -uu+zz∨0≤ -yr+zz)
 (d3:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusgflat3:0≤ 0-g+yy∨0≤ g-yy-8)
 (plusnnI:0≤ i):
 0≤7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H:=by
 by_contra! bad62
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases p with p|p
  ·rcases c5 with c5|c5
   ·linarith only[B,G,a4,b8,bad62,c5,d2,d3,p,plusaug30,plusnnI,w,y]
   ·linarith only[D,E,G,b8,bad62,c5,d2,d3,p,plusaug30,plusnnI,w,y]
  ·linarith only[D,b2,bad62,old62,p,plusaug30,y]
 ·rcases p with p|p
  ·rcases a2 with a2|a2
   ·linarith only[B,D,G,a2,b6,b8,bad62,d2,p,plusaug29,plusaug30,w,y]
   ·rcases plusgflat3 with plusgflat3|plusgflat3
    ·linarith only[B,D,G,a2,b6,b8,bad62,d2,p,plusaug29,plusaug30,plusgflat3,w,y]
    ·rcases b9 with b9|b9
     ·linarith only[G,W,a7,b8,b9,bad62,d1,d2,d3,d6,p,plusaug29,plusaug30,plusgflat3,w,y]
     ·linarith only[G,V,a2,a7,b8,b9,bad62,d0,d1,d2,old62,p,plusaug29,plusaug30,w,y]
  ·linarith only[B,bad62,old62,p,plusaug30,w]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64eightF (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v) {flag:Bool}
 (det0:BonusSite64 .eight flag false (k+4*H) o l a g yy R T v w fee):
 0≤7*k-9*s+2*a+3*d-2*(a%2)+24*i-8*b+1*R+2*H:=by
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
 simp only[detail64,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂⟩:=det
 refine tree64eightF (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - red;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionEightF64

section ProofsCompanionEightB64
set_option linter.all false
set_option Elab.async false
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
end ProofsCompanionEightB64

section ProofsCompanionQb65
set_option linter.all false
set_option Elab.async false
section UnitCompanionNq65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65nq {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (r:0≤ k+3*i+T)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (b7:0≤ uu-zz∨0≤ -yr+uu)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (c7:0≤ -1-d∨0≤ d)
 (B7:0≤ -yr∨0≤ -1+yr)
 (d6:0≤ -i∨0≤ -1+i)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o)
 (B5:0≤ -a+z+2*H∨0≤ -2+a-z-2*H)
 (j6:0≤ -2-k+xr-rB∨0≤ k-xr+rB)
 (w2:0≤ -1+g-g₁∨0≤ -g+g₁)
 (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (A2:0≤ -2-2*k-2*R-2*T-2*g₁∨0≤ 2*k+2*R+2*T+2*g₁)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf w)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf rD)) (.branch 31 (.leaf rE) (.leaf exc))))))
  (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_27) (.branch 3 row68_11 row68_25)) (.branch 6 (.branch 5 row68_7 row68_9) (.branch 7 row68_32 (.branch 8 row68_8 row68_4)))) (.branch 13 (.branch 11 (.branch 10 row68_18 row68_5) (.branch 12 row68_17 row68_13)) (.branch 15 (.branch 14 row68_10 row68_2) (.branch 16 row68_3 (.branch 17 row68_50 row68_30))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 row68_21 row68_34) (.branch 21 row68_26 row68_38)) (.branch 24 (.branch 23 row68_0 row68_48) (.branch 25 row68_49 (.branch 26 row68_182 row68_1)))) (.branch 31 (.branch 29 (.branch 28 row68_108 row68_15) (.branch 30 row68_19 row68_42)) (.branch 33 (.branch 32 row68_100 row68_71) (.branch 34 row68_29 (.branch 35 row68_14 row68_24)))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 row68_23 row68_22) (.branch 39 row68_40 row68_28)) (.branch 42 (.branch 41 row68_90 row68_43) (.branch 43 row68_64 (.branch 44 row68_44 row68_41)))) (.branch 49 (.branch 47 (.branch 46 row68_144 row68_91) (.branch 48 row68_51 row68_336)) (.branch 51 (.branch 50 row68_375 row68_45) (.branch 52 row68_606 (.branch 53 row68_63 row68_691))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 row68_468 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 3)) (.var 6)) (.mulL 2 (.var 11)))) (.le (.num 0) (.sub (.sub (.add (.neg (.num 2)) (.var 3)) (.var 6)) (.mulL 2 (.var 11))))))) (.branch 57 row68_437 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.num 1)) (.var 14)) (.var 23))) (.le (.num 0) (.add (.neg (.var 14)) (.var 23))))))) (.branch 60 (.branch 59 row68_671 row68_669) (.branch 61 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.sub (.neg (.num 2)) (.mulL 2 (.var 0))) (.mulL 2 (.var 10))) (.mulL 2 (.var 12))) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 0)) (.mulL 2 (.var 10))) (.mulL 2 (.var 12))) (.mulL 2 (.var 23)))))) (.branch 62 row68_96 row68_97)))) (.branch 67 (.branch 65 (.branch 64 row68_12 row68_16) (.branch 66 row68_218 row68_53)) (.branch 69 (.branch 68 row68_77 row68_61) (.branch 70 row68_102 (.branch 71 row68_57 (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 7 (.var 0)) (.mulL 3 (.var 1))) (.mulL 6 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 4))) (.mulL 1 (.var 6))) (.mulL 25 (.var 7))) (.mulL 1 (.var 8))) (.mulL 3 (.var 25))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))) (.num 0))))))))))
  (.step 30 (.step 52 (.step 50 (.sum 14 6 0x3098c22303a06421a141e) (.step 53 (.step 41 (.step 49 (.sum 16 17 0x18520c549c021c5e1c0e1c4a2c8e1458b0681410141e1c48142e1c7c18620c30086a) (.sum 16 19 0x2052344e342c3460cc020c18244a3c8e103c3064b8681c1014160c1a2c481c1c247c30622c30)) (.sum 17 17 0xe0527227390b228006454062b0d23a2078845816085905ac83474480a0e050b8d860406a)) (.sum 16 13 0x240074021c56248e903c445a80640c103416341aa41c1c30206a))) (.step 49 (.step 41 (.step 59 (.sum 18 17 0xa05229150d8762d00a545e45049440e29128d48ec00f24416f7068a4481d0d0347c230e0a062) (.sum 16 18 0x348e147a2076f06840620c564052444a4448b03c143a44348c30541a441624144c10240a)) (.step 59 (.sum 18 19 0x342630148c44e310b0342241000c4541e1d8f45e05158a41221038648e880f1fc16af0686448110704438) (.sum 16 20 0x348e147a0876d068145c0c5644544052444e2448b03c14385c30442c14261422ac1a7c163c10240a))) (.sum 16 17 0x444e442c44600c56348eb03c240ad0682c108416b41a2448147a2488143840624c30))) (.step 30 (.step 52 (.step 50 (.sum 14 6 0x3098c22303a06421a141e) (.step 53 (.step 41 (.sum 18 19 0xa48e031f0e06a481a1c45811159345460149844a31122f03c5f0d1042ebd0a984287b069ec16170412402) (.step 58 (.step 25 (.sum 17 17 0x348e543a4a1a018ac6454881e0f0e8787120328a15490a0984c4c223a0f49068882c2c14) (.step 55 (.sum 14 12 0x81d106e41a90689160832508141e5069c16505240a) (.sum 18 18 0x5c1b91400411506456910a818329123a403c090e8a40a191616c168d079741a1d0503420711e8306a))) (.sum 18 18 0x70149c44e710b1b400311501456890a8648e880f02c3a49162ac16b5068541439120442e2c1d0906a))) (.step 58 (.step 25 (.sum 17 17 0x348e543a4a1a018ac6454881e0f0e8787120328a15490a0984c4c223a0f49068882c2c14) (.step 54 (.sum 18 18 0x7d09884221915a442a2e0ca448e900f1343ae1029045a13058c41a79053706c711eab0740d0c0806a) (.step 55 (.sum 19 18 0xb2131a06e1a84551008922b6c42a090646123b601e16c3a68814c11696032124164883481052a8361806a) (.sum 18 18 0x2d099706e2108914001915a442a060ca448e900f07c3a29029045a1905a341e310687414711e8806a)))) (.sum 17 17 0x14260a113d00018ad142a1a47440f01874645a40320b040882cf41a320e0f0e0f0e8306a)))) (.step 54 (.sum 13 7 0x323a81586860841b18f4c80) (.step 50 (.sum 18 15 0xb4262d088c4540515a242a1923a203c170eac064150409c164907a441a1d0e0f430) (.step 53 (.step 41 (.sum 17 20 0x1a47081b070d420683a2c03158c8a8e05272251d1222078143a721a1f0c22854e4283e0d1b05848280c10) (.sum 18 20 0x312385c7a321a950686516024563515170525d138bc488c0f0543a370b9742c8d0a90c1eb906a941629050b40a)) (.sum 16 16 0x1456a42a648ea03c2c3a840a445a8064d0680c16641a5414447a14383430206a))))) (.step 52 (.step 50 (.sum 14 6 0x3098c22303a06421a141e) (.step 49 (.step 41 (.step 59 (.sum 18 16 0x1814844540c1da640229178241203060840e19128a48ec01a0141a15120647c030e04062) (.step 53 (.sum 16 17 0x18520c549c021c5e1c0e1c4a2c8e1458b0681410141e1c48142e1c7c18620c30086a) (.step 27 (.sum 17 12 0x501b4d090891d303c3a2d381907820741c961a031f14860386a) (.step 25 (.step 70 (.sum 18 19 0x20520c0d83876af008445e15090b03211038244a33238503cbe1a0cc10170786c4808230747c2c1885c30) (.step 31 (.sum 19 16 0x3191c0c2306a3e03876d00d05c188822f02456178901a0f8681e014382d0644304066075bc02) (.sum 17 18 0xf91c588c223e061dbe0d03062062b111503890083e201e0c0d90064141e3208130382809bc02))) (.step 57 (.step 32 (.sum 12 3 0x840c24872) (.step 65 (.step 54 (.sum 16 20 0x848ec882147c647ab06c086830642062245e14480840203c1036143408321420141a74100c0ec40c) (.step 70 (.sum 16 22 0x20403404483614544402145e448e803c245a240c2410141a14140c48147a7082208c7434147c10625430106a) (.sum 16 20 0x284038368402545e1832448e903c806480682c102c1a3420386c2c482882088c7c341c7c50621072))) (.step 65 (.sum 12 3 0xc24882872) (.step 66 (.sum 15 20 0x591c6210841147c18f581a1832206248bc5120420203c206c50d0419141a38203038a065c02) (.step 66 (.sum 20 23 0x39c8e30084120822147c090720686ace86847064240622445e0d45a120521244a1b448120400f03c0d8360903204c3023c1c18c1012406cec02) (.sum 15 19 0x9238842108228f9a1a1832206248bc5120420203c206c50d0419141a282030386036402)))))) (.step 51 (.step 58 (.step 31 (.sum 22 16 0x1a5098504545210080a456017060348321512382c03c0580f80443a9c81a03641e0790502c47c0490e0a4074) (.sum 22 16 0x1d10980b404141151484020291583a0321512382c03c0160f809c3aa4c1a04141e0790502c47c0490e0ba074)) (.step 70 (.sum 15 17 0x248e211851f043b087440e421aa834106228b4312101e18362868b0c12086402) (.step 40 (.sum 18 23 0x134264c1998052f913be42c4d0893036261dab402b9092644cf8141548eb80f0745a81042641a31120847c561d13062730c0386a) (.sum 17 20 0x341b05000b0ece4020e2b0c0c8881c644c30281d23b0078f41032100b12141190c340e3e261d160c58072)))) (.sum 20 18 0xd80665045402456014181b8322840e2c48edc03c3cc3a264102f41e2041a374206c4482847ed84340447cdc072))))))) (.sum 17 18 0xf91c447cdc341c19018ac745438291d1387890403c061c150c0e85844242e0e070686821bc02)) (.sum 17 18 0xf91c447cdc341c190e0c47460062b1d1387890403c061c150c0e85844242e0e070686821bc02))) (.step 67 (.sum 12 3 0xc04868886) (.step 67 (.step 66 (.sum 12 3 0xc04868884) (.step 65 (.sum 12 3 0xc04868882) (.step 49 (.step 27 (.step 53 (.step 41 (.sum 14 15 0x85240d8c543178c0e3128c8ec0f0c103120c80c21bc342189c30) (.sum 19 18 0x1f0293e44e7c858651500e2b464241a91d180f12a2c0b4103282c65068fa240642e8b868031f0d6181286a)) (.sum 17 11 0x280d8891d303c3a2d0f042610c7488961a031f14860386a)) (.step 69 (.sum 12 2 0xc8088a) (.step 59 (.step 54 (.sum 13 7 0x323a81586860841b18f4c80) (.step 70 (.sum 18 18 0x360d87454241d9945e05158c41235038748ea00f0c41a101b03c48611f81480a0218508ca10d07062) (.step 66 (.sum 12 2 0x884886) (.step 31 (.step 58 (.sum 18 17 0x10454461da345e19158541213062448e900f1203e190eb840a5d0781c1a711e8747e910d1d074) (.step 69 (.sum 15 16 0x406c21d9a2f2c0e291d80f181f286838345120c42108a511990d103a2062) (.step 69 (.sum 16 17 0x348e508ab086147a2062245e0c5624541448b03c14381036b4344c302c10240e240a) (.sum 15 16 0x30ed51792090c0e291d80f181f144838fc5200c42288a111990d0a1c2062)))) (.step 58 (.sum 18 17 0x9404411516076b117864563904a448e900f0483e2b0eb840a5d078641a711e9947e910d26074) (.step 69 (.sum 16 17 0x3404603644542876545e3412540e248ec03c183e4c1a306c147e208a608cc4341074) (.step 69 (.sum 16 17 0x348e508ab086147a2062245e0c5624541448b03c14381036b4344c302c10240e240a) (.sum 19 18 0x9a021a036210ecf51789a092340e2091d300f04c1f0e4482a8fc4c210f4450c08c94868091f0383a1c062)))))))) (.step 70 (.step 32 (.sum 21 17 0x5748e3704675c218068f82a0762a03102b158a88a82a4486102075c0f14a06dd4434666181850b86e83c9dc10) (.step 53 (.sum 15 21 0x1040406c21d8a2f148ec078501922c106848209078e0d144829008218446342ec8688188a18106a) (.sum 17 22 0x808088360a2a05178a91d203c22031102888b4c06812080506868280c48123d15200410c408c921a041892860206a))) (.step 25 (.step 40 (.sum 19 21 0x104268089d010b082111d076078ada80ca0226400502a91ddc0f25e081045c4e83ca9068aa24770866e868390e1503104c30) (.step 31 (.sum 25 17 0x49ec8e601446127a1d927a0c40ecc561d90280ec913058b890cef03ecef01e0b170e03b206d62c434a2981903b30518058200ecc02) (.step 58 (.step 51 (.step 54 (.sum 13 7 0x323a81586860841b18f4c80) (.step 56 (.sum 21 20 0x3c03303d0109a80418456272220550608691c3c03c03c1f0730eb348142a44615a081e1171380e00d06c18a3d0f10d0240e824062) (.sum 21 21 0x294042a81b14e1d8798040fc56b30190cd10948898a4050106472900f02907c31c462c608131078bf828cc40833038256231180e841062))) (.sum 18 18 0xf239588d03200287680198506203158245450141444c23120283e500f0e0324d0688410170385404)) (.step 69 (.sum 16 17 0x34044036207690323c0e248ec03c183e386864101c1e2448208a688cc43410744062) (.step 69 (.sum 17 16 0x341b0e1d8681c448e981e281a158203c4898432822861192c34063e1a1d0e0c4ac30) (.sum 19 19 0x4d011f81b0e0767a0645f03a52264a0502091d300f04c1f17446130d0a90405e0f4a08a55118091f0383a1c062)))))) (.step 32 (.sum 22 19 0x7448e2cc232740860111f0380761c01880e4561c115038448b301027403c1b90e2704341660c82c4302cd0807b41e0f7060d2410) (.step 53 (.sum 14 19 0x84040d8876323b03c301a45821a1c10907941a3120c80421888cb0bb434418906a) (.step 57 (.step 65 (.sum 12 3 0xc24882872) (.step 54 (.sum 13 7 0x323a81586860841b18f4c80) (.step 51 (.step 41 (.step 58 (.step 50 (.sum 15 11 0xb0984201c221064301a832341e88fc423503a2072) (.sum 21 20 0x2624700a2349a10409c7c16e3d0541d8750e81c07229434458190540c4154480e8201600f04106c4ec34134191b3050b68141d406)) (.step 69 (.step 60 (.sum 17 21 0x8782020140d8a8bc10320e070f239e078440612051c1a078202c1a1624051e84104388a1446410d070e85062) (.sum 17 20 0x22471023081142882103c3e1a100c4845e22241410300788036a21a0c0c8784c141e220d11040981c5406)) (.step 40 (.sum 18 23 0x134264c1998052f913be42c4d0893036261dab402b9092644cf8141548eb80f0745a81042641a31120847c561d13062730c0386a) (.step 69 (.sum 17 16 0x341b0e1d8681c448e981e281a158203c4898432822861192c34063e1a1d0e0c4ac30) (.sum 16 21 0x248e208ce08a188224802074106c48684062445ec050c44c44463040c03ca03610320c2624101c0e3406))))) (.sum 17 19 0x35099c0cdc052e227710b1a8441402da120d239a078545a0e0805050e890cc34063e381c8e860286a)) (.sum 20 19 0xdc2636066230401d03630454044560f03202c0e1848e8803c23406144100841a1506c1b44802c7e108828843404072)))) (.step 58 (.step 51 (.step 65 (.sum 17 20 0x83b1117818ac3c1814190d23a20783c101a0f05050a84034481a3f5020a210d1434121c081d0c0c41c30) (.step 54 (.sum 13 7 0x323a81586860841b18f4c80) (.step 41 (.step 56 (.step 31 (.sum 17 18 0x80cc2c020a2b0d11028303c8e201e080f82875140a0a230a1a05820445c30380b1e888682062) (.sum 21 20 0x3c03303d0109a80418456272220550608691c3c03c03c1f0730eb348142a44615a081e1171380e00d06c18a3d0f10d0240e824062)) (.step 40 (.sum 17 24 0x1a474421840ec40701036381a060cc0c56322a0c14a80a1444e8a260910a207870365e18510b0a84c5422720d1905018208408) (.sum 19 22 0x42131c0360b8a8281d8be2f0245619064331089626128501891d100f190341e4102283cc9020c8381108257118c70d0943144072))) (.sum 18 20 0x350982066b014ac44eb10b0b422491501c560306010322523b303c130e87c100d0695448110733086cd0d12c30)))) (.sum 20 18 0xd80665045402456014181b8322840e2c48edc03c3cc3a264102f41e2041a374206c4482847ed84340447cdc072)) (.sum 17 19 0x1123931180c7c1c3b241d1a0e4e06838310f1203081303c341b4b0d040644420160f2b040881c1c06)))))))))) (.step 32 (.sum 16 19 0xc040444e442c446014020c563418248eb03c1c10241e2448147eb086442eb434143840620c30) (.step 54 (.sum 13 7 0x323a81586860841b18f4c80) (.step 27 (.sum 18 17 0x1244e490b0a036491801c562523b303c1f040341a181b09448cc2189488cd0d01438481896c30) (.step 70 (.sum 19 18 0x112272242c3c06c89180062b1348eba078430407a0d0206c22891742188a440f08cb6868091f110312fc30) (.step 25 (.sum 16 22 0x1840544e542c54600c565032140e348ee03c1c06140a2c100c1a2c480c7a80861488288ce4341c3850621430) (.sum 23 24 0x1b484c3681011222722442c0388442f80d912230044c560be0646ad23aed81e0da40625c8144b81a0b260811244812e8f49cc2185f0465d94340048f80a50e1120310eac30))))))))) (.sum 13 7 0x323a81586860831e9901086))))))
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,⟨b2,d9⟩⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,⟨h9,I⟩⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨c8,a1⟩⟩,⟨⟨G,q⟩,⟨x,⟨b0,r⟩⟩⟩⟩,⟨⟨⟨K,t⟩,⟨c1,c⟩⟩,⟨⟨c0,D⟩,⟨b1,⟨a7,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨n,b3⟩,⟨b4,E⟩⟩,⟨⟨b7,C⟩,⟨M,⟨Xh,d2⟩⟩⟩⟩,⟨⟨⟨c6,e5⟩,⟨W,U⟩⟩,⟨⟨v,c7⟩,⟨B7,⟨d6,x1⟩⟩⟩⟩⟩,⟨⟨⟨⟨j9,B5⟩,⟨j6,w2⟩⟩,⟨⟨u5,Q9⟩,⟨A2,⟨old62,score62⟩⟩⟩⟩,⟨⟨⟨plusaug20,plusaug23⟩,⟨plusaug40,plusaug41⟩⟩,⟨⟨plusaug42,plusaug8⟩,⟨plusboost63,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65nq (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
 0≤7*k-3*l-6*s+1*a+3*d-1*(a%2)+25*i-1*b+3*P-2*R+2*w:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine tree65nq (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tu;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ex r45;omega
 ·clear * - na r32;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r0 r29;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r29 r18;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionNq65

section UnitCompanionHb65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0≤ i-b)
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (A:0≤ 1+2*d-o)
 (V:0≤ g)
 (x:0≤ yy)
 (c0:0≤ -g∨0≤ -yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (g4:0≤ -4-k+2*a+2*zz∨0≤ k-2*a-2*zz)
 (old62:0≤ 2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (pluscut10:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (pluscut6:0≤ (-4)-(4*g-1*xr+rB)∨0≤ (4*g-1*xr+rB)-(0))
 (plusnnI:0≤ i)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 row68_69 row68_11) (.branch 3 row68_25 (.branch 4 row68_7 row68_4))) (.branch 7 (.branch 6 row68_5 row68_17) (.branch 8 row68_13 (.branch 9 row68_10 row68_3)))) (.branch 15 (.branch 12 (.branch 11 row68_26 row68_0) (.branch 13 row68_79 (.branch 14 row68_35 row68_80))) (.branch 17 (.branch 16 row68_1 row68_108) (.branch 18 row68_95 (.branch 19 row68_81 row68_29))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 row68_14 row68_22) (.branch 23 row68_40 (.branch 24 row68_28 row68_37))) (.branch 27 (.branch 26 row68_181 row68_209) (.branch 28 row68_21 (.branch 29 row68_124 row68_117)))) (.branch 35 (.branch 32 (.branch 31 row68_455 row68_399) (.branch 33 row68_724 (.branch 34 row68_54 row68_164))) (.branch 37 (.branch 36 row68_604 row68_810) (.branch 38 row68_6 (.branch 39 row68_57 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 2 (.var 6))) (.mulL 8 (.var 7))) (.mulL 3 (.var 8))) (.mulL 2 (.var 9))) (.mulL 1 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 29 (.sum 13 6 0x280cc0c6085139075440) (.step 16 (.sum 17 12 0x1609070d21814dc060810391381864183a7200231002810241a) (.step 38 (.step 34 (.step 33 (.sum 16 14 0x24121434640a3406202024141c10344e183a840010424044084c3402) (.step 33 (.sum 16 13 0x444e084c28421440303a1434202024142412940a140844068400) (.step 33 (.sum 16 14 0x241214345c0a340620202414344e083a8400140828426044084c3c02) (.sum 24 7 0xaf0c4eaf0c4aaf0842af0c40af0c10af0c06af0c02)))) (.step 34 (.sum 16 13 0x1434940a9406202024142c10944e083a8400644014082044084c) (.sum 16 13 0x24121434940a940620202c10944e083a8400644014082044084c))) (.step 35 (.sum 15 14 0xa090c349814f0188100c2628283040e27142a30751000823184c) (.step 31 (.step 36 (.step 18 (.sum 20 16 0xcc120cc3491c0a74c060302004c280e0248c44e0840e05c327a400094365bc40090480204d1641a) (.sum 20 17 0x13434aa40a72c060c0201242814024c144e06c321141cb2400244367b4400cc08240480404c284021a41a)) (.step 30 (.step 12 (.sum 20 19 0x17c120ec34a3c0aafc060702002c26ab44e380180542a0d41e05c320d03c8a40074c400d408080460d0480e04c1641a) (.step 18 (.sum 17 19 0x1104868602c34e6057b018a0400c26460808093989c30180a15050782078183ea200551002090184c) (.step 33 (.sum 19 18 0x620909430138699f02afe0313020048507d0401c1267c4e12030110b0241f4c400968801c10820230384d) (.step 33 (.sum 17 20 0x5a18030d338140c0608101d0a01049cc4e580c410b0b07c4400121c6d1006811c042802308123509a1402) (.step 33 (.sum 16 16 0x241214301c34fc0abc0630200824bc4e1018083ec400744014085042084c4404) (.sum 24 7 0xaf0c4eaf0c4aaf0842af0c40af0c10af0c06af0c02)))))) (.step 17 (.sum 15 12 0x389c3128c1d0c3440445070a0d1c1268143020e034400) (.step 17 (.sum 17 18 0xc8242c34b60553018304014283608631384858340e120e51000e045144010231a13478347416) (.sum 17 18 0x88242434920559018184c6c10a227210b0181c803c8200250e10044e440120404120e09a441a))))) (.sum 15 15 0x904861a440620411139a170c0e483860fa2002c4048107128c263416))))))
  ⟨⟨⟨⟨⟨h,q⟩,⟨y,⟨K,p⟩⟩⟩,⟨⟨J,a7⟩,⟨c6,⟨a9,A⟩⟩⟩⟩,⟨⟨⟨V,x⟩,⟨c0,⟨t,e2⟩⟩⟩,⟨⟨d0,M⟩,⟨n,⟨b9,S⟩⟩⟩⟩⟩,⟨⟨⟨⟨Q,c4⟩,⟨c3,⟨c1,E⟩⟩⟩,⟨⟨d9,F⟩,⟨l6,⟨h3,e7⟩⟩⟩⟩,⟨⟨⟨e5,g4⟩,⟨old62,⟨plusadv12,plusaug2⟩⟩⟩,⟨⟨pluscut10,pluscut6⟩,⟨plusnnI,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-1*s+1*a+2*d-1*o-2*(a%2)+8*i-3*b+2*yy+1*H+1*v:=by
 have old62:=row_j r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine tree65hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r0;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHb65

section UnitCompanionQb65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (d7:0≤ -d+o-z+i)
 (A:0≤ k+3*i+T)
 (r:0≤ -2*l+4*i+3*m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (a1:0≤ -H∨0≤ -1+H)
 (c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusnnB:0≤ b):
 0≤1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rB) (.leaf rC))))))
  (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_25 row68_7)) (.branch 6 (.branch 5 row68_4 row68_5) (.branch 7 row68_17 (.branch 8 row68_10 row68_3)))) (.branch 13 (.branch 11 (.branch 10 row68_33 row68_26) (.branch 12 row68_0 row68_35)) (.branch 15 (.branch 14 row68_80 row68_1) (.branch 16 row68_15 (.branch 17 row68_114 row68_29))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 row68_23 row68_22) (.branch 21 row68_28 row68_37)) (.branch 24 (.branch 23 row68_72 row68_43) (.branch 25 row68_58 (.branch 26 row68_66 row68_384)))) (.branch 32 (.branch 29 (.branch 28 row68_30 row68_605) (.branch 30 row68_52 (.branch 31 row68_445 row68_607))) (.branch 34 (.branch 33 row68_587 row68_54) (.branch 35 row68_495 (.branch 36 row68_27 (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.mulL 1 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 5))) (.mulL 2 (.var 6))) (.mulL 5 (.var 7))) (.mulL 2 (.var 9))) (.mulL 1 (.var 10))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 34 (.step 23 (.step 22 (.step 30 (.step 16 (.sum 15 18 0x12242446808820f0a1b1434205c40b0a13142418442080a0e441a283050406070c0c) (.step 29 (.sum 15 13 0x5044307880e9a1b102e284c3090410141c48349050a08140a) (.sum 14 15 0x144880e943240b902c50a94265090c225070c0e303140a5021400))) (.sum 14 13 0x144820f143840b902c50a94265090c225071408901a400)) (.sum 15 14 0x1a243446608870d0c17182c384c7090e0e441a38303048a080c08)) (.sum 16 16 0x744874467044144024341432402e342824240c1ec41a241844164410340e1c0c)) (.step 31 (.sum 14 8 0x512083e50e142a3079c0e9029408) (.step 22 (.step 23 (.sum 14 14 0x512204420f943650c902e40b142a5099424308941c5022406) (.sum 14 15 0x2448911a84440fa43650d202e90a142450624167048c103028c08)) (.step 33 (.step 23 (.sum 16 20 0x54483446b8443042303e64361c342430082e282c0c261c24141e0c1c1c18241624120c102c0a3404) (.sum 14 15 0x2448911a84440fa43650d202e90a142450624167048c103028c08)) (.step 33 (.sum 16 11 0x54483446904448421440303e64363432342a1c1e4408) (.step 33 (.sum 15 16 0x8890911ac223042286890c10161424283c506120b1c121821f0296043404) (.sum 13 7 0x512388d8426207039811c02)))))))
  ⟨⟨⟨⟨⟨b0,b1⟩,⟨d4,y⟩⟩,⟨⟨a8,e1⟩,⟨b8,⟨d6,b9⟩⟩⟩⟩,⟨⟨⟨u,a3⟩,⟨a5,j⟩⟩,⟨⟨d7,A⟩,⟨r,⟨c9,V⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,d5⟩,⟨d9,h⟩⟩,⟨⟨w,b3⟩,⟨d2,⟨F,J⟩⟩⟩⟩,⟨⟨⟨a0,N⟩,⟨a1,⟨c5,d1⟩⟩⟩,⟨⟨old62,plusadv12⟩,⟨plusintI,⟨plusnnB,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤1*k-1*l+1*o-2*(a%2)+5*i+2*yy-1*R+1*v:=by
 have old62:=row_d r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree65qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - r3;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQb65
end ProofsCompanionQb65
