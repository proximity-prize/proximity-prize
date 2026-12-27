import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0xc263088c0e81908685078706
private def Zb:Proof:=0x614831527008717870387128b2385162c1a050405078712050b871f0618830c021a8811
private def Zc:Proof:=0xd23950e92868062b1915220783c3a1e1c480ca28552428261313088e83d241a220b0b050891
private def Zd:Proof:=0xc8ea0561a182106c63d3200687
private def Ze:Proof:=0x4d09930666014be44ef90b134224c0d89876ad00ae42499133e0505523ae03c1d16a041099068c448211f158744c189cc300e1a8917
private def Zf:Proof:=0x3601994115009158050606e0c8a1038b123b700f0f30e899040bd07881068dd081b1120a11fb610d0111f3701c8a12
private def Zg:Proof:=0xd239422ac21851e881889178315891505122c0f050e040dad0d130c0b04090389028811
private def Zh:Proof:=0xf00cc0f40426a010611589c8881541821a470f00f00f07c1cc3acd2050a9118568207845c4e0380341b0628f43c4340903a090188a94
private def Zi:Proof:=0xd06c38761a071123a6078a06856080f122610ca08a18464b0d018f8687438312b0c0890
private def Zj:Proof:=0x2bc313abc312abc210abc3102bc3042bc301abc3008c07
private def Zk:Proof:=0x9122446a11103e90d943480ba42850914189059c123040c0a302070f
end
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
 rcases plusaug30 with plusaug30|plusaug30;rcases p with p|p;rcases c5 with c5|c5;linarith only[B,G,a4,b8,bad62,c5,d2,d3,p,plusaug30,plusnnI,w,y];linarith only[D,E,G,b8,bad62,c5,d2,d3,p,plusaug30,plusnnI,w,y];linarith only[D,b2,bad62,old62,p,plusaug30,y];rcases p with p|p;rcases a2 with a2|a2;linarith only[B,D,G,a2,b6,b8,bad62,d2,p,plusaug29,plusaug30,w,y];rcases plusgflat3 with plusgflat3|plusgflat3;linarith only[B,D,G,a2,b6,b8,bad62,d2,p,plusaug29,plusaug30,plusgflat3,w,y];rcases b9 with b9|b9;linarith only[G,W,a7,b8,b9,bad62,d1,d2,d3,d6,p,plusaug29,plusaug30,plusgflat3,w,y];linarith only[G,V,a2,a7,b8,b9,bad62,d0,d1,d2,old62,p,plusaug29,plusaug30,w,y];linarith only[B,bad62,old62,p,plusaug30,w]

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
 ·rcases U with U|U;rcases plusplusE389 with plusplusE389|plusplusE389;linarith only[B,d2,plusnnI,plusplusE389,y];rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429;linarith only[E,G,U,a0,a7,a9,b8,bad62,c1,d0,d1,plusex856,plushirestG,plushirestY,plusnewy,plusplusE429,v];linarith only[E,G,U,a0,a7,a9,b8,bad62,c1,d0,d1,plusex856,plushirestG,plusnewy,plusplusE429,v];linarith only[U,b8,bad62,d1,d2,plusnewx,plusplusE389,plusplusE429,v,y];rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[B,G,U,a7,a9,b8,bad62,c3,plusaug21,plusex856,plushirestG,plusnewg,plusnnI,plusplusE430,v,y];linarith only[B,G,U,a7,a9,b8,bad62,c3,plusaug21,plusex856,plushirestG,plusnewg,plusnnI,plusplusE430,v,y];rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429;linarith only[B,G,U,a4,a7,a9,b8,bad62,c3,d1,plusex856,plushirestG,plushirestX,plusnewx,plusnnI,plusplusE429,v,w,y];rcases plusplusE454 with plusplusE454|plusplusE454;linarith only[B,a4,a9,b2,bad62,plusaug20,plusex856,plushirestG,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,v,w];linarith only[B,E,U,a7,a9,b8,bad62,c3,d6,plusex856,plushirestG,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,r,v,y];linarith only[B,G,U,a4,a7,a9,b8,bad62,c3,d1,plusex856,plushirestG,plusnewx,plusnnI,plusplusE429,v,w,y]
 ·rcases U with U|U
  ·rcases pluscongrestY2 with pluscongrestY2|pluscongrestY2;rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429;rcases plusintH with plusintH|plusintH;rcases plusex878 with plusex878|plusex878;rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[B,E,U,a7,a9,b4,b8,bad62,d6,plusaug21,plusex856,plusex878,plushirestX,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v];linarith only[B,E,U,a7,a9,b4,b8,bad62,plusaug21,pluscongrestY2,plusex856,plushirestY,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v];linarith only[B,E,U,a7,b4,b8,bad62,d1,d6,plusex878,plushirestX,plushirestY,plusintH,plusnewy,plusnnI,plusplusE429,plusplusE430,v];rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[B,E,U,a7,a9,b8,bad62,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plushirestY,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v];linarith only[B,E,U,a7,a9,b8,bad62,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plushirestY,plusintH,plusnewg,plusnnI,plusplusE429,plusplusE430,v];linarith only[E,G,U,W,b8,bad62,d0,d1,plusaug20,plusex878,plusintH,plusnewy,plusplusE429,plusplusE430,v];rcases plusex878 with plusex878|plusex878;rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[B,E,W,a0,a7,a9,b4,b8,bad62,c1,c3,d6,plusaug21,plusex856,plusex878,plushirestX,plusnewg,plusnnI,plusplusE429,plusplusE430,v];rcases plusaug2 with plusaug2|plusaug2|plusaug2;linarith only[c1,plusaug2,plusintH];linarith only[B,E,U,a0,a7,a9,b4,bad62,c1,plusaug2,plusaug21,pluscongrestY2,plusex856,plushirestY,plusnewg,plusnnI,plusplusE429,plusplusE430,v];linarith only[B,E,U,a0,a7,a9,b8,bad62,c1,plusaug2,plusaug21,pluscongrestY2,plusex856,plushirestY,plusnewg,plusnnI,plusplusE429,plusplusE430,v];linarith only[B,E,W,a0,a7,b4,b8,bad62,c1,c3,d1,d6,plusex878,plushirestX,plushirestY,plusnewy,plusnnI,plusplusE429,plusplusE430,v];rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[B,G,W,a7,a9,b8,bad62,c3,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plusnewg,plusnnI,plusplusE429,plusplusE430,v];linarith only[B,G,W,a7,a9,b8,bad62,c3,plusaug20,plusaug21,pluscongrestY2,plusex856,plusex878,plusnewg,plusnnI,plusplusE429,plusplusE430,v];rcases plusplusE389 with plusplusE389|plusplusE389;linarith only[B,d2,plusnnI,plusplusE389,y];linarith only[G,W,a4,b8,bad62,c3,d1,d6,plusex878,plushirestX,plusintH,plusnewx,plusplusE389,plusplusE429,plusplusE430,v];linarith only[pluscongrestY2,plusplusE429];linarith only[pluscongrestY2,plushirestY,plusplusE429];rcases plusintH with plusintH|plusintH;linarith only[B,D,E,U,a7,b2,b8,bad62,d1,d4,pluscongrestY2,plusintH,plusnewy,score62,v,y];rcases plusplusE389 with plusplusE389|plusplusE389;linarith only[B,d2,plusnnI,plusplusE389,y];rcases plusaug2 with plusaug2|plusaug2|plusaug2;linarith only[c1,plusaug2,plusintH];linarith only[E,U,V,a7,b4,bad62,d1,d2,plusaug2,pluscongrestY2,plusex856,plusnewg,plusnewy,plusplusE389,r,v,y];linarith only[E,U,V,a7,b8,bad62,d1,d2,plusaug2,pluscongrestY2,plusex856,plusnewg,plusnewy,plusplusE389,r,v,y]
  ·rcases plusplusE389 with plusplusE389|plusplusE389;linarith only[B,d2,plusnnI,plusplusE389,y];rcases plusex878 with plusex878|plusex878;rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[U,a4,a7,a9,b4,b8,bad62,c3,d2,d6,plusaug21,plusex856,plusex878,plushirestX,plusnewg,plusplusE389,plusplusE430,v,w,y];rcases pluscongrestY2 with pluscongrestY2|pluscongrestY2;linarith only[U,a7,a9,b4,b8,bad62,c3,plusaug21,pluscongrestY2,plusex856,plushirestY,plusnewg,plusplusE389,plusplusE430,v,y];rcases plusaug2 with plusaug2|plusaug2|plusaug2;rcases plusplusE390 with plusplusE390|plusplusE390;linarith only[D,E,a7,b4,b8,bad62,c1,d1,d4,n,plusaug2,pluscongrestY2,plusex856,plusnewg,plusnewy,plusplusE390,score62,v,y];linarith only[D,U,a7,a9,b4,b8,bad62,c1,c3,d4,n,plusaug2,plusaug21,plusex856,plusnewg,plusplusE390,plusplusE430,score62,v,y];linarith only[B,D,U,a7,a9,b4,bad62,c3,plusaug2,plusaug21,plusex856,plusnewg,plusnnI,plusplusE389,plusplusE430,v,y];linarith only[B,D,U,a7,a9,b8,bad62,c3,plusaug2,plusaug21,plusex856,plusnewg,plusnnI,plusplusE389,plusplusE430,v,y];linarith only[U,a4,a7,b4,b8,bad62,c3,d1,d2,d6,plusex878,plushirestX,plushirestY,plusnewy,plusplusE389,plusplusE430,v,w,y];rcases plusplusE390 with plusplusE390|plusplusE390;rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429;rcases plusintrestX with plusintrestX|plusintrestX;linarith only[U,a4,a7,b2,b8,bad62,c3,d1,plusintrestX,plusnewx,plusplusE389,plusplusE429,v,w,y];rcases a2 with a2|a2;rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[a2,a9,plusaug20,plusaug21,plusex878,plusintrestX,plusplusE429,plusplusE430];linarith only[B,W,a2,a4,a9,b2,b8,bad62,c3,d4,plusaug20,plusaug21,plusex856,plusex878,plusintrestX,plusnewg,plusplusE429,plusplusE430,score62,v,w];rcases plusintH with plusintH|plusintH;linarith only[A,B,E,G,a2,b2,d0,plusaug20,plusex878,plusintH,plusintrestX,plusnnI,plusplusE390,plusplusE429,plusplusE430,v];linarith only[G,U,W,a4,b8,bad62,c3,d1,plusex878,plushirestX,plusintH,plusnewx,plusplusE389,plusplusE429,v,y];rcases a6 with a6|a6;rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[a6,plusaug20,plusaug21,plusex878,plusintrestX,plusplusE429,plusplusE430];linarith only[a6,plusaug20,plusaug21,plusex878,plusintrestX,plusplusE429,plusplusE430];rcases plusintH with plusintH|plusintH;linarith only[A,B,E,G,a2,a6,b2,d0,plusaug20,plusex878,plusintH,plusintrestX,plusnnI,plusplusE390,plusplusE429,plusplusE430,v];linarith only[G,U,W,a4,b8,bad62,c3,d1,plusex878,plushirestX,plusintH,plusnewx,plusplusE389,plusplusE429,v,y];linarith only[B,G,U,a6,a7,a9,b8,bad62,d1,plushirestX,plusnewx,plusnnI,plusplusE390,v,y];rcases plusaug2 with plusaug2|plusaug2|plusaug2;linarith only[E,U,W,a7,b4,b6,b8,bad62,c1,c3,d1,d4,n,plusaug2,plusex856,plusex878,plusnewg,plusnewx,plusplusE390,plusplusE429,score62,v];linarith only[U,a0,a7,b4,b6,bad62,c1,c3,d4,plusaug2,plusex856,plusnewg,plusplusE390,plusplusE429,r,score62,v,y];linarith only[B,G,U,a7,b8,bad62,c3,plusaug2,plusex856,plusnewg,plusnnI,plusplusE390,plusplusE429,v,y];linarith only[U,a4,a7,b2,b8,bad62,c3,d1,plusnewx,plusplusE389,plusplusE429,v,w,y];rcases plusplusE430 with plusplusE430|plusplusE430|plusplusE430;linarith only[B,D,U,a7,a9,b4,b8,bad62,c3,plusaug21,plusex856,plusnewg,plusnnI,plusplusE390,plusplusE430,v,y];linarith only[B,D,U,a7,a9,b4,b8,bad62,c3,plusaug21,plusex856,plusnewg,plusnnI,plusplusE390,plusplusE430,v,y];rcases plusintrestX with plusintrestX|plusintrestX;rcases plusplusE454 with plusplusE454|plusplusE454;rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429;linarith only[U,V,a4,b8,bad62,c3,d1,plusaug26,plusintrestX,plusnewx,plusplusE390,plusplusE429,v,w,y];linarith only[B,a4,b2,b4,bad62,plusaug20,plusex856,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,v,w];linarith only[U,V,a4,b8,bad62,c3,d1,plusaug26,plusintrestX,plusnewx,plusplusE390,plusplusE429,v,w,y];linarith only[B,D,E,U,a0,a7,b4,b8,bad62,c1,c3,d6,plusex856,plusnewg,plusnnI,plusplusE430,plusplusE454,v,y];rcases pluscongrestY2 with pluscongrestY2|pluscongrestY2;rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429;rcases plusaug2 with plusaug2|plusaug2|plusaug2;linarith only[U,V,a4,b8,bad62,c3,d1,n,plusaug2,plushirestX,plusnewx,plusplusE390,plusplusE429,v,w,y];linarith only[U,V,a4,bad62,c3,d1,plusaug2,plusaug26,plushirestX,plusnewx,plusplusE390,plusplusE429,v,w,y];rcases a2 with a2|a2;linarith only[a2,plusaug2];rcases a6 with a6|a6;linarith only[a2,a6,plusaug2];linarith only[G,U,a4,a6,a7,a9,b8,bad62,c3,d1,plushirestX,plusnewx,plusplusE390,plusplusE429,v,w,y];linarith only[pluscongrestY2,plusplusE429];linarith only[plusintrestX,plusplusE429];rcases plusplusE429 with plusplusE429|plusplusE429|plusplusE429;linarith only[pluscongrestY2,plusintrestX,plusplusE429];rcases plusplusE454 with plusplusE454|plusplusE454;linarith only[B,a4,b2,b4,bad62,plusaug20,plusex856,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,v,w];linarith only[B,E,U,a7,b4,b8,bad62,c3,d6,plusex856,plusnewg,plusnnI,plusplusE429,plusplusE430,plusplusE454,r,v,y];linarith only[plusintrestX,plusplusE429]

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
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcE k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yk (YJ (YT (Y7 (Y9 (Yad row68_6 row68_27) (Y0 row68_11 row68_25)) (Y1 (Y4 row68_7 row68_9) (YR row68_32 (YW row68_8 row68_4)))) (YQ (YY (YX row68_18 row68_5) (YM row68_17 row68_13)) (YD (YG row68_10 row68_2) (YC row68_3 (YI row68_50 row68_30))))) (Yj (Yw (YH (YO row68_21 row68_34) (Yy row68_26 row68_38)) (Yi (YF row68_0 row68_48) (YB row68_49 (Yl row68_182 row68_1)))) (Ym (Ys (Yh row68_108 row68_15) (Yf row68_19 row68_42)) (Yt (Yo row68_100 row68_71) (Yz row68_29 (Yv row68_14 row68_24)))))) (Y2 (YE (Yr (Yx (Yg row68_23 row68_22) (Yn row68_40 row68_28)) (Yq (Yp row68_90 row68_43) (Yu row68_64 (YA row68_44 row68_41)))) (YN (YL (YK row68_144 row68_91) (YP row68_51 row68_336)) (YU (YS row68_375 row68_45) (YV row68_606 (YZ row68_63 row68_691))))) (Yaf (Y8 (Y5 (Y3 row68_468 (Yd (Ye (Yc Xa (Ya Xl1 XaT)) (Yc Xa (Yb Xnr XaT))))) (Y6 row68_437 (Yd (Ye (Yc Xa (Yb XpV Xe)) (Yc Xa (Ya Xpw Xe)))))) (Yab (Yaa row68_671 row68_669) (Yac (Yd (Ye (Yc Xa (Yb (Yb (Yb Xzm Xs) XJ) Xam)) (Yc Xa (Ya (Ya (Ya Xco Xs) XJ) Xam)))) (Yae row68_96 row68_97)))) (Yak (Yai (Yag row68_12 row68_16) (Yaj row68_218 row68_53)) (Yam (Yal row68_77 row68_61) (Yan row68_102 (Yao row68_57 (Yd (Yah (Ya (Yb (Ya (Yb (Ya (Yb (Ya (Ya Xvh Xcd) XeU) Xce) XyY) Xks) XcS) Xs) XM) Xa))))))))))
  (.d 30 (.d 52 (.d 50 Za (.d 53 (.d 41 (.d 49 Zb 0x8148d138d0b0d183300830609128f23840f0c192e1a0704050583068b120707091f0c188b0c0813) 0x38149c89ce42c8a001915018ac348e881e2116058216416b20d1d1202838142e3618101a8891) 0x9001d0087158923a40f1116a01903040d058d06a907070c081a880d)) (.d 49 (.d 41 (.d 59 0x28148a454361d8b40295179141251038a44a3523b003c9105bdc1a2912074340d1f08c3828188911 0xd23851e881dbc1a101883159014911291122c0f050e910d230c150691058905130409028812) (.d 59 0xd098c05231138c42c0d08904003115078763d178145629048840e1923a203c7f05abc1a19120441c110e0913 0xd23851e821db41a0517031591151014911389122c0f050e170c110b05098508ab069f058f0409028814)) 0x1113910b111803158d23ac0f0902b41a0b042105ad068912051e8922050e1018930c0811)) (.d 30 (.d 52 (.d 50 Za (.d 53 (.d 41 0x292380c7c381a920687116044564d151805261128c448bc0f17c34410baf42a610a1ec1a7b0585c1049008913 (.d 58 (.d 25 Zc (.d 55 0x207441b906a41a245820c9420507941a7059414902870c 0x1706e4500104541915a442a060ca448e900f0243a2902864585b05a341e5d06874140d081c47a0c1a8912)) 0x1c05271139c42c6d000c4540515a242a1923a203c0b0e92458ab05ad41a15050e448110b8b074241a8912)) (.d 58 (.d 25 Zc (.d 54 0x1f426210886456910a8b8329123a403c4d0eb840a411684c1631069e414dc1b1c47aac1d03430201a8912 (.d 55 0x2c84c681b86a1154402248adb10a824191848ed80785b0e9a2053045a580c849059220d20414aa0d8601a8992 0xb4265c1b88422450006456910a818329123a403c1f0e8a40a4116864168d078c41a1d051c47a201a8912))) 0x50982844f400062b450a8691d103c061d1916900c82c10220b3d068c8383c383c3a0c1a8891))) (.d 54 Zd (.d 50 0x2d098b422311501456890a8648e880f05c3ab0190541027059241e9106874383d0c090f (.d 53 (.d 41 0x691c206c1c35081a0e8b00c56322a38149c8947448881e050e9c8687c308a15390a0f8346c16120a03040894 0xc48e171e8c86a541a1945809158d4545c149744e2f122303c150e8dc2e5d0b2342a4307ae41aa5058a4142d028914) 0x515a90a9923a80f0b0ea1029116a019341a030599069505111e850e0d0c081a8810)))) (.d 52 (.d 50 Za (.d 49 (.d 41 (.d 59 0x605211150307699008a45e090480c1821038644a2923b0068050685448191f00c3810188910 (.d 53 Zb (.d 27 0x1406d342422474c0f0e8b4e0641e081d07258680c7c52180e1a888c (.d 25 (.d 70 0x814830360e1dabc021117854242c0c8440e09128cc8e140f2f868330405c1e1b120208c1d1f0b062170c0913 (.d 31 0xc6470308c1a8f80e1db403417062208bc091585e240683e1a078050e0b41910c101981d6f008990 0x3e471623088f81876f8340c18818ac44540e24020f880783036401905078c8204c0e0a026f008892)) (.d 57 (.d 32 0x21030921c8603 (.d 65 (.d 54 0x2123b220851f191eac1b021a0c190818891785120210080f040d850d020c850805069d040303b1030814 (.d 70 0x8100d01120d8515110085179123a00f091689030904050685050312051e9c2088231d0d051f0418950c041a8816 0xa100e0da1009517860c9123a40f2019201a0b040b068d080e1b0b120a2082231f0d071f1418841c8814)) (.d 65 0x309220a1c8603 (.d 66 0x16471884210451f063d606860c8818922f1448108080f081b143410645068e080c0e28197008794 (.d 66 0xe7238c021048208851f0241c81a1ab3a1a11c19090188911783516848148491286d120481003c0f0360d8240c8130c08f070630404901b3b008a17 0x248e21084208a3e686860c8818922f1448108080f081b143410645068a080c0e180d9008793))))) (.d 51 (.d 58 (.d 31 0x694261411514840202915805c180d20c85448e0b00f01603e0110ea720680d90781e4140b11f0124382901d0b10 0x7442602d010504545210080a4560e80c85448e0b00f00583e0270ea930681050781e4140b11f0124382e81d0b10) (.d 70 0x9238846147c10ec21d1039086aa0d04188a2d0c48407860d8a1a2c3048219008791 (.d 40 Ze 0xd06c14002c3b3900838ac3032220719130c0a0748ec01e3d040c8402c485046430d038f898745831601c8894))) Zf)))))) 0x3e47111f370d07064062b1d150e0a4744e1e24100f0187054303a1611090b8381c1a1a086f008892) 0x3e47111f370d0706438311d18018ac744e1e24100f0187054303a1611090b8381c1a1a086f008892)) (.d 67 0x30121a2218603 (.d 67 (.d 66 0x30121a2210603 (.d 65 0x30121a2208603 (.d 49 (.d 27 (.d 53 (.d 41 0x21490363150c5e3038c4a323b03c3040c483203086f0d086270c070f 0x7c0a4f9139f21619454038ad190906a474603c4a8b02d040ca0b1941a3e890190ba2e1a00c7c358604a1a8992) 0xa03622474c0f0e8b43c1098431d22258680c7c52180e1a888b) (.d 69 0x3202228602 (.d 59 (.d 54 Zd (.d 70 0xd8361d150907665178145631048d40e1d23a803c31068406c0f121847e0520280861423284341c188912 (.d 66 0x2212218602 (.d 31 (.d 58 0x4115118768d1786456150484c189123a403c480f8643ae1029741e07069c47a1d1fa4434741d0911 (.d 69 0x101b087668bcb038a47603c607ca1a0e0d144831084229446643440e88188790 (.d 69 Zg 0xc3b545e48243038a47603c607c5120e3f14803108a228446643428708188790))) (.d 58 0x250110454581dac45e19158e4129123a403c120f8ac3ae1029741e19069c47a651fa4434981d0911 (.d 69 0xd01180d91150a1d95178d0495038923b00f060f93068c1b051f88229823310d041d0811 (.d 69 Zg 0x26808680d8843b3d45e268248d03882474c03c1307c39120aa3f130843d11430232521a0247c0e0e870188992))))))) (.d 70 (.d 32 0x15d238dc119d708601a3e0a81d8a80c40ac562a22a0a912184081d703c5281b7510d1998606142e1ba0f277040a91 (.d 53 0x410101b087628bc523b01e140648b041a1208241e38345120a4020861118d0bb21a2062286041a8795 0x2020220d828a8145e2a47480f0880c440a222d301a04820141a1a0a0312048f45480104310232486810624a18081a8896)) (.d 25 (.d 40 0x4109a02274042c20844741d81e2b6a0328089900140aa477703c97820411713a0f2a41a2a891dc219ba1a0e438540c4130c0995 (.d 31 0x127b23980511849e87649e83103b31587640a03b244c162e2433bc0fb3bc0782c5c380ec81b58b10d28a60640ecc1460160803b3008c91 (.d 58 (.d 51 (.d 54 Zd (.d 56 Zh 0xa5010aa06c538761e60103f15acc06433442522262901404191ca403c0a41f0c7118b18204c41e2fe0a331020cc0e09588c4603a104188a95)) 0x3c8e562340c800a1da0066141880c56091514050511308c480a0f9403c380c9341a210405c0e15010912) (.d 69 0xd01100d881da40c8f038923b00f060f8e1a19040707891208229a23310d041d10188811 (.d 69 Zi 0x134047e06c381d9e81917c0e948992814082474c03c1307c5d1184c342a4101783d2822954460247c0e0e870188993))))) (.d 32 0x1d1238b308c9d02180447c0e01d870062039158704540e1122cc0409d00f06e4389c10d0598320b10c0b34201ed0783dc18349040b13 (.d 53 0x210103621d8c8ec0f0c069160868704241e5068c4832010862232c2ed0d106241a8713 (.d 57 (.d 65 0x309220a1c8603 (.d 54 Zd (.d 51 (.d 41 (.d 58 (.d 50 0x2c26108070884190c06a0c8d07a23f108d40e881c878b 0x9891c0288d268410271f05b8f4150761d43a0701c8a50d116064150310551203a0805803c1041b13b0d04d0646cc142da05075018a94) (.d 69 (.d 60 0x21e0808050362a2f040c8381c3c8e781e11018481470681e080b0685890147a10410e228511904341c3a14188895 0x891c408c20450a20840f0f86840312117888905040c01e200da886830321e130507888344410260715018894) (.d 40 Ze (.d 69 Zi 0x9238823382286208920081d041b121a10189117b014311311118c10300f280d840c8309890407038d018815)))) 0xd42670337014b889dc42c6a110500b6848348e681e15168382014143a24330d018f8e0723a180a1a8893) 0x37098d81988c100740d8c1150111583c0c80b0386123a200f08d0185104021068541b06d1200b1f84220a210d0101c8a13))) (.d 58 (.d 51 (.d 65 0x20ec445e062b0f0605064348e881e0f040683c14142a100d12068fd40828843450d0487020743031070c0894 (.d 54 Zd (.d 41 (.d 56 (.d 31 0x20330b00828ac34440a0c0f2388078203e0a1d45028288c2868160811170c0e02c7a221a08188892 Zh) (.d 40 0x691d1086103b101c040d8e068183303158c8a83052a0285113a28982442881e1c0d97861442c2a1315089c8346414060821020898 0x1084c700d82e2a0a0762f8bc0915864190cc42258984a14062474403c640d0790408a0f32408320e0442095c4631c34250c5101c8996)) 0xd4260819ac052b113ac42c2d0892454071580c18040c8948ecc0f04c3a1f040341a55120441ccc21b34344b0c0914))) Zf) 0x448e4c46031f070ec90746839381a0e0c43c480c204c0f0d06d2c34101911080583cac10220707018893))))))))) (.d 32 0x30101113910b1118050083158d060923ac0f070409078912051fac21910bad0d050e1018830c0813 (.d 54 Zd (.d 27 0x49139242c280d9246007158948ecc0f07c100d068606c251233086252233434050e120625b0c0911 (.d 70 0x4489c890b0f01b22460018ac4d23ae81e10c101e834081b08a245d086229103c232da1a0247c440c4bf0c0992 (.d 25 0x6101513950b15180315940c85038d23b80f070185028b0403068b12031ea02185220a23390d070e1418850c0816 0x6d2130da04044889c8910b00e2110be0364488c01131582f8191ab48ebb60783690189720512e0682c98204491204ba3d27308617c1197650d00123e0294384480c43ab0c0b98)))))))) 0xc8ea0561a1820c7a6404218687)))))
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
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Yct k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YH (YX (Y4 (Y9 (Yad row68_69 row68_11) (Y0 row68_25 (Y7 row68_7 row68_4))) (YR (Y1 row68_5 row68_17) (YW row68_13 (YT row68_10 row68_3)))) (YD (YM (YY row68_26 row68_0) (YQ row68_79 (YG row68_35 row68_80))) (YI (YC row68_1 row68_108) (YJ row68_95 (YO row68_81 row68_29))))) (Yf (YB (Yw (Yy row68_14 row68_22) (YF row68_40 (Yi row68_28 row68_37))) (Yj (Yl row68_181 row68_209) (Yh row68_21 (Ys row68_124 row68_117)))) (Yv (Yo (Ym row68_455 row68_399) (Yt row68_724 (Yz row68_54 row68_164))) (Yg (Yk row68_604 row68_810) (Yx row68_6 (Yn row68_57 (Yd (Yah (Ya (Ya (Ya (Yb (Ya (Yb (Yb (Ya (Ya XFO Xcd) X2) Xbc) Xaa) XeX) Xg4) XaJ) Xgc) XdS) Xa)))))))))
  (.d 29 0xa03303182144e41d5100686 (.d 16 0x58241c348605370182040e44e0619060e9c8008c400a040906888c (.d 38 (.d 34 (.d 33 0x904850d19028d018808090507040d13860ea1000410901102130d00880e (.d 33 0x111382130a1085100c0e850d080809050904a50285021101a100080d (.d 33 0x904850d17028d01880809050d13820ea10005020a10981102130f00880e Zj))) (.d 34 0x50d2502a501880809050b042513820ea1001910050208110213080d 0x904850d2502a50188080b042513820ea1001910050208110213080d)) (.d 35 0x282430d26053c0620403098a0a0c10389c50a8c1d4400208c613078e (.d 31 (.d 36 (.d 18 0x33048330d247029d30180c080130a0380923113821038170c9e9000250d96f100241200813459068a10 0x4d0d2a9029cb01830080490a050093051381b0c845072c9000910d9ed100330209012010130a100869068a11) (.d 30 (.d 12 0x5f0483b0d28f02abf0181c0800b09aad138e0060150a835078170c8340f229001d31003502020118341203813059068a13 (.d 18 0x44121a180b0d39815ec0628100309918202024e6270c0602854141e081e060fa88015440082406130893 (.d 33 0x18824250c04e1a67c0abf80c4c08012141f410070499f138480c0442c0907d310025a20070420808c0e134992 (.d 33 0x168600c34ce0503018204074280412731396031042c2c1f110004871b4401a047010a008c2048d42685008894 (.d 33 0x904850c070d3f02af018c0802092f138406020fb1001d1005021410821311010810 Zj))))) (.d 17 0xe270c4a307430d1011141c28347049a050c08380d100078c (.d 17 0x32090b0d2d8154c060c10050a0d8218c4e12160d03848394400381145100408c684d1e0d1d058892 0x2209090d24815640606131b042889c842c0607200f20800943840113910048101048382691068892)))) 0x241218691018810444e685c303920e183e8800b1012041c4a3098d05878f)))))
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
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YJ (YT (Y7 (Y9 (Yad row68_6 row68_11) (Y0 row68_25 row68_7)) (Y1 (Y4 row68_4 row68_5) (YR row68_17 (YW row68_10 row68_3)))) (YQ (YY (YX row68_33 row68_26) (YM row68_0 row68_35)) (YD (YG row68_80 row68_1) (YC row68_15 (YI row68_114 row68_29))))) (Yj (Yw (YH (YO row68_23 row68_22) (Yy row68_28 row68_37)) (Yi (YF row68_72 row68_43) (YB row68_58 (Yl row68_66 row68_384)))) (Yo (Ys (Yh row68_30 row68_605) (Yf row68_52 (Ym row68_445 row68_607))) (Yz (Yt row68_587 row68_54) (Yv row68_495 (Yk row68_27 (Yd (Yah (Ya (Yb (Ya (Ya (Yb (Ya (Yb Xna XjH) Xbc) Xaa) Xy1) XaJ) Xbn) XdS) Xa)))))))))
  (.d 34 (.d 23 (.d 22 (.d 30 (.d 16 0x4890911a022083c286c50d0817102c284c5090611082028391068a0c1410181c3030792 (.d 29 0x14110c1e203a686c40b8a130c241040507120d24142820502878d 0x512203a50c902e40b142a5099424308941c3038c0c5029408500070f)) 0x512083c50e102e40b142a5099424308941c5022406900070d) 0x6890d1198221c34305c60b0e131c2438391068e0c0c122820302078e) 0x1d121d119c110510090d050c900b8d0a09090307b1068906110591040d0387030810) (.d 31 0x144820f943850a8c1e703a40a5020708 (.d 22 (.d 23 0x1448811083e50d943240b902c50a94265090c225071408901870e Zk) (.d 33 (.d 23 0x15120d11ae110c108c0f990d870d090c020b8a0b030987090507830707060905890483040b028d010814 Zk) (.d 33 0x15120d11a411121085100c0f990d8d0c8d0a87079102080b (.d 33 0x22242446b088c108a1a243040585090a0f1418482c70486087c0a5810d010790 0x1448e236109881c0e6047008687))))))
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
