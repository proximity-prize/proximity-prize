import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

section UnitCompanionPb64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (u:0≤ b)
 (P:0≤ a)
 (r:0≤ z)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (e2:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (p:0≤ -xr∨0≤ -yr)
 (c0:0≤ yr-uu∨0≤ yr-zz)
 (d3:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (L:0≤ 1-rA)
 (C:0≤ -d∨0≤ -1+d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (pluspbc1:0≤ -k-2*i∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc3:0≤ -o+2*d∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc4:0≤ rA-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc6:0≤ 1-i-a-2*R∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤k+a+3*i-2*T+2*v+2*o-4*d:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_27 (.branch 2 row68_8 row68_18)) (.branch 4 row68_94 (.branch 5 row68_2 row68_33))) (.branch 9 (.branch 7 row68_26 (.branch 8 row68_0 row68_114)) (.branch 11 (.branch 10 row68_29 row68_23) (.branch 12 row68_22 row68_28)))) (.branch 20 (.branch 16 (.branch 14 row68_70 (.branch 15 row68_43 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 3 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 13))))))) (.branch 18 (.branch 17 row68_30 row68_55) (.branch 19 row68_371 row68_52))) (.branch 23 (.branch 21 row68_12 (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 7)))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.sub (.var 22) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.num 1) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4))))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4))) (.num 0))))))))
  (.step 24 (.step 22 (.step 23 (.step 18 (.step 25 (.step 21 (.step 17 (.sum 14 7 0x20225080c024090c2840b0832) (.step 13 (.step 19 (.step 8 (.sum 14 4 0x809882a40c8810) (.step 14 (.sum 15 17 0x14341064c0a8e14402620488088a100c1e40389058a0a10108818d0206021400) (.sum 13 10 0x2840c12a064092038c14a075062034810))) (.sum 14 5 0xc06304a0264069030)) (.step 14 (.sum 15 15 0x8088a10440c6810409120b14344038307900d1c28405460c06021400) (.sum 12 7 0xc20c0c82481cc0ec1881a)))) (.sum 12 2 0xc3482a)) (.sum 12 2 0xc34832)) (.sum 13 5 0x102460520b205c830)) (.sum 12 2 0xc3482e)) (.sum 12 2 0xc3482c)) (.sum 12 2 0xc34830))
  ⟨⟨⟨⟨u,⟨P,r⟩⟩,⟨F,⟨V,h⟩⟩⟩,⟨⟨Q,⟨f0,q⟩⟩,⟨⟨N,e2⟩,⟨a8,h7⟩⟩⟩⟩,⟨⟨⟨p,⟨c0,d3⟩⟩,⟨⟨L,C⟩,⟨a2,a0⟩⟩⟩,⟨⟨plusaug26,⟨pluspbc1,pluspbc3⟩⟩,⟨⟨pluspbc4,pluspbc6⟩,⟨pluspbc8,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤k+a+3*i-2*T+2*v+2*o-4*d:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree64pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·by_cases hi:1≤a+2*R+i
  ·exact Or.inl (by omega)
  right
  by_contra! bad
  have jm:2*((m+1)/2)+(a+2*R+i)+2*f≤1:=by
   clear * - r11 r18 op bad
   omega
  have bound:m≤2∧f=0:=by
   clear * - r9 r10 r21 r13 r44 jm
   omega
  have mz:m=0:=by
   clear * - bound r8 r9 r10 r18 r21 jm
   omega
  have lev:a+2*R+i=0:=by
   clear * - mz r10 r21 jm bound hi
   omega
  have odd:(R+T)%2=1:=by
   clear * - r11 r18 lev op bad bound mz
   omega
  clear * - r0 r5 r6 r18 r23 r39 eu na lev odd bound mz
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionPb64

section UnitCompanionHaX64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (B:0≤ H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (d0:0≤ z)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (h7:0≤ -yy∨0≤ -1+yy)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (k1:0≤ -rE∨0≤ -2+rE)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (v0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut7:0≤ (-2)-(a-1*z+2*R)∨0≤ (a-1*z+2*R)-(0))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤2*k-1*l+1*z+8*i-1*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 22 (.branch 11 (.branch 5 (.branch 2 (.branch 1 row68_6 row68_104) (.branch 3 row68_7 (.branch 4 row68_306 row68_8))) (.branch 8 (.branch 6 row68_18 (.branch 7 row68_105 row68_2)) (.branch 9 row68_33 (.branch 10 row68_65 row68_0)))) (.branch 16 (.branch 13 (.branch 12 row68_35 row68_1) (.branch 14 row68_150 (.branch 15 row68_116 row68_191))) (.branch 19 (.branch 17 row68_129 (.branch 18 row68_130 row68_135)) (.branch 20 row68_152 (.branch 21 row68_153 row68_237))))) (.branch 33 (.branch 27 (.branch 24 (.branch 23 row68_231 row68_181) (.branch 25 row68_228 (.branch 26 row68_124 row68_426))) (.branch 30 (.branch 28 row68_192 (.branch 29 row68_394 row68_393)) (.branch 31 row68_427 (.branch 32 row68_409 (.leaf (.alt (.le (.num 0) (.neg (.var 26))) (.le (.num 0) (.add (.neg (.num 2)) (.var 26))))))))) (.branch 39 (.branch 36 (.branch 34 row68_602 (.branch 35 row68_811 row68_569)) (.branch 37 row68_233 (.branch 38 row68_16 row68_31))) (.branch 42 (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 15)) (.num 1))) (.le (.num 0) (.sub (.var 15) (.num 2))))) (.branch 41 row68_253 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.var 3) (.mulL 1 (.var 6))) (.mulL 2 (.var 10))))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.mulL 1 (.var 6))) (.mulL 2 (.var 10))) (.num 0))))))) (.branch 43 row68_327 (.branch 44 row68_89 (.leaf (.lt (.add (.add (.add (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 6))) (.mulL 8 (.var 7))) (.mulL 1 (.var 8))) (.mulL 4 (.var 9))) (.mulL 1 (.var 12))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 38 (.step 13 (.step 30 (.sum 15 12 0x38199049a161c1868642068e2c1c0a3800307181e184c) (.sum 15 11 0x7030e0c343410347160e051c001838c0f0c266414)) (.step 21 (.step 30 (.sum 19 18 0xb2021340ca0824910b0a20c24432130340d0400618144580b8405902872000b02a0b848900f0822505416) (.sum 18 18 0x27010740c090489c18490d0381a070409c580b080a40a21000502a030b82c24480f0884c0b05a4414)) (.step 41 (.step 15 (.step 30 (.sum 16 19 0x8404540c4412242c34182432401e281a4436345824204428102a240e0c24203c304c30524454) (.sum 16 18 0x8404540c34182434401e281a4436345824204428102a240e0c24203c304c305244544414)) (.step 30 (.sum 14 13 0x140c90b141890c881e5161400307140e80f104c4149402) (.step 28 (.sum 15 13 0x24043818506121a143628b0308060e203c2098414881c4414) (.step 31 (.sum 17 23 0x61010b8193418421a020786034c4360e184d160c8412428ba05080a82849403e401e1c13040a524547a0b180e208281402) (.step 35 (.step 33 (.sum 18 22 0x450110c0c29061e43402078881a250d9045813080c42845028e400040a8142e110380c24241086046381305416c10501402) (.step 34 (.step 43 (.sum 21 22 0x8c808fc42c57a0c1210c84603c1181a09a1834d160b48511f40a2320001c0a88c80cb840e01e1204810876098124542b82b2f9058d882824044) (.step 43 (.sum 17 20 0x7a2c0c15848a8f04c2022081090865c42c2815290a05848601e640d2d0618828c40e9a063d02988058400) (.sum 17 22 0x16808ec0ce216350610864581e500d030c228b0a4285a00100a9680ce40e121208109a0982454982b1505988284044))) (.step 36 (.step 32 (.sum 18 23 0x24404150315418110d0201e0e06814303d1609420190a0302a290381c2448100403c30120704c4c1492454290594414181110402) (.step 29 (.sum 17 21 0x442c0a0c0d08b4864401e100d0302048b024280e0505001880c840ec01d18100c084204620240813010a41044) (.sum 18 23 0x114041f0313418550d0081e100689436411604c200d0a1140a39000a02a050b8440e15093003a540f0e04c2515054160c1101402))) (.step 36 (.sum 20 20 0x3841818c342301e1181a03430014082fc581dc28154005840e2e842d283ce40481784c3b8522ec541e416424140884446402) (.step 29 (.sum 18 20 0x230b12418ff0c8b01e1606814303f1609c28050287400c80e8e84216119c0481e13128523b150a416201116402) (.sum 18 23 0x114041f0313418550d0081e100689436411604c200d0a1140a39000a02a050b8440e15093003a540f0e04c2515054160c1101402)))))) (.step 39 (.sum 20 20 0x2541811c341701e0b81a024301fc5812c280e4003b40e0203e0c03c058460f84c9604e278521dc54144161d8382e4142e402) (.step 43 (.sum 16 20 0x240434263c18243414361c580c20140a1c00302a1c0e1c24303e2046184c104e0852145408568414) (.step 43 (.sum 16 18 0x8404340c54182434181a443634582420140a302a1c242046304c404e2052445410568414) (.sum 18 22 0x59010b40c390b16418150d0581a2d0d80c30451605c20050a0b400340a8340e1b090504634131604e2d15130561505a2414))))))))) (.step 30 (.sum 15 14 0xa06441248585061219081a28b09029200102a184880f08261052) (.sum 15 13 0x140c283090d040d1458481490008150c24407841308294414))))) (.step 40 (.sum 12 2 0xc4a850) (.step 30 (.step 13 (.sum 15 12 0x38199049a161c1868642068e2c1c0a1838c0f0e25184c) (.step 21 (.sum 16 16 0x2458204c244a403c4432442c102a0c240c200c1c081a241884122c0c240a2404) (.step 40 (.step 15 (.sum 15 20 0x48089032209242c383090c880f101a286c71606101428381440a86070c2440786130c281454) (.sum 15 17 0x245840a0c13201e4432885840a8612081e1838206920c4412281c90312051402)) (.step 40 (.sum 15 12 0x28191049216141848645160a050c1c407851288260850) (.step 15 (.sum 15 20 0x480910492161c184864407880d143638b03080a141c0a20543038612203c389461310281454) (.sum 15 17 0x245840a0c131225403c886510b08150c24103c307040d2418882450392051402)))))) (.step 13 (.sum 15 11 0x7030e0c343410347160e050c1c60787128c266414) (.step 21 (.sum 16 15 0x24042c0c24184434081a24580c20240a102a0c1c0c24403c244a204c8414) (.step 40 (.step 15 (.sum 15 19 0x90112061c184868407880d143638b03080a141c0a20543038612203c30986140a2a4414) (.step 28 (.sum 16 17 0x24042c0c24184434081a143624580c20240a102a0c1c0c24403c204c205010388414) (.step 35 (.sum 17 20 0x822c38142c09860463219050bbc858102a621403090a03c881a520c150598828d40e620645028280c9402) (.step 39 (.sum 18 21 0x4c0c5d061243416078501a030c114584d028e02a390387424300f0604635129604c90138c45415058c038c1050b402) (.sum 16 19 0x8404540c442c74182434281a4436140854582420540a502a2c242046404c804e50504454c414))))) (.step 40 (.sum 15 11 0x5030a0c243428b0502860e203c289441304284414) (.step 15 (.sum 15 19 0x9010e0c2434203c4068a1b1c58184050a0e05102a181c309101e1c4a30988140a2a4414) (.step 28 (.sum 16 17 0x240424184434081a143624580c20240a102a0c1c0c24403c244a204c285010388414) (.step 35 (.sum 16 18 0x54587050804c544a20462432a42c102a44280c24201e481a34184414440e540a14084402) (.step 39 (.sum 18 21 0x4c0c5d061243416078501a030c114584d028e02a390387424300f0604635129604c90138c45415058c038c1050b402) (.sum 16 19 0x8404442c74182434281a4436140854582420540a502a2c242046544a404c804e50504454c414))))))))))))
  ⟨⟨⟨⟨⟨d3,x⟩,⟨B,⟨d8,b5⟩⟩⟩,⟨⟨d0,⟨C,g5⟩⟩,⟨a2,⟨E,t⟩⟩⟩⟩,⟨⟨⟨q,L⟩,⟨a1,⟨e5,W⟩⟩⟩,⟨⟨c0,⟨M,h⟩⟩,⟨F,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,g0⟩,⟨a6,⟨S,V⟩⟩⟩,⟨⟨a3,⟨r5,h7⟩⟩,⟨n,⟨k7,k1⟩⟩⟩⟩,⟨⟨⟨l0,⟨v0,p0⟩⟩,⟨plusaug0,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug78,⟨plusboost63,pluscut7⟩⟩,⟨plush1,⟨plusparA,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤2*k-1*l+1*(a%2)+8*i-1*b+4*yy+1*T+2*v:=by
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
 refine tree64haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHaX64
