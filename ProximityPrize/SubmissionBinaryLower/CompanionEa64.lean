import ProximityPrize.SubmissionBinaryLower.CpBoost62

set_option Elab.async false

section
set_option linter.all false

section UnitCompanionFourU64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (u:0≤ k+3*i+T)
 (b1:0≤ 1+4*T+π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (Q:0≤ -xr∨0≤ -yr)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (m8:0≤ -4-k+2*a∨0≤ k-2*a)
 (d9:0≤ -i∨0≤ -1+i)
 (c5:0≤ -rA∨0≤ -4+rA)
 (n3:0≤ -k+2*a∨0≤ -4+k-2*a)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (plusplG:0≤ -(g-yy)∨0≤ (g-yy)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail28:0≤ -(xr+(1)*(R-T-rA))+(-8)∨0≤ (xr+(1)*(R-T-rA))-(0))
 (plustail29:0≤ -(xr+(1)*(R-T-rA))+(0)∨0≤ (xr+(1)*(R-T-rA))-(8)):
 0≤3*k+2*a-4*z+12*i+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf fee))))))
  (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 row68_6 row68_25) (.branch 3 row68_7 row68_9)) (.branch 6 (.branch 5 row68_32 row68_8) (.branch 7 row68_4 (.branch 8 row68_5 row68_17)))) (.branch 14 (.branch 11 (.branch 10 row68_13 row68_10) (.branch 12 row68_2 (.branch 13 row68_3 row68_33))) (.branch 16 (.branch 15 row68_0 row68_79) (.branch 17 row68_1 (.branch 18 row68_20 row68_19))))) (.branch 29 (.branch 24 (.branch 21 (.branch 20 row68_81 row68_29) (.branch 22 row68_14 (.branch 23 row68_24 row68_70))) (.branch 26 (.branch 25 row68_222 row68_229) (.branch 27 row68_131 (.branch 28 row68_117 row68_391)))) (.branch 34 (.branch 31 (.branch 30 row68_63 row68_542) (.branch 32 row68_347 (.branch 33 row68_367 row68_46))) (.branch 36 (.branch 35 row68_813 row68_487) (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22)))) (.num 0))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 18) (.mulL 1 (.sub (.sub (.var 10) (.var 12)) (.var 22)))) (.num 8))))) (.leaf (.lt (.add (.add (.sub (.add (.mulL 3 (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 6))) (.mulL 12 (.var 7))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 37 (.step 35 (.step 27 (.step 36 (.sum 14 9 0x341430a243250d0c4c40da404d041048) (.sum 14 7 0x143431308364119048908140c)) (.step 36 (.sum 15 9 0xc28486450d06262036480841232076400) (.step 31 (.step 33 (.step 30 (.sum 15 9 0xc282868313101e20364808412b2076400) (.step 29 (.sum 15 9 0xc2a4078901a01d283e808441190242420) (.sum 15 9 0xc28486450d06262036c0749010825640e))) (.step 28 (.sum 14 7 0x143431308384119048903a420) (.step 33 (.sum 15 10 0x6142432286831312022038808441292076400) (.sum 14 7 0x1434313083e81090464122420)))) (.sum 15 10 0x61424322868313041b2404307c412b200340c)))) (.sum 15 11 0x31308252046286890c86151424282890392034400)) (.step 35 (.sum 16 11 0xc28243254342c4c24044046304a640e84206400440c) (.step 27 (.sum 16 12 0x244c50464036443444322c2a3c2444203c14240aa4068400) (.step 32 (.sum 16 13 0x144c204a1046104024341c2a1c2414221c14340e140c64069400) (.step 23 (.sum 16 11 0xc28402e243254342c4c2404304a640e84206400440c) (.step 36 (.sum 15 9 0xc28486450d06262036480841232076400) (.step 15 (.step 19 (.step 32 (.sum 17 16 0x4013070a848640c223204150d058984416120940078b8040840182529038c840a400) (.sum 15 16 0x48288098a151422881090d0a260c24282c304a00f44022080812a2074400)) (.sum 16 15 0x1826242a443284084434244c1c243416c01e54024046640e44206400240c)) (.step 34 (.step 19 (.step 32 (.sum 17 17 0x80260e15090c8184464082a1a0b130882c2412800f1700810810044182529038c840a400) (.sum 15 17 0x2414404c50a8a1144084868513061214161825007a20110408088812a2074400)) (.sum 16 16 0x1826242a443284084434244c1c243416c01e5402c0444046640e44206400240c)) (.step 24 (.sum 16 17 0x242c402e0c2a243220303434241a1c4c2406841c404410482418440e44206400240c) (.sum 14 14 0x30b102e90c883090d0c1a513241c8110c18b03b420b001c0c))))))))))
  ⟨⟨⟨⟨⟨w,g9⟩,⟨j,c6⟩⟩,⟨⟨b3,e0⟩,⟨y,⟨t,p9⟩⟩⟩⟩,⟨⟨⟨f3,C⟩,⟨d6,⟨r,b6⟩⟩⟩,⟨⟨f,g6⟩,⟨u,⟨b1,c1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rowX63,I⟩,⟨a0,⟨A,Q⟩⟩⟩,⟨⟨b2,b0⟩,⟨b4,⟨d0,m8⟩⟩⟩⟩,⟨⟨⟨d9,c5⟩,⟨n3,⟨plusaug33,plusparA2⟩⟩⟩,⟨⟨plusplG,plusplX⟩,⟨plustail28,⟨plustail29,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤3*k+2*a-4*(a%2)+12*i+2*v:=by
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
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine tree64fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r23 r6;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionFourU64

section UnitCompanionEa64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (c3:0≤ b)
 (M:0≤ -i+e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (g0:0≤ z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (y:0≤ yy)
 (A:0≤ -g∨0≤ -yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (d5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (G:0≤ -2*l+4*i+3*m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h1:0≤ -uu+zz∨0≤ -yr+zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (c4:0≤ 2-rA)
 (c9:0≤ 2-rB)
 (N:0≤ 2*w+rB∨0≤ 2*w+yr-zz+rA)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (w2:0≤ rG)
 (d3:0≤ 2-rG)
 (j3:0≤ -4-k-2*z∨0≤ k+2*z)
 (a2:0≤ -H∨0≤ -1+H)
 (u2:0≤ -xr+rD∨0≤ -4+xr-rD)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (d7:0≤ -2+yy+g∨0≤ -yy-g)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug110:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusaug113:0≤ -(yr)+(0)∨0≤ (yr)-(2))
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug38:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusintD2:0≤ -d∨0≤ d-1):
 0≤2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf w))))) (.branch 22 (.branch 18 (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m))) (.branch 20 (.branch 19 (.leaf π₀) (.leaf xr)) (.branch 21 (.leaf yr) (.leaf uu)))) (.branch 26 (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))) (.branch 28 (.branch 27 (.leaf rD) (.leaf rE)) (.branch 29 (.leaf rF) (.leaf rG))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_27 (.branch 2 row68_104 row68_7)) (.branch 4 row68_9 (.branch 5 row68_18 row68_115))) (.branch 9 (.branch 7 row68_109 (.branch 8 row68_105 row68_2)) (.branch 11 (.branch 10 row68_33 row68_65) (.branch 12 row68_0 row68_134)))) (.branch 19 (.branch 16 (.branch 14 row68_35 (.branch 15 row68_1 row68_150)) (.branch 17 row68_116 (.branch 18 row68_129 row68_130))) (.branch 22 (.branch 20 row68_151 (.branch 21 row68_135 row68_179)) (.branch 24 (.branch 23 row68_152 row68_225) (.branch 25 row68_282 row68_226))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 row68_60 (.branch 28 row68_283 row68_124)) (.branch 30 row68_284 (.branch 31 row68_525 row68_192))) (.branch 35 (.branch 33 row68_285 (.branch 34 row68_449 (.leaf (.le (.num 0) (.var 29))))) (.branch 37 (.branch 36 row68_450 row68_309) (.branch 38 row68_52 row68_394)))) (.branch 46 (.branch 42 (.branch 40 row68_142 (.branch 41 row68_532 row68_614)) (.branch 44 (.branch 43 row68_818 row68_233) (.branch 45 row68_807 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 20)) (.num 0))) (.le (.num 0) (.sub (.var 20) (.num 2)))))))) (.branch 49 (.branch 47 row68_99 (.branch 48 row68_12 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 17))))))) (.branch 51 (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 4))) (.le (.num 0) (.sub (.num 2) (.var 17))))) row68_112) (.branch 52 row68_428 (.leaf (.lt (.add (.add (.add (.sub (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 6 (.var 7))) (.mulL 1 (.var 10))) (.mulL 2 (.var 11))) (.mulL 1 (.var 13))) (.mulL 2 (.var 14))) (.num 0)))))))))
  (.step 36 (.sum 13 5 0xc0e605502109145e) (.step 39 (.sum 12 4 0xc10c6884ec54) (.step 30 (.step 15 (.step 51 (.step 23 (.step 33 (.sum 21 18 0x3981c09c203f01e1f90f8fc8483f4263f20a3f11a15009c7e43a8200f3f00b83683409436354244e0198f68247e042) (.step 46 (.sum 14 6 0x2138c086170c5e8198c12) (.sum 20 17 0xa84685d05c2704e22848a8042a844006436a802ea842c5442412c206b01e1241aa8416a84145d41237c0e))) (.sum 20 15 0x3340e114207e03c1fc247e4684984e7e43a4a01e3f02e0dc1a04c36300487e404b106633412)) (.step 23 (.step 33 (.sum 22 19 0x2a7c1032c0f01440632d0f8d04241ab098d54146591a02a84e0510000a43432d0e96281e6800b88fc1a03b0d83e848640198cb042) (.step 37 (.sum 16 17 0x142c141c5c10103c1432804a34242c2664142468143a481e602e7066104214401416) (.sum 19 19 0x790b0120e20c0e0d84069040101e0243280094811a0121d0d40a06834050d814240f4281282478108f2201e416))) (.step 40 (.sum 22 19 0x2a7c106580f0144063410906ac266591a02a84e0510000a4346590e96281e32c0b88fc1a03b0d83e848640198d5050355110d5416) (.step 12 (.step 45 (.sum 22 18 0xa9f0419603c051018d04241ab098d54146591a02a84e0510000a4346590e96281e6800b88fc1a03b0d83e84835416990066) (.sum 20 18 0x2a0180240e00c20794105403c544680a400054345443a00c0a3b41a034360a048a8404154282a05a0a45e1a066)) (.sum 20 20 0x3201812c0e584104603c07c22464680204e0740003c344643a324462302e12c0a2ac1a02c3609048aa404194280745e32050))))) (.step 33 (.step 45 (.step 46 (.step 43 (.step 51 (.sum 14 6 0x2138c086170c5e8198c12) (.step 48 (.step 44 (.sum 16 17 0x241c440e441014022432443e1c224468104e201e1408e40424281056305838604042) (.step 49 (.step 38 (.sum 16 16 0x241c440e44102432743e1c224468104e201e1408e4042428145e38624042304c) (.step 50 (.step 12 (.sum 19 18 0x3800c0ac203f818390903a131c4680409c090000a1a0d41a10810050d9502d0e05c148bd80190e0211c04c) (.step 41 (.sum 18 21 0x1446850198f05a14158a052081394042510f81434290c82c281e078a41c29068a01885040f40e0d0228404150082400) (.sum 19 19 0x2b080fe060e4240e84c711a010270240002869c01486a0d084080286ca8168702e0a45ec00c870108e02670416))) (.sum 19 20 0x488d0801904a2f1f05a0809890109021f03434248640b0a012120381e2483879068120a3d4100e81c0d022020206400))) (.sum 17 16 0x460775041c0783c24c20a391a0509ce43a600f07068186c284872021c161f0c5b066))) (.sum 17 17 0xe468683314180509c284838211d0f8e078743a061b0f0a1103c1c1a520a59041881dc404))) (.step 51 (.sum 14 6 0x2138c086170c5e8198c12) (.step 43 (.step 48 (.step 44 (.sum 19 18 0xaa071f410020786d0f836111c4680a09c050e8540f0341a0286c1412292020dc280c0ac341604c301b042) (.step 49 (.step 38 (.sum 16 16 0x241c440e44102432743e1c224468104e201e1408e4042428145e38624042304c) (.step 50 (.sum 19 18 0xe23460064148bc38171502d700560409c70130e02101436028681d09872120ac201a8347f030420402400) (.sum 19 20 0x488d0801904a2f1f05a0809890109021f03434248640b0a012120381e2483879068120a3d4100e81c0d022020206400))) (.sum 17 16 0x460775041c0783c24c20a391a0509ce43a600f07068186c284872021c161f0c5b066))) (.sum 17 17 0xe468683314180509c284838211d0f8e078743a061b0f0a1103c1c1a520a59041881dc404)) (.sum 12 2 0x85685c)))) (.sum 18 16 0x711a0bc5e76170e05a1a139c042710f814361d0a054201c078341a07049d40e2f0238404)) (.sum 18 16 0x75038542077041c03c711a0684e710e8701e0d068bc08050db84041d0a0e05a2f1781c12)) (.step 23 (.step 51 (.step 46 (.sum 14 6 0x2138c086170c5e8198c12) (.step 48 (.sum 18 16 0x710b0f40e15081c4680d06814360a1238404390a1505c2e180206625049c04271101c416) (.sum 18 17 0x3842c4b0398420710938414e11a0d04ee00b8641a090d8b8487c17358607d04b8042e11038416))) (.step 48 (.sum 18 17 0x1c42c51039f41051051c46828078341a050d82848e1010e4281a181206625049c04271101c416) (.sum 19 17 0x1c42c1981ced04072124c414388d060078e0170341a0286c0a1211c304a0661282470108e2201c416))) (.step 51 (.step 46 (.sum 14 6 0x2138c086170c5e8198c12) (.sum 21 19 0x2790b19b81c44c202f01e05f091f88d01304e2f21d0bc0b83683409436100246690109e850e205c1aa092781093c8809e416)) (.sum 20 20 0x7242c7e40ec24101a03c06c247e4148c4681a43a3f01e0d02e0f41a054360c848fe404394288e06620412720427244072416))))) (.step 51 (.step 46 (.sum 14 6 0x2138c086170c5e8198c12) (.step 48 (.sum 17 16 0x72161f0385840e03c72340e139c8701c1a061b0c1238808742820303c1990824e416) (.step 23 (.sum 18 17 0x38468d6181f05c34138b848e00f38438090db802ee10b1c42461080641ae105b84147d0492c0e) (.step 24 (.sum 21 21 0x9e42c2f20e1bf0385a8405e42a7e01e05f0302f848fc468098273f10e05e05c1b41a2f0180250d8400919a4043f2143881706a8249e416) (.sum 21 18 0x13c858cdc0e226103f00f02f848fc468098273f10e05e05c1b41a2f0180250d8400919a40427a143881706a8249e416))))) (.step 23 (.step 15 (.step 37 (.sum 18 17 0x1c42cbf041c03cc8129ac243309b5414711a1c4389207b502e0d06814360a123306625049c416) (.sum 18 18 0x711a3404a0a121c03c710e01436080b9c42c350a0142417080341a71058241425049641067038940a)) (.step 48 (.sum 18 17 0x1c42c51039f410700f14414711a1c43828078341a050d82848e1010e4281a181206625049c416) (.sum 20 17 0x3842c06c0e074103803c1c42498414384682504e384383001e3802e0641a0243617848598603741238416))) (.step 24 (.step 15 (.sum 20 20 0x1642c3e41c904103e42a5403c0fc243e414544680404e544381e01e1f02e0941a3e03003436098486a4042a4286606616416) (.sum 20 21 0x7242c1a41c6440ec24101a42a8c03c06c247e4148c4688c4383201e0d02e0f41a1a030054360c848fe404464288e0662041272416)) (.step 15 (.step 40 (.sum 23 20 0x1548599d1041c001e032406399848309099c02340324007008700650d16400f16b02e2b4834b580c01021b05c8489240cc8b8141172222d8416) (.step 45 (.sum 20 20 0x8c42c6dc0e24c20804108c03c17424ba4148c4688c4388c446ba02e0f41a054360c848bc4042f428ba05a240662d4128c050) (.step 12 (.sum 20 22 0x240181a42c52c0e0cc20714106203c0d42262468034006243801c341a4462d40a19c1a4803003c3609848f84042c4282405a0345e1a050) (.sum 21 21 0x52018062160d3039388207e03c096111f91a0168007e43802e1a1791187205c34c0a2260d1c80c00986c0e048a32020d50a0168bc5e050)))) (.sum 20 19 0x7242c7e40ec24108c03c06c247e4148c4688c4383f01e0d02e0f41a1a030054360c848fe404394288e0662041272416))))))))
  ⟨⟨⟨⟨⟨c3,⟨M,n⟩⟩,⟨Q,⟨g0,e8⟩⟩⟩,⟨⟨a3,⟨E,K⟩⟩,⟨⟨q,b6⟩,⟨y,A⟩⟩⟩⟩,⟨⟨⟨f,⟨D,d5⟩⟩,⟨G,⟨a8,a4⟩⟩⟩,⟨⟨a7,⟨p,L⟩⟩,⟨⟨B,e4⟩,⟨h1,S⟩⟩⟩⟩⟩,⟨⟨⟨⟨c8,⟨j,c4⟩⟩,⟨c9,⟨N,U⟩⟩⟩,⟨⟨x,⟨u,w2⟩⟩,⟨⟨d3,j3⟩,⟨a2,u2⟩⟩⟩⟩,⟨⟨⟨c2,⟨s1,d7⟩⟩,⟨⟨old62,plusaug0⟩,⟨plusaug110,plusaug113⟩⟩⟩,⟨⟨plusaug24,⟨plusaug26,plusaug37⟩⟩,⟨⟨plusaug38,plusaug93⟩,⟨plusintD2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w:=by
 have old62:=row_f r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine tree64ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r11;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionEa64
end

section
set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (M:0≤ -i+e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (e0:0≤ s)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (d5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (L:0≤ a-o+2*R-T-2*g+uu)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (e4:0≤ xr-yr∨0≤ xr)
 (h5:0≤ -xr+yr∨0≤ yr)
 (F:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (U:0≤ 2-rD)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (d3:0≤ 2-rG)
 (J:0≤ 2*w+rG∨0≤ 2*w+yr-uu+rE)
 (b4:0≤ -4-yy+g+rE∨0≤ yy-g-rE)
 (j3:0≤ -4-k-2*z∨0≤ k+2*z)
 (s1:0≤ -yy+g+xr-yr-rG∨0≤ -4+yy-g-xr+yr+rG)
 (h4:0≤ -4-k+2*z+2*zz∨0≤ k-2*z-2*zz)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (g7:0≤ -2+o-z-R-yr∨0≤ -o+z+R+yr)
 (s8:0≤ -k-6*z+xr-rD∨0≤ -4+k+6*z-xr+rD)
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug49:0≤ rD)
 (plusaug93:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusred:0≤ -g∨0≤ -yy):
 0≤2*k-1*l-1*s+1*z+7*i-1*b-1*R+2*H+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf w))))) (.branch 22 (.branch 18 (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m))) (.branch 20 (.branch 19 (.leaf π₀) (.leaf xr)) (.branch 21 (.leaf yr) (.leaf uu)))) (.branch 26 (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))) (.branch 28 (.branch 27 (.leaf rD) (.leaf rE)) (.branch 29 (.leaf rF) (.leaf rG))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_104 row68_7)) (.branch 5 (.branch 4 row68_9 row68_8) (.branch 6 row68_4 row68_18))) (.branch 10 (.branch 8 row68_115 (.branch 9 row68_109 row68_105)) (.branch 12 (.branch 11 row68_2 row68_3) (.branch 13 row68_33 row68_65)))) (.branch 21 (.branch 17 (.branch 15 row68_59 (.branch 16 row68_0 row68_35)) (.branch 19 (.branch 18 row68_1 row68_150) (.branch 20 row68_116 row68_190))) (.branch 24 (.branch 22 row68_191 (.branch 23 row68_129 row68_130)) (.branch 26 (.branch 25 row68_151 row68_135) (.branch 27 row68_179 row68_152))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 row68_153 (.branch 30 row68_225 row68_237)) (.branch 33 (.branch 32 row68_523 row68_60) (.branch 34 row68_192 row68_285))) (.branch 38 (.branch 36 row68_449 (.branch 37 row68_450 row68_608)) (.branch 40 (.branch 39 row68_530 row68_309) (.branch 41 row68_532 row68_445)))) (.branch 49 (.branch 45 (.branch 43 row68_452 (.branch 44 row68_616 row68_617)) (.branch 47 (.branch 46 row68_61 row68_12) (.branch 48 row68_16 row68_31))) (.branch 52 (.branch 50 row68_68 (.branch 51 row68_112 row68_253)) (.branch 54 (.branch 53 row68_588 row68_491) (.branch 55 row68_134 (.leaf (.lt (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 6))) (.mulL 7 (.var 7))) (.mulL 1 (.var 8))) (.mulL 1 (.var 10))) (.mulL 2 (.var 11))) (.mulL 2 (.var 14))) (.num 0)))))))))
  (.step 35 (.step 37 (.step 48 (.step 31 (.step 40 (.step 18 (.sum 17 16 0x3c1f3c12818107c2e060b1f0c1e8dc1c4064122907058410c0c622f15061e0a1e41e) (.step 42 (.sum 22 20 0x3c11b8d8060084150e80503c0128084480851080c4404880f87443018f0b844c281080932c41e339060aa416323048fc40c149010cc400) (.step 52 (.sum 17 16 0x5237281a100c0a050502505100a07c54302a1729082883c7c18260b2d0309810cc00) (.step 44 (.sum 17 17 0x546e14349418050b00854102808128608c283e06190b0b86850242604121d0794825440c) (.sum 19 19 0xa11b9203007058300a0a012882240744204880780f8621808c2e038502d09aa20f104181482c8b049720230400))))) (.step 29 (.sum 18 19 0x1446e48181e0505012b244805100f03ea80e86430190b82c281709aa41a2106054164d049540c410111400) (.step 44 (.step 50 (.step 54 (.sum 19 20 0x308dc201b0603214060100b03014080251c4481008c09100301f1703a14864270b88614084202182529030520202400) (.sum 18 18 0x33048603e601285c2e330a1846e09102c4487c0e9240021081a40c69010a43250180c064201b14050)) (.sum 19 17 0x583e5e0946505022172f46e0c880e5120901d1d40049840d5032720205432460c03819050280141e)) (.sum 19 19 0x3f048601f0342678094490505a2103c2e0d850f11b83220544485407501000f2106a40418864c0180c0280b058)))) (.step 42 (.step 52 (.step 54 (.step 29 (.step 43 (.sum 13 12 0x63721a10c0856423310907d422a0d5032808c00) (.sum 20 18 0x30c4206c100142e0fc6e0244018c1c2303a02c0006c0e328562140a1b4040fc32210540bc5ebd06c064180f846)) (.sum 14 4 0x310883a215206c)) (.step 40 (.step 39 (.sum 13 5 0xc12607503109d45c) (.step 41 (.sum 15 17 0x4422182480f9025142e286030a123744382840d029029084e48bd01a10362050) (.step 44 (.sum 21 18 0x7886c144220501f0130201485c18c160a237005100058012340c0f0290290c81e0a81245e0de0c08c1602808c3c41e) (.step 43 (.sum 13 12 0x63721a10c0856423310907d422a0d5032808c00) (.sum 15 19 0x1508941f304a388450b9a0b3c6ed801215ba0534042864e181c34341860a04160423341e))))) (.step 29 (.sum 12 5 0xc1ac4883a86c850) (.sum 15 17 0x341240945020a171c2848dd112201d5400381c5081206143240c101a10362050)))) (.step 54 (.step 29 (.step 43 (.sum 18 18 0x6d088d83e0d050640875108242c511b81440140e894005d0302056c10106c32241512060581b14046) (.sum 20 18 0x30c4206c100142e0fc6e0244018c1c2303a02c0006c0e328562140a1b4040fc32210540bc5ebd06c064180f846)) (.sum 14 4 0x310883a215206c)) (.step 41 (.sum 16 18 0x7422383e104a240834420c2c346e14381448240c085284041432105430601869106c2046) (.step 44 (.sum 16 14 0x143624120c260c2e0c28146e840c08520c321060086910581046141e) (.step 53 (.step 30 (.step 43 (.sum 18 19 0x1146e221a510601015860540214910465d109283e040f014361d0c83c2c95088141e590306408c10108400) (.sum 16 16 0x4422203e4c42142c2c6e0c1c5c001856240a9404243228601869906a20582846)) (.sum 15 17 0x1436284420f92210c2c28dd1000429103c880850c8830086980d44160823141e)) (.sum 17 16 0x2a110a0f8a09434142a21291b8288054482a001508048154404161920181a0d45046)))))) (.step 44 (.step 21 (.sum 19 19 0x2508892090483e0984c1c128520a06c2e09850511b80a20074481c05521030720206c32090a848180442c0d046) (.sum 20 20 0x4b422054122583e0f04a22414194021540816c2e11c283c46e034400f4480c82ae440c1e40416c3211854360601b8582d046)) (.step 52 (.sum 16 16 0x14221c12083e142e1c28941a246e54000c20140a14322854245e306808582046) (.step 53 (.step 18 (.sum 17 18 0xa844283e1825030ba4834446e1a240c090e800240a3202030c870a840601034a41a850b01046) (.step 21 (.sum 18 17 0xc412210513442070b1046e05100602469000a02a090826404210c8385438181606a1a1610046) (.sum 15 15 0xb049a0a3402285c91b9012540030545028a19285440c041a442c2046))) (.sum 17 16 0x2a110a0f8a09434142a21291b8288054482a001508048154404161920181a0d45046)))))) (.step 51 (.sum 12 2 0xc5e866) (.step 42 (.step 31 (.step 40 (.step 18 (.sum 17 16 0x3c1f3c12818107c2e060b1f0c1e8dc1c4064122907058410c0c622f15061e0a1e41e) (.sum 22 20 0x3c11b8cc060361178210543a0140f004a021120214420311012203e1d10c063c2e1130a042024cb1078ce4182a9058c8c123f103052404)) (.step 29 (.sum 19 20 0x21824640f82e130e84a34884230b87a0b10430288dc0510206245783a2280055030320214854248bc49061902805846) (.step 54 (.sum 14 4 0x310883a215206c) (.step 39 (.sum 13 5 0xc12607503109d45c) (.sum 17 17 0x183e48250d0501858946e0a203512060745c201a060e13a880824323a2f3418020d84050))))) (.step 52 (.step 39 (.sum 13 5 0xc12607503109d45c) (.sum 17 19 0x111b900d10060222f0e13840942448102309108207c14321211090802830141616090b03868148404)) (.step 51 (.step 44 (.step 39 (.sum 13 5 0xc12607503109d45c) (.step 54 (.sum 14 5 0x240c213885481b0858) (.step 41 (.sum 14 16 0xd08983e412940851b9438512340c214a404215245c419886941b0858) (.sum 16 14 0x143624120c260c2e0c28146e840c08520c321066086910581046141e)))) (.sum 15 14 0x2211203e688430b1237140ac80850c842a206040cc41a442c2046)) (.step 39 (.sum 13 5 0xc12607503109d45c) (.step 18 (.step 40 (.sum 15 17 0x2422207c4128a210c2e283491b9012140a309c901122f406020d24140823141e) (.step 54 (.step 29 (.sum 20 17 0x7a46eb706ce70606d45e3d0545584e7a046b744206c40b703a1ec303d42e94824044200141812c142ac0a) (.sum 14 4 0x310883a215206c)) (.step 44 (.sum 18 20 0x65088c83e3c12834141d0202c2c511b8144065123840c3213b24041f0c8505449178f060281b0a050281605046) (.step 29 (.sum 12 5 0xc1ac4883a86c850) (.sum 19 20 0x64844640f94025064141c810471082a162846e04881191212c1d1e40018819910107a190c854488bc781b0f02805058))))) (.step 51 (.sum 19 20 0x308dc301a4983330060308bc2015098270404a0889050118e2211083e14864110b04c12214220483009058720540404) (.sum 17 18 0x20943c083a21030582858646e0a241a0905800640c82020b0c840a8645e68330c1a418305046))))))) (.step 52 (.sum 15 15 0x91ba034506048bc81510231432285c70a0a10641a682470392061408) (.step 18 (.step 39 (.sum 13 5 0xc12607503109d45c) (.step 31 (.sum 19 20 0x508dd28181122f0c0542b09c70128e2240c046068802c0f832190642e0f8503409052101641e48834250503e0938404) (.sum 16 18 0x5422283e304a14080c2e841a446e34483024140a284e64040c321054445e706020691046))) (.step 21 (.step 51 (.sum 15 18 0x3e091c26209490512210c2e88dc5120c12402a88199010e19105480c10199034b046) (.step 51 (.sum 18 17 0x1046e32198d060391790054401181440210c8842e280a89c28180902420c9068841425049140c) (.sum 16 16 0x446e206980663060445e404644422432202a0c280c2630241414440c14088404))) (.sum 15 16 0xc8255052a012408485c30a2237402450551031219405488bdc181034c046))))))) (.step 44 (.step 39 (.sum 13 5 0xc12607503109d45c) (.step 51 (.sum 12 2 0xc5e866) (.step 54 (.step 38 (.sum 12 4 0x84c86cc44c1e) (.step 48 (.step 31 (.sum 21 22 0xfa8440a4121f41f1f41281a8287d43404e080350b8278507d04c5d20d25d1b8188803f41c06a104fd031f48084bc323f83005d060340b01a046) (.step 21 (.sum 19 21 0x942224824040f826130704a148281d0d0361704c28288dc0510070155a40c0909c39010521912060240d834160682307444) (.sum 21 22 0x96844054120f01f03c128448280f4340ca010550202d85c11c281e23700d100190552a40c08c270790103c86436060230360b41605a08c0f444))) (.step 52 (.sum 18 16 0x1704864081d1082c2e170a0c46e19081504e3901064323117be060601a0c06c14160c046) (.step 42 (.sum 14 5 0x240c213885481b0858) (.step 51 (.step 21 (.sum 15 20 0x2844d048a13104a282850d0617246e4055d030427240428644181033106940d841608231444) (.sum 20 21 0x5046e4206637060078581b8542d04a230462d444074402d4342843211c2e0f02a054262d4221e420334148440c134085a4041e402)) (.step 43 (.step 21 (.step 51 (.sum 15 20 0x284450988251414286830b9237202a2818e139202143248bdc181833106940d841608231444) (.sum 15 20 0x284450988251414286830b9237202ae8182139202143248bc4181833106940d841608231444)) (.step 18 (.step 31 (.sum 21 23 0x1150884b07c05c26228250850508a8682140206e17114130c08dc3a024084150190302a0ac8884e452020970c8c08bd470601803486c1603608c0641e) (.sum 15 19 0x1508881f304a68689020617441a88dcc091a06384ec80890ca22f706040d241608233444)) (.sum 15 16 0xc8255052a012408485c30a2237402450551031219405488bdc181034c046))) (.sum 18 16 0x330492408151083c2e330a0c46e60158f04e2901124323117a2060181a6406c1c160c046))))))) (.step 38 (.step 41 (.step 31 (.sum 18 19 0x19422140f9904a19051943425020a04c651b8f438091007c201d03078520a13b2404330c9545e8d110541e) (.step 52 (.sum 14 16 0x9088c1220f904a50d1408413146e50e0c0e214a40430c945e41a2444) (.step 18 (.sum 16 20 0xf422503e504a543454082442a04c746e34382024340c1852084ee4043c32745e38692046f444741e) (.step 51 (.step 42 (.sum 16 19 0x7422303e104a1434240834420c2c346e1438240c085284041c32105430661869106c20461444) (.step 21 (.sum 18 22 0xad0882c12340f9104a890511434210b82c28851ba343809103802a0f0811852890110c3240150845c7517a306c401191444) (.sum 16 23 0x946e506c48699066185828542852504a40465444543854344c32242e302a902454226414f412d40c7408a4046402))) (.step 51 (.sum 26 8 0x430e1a6187066861d17218704c861d1110c3824861d07a18741c) (.step 42 (.sum 16 20 0x1422104a1434240834420c2c346e14383024240c085284041c321054345e60661869106c20461444) (.step 21 (.sum 18 22 0xad0882c12340f9104a890511434210b82c28851ba343809103802a0f0811852890110c3240150845c7517a306c401191444) (.sum 17 16 0x32370c1a590cc645e1c2c0a150c08c34321a17080a858506024220a6d03068104402)))))))) (.step 52 (.sum 20 19 0xf46e0a0680d45e0f058168521e04c0f0461e444014402d43607c3207c2e07c204b41e14418114169740c0240823400) (.step 51 (.sum 16 14 0x143624120c260c2e0c28146e840c08520c321066086910581046141e) (.step 48 (.sum 16 14 0x143624120c260c2e0c28146e840c08520c321060086910581046141e) (.step 29 (.step 31 (.sum 18 21 0x543651088c83e501294434130202c2e27059e04c511b81440140e91c00690302852790107c3249178cc18c9113c41e) (.step 18 (.sum 15 19 0x1508881f304a68689020617441a88dcc091a06384ec80890ca22f706040d241608233444) (.step 51 (.sum 26 8 0x430e1a6187066861d17218704c861d1110c3824861d07a18741c) (.sum 14 14 0x50d8c26510946e90308529010c32517a0606198869411941e)))) (.step 18 (.sum 18 19 0x14422501280c14510d09c08150b9404c511b8144028090a03a1f001540c51010a432491782c18a1111441e) (.step 51 (.sum 26 8 0x430e1a6187066861d17218704c861d1110c3824861d07a18741c) (.sum 14 14 0x50d8c26510946e90308529010c32517a0606198869411941e)))))))) (.sum 19 21 0x144222809425050a21a0640805820150b816141404c28834791b81a200f420ba818a10107a190545c308bc501b0502c0a046))))) (.step 48 (.step 53 (.step 38 (.step 52 (.step 29 (.sum 20 21 0x5a46ea60684e060100584a04c1d04a3d046674444d442064406a03a1d434084302d42e1d422624204a41e34c1822c164fc08bec00) (.sum 15 21 0x246ea0d501a103018584098812a2221c42507490d0a190c2e4844508120f1418282c90292027400)) (.step 31 (.sum 18 22 0x451b830693c180305844131104a89110344205100b83e450d08c32070b11422a1078941c190603416030480c0ea1010b400) (.step 30 (.sum 18 21 0x254223e0f8604a190d09c083d1080c16110b1404c491b8ec00140f344042f0c92060241a40c180c160c04669111441e) (.step 41 (.step 42 (.step 54 (.sum 12 4 0x84c86cc44c1e) (.sum 16 19 0x346e106c1869306010540852104a204614443442303e143814341c320c2c7422240c24088404)) (.step 18 (.sum 16 19 0x246e606a10691462206018582854c04c204ae444243414320c2e20242422c41e140a24044400) (.step 21 (.sum 18 17 0xc412210513442070b1046e05100602469000a02a090826404210c8385438181606a1a1610046) (.sum 15 15 0xb049a0a3402285c91b9012540030545028a19285440c041a442c2046)))) (.sum 15 17 0x1436284420f92210c2c28dd1000429103c880850c8830086980d44160823141e))))) (.step 42 (.step 29 (.step 31 (.sum 21 22 0x17c844e903e5f0252f90d16e88422c10176171ed0581a860be04c6e23702d101ec07508400116073f9010e50a8c60604e20c09a1603c08d1441e) (.step 43 (.step 54 (.sum 18 18 0x6d088d83e0d050640875108242c511b81440140e894005d0302056c10106c32241512060581b14046) (.sum 20 21 0x6446e1606c5a0600a056170541604c1604a4e04665442054403883e0303a164342bc320a42c874220f4147340c1e408f04042d400)) (.step 52 (.sum 15 17 0x1422107c910860b146e2074f00082b1c0a480830c8830106890d4306082c1046) (.sum 16 16 0x4422203e4c42142c2c6e0c1c5c001856240a9404243228601869906a20582846)))) (.step 54 (.sum 14 4 0x310883a215206c) (.sum 18 19 0x1446e281b100600a150a04c28128a0463310824400a0e8a434290c8a422290806414590304408a1010a400))) (.step 31 (.sum 22 22 0x2f108804c121780f8bc04a2f10d016c100490b81b4282f01323441a3811b80d4403f100012420049029784041c10c84e854319178274180aa16024046) (.step 52 (.sum 16 16 0x14221c12083e142e1c28941a246e54000c20140a14322854245e306808582046) (.step 43 (.step 18 (.sum 20 19 0x374220f83e1804a1843405c2e8741a2346e1802420400090560d40a304040d432148542345e11869098580b04618444) (.step 21 (.sum 18 17 0xc412210513442070b1046e05100602469000a02a090826404210c8385438181606a1a1610046) (.sum 15 15 0xb049a0a3402285c91b9012540030545028a19285440c041a442c2046))) (.sum 16 16 0x4422203e4c42142c2c6e0c1c5c001856240a9404243228601869906a20582846)))))) (.sum 16 16 0x2c22284a1c142c342c42546e0c402c002c20140aa4042c324060686a28462c44)) (.step 51 (.sum 12 2 0xc5e866) (.step 52 (.step 39 (.sum 13 5 0xc12607503109d45c) (.sum 17 19 0x111b900d10060222f0e13840942046122209108486824321211090802830141616090b03868148404)) (.step 42 (.step 51 (.step 31 (.sum 17 21 0x846e2034a019940c01858042a14128608c54442a210c0f8a86844320a160b098a844641e56090d03828154404) (.sum 15 14 0x2211203e688430b1237140ac80850c842a206040cc41a442c2046)) (.step 39 (.sum 13 5 0xc12607503109d45c) (.step 29 (.step 18 (.sum 22 20 0x2010888004a0dd050804349991092242e1450c24446e07510295024b980e8eb40a3e61386885482917b680600810603985871011880444) (.step 51 (.sum 18 18 0x6d108542e110580c30491b8144046091303a05080d40a40139040424151045e8818230661d0612046) (.sum 15 14 0x1a210c2c48dc8090a0564042864215122f206080cc41a442c2046))) (.step 54 (.sum 14 4 0x310883a215206c) (.step 38 (.step 18 (.sum 18 19 0x14422501280c14510d09c08150b9404c511b8144028090a03a1f001540c51010a432491782c18a1111441e) (.step 51 (.sum 26 8 0x430e1a6187066861d17218704c861d1110c3824861d07a18741c) (.sum 15 14 0x1a210c2c48dc8090a0564042864215122f206080cc41a442c2046))) (.step 30 (.sum 19 21 0x1e4223c09419050f21a09408198840b0b0f0261e46e048806e0e8a2000542022818500f2320219432140a869178f03602858) (.sum 19 21 0x1e4223c09419050f21a09408198840b0b0f0261e46e048801e0e8a2000542022818500f2320219432140a869178f03602858))))))) (.step 18 (.sum 22 21 0xce46e318180b645e0be1606b8542481283c0462491100c4402490d0674320790b808c28158090924220450820441a09105008c1210d02924404) (.step 21 (.sum 17 20 0xa1153048784c104a320a050d148840c2e6237140918055640432190c15188bd0060303488161608c1444) (.sum 15 15 0xb049a0a3402285c91b9012182a281450c942a245ea0c041a442c2046))))))))) (.step 38 (.step 31 (.step 54 (.sum 12 4 0x84c86cc44c1e) (.step 37 (.step 40 (.step 18 (.sum 17 16 0x3c1f3c12818107c2e060b1f0c1e8dc1c4064122907058410c0c622f15061e0a1e41e) (.sum 20 20 0x464121e03e3c04a12c080542e12c16054304604c3c46e03440324482302420c003f40c644043645e1bc180a050464448c41e)) (.step 29 (.sum 12 5 0xc1ac4883a86c850) (.step 48 (.step 50 (.sum 18 18 0x33048603e601285c2e330a1846e09102c4487c0e9240021081a40c69010a43250180c064201b14050) (.sum 19 17 0x583e5e0946505022172f46e0c880e5120901d1d40049840d5032720205432460c03819050280141e)) (.step 39 (.sum 13 5 0xc12607503109d45c) (.sum 17 17 0x183e48250d0501858946e0a203512060745c201a060e13a880824323a2f3418020d84050))))) (.step 39 (.sum 13 5 0xc12607503109d45c) (.step 41 (.sum 18 19 0x19422140f9904a19051943425020a04c651b8f438091007c201d03078520a13b2404330c9545e8d110541e) (.step 29 (.sum 18 21 0x543651088c83e501294434130202c2e27059e04c511b81440140e91c00690302852790107c3249178cc18c9113c41e) (.sum 20 21 0x144363c4221e03e3c04a3c4340dc080542e17c165004c3c46e034400a03a39c005340c0a052644041e4323645e20c188c444a041e)))))) (.step 29 (.sum 20 19 0x3c436464222303e12c080542e12c165004c3c46e034400a03a20c003f40c64404194323645e1bc183c0468c4448c41e) (.step 52 (.step 37 (.sum 16 21 0x546e5068545e904c404a44481046a444483e203a14360c32142e9422a41e2c182c16540c4c0864045c00) (.sum 16 20 0x7422183e404a44344408142e2416704c446e203a54000c20440c44042432445e50682418b444741e)) (.sum 14 17 0x1436908903e3020c16813146e300140c9010c3251788693061046d11341e)))) (.step 31 (.step 37 (.step 29 (.sum 18 16 0xa50d8742ea4133741aa51b8544011070e03a59001bc20b90336404370c9f45e3d0629046) (.step 48 (.sum 17 20 0x921b53048b84c204a0a0a130b88851204c920d511b828802448481d45002a81964044a194818048312046) (.sum 17 20 0xa2374418248bd204c102509122408c1440481d490d928644c2e22141709a483424180a0a5304aa8196404))) (.sum 17 18 0x886c74221c1f1c128e868b04c920d2d1b82880541c1a0009081881964042e192517868304046)) (.sum 17 16 0x5a1b1d088707cb04c920d2d1b82880541c1a0009081881964042e19251786830b046))))
  ⟨⟨⟨⟨⟨e5,⟨M,n⟩⟩,⟨⟨Q,P⟩,⟨h,g0⟩⟩⟩,⟨⟨e8,⟨a3,E⟩⟩,⟨⟨K,a6⟩,⟨q,b6⟩⟩⟩⟩,⟨⟨⟨e0,⟨y,f⟩⟩,⟨⟨D,d5⟩,⟨G,b3⟩⟩⟩,⟨⟨e6,⟨a8,a4⟩⟩,⟨⟨a7,p⟩,⟨L,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨c0,⟨e4,h5⟩⟩,⟨⟨F,c8⟩,⟨U,x⟩⟩⟩,⟨⟨u,⟨d3,J⟩⟩,⟨⟨b4,j3⟩,⟨s1,h4⟩⟩⟩⟩,⟨⟨⟨p9,⟨g7,s8⟩⟩,⟨⟨plusaug14,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨plusaug49,⟨plusaug93,plusboost63⟩⟩,⟨⟨plusde,plusintz⟩,⟨plusred,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤2*k-1*l-1*s+1*(a%2)+7*i-1*b-1*R+2*H+2*w:=by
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
 refine tree65ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nk;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey je nd ne op we;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end

section
set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf w))))) (.branch 22 (.branch 18 (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m))) (.branch 20 (.branch 19 (.leaf π₀) (.leaf xr)) (.branch 21 (.leaf yr) (.leaf uu)))) (.branch 26 (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))) (.branch 28 (.branch 27 (.leaf rD) (.leaf rE)) (.branch 29 (.leaf rF) (.leaf rG))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_104)) (.branch 5 (.branch 4 row68_167 row68_7) (.branch 6 row68_9 row68_306))) (.branch 11 (.branch 9 (.branch 8 row68_8 row68_4) (.branch 10 row68_18 row68_5)) (.branch 13 (.branch 12 row68_115 row68_109) (.branch 14 row68_105 row68_2)))) (.branch 22 (.branch 18 (.branch 16 row68_3 (.branch 17 row68_33 row68_65)) (.branch 20 (.branch 19 row68_0 row68_35) (.branch 21 row68_1 row68_281))) (.branch 26 (.branch 24 (.branch 23 row68_342 row68_520) (.branch 25 row68_116 row68_190)) (.branch 28 (.branch 27 row68_224 row68_191) (.branch 29 row68_521 row68_129))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 row68_130 (.branch 32 row68_151 row68_307)) (.branch 35 (.branch 34 row68_226 row68_60) (.branch 36 row68_447 row68_448))) (.branch 41 (.branch 39 (.branch 38 row68_283 row68_124) (.branch 40 row68_524 row68_192)) (.branch 43 (.branch 42 row68_308 row68_610) (.branch 44 row68_142 row68_117)))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 row68_615 row68_452) (.branch 48 row68_301 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.neg (.num 2)))) (.le (.num 0) (.sub (.var 0) (.num 0))))))) (.branch 51 (.branch 50 row68_807 row68_267) (.branch 52 row68_12 row68_68))) (.branch 57 (.branch 55 (.branch 54 row68_78 row68_495) (.branch 56 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.neg (.num 2)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.num 0))))))) (.branch 59 (.branch 58 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 12)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.add (.add (.var 0) (.var 10)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)))) (.le (.num 0) (.sub (.sub (.sub (.add (.add (.var 0) (.var 10)) (.var 5)) (.mulL 2 (.var 4))) (.var 6)) (.num 2)))))) (.branch 60 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.num 4) (.sub (.add (.var 10) (.var 2)) (.var 15)))) (.le (.num 0) (.sub (.sub (.add (.var 10) (.var 2)) (.var 15)) (.num 6)))))) (.leaf (.lt (.add (.add (.add (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 9 (.var 7))) (.mulL 1 (.var 11))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 42 (.step 26 (.step 23 (.step 58 (.step 44 (.sum 17 15 0x1d1e080e82058382a1d130e884e0341619080b84854341eda0d53058e8102404) (.sum 15 12 0x28f0a16082a144c288480d0619141e18355050a047400)) (.sum 14 13 0xc7841d08543130c4240d1c1e3068c165048c0e3023c00)) (.step 58 (.sum 17 15 0x151e080e850542a261510940680c3218170d0a8283d341a360b11040a8106404) (.sum 14 13 0xc7841d08543130c4240d1c1e3068c165048c0e3023c00))) (.step 26 (.step 23 (.step 58 (.step 44 (.step 53 (.sum 17 15 0x1d1e080e8e06a102c1c150e89874421619080b84854341eda0d53058e8102404) (.step 32 (.step 50 (.step 28 (.sum 16 12 0x206a8064285808382034102e142a2424241a5412240c7404) (.sum 19 16 0x468f0101d2603214058058940f11010200143a140701f098a2110d41e68824050325a0207402)) (.step 50 (.step 28 (.sum 15 15 0x91e1035206410b081512262442107180d1817342ac8499068a093404) (.sum 21 18 0x3648f0454669b83207d1281488832038f101a0130c8138607402e3a215789090c88450941a52a093a9020e880814402)) (.step 54 (.step 28 (.sum 15 16 0x18f021d3036186a30b021506260c421070a0d0c171c2a5848d0696091c0c) (.sum 20 16 0x704780b074e606c3f0643e0580844a0b4440704003c3a1f8380303417c26034242c41ea441216402)) (.step 28 (.step 43 (.step 56 (.sum 16 15 0x447840708054844c4442283880341c32602e642a8424dc1a4414640a6404) (.sum 15 13 0x247840e181b10352056488420e301a2c32c8491079e0d1416)) (.sum 15 16 0x38f081b042b18543898710841c3034405c90a9a121c1e883430486052404)) (.sum 17 21 0xbc7810362819170a8bc4c0a222f1088080243a281c0c0d05860482e26150d091183d0c1a0a090302898082402))))) (.step 28 (.step 50 (.sum 16 12 0x206a8064285808382034102e142a2424241a5412240c7404) (.step 50 (.sum 15 15 0x91e1035206410b081512262442107180d1817342ac8499068a093404) (.sum 18 21 0x16c785019008585a1516c4c091116c4250100a43e180e05034150c0882e230a854244307a041a0d0481c0c1d0104402))) (.step 50 (.sum 19 16 0x468f0101d2603214058058940f11010200143e120701f098a2110d41e68824050325a0207402) (.step 50 (.sum 21 18 0x3648f0454669b83207d1281488832038f101a0130c8138607402e3a215789090c88450941a52a093a9020e880814402) (.sum 18 21 0x16c785019008585a1516c4c091116c4220100443e180e05034150c0882e230a854244307a041a0d0481c0c1d0104402)))))) (.sum 13 15 0x31e10b0854626310a06882e615509183d41aa0a3032811400)) (.sum 16 14 0x1c78407418541c4c1c4230340c3234245c1e0c1a44120c0e1c08bc00)) (.step 58 (.step 53 (.sum 17 15 0x151e080e8a06a282a15130a8840c3218170d0a8283d341a360b11040a8106404) (.step 44 (.sum 17 16 0x2a3c041d060d40858282a15130a884d03416190e0b87854d424220f43068a8107404) (.sum 14 16 0x51e0858415144c510a03430c882e30aa424507ac1a505140c9021400))) (.sum 16 14 0x1c78407418541c4c1c4230340c3234245c1e0c1a44120c0e1c08bc00))) (.step 23 (.sum 13 13 0xc78c2a713188503441730aa844c1ee0d3059819408) (.sum 14 14 0x51e3054d13144280d0c3220b8c2a908941ed068c165032408)))) (.step 50 (.step 57 (.step 26 (.sum 13 12 0x63c21ca0c885462740d3850c1a60b3041811404) (.step 26 (.step 44 (.sum 15 14 0xa3c107280c8216082a144e406830c9a14242438345058a044404) (.sum 15 13 0x347820e4616182a344ec06870cba146424483c706a20a3408)) (.step 44 (.sum 14 13 0xc7821cb06421608543139034b0a14223048c0e3023404) (.step 23 (.sum 15 14 0xe3c107230b06150e273034305c70b0a143422183cd06a20a1c08) (.step 32 (.step 41 (.step 43 (.step 47 (.sum 17 15 0x91e040e47864502f2016100ac20541227100d0505c2c2c22116905048112400) (.step 47 (.sum 17 15 0x91e040e4a05e402c08150489c403414170b0b08845041412080b03098108400) (.step 47 (.sum 18 17 0xa478281c9f864a8178205409138844210100243a500d0a82e2b0b14422b90506410490206400) (.step 59 (.sum 13 12 0x63c41d90e505e42c215189dc28a0d3041811404) (.step 59 (.sum 16 15 0x247840762072e05e585810564052244230401c3a4428e41a640ce4088404) (.sum 16 15 0x2c78087628729064105e2c4210400c3a5834ac286422141a1c104c08a404)))))) (.sum 16 15 0x2c7818726064185608540c4e244210400c3a50349c285422141e4c086404)) (.sum 15 11 0x91e042c40524884410061d4034c8509078a084408)) (.step 47 (.sum 20 19 0x7e4782c072d18642a05e0744a02446014441c4420e0400743eb60340a82e0ac2cd4428c44223841e7e408b240402402) (.step 47 (.sum 17 15 0x91e040e4a05e402c08150489c403414170b0b08845041412080b03098108400) (.step 47 (.sum 17 18 0x1c8f09072f43278178488c144472211c100787c70343c171f0b0784ce422f20a3902108082402) (.step 41 (.step 27 (.sum 19 18 0x1da3c1c072b00c87c178382c01c4a0788899108182001c3e4006c9c0d34a140a4223e834ed023ba0207402) (.step 49 (.step 59 (.sum 13 12 0x63c41d90e505e42c215189dc28a0d3041811404) (.step 59 (.sum 15 13 0x147820ec41c8831405e30b0510861d103468511069a044404) (.sum 16 15 0x2c780876287290641062105e2c420c3a5834ac286422141a1c104c08a404))) (.sum 15 10 0x832106210bd014861e0836283830492060c04))) (.step 27 (.sum 19 18 0x1da3c1c072b00c87c178382c01c4a0788899108182001c3e4006c9c0d34a140a4223e834ed023ba0207402) (.sum 18 18 0x3d1e0a072a0190405e281482448291081040030f82036640d2d42803098241a19040f408c10108402))))))))))) (.step 26 (.sum 14 12 0x31e10722150c4e40d1c1e3068c165048c0e3023c00) (.step 26 (.sum 15 13 0x147840e44150a27203418649091a0f141a182c9048a046400) (.step 32 (.sum 17 14 0x58f08072042a0313848841040061d140d0a844ac1e42090703898116c00) (.step 27 (.sum 18 14 0x2b1e150720e1503c4e051180c441d10870361c0d19c1e67048ac080500b9c00) (.sum 19 18 0x5a3c1e072020a8051380a230a44204080050f80c1b1203401860210892a0f224120881c0d030720452400)))))) (.step 50 (.step 53 (.sum 13 11 0x31e20d486442a313a850c1a60b3039810c00) (.step 26 (.sum 12 2 0x86a834) (.step 26 (.sum 14 11 0x14784191054513a03430ca428909141a3059408) (.step 32 (.step 44 (.step 54 (.sum 13 7 0x61b10d485841a30a1845412) (.step 55 (.sum 15 12 0x18f061bb233085810a8313881a3c28284450706080c08) (.sum 17 14 0x58f0806eb4362a19010a80c4e122104100187450342a1121048381c4c08))) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.step 58 (.sum 15 11 0x51e083a18582884410061d20346850908a20a3408) (.step 56 (.step 54 (.sum 13 5 0x870c3630a1838c14) (.sum 17 13 0x8478403b181d300d8e064242c21108a0802c3a401a410a068212408)) (.sum 19 13 0x84780c0ec481c0d03209858108841c1001e1d0a0340884405040b20448400))) (.step 54 (.sum 16 12 0x2c780876186c28642c4210400c3a5834842864221c0e4c08) (.step 55 (.sum 16 13 0x2c780876186e646610642c4210400c3a58349c2864221c104c08) (.sum 17 13 0x24783037481b100c8085812210410018744034221115048281c4408)))))) (.step 23 (.step 28 (.sum 20 18 0x8c4783ec66620640a44a044441e0400f43e0f038960342582e25c2c05426b44224b41a3641200c0e5040808402) (.sum 20 16 0x8c4783ec66620640a44a044440f038960342582e25c2c05426b44224b41a3641200c0e5040808402)) (.step 54 (.step 44 (.sum 13 7 0x61b10d485841a30a1845412) (.step 49 (.step 47 (.sum 19 19 0xb51e0603624064200bc04160162500c441488414100161f410340805c110b1da144642216824b5020620301402) (.step 47 (.sum 18 18 0x491e0e064781798058051281446111082040050f9a0341e0b87c2c7108a24141504124081f0129c00) (.step 47 (.sum 20 18 0x984786e064180629a05e0244a244467c442260401343e0c43ab60342682e26c2c9842811426dc422c840873c06) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 14 14 0x51e10764191062c1798585108c3a40d2428d06b408d013400) (.sum 16 12 0x2c780876186c286410622c420c3a5834842864221c0e4c08)))))) (.step 47 (.sum 19 19 0xb51e0603624064200bc04160162500c441488414100161f410340805c110b1da144642216824b5020620301402) (.step 47 (.sum 18 18 0x491e0e064781798058051281446111082040050f9a0341e0b87c2c7108a24141504124081f0129c00) (.step 47 (.step 43 (.sum 15 15 0x111e1032605e40ac911a2212040287c80d0c171c2c284d108a2044c06) (.step 27 (.sum 21 17 0xdc4780d0361a0190060c41585803225035111108840c0400321f0070f0ec06c900348c214099089ac8101a402) (.sum 19 19 0xa91e0983207062390bc441580a250144638884081000a1f03c3c1306d280d04c1709c2c808500b050e20402c00))) (.step 27 (.sum 21 17 0xdc4780d0361a0190060c41585803225035111108840c0400321f0070f0ec06c900348c214099089ac8101a402) (.step 41 (.sum 15 10 0x836106220bd014861e083628383068a09240c) (.sum 18 18 0x3d1e0a06c28190205e281482448291081040030f82036640d2342803098241219038f408190108402)))))))) (.step 41 (.step 49 (.step 48 (.step 28 (.sum 19 15 0x8d1e2323311064320c00b1281e22140401487c280e03e131442220824090382a0507402) (.sum 19 13 0x234788c8cc44190c83002c4a07888280e03e131442220824090382a0507402)) (.step 55 (.step 44 (.sum 14 6 0x41bb466218085850a141c) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 15 11 0x51e083b106e20c46160a210c3a2068d0a220a3408) (.sum 16 13 0x2c780876186e6466106410622c420c3a58349c2864221c104c08)))) (.sum 17 13 0x24783037481b100c8106204300910818744034221119048281c4408))) (.step 55 (.step 47 (.sum 20 20 0x834782706e9f46641064020622e05e07c4a01c441a4420f04007c3e0143cbb0340b82e0bc2cce428ca4227f40822c0603402) (.step 47 (.sum 25 20 0x53223c19701ba24c0c53be85e05f225003711812b8885f204017ca1f224d0f08e006859a43208ee180acc0b8566858a624220ed6085fa102856680812b402) (.step 47 (.sum 15 8 0x40dd119902f082e1858907220a1c06) (.sum 13 7 0x21bb8cc85e6143071834c04)))) (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 17 16 0x1a3c041d920dda06c60320d10820800c3e301a030c8184c4422060c25048281c3408) (.step 27 (.sum 19 15 0x471e0343b1d06ea50d88a190103101c4423884050f0781b0b834068447b0486e0403402) (.sum 19 16 0x148f0081d890377586c300c56014852210c43c1c06c580d01c1703c2c248241903932051fc04)))))) (.step 44 (.sum 18 15 0x124786b198f8641c162005205128444208100143e780d224280308134121f0392408) (.step 58 (.sum 21 16 0x81a3c1c01d39e8cc450640082c5301482589407c441c0200710fa280691442804e13039042068100f402) (.step 55 (.step 47 (.sum 15 13 0x247840e881b9032205e80a4910a01a082e185990a12041c06) (.step 47 (.sum 17 15 0x91e040e8406e54362817900b040521221100d0505c2c2c820a0904048102c04) (.step 47 (.sum 15 8 0x40dd119902f082e1858907220a1c06) (.sum 13 7 0x21bb8cc85e6143071834c04)))) (.sum 18 15 0xa4783c1ba806c58190a05205110a442141002c3e140d02c2641048240e290202402))))))))))) (.step 57 (.step 48 (.step 26 (.sum 14 11 0x14782181054513a03490a141e7069c165039408) (.step 26 (.step 43 (.step 55 (.sum 14 13 0x147841bb466415144e80d0c32d0a24245068c165051408) (.step 53 (.sum 14 11 0x147881a8860415144e90a141e7069c165039408) (.sum 15 14 0xa3c206e80d4818102b1054289d80d0e196424683cd068e0b1408))) (.step 23 (.sum 14 14 0x51e0856415144e80d082e30aa428909141e5068c125020c04) (.sum 14 16 0x51e24664181056415144e80d082e30aa428909141e90694125021404))) (.sum 14 11 0xc7871990642180854313903490a0c1e3038c08))) (.step 53 (.sum 13 9 0xc7843941a90c085462770a1820c08) (.step 32 (.step 26 (.sum 12 2 0x86a834) (.step 26 (.step 44 (.sum 14 12 0x51e10728180858415144e4100c3a80d34289093408) (.sum 15 12 0x28f041c8c2c1054289c410061d20346850909220a3408)) (.step 58 (.sum 15 12 0x38f021d183210603884410061d3034985050786083c08) (.sum 15 12 0x58f021d28322c42208030ea81a7c28683c3048e074c08)))) (.step 26 (.sum 12 2 0x86a834) (.step 26 (.sum 19 19 0x1c31e1983214860470a88f1382e2504c4466080670fb301a0a4308e851990900e105441e3c8348104b860409402) (.step 23 (.sum 15 13 0x1c7820d501904301854389d00d0c171c2c28507079a0d1c08) (.step 44 (.step 58 (.sum 20 16 0x4647820074894666e064038580544a0a0400543e6e034034326e4281741e00c1a02c180940e46408) (.sum 13 11 0x31e10e906442c310a069c28a0f704981cc08)) (.step 47 (.sum 20 17 0x68478e00643605e0a0580444a30442180400c43ec80340d82e0dc2cc2428084260a4206641e6840828c06) (.step 47 (.sum 17 15 0x91e040e4a05e402c08150489c403414170b0b08845041412080b03098108400) (.step 47 (.step 27 (.sum 16 19 0xf4788064805e0c4a14460c44844210400c3e6036d034202e242cd428841e1414f40864061402) (.sum 20 17 0x984787c0649a05e0244a244467c442260401343e0c036b60342982e29c2c8c428114265641e9840858c06)) (.step 45 (.step 46 (.sum 17 19 0x391e328cc505e2c2e1e168f0b0d4500a2508100287c143cb01a590a1683c4c1a060c1504148105404) (.step 54 (.sum 20 20 0x3147817072b906c380640705e0705c1505a070580e45003c4a0244604c441c0400e43e0e43c174280ac260741a0740c09402) (.step 55 (.sum 13 7 0x21bb8cc85e6143071834c04) (.step 58 (.sum 18 17 0xe478481d1106e98190405e10160144a241004c3e740d0c4280f098442039078441a390204404) (.sum 20 18 0x180742c06c460641e05e1b85c4085a1d0582545004444500402843e2e43c284260c41e1e418b840a1e40408402))))) (.step 54 (.step 27 (.sum 18 18 0x3d1e08072801b08064041780c4a051180c44211081040030f86036340d1d42805068f408050101402) (.sum 18 18 0x3d1e0a072a01b0a064101782448291081040030f82036640d2d42803098241a19040f408210108402)) (.step 27 (.sum 17 15 0x411e140d8346810320c16810b014448221070e9406cc034e2142107ac8102402) (.step 46 (.step 59 (.sum 12 2 0x87686a) (.step 59 (.sum 15 12 0x38f021d8c36085c10b4710861d2834885070786073c08) (.sum 16 13 0x2c7808761c662064105c14502c420c3a583484282c1e1c0e4c08))) (.step 55 (.sum 13 7 0x21bb8cc85e6143071834c04) (.sum 18 15 0x2478181ba606c1d1a0405e1c1700858091083c3c100d8403425048140e31028c404)))))))))))))))) (.step 26 (.sum 14 12 0x31e10722150c4e40d1c1e3068c165048c0e3023c00) (.step 26 (.sum 15 13 0x147840e44150a27203418649091a0f141a182c9048a046400) (.step 32 (.sum 17 14 0x58f08072042a0313848841040061d140d0a844ac1e42090703898116c00) (.sum 18 15 0xe478541c8e0640911814443910870400f0f870340f099e41e79048e4080900b4400))))))))
  ⟨⟨⟨⟨⟨e5,⟨c3,M⟩⟩,⟨⟨b1,n⟩,⟨Q,j0⟩⟩⟩,⟨⟨⟨P,h⟩,⟨g0,k2⟩⟩,⟨⟨e8,a3⟩,⟨E,K⟩⟩⟩⟩,⟨⟨⟨a6,⟨q,b6⟩⟩,⟨⟨y,f⟩,⟨D,v9⟩⟩⟩,⟨⟨⟨b9,d8⟩,⟨G,b3⟩⟩,⟨⟨rowX63,e6⟩,⟨t,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨a4,⟨a7,C⟩⟩,⟨⟨S,c8⟩,⟨W,w0⟩⟩⟩,⟨⟨⟨j,c4⟩,⟨h6,U⟩⟩,⟨⟨q1,t3⟩,⟨c2,b8⟩⟩⟩⟩,⟨⟨⟨⟨u3,p9⟩,⟨plusadv12,plusaug103⟩⟩,⟨⟨plusaug110,plusaug2⟩,⟨plusaug26,plusaug49⟩⟩⟩,⟨⟨⟨plusaug98,plusintI⟩,⟨pluspar13,pluspar14⟩⟩,⟨⟨pluspar15,pluspar20⟩,⟨pluspar52,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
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
end
