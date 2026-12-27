import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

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
