import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionEa64
set_option linter.all false
set_option Elab.async false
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
end ProofsCompanionEa64

section ProofsCompanionEa65
set_option linter.all false
set_option Elab.async false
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
end ProofsCompanionEa65

section ProofsCompanionEightQ64
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf g) (.branch 15 (.leaf e) (.leaf m))) (.branch 17 (.leaf π₀) (.branch 18 (.leaf xr) (.leaf yr)))) (.branch 22 (.branch 20 (.leaf uu) (.branch 21 (.leaf zz) (.leaf fee))) (.branch 24 (.branch 23 (.leaf creditW) (.leaf restG)) (.branch 25 (.leaf restX) (.leaf restE))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_27 row68_133) (.branch 3 row68_140 row68_7)) (.branch 6 (.branch 5 row68_9 row68_230) (.branch 7 row68_8 row68_18))) (.branch 12 (.branch 10 (.branch 9 row68_65 row68_157) (.branch 11 row68_141 row68_2)) (.branch 14 (.branch 13 row68_3 row68_33) (.branch 15 row68_166 row68_0)))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 row68_35 row68_1) (.branch 19 row68_158 row68_646)) (.branch 22 (.branch 21 row68_195 row68_239) (.branch 23 row68_403 row68_311))) (.branch 28 (.branch 26 (.branch 25 row68_143 row68_132) (.branch 27 row68_212 row68_240)) (.branch 30 (.branch 29 row68_349 row68_350) (.branch 31 row68_60 row68_86))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 row68_312 row68_458) (.branch 35 row68_263 row68_45)) (.branch 38 (.branch 37 row68_268 row68_502) (.branch 39 row68_721 row68_61))) (.branch 44 (.branch 42 (.branch 41 row68_330 row68_498) (.branch 43 row68_12 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 23) (.sub (.var 13) (.var 9))) (.neg (.num 8)))) (.le (.num 0) (.sub (.sub (.sub (.var 13) (.var 9)) (.var 23)) (.num 0))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 23) (.sub (.var 13) (.var 9))) (.num 0))) (.le (.num 0) (.sub (.sub (.sub (.var 13) (.var 9)) (.var 23)) (.num 8))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.add (.sub (.sub (.add (.add (.var 17) (.var 18)) (.var 13)) (.var 9)) (.var 25)) (.mulL (-2) (.sub (.var 13) (.var 9)))))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.add (.var 17) (.var 18)) (.var 13)) (.var 9)) (.var 25)) (.mulL (-2) (.sub (.var 13) (.var 9)))) (.num 0)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.var 20))) (.le (.num 0) (.sub (.var 20) (.num 8))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 17))))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 17))) (.num 0))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 20))))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.var 20))) (.num 0))))) row68_368) (.branch 51 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.sub (.var 13) (.var 9)))))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 24)) (.mulL (-2) (.sub (.var 13) (.var 9)))) (.num 8))))) row68_486)) (.branch 54 (.branch 53 row68_234 row68_425) (.branch 55 row68_119 row68_21))) (.branch 60 (.branch 58 (.branch 57 row68_38 (.leaf (.alt (.le (.num 0) (.add (.add (.mulL 4 (.var 21)) (.var 24)) (.var 18))) (.le (.num 0) (.add (.add (.sub (.mulL 4 (.var 21)) (.var 20)) (.var 18)) (.var 23)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.mulL 4 (.var 21)) (.var 25))) (.le (.num 0) (.add (.add (.sub (.mulL 4 (.var 21)) (.var 19)) (.var 18)) (.var 23))))) (.leaf (.le (.num 0) (.add (.add (.sub (.var 22) (.var 13)) (.var 9)) (.var 23)))))) (.branch 62 (.branch 61 row68_6 row68_329) (.branch 63 row68_348 (.branch 64 row68_814 (.leaf (.lt (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 4))) (.mulL 6 (.var 7))) (.mulL 2 (.var 9))) (.mulL 1 (.var 10))) (.mulL 1 (.var 22))) (.mulL 4 (.var 21))) (.num 0))))))))))
  (.step 45 (.step 49 (.step 34 (.step 43 (.step 62 (.step 35 (.sum 14 5 0x20463049418304207c) (.step 57 (.step 63 (.sum 17 20 0x607070685849e41c482303061490054362a08030f02800a4520e2a5015bc8d0a46a5039291d940fccc14) (.step 21 (.sum 18 22 0xcc0a8c40e750303430110f89418892001c36a10ea34101816990621919a2468891aa2072891d8a4783c1f2807e730823414) (.step 21 (.sum 13 6 0x2054c34a1d418a0fcc20) (.sum 16 21 0x7044802a14221c30441c141824801434543a4c10305a106234662468246a20722476507e342064064c14)))) (.sum 18 18 0x30381c1a0b091e41c241180c18292005436150400c3c05000a452071514056a11a0a072291d8cc14))) (.sum 12 4 0xc1c856c6887c)) (.step 57 (.step 48 (.step 21 (.step 62 (.sum 15 20 0xa0549030618241e2830920061b243a98208158830106268d481c923b347860f870812034c14) (.step 23 (.sum 17 20 0x4417580aa0808ac0c261803068383024808205210d2487490609031091a168d42072123b2f1e200f8a420) (.sum 17 20 0x4417580aa0808ac0c261803068383024808205030da487490600831091a168d42072123b2f1e200f8a420))) (.step 21 (.sum 16 16 0x248024762072246a406220561434602a0c242420a41e241c241a341844142c10) (.sum 16 17 0x248024762072246a5062205680441c34902a14223c20441ec41c341a441834143410))) (.step 40 (.sum 19 20 0x1486419038720d5041e0d848090f83e091441828900b90282a1b06402680a0a1148a02b14060140c4501c8a23b0c414) (.step 40 (.sum 21 23 0x9d0c80881c3441aa120f0770900c8381bc12282400550d8088780840028028281148a00ac0205a28030090188048cc500722823b2411e1388103d414) (.sum 21 23 0xb50c81a81c17c0c3d60d7f90780584807c1247e0c1e12005a86c0d43c0d200168141e08a4780560f02d1e01803c8cc780723c23b1d71e16881046420)))) (.step 35 (.step 23 (.step 21 (.sum 17 19 0x100b9405504041e060f069083c0c240e09130604901040a1a1a0914880ac80621039091d8d8f04420) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 16 17 0x8044802a441a841ec0462c12b418248014346c102452405640622072247634204414))) (.step 21 (.sum 19 17 0x402e1805471030e20d0841ec008c0704a6a0c024800286c07040122904056040e4091d8820405420) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 16 17 0x8044802a441a841ec0462c12b418248014346c102452405640622072247634204414)))) (.step 23 (.step 21 (.sum 17 19 0x100b9405504041e060f069083c0c240e09130604901040a1a1a0914880ac80621039091d8d8f04420) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 16 17 0x6044702a1422341a841e841c441824800c343410245240563062207224762c203414))) (.step 48 (.step 21 (.sum 21 21 0x7082e8e81500703a1c80872c0c16a18075068bc08c2d4808720505b0d90e87401c3c01a00168158b40c05a46a168390b51d94c8f087420) (.step 21 (.sum 14 9 0x82e80a8c3030d243a418106251a9420) (.sum 16 17 0x6044702a1422341a841e841c441824800c343410245240563062207224762c203414))) (.step 37 (.sum 20 21 0x7c320502e0c40e1741abe41e0ac240443e320460a418284803e40a144360c4024a04a46452500560f0600f47028072284761fc14) (.step 37 (.sum 21 19 0xc0b80881c0c41aa020f0570909c08c01418282400a10d8418200443c04200128128a08a4a0056280391411d81881061414) (.step 21 (.sum 15 16 0x105cc0aa20f5046290030d8e08204a28a481588391476a8f09020a101c14) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 15 13 0x202a48451078a0e3046290030d8825145240ac41c8a3b0c20)))))))))) (.step 57 (.step 43 (.sum 22 22 0x340110b140e341088a640c04d0c00cc240ed0f8f841c0970483e4185a1200a14363c91518e05609816826466bd91a16846a5a01c96847619502073420) (.step 21 (.sum 14 15 0x204480aa422903241e30914189201436304246891aa07291da414) (.step 21 (.sum 15 13 0x20446054908aa0f0c182900713882b106228d441c8a3b1420) (.step 61 (.sum 17 17 0x4044601541088c819041e0e121106109003436322a2015840c4846a4039211d830f42420) (.sum 14 16 0x80aa422303241e3090c185200c343151056818946a41c947661e8c20))))) (.step 43 (.sum 19 18 0xa070341a0a848a907026090a41828900290d876080143c04800511481a2a28056a08d0501c8a23b19414) (.step 63 (.step 61 (.step 48 (.step 23 (.sum 14 5 0x82e30c106051aa07e) (.step 21 (.sum 19 21 0x2582ebe0540303ad2022e40c1e86047068be0c0f480b48141f0d96a1d00c3c0280078158f0301e46a1e0e43d1d97e3c2d420) (.step 21 (.sum 14 9 0x82e80a8c3030d243a418106251a9420) (.sum 16 19 0x82e902a9422340c1c30a41e241844802436243a144e345480563060346a407244762c204406)))) (.step 23 (.sum 19 23 0x290c860220302e0281c310882e0616c1af083c15090ee0c144801486c050f012003c452500ac50180a23814072288ecaf1e0283d34408) (.step 35 (.step 40 (.sum 14 6 0x3030c1a8119c183008850) (.step 40 (.sum 14 5 0xc0c306a0466140c54) (.sum 20 21 0xcc3200c0e30c0c4b41a5a41e02c24c3046b04180a4800543600c3c014001e0503c4521405619060194700a0720a4760287a32408))) (.step 37 (.sum 20 21 0x7c320502e0c40e1741abe41e0ac240443e320460a418284803e40a144360c4024a04a46452500560f0600f47028072284761fc14) (.step 37 (.sum 21 19 0xc0b80881c0c41aa020f0570909c08c01418282400a10d8418200443c04200128128a08a4a0056280391411d81881061414) (.step 21 (.sum 15 16 0x105cc0aa20f5046290030d8e08204a28a481588391476a8f09020a101c14) (.step 21 (.sum 16 14 0x402a241ac41e0c24341824802c102452405620622072247614204414) (.sum 15 13 0x202a48451078a0e3046290030d8825145240ac41c8a3b0c20)))))))) (.step 23 (.sum 18 22 0x20110482e03038842243010541a8d0787c2423060a480430285434030f01400651494062511a0a072291d9687a3c1f81c08) (.sum 23 21 0x1cc04406905c053038e6211094c0c0f58351450784761210a4183349002c70d80a61e02940056e8a40dc1899a23419a0723348ec6ae1e88e83f0d2408))) (.sum 20 21 0xbc0e1ec0c02c303741e08418554800cc362d43a0bc3c17400414540a0560505a3706205466a046855072554768207e48c200a406))))) (.step 57 (.step 43 (.sum 17 21 0x4c0e12060f0c0387c841c120c29200c86ca410362a44158e0b490623a336d1a148d4a072523b0b081380ca414) (.step 23 (.step 63 (.sum 20 23 0x3d02e0240e46c042b43034c1ae741e00c3e39c180f48046c0a0ec3600c3c01400734520f0565605a64062564660f46a0f0720f4767307e03408) (.step 21 (.step 47 (.sum 17 18 0x8864d02a320615069683c641812400f0d120b5105e4a33091a268d42072123b5d1e208105c20) (.sum 17 18 0x1305cd02a3206170c0a834b41e320c092007868905a102f2519848d02072123b5d1e208105c20)) (.step 21 (.sum 18 19 0x982e400a874301d06a041e03090841809200643438168e466091a0246a081c82476291e0a4081d0801c14) (.sum 17 21 0x102eb8155d08928184430a20f1506149003c36421d2515140ac805a28312119948d4a072523b201f8d840c406)))) (.step 63 (.sum 20 22 0x3d02e0240e2b43034c1ae741e00c3e39c180f4804bc3600c3c01400734520f0565605ade062564660f46a0f0720f47646c787307e49c08) (.step 21 (.sum 19 20 0x2205cc80a8be060543013834330603240014362c87418158502d06062148cc191a8303906476958f0581f9820416420) (.step 21 (.sum 18 21 0x982e8c0a874301d06a041e0309084180920064344d0e8e05a391982468091a82072091d8a4784c1f8a408430801c14) (.sum 17 21 0x102eb8155d08928184430a20f1506149004c36421d2515140ac805a38312119948d4a072523b201f8d840c406)))))) (.step 43 (.sum 19 18 0xa070341a0a848a907026090a41828900290d876080143c04800511481a2a28056a08d0501c8a23b19414) (.step 44 (.step 34 (.step 62 (.sum 20 22 0x440e12c300741ac441e1341828480274360144042c100143c0a4002845206454500562505a4b0622546628072284767307c4640642c14) (.step 48 (.step 47 (.sum 12 7 0x85885a85e862c66c68c6a) (.step 23 (.step 21 (.sum 17 21 0x1882eb8154101168194c300a0c0920208148c34a21d5016260b4b05e58304d19b08d02072123b311e260f8ac20) (.step 21 (.sum 13 12 0x81740aa860c34a1d41620b485e430519a8d0c20) (.sum 13 11 0x411205d02aa1830d287505a42f21828ccc20))) (.step 21 (.sum 17 20 0x78175c0aa0808b40c5a18050604901040a361b510e820b0b05e58302c188a8d02072123b311e260f8ac20) (.step 21 (.sum 13 7 0x20ba054c30a1d21790c0c20) (.sum 13 10 0x28dc86042f415a08943a61820ba054c20))))) (.sum 20 23 0x54320140e1f41a9a41e00c2426418144801343612c100143c024004c452280561205a1c06024062124661c4701407214476114781440814414))) (.sum 20 20 0x4604402c420340e4642208c0cd4c1e10418554803ec360343c514003ec4e554520cc542d056280627d46855072554760a408)) (.sum 17 18 0x181c1c1af20f0b090a830a4802a1b150401878140026272914838a8a0585234281c948eccc14))))) (.step 57 (.step 48 (.step 63 (.sum 19 23 0x90385a180dc1e1a83819060a24013c36018808d040061e054001a8a40d150982d29060288d0f51a89a3614072288ed7c1f9520323414) (.step 43 (.step 62 (.step 47 (.step 34 (.step 46 (.step 40 (.sum 19 22 0x3e190340e22834090900a1f5041c058245106052402140a0a86c0d009202828452640aca0170782f3c468328d4281c8523b03c14) (.step 40 (.step 21 (.sum 17 20 0x2e14170c9005564041a0911202c814243610281114900ac405c582f311a1e8d44072223b211e048402c14) (.step 21 (.sum 16 17 0x3c281c32402a64041424841c4480640a243620508056305ec468746a407244766c14) (.sum 17 20 0xe190611040540c22260d5107029000c3628282314930ac885c182f2b1a088d410720a3b191e0c8100c20))) (.sum 12 2 0x85087c))) (.step 22 (.sum 17 23 0xd05858501c32481609038c80894803205130d8c875040012240c158c0b8305e6234311a920e49476603e0902058402c14) (.sum 19 22 0xba0b05c281e864340b01a070440c0584841200d205084360288021000782b1e05e3e8d0b91a88039104763e8f1641f1320402420))) (.step 22 (.sum 21 22 0x2c82c0cc32258221a40b01781c4b42207e0601f0902d8248248020a1b02f0f02e800820560c82f4111a1368d4820724123b1041f06481032420) (.sum 19 22 0xba0b05c281e864340b01a070440c0584841200d205084360288021000782b1e05e3e8d0b91a88039104763e8f1641f1320402420))) (.step 50 (.step 23 (.sum 13 6 0x105cc3082b21790c9468) (.sum 13 9 0x82e61830da0ad05a82f41928d146c)) (.sum 20 21 0xf428054420240e0440c02c303741c07c12044185a4802d436234100243c9a4000a4542f85e2a8645a4685a0725a4760a4082ac14))) (.sum 12 4 0xc1c856c6887c)) (.step 58 (.step 47 (.step 19 (.sum 20 21 0x2c28324320240e0e40c3c41e0f4240e418284802f8260a4360243c04400280561405a5005e144665046a2807428476b4478c8408) (.step 21 (.sum 16 20 0xc32a02a24048c0c2c185480240a98262c36c43a7056105e646a246e507254761c78c07e2c209c14) (.step 21 (.sum 14 16 0x30a302a303241e3061480609b43a3151056519907451db07e5082414) (.step 34 (.sum 18 21 0xac28070cb0044c00a8640c810708418412014026b10e9c0560c17904660d1a8c46e401d10476b01f8640841081ec14) (.step 46 (.sum 23 23 0x5cc110142210b902a02d81c8b1088a7e0605dc303ed83c0c90616fa4016fc3600f8802e50ea762001b64545be0acb7c16b3d82e39a0607348d4b7c1d16fa3b0b8406) (.step 38 (.sum 20 20 0xc160a42804c423c02a0ec0c1dc1e3e4800f0265a43a874003c04c05c543e0565a05c3e4663e0743e4761240815c2019414) (.step 61 (.sum 17 20 0x3219101114054e4228a021d032883c2c242a0c292022814f0262a1b2815980bd646a5039291d8f0f47408) (.step 49 (.sum 14 16 0x80aa422303241e3090c185200c343151056818946a41c947661e8c20) (.step 50 (.sum 17 20 0x80155d08928183430a20f15061490074360a1d1c13128a8086020311619148d1046a5039291d86840c406) (.step 62 (.sum 24 22 0x6a44209c40e3d842225040cfca41e05fc2411ec12030418834480387436034440e0c4003d804c14845483405612646670e46a70e072126074834476b8807c278408) (.step 22 (.sum 16 21 0x1c16702c802a84221c0c0c30448008262436643a1c54306020644468546a40724476607c242024060c14) (.step 44 (.sum 20 23 0x28480a787c1c07b2847628072a746828064270627f0581d04c00c4001c3c27c36144321c02c1d4222b4160340e1c40c3440a1e4080440207400) (.sum 18 21 0x14428c0aa34224103054307d0786418692007c36510e9e40049151a05828180b466651a8f0722c1d1a476270810406))))))))))))) (.sum 20 21 0x2342802c32054420340e0b40c5541e0b4186e480414361bc100343c9c4006e0568205a7d05e1446c7d4706e0746e4761e4083ec14)) (.step 34 (.sum 22 22 0x1470a1540440491081840e0c5030a641e011061544802a90d8084406790e842c10971001544380151510a0566791a1540745511d99e07e1a102094414) (.step 47 (.step 21 (.sum 14 15 0x204480aa422903241e30914189201436304246891aa07291da414) (.step 21 (.sum 15 13 0x10444054908aa0f0c18290030d8a1c1c4e40ac41d0a3b0c20) (.step 19 (.sum 17 19 0x190c88088a02a721145010e819441e1612150614901140a3c13150d940acc05eb235281c948ec7408) (.step 61 (.sum 17 20 0x3219101114054e4228a021d032883c2c242a0c292022814f0262a1b2815980bd646a5039291d8f0f47408) (.step 49 (.sum 14 16 0x80aa422303241e3090c185200c343151056818946a41c947661e8c20) (.step 35 (.step 62 (.sum 14 5 0x20463049418304207c) (.sum 17 23 0x140a908447c0c161840119383034800413090d9887434383e2a04168c0c064683235051b060e83476503e05081480c0c14)) (.step 46 (.sum 15 19 0x21114155c22381830c3e0f28465900b0d961c1c54a0ac8170830286228d4a1d163b2406) (.step 38 (.sum 18 21 0x8c2807109402a29031ec1e15061f48052098fc36f50ead4007d0e3304c1d153e056f4171f0747d1d8640809081d414) (.step 50 (.sum 16 19 0x582a8422340c14307c1e08461c183c802c36284c3454186220643c685c6a38723c7614204406) (.step 22 (.step 62 (.sum 21 22 0xc682c044328c01601d0392284477c1e3c2401df0d8018803443a02e1e03d00122098780560d0301dc188440c87046a3c0391e11dbee0f812408) (.sum 16 21 0x1c16702c802a84221c0c0c30448008262436643a1c54306020644468546a40724476607c242024060c14)) (.step 62 (.sum 20 22 0x35416194322302c0540e244222340c0143e3248040c0a23026314360243c0440005c022404c3205630062320643207232476d007c26c08) (.step 44 (.sum 20 23 0x28480a787c1c07b2847628072a746828064270627f0581d04c00c4001c3c27c36144321c02c1d4222b4160340e1c40c3440a1e4080440207400) (.sum 19 24 0x1884100a80e0716c2219818030c25e0f07c242e08c9d2009e1b0243a0387849000961c124544e0b004180963415c6a290e44a1d13a3b16c14))))))))))))) (.sum 16 23 0x80441c0edc22740c2430bc1e2c18a4809c360c4044005c388c54b056905ad05e4c68946c8c7048725874a4766406)))))) (.step 43 (.sum 19 23 0x150a04e190140e46808310682a124e41c098244d060a2402340a1486c050f0120026452740ac4c18272340146a280e4511d81a040fc14) (.step 35 (.sum 24 21 0x39c2809143200f44200740e24d40c35c41a47941e0054249ba046048c1284c41812248009143600743c1d0400244452122056122060122072122476280408) (.step 47 (.step 44 (.step 58 (.step 34 (.step 50 (.step 40 (.sum 19 22 0x3e190340e228352d07812120143e0a8380b048a20c0a48042814150d81a0124050508a428158142f140600f0c8281c8523b03c14) (.step 40 (.step 21 (.sum 19 22 0x3e14104322c055010105a0d2c41e0c08c1f04842404040a0286c30140f22908056040b43c178783006466100e8211d8b23c07420) (.step 21 (.sum 17 19 0xb0c84054a4043a0d6d0781848541c124029028286c805072290815830bc70601c32081c848ec1c14) (.sum 17 20 0x1a190c110805414224a0d79079483824800a1b2814228a42056102f2218090c82072123b311e188101420))) (.step 21 (.sum 17 21 0x1c282619240aa4808140c220d3d079608c348092052414128a43056242f1218068cc30741a3b211e068401c14) (.step 21 (.sum 17 19 0xb0c84054a4043a0d6d07818488418124029028286c505072290815830bc70601c32081c848ec1c14) (.sum 16 21 0x1c281c325044602a1422341a741e44182480905034522056185e18602466207424766478640824201c14))))) (.step 21 (.sum 16 18 0x2c282432402a140c0c121418248014364056105e3064246e20722476b478840814202414) (.step 21 (.sum 17 20 0x4614110c98054141a820f0b091083864185240110d940ac80641233201c840e8a476823c4102028410414) (.sum 17 21 0x8c28221930111805504040a0d110785849441c320c2920208144436502b2019048cc8072103a291d828410414)))) (.step 21 (.sum 14 15 0x204480aa422903241e30914189201436304246891aa07291da414) (.step 21 (.sum 15 14 0x1822482a6844303060d7c1e508c720062a185638cc61d0e3b1c20) (.step 61 (.sum 23 24 0x2d8502d10c88702201240e21c844a590100220606741ab0483c169090e502316848052c8142d10d80921e0244005a08a4528158b403001e4682d00e45a11d830c3d03a408) (.step 50 (.sum 18 21 0x343214110802a35088c4041d06ba41e09090e0461106084803102844366d1488056361807864091a88072211d8607a) (.step 46 (.sum 21 24 0x196191c01100d81c704225b60208506a8e83c20c2424a0913b06104900b6c0a20a1b01b0f01a8010d4524102b434170ca0c81d46a410392091d8310f413c08) (.step 38 (.sum 20 20 0x3e4800f07b3e4763e0743e4665a05c3e05605c543c04c04c425a43a3c02a0a42815c201dc1e00c16194140ec0c1240887400) (.sum 22 24 0x1990c83640e3a10894e41e10f090cac121190614048024d0d812440241000e804c661149780583301801a466ae11a05a46a4981c81a0745011d9aa47878102014420)))))))) (.step 34 (.sum 19 22 0xa192804404884050382a061641ae883c03090ca0c284802a86c4b0400a1e3e4005087140158102d0246c500e8a11d8620414414) (.step 61 (.sum 23 24 0x2d8502d10c88702201240e21c844a590100220606741ab0483c169090e502316848052c8142d10d80921e0244005a08a4528158b403001e4682d00e45a11d830c3d03a408) (.step 50 (.sum 19 24 0xa86414110060705422258082f06a320f02c241208c2b060524012c0a0a86c030f00a0023452140ac461803c320a072148ec141e80e0402c14) (.step 38 (.step 46 (.sum 21 24 0x196191c01100d81c704225b60208506a8e83c20c2424a0913b06104900b6c0a20a1b01b0f01a8010d4524102b434170ca0c81d46a410392091d8310f413c08) (.sum 21 24 0x3320b0150c81488406c0e0a6066e107819848ff046732401cd0d9a487406c3c9ca003710e1b8099c20566902e028190140e4dc0747323b1901ec7881089c14)) (.sum 21 24 0x36140cd0c83681c744226aa0229d0783d8486241211a0c281201aa8145043604a20121000e8098cc4525e02c198182b88d03a46a500392811d8368100a420)))))) (.sum 17 21 0x2c281619050386835e41e402305061490054360a1e0900148a4a0582830151a940e4a4763a3c29020a8402c14)) (.sum 21 23 0x50c81e81c1941acf20f0830910808c8c48023a1b011100898200343c13200231148028a88c0560102d1181788c0c00246c460392311d828810a6414))))) (.step 43 (.sum 19 18 0xa070341a0a848a907026090a41828900290d876080143c04800511481a2a28056a08d0501c8a23b19414) (.step 49 (.sum 20 21 0xa4320640e0ec0c20c1aaa41e27c18324800f4360643c0c400324525a0561405a280620a4681446c320723247607c782840823420) (.step 34 (.step 58 (.step 47 (.step 19 (.sum 20 21 0x2c28324320240e0e40c3c41e0f4240e418284802f8260a4360243c04400280561405a5005e144665046a2807428476b4478c8408) (.sum 22 22 0x6f0c8054420230385ec0c26d06b6b41e333060dc4802bc098af4360230f0a740000b138dc4526e01583705e2081883746a3701c8dc476209020af414)) (.sum 20 21 0x2342802c32054420340e0b40c5541e0b4186e480414361bc100343c9c4006e0568205a7d05e1446c7d4706e0746e4761e4083ec14)) (.sum 19 22 0xa192804404884050382a061641ae883c03090ca0c284802a86c4b0400a1e3e4005087140158102d0246c500e8a11d8620414414)) (.sum 20 20 0x4604402c420340e4642208c0cd4c1e10418554803ec360343c514003ec4e554520cc542d056280627d46855072554760a408))))))
  ⟨⟨⟨⟨⟨⟨d4,n⟩,⟨a0,w⟩⟩,⟨⟨r,c1⟩,⟨a1,V⟩⟩⟩,⟨⟨⟨d2,b6⟩,⟨y,A⟩⟩,⟨⟨b8,a7⟩,⟨b4,a9⟩⟩⟩⟩,⟨⟨⟨⟨v,W⟩,⟨b1,c2⟩⟩,⟨⟨D,S⟩,⟨M,P⟩⟩⟩,⟨⟨⟨a4,E⟩,⟨d0,c3⟩⟩,⟨⟨d6,d1⟩,⟨d3,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c9,K⟩,⟨I,b5⟩⟩,⟨⟨old62,plusaug0⟩,⟨plusaug105,plusaug14⟩⟩⟩,⟨⟨⟨plusaug2,plusaug21⟩,⟨plusaug26,pluscongrestG2⟩⟩,⟨⟨pluscongrestG3,plusex8152⟩,⟨plusex822,plusex860⟩⟩⟩⟩,⟨⟨⟨⟨plusex872,plusex88⟩,⟨plusex881,plushirestE⟩⟩,⟨⟨plushirestG,plushirestX⟩,⟨pluslorestE,pluslorestG⟩⟩⟩,⟨⟨⟨pluslorestX,plusmixB⟩,⟨plusmixE,plusnewg⟩⟩,⟨⟨plusnnI,pluspolar62⟩,⟨plusred,⟨pluszz0,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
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
end ProofsCompanionEightQ64

section ProofsCompanionPbPlus67
set_option linter.all false
set_option Elab.async false
section UnitCompanionNrRoot68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68NrRoot {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (f3:0≤ y)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (D:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a-2*o+2*i+2*m-π₀-y)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (r:0≤ -a+o+yy-R+g-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (c2:0≤ -d∨0≤ -1+d)
 (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (r3:0≤ -k-2*a+4*o-2*rB∨0≤ -4+k+2*a-4*o+2*rB)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug95:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 2-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0)):
 0≤2*k-1*s+1*a+1*o-1*z+8*i-2*b+2*yy-1*R+5*H+2*T+1*v+1*Pay:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf g))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf e) (.leaf m)) (.branch 18 (.leaf π₀) (.leaf xr))) (.branch 21 (.branch 20 (.leaf yr) (.leaf uu)) (.branch 22 (.leaf zz) (.leaf y)))) (.branch 27 (.branch 25 (.branch 24 (.leaf g₁) (.leaf zd)) (.branch 26 (.leaf P) (.leaf rA))) (.branch 29 (.branch 28 (.leaf rB) (.leaf rC)) (.branch 30 (.leaf Pay) (.leaf rem67))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_25)) (.branch 5 (.branch 4 row68_7 row68_8) (.branch 6 row68_4 row68_5))) (.branch 10 (.branch 8 row68_17 (.branch 9 row68_13 row68_10)) (.branch 12 (.branch 11 row68_2 row68_3) (.branch 13 row68_50 row68_30)))) (.branch 21 (.branch 17 (.branch 15 row68_21 (.branch 16 row68_34 row68_26)) (.branch 19 (.branch 18 row68_38 row68_0) (.branch 20 row68_1 row68_20))) (.branch 24 (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 3) (.mulL 3 (.var 7))) (.var 17))) (.alt (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 3)) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 2 (.var 16))) (.var 17)) (.var 22)))))) (.branch 23 row68_15 row68_19)) (.branch 26 (.branch 25 row68_123 row68_113) (.branch 27 row68_42 row68_71))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 row68_14 (.branch 30 row68_24 row68_37)) (.branch 33 (.branch 32 row68_58 row68_66) (.branch 34 row68_74 row68_41))) (.branch 38 (.branch 36 row68_75 (.branch 37 row68_51 row68_148)) (.branch 40 (.branch 39 row68_55 row68_172) (.branch 41 row68_357 row68_566)))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 5))) (.mulL 2 (.var 27)))) (.le (.num 0) (.add (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 5))) (.mulL 2 (.var 27)))))) (.branch 44 row68_12 row68_16)) (.branch 47 (.branch 46 row68_31 row68_53) (.branch 48 row68_77 row68_61))) (.branch 52 (.branch 50 row68_78 (.branch 51 row68_503 row68_293)) (.branch 54 (.branch 53 row68_704 row68_568) (.branch 55 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.sub (.var 10) (.var 12)) (.var 30)))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.var 30)) (.num 0))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 8 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 9))) (.mulL 1 (.var 10))) (.mulL 5 (.var 11))) (.mulL 2 (.var 12))) (.mulL 1 (.var 13))) (.mulL 1 (.var 29))) (.num 0)))))))))
  (.step 40 (.step 45 (.step 26 (.step 54 (.sum 16 16 0x64004412a406141e0c2e141a246e203424463c0e2050240a405a2468446a206c) (.step 41 (.sum 15 15 0x51b8a35146840b4414882814462068d098e0f1c1a28147022a031c00) (.step 50 (.step 42 (.sum 17 19 0xd048c810142c8a03090e8884024382a37140d08884144a2a052909940b448642a34141b0a8780854) (.sum 15 19 0x11000a090c2cc80c3040a1d143848dc80d1221244840a4902a02d106448d081b121e1054)) (.sum 15 12 0xc8015018a371034288c4140429140a40b46190a34146a)))) (.step 26 (.step 41 (.sum 16 18 0x246e246a2468405a18522050244620340c2e542624222c1e2c1a0c12240a1c08a4062c00) (.step 54 (.step 49 (.sum 16 16 0x64004412a406141e0c2e141a246e24463c0e2050240a405a20622468446a206c) (.sum 16 18 0x4400240c44124422a406141e1c2e141a246e403424462c0e2050405a20622468446a206c)) (.sum 15 15 0x90006091422a80c51b881a1446181c4140429140a284c8168a34106c))) (.step 54 (.sum 15 18 0x16000c0c48255018a0e0c1e185c3068a371034288c70388280c0a40b451a1a35206c) (.step 38 (.step 41 (.step 21 (.sum 14 7 0x82a30a0c1e306a052909b460) (.step 21 (.step 27 (.sum 16 8 0x8036082a0c280c000c02241020522426) (.step 51 (.sum 18 20 0x80d8082a030a10408a1019241e49068846e200d01c042111984162014020522102924264016b4066211a0846a) (.step 39 (.sum 17 18 0x206c440c060951018385c446e201a05010888c405014290c139a84c805ae033111a088d4f414) (.step 24 (.sum 17 20 0x81b040a828504c001e0451018983c4c1a2237100d080a4440a22123109900b444682235110f820601414) (.sum 17 22 0x306c102a0a14550002811e4063237180d018081446082806148c814542414272d09980b464683235150f850621c14))))) (.sum 13 7 0x20a9851412a0f306a0a5460))) (.step 42 (.step 47 (.step 50 (.sum 17 22 0x6824f4023204050b2280c541c121d110804870546e281a111082894540a7a1328169e0bc98642a34141b0a8780854) (.step 21 (.sum 16 15 0x182a24401c28bc000c08a406241c246e2034240a405a40642468206c243c) (.step 21 (.step 27 (.step 39 (.sum 15 15 0x304aa03141c28dc40d0a230c0e20a04148a05084e284c8168a34106c) (.step 24 (.sum 17 19 0x200d830541c289e0007009e80c341c1a370c0d0409834460a0b0c1406814605a30320d1a068d42030) (.sum 16 21 0x4036082a0c286c000c0224085406141c146e1034a04c1446541610500852140a184e205a1468106c2031))) (.sum 18 22 0x80d8082a030a18400a1018846e200d0404c0512874461c140285221028a42640168185e1019084681d1a8106c050f00854)) (.sum 19 23 0x260a84e14194002f824250200e1649406228380d0e8321003438228dc440d032210b44a13830450286a132205a228d0441b08a1e05854)))) (.step 47 (.sum 15 17 0xc4058003023e031c6e3068511882808523814b09982d185e38d051a84360c3c) (.sum 15 16 0x48115018a0e146e20698130a2508522814909902d305e28d041b0a1e0854))) (.sum 17 18 0x6880a4001206510188838446e201a05118a89010502c290902900b444680a350c1b068782854))) (.sum 14 14 0x5002c063070c6e20d104c311885030294264168c6831a8c14))))) (.step 46 (.sum 12 3 0xc0285a85c) (.step 47 (.sum 12 3 0xc0285a85e) (.step 26 (.step 54 (.sum 16 16 0x4412a406141e0c2e141a246e203424463c0e2050240a4458605a2468446a206c) (.step 25 (.sum 14 12 0x31b886c31a105a3100c3c20d10325098c0a3022c06) (.step 25 (.sum 14 12 0x3102c0631b883420c8c0a50994584168c6821b0c3c) (.step 41 (.sum 15 15 0x51b8a35146830b491608291050288c40d1a131c1e38345028e045406) (.sum 15 13 0x540628dc40d0c191446381c4140429140a48b0c168a34146a))))) (.step 26 (.step 54 (.sum 15 18 0x60624122845501860f0c2e183451b881a1446381c4140605245850b451a1235106c) (.step 41 (.step 21 (.sum 14 7 0x82a30a0c1e306a052909b460) (.step 21 (.step 25 (.sum 14 13 0xc22b018c6e20d1032311885030294264168c6031a086c) (.step 25 (.sum 16 18 0x246e246a2468285a4458185220502446203418320c2e542624222c1e2c1a0c12240aa406) (.sum 16 21 0x182a1c281c022422a4060c10141e0c2e141a246e203460322052240a24244458585a34602468246a243e))) (.sum 13 7 0x20a9851412a0f306a0a5460))) (.sum 15 15 0x3048a11540628dc40d0a230c0e20a02148a05142648b08168a34106c))) (.step 54 (.sum 15 18 0x6062412a80c507060f0c2e183451b881a1446381c4140605245850b451a1a35206c) (.step 38 (.step 41 (.step 21 (.sum 14 7 0x82a30a0c1e306a052909b460) (.step 21 (.step 27 (.sum 16 8 0x8036082a0c280c000c02241020522426) (.step 25 (.sum 18 20 0x80d8082a030a03408a1018541e15068846e200d10032070108446201402052210292426341688468211a82414) (.step 25 (.step 51 (.sum 14 6 0x3078c1a20c9416315a066) (.step 46 (.sum 17 20 0x301b060a83850240c5203110788834246e101a13010488c205030292909888b0605ab02e091a048d46414) (.sum 18 19 0x2036020a80c28090328406211b8803407010844620140205219029242641161205a301714066211a0846a))) (.sum 17 21 0x103618150d0a048041c08a20305040583c2c1a2237100d14064205222051109108b0885a2234111a8887c1414)))) (.sum 13 7 0x20a9851412a0f306a0a5460))) (.step 25 (.sum 18 22 0x50482408030b2e40603040a41c050e81438291b8a03409109403221118805010148a40a39099205a291a0846a081b0243c) (.step 42 (.step 25 (.step 47 (.sum 15 17 0xc40f80c71b8c1a0832288c41404291c0a584cd16142d185e38d051a84360c3c) (.sum 15 16 0xa80c5070a37103440658130a2508522814909922c305e28d041b0a1e0854)) (.step 21 (.sum 16 16 0x182a24401c280c08a406241c246e20344032440e240a4458385a2468206c243c) (.step 21 (.sum 17 21 0x446e08360d1a888d0805a422c0215010a430500a250d118287840344019080a84850441c220509022880c2402) (.sum 17 19 0xc0a8288034280a04510188838446e201a260c868943c0e1a0c1102908b0705a2234101b088781854)))) (.sum 17 18 0x6880240ca2031107088dc40340a231512020a0585212052116140b444680a350c1b068782854)))) (.sum 14 14 0xb018c1c31b88344130c462140c0a50994584168c6831a8c14)))))))) (.sum 12 4 0xc20c44850c24))
  ⟨⟨⟨⟨⟨M,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,N⟩⟩⟩,⟨⟨d4,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨f3,b9⟩⟩⟩⟩,⟨⟨⟨b0,⟨b1,b3⟩⟩,⟨⟨a1,n⟩,⟨p,L⟩⟩⟩,⟨⟨D,⟨a3,b8⟩⟩,⟨⟨u,c1⟩,⟨c,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨b2,r⟩⟩,⟨⟨q,K⟩,⟨c0,d7⟩⟩⟩,⟨⟨d2,⟨e0,c9⟩⟩,⟨⟨c2,n2⟩,⟨e9,g5⟩⟩⟩⟩,⟨⟨⟨r3,⟨plusaug20,plusaug23⟩⟩,⟨⟨plusaug24,plusaug41⟩,⟨plusaug42,plusaug8⟩⟩⟩,⟨⟨plusaug89,⟨plusaug95,plusintD⟩⟩,⟨⟨plusrcap,plusrhi⟩,⟨plusrootb156,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68NrRoot (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤2*k-1*s+1*a+1*o-1*(a%2)+8*i-2*b+2*yy-1*R+5*H+2*T+1*v+1*Pay:=by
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine tree68NrRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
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
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionNrRoot68

section UnitCompanionPbPlus67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67bpb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (b4:0≤ -2-k∨0≤ k)
 (t:0≤ -k∨0≤ -2+k)
 (D:0≤ -1-d∨0≤ d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug44:0≤ -(xr)+(0)∨0≤ (xr)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspbc49:0≤ (a+R)-1∨0≤ 0-(a+R))
 (pluspbc50:0≤ (a+R)+0∨0≤ -1-(a+R)):
 0≤10*k+1*s+1*a-3*d+18*o-1*z+42*i-3*b+1*yy+10*H-18*T+19*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_7)) (.branch 4 row68_9 (.branch 5 row68_32 row68_8))) (.branch 9 (.branch 7 row68_4 (.branch 8 row68_5 row68_17)) (.branch 11 (.branch 10 row68_13 row68_10) (.branch 12 row68_2 row68_3)))) (.branch 19 (.branch 16 (.branch 14 row68_33 (.branch 15 row68_26 row68_59)) (.branch 17 row68_0 (.branch 18 row68_35 row68_80))) (.branch 22 (.branch 20 row68_1 (.branch 21 row68_36 row68_39)) (.branch 24 (.branch 23 row68_15 row68_19) (.branch 25 row68_29 row68_14))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 row68_24 (.branch 28 row68_22 row68_37)) (.branch 30 row68_56 (.branch 31 row68_70 row68_154))) (.branch 35 (.branch 33 row68_433 (.branch 34 row68_729 row68_30)) (.branch 37 (.branch 36 row68_131 row68_189) (.branch 38 row68_177 row68_45)))) (.branch 45 (.branch 42 (.branch 40 row68_371 (.branch 41 row68_52 row68_504)) (.branch 43 row68_164 (.branch 44 row68_12 row68_16))) (.branch 48 (.branch 46 row68_31 (.branch 47 row68_67 row68_730)) (.branch 50 (.branch 49 row68_62 (.leaf (.alt (.le (.num 0) (.sub (.add (.var 3) (.var 10)) (.num 1))) (.le (.num 0) (.sub (.num 0) (.add (.var 3) (.var 10))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.add (.var 3) (.var 10)) (.num 0))) (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 3) (.var 10)))))) (.leaf (.lt (.add (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.mulL 10 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 4))) (.mulL 18 (.var 5))) (.mulL 1 (.var 6))) (.mulL 42 (.var 7))) (.mulL 3 (.var 8))) (.mulL 1 (.var 9))) (.mulL 10 (.var 11))) (.mulL 18 (.var 12))) (.mulL 19 (.var 13))) (.num 0)))))))))
  (.step 21 (.step 45 (.step 46 (.step 39 (.step 30 (.sum 20 19 0x14024244421c30064160102a4204e014420b40001428044660441e044200340e484404303c0b05a4185cab40402414) (.sum 16 16 0xc34f4440c22141cf04e3400742e146614201424f4401452103c305aa4047414)) (.step 31 (.sum 17 18 0x1839284e1a00030da588c14660a0f410601840083e8e0d0503818700c40182d2217148081c26) (.sum 17 16 0x61a0308a409c340092230519a0830103e8a0d0509028701440182d2417148081426))) (.step 38 (.step 50 (.step 42 (.sum 14 6 0x8130c023029c183068854) (.step 42 (.sum 14 5 0x204c3028c1a6150c56) (.step 29 (.step 36 (.sum 16 12 0x84062434140a3848142c1418403a2432141a4054185c1c14) (.sum 19 18 0x61a7904c0184451028442401466c4830040e80a1000c324e834050309a2001054060b44c190420201426)) (.sum 19 15 0x3501b8c260e40a018cc0307ac60c0903a01840130c9060d00c0c1388006168dc3200c26)))) (.sum 14 5 0x140a30b94562172064)) (.step 39 (.step 49 (.sum 15 17 0x74445055c138a002c085850319860f0c201849f100629185a30b9218be023c14) (.sum 16 16 0xec440c16e84e2400842e1466141e1420140cf4401452305a105c2862a4047414)) (.step 29 (.step 40 (.step 37 (.step 42 (.sum 18 20 0x3f0d1e04c390080c227d07340503c138f4461f0b014667c0e814203f0c8f41a05090145238150305a5a170884a) (.step 42 (.sum 17 19 0x150d08839e04e22007911868201c12161609198483ca03a1210150cbc8342424122978150c0b49414) (.sum 19 19 0x9198fc2e0605a580a91014130272c04c0809499119601d164342c8642b0b012130142204840910685a0c0240e))) (.sum 17 17 0xc34061105072609d44009a230519a2830103a0a10030ca48341424182d2212908081426)) (.step 47 (.sum 18 18 0x1d0c0082ac21406400510400c08030a0246609078dc1809080ec1a09039e44009148605a381795414) (.sum 17 19 0x2501ba098802ab42731002d88c8408421407198383c1c2042193b06838481c52242d3617200bc2c14))) (.step 40 (.step 49 (.step 37 (.sum 18 19 0x1604c35008d02ae0141304e4d118d42805198141e840e81420430c8c41a05090305a68170e0621e1281426) (.sum 18 18 0x7c130902a2e13b24002f1189408250a02c660b0782c20490682c2491100785a48171684a890102c26)) (.sum 17 16 0xe334018890b41c52b42774132d88c442e0e1207080383cec1a560a1b041e8083400)) (.step 47 (.sum 18 18 0x1d0c0082ac21406400510400c08030a0246609078dc1809080ec1a09039e44009148605a381795414) (.sum 17 19 0x2501ba098802ab42731002d88c8408421407198383c1c2042193b06838481c52242d3617200bc2c14))))))) (.step 29 (.step 31 (.step 46 (.step 30 (.sum 18 18 0x50d01422230c00c1003048246639060203a09081141a0903a64404c0f0645820169a85cd90102426) (.step 39 (.sum 17 18 0x2869e4440a110505bc09ce42e0609091984840240ef2200914840786458402d021728808dc14) (.sum 18 18 0x50d014228813a2446030400c1209199f41809082241a090384440080f0645820169205c510102426))) (.step 49 (.step 38 (.sum 19 19 0x150d2a02601422138200b0481216024669a830280e81210054324c834090313220064580c0b4981886a0a02426) (.step 36 (.sum 19 19 0x1b1018ee1a1d04c01844ed071c0240ec2c028ccec0e80a101dc321e834050387a2001452068b028170783121c14) (.sum 20 21 0x4c345704c2340204c220941c2302a4c84823428094660903a0942004c323941a0940eab4401b458e005a4605c1f0624840409426))) (.step 39 (.sum 18 22 0x290d3e44409088340a61073e04e110d99c2e110b0446609061403a290c8403e110304438b1100845231160905a7e1706414) (.step 38 (.step 42 (.sum 12 3 0xc0285485a) (.step 42 (.sum 14 5 0x204c3028c1a6150c56) (.step 36 (.sum 16 12 0x84062434140a3848142c1418403a2432141a4054185c1c14) (.sum 17 18 0x1868304c06114c13a688c88480a334d0602074142006194d068281810541a2c5016908081426)))) (.sum 20 22 0x13434c804c064228404e0c436844461642e0cc1206c2c0c4662603a134320c03e5841a0c4240c43818452244582405a640622c4041d414))))) (.step 39 (.step 30 (.sum 19 19 0x110d3a22204422018601105ba02738c2e108cc200f812060640e10871e110042290103c308b07816a920238c14) (.sum 19 19 0xd0d2e22203422088380d05ae0272ac2e018241919832100140c0a81d6910032290603c248b05c169e2022a414)) (.step 36 (.step 42 (.sum 12 3 0xc0285485a) (.step 42 (.sum 16 19 0x2c340c22141cf04ef4462c101412142c1466503a14202c32f41a14241452f0543458305a4c14) (.sum 15 12 0x880c50d060528481858306101d143218348150e2b1c14))) (.sum 18 17 0x14340508a404e91119204809199fc18080fa2c1a030301c0e090e0244019162b85a510102426)))) (.step 39 (.step 31 (.step 30 (.sum 19 20 0xc88881b0c0420e6404e1086c9b0b842330841e08830200f812060640e108716110082290d03c308b05816b520226c14) (.sum 19 19 0xd0d2e22203422088380d05ae0272ac2e018241919832100140c0a81d6910032290603c248b05c169e2022a414)) (.step 30 (.sum 19 19 0x110d3a22204422018601105ba02738c2e108cc200f812060640e10871e110042290103c308b07816a920238c14) (.sum 19 19 0xd0d2e22203422088380d05ae0272ac2e018241919832100140c0a81d6910032290603c248b05c169e2022a414))) (.step 36 (.step 50 (.step 38 (.sum 15 9 0x240680982121a0c103a1864506882d2064) (.step 48 (.sum 12 2 0xc58860) (.step 48 (.sum 16 19 0x5406984c2c02282a784e7c4640482c280c660c1e503a0c202c32541a0c0e0c52105a18605414) (.step 48 (.sum 14 10 0x9018c0220a984830a103a30c94562181414) (.step 48 (.sum 14 7 0x2406212103a30ca05a4182064) (.step 48 (.sum 12 2 0x848860) (.step 48 (.sum 13 4 0x60851590c0c14) (.sum 14 7 0x2406212103a30ca05a4181064)))))))) (.sum 14 6 0x5028c2e21224568190c14)) (.sum 18 18 0x3008082a9013a4446441200c2809198241e7f06024208b068240e091006458a21694404050502426))))) (.step 39 (.step 45 (.step 30 (.step 31 (.sum 20 22 0xd844413c301041c0502ad804e024421e400104364bc2e0a40805428104661041e1003e0e40c10438c8440184522703c2e05af24045fc14) (.sum 18 21 0x24340d00ba444090882c3009058182ae8138f400630b81c2811198403e110304438f11004452140f0c05ac9011ec14)) (.sum 16 16 0xc34f4440c22141cf04e3400742e146614201424f4401452103c305aa4047414)) (.step 30 (.sum 18 19 0x5402e91104c3009058282ae81396c2e0b0a0446611078442011033c44011148903c31160d05ae90120c14) (.sum 19 19 0xd0d2e22203422088380d05ae0272ac2e018241919832100140c0a81d6910032290603c248b05c169e2022a414))) (.step 45 (.step 38 (.step 42 (.sum 14 6 0x8130c023029c183068854) (.step 42 (.sum 14 5 0x204c3028c1a6150c56) (.step 29 (.step 36 (.sum 15 12 0x880c50d060528481858306101d143218348150e2b1c14) (.sum 19 18 0x61a5304c0184451028982713446110900519a7a0c0103a02840030c93a0d0140c020a80c168420201426)) (.step 50 (.sum 19 15 0x3501b8c260e40a018cc0307ac60c0903a01840130c9060d00c0c1388006168dc3200c26) (.sum 19 16 0x438149813932231242e048cc09079060c024204783409030ee2b0605a900c851010920a02426))))) (.step 29 (.step 40 (.step 37 (.step 46 (.sum 17 17 0x1466442e0c16a609d3446081d030d0186414260a12030882840141c920d4506108083400) (.step 42 (.sum 18 20 0x3f0d1e04c390080c227d07340503c138f4461f0b014667c0e814203f0c8f41a05090145238150305a5a170884a) (.step 42 (.sum 17 19 0x150d08839e04e22007911868201c12161609198483ca03a1210150cbc8342424122978150c0b49414) (.sum 19 19 0x9198fc2e0605a580a91014130272c04c0809499119601d164342c8642b0b012130142204840910685a0c0240e)))) (.sum 17 17 0xc34061105072609d44009a230519a2830103a0a10030ca48341424182d2212908081426)) (.sum 17 18 0x30098382ad82840138880104463a040f0a048cc241e220c0908208342424722009148c0b4e414)) (.step 49 (.step 46 (.sum 19 18 0x4154a04e18801291180a0400c28088cc1107a020c044208c8341103812200c05a440b8a5010120a04426) (.sum 19 19 0x15c1307c154384e128010f118fa040fc28098cc13079301d04c2026864af068261204c521b0b4c617070310cc14)) (.sum 17 16 0xe334018890b41c52b42774132d88c442e0e1207080383cec1a560a1b041e8083400)))) (.step 29 (.step 42 (.sum 12 3 0xc0285485a) (.step 42 (.sum 16 19 0x2c340c22141cf04ef4462c101412142c1466503a14202c32f41a14241452f0543458305a4c14) (.step 36 (.sum 15 12 0x880c50d060528481858306101d143218348150e2b1c14) (.sum 18 18 0x50d014229813a644644120246687060203a090801432930680c0c07038205419162985a410102426)))) (.step 36 (.step 50 (.sum 15 10 0x220314021054c120614203a286451590322414) (.sum 14 6 0x5028c2e21224568190c14)) (.sum 19 18 0xa010082a9409d29119102400c28088cc1107a020c044208c8341103812200c458a20b4a1010120a04426))))))
  ⟨⟨⟨⟨⟨a6,⟨I,w⟩⟩,⟨A,⟨b5,P⟩⟩⟩,⟨⟨h4,⟨h8,b0⟩⟩,⟨⟨b3,x⟩,⟨V,c7⟩⟩⟩⟩,⟨⟨⟨h,⟨Q,c4⟩⟩,⟨f0,⟨M,h6⟩⟩⟩,⟨⟨y,⟨b7,rowX63⟩⟩,⟨⟨b9,b1⟩,⟨N,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨a8,h9⟩⟩,⟨d6,⟨p,f2⟩⟩⟩,⟨⟨j,⟨a4,L⟩⟩,⟨⟨a9,b4⟩,⟨t,D⟩⟩⟩⟩,⟨⟨⟨a2,⟨a0,old62⟩⟩,⟨plusaug2,⟨plusaug26,plusaug29⟩⟩⟩,⟨⟨plusaug30,⟨plusaug37,plusaug44⟩⟩,⟨⟨plusone62,pluspbc49⟩,⟨pluspbc50,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67bpb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤10*k+1*s+1*a-3*d+18*o-1*(a%2)+42*i-3*b+1*yy+10*H-18*T+19*v:=by
 have old62:=row_b r pr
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
 refine tree67bpb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionPbPlus67
end ProofsCompanionPbPlus67
