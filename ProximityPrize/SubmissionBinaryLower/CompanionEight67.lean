import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false


section
set_option linter.all false

section UnitCompanionEight66
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤7*k-2*l-5*s+2*a+3*d-2*o-2*(a%2)+24*i-8*b+1*R+2*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 obtain ⟨_,_,lim,_,_,_⟩:=r.ze rfl
 obtain ⟨_,_,old₁,_⟩:=pr.2 rfl
 have pa:=(old₁ true).1
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa
 have h1:=r.bs
 have h2:=r.data.determinant
 have h3:=r.data.polar_lower
 have h4:=r.data.wronskian
 have h5:=r.data.plane
 have h6:=r.data.plane_upper
 have h7:=r.h0
 have nonneg:0≤2*a+2*i+4*R+m:=by clear * - h3 h4 h5 h6;omega
 have upper:0≤k+2*i-m:=by clear * - h2;omega
 have odd:0≤1-a%2:=by omega
 by_contra! bad
 linarith only[odd,nonneg,pa,bad,h1.2,old62,lim,h7,upper]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionEight66

section UnitCompanionEight63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63eight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (h:0≤ i-b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (G:0≤ a-z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (a7:0≤ -a-2*d+3*o+i)
 (a2:0≤ -g∨0≤ -yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (L:0≤ 1+4*R-e+π₀)
 (J:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (b1:0≤ -2*l+4*i+3*m)
 (D:0≤ 2*a+2*i+4*R+m)
 (t:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (b9:0≤ -uu+zz∨0≤ -yr+zz)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (K:0≤ 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+yy+4*R+4*H)
 (Q:0≤ -2-k∨0≤ k)
 (C:0≤ -b∨0≤ -1+b)
 (b3:0≤ -yr∨0≤ -4+yr)
 (x:0≤ -4-xr∨0≤ xr)
 (c8:0≤ -2*k-4*b+2*xr∨0≤ -4+2*k+4*b-2*xr)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (score62:0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H):
 0≤4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf g) (.leaf e)))) (.branch 18 (.branch 16 (.leaf m) (.branch 17 (.leaf π₀) (.leaf xr))) (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 row68_69 row68_133) (.branch 3 row68_140 (.branch 4 row68_7 row68_9))) (.branch 7 (.branch 6 row68_4 row68_5) (.branch 8 row68_65 (.branch 9 row68_157 row68_141)))) (.branch 15 (.branch 12 (.branch 11 row68_2 row68_33) (.branch 13 row68_348 (.branch 14 row68_35 row68_1))) (.branch 17 (.branch 16 row68_211 row68_188) (.branch 18 row68_289 (.branch 19 row68_158 row68_195))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 row68_546 row68_279) (.branch 23 row68_311 (.branch 24 row68_143 row68_132))) (.branch 27 (.branch 26 row68_212 row68_240) (.branch 28 row68_349 (.branch 29 row68_350 row68_404)))) (.branch 35 (.branch 32 (.branch 31 row68_86 row68_458) (.branch 33 row68_189 (.branch 34 row68_401 row68_261))) (.branch 38 (.branch 36 row68_547 (.branch 37 row68_290 row68_241)) (.branch 39 row68_268 (.branch 40 row68_429 (.leaf (.lt (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 2 (.var 1))) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 4 (.var 6))) (.mulL 17 (.var 7))) (.mulL 8 (.var 8))) (.var 10)) (.mulL 4 (.var 11))) (.num 0)))))))))
  (.step 35 (.step 22 (.sum 13 3 0x411985c82c) (.step 32 (.sum 14 12 0x703102ca1014043058c103140c0e5008c4cb021c1a) (.step 21 (.sum 19 11 0x611402a270704609080150f01e175702a1a83421058d20632406) (.step 17 (.sum 18 11 0x2540c66100f0220b0b8241655143c4000d130444edd0185046) (.step 21 (.sum 18 12 0x9503198400b0b824161f09154505a0abc4000d130444edd0185046) (.step 20 (.sum 17 14 0x208188840381105010285c74501c156d0002804144c0a270e0a2c80c2046) (.sum 13 5 0x104661720b2052822))))))) (.step 37 (.step 17 (.sum 20 11 0x9840c1b02204c2e0243c1b4502f84a7c4000144c0444e5340626846) (.step 20 (.sum 18 14 0x1d140144e05130884a1a118142e0e0a070220f04a140c59018140405009b400) (.sum 19 12 0xd0818420885e1701c3c218a05c12b420003c4c210522f06b420310c12))) (.step 33 (.sum 19 9 0x400422384c3f0c0320b124503e09429130d20d11c12) (.step 36 (.step 21 (.sum 12 2 0x84282a) (.step 34 (.sum 20 12 0xf00420fc26304300b4163e0440fc1002450300481f4320844cc04081b41a) (.step 21 (.step 12 (.step 16 (.sum 21 18 0x38828a640c336130f70c0380401c41e8b2021c0060e00888c450088150e10d07b091324020a2260310204489c8dc12) (.sum 21 18 0x3882821c261ee18299028c20406141e8b2021c0060e00888c4508c0150e10d07b091d84020a2260310204489c8dc12)) (.step 29 (.sum 22 20 0x1510522a40c31709886c300110281443e2c1070c40182c0110b003a3211406302a1610d0868482c10e0b04362c90201644e28901862c12) (.sum 23 17 0xb1414b2e08439b098b221803540a03e87c7ac060e601d0544501cd054220128900240e643239887131502000a2707141a))) (.sum 14 6 0x8108c2630c082a2122408)))) (.sum 20 11 0x404040242e06416124501f04a1184886400404020a44c1a41a46406)))))
  ⟨⟨⟨⟨⟨h,n⟩,⟨a0,⟨w,r⟩⟩⟩,⟨⟨G,B⟩,⟨d2,⟨b6,y⟩⟩⟩⟩,⟨⟨⟨A,a7⟩,⟨a2,⟨v,W⟩⟩⟩,⟨⟨L,J⟩,⟨U,⟨b1,D⟩⟩⟩⟩⟩,⟨⟨⟨⟨t,c⟩,⟨P,⟨a4,E⟩⟩⟩,⟨⟨d0,c3⟩,⟨d6,⟨d1,b9⟩⟩⟩⟩,⟨⟨⟨b2,K⟩,⟨Q,⟨C,b3⟩⟩⟩,⟨⟨x,⟨c8,c5⟩⟩,⟨old62,⟨score62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤4*k-2*l-s+a+d-o-4*(a%2)+17*i-8*b+R+4*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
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
 refine tree63eight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - pa;omega
 ·clear * - pe;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionEight63

section UnitCompanionEight65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65eight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (c1:0≤ -H+e)
 (a1:0≤ a)
 (G:0≤ a-z)
 (V:0≤ z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (a7:0≤ -a-2*d+3*o+i)
 (b4:0≤ g)
 (a9:0≤ yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (L:0≤ 1+4*R-e+π₀)
 (N:0≤ 1+4*T+π₀)
 (J:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b1:0≤ -2*l+4*i+3*m)
 (D:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (a3:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (M:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b3:0≤ -yr∨0≤ -4+yr)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (score62:0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusdynamic11:0≤ (-4)-(4*k-2*l+2*a-2*o-6*z+16*i-8*b+4*H-1*xr)∨0≤ (4*k-2*l+2*a-2*o-6*z+16*i-8*b+4*H-1*xr)-(0))
 (plusdynamic24:0≤ (-2)-(k-2*d+2*i+2*R-2*g+yr)∨0≤ (k-2*d+2*i+2*R-2*g+yr)-(0))
 (plusdynamic26:0≤ (0)-(k-1*a+2*d+z-2*R+2*g-2*m-1*yr)∨0≤ (k-1*a+2*d+z-2*R+2*g-2*m-1*yr)-(2))
 (plusdynamic6:0≤ (-4)-(4*k-4*s-4*z+16*i-8*b+4*H-1*xr)∨0≤ (4*k-4*s-4*z+16*i-8*b+4*H-1*xr)-(0))
 (pluse63:0≤ 4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H)
 (plusnnI:0≤ i)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤4*k-2*l-1*s+2*a-3*d-5*z+17*i-8*b+1*R+1*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf g) (.leaf e)))) (.branch 18 (.branch 16 (.leaf m) (.branch 17 (.leaf π₀) (.leaf xr))) (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_133 (.branch 2 row68_140 row68_7)) (.branch 4 row68_9 (.branch 5 row68_230 row68_8))) (.branch 9 (.branch 7 row68_4 (.branch 8 row68_18 row68_5)) (.branch 10 row68_65 (.branch 11 row68_157 row68_141)))) (.branch 18 (.branch 15 (.branch 13 row68_2 (.branch 14 row68_33 row68_166)) (.branch 16 row68_0 (.branch 17 row68_35 row68_1))) (.branch 21 (.branch 19 row68_211 (.branch 20 row68_288 row68_188)) (.branch 22 row68_158 (.branch 23 row68_195 row68_279))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_85 (.branch 26 row68_239 row68_403)) (.branch 28 row68_311 (.branch 29 row68_143 row68_132))) (.branch 33 (.branch 31 row68_212 (.branch 32 row68_240 row68_86)) (.branch 34 row68_261 (.branch 35 row68_241 row68_268)))) (.branch 42 (.branch 39 (.branch 37 row68_429 (.branch 38 row68_12 row68_16)) (.branch 40 row68_31 (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.add (.sub (.add (.sub (.sub (.add (.sub (.mulL 4 (.var 0)) (.mulL 2 (.var 1))) (.mulL 2 (.var 3))) (.mulL 2 (.var 5))) (.mulL 6 (.var 6))) (.mulL 16 (.var 7))) (.mulL 8 (.var 8))) (.mulL 4 (.var 11))) (.mulL 1 (.var 17))))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.sub (.mulL 4 (.var 0)) (.mulL 2 (.var 1))) (.mulL 2 (.var 3))) (.mulL 2 (.var 5))) (.mulL 6 (.var 6))) (.mulL 16 (.var 7))) (.mulL 8 (.var 8))) (.mulL 4 (.var 11))) (.mulL 1 (.var 17))) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.add (.sub (.add (.add (.sub (.var 0) (.mulL 2 (.var 4))) (.mulL 2 (.var 7))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))) (.var 18)))) (.le (.num 0) (.sub (.add (.sub (.add (.add (.sub (.var 0) (.mulL 2 (.var 4))) (.mulL 2 (.var 7))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))) (.var 18)) (.num 0)))))))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.add (.sub (.add (.add (.sub (.var 0) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.var 6)) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))) (.mulL 2 (.var 15))) (.mulL 1 (.var 18))))) (.le (.num 0) (.sub (.sub (.sub (.add (.sub (.add (.add (.sub (.var 0) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.var 6)) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))) (.mulL 2 (.var 15))) (.mulL 1 (.var 18))) (.num 2))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 4 (.var 2))) (.mulL 4 (.var 6))) (.mulL 16 (.var 7))) (.mulL 8 (.var 8))) (.mulL 4 (.var 11))) (.mulL 1 (.var 17))))) (.le (.num 0) (.sub (.sub (.add (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 4 (.var 2))) (.mulL 4 (.var 6))) (.mulL 16 (.var 7))) (.mulL 8 (.var 8))) (.mulL 4 (.var 11))) (.mulL 1 (.var 17))) (.num 0))))) row68_365)) (.branch 46 row68_6 (.branch 47 row68_329 (.leaf (.lt (.add (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 2 (.var 1))) (.mulL 1 (.var 2))) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 5 (.var 6))) (.mulL 17 (.var 7))) (.mulL 8 (.var 8))) (.mulL 1 (.var 10))) (.mulL 1 (.var 11))) (.num 0)))))))))
  (.step 39 (.step 25 (.step 40 (.step 27 (.step 34 (.sum 17 11 0x31040481818362019070e08088804e08284116848404404) (.sum 15 12 0x68b421420270844187480c86161420482c7048a08140c)) (.sum 18 15 0x3445a34143e04e091206c3a080da0032170b104201107044185f059241289041640c)) (.step 34 (.step 27 (.sum 18 13 0x54185d040340c120d8c032170e0141a1117890444013820508d1684420) (.step 42 (.sum 24 16 0x1e845e05045a38805400085084304e05544809e84400d4401c443e04fc3816603238841c01841a71041613d41022f40c) (.sum 17 16 0x1e0c27040981810367019030e03834245e0822050f11825004e102a5f168c8404c16))) (.sum 18 14 0x3d060440c680c834380d068c45e0a1113c1270138885091168a4061d0813c16))) (.step 40 (.step 25 (.step 33 (.sum 20 17 0x8b418ed4100c42c6543ac8c0c810328141eab0427b41c0c41455c3c86c4cca05008458ebc0643c4844c20) (.step 27 (.step 34 (.sum 16 11 0x8410083620321438241e2844404e0850845a14204404) (.step 20 (.sum 16 13 0xc2c1c3a240c202824244032441e24082044804e105024204c16) (.sum 16 15 0x24102c2c243a240c102814246032641e24082844c04e1850245a34206c16))) (.sum 16 14 0x64102c2c0c3a10364032441e2042143e804e1050845a240624202c16))) (.step 26 (.sum 15 12 0x2830d04061d140c306860c8e11404e20a03161a2d1420) (.step 34 (.step 20 (.sum 16 14 0x6c5a1050804e1044403208280c2624222420441c14166c101c0c4404) (.step 33 (.sum 20 17 0x12418414100943a1640c008280203400c2602032074400e0420743c04c009004e1205045c5a244200f404) (.step 41 (.sum 18 16 0x310618410090e80828080d00c26600c96422110f04c0080138405020148cc5a310808404) (.sum 18 16 0x11041040c020a0203403098803219088204211178643e13002004e28149cc5a090804404)))) (.sum 17 15 0x906048201c2c161d11030206880324211090206089004e10280916888400c16)))) (.step 25 (.step 43 (.step 34 (.sum 18 14 0x41179245a0a141804e11120c8441f0e160320d081641e8106094162504ae410) (.step 20 (.sum 16 11 0xc2c1c3a202824244032441e24082044804e10564c16) (.sum 19 17 0x54181a8203b0b0521d070280e848a80c80a0d2a41e088bc3902074224c04e0b0ac3516842102ac16))) (.sum 17 15 0x6106200648c381a0d410783855245e42092013960a06056822d410196840cc16)) (.step 20 (.step 43 (.step 34 (.sum 20 17 0x50418804100f0280f426660322a42205c38014406641c2845e10844af04e0c850120564145a094481e416) (.sum 17 14 0x48200c2c161d100a0484824264019210704810304480270815848b48c16)) (.step 42 (.sum 18 18 0x29178245a401505050a01380c40210f82c38200c82028090981c20410722416090500c10090301c06) (.step 41 (.sum 18 17 0x1b41875040202809099f0325d0882438090a9041c211787c3c80138a052141504056251693c20) (.sum 17 16 0xa0823030205014262019050e01854841c060a11178687d004e10281e14830a9045a)))) (.step 46 (.step 42 (.sum 16 13 0x140c303234220c38441c245e1c3e804e10503054085c0c204c16) (.sum 18 17 0x845e081728c5a48150405080138943c090e2a0322a0a0ac2645081041c79061e41011030ac00)) (.step 26 (.step 42 (.sum 16 12 0x2034203224220c380c14245e243e804e10504054105c6c16) (.sum 21 18 0xa88bc2a05c6ea2d045160f20a82a050640270f30f02a87043034880190110a8880504442633610485061ba82044408)) (.step 42 (.sum 17 15 0x1917860b85054202840138587c2438081a240c928441c20320c1905828182408) (.sum 18 17 0x3241879040d828080d0dc26d80c864384117884082d0f09c0080138c050581527c5a201713420)))))))) (.step 40 (.step 25 (.step 27 (.step 24 (.sum 16 12 0x4410142c0c3a240c0836403280302412804e105024203416) (.step 24 (.sum 16 12 0x142c0c3a640c0836403240302412844c804e105024203416) (.step 23 (.sum 16 12 0x4410142c0c3a240c08364032802e2412804e105024203416) (.step 34 (.sum 17 11 0x31040481818362019070e08088844c80270414048404404) (.step 23 (.step 24 (.sum 15 12 0x10a0c13a2260844187480c88180c2c28409058e092410) (.step 24 (.sum 16 12 0x1c2c1c3a240c40324830182e2044844cf04e105024062420) (.sum 17 12 0x61d19030306c40324018090490899004e08281101848402416))) (.sum 16 12 0x1c2c1c3a240c4032482e20443412844c604e105024062420)))))) (.sum 17 15 0x916060a1804e4226070e8506c70320a1613080283814180a0a15040a818c406)) (.step 25 (.step 33 (.sum 20 17 0x8b418ed4100c42c6543ac8c0c810328141eab0427b41c0c41455c3c86c4cca05008458ebc0643c4844c20) (.step 27 (.step 24 (.sum 16 12 0x6410242c0c3a083640328030441e1412604e105024203416) (.step 24 (.sum 16 13 0x242c0c3a640c083640326030441e1412844c604e105024203416) (.step 23 (.sum 16 12 0x6410242c0c3a08364032441e802e1412604e105024203416) (.step 34 (.sum 16 11 0x8410083620321438241e2844444c804e085014204404) (.step 23 (.step 24 (.step 20 (.sum 17 15 0x19040187450282a120e0d880645030220f280b8a800844c902704141880c2420) (.sum 15 11 0x81388220c3a106c80c201710282848903a2032400)) (.step 24 (.sum 15 12 0x385850e90192830483c60b8c22444ce09c21412031420) (.sum 17 12 0x61d19030706c40322205500c0883c844ce02704141880c2420))) (.sum 15 12 0x385850e9019241e505c6110a09444c409c21412031420)))))) (.sum 16 14 0x64102c2c0c3a10364032441e2042143e844c804e1050240624202c16))) (.step 23 (.step 26 (.sum 15 12 0x2830d04061d140c306860c8e11402e609c414062c1420) (.step 20 (.sum 16 15 0x4c100c2c0c3a1c0c08280c2640322422441c802e484e1050242024041c16) (.sum 18 15 0x441841040243a210300828080d00c26400c8e422800b84c00521384050210808404))) (.step 33 (.step 34 (.step 20 (.sum 15 18 0x1c28104ee89851204222042287870ea0191028284c908320e2418482dd0422061406) (.step 23 (.sum 17 19 0x3014188982c4a2224201088878643a4019180b830501c2612111108208388418620841031880c1c00) (.step 26 (.sum 17 15 0x110618820243a2206060a0c0681c263019180b83801044c6c271014048b04420) (.step 41 (.sum 16 16 0x341864100c3a182808341c266032582e143c2c00844c484e1050205234202404) (.sum 17 16 0x3208050e8c8181828081a07098c064502e0a1f0f0020898d84e10280814868404404))))) (.sum 16 15 0x34181c2c543a240c140a60421c147044343c2446844c904e3050a4067420)) (.step 26 (.step 23 (.step 27 (.step 41 (.step 24 (.sum 16 16 0x1050504e10420c3e0c3a0836203430328030102e142c34221c2014185410140c) (.step 24 (.sum 13 8 0xa0c40ca84503061e512a0a4c20) (.step 20 (.step 24 (.sum 16 18 0x1050504e844c10420c3e0c3a0836203430322030202e1028142434221c20141864101400) (.step 34 (.sum 19 17 0x44189c820180a032130983630064270e0a20e0c02e30088090f142264604e0a0a010148621014404) (.step 24 (.sum 18 18 0x19060543a240a054241109900324a0c0a41c480b878440d0f0540051132804e0a1406052290188420) (.sum 17 13 0x7418081405098806c70321a11400c0405c3c3c90271c14a080c3c20)))) (.sum 16 14 0x4052484e243c20364032a02e28280c26242424222420441884064c00)))) (.sum 16 13 0x24100c3a540c30340842145e243e844ca04e1050385214581406)) (.sum 17 15 0x5060a8202c2c061d05030406838360e1514108e05c2c3e42264413820a0c406)) (.sum 16 16 0x141854100c2c0c3a140c2034303234221042082e0c3e844c504e10501c202404)) (.step 46 (.step 20 (.step 27 (.step 41 (.step 24 (.sum 17 17 0x30507c27070e8106c18346019600c018580828061329088c840341866081703088083400) (.step 24 (.sum 13 8 0xa0c40ca84503061e512a0a4c20) (.step 23 (.step 24 (.step 42 (.sum 19 16 0x370506f090d81b168300c8380d17a98170343e378000511882265f04e100a438153520302420) (.sum 18 18 0x390626410090e89828090907c26780c8283041070743c25048240081132584e10140e0543d0808404)) (.step 34 (.sum 19 17 0x44189c820180a032130983630064270e0a20e0c02e30088090f142264604e0a0a010148621014404) (.step 24 (.sum 18 18 0x19060543a240a054241109900324a0c0a41c480b878440d0f0540051132804e0a1406052290188420) (.sum 17 13 0x7418081405098806c70321a11400c0405c3c3c90271c14a080c3c20)))) (.step 34 (.sum 18 17 0x4418d90406028190983836600c83c3851070c02e30110243ca1132e04e141404052310814404) (.sum 17 18 0xc830543a481415090884d0032520e4a0b8f088343c0609150028898304e142818149480c8420))))) (.sum 24 18 0x9fc10782c0c0478280be034047c2602303611e03206f04221a45e2d843e02f41217c400024446b6c44cb9b84e54105206a406034448)) (.sum 18 19 0x3418470405c2c070e80c0c160a0183417098a836580c8b042170f8340061133884e0c140505c91018b420)) (.step 42 (.step 23 (.step 27 (.step 34 (.sum 17 15 0xf178e0a9784e6e2603120188cd0441e1f1b0e0c06ce02e3a0e6d04078180c04) (.step 41 (.sum 16 14 0x4052484e243c20364032a02e28280c26242424222420441884064c00) (.sum 17 15 0x50b03874c40c081a0d178887c284412000511a8899404e042820148480c2420))) (.sum 17 19 0x506088203c2c061d09030205008340a130e0d88064704238170f0f84800844c902704141880c2420)) (.sum 17 16 0x3208050e888181828081a07098c064902e0a1f0f0020898984e10280815068404404)) (.sum 18 16 0x49061e410090e8840c1e0a020341f099e0321d0f0bc0081132984e10140e0543d0808404))) (.sum 16 14 0x141844100c3a240c08344042243e1400844c504e1050405d24043c16))))))) (.step 25 (.sum 16 14 0x54183410240c60320c38345e4c12844cc04e10501458340624204c16) (.step 23 (.sum 16 10 0x44182c100c380c40245e802e404e10501c061c20) (.step 34 (.step 25 (.sum 17 14 0x88bcc04e5a2605120a0882c38401909081083c84181e0b0f04a68205404) (.step 20 (.step 27 (.step 43 (.sum 17 17 0x5418f208100a0884c203680190b0e20838345e342271133c09c18560a2c11080e8088416) (.sum 19 17 0x3641814050290984c1b2803225870110704a0a2445e04088211322027160501a0ad11018e2100b416)) (.step 46 (.step 43 (.sum 22 17 0x7b41834904000c3a0f00a03c4261200d8f00323810703d45e066110c444c9241381a8560fd1602805c5dd01844420) (.step 42 (.step 23 (.sum 22 16 0x32d0608040c10a0d801c383910708e45e2f80b82fc3e00c110114460c11326304e17c1507745898d01830420) (.sum 18 17 0x645e09160a0542a13a044c08110543e050e0a032640b828280b098342051070ac10170302404)) (.sum 19 18 0x2620c514102a0505509aa019044386083861178921e1e41280899a41382c2824054050ac21160c20327420))) (.sum 18 17 0xbc18ed0409828270986836980c8843861070745e40112844cec1382458361710c20150105c16))) (.step 46 (.step 42 (.step 23 (.step 27 (.sum 17 15 0xf178e0a9784e6e2603120188cd0441e1f1b0e0c06ce02e3a0e6d04078180c04) (.sum 22 16 0x32d0608040c10a0d801c383910708e45e2f80b82fc3e00c110114460c11326304e17c1507745898d01830420)) (.sum 17 16 0x1206060a0384c60320a1c2107088bcf02e1a1f070020898184e10281815020b81420)) (.sum 18 17 0x1e41879040440c2a0a0ac26a80c8243841070845e250f0ac0081132884e101412054081711420)) (.step 43 (.step 23 (.step 27 (.sum 19 17 0x14418a8820240a04a130d836480643f0e1220e0c45e4805c781104a003844cba09c20140382b04458) (.sum 21 18 0x7e830de4100261d0500a02884c18036280192010702a8bc5002e10c220510001888cc444c8e8270aa158368b02b406)) (.step 26 (.sum 16 17 0x44186410182820341c2660321438245e402e10441c00844c784e1050205c24202404) (.sum 16 16 0x7418241020280834242680321c38445e582e3400844c704e3050205c24062420))) (.sum 15 15 0x190604140c2680649039211243888bc3001427305020ac81722032420))))) (.step 33 (.sum 18 15 0x3e418090b01c3a2010824147d1792844110f0944651133e04e3e1404458f90192420) (.step 25 (.step 20 (.sum 18 17 0x32418100a04424200c82c3821079b45e2a110440015119444cc8138f85011162e406290808416) (.sum 16 16 0x645e24583850c04e444c08441c386032102814241420641ea4184416a4062400)) (.step 26 (.sum 15 15 0x1106120818345064b08861c104248bc30fa226404e20a031612030c20) (.sum 16 16 0x74180c2c08346032642214382042445e143e10441400844c504e305044061420)))))))))
  ⟨⟨⟨⟨⟨n,⟨a0,w⟩⟩,⟨r,⟨c1,a1⟩⟩⟩,⟨⟨G,⟨V,B⟩⟩,⟨d2,⟨b6,y⟩⟩⟩⟩,⟨⟨⟨A,⟨a7,b4⟩⟩,⟨a9,⟨v,W⟩⟩⟩,⟨⟨L,⟨N,J⟩⟩,⟨b1,⟨D,c⟩⟩⟩⟩⟩,⟨⟨⟨⟨a3,⟨S,M⟩⟩,⟨P,⟨a4,E⟩⟩⟩,⟨⟨d0,⟨c3,b2⟩⟩,⟨b3,⟨c5,old62⟩⟩⟩⟩,⟨⟨⟨score62,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusdynamic11,plusdynamic24⟩⟩⟩,⟨⟨plusdynamic26,⟨plusdynamic6,pluse63⟩⟩,⟨plusnnI,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 {flag active:Bool} (det0:BonusSite64 .eight flag active (k+4*H) o l a g yy R T v w fee):
 0≤4*k-2*l-1*s+2*a-3*d-5*(a%2)+17*i-8*b+1*R+1*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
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
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,hz,det⟩:=det0
 rw[show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail64] at det
 obtain ⟨eo,et,_⟩:=det
 have ex63:=r63eight r pr
 refine tree65eight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - ex63;omega
 ·clear * - r0;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionEight65

section UnitCompanionEightPlus66
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66beight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (w:0≤ H)
 (B:0≤ 1-z)
 (y:0≤ k+2*i-m)
 (v:0≤ -l+2*s-o)
 (D:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusnnI:0≤ i):
 0≤7*k-5*l+1*s+2*a+3*d-5*o-4*z+26*i-8*b+1*R+4*H:=by
 by_contra! bad62
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases c5 with c5|c5
  ·linarith only[B,a4,b2,bad62,c5,plusaug30,plusnnI,v,w]
  ·linarith only[D,E,bad62,c5,old62,v,y]
 ·linarith only[B,bad62,old62,plusaug30,v,w]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66beight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤7*k-5*l+1*s+2*a+3*d-5*o-4*(a%2)+26*i-8*b+1*R+4*H:=by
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
 refine tree66beight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r34;omega
 ·clear * - ;omega
 ·clear * - r11;omega
 ·clear * - r45;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r3 r0;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionEightPlus66

section UnitCompanionEight67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67eight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0≤ b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (c1:0≤ -H+e)
 (a1:0≤ a)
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
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (L:0≤ 1+4*R-e+π₀)
 (N:0≤ 1+4*T+π₀)
 (u:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (b1:0≤ -2*l+4*i+3*m)
 (D:0≤ 2*a+2*i+4*R+m)
 (t:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (a3:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (S:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (M:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d7:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (c9:0≤ 17*k-l-20*s+5*a+10*d-3*o-3*z+56*i-8*b+yy+2*R+4*H)
 (K:0≤ 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+yy+4*R+4*H)
 (I:0≤ -R+T∨0≤ -8+R-T)
 (c0:0≤ -i∨0≤ -1+i)
 (b3:0≤ -yr∨0≤ -4+yr)
 (a5:0≤ -d∨0≤ -1+d)
 (c8:0≤ -2*k-4*b+2*xr∨0≤ -4+2*k+4*b-2*xr)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (score62:0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug52:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug77:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug89:0≤ -(xr)+(0)∨0≤ (xr)-(4))
 (pluscut9:0≤ (0)-(4*g-1*xr)∨0≤ (4*g-1*xr)-(4))
 (pluse63:0≤ 4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H)
 (pluse65:0≤ 4*k-2*l-s+2*a-3*d-5*z+17*i-8*b+R+H)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusnnI:0≤ i)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plussu:0≤ s):
 0≤15*k-3*l-13*s+5*a+13*d-7*o-3*z+50*i-24*b+13*yy+3*R+23*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf g) (.leaf e)))) (.branch 18 (.branch 16 (.leaf m) (.branch 17 (.leaf π₀) (.leaf xr))) (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))))))
  (.branch 33 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_27 row68_133) (.branch 3 row68_140 row68_7)) (.branch 6 (.branch 5 row68_9 row68_230) (.branch 7 row68_8 row68_4))) (.branch 12 (.branch 10 (.branch 9 row68_18 row68_5) (.branch 11 row68_65 row68_157)) (.branch 14 (.branch 13 row68_141 row68_2) (.branch 15 row68_3 row68_33)))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 row68_166 row68_0) (.branch 19 row68_35 row68_1)) (.branch 22 (.branch 21 row68_211 row68_288) (.branch 23 row68_441 row68_289))) (.branch 28 (.branch 26 (.branch 25 row68_158 row68_195) (.branch 27 row68_546 row68_279)) (.branch 30 (.branch 29 row68_85 row68_239) (.branch 31 row68_403 (.branch 32 row68_311 row68_143)))))) (.branch 49 (.branch 41 (.branch 37 (.branch 35 (.branch 34 row68_132 row68_212) (.branch 36 row68_240 row68_86)) (.branch 39 (.branch 38 row68_168 row68_312) (.branch 40 row68_458 row68_263))) (.branch 45 (.branch 43 (.branch 42 row68_63 row68_261) (.branch 44 row68_55 row68_290)) (.branch 47 (.branch 46 row68_241 row68_268) (.branch 48 row68_429 row68_323)))) (.branch 57 (.branch 53 (.branch 51 (.branch 50 row68_61 row68_330) (.branch 52 row68_99 row68_12)) (.branch 55 (.branch 54 row68_16 row68_31) (.branch 56 row68_198 row68_78))) (.branch 61 (.branch 59 (.branch 58 row68_366 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.mulL 4 (.var 13)) (.mulL 1 (.var 17))))) (.le (.num 0) (.sub (.sub (.mulL 4 (.var 13)) (.mulL 1 (.var 17))) (.num 4)))))) (.branch 60 row68_365 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 4 (.var 0)) (.mulL 2 (.var 1))) (.var 2)) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.mulL 5 (.var 6))) (.mulL 17 (.var 7))) (.mulL 8 (.var 8))) (.var 10)) (.var 11)))))) (.branch 63 (.branch 62 row68_491 row68_6) (.branch 64 row68_89 (.branch 65 row68_59 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 15 (.var 0)) (.mulL 3 (.var 1))) (.mulL 13 (.var 2))) (.mulL 5 (.var 3))) (.mulL 13 (.var 4))) (.mulL 7 (.var 5))) (.mulL 3 (.var 6))) (.mulL 50 (.var 7))) (.mulL 24 (.var 8))) (.mulL 13 (.var 9))) (.mulL 3 (.var 10))) (.mulL 23 (.var 11))) (.num 0))))))))))
  (.step 58 (.step 44 (.step 45 (.sum 14 4 0x904905a2162400) (.step 51 (.step 42 (.step 54 (.sum 21 14 0x58640244274a110281500582c134820202d0391300a8880745c158334801b0528496e406) (.step 55 (.step 57 (.step 40 (.step 43 (.sum 18 15 0x344090158ac1e1b0884054110800c82091101c5c761994468501b86072090916406) (.step 23 (.sum 21 16 0x960d0c91087d05c590562da111b4152da840074820202d0401606d8880d45c0b2340281b8800e834408) (.step 29 (.sum 19 17 0x2141a228858c0eb602b274225e0a8bd0801a410205a200b05f111d20a1106c240dc051e0f6123a418) (.step 29 (.sum 19 17 0xe41a1d8849c0e91c17550561283d39089a82a7c4200690412168902c1ac44908d02e1c85a0347418) (.sum 20 18 0x1a41a0bc42150502703a1c02e124265b056274222605485420034820485a120581344448468118721740638418))))) (.sum 14 7 0x10505098858900346841b9072)) (.step 29 (.sum 27 15 0x753f0c8daee2107f840e029c89cb3500e8157e0f40c9c220a2b9042a3816007f62e1afe8662d488d4867c1c80a123c1d4fc18) (.step 29 (.sum 18 17 0x9c42a00e9241ed50882c30a0152842005208105a101614444051717066281c90408450907c18) (.step 40 (.sum 23 17 0x6b4424700a09d40e81ea1310341e0d08447ec152382100084820480b03f71109a03307c06c11c0e40191d886204109c24) (.step 23 (.sum 26 18 0x2330c8a5644200610393c20502fe40b93c242630850319984222e48150960420023305821048227c01605c944404e11289c0066cf851a00cc072) (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 61 (.step 26 (.sum 17 12 0x222110142082044261206070c0c0a8805a1a22091a208101834) (.step 63 (.sum 24 19 0x5944205b44e0bcc2a2f203a6254223660540484160804820558581b34440bcc020c30660ed86c00707418007a0bd07e2aa0350bc82c8b0406) (.step 63 (.step 30 (.step 27 (.sum 19 13 0x503c0605cb7088061803c824006c1b17054330406c080f4020d6520307418) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 18 17 0xa43231108e03c1b0a9a03a6908834300d0582482a80d8c0581b0086066871a0607a09020682c))) (.step 27 (.sum 19 16 0xb0789c0e84817274260183c9d0881a4148036168042419848360907a160fc1a0d62a0306418) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 19 18 0x122211703c27855380e890171941e9c8441920bf01b24058838044819b26341207a5c0fc19021181a1382c)))) (.sum 12 2 0x87a87e)))) (.sum 15 15 0x30c8e216c2240a83058641305a28885170c337c6818ede1e86122c06)) (.sum 21 17 0x104820623b0f41ca408d49e0500f6213d00e8c905864c2a0c212341088ac8404841e22e0e2870604f82cc6406)))))))) (.sum 26 16 0x32791083b240e02ad1394afc0c7c830880b2054cc59080285c8219461600fc44c01651100eac5c15ac1983ca86ccc581b8c99074))) (.step 43 (.sum 22 16 0x5d30c8dcc420090383040c74015a224224201502c482211118bb858069129b8066c791a06246a1081d174c18) (.step 56 (.sum 20 17 0x32c3222c421840e0440c6842214054084820a4462005863414340664046a84070050740e4242e40695c18) (.step 40 (.step 41 (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 22 (.sum 22 17 0x7b4424010a20403aa590881c41c03120be20524010280305a1e61600a44c215051164007f01c10002c06909085418) (.step 22 (.sum 22 19 0xf843227910842c286a80eb164221001501c4827341482044603016890058215008c80660481c0100740311e04282c07109202418) (.sum 23 19 0x87f0c8cde210bc4282f00740b907a6d2111780540889055401485e2050bc4460620b45501600922501045c1bc0cc1781d05e016397c18))) (.sum 19 18 0xda1911442240a0c40e8fa13274220e0a8a90801a41440520788c08168802c15066080e0051e01e121b418))) (.step 30 (.step 22 (.sum 24 19 0x41841a4d244245f428a1c03c3c405677742239c05419a42009a4821ce44600385a2e60583f8c1405b44a45f4023d487473940845f02c3f8c18) (.step 22 (.step 57 (.sum 22 19 0x10441a30b108c0c28e600f0e0056ccd0898c054109208c64460061693e05809d12981402ddd1a2418725241d0c082c88501b02418) (.step 26 (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 27 (.sum 21 17 0x28c3207e2104d0a1300740a41e802110f907010904c0036130290301684c8041307209816061090f480c74c18) (.step 27 (.sum 21 17 0xa3c324aa2102d0a0ac074b142202e180b50700e904e003697029059028400b0ea0720223b0051e35c8100b02c) (.sum 21 17 0x58c321fe2104d0a1300740a41e802110f907010904a48360602d0c01604c80454468098391190202605818424))) (.sum 19 19 0x810c942217a0503d850c80f3d01d684221090458161ea0118066368d0e11a9203906476240687a0b0621264418))) (.sum 22 14 0xb120b5046a00416908054069128844460031086403c2d80d024c328890889e41c36b06370406))) (.step 26 (.sum 25 19 0x5799069aaa8851534281e001e5a2815b3bc84485c054104a4110b911813b0b472e05804ba25454d0083da8b8bb08745b2a0422a60d22a60588a9c18) (.sum 22 14 0xb120b5046a00416908054069128844460031086403c2d80d024c328890889e41c36b06370406)))) (.step 55 (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 22 (.step 28 (.sum 19 17 0x244229851000ea801c11056db8440f208a4290405a6982853008783300c782905827092420334c18) (.step 28 (.sum 14 6 0x30a0838300946881b882c) (.step 28 (.sum 23 18 0x6f221111c2811407439a0e086211016054ab48400292090182900b4460600b04470082503315c07400c8f0a6102088c16007424) (.step 28 (.sum 22 18 0x197109434284500e9568388610882c054051208960520591186005850d008940667681b80b0740311e14302c0390902a406) (.sum 12 2 0x83886e))))) (.step 22 (.step 27 (.sum 22 19 0x6cc320271080c40e1410a1e003ae690884c05408920aa003628014826446281008f806604c1d0124781400b01c424b59019acc18) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 23 19 0x50d0c865a2105ac284500750c10882c02a02848255a06c0b11186002c0b54022500cc9751a0090370160740308f016a0b00e212054406))) (.sum 18 19 0x141a19048cc322f108d428680e8e0561907b442230150248219118a058350095468211a83074340b26c18))) (.step 63 (.sum 15 9 0x141a1865014041e403a280451a2038207e) (.step 63 (.step 22 (.sum 23 19 0x37910845028111c281140742090880b02a5e442001490480c14805a23030058223804128198ae03a0064781cd0fca6102088c16007424) (.step 22 (.step 27 (.sum 22 18 0x712084a07e05f1a04005a1a01580644c0811083203c6400ea700360320b00cc2a5790984e4245990883e4107b101870c02) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 19 20 0x478648910ad02816c2813079680ea72110e0540c905d00d83a230405a400b101008b83352468048f0481f8b41607424))) (.sum 19 20 0x6083431048461917442680a09d0a01c1e3403aa00ac31079a211180540890431118b82c2e402448d0111a9381653418))) (.step 28 (.sum 22 19 0x46c320351082c40e0bc1404683ca680ea6b426f000e2224221981502a4820cd1181a05a2350088d0662341b8064780fd0938c406) (.step 28 (.sum 12 3 0xc0e83887e) (.step 28 (.step 57 (.step 22 (.sum 14 10 0x3108c2820e105a3050c0281fa40820b0c18) (.step 22 (.sum 15 9 0xc2840b4500aa34206e40e501f84162418) (.sum 19 20 0x6083431048461917442680a09d0a01c1e3403aa00ac31079a211180540890431118b82c2e402448d0111a9381653418))) (.sum 21 19 0x1a30c905884a80502b01e5700e96884d864220602a0792080c88c178585620100819a448d47e0722c03a0a91d89c0fc12c18)) (.step 28 (.step 27 (.sum 18 19 0x5c3207108e0500e0f2103a4d098a8386908850540920b0036701482c460c1687402181983c24a10182418) (.step 27 (.sum 14 8 0x30c8c4220e0836414905a81fa408) (.sum 14 6 0x30c8c4220d905a81fa408))) (.sum 12 2 0x83886e))))))))) (.sum 18 15 0xec420f041dc0c6308bc4200920920521c1601c4c1c19bc06e3c1d014784d0202c24)))) (.step 29 (.sum 12 2 0x83a870) (.step 29 (.sum 18 16 0x110484c32051080c0e4c141c83a4d0987856c10881c82041606066811a84c247b0184c18) (.step 26 (.step 30 (.sum 19 18 0x120d154324488470141c01e3403aa084cd10881e180a0540890415118302d18058688d0381d162040a834) (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.sum 21 19 0xe90c9148844840e280281380f037855c803ad52130d103270844184823302c2df00a298d0a846a2403a0780d03705848424) (.sum 21 17 0x15482e6235015188fc0a93005002e250fd119300747202c3921542f0887883c4241c6ee0c01b0584781dc7c06)))) (.step 30 (.sum 22 14 0xb120b5046a00416908054069128844460031086403c2d80d024c328890889e41c36b06370406) (.sum 22 17 0xd841a27d10801c0e12a0f02440c6f815999c223181502148218d1189f05804f1289540282d1a18d03406701942c18))))))))) (.step 30 (.step 55 (.step 41 (.step 56 (.sum 23 15 0xbb30c8f6a2106341e958844a650702e2414b60520640b4750161e260a30a06ec280e00411785a2126b1418) (.step 57 (.step 22 (.sum 25 17 0x2d144221521404500f007882073c42204e241417014855d0b00b044c0cd20010a90080080cc60406e1c603801141d0854058124424) (.step 22 (.sum 15 9 0xc28a0a44162200140240dc81c84162418) (.sum 20 17 0x8c4208c28034100541e1742201c300248282852198580344c4e40008c020586622070220720882c15c18))) (.step 40 (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 22 (.sum 26 16 0x24b510821c40e00f11391ae42815200e8038c1e429b088387c1c039320a5e005246b90282760580247171b9006e35b81c91ae02c) (.step 22 (.sum 21 17 0x8fc32326210850a2100740e41eec2111c9070209054005221205020168a00b0210720423b0840b04084913c18) (.sum 22 17 0x7dc321cf108474284700e81d41014107a2d422219070154825741484740a1401604707205d1d84702c0450910bc18))) (.sum 22 17 0x11ec3230f1091c0508e00e83a4104710981241e88908a384204310702a482ae8148a005811c1c82e4760890911ec18))) (.step 54 (.step 42 (.step 26 (.sum 17 12 0x222110142082044261206070c0c0a8805a1a22091a208101834) (.step 63 (.sum 28 15 0x184a4323c24442027044e9c8c03c935e42203c7430239f4160c08482082505a12b0858069a44c3224066580e06c4ac20744fa207e) (.step 63 (.step 48 (.step 50 (.sum 22 15 0x24828d81909005a1781500644c0bd1104844205f0c82f4240510881141e05f0592c4104290292c402) (.step 50 (.sum 12 2 0x864866) (.sum 22 16 0x331108dd4042e5079ee4220bd0c13b41c0a120b06052054168c185806913016400374183740646e80d16a418))) (.step 48 (.sum 25 17 0x153c321b92211a6814032007869a42644421104210c04f08380b048284682900101686a00b006844a299c3001001c869a0fc0c8034) (.step 48 (.sum 20 15 0x5cc32664422403cb5404f742217c302f41c14482ce0526505a338580d44cb5060aa06c12034) (.sum 19 15 0x520938301905a5e0a97c1481a2617c44198845e0d4be120a4221183c3f062fa082740a)))) (.sum 25 15 0x4670c87b288409c03c7fba11140815023382c32741c0a424163bc148f640b40b144c140a220a601b05a88ed8ef07e)))) (.step 23 (.sum 22 17 0x53c32373109080505b00f08402e42109a224220a50581a41c0b120a680520041689a058069128e806c2101d02ac18) (.sum 22 15 0xf8c323531086403c16c0ba224221481509e41c0b120b500520a51180105a3501601a44a081019aec18))) (.sum 12 2 0x85286c))))) (.step 50 (.sum 12 3 0x852c02864) (.step 50 (.sum 12 2 0x864866) (.step 40 (.step 63 (.sum 20 15 0xfc322e4420840e8203c5b422044301bc160748228052100580d45c270663c0744407e24408) (.step 63 (.step 42 (.step 29 (.sum 24 16 0x14844202044e36b03a14241e3884222a105421b41c048482098052054058150c44a410641e807403647614307e09cc24) (.step 29 (.sum 19 17 0x9c425007449079aa1102c30500a85d0700a410105a080b0511100a2e50064140e8410208a1207c18) (.sum 23 17 0x6b4424700a09d40e81ea1310341e0d08447ec1509a20e0084820f80a40901607ee226a806411c0e80191d886204109c24))) (.step 26 (.step 29 (.sum 20 17 0x1ac3215c420d03c3103a344220c0541241c044823105206446930644846a2b074034760607e064081ac18) (.step 29 (.step 22 (.sum 19 18 0xca2119c2824078b7088402a0441c079040214822230205a100b067008362e66064400e84c1f8d2041982c) (.step 22 (.step 27 (.sum 20 19 0x17c32074420d4280903c4e03a8f422110541c41c05482780361a05208c460785a1a402068740d02c06c24574064bc18) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 20 19 0x35c32254420d4280903c4e03a8f422110541c41c054826983608c460785a1e0581a4023d46806874214080d02c06c24))) (.sum 23 19 0x610486ae191f844233d8501900e8e22110a805403890543a1482a22309005801889467b00a9503210c8665a00e9661020adc1a19e82c))) (.sum 19 18 0x6209264322e88470142101d264266884428150d20e044820a88c4e162a03242468248d41c1d03a1226418))) (.sum 22 14 0xb120b5046a00416908054069128844460031086403c2d80d024c328890889e41c36b06370406))) (.step 42 (.sum 23 15 0x2170c8ce22106141e42c0a82170580124133805a03489842d1105020001406601c8d1ae01fb552040f7424) (.step 27 (.step 23 (.step 22 (.sum 23 18 0x6e62104ac0e2018507400f111211108054058904d400d8598290844460050b4069128806014020640300cc6da1d026c3f10082c) (.step 22 (.sum 21 18 0x208642bc42066141900f08405d114221b20e05920b5006c190520042d03512832804f60642b43a0320b21680c42418) (.sum 24 19 0xbfc3208ac4211142819003c0b602e8884222b405416741c0b0482d4003611105215a44600405a06844a11140211107411102cb9e4062e1c18))) (.sum 22 14 0x930c800c421900f05b02e889088520542790702c482d400d8294460041681a44adc1018dac18)) (.step 27 (.sum 14 9 0xc323108836414885a819087441fa408) (.sum 14 6 0x30c8c4220d905a81fa408)))))) (.step 61 (.step 63 (.sum 20 15 0xfc322e4420840e8203c5b422044301bc160748228052100580d45c270663c0744407e24408) (.step 63 (.step 26 (.step 23 (.sum 24 17 0x27ac325eb4427e005079a03c2d602e7e0426bbb4220ab41c0f248248e05808f44aeaa4682ba07400b07a13607e4b94080d3834) (.sum 21 17 0x34c3244a21290141ac0784202e522134450882c9046005806a2500c19a288d02846a2903a0041e8d68103d834)) (.step 27 (.step 29 (.sum 18 14 0x920854629414a603ac00d81c3219091a42235071e41873050640e05032e406) (.step 29 (.sum 21 17 0x2cc320962126014010078e403a4c2136010882282c4a41c062413f00d8120b0130741203d0910919480c1bc18) (.sum 17 14 0xe078d03a6a133508838600c161a0e0520b006c3052183d080d6e80c2418))) (.step 27 (.sum 25 17 0x12bc321a92211ae81403200786ba42644421104210c04f08380b0482285c1b00101686a00b006844a84ea340d741f8190068080406) (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 23 (.sum 22 17 0x3bc422501406302e3b3040944261bf03199c222590809c41c0852087705a04f1295c4689f11a84b03469f0184b418) (.step 48 (.sum 20 16 0x2f4421782e3f4043641e7bc2256c1c0a482568362f05806c4c3f060fc064b1c680a87a6683410406) (.step 48 (.sum 14 7 0x205030a8c028181c6881b882c) (.step 48 (.step 29 (.sum 23 16 0x2028643a71082da0700844e47c0748690881260b0d941c05490494414b5d03230046a3a60e808c1e81b2120dcc18) (.step 29 (.sum 21 19 0x1850c88a88498050132153900e9608098042207a0b13907018904140361ec2c358180548d40f0747d03d0101f84c05824424) (.sum 18 17 0xa43231108e03c1b0a9a03a8f011a4220d0c0341619070248208148c058a8183007a09020682c))) (.sum 12 4 0xc10836c02860))))) (.step 29 (.sum 23 16 0x2028643a71082da0700844e47c0748690881260b0d941c05490494414b5d03230046a3a60e808c1e81b2120dcc18) (.step 29 (.sum 18 17 0x4442981409c2a4c0e8d4101907a04220d0701482201689c62351a1846a260b034241d0193418) (.sum 20 18 0x4c1a29c42b405043c2a5a03a1d41e414222cc16054820505a1c0583c4681607401478344084382c0d4245ac18)))))))) (.sum 12 2 0x87a87e))) (.step 42 (.sum 23 15 0x2170c8ce22106141e42c0a82170580124133805a03489842d1105020001406601c8d1ae01eb552040f7424) (.step 26 (.step 23 (.sum 24 18 0x388c32741c4200cc0e86b050ac303c2a382e86b426d54c2212b054113482095c4652d0580a2c4a04d866d36c6842907477dc0812d834) (.sum 21 17 0x14121a619225109480a0d603c2101729109a22844164823002c035128060cd14468142351481d0d68103d834)) (.sum 22 14 0xb120b5046a00416908054069128844460031086403c2d80d024c328890889e41c36b06370406)))))))) (.sum 29 16 0x37a662101079139c0f007913f34220115e180c4df0582c349040d7185a19f482c01d05130556a82811a845c1e130333b9981b8d2ab0e81686480)) (.step 41 (.step 57 (.step 42 (.step 63 (.sum 27 16 0x4be88401251381232080795422078c0a80f1908005c241426d05216f70b005e91300f1a22310c400096a0cc48e41c82b183f170a480) (.step 63 (.sum 25 17 0x681c420abc1e02cb04088183cf18c220396182af01504a5838147482eb3c290abd028d030b0182c4c2af2221dc900055e0fc6cbc24) (.sum 13 6 0x20a485a60a21ca0fcc18))) (.step 56 (.sum 19 17 0x1f4322e88431038120634422140a8690702241200520a88c60161b20a42070090e40a1d03a1255418) (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 22 (.sum 22 17 0x7b4424010a20403aa590881c41c03120be20524010280305a1e61600a44c215051164007f01c10002c06909085418) (.step 22 (.sum 15 11 0x30a101d2422a0a44162200140240e081c84162418) (.sum 20 17 0x8c4208c28034100541e1742201c300248282852198580344c4e40008c020586622070220720882c15c18))) (.sum 22 19 0x1744207c0f10203a4090980e40c0d10880a05401120a3e0520151180605a1ae1601f4145390003e402090198c00702bc1c807424))))) (.step 54 (.step 42 (.step 48 (.sum 24 17 0x2d644209803c00f410194c1e734c220984304c0054135c1c099c8290705223e05809744c260444016c5c13006013007224f424) (.step 48 (.sum 22 18 0x2cd0c91d4420d10381a03cad1088784303401508c41c0e12083e0520721602044c1a11100444a0d100a01060eb81b201072) (.step 48 (.sum 22 17 0x634326611084840e31c0f3dc4222990c12005414120a3a0523341688e8580d1130904446381808a066e981b146074) (.sum 24 16 0x116c424dc41006141e216054085c1600248293605249440a11685801a44c10b4444fa4004940600140660f742440ec18)))) (.step 29 (.sum 21 15 0x83208ea8f92d072d8235041178038b896c42ce01d29b0cb4d84417c1e6460e29b060a08206740c) (.step 29 (.step 22 (.sum 21 16 0x44a210910380889c9e4282001d1890300183d2cc221fe0e04b20a240a49e40a1502c04f1717c0e49e02c) (.step 22 (.sum 21 17 0x8fc32326210850a2100740e41eec2111c9070209054005221205020168a00b0210720423b0840b04084913c18) (.sum 22 17 0x7dc321cf108474284700e81d41014107a2d422219070154825741484740a1401604707205d1d84702c0450910bc18))) (.sum 18 18 0x250c8bc4219038683c840ea142605031a422141502482581482c4622160d402381b060740f0902c18)))) (.sum 12 2 0x85286c))) (.step 50 (.sum 12 3 0x852c02864) (.step 50 (.sum 12 2 0x864866) (.step 61 (.step 40 (.step 29 (.sum 23 16 0x2028643a71082da0700844e47c0748690881260b0d941c05490494414b5d03230046a3a60e808c1e81b2120dcc18) (.step 29 (.step 22 (.sum 22 18 0xf0c8584420490380244e1970a03a03a0f70308642200f0581941c019208ae05205416065c02828190860743790206582c) (.step 22 (.sum 22 18 0x14b0c8d844204d0a09e83c2600e80a41e40108808482d8c1483005858d0084c0643fc199500740601eaa840804c0b018424) (.sum 21 18 0x498646c44209a1412a0f0980741841e4021101120b500a41805854201130190ec0cca80740603d551020260580c424))) (.sum 21 18 0xa58648c4422602814a0f1300744c4260520f1a108810905750521802c295009c80c8670665c03a0601eaf081018424))) (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 29 (.sum 23 16 0x2028643a71082da0700844e47c0748690881260b0d941c05490494414b5d03230046a3a60e808c1e81b2120dcc18) (.step 29 (.sum 22 18 0x14b0c8d844204d0a09e83c2600e80a41e40108808482d8c1483005858d0084c0643fc199500740601eaa840804c0b018424) (.sum 21 18 0x248645844203a07009138910780ec2a1d01d1310880782c06482984290541613f804780664303a02c1e9bc8100e82c))) (.step 29 (.sum 23 16 0x2028643a71082da0700844e47c0748690881260b0d941c05490494414b5d03230046a3a60e808c1e81b2120dcc18) (.step 29 (.sum 18 17 0x4442981409c2a4c0e8d4101907a04220d0701482201689c62351a1846a260b034241d0193418) (.sum 20 18 0x4c1a29c42b405043c2a5a03a1d41e414222cc16054820505a1c0583c4681607401478344084382c0d4245ac18)))))) (.sum 15 10 0x61914421078c14882d140220cc41d103d4408)))))))) (.step 45 (.step 54 (.step 30 (.step 42 (.sum 21 13 0x703c032203690882c890070541820e045208180b40344c01e226001b03b84951406) (.step 23 (.step 22 (.sum 22 18 0x1fb1089e4286500f222422390152724200b12087244603e168170580691289e402db41b13a8743951f00345e2780b15d406) (.step 22 (.sum 26 19 0x25844206f30a0b3603c11240b97764220ab81504dc4200d450701e4482055d11811e44a0de500a44606c12c01d036b47c00091781bc82c71d10186f2418) (.sum 25 19 0x2104822285019003c05b01700d51011108442b40540b3a0e02c12082b488c0bd858034225044500a06c0d8111074207a3e04440b1d3880c222418))) (.sum 22 15 0x14120c80f02d82e049101114220a41504f41c05920814c460481600d44a7c01b04947c8050185b418))) (.step 42 (.sum 24 16 0x1540e00a83c02744085a422003c3008f4480540541b641c0aa48201540a04e05a04844c02a444db006c14a424d2a406) (.step 61 (.step 29 (.sum 22 16 0xe10390403a07710104422090152fe4201d1070144820491190385a5341b0c88746f81ea9147c01d17a03406) (.step 29 (.step 22 (.sum 20 18 0x134284203a05c40764220a054d04201a41c04482054464185a134026006c368748f07aa247c1302c0742472406) (.step 22 (.sum 20 19 0x9c280d03c4203a02440764220a0541242004482054462505a2d4026006c210745607a8347c0982c074246440619418) (.sum 21 19 0x1090a0490788403a04e2004507b36844840540b241109118fa0b40744a45a017601b0d40e91907ad223e1080b3fa80c5fc18))) (.sum 20 17 0x340e0183c0c03a0c426024407a42200c301641c0a4820405a0844c03402b006c0b07a0e47c15424ce406))) (.step 51 (.step 29 (.sum 23 16 0x1f00740ad101d32110340545d08401292080d2230cc05a0510b0071129100333a206c18e0e81891e0cd23e664406) (.step 29 (.step 22 (.sum 27 18 0x2f42140eb003a9644844085015196a21004ce482021488c318416803642c020444a0bd080470a01999520360d3a07406dc8f004591782f4016573a406) (.step 22 (.sum 27 19 0x92f0a085601d03d144071c684406c0150174210032e48201b088c18041680b1c2c011f44a092e80439a019953b836012607402e68bc092e0b22e0203092e418) (.sum 25 19 0x7b90a07b807415d44003220f38210887b80a80ce4820f722307621600948941ee40215a03359c81b01ee0e803e4764a823e07b80b2b1880c3dc418))) (.sum 24 18 0x3483c1ec03a1ec42601f44097f422011c300480540c248202444603e05a05b44c0694023f80662004688c806c0d247826907afac406))) (.step 41 (.step 23 (.step 29 (.sum 22 16 0xe10390403a07710104422090152fe4201d1070144820491182485a1be1630b06c3221d29147c01d17a03406) (.step 29 (.step 22 (.sum 22 18 0x1290a10403a05310208422090153224201d1070144820491180885a1e41604a402cc41b0d18747f51f00745e1280b1df406) (.step 22 (.sum 22 19 0x254280e60f10403a821088240540f90800141c05120812446022168418582f500a5306c22e1d19247c01d1782502c6350185ac18) (.sum 24 19 0x604120fb4280a683c19003a02202e02cc4071042225c05407048212e44611e85803044a248402d7a06c1e407472247c0fb02c9d240614fc18))) (.sum 22 17 0x5c320220f05403a151099484220050c0100542b50701a4821f414808446029128114024401b0224782381ea02406))) (.sum 21 17 0x1f4421641e07c0bad28440c0542ca0e0752080c88c0e85a0822516500ae00d84c8740ca3c1641eb6c80c11c18)) (.step 50 (.sum 12 3 0x852c02864) (.step 50 (.sum 12 2 0x864866) (.step 23 (.step 29 (.sum 22 16 0xe10390403a07710104422090152fe4201d1070144820491182485a1be1630b06c3221d29147c01d17a03406) (.step 29 (.step 22 (.sum 22 18 0x1290a10403a05310208422090153224201d1070144820491180885a1e41604a402cc41b0d18747f51f00745e1280b1df406) (.step 22 (.sum 19 18 0x32090944207850380f0e01d0502e6c8440920a98290a85846804b019078335a06c4e0e80e0b00a120a406) (.sum 24 19 0x604120fb4280a683c19003a02202e02cc4071042225c05407048212e44611e85803044a248402d7a06c1e407472247c0fb02c9d240614fc18))) (.sum 18 16 0x1d039c03a140b9c42607101a42235070248218148085a06161e064d81b00874050934406))) (.sum 21 17 0x1f4421641e07c0bad28440c0542ca0e0752080c88c0e85a0822516500ae00d84c8740ca3c1641eb6c80c11c18))))))))) (.step 26 (.step 23 (.step 51 (.step 43 (.sum 20 15 0x6b4120cc0e2102e054403205688c22c64200b4823b85a06c4a4d066d446a6b06c31874f0c06) (.step 42 (.step 29 (.sum 23 16 0x5d884005038ab01d1260563408441a0152012100204821130b40d1110560330b046a2ac0d839a1d02523c1dc406) (.step 29 (.sum 19 16 0x388240b108681d0982e0683c69088682a534200290432168362209866308d4701b08c3a0d406) (.step 22 (.sum 20 18 0x3e41200c280bc2a2e03a014400205634422ba420044822505a00c02160663046a3e86c23074064760c02c48406) (.step 22 (.sum 24 20 0xf1c4202f40e082c2a20a03a0f302e256422202054b2242002e48209085a101444082c0219d0661f046a08286c27387404c4780ae03408282c010406) (.sum 21 18 0x1e282413c2a4101d0780b86884c07c400220f20908b708400a48234c2d0c6199e08d4f106c2d43a0340d02705904406))))) (.step 40 (.step 29 (.sum 18 16 0x55048240e300e81c4035088205491080148205118c85a20199046a841b09874051e1c406) (.step 29 (.step 22 (.sum 18 18 0x550484428300e80c40650882054a1080148205118b85a110088066411a9906c2a1d01478100b18406) (.step 22 (.sum 20 19 0x5641209c284203a0f440764220a0541242004482054462505a134021a0666046a6906c070740982c074249840626418) (.sum 21 19 0x25d048548503203a0a220389088a80a80e482152231161680c8942a4020f8334811a9820d81d8740441a0a80b2e880c3ac18))) (.sum 19 17 0x2b4121c0a0840e89a1307c4034844141515210024820588c4a16868333046a560d80e1d01e124c406))) (.step 29 (.sum 18 16 0x55048240e300e81c4035088205491080148205118c85a20199046a841b09874051e1c406) (.step 29 (.sum 19 15 0x70c85a072b050540741e0b95a1300c40a28444f0701a410105a908d4070923a0301c18) (.step 22 (.sum 20 18 0x3e41200c280bc2a2e03a014400205634422ba420044822505a00c02160663046a3e86c23074064760c02c48406) (.step 22 (.step 27 (.sum 21 15 0xdb038100a0d803a1401738109813880e9c226c21004920ae806c1305a006251f81980e8f1bac06) (.step 27 (.sum 22 20 0x1311081840e5601400244e1ad0a85403a28903066422030152a8420021209ac03608b02806446123008260662111a8980741770206b02c) (.sum 20 19 0x34121d40e040501dc2a7203a1502e05440754227242009482760360a05a1dc023f066c046a2086c034781d82ce0406))) (.sum 22 17 0xfc1a28510ab00503370a88603a07d079864220430c2f442004f0581e48208d1716046a5081d00b47824c0d0cd82c)))))))) (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.sum 12 2 0x864866) (.step 40 (.step 29 (.sum 20 15 0x3141201c320b40e2e03a344221741c044822405a8e0643046a5f06c24074064760083444406) (.step 29 (.step 22 (.sum 23 17 0xc0c120af88418b0384b6140d003a04805c6810883220e0104821090b425b00a6703215646a2920d84ce1d00122f09682c) (.step 22 (.sum 19 18 0x1820903c2838074140b82a20364221a83809208a82d07402580c8c11a9b8360b074070580509212030e418) (.sum 19 17 0x2b412178844f0a0d01d0602e0c83cd108812411285a27805c819004333046a7d0d8a61d0681a1382c))) (.sum 18 16 0x610487050380e8282e1d0982c40350886c1c05208a85a90191846a601b05874030921406))) (.step 22 (.sum 22 17 0xd44212814012c2a0140b88d4100030318d42229d0702048204d130680642371a14846a0681d02447804a0b23c406) (.step 22 (.step 30 (.sum 23 19 0x110486122117005047007807f0a8840170f24268888442110702c24103444a03f804cc01935023502386c3080e80a80d00fc163dc406) (.step 29 (.sum 20 15 0x3141201c320b40e2e03a344221741c044822405a8e0643046a5f06c24074064760083444406) (.step 29 (.sum 19 15 0x70c85a072b050540741e0b95a1300c40a28444f0701a410105a908d4070923a0301c18) (.sum 23 19 0x3931081da0700a0501dc0780ef0a87201d02a02e1d484404920808c2d217c021bc0c8578198c023541186c3b50e80191e0fd20403b82c)))) (.sum 22 18 0x28f10801c0eb28140b2c2a0dc0b82440c6670881643008520813c4aba0190168660911a27c46a51c1d08d0342ca0b007c06))))))) (.step 40 (.step 29 (.sum 20 16 0x344120b40e2e03a01c40344228842000c161741c044822585a00c143046a6206c22874064764a406) (.step 29 (.step 27 (.sum 22 16 0x610486403a1500b828440711089504202490701c482d580d8458580311292e06c0ec1d011034ba101875418) (.step 27 (.sum 21 16 0x886091080e84205c174400460f33708b1884045c1c05a411080d9010b403c4a762354421b0a50e947c06) (.sum 21 16 0x466091080e84205c174400460f3370890884045c1c05a411080d87d0b403c4a762352321b0210e947c06))) (.sum 19 17 0x2b4121c0a0680e830170c4260a88069089f2100d41c049044a16982352b06c110e80a0d2120304c18))) (.step 30 (.step 29 (.sum 20 16 0x344120b40e2e03a01c40344228842000c161741c044822585a00c143046a6206c22874064764a406) (.step 29 (.sum 23 17 0x1941201b86408110835a0727405012c0788f00e8420172744268f084434d0701624142046a0320d81001d02e41a374406) (.sum 21 17 0x8c120c2210a0140ab0782283a15c1712b0996b844704200f60e03b2080e8952446a044360c01d03a068cac06))) (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 29 (.sum 21 15 0x47209448d4508640322f043170300a07003a0c21338f0880783c3f4181fa0a079040508194c406) (.step 29 (.sum 27 17 0xaf41207e786403691082ac20721ae0504e5807409440b90d721345f242204bc9043cc4191b61a3501b407400328bc0b720d0219a123229406) (.step 22 (.sum 20 16 0x3f4120bc2a2e03a01c4000c1e34422b8420044822585a178643046a3f06c22874064760b82c4a406) (.step 22 (.step 27 (.sum 24 17 0x53c0e02c05001f03c09d02e02c426545c2206e4827c4036050c4c03e4020fc06403e06c00147801083405ac2489f4060e9c18) (.step 27 (.sum 21 19 0x791080c81c7e050132150680e80205c4040c0d21100b0c2188400248250c1b0610281c8040d064182350f01d0648102602c) (.step 48 (.sum 20 19 0x1241203c42200501bc2a4e03a1202e09c044e42270420064825683625060270649046a1206c07074078341b82c7c406) (.step 48 (.sum 18 18 0x9208486cc11a8d0642e1806050700e9e0360b0c0882c230a8142469089c42019038440cb90188c02) (.step 48 (.sum 21 17 0x1d40e040280160f077854e603a18602411088e8840144821e81b1dc181480c8f046a0f23c0460d077059ae406) (.sum 12 4 0xc10836c02860)))))) (.sum 22 17 0xfc1a28510ab00503370a88603a07d079864220430c2f442004f0581e48208d1716046a5081d00b47824c0d0cd82c))))) (.step 42 (.sum 21 17 0x3144205e0715c0b80281888c223602a0d1070169040585a1b22201b12ba00c8014686a23519e1d07406818c06) (.step 29 (.sum 20 15 0x3141201c320b40e2e03a344221741c044822405a8e0643046a5f06c24074064760083444406) (.step 29 (.sum 27 17 0xaf41207e786403691082ac20721ae0504e5807409440b90d721345f24221e628380979209b61a3501b407400328bc0b720d0219a123229406) (.step 22 (.sum 19 17 0x4482c08d4231a1c0320a054400a01511a101d0982c13854f10983a1234422348383103846065c406) (.step 22 (.step 27 (.sum 22 19 0x20c42159038040501380f13803a0ae0b93c4264e10883905406120a400360731180705a2710089c06c1201d00183469901804c18) (.step 27 (.sum 20 16 0x1040e130504503a1502e584260e40c5a4222ac1c074822a0360144a0ec626f0640e468a046a9c406) (.sum 20 19 0xa4421740e1783c16c2a5a03a0a82e5b42211054074825783608c460385a45c02a046a4586c17874014781682c78406))) (.sum 22 17 0xfc1a28510ab00503370a88603a07d079864220430c2f442004f0581e48208d1716046a5081d00b47824c0d0cd82c))))))))))) (.step 23 (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 42 (.step 29 (.sum 20 16 0x344120b40e2e03a01c40344228842000c161741c044822585a00c143046a6206c22874064764a406) (.step 29 (.sum 19 16 0x388240b108681d0982e0683c69088682a534200290432168362209864308d4701b08c3a0d406) (.step 22 (.sum 20 16 0x3f4120bc2a2e03a01c4000c1e34422b8420044822585a178643046a3f06c22874064760b82c4a406) (.step 22 (.sum 22 20 0xa31080540e0af0a8ae03a1bc0b8d04224181529a4200412083f85a20d1102bc0226c1907046a0ae1b0908740891e0ae0350ae0b0ac406) (.sum 19 19 0xc90481e151a03a0e05c3109822201a422040a91908012411605a028882619182353206c1c0e81c0d41c163e406))))) (.sum 22 17 0x164120970381902e03b10199c22250150964200852084a44607416813c4a2701927c46a0581b095034b3f01895418)) (.sum 20 16 0x2041207c420cc0e2102e88c223441c0b4821605a06c4ac6064d446a2006c2507419034bec0619418))) (.step 30 (.step 43 (.sum 22 15 0x15a4120c80f04202e0ff100b6056445088aa41c059208ac85a035129a846a5681b02d8742100d6b7406) (.step 27 (.sum 20 14 0xac121203c1782e074407bc2217c1c0a482d80360705806c4c2686c0e835e840620c18) (.step 27 (.sum 22 16 0x2c104815c420c80f04202e27815911422aa1080164822a80d85785a035129a846a2c01b0828740980d163406) (.step 29 (.sum 22 15 0x15441203b1086403c4600e8a805647908b36420059208c985a48d1aa2d06c39a1d00647802517969406) (.step 29 (.sum 21 16 0x466091080e84205c174400460f3370890884045c1c05a411080d87d0b403c4a762352321b0210e947c06) (.step 22 (.sum 21 19 0x23d0480585010c2a2101d0140b80b8803442289210069070089044185a016011811a9230d8368740501a84c0b00e84872406) (.step 22 (.sum 18 17 0x16412380f06c2a680e8602e11101a422190702482680d8805a1b00b046a721b0c0351a0b3e406) (.sum 19 19 0xad0483a1403c2a34074180b8621307c40348440b070124107036250b41d00982353206c070e8680d454164c406)))))))) (.step 27 (.sum 23 16 0x14f88406b0386f81e07f02ec1d8441f920bde01b03f05a0af8986f9008df03618e0740568f007c0d426e1272b406) (.step 27 (.sum 21 16 0x39a090330384205c09440446113a1080688380b4821d01b0fe1680d894d446a398360b61d01006b00c06) (.step 29 (.sum 20 16 0x344120b40e2e03a01c40344228842000c161741c044822585a00c143046a6206c22874064764a406) (.step 29 (.sum 21 16 0x466091080e84205c174400460f3370890884045c1c05a411080d87d0b403c4a762352321b0210e947c06) (.step 22 (.sum 21 19 0x23d0480585010c2a2101d0140b80b8803442289210069070089044185a016011811a9230d8368740501a84c0b00e84872406) (.step 22 (.step 51 (.step 42 (.step 48 (.sum 21 19 0x160f05d854ba03a0201703f101a08445c420082412220d83e0b422c020b8301f8199a08d42286c0b23c0740d45d05998406) (.step 48 (.sum 20 19 0x3b4120540e0bc2a2e03a05440344229c420044822905a0bc0227060230663046a4686c1f07406478070350b82c6a406) (.step 48 (.sum 23 18 0xda0702c03c149854a480e84860200f4406188442001501e24101e05a080888634180f28331d046a0f48f03640d452416526406) (.sum 12 4 0xc10836c02860)))) (.sum 21 17 0x2244200a070d00f030819114224202a0592088488c0585806a251a100b7c8d46606c2783a1d00d26280c40418)) (.sum 20 18 0x14121d4420740e2103c06c2a1a03a0602e1a422024820105a48c02350663046a8f86c3b07446408050350682c)) (.sum 19 19 0xad0483a1403c2a34074180b8621307c40348440b070124107036250b41d00982353206c070e8680d454164c406))))))))))) (.step 54 (.sum 14 4 0x904105a216206c) (.step 26 (.step 40 (.step 30 (.step 29 (.sum 19 16 0x4884380f1301d1a422b484019058320e02482060b43e160320a6e46ac80d8801d0321226406) (.step 29 (.step 23 (.step 43 (.sum 20 15 0x1a03a0602e084401a0560641e34422584202041c024820305a148588246a5206c160744e406) (.step 42 (.sum 21 16 0xc2210680e84c05c260560320f0d1088800a9184200124100c168090b020444212351101b06c0e832408) (.step 22 (.sum 18 18 0xf1088428280f0d03a0c159a42218153a4200520834460616868582100b246a881b12874200b09406) (.step 22 (.sum 21 19 0x830a0740789c03a06817061102708442e05418a0e0312082e88c1205a1702c10500bb08d4f906c0d03a0820b2e880c82418) (.sum 23 19 0x3990a06401d0124400f80ace21088a802a03848215088c0601683442c01844a1cc8058891a9440360950740820683980b26c203109418))))) (.step 43 (.sum 20 16 0x1a03a0602e084401e0560641e34422544202241c024820305a148588246a5206c16074040344e406) (.step 51 (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 23 16 0x2100742100b82e22002241e66c8458c10801624110803603e0b444216007225116066fe48d51081b0a503a51e406) (.step 22 (.sum 19 18 0x32141a03a0c05c09100502b344229884009208601b0305a170b01900840335e46a680d8401d0301636406) (.step 22 (.sum 18 18 0xd0a1303a0b100505681088242005208c036061683858190084066991a9406c021d0302c0d0921406) (.sum 18 17 0x1482611a83c6820169305611109303a4c0d8982c270a0342481088641e1b068d4101d0189c02))))) (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.sum 12 2 0x864866) (.step 22 (.sum 21 17 0x17442132140700f09807430056402110112080c0b415858132014c0190180ccb646a3e03614c1d04c0580c424) (.step 22 (.sum 20 18 0x64283403a0c02e0a440684221a41c044820605a158580c40248064b646a6206c11074050340602c8440621418) (.sum 20 18 0x1d4422d4283403a0c02e0c41e68422044820605a128582d402e406407066aa46a8f06c5907418408260342d02c)))))))) (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 23 (.sum 18 16 0x1c140e03a0a0b874260b100d4229108014820616860581a193046a601b05874030921406) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 21 17 0x4c0503401d0600b83884c194400520f1a108b48840084821801b030168810b03e064e12354081b0860e91c406) (.sum 21 17 0x4c0503401d0600b83884c194400520f1a1089c8840084821801b030168510b03e064b12352881b0260e91c406)))) (.sum 21 16 0x260282600e89884c194400520f1a10887c838084820602d0a2161c80c96246a5103604c1d0308491c406))))) (.step 23 (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 29 (.sum 20 16 0xc40e4c03a0240c0344034422d042005416044821f858054141a064de46ac806c390740c42468406) (.step 29 (.step 42 (.sum 19 16 0x5884340e84c170341e34844341529a1001482030b41c160362209864688d4701b08c3a0d406) (.step 22 (.sum 21 18 0x4c8508403a05a203b1088280a9a042004241029118180b447858132010d0193bc8d54406c3683a0980b01c848e4406) (.step 22 (.sum 20 19 0x9c280d03c4203a02440764220a0541242004482054460605a158582d402b646a8306c210740982c074246440619418) (.sum 22 19 0x5442807c0f06403a025101c44222a01501c4821511180c05a12e1600c44a24900b6e46a7001b0790740440d05402c9b101856418)))) (.sum 18 16 0x1c140e03a0a0b874260b100d4229108014820616860581a193046a601b05874030921406))) (.step 29 (.sum 19 16 0x58640510832072603a0281869088160b0d41c049043a16390326a46abe0d87c1d032122a406) (.step 29 (.step 22 (.sum 21 17 0x17442062070a10a0700740a02e072061b108834838044820942c0a100a980c8aa46a3203614c1d05005802424) (.step 22 (.sum 19 18 0xe2103c280d078700e8281736422049040c168602c14402580c9811aa2036180740705805091420307c18) (.sum 20 17 0x141a17442274283403a0c02e0c41e68422044820605a1585827402e4064b646a7d06c530741a0342702c))) (.sum 21 16 0x260282600e89884c194400520f1a10887c838084820602d0a2161c80c96246a5103604c1d0308491c406))))) (.step 42 (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 29 (.sum 20 16 0xc40e4c03a0240c0344034422d042005416044821f858054141a064de46ac806c390740c42468406) (.step 29 (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 21 17 0x3403a098170251001883c684220702a40108008904260360302d0961600e888260647b2352581b0660e880406) (.sum 20 17 0x3403a1302e094400c41e684220e0546842004482260360605a128580744426064aa46a4a06c0d07480406))) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 21 17 0x4c0503401d0600b83884c194400520f1a108b48840084821801b030168810b03e064e12354081b0860e91c406) (.sum 21 17 0x4c0503401d0600b83884c194400520f1a1089c8840084821801b030168510b03e064b12352881b0260e91c406))))) (.sum 25 17 0x295c4222ec17002504012c8186664222d182a09c107010890400785a168e2201391280628c574806404fa3427c11a8a470e82e9034))) (.step 29 (.sum 20 18 0x54420c40e0d03c4203a0240c344220a0549242004482054461b8580d4141a402ce46ac806c410740742448406) (.step 29 (.step 22 (.sum 22 19 0x114420c90a03403c3500e81a02e691088280549c1080104820511181805a1ee1609a402db91aa8806c4041d03202c0090912c406) (.step 22 (.sum 20 19 0x9c280d03c4203a02440764220a0541242004482054460605a158582d402b646a8306c210740982c074246440619418) (.sum 22 19 0x5442807c0f06403a025101c44222a01501c4821511180c05a12e1600c44a24900b6e46a7001b0790740440d05402c9b101856418))) (.sum 20 19 0x1c0500d03c3403a0702e1842602440344220a0545442004482054460605a158581a402b646a7006c210746440601418)))))) (.step 42 (.sum 17 12 0x222110142082044261206070c0c0a8805a1a22091a208101834) (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 16 12 0x2c68405a805024426036182c1c2a24268410440c84081c02) (.step 29 (.sum 22 17 0x604421e1039f8050b180e9f8426441032084220330c26a4200970590441c0a120bc046a6d81b0c007417d09218406) (.step 29 (.sum 20 19 0x9c3203c420840e400501042a4c03a804221a41c044823a8360205a104026046a1006c05074050341002c0c4244e406) (.step 30 (.sum 21 20 0x23a0d1f710a180a19f03c4c2155500e956821114221d82a05520a6506c1dc463a82d26100bf08d48607409a041920d13005821c24) (.sum 20 19 0x14442140501383c21c2a7203a1a4101f40c4e422064825c0361605a48c029046a0f86c12074078342182c124243a406)))))) (.sum 24 19 0x14941a1b9442ba40502e942a00641006440c4444222100543a0420018c1605848210844600505a03444a06a4686a046a36d0741e88342e902c))))) (.step 40 (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 43 (.step 29 (.sum 20 16 0xc40e4c03a0240c0344034422d042005416044821f858054141a064de46ac806c390740c42468406) (.step 29 (.sum 19 16 0x1a07427101182b0341e34844070c00a410185a1a0b01b050d8324c46a680d8161d0581abd406) (.sum 22 17 0x680501a00e8594405301581841e1a10880c4300212080c05a1ba1604e4143c81927a46a6e81b01f0741c80d61c406))) (.step 42 (.step 23 (.step 29 (.sum 20 16 0xc40e4c03a0240c0344034422d042005416044821f858054141a064de46ac806c390740c42468406) (.step 29 (.sum 21 16 0xc2210680e84c05c260560320f0d1088800a9184200124100c168090b020444212351101b06c0e832408) (.sum 18 16 0x1c140e03a0a0b874260b100d4229108014820616860581a193046a601b05874030921406))) (.step 29 (.sum 20 16 0xc40e4c03a0240c0344034422d042005416044821f858054141a064de46ac806c390740c42468406) (.step 29 (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 22 16 0x69068174420d00e80c02e2001580c41e1a108a0042001120866036018168158582d91a85606c14c1d04e034) (.sum 19 15 0xb109381d0902e4a0ac2507a72114e42006904bc0d8242d0a064908d4021d0e81a3b406))) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 21 17 0x4c0503401d0600b83884c194400520f1a108b48840084821801b030168810b03e064e12354081b0860e91c406) (.sum 19 16 0x58849c141381d0902e4a0ac250793a117542006904bc0d8242d0a064908d4021d0e81a3b406)))))) (.step 29 (.sum 20 16 0xc40e4c03a0240c0344034422d042005416044821f858054141a064de46ac806c390740c42468406) (.step 29 (.sum 22 17 0x6403a0e5101c44222a0150c8420071208544460301684b85803112892064db91a92e06c0641d086034cb101886418) (.sum 22 18 0x1901406403a0e5101604222a01512c420071208544460301684b85803112892064db91a92e06c0641d086034cb101886418))))) (.step 29 (.sum 19 16 0x58640510832072603a0281869088160b0d41c049043a16390326a46abe0d87c1d032122a406) (.step 29 (.sum 20 16 0x4c03a034401841e804223241c044820605a0f858980649e46a3e06c13074260340c4246840626418) (.sum 21 16 0x260282600e89884c194400520f1a10887c838084820602d0a2161c80c96246a5103604c1d0308491c406))))) (.step 23 (.sum 22 17 0x3bc422501406302e3b3040944261bf03199c222590809c41c0852087705a04f1295c4689f11a84b03469f0184b418) (.step 30 (.step 42 (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 29 (.sum 19 16 0x4884380f1301d1a422b484019058320e02482060b43e160320a6e46ac80d8801d0321226406) (.step 29 (.sum 23 20 0x54884a0014047e153c003a08484c21907a1421133c0541708380212080202d19e44411f8042811a847c360500740088ec8f80d447c161ae424) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 16 12 0x2c68405a805024426036182c1c2a24268410440c84081c02) (.step 51 (.sum 19 17 0xe03c0d854680e83017044403484409208d01b0305a0b0b01b00830334646a390d8300d434163e406) (.step 48 (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.sum 12 2 0x864866) (.sum 20 16 0x8482064769046a8c064230606203a60036090340c02e1882c18c2a684220a41e3b41ca04060ac04))) (.step 48 (.sum 14 12 0x31a1860416a050310883620b0c2a904140c9020c02) (.step 48 (.sum 19 17 0xe03c0d854680e8301713c040888069088320e02482200b430160d0306046a600d8300d434163e406) (.sum 12 4 0xc10836c02860))))))))) (.step 29 (.sum 19 16 0x4884380f1301d1a422b484019058320e02482060b43e160320a6e46ac80d8801d0321226406) (.step 29 (.sum 18 17 0x4442981409c2a4c0e8d4101907a04220d0701482201689c62351a1846a260b034241d0193418) (.sum 23 18 0x4160d06c442ca80a097f0a99501d15a41e1ee84476815009a4101005a1da8886811a86403a00547882406a97e0b08e2120ad418))))) (.sum 20 14 0xb4820086cd446a4205406c4a214461903c2d8340943288c2227c1c36c1800c12dcc06)) (.step 42 (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 43 (.step 29 (.sum 22 17 0x604421e1039f8050b180e9f8426441032084220330c26a4200970590441c0a120bc046a6d81b0c007417d09218406) (.step 29 (.sum 23 20 0x54884a0014047e153c003a08484c21907a1421133c0541708380212080202d19e44411f8042811a847c360500740088ec8f80d447c161ae424) (.sum 22 18 0x3d1082440e1700f02742a2700e82402e019030d40562710880c48214a160df4029a91aa2306c30c1d08803509c0b0d8406))) (.step 63 (.sum 22 17 0x10441a2211080d44e0740f298410580158754222b81500a48256c1682585815d1103a4020f11a03807e5b90201d034) (.step 63 (.step 48 (.sum 18 13 0xa44240140203c070aa8410290986c0411079405a301828408200d0182c) (.step 48 (.sum 16 12 0x407e2c686060405a80502442182c1c2a2426841084081c02) (.step 48 (.sum 15 11 0xd068e21083c9820301202b305a30c061b32042034) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 16 12 0x2c68405a805024426036182c1c2a24268410440c84081c02) (.sum 12 4 0xc10836c02860)))))) (.sum 14 4 0x416885891aa07e)))) (.step 29 (.sum 22 17 0x604421e1039f8050b180e9f8426441032084220330c26a4200970590441c0a120bc046a6d81b0c007417d09218406) (.step 29 (.sum 18 17 0x4442981409c2a4c0e8d4101907a04220d0701482201689c62351a1846a260b034241d0193418) (.sum 23 18 0x4160d06c442ca80a097f0a99501d15a41e1ee84476815009a4101005a1da8886811a86403a00547882406a97e0b08e2120ad418))))) (.sum 21 17 0x2244200a070d00f030819114224202a0592088488c0585806a251a100b7c8d46606c2783a1d00d26280c40418))))))))) (.step 45 (.step 26 (.step 23 (.step 54 (.step 31 (.step 42 (.sum 23 15 0x1df0389781f19402e0b28800e5079556111de05427a8380dd2081d42d0ef4440418950901b03bc3a0f6c06) (.step 29 (.sum 18 14 0x7b0486c0e260f9a03a2b1001c1e69088cc1c09209505a6c1b31c7c0517a9406) (.step 29 (.step 22 (.sum 24 16 0x193c120dbc2813303e36e03a171c40ed8c223f141c0e84822e305a05dc4a0dbc028ff06c05147605945e0db82cf99c06) (.step 22 (.sum 26 17 0x37241203e30a00ed03e1f100e80d802e0a11101eb542220810701d248214201680b944a07c50095bf06c03151780f882c96c10183e2418) (.sum 28 17 0x129841203e2428093083e0f8803a0abc02e0c7bc408c54422271641c0a0048218f705a053444a03e240282f206c033645e03e202cbc4240607c4418))) (.sum 24 17 0x1541218240e71903a00102e7194260db4405b04221110542d241c070482088c4603405aa4106c18207400345e0b4c24d61406)))) (.sum 23 14 0xf20703c03e0a005c0cd101bd611068c481d78381132082402d66006c03c0e80071d8272124c4406)) (.step 31 (.step 42 (.step 29 (.sum 20 14 0x674121740e2283e5c03a25c400141e684222f41c084824b05a6046ac306c0c47694406) (.step 29 (.sum 19 16 0xe0824a60f9a01d2602e3f8803107b4211340544c83811209902d1a444c08d5c01b0683a34406) (.step 22 (.sum 19 16 0x7e8242f0a8b81f2e03a3188003079a21117c1c089049616982353f06c170e8191d85c164a406) (.step 22 (.sum 21 20 0x4c2090a90384e854a183e4e01d2480b8798809c4226e02a139070189044f05a3722209d00a408d53f06c1503a201020680682702c) (.sum 20 19 0x9b41213c2a4183e4e03a2c02e2c4401241e4e4223405425c1c064824485a1a4449046a9b06c138740d0341382c34406))))) (.step 40 (.step 29 (.sum 20 14 0x674121740e2283e5c03a25c400141e684222f41c084824b05a6046ac306c0c47694406) (.step 29 (.step 22 (.sum 20 16 0x8a4120e4281c83e3803a0a02e1fc406c4221a41c044823f05a0e4026046a9806c0e02c0242468406) (.step 22 (.sum 19 17 0x3041207850160f8e01d0502e15880d90886a0e024822a0b41d00982353706c070580509212030e418) (.sum 19 17 0x564121a8503e0f9a01d0c02e258803107b42111941c08904941686a016046ac60d8340b342031a418))) (.sum 21 16 0x392091701404507cb803a2e2130ff1000483cd04222f20e041208a20b4c046a390360b81d0308ed84406))) (.step 29 (.sum 20 14 0x674121740e2283e5c03a25c400141e684222f41c084824b05a6046ac306c0c47694406) (.step 29 (.sum 19 15 0x70c85a072b050540741e0b95a1300c40a28444f0701a410105a908d4070923a0301c18) (.step 22 (.sum 19 16 0x7e8242f0a8b81f2e03a3188003079a21117c1c089049616982353f06c170e8191d85c164a406) (.step 22 (.step 27 (.sum 20 16 0x1240e010505203a0082e5342609c40414220c05420c1c0548278036064460185a1187408c2499406) (.step 27 (.sum 23 18 0xa2411a446a8680a00091388001f0f003aac606c0550c0a481614942a2048443c10803a20e03c40e42c8182d7028c3604093c02) (.sum 20 20 0x1840e0405021c2a8203a0202e0640c0e44068422120543441c08482860360944621c02c046a1b86c1c0742182c0d424f0406))) (.sum 20 16 0x1240e9805039c2a2183e4e03a1202e2441e4e42211c1c06482014629046a138343982c0440638c18))))))) (.step 29 (.sum 23 16 0x22c81c05f138c301f51403a02e880387079876110c34163a08380f92081702d0c341461e8d55b41b04420416cc24) (.step 29 (.sum 22 14 0x30c0f98603a2080b867c401c507b4d4224b1070234821b6168c046a1861d05147602109073406) (.step 40 (.sum 21 15 0x410140c307d4503a20a13117100ca83c824225020e029208120b49046a4103a0311d8cf84846406) (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 22 (.sum 18 14 0x110384050030a8503e240b82426b7088a4200f2086c5c34192046a020b36406) (.step 22 (.sum 22 18 0x1890385605000d1382bc2a3080f85803a4240bb984223d1080474820af0087345c430192b646a0961b03a0340ae0b2da406) (.sum 23 16 0x8a81c13c14004a1505b83e15005c0ad099cda1109f42008e90420f1708183227846a0058f00180d00481646d406))) (.step 22 (.sum 25 16 0xcf207038814005e89c2bdc2a18101f2c780e821484c350c1e369a1116230701149051220643b7235017902057b0582f9424) (.step 22 (.sum 23 18 0x4ca070990500ae8544a40f94b81d1c202e3a884c1990314ba1114bc1c06690415d00813e313190649908d403d0203a01a05702c) (.sum 23 17 0xae40e1340a00151386b61514b03e5800747300b8b320f2ed4223cb8380e9208142315560649b48d40290206b4161ad418)))))))))) (.step 54 (.sum 19 14 0x1e070702e06880ff08822241141c0a9040a1680e266c06c070e80b0936a030e418) (.step 31 (.step 29 (.sum 20 14 0x674121740e2283e5c03a25c400141e684222f41c084824b05a6046ac306c0c47694406) (.step 29 (.sum 21 16 0x466090420f8840742102e13e200230799b84445c1c05a410fa16807894ec46a464360421d28f80c42418) (.step 40 (.sum 21 16 0x392091701404507cb803a2e2130ff1000483cd04222f20e041208a20b4c046a390360b81d0308ed84406) (.step 27 (.sum 22 16 0x159038040500720f93803a1200b93c4260b710138422271070184829000d80705a1501d01e0349b101836418) (.step 27 (.sum 24 16 0x16c40e1ac0500eb83e18c02e1ac4260bcc4066642227041c0844823180360b305a04e44a0604629f046a0c607499a406) (.step 22 (.sum 19 16 0x7e8242f0a8b81f2e03a3188003079a21117c1c089049616982353f06c170e8191d85c164a406) (.step 22 (.sum 21 19 0x79038080a021c2a0581f2080e83c05c0740c08e20209088828380a4824e41b087009e08d41a86c1183a0320d04305900406) (.sum 21 16 0x5207510141138544883e7101d1390796c8441bc1c072411a60d83a8c51046a0423b0e20d1130581a424)))))))) (.step 29 (.sum 23 16 0x22c81c05f138c301f51403a02e880387079876110c34163a08380f92081702d0c341461e8d55b41b04420416cc24) (.step 29 (.sum 19 16 0x22824780f9701d1e02e1a8803107b12112341c089043a16982351106c170e8191d8941a04c18) (.step 40 (.sum 21 15 0x410140c307d4503a20a13117100ca83c824225020e029208120b49046a4103a0311d8cf84846406) (.step 50 (.sum 12 3 0xc0286486c) (.step 50 (.step 43 (.sum 22 16 0xc9038300500031381203e0d80b8304261b015a4f4220b720856c5c362190014686051a82403402709376406) (.step 22 (.sum 20 16 0x11c1a0d85019c2a1e03e5883a1f82e6c8564e422b7c20064826c46a04c76070341982c07c242a418) (.step 22 (.step 27 (.sum 21 19 0x3d0380c0a001c2a2001f18c0b803818054405ce110031201c8400f4828e01b02713003804310640503a1100d00305845c06) (.step 27 (.sum 25 18 0x8ce83413840e07a02800451381ed85435803e17301d0fdc0b9c080ac8024228c2210027d20979006c0f6c02052a2e1f091a81a90d80f682c) (.sum 23 19 0x3790380c02800744e1ca854df00e84f81702ac407768448b1080252413e68361ca8046c01930f2350d706c0aa0e813a0d072816734406))) (.sum 20 17 0xd41a12412120500f42a2283e4e03a3482e244264a0564e42262420064829046a1206c268340f02c13c18)))) (.step 27 (.sum 21 16 0x15a070081403607c9c03a1f817279098118809c4222720e03120a4006c0385a390320361d054068ca406) (.step 27 (.sum 20 16 0x1040e130504503a1502e584260e40c5a4222ac1c074822a0360144a0ec626f0640e468a046a9c406) (.step 22 (.sum 25 16 0xcf207038814005e89c2bdc2a18101f2c780e821484c350c1e369a1116230701149051220643b7235017902057b0582f9424) (.step 22 (.sum 21 19 0x79038080a021c2a4101d0780b80e81806c4041211105070149049c83610e01160191e08d41a86c0683a0320d04305900406) (.sum 20 17 0x2c120fc0e120501842a0203e4e03a1402e21c1e4e42230c1c06482580367a0649046a0286c1802c82406))))))))))))) (.step 54 (.sum 21 14 0x781c064406b61103d12060838114820442d01b132c80d8038740381a077092b080c07418) (.step 31 (.step 29 (.sum 20 14 0x674121740e2283e5c03a25c400141e684222f41c084824b05a6046ac306c0c47694406) (.step 29 (.sum 19 16 0x228242e0f9701d0d4401883d890891a0e044821d0b4c11a888360b8740c8ec5c0d2520317418) (.step 40 (.sum 21 16 0x392091701404507cb803a2e2130ff1000483cd04222f20e041208a20b4c046a390360b81d0308ed84406) (.step 22 (.sum 19 16 0x7e8242f0a8b81f2e03a3188003079a21117c1c089049616982353f06c170e8191d85c164a406) (.step 22 (.step 27 (.sum 19 18 0x12090e40e05855300ea1213084406884469070224160036040b40b00824360e0741406a0a0b062127c406) (.step 27 (.sum 22 18 0x31208a846a6801400444e1700f87403a8180d80e0352140b08542a261088584200c90702440e2e903017c0a1530206dc02) (.sum 18 18 0x5048740e270aa603a11101a422350702482840d8105a2700b046a2a1b07074140d4982c19093e406))) (.sum 22 16 0x9f03a080503730a81983e5a80e897c1e42b0883dc1c053209c046a0171d8b50353720b032c2456f01904418)))))) (.step 29 (.sum 23 16 0x22c81c05f138c301f51403a02e880387079876110c34163a08380f92081702d0c341461e8d55b41b04420416cc24) (.step 29 (.sum 20 15 0x2083e8203a12c4032c1ec34225041c054820485a4846a20874064762083423c242340620c18) (.step 40 (.sum 21 15 0x410140c307d4503a20a13117100ca83c824225020e029208120b49046a4103a0311d8cf84846406) (.step 22 (.sum 28 18 0xb9540e9db60500278c4e45f542a271383e7a1e03a042fc40500cc221a3441c06594825364c14424946a085f074017e47804f1408536483545f502c20e6424) (.step 22 (.step 27 (.sum 19 18 0x12090e40e05855300ea1213084406884469070224160036040b40b00824360e0741406a0a0b062127c406) (.step 27 (.sum 26 19 0x47140e90181400a5c4e3ff90a88f583e6fc80e8e3a40c03e7101299c22146507017b482b3be0d807940a3e1500902346a07cc1d13088353ff80b0795424) (.sum 18 18 0x5048740e270aa603a11101a422350702482840d8105a2700b046a2a1b07074140d4982c19093e406))) (.sum 21 16 0xb2075f0141508541983e9201d1e70796c8442a41c072414a11a80a8ecab835540160e70919080ca4c18))))))))) (.step 42 (.step 41 (.sum 24 15 0x262c4206944eaaf410053c0c1ebc1e6114224960541b9c1c082482bd48525ea85a02044c24b44411e400125874) (.step 44 (.step 57 (.step 40 (.step 31 (.step 29 (.sum 23 16 0x468846c10382aa272c403eec00743f50318420f6fb422bf80a91750704824122f0521c50b0bf9110bf83a1b1424) (.step 29 (.sum 20 17 0x1e03e7803a01c403541e9242209c30780544241c02482140520305a0c0583c4441e074444082f4241cc18) (.sum 22 17 0x2380503540fa7503a0f50986a44040d078684227ec1513441c0212087c052090160fdc444701d00647643102109c24))) (.step 29 (.sum 20 15 0x3903e9803a2d41042c0c01c403bc1e1a42248c1c02482d88521985a3046a1c874b04083f424) (.step 29 (.sum 20 17 0x1e03e7803a01c403541e9242209c303c0544241c02482140520305a0c0581e4441e074444082f4241cc18) (.sum 22 17 0x2380503540fa7503a0f50986a44040d078684221441513441c0212087c05209016028c444701d00647643102109c24)))) (.sum 16 9 0x144240504426240c2858a400846830724408)) (.step 23 (.sum 24 16 0x43f44208240e53202e016c1e6e0c228d4054229c1c088c8217405846a44400e44a0d1c5c3664627cb0722350745d0408) (.step 27 (.sum 25 15 0x35b03801f89c1eb02e032a2000d707998284434d41c084a41478c0d80570b40a4c4c00fa3403d61d2d2680c3d6418) (.step 27 (.sum 24 17 0x43f44208240e53202e016c1e6e0c228d4054229c1c088c82a6403617405846a44400e44a0d1c5c898462a640724ce0745d0408) (.sum 21 16 0x1a221055038d705c0341e7ba111e415088838144826b81b1781601a8983cc443f2315e11a0a80e8c8406))))) (.step 23 (.step 40 (.step 31 (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c04482c30521f858de46a0c42468406) (.step 29 (.sum 20 16 0x2983e3403a2602e1fc400c41e68422340542641c04482700520605a1c0581a444d046a0d07434406) (.sum 19 17 0x450504207d140e84c1710c403e83c3508a282a25c1c02904ac1480c2d22c44308d48a1d15a041c424))) (.step 29 (.sum 20 15 0x3903e9803a2d41042c0c01c403bc1e1a42248c1c02482d88521985a3046a1c874b04083f424) (.step 29 (.sum 21 15 0x1c80f9c80744c02e1fa2015907a988448a41c042412d8148180b428858b12350e41d0288103e424) (.sum 19 17 0x450504207d140e84c1710c403e83c35088182a25c1c02904ac1480c2d01c44308d48a1d15a041c424)))) (.sum 15 13 0x1c4240a040bba08242628188151c2d144428c491a043a6408)) (.step 31 (.step 40 (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c04482c30521f858de46a0c42468406) (.step 29 (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 20 17 0xc40e2c03e3403a1f02e294401841e68422260543241c044823e036720521c85813444d246a1907450406) (.sum 20 17 0xd03e3403a1302e164400c41e684220e0542641c04482260364a0520605a1285807444aa46a0d07480406))) (.sum 19 18 0x320282583ec8074260b8be202b41e3484544151c20e02482140a40c16946223046a640e8290212a1213418))) (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 26 (.sum 17 12 0x222110142082044261206070c0c0a8805a1a22091a208101834) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 15 12 0x18850140a15083e4820903201b0c0a20b43009e04102c) (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c04482c30521f858de46a0c42468406) (.step 29 (.sum 20 17 0xd03e3403a1302e164400c41e684220e0542641c04482260364a0520605a1285807444aa46a0d07480406) (.sum 18 18 0x190386c2a680e8602e05030444069088d41c0920a10361e14808581b00b246a1c1d050351a0b3e406)))))) (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c04482c30521f858de46a0c42468406) (.step 29 (.sum 18 17 0x4442981409c2a4c0e8d4101907a04220d0701482201689c62351a1846a260b034241d0193418) (.sum 21 16 0x82410311da408d49e0500f41f3d00e8c905864c2a0c212341088ac8404841e22e0e2870604f82cc6406)))))) (.step 56 (.sum 20 15 0x3903e2d41042c0c01c403bc1e1a42248c1c02482d88521985a3046a980701c874b04083f424) (.step 40 (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 21 16 0x3581f3f00e8ee05c424403820f4c108914838044827701b018168190b04e468492353201c0e20e848408) (.sum 22 17 0x4883e8000e8cf02e18b1009e41edb1088650545510701c4826780d82a05a09416032c44cd11a8940702941d2ec406))) (.sum 19 18 0x320282583ec8074260b8be202b41e3484418151c20e02482140a40c1681a223046a640e8290212a1213418))) (.step 22 (.sum 16 10 0x244280501c2a841024262c0c405a2c688408182c) (.step 22 (.step 26 (.sum 17 12 0x222110142082044261206070c0c0a8805a1a22091a208101834) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 16 12 0x2c68405a805024426036182c1c2a24268410440c84081c02) (.step 29 (.sum 12 2 0x83a870) (.step 29 (.sum 22 17 0x4883e8000e8cf02e18b1009e41edb1088650545510701c4826780d82a05a09416032c44cd11a8940702941d2ec406) (.sum 18 18 0x190386c2a680e8602e05030444069088d41c0920a10361e14808581b00b246a1c1d050351a0b3e406)))))) (.step 29 (.sum 12 2 0x83a870) (.step 29 (.sum 18 17 0x4442981409c2a4c0e8d4101907a04220d0701482201689c62351a1846a260b034241d0193418) (.sum 19 18 0x8e214c05039854980ea020803c0c1f83c690884e0b02482460b4311895e343046a30810720b032122fc18))))))))))) (.step 44 (.step 51 (.step 26 (.step 57 (.step 40 (.step 55 (.step 56 (.step 28 (.sum 19 15 0x650c866213a0380a83cd108822410605a130b0bf050f8332606e980e031091520348c18) (.step 28 (.sum 15 8 0x186480e0620246880dc41c92030c18) (.step 28 (.sum 20 15 0x28c32244421e83805c1e6842208482240585bc143686634c687a070064760c4241040684418) (.step 28 (.sum 20 15 0x6fc3248442530380b41ed0422104824805845c146d0667a06ef40700c4761842420406b5418) (.sum 12 2 0x83886e))))) (.step 43 (.sum 17 12 0x1a2070158d83c6c22064107172b0cd04686037101c0c0e56406) (.step 41 (.step 22 (.sum 19 17 0x13c42508501d0418a1104482f60a44e1601a2614c142c800a100870334e06e048f0a00b02a1214c18) (.step 22 (.sum 15 9 0xc28a0a44162200140240dc81c84162418) (.sum 23 17 0x25541a1b688441d0a02a2083dc0564e0844131120182414f70522c50b042900083a0102006e21e0e441c0b02221220e418))) (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 22 (.step 28 (.sum 19 17 0x244229851000ea801c11056db8440f208a4290405a6982853008783300c782905827092420334c18) (.step 28 (.sum 14 6 0x30a0838300946881b882c) (.step 28 (.step 31 (.sum 20 16 0xdc42444282b83e2603a380380a0564042202482920520305a0c0584440208066b64084402c06424) (.sum 13 5 0x83e620415188d072)) (.step 28 (.sum 18 16 0x310864284c0e9c0381415a04220520a6052061686058190084066321c8602c0d0915406) (.sum 12 2 0x83886e))))) (.step 22 (.step 27 (.sum 18 17 0x2432050383c284c0e85056810881482600d870520416874021019810720e0b034245d0190418) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 19 17 0xfc284c07415100502b4042204904f80d8182d0c0583e80420199ba342606e4a0e43e0b0321242406))) (.sum 19 17 0x2441a23884890a1c81d4f0562483d810881a410485a240b0890092a340587202810880b04a1244418))) (.sum 21 17 0x380509d01d4090983c880684220a02a0212081488c0c05a1802c0d019aec8d0b60702f4391261d01c84930406)))))) (.step 29 (.sum 20 15 0x3c322a4422440e0444e3c03a3a40cf3422134822a05858c141545c40066ae06ee84065c418) (.step 29 (.sum 21 15 0xf0c8548842440e022270f00e8748192f42209a410a8160b18281545c200333a81b9d080c5c418) (.sum 19 18 0x320765050ca07425030d21105054049040b118602c364141a0cc211a3a83718074889000f091720336418)))) (.sum 16 9 0x144240504426240c2858a400846830724408)) (.step 29 (.sum 27 15 0x753f0c8daee2107f840e029c89cb3500e8157e0f40c9c220a2b9042a3816007f62e1afe8662d488d4867c1c80a123c1d4fc18) (.step 29 (.step 43 (.sum 20 15 0x4b432284427a03a7a0562441ee2422084820985892066264686a46a3d072064760c4244b418) (.step 23 (.step 22 (.sum 19 16 0x2e884250380a271fc283a0742f030382b43422069045b0284a0109066548d4b81c826041f82c) (.step 22 (.sum 18 17 0x6412430c8bc420f0a1c03a140bb64220920860581d008d0662d1a1846a2c1c8382c05091ec18) (.sum 20 17 0x1841231c322bc421a4286803a1802e1841ed0422084820c8581a402320668e46a3e0721a02c0a40665c18))) (.step 27 (.sum 25 15 0x35b03801f89c1eb02e032a2000d707998284434d41c084a41478c0d80570b40a4c4c00fa3403d61d2d2680c3d6418) (.step 27 (.sum 21 16 0x16092a90c9398841e03a0a0174a108829904d20361882c0031283f8b85c066708390281d00a8f0c1c08) (.sum 22 16 0x5e30c91cc424200e88402e08907b364220b120a8083607c168ec05803912916066bb11a0840721081d0c4408))))) (.sum 18 17 0x7c3219108640e980ea642605031a42209208705834199d468511a850721c1d02834190916406)))) (.sum 22 16 0x15310801c0e24f0306fc1e667088c60540852086344627c16013c4a42e19b0fc682541d18d03450f0198d418)) (.step 56 (.step 57 (.step 41 (.step 43 (.step 63 (.sum 20 13 0x24825e4801107e46872040664985a1a056ec0520644c01c42144229f41010406) (.step 63 (.sum 18 15 0xd4322f1082c1e69088fc1c0920938520c168c058830526070101c8987e19092dc18) (.sum 13 6 0x20a485a60a21ca0fcc18))) (.sum 18 15 0xd4322f108640e05030a05669088841c09208b05230161dc14981c0107219092ac18)) (.step 55 (.step 28 (.sum 19 15 0x3f0c81a21600380a83cd1088fa0e044824c0a4181697e0a2606e980e03109282033f418) (.step 28 (.sum 15 8 0x186480e0620246880dc41c92030c18) (.step 28 (.step 22 (.sum 18 17 0xdc423d0a188380b079a4223f07024820c168c058af050f4022f1a2607021020f02c19092bc18) (.step 22 (.sum 20 17 0x334423ac28a48380cc1e824224dc1c0a4820f05a3c0587540261c68be070210723a82c1e4241a406ea418) (.sum 18 17 0xdc423d0a1883847079a4223f07024820c168c05837050f4022f1a2607021020f02c19092bc18))) (.step 28 (.sum 20 14 0x7e8380cc400541e344221f41c04482c30520605a180582606e4c0704f0720c4248e406) (.sum 12 2 0x83886e))))) (.sum 19 15 0x5510892070244e4f8180f07a62111cc1c0c90462148a82c43414bc0dce81c1720343418))) (.sum 26 15 0x19254325dd110876640e04691381a2c1ee7bb089505c1c122b20890d05804c717142046a99a01c1cce07205091d9925418)) (.step 41 (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 57 (.step 22 (.sum 22 17 0x7b4424010a20403aa590881c41c03120be20524010280305a1e61600a44c215051164007f01c10002c06909085418) (.step 22 (.sum 15 11 0x30a101d2422a0a44162200140240e081c84162418) (.sum 20 17 0x8c4208c28034100541e1742201c300248282852198580344c4e40008c020586622070220720882c15c18))) (.step 22 (.sum 21 16 0x44a210910380889c9e4282001d1890300183d2cc221fe0e04b20a240a49e40a1502c04f1717c0e49e02c) (.step 22 (.sum 21 17 0x8fc32326210850a2100740e41eec2111c9070209054005221205020168a00b0210720423b0840b04084913c18) (.sum 22 17 0x7dc321cf108474284700e81d41014107a2d422219070154825741484740a1401604707205d1d84702c0450910bc18)))) (.sum 18 17 0xcc3223108640e840ea142605031a42214150d41c0920b10520b118c0581c1d03c2431018cc18))) (.step 55 (.step 29 (.sum 12 2 0x83a870) (.step 29 (.step 22 (.step 63 (.sum 14 6 0x30a0c0251a206e21f882c) (.step 63 (.step 31 (.step 61 (.step 23 (.sum 20 16 0xc4423ec282a03e1c03a0502e364220d41c02482870520c0583ec020607a3787eaa4083e82c01424) (.sum 21 19 0x5f108e68504683e1a01d01c0b8d08440a0540d20e011209a80a4054460c02c1cd008020e80c07a3383f471020e60580e418)) (.sum 15 10 0x6211428107c814882d140240f441fa204102c)) (.sum 23 17 0x304823260fc0911d93823532005401089c641118c801f1fc03a4440588890a23221101141e1fe83863f02888604092c02)) (.step 43 (.sum 21 15 0x1211086b81c46c280d02b051088049049005a0322611b008080cc6f4682f0385861fa148104682c) (.step 28 (.sum 19 17 0xc3203884310a1301d30038140ad01088420e02482180a40c168fa0a0c402180581909142031fc18) (.step 28 (.sum 12 3 0xc0e83887e) (.step 28 (.sum 14 10 0x3108c2820e105a3050c0281fa40820b0c18) (.step 28 (.sum 14 10 0x3108c0e30a0838414905a300a87e902082c) (.sum 12 2 0x83886e)))))))) (.step 22 (.step 57 (.step 63 (.sum 15 8 0x18643101234406e20e481f92030c18) (.step 63 (.step 27 (.sum 21 17 0x2c4285f01d02d1001983d4042226e0e029209e006c2f8520782d1610084a0e42887e160160790922480cb0418) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 21 17 0xfc421d2142300ea1c8440cc3020a0e02920a1b06c0f05a1e02c1d10099a8d0680722883f0e80b00a848a8406))) (.sum 15 9 0xc2840b4500aa34206e40e501f84162418))) (.step 27 (.sum 21 17 0x28c3207e2104d0a1300740a41e802110f907010904c0036130290301684c8041307209816061090f480c74c18) (.step 27 (.sum 14 6 0x30a2036500946881b882c) (.sum 21 17 0x58c321fe2104d0a1300740a41e802110f907010904a48360602d0c01604c80454468098391190202605818424)))) (.step 57 (.step 63 (.sum 15 8 0x18643101234406e20e481f92030c18) (.step 63 (.step 23 (.step 31 (.step 27 (.sum 24 16 0x1fc420c442807183e11a02e05841e5ca42211a41c0784828d003603f05a04e44c0c44020c407e0c402c74c406188418) (.step 27 (.step 61 (.sum 20 17 0xc4423e4282a03e1a03a0602e3dc1e344220cc1c024827c036868520c0583e4020607a3787eaa4083e02c) (.sum 15 12 0x188450a041f141e406c814882d140240f441fa204102c)) (.step 61 (.sum 20 17 0x1d442354284e03a33c1e9c4220943025c1c064828503624058354026ac680e0721207a2187e3502c16406) (.sum 14 6 0x81e905a310883630ca408)))) (.sum 13 5 0x83e620415188d072)) (.step 27 (.sum 25 15 0x35b03801f89c1eb02e032a2000d707998284434d41c084a41478c0d80570b40a4c4c00fa3403d61d2d2680c3d6418) (.step 27 (.step 31 (.sum 23 19 0x3531096ca141ae83e08405ca9d0791121108405413c8380b120b1b01b34a05208488c0041686a02c01a44a5b2804b641fb4d2042d902c) (.sum 13 5 0x83e620415188d072)) (.sum 20 19 0x1d4423e4284e03a0902e3cc1e9c4221205425c1c064828e036094460905a240583e4027cc68170722a87e3e02c16406)))) (.sum 21 16 0xca2105f0a02283c14422012412401680c89817c020bc334931a0bc0e05e0729603f1390202f0582f418))) (.step 27 (.sum 20 17 0xfc320cc42134284c03a1841e804221f41c0448260036130520605a13402130721302c0c4242a40635c18) (.step 27 (.sum 20 17 0x7cc327844208c282203af24220643038c1c104829f8360785208c0a240581845ca80720647697c080882c) (.sum 21 17 0x6fc32336210f50a1e80744841ee22111b507020904e98362402c0f5009128d03d0720623b1690207a05818424)))))) (.step 27 (.sum 18 17 0xc321903a103a85098140c0f101a42214150d41c0920b00360b11814681c1d03c24f10180c18) (.step 27 (.sum 19 18 0x7e190844262074c5098d211050541a838092087c1b02c46060b43016272340e06e200e02c1d01e120e406) (.sum 18 17 0xcc3223108640e840ea142605031a42214150d41c09208c8360b118c058c51a070740f090c406))))) (.step 29 (.sum 12 2 0x83a870) (.step 29 (.sum 12 4 0x83ac2286e870) (.sum 21 17 0x2f4421520752c0ea9684c9d40c5b21108c150b68380e48208e231501624a8d12c06e320381281d03184886406))))))) (.step 54 (.sum 14 4 0x904105a216206c) (.step 23 (.step 31 (.step 40 (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c044821f858de46ac306c0c42468406) (.step 29 (.step 43 (.sum 20 14 0xb03e1a03a0602e134401a0560641e344222041c024820305a148588246a5206c4e406) (.step 22 (.sum 19 16 0x188503e0f9301d0ec40140ad01088420e02482060b44016062017046a980d8300b032122a406) (.step 22 (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 19 17 0x64281907c980e88e200a0568084421070124118036060b44c16062017c46ab00d8180b0321242406) (.sum 19 17 0x64280107c980e82e200a0568084421070124118036060b41c16062014c46a500d8180b0321242406))) (.step 27 (.sum 14 4 0x90420364168858) (.step 27 (.sum 22 16 0x7b208244764811a813c5cba0158b103e3800e9e40363c80b0f24289b308834c1e66b068484102a902848402) (.sum 20 16 0x64822c06c9046a0905a3e05604c420683e7203a580362c02c2c42812424c04222441e5e4062c402)))))) (.sum 20 17 0x1c0500a83e4203a2642619c40344220a0541a41c04482054460605a15858b646a5606c0e0740742498406))) (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c044821f858de46ac306c0c42468406) (.step 29 (.sum 19 16 0x38642503958282a03a0f05cad098120600c40a28444f0701a4100858948d4070923a0301c18) (.sum 17 16 0x62114141c074282e32084d098c818d422360e0520890b4c468c2350e1d018495406)))) (.sum 22 16 0x50385703e1d00b81840c0bd101114221281506841c0592082544608a1600d44a8c91a87206c0641d119406)) (.step 31 (.step 40 (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c044821f858de46ac306c0c42468406) (.step 29 (.step 22 (.sum 19 19 0x1d0a0541f1c03a0505c3b101b211050541a8380920816230305a200b01d00b82354706c0e05805091f20305418) (.step 22 (.sum 20 19 0x64280403e3403a0702e13440684220a0541a41c04482054460605a158580c402b646a6206c010740602c9840626418) (.sum 20 19 0xd4280683e3403a0602e0fc400c41e684220c0541941c04482064460605a128580d402aa46a5706c0d02c8040626418))) (.sum 20 17 0x1c0500a83e4203a2642619c40344220a0541a41c04482054460605a15858b646a5606c0e0740742498406))) (.step 26 (.step 29 (.sum 20 14 0xc40e1c83e4c03a0740c1fc400541e344221f41c044821f858de46ac306c0c42468406) (.step 29 (.sum 21 16 0x6e190031084481c980505401d0780b93084d444222720e031208020b52046a0781a0190922480c1cc18) (.sum 20 17 0xc42140504e03a1202e1a410624261f40c4e4222741c064821605a394689046a1507407834884060dc18))) (.sum 22 16 0x50381840c049101114222101506841c059208424460161600d44a0091a1be46a0641d07403480501874418))) (.step 29 (.sum 19 17 0x1a4321881c720fa601d0740c0b88015079a211390543e83811208e62305858ec8d56c1b062121a418) (.step 29 (.sum 20 17 0xd03e3403a1302e164400c41e684220c0542641c04482064460605a12858aa46a4a06c0d0748040626418) (.step 40 (.sum 20 18 0x1c0500a83e3403a0702e1842619c40344221f0541a41c044820fc460605a15858b646a5606c0e074984060e418) (.step 26 (.sum 20 17 0xc42140504e03a1202e1a410624261f40c4e4222741c064821605a394689046a1507407834884060dc18) (.sum 22 16 0x50381840c049101114222101506841c059208424460161600d44a0091a1be46a0641d07403480501874418))))))))))))
  ⟨⟨⟨⟨⟨⟨d4,n⟩,⟨a0,w⟩⟩,⟨⟨r,c1⟩,⟨a1,G⟩⟩⟩,⟨⟨⟨V,B⟩,⟨d2,b6⟩⟩,⟨⟨y,A⟩,⟨b8,a7⟩⟩⟩⟩,⟨⟨⟨⟨b4,a9⟩,⟨v,W⟩⟩,⟨⟨L,N⟩,⟨u,U⟩⟩⟩,⟨⟨⟨b1,D⟩,⟨t,c⟩⟩,⟨⟨a3,S⟩,⟨M,⟨P,a4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨E,d0⟩,⟨c3,b2⟩⟩,⟨⟨d7,c9⟩,⟨K,I⟩⟩⟩,⟨⟨⟨c0,b3⟩,⟨a5,c8⟩⟩,⟨⟨c5,old62⟩,⟨score62,plusadv12⟩⟩⟩⟩,⟨⟨⟨⟨plusaug14,plusaug2⟩,⟨plusaug24,plusaug26⟩⟩,⟨⟨plusaug29,plusaug30⟩,⟨plusaug52,plusaug77⟩⟩⟩,⟨⟨⟨plusaug89,pluscut9⟩,⟨pluse63,pluse65⟩⟩,⟨⟨plusintz,plusnnI⟩,⟨plusparA,⟨plussu,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 {flag active:Bool} (det0:BonusSite64 .eight flag active (k+4*H) o l a g yy R T v w fee):
 0≤15*k-3*l-13*s+5*a+13*d-7*o-3*(a%2)+50*i-24*b+13*yy+3*R+23*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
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
 have ex65:=r65eight r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,hz,det⟩:=det0
 rw[show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail64] at det
 obtain ⟨eo,et,_⟩:=det
 have prev66:=r66eight r pr
 have prev66b:=r66beight r pr
 have ex63:=r63eight r pr
 refine tree67eight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pb;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 ·clear * - ex63;omega
 ·clear * - ex65;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r31;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionEight67
end

section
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
end

section
set_option linter.all false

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
end
