import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (h3:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (d7:0≤ -d∨0≤ -1+d)
 (c3:0≤ -rA∨0≤ -2+rA)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (r7:0≤ 4-k-2*z∨0≤ -8+k+2*z)
 (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (y1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (v0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (C5:0≤ 12-5*R+T∨0≤ -16+5*R-T)
 (plusadv35:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*g))-8∨0≤ 6-(m-a-e+i-(2*g)))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug75:0≤ -(yy)+(1)∨0≤ (yy)-(2))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (plusintI:0≤ -i∨0≤ i-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_27 (.branch 2 row68_104 row68_167)) (.branch 5 (.branch 4 row68_7 row68_9) (.branch 6 row68_8 row68_4))) (.branch 11 (.branch 9 (.branch 8 row68_18 row68_5) (.branch 10 row68_115 row68_109)) (.branch 13 (.branch 12 row68_105 row68_2) (.branch 14 row68_3 row68_33)))) (.branch 22 (.branch 18 (.branch 16 row68_65 (.branch 17 row68_0 row68_35)) (.branch 20 (.branch 19 row68_1 row68_150) (.branch 21 row68_116 row68_388))) (.branch 26 (.branch 24 (.branch 23 row68_224 row68_191) (.branch 25 row68_129 row68_151)) (.branch 28 (.branch 27 row68_152 row68_153) (.branch 29 row68_446 row68_231))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 row68_181 (.branch 32 row68_287 row68_228)) (.branch 35 (.branch 34 row68_21 row68_124) (.branch 36 row68_426 row68_192))) (.branch 41 (.branch 39 (.branch 38 row68_285 row68_394) (.branch 40 row68_55 row68_402)) (.branch 43 (.branch 42 row68_309 row68_427) (.branch 44 row68_490 row68_642)))) (.branch 52 (.branch 48 (.branch 46 row68_658 (.branch 47 row68_488 (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 8) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 12)) (.var 0)) (.mulL 2 (.var 6)))))))) (.branch 50 (.branch 49 row68_602 row68_811) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.sub (.num 12) (.mulL 5 (.var 10))) (.var 12))) (.le (.num 0) (.sub (.add (.neg (.num 16)) (.mulL 5 (.var 10))) (.var 12))))) row68_708))) (.branch 56 (.branch 54 (.branch 53 row68_61 row68_12) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 9)) (.num 1))) (.le (.num 0) (.sub (.var 9) (.num 2))))) row68_327)) (.branch 58 (.branch 57 row68_805 row68_495) (.branch 59 row68_89 (.leaf (.lt (.add (.add (.add (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.mulL 1 (.var 1))) (.mulL 3 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 10 (.var 7))) (.mulL 4 (.var 9))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 41 (.sum 13 5 0xc16a07214982546a) (.step 42 (.step 21 (.sum 19 16 0x170551107832063c43a14810f1111623b01c14140a4310a0521e1c4000487cf0150320d1246a) (.step 22 (.sum 14 11 0x247681508529110c3e90ea02c9089414504a400) (.step 22 (.sum 17 13 0x502a320b590788874e44450160d07048ec1c14160938150a8342422) (.step 23 (.sum 14 11 0x102b507a43ad09244480bb02c51d8c1430a2054) (.sum 19 18 0x9815c843a1c811211104c170640a688ec190383e0a0505218850390f06a0c204000287d201505a3513402))))) (.step 22 (.sum 17 14 0x1e82cb446dc161d07038809c0a5e3b19039e824c400582a2706978456420) (.step 19 (.step 40 (.sum 19 16 0x848ec6d1a8602a0f0529c0a1691181a1f0f43c0d8505c09b32100941a27828250307a042a400) (.step 22 (.sum 18 19 0x10c161f0301c08540b08826311d8ac32541415436121485c28070f1544a0d00150541f0681c6a551c2a420) (.sum 14 12 0x31d8c6a31a2854614144660b08267093c203068c0a))) (.step 21 (.step 40 (.sum 19 16 0x170541903052043c446588ecd01400e0a0a05218850290f0e2000243e100a819068923544420) (.step 22 (.sum 19 19 0x260a92e0b1e02c4204c31028923b0f432740a0790d81a071e44a0c800070f9d02a0c41a168d0551a8f23858420) (.sum 15 12 0x1054d091223302c281451d88280c2860a85068a355420))) (.step 22 (.step 40 (.sum 18 17 0x602a2b058340859118c02c05070e476481407c140614844280d0f0640010150641a0d1aa6420) (.sum 18 14 0x280a8ac160d0308446500b0941c111d94050061480c1270150d41a1108b8420)) (.step 43 (.step 23 (.step 40 (.sum 14 11 0x102bd09244680bb02c51db0503050c284159420) (.step 38 (.sum 16 19 0x302b840624167c243446782c282644483c0a2c7624306850243698542c1a3c6a246e204ccc20) (.sum 17 19 0x3a0aec80c5c16121d790904889902ef0162809968906c0a523b170c2486c2c18102b1b1aa48dc704c))) (.step 40 (.sum 20 18 0x1302b0e408484460982e0640a34476900500640e07c14050520c4280e43c0d418204000143e480560b46a13402) (.step 38 (.sum 16 19 0x302b840624167c243446782c282644483c0a2c7624306850243698542c1a3c6a246e204ccc20) (.step 28 (.step 44 (.sum 15 19 0x901920b342460584098a24240a28ec30c28282436681d4150a0d546a48dc4130c2c5420) (.step 54 (.step 39 (.sum 16 18 0x302b84060c16340c6424082e602c20264448140a247624304436604e441a446e18581402) (.step 57 (.step 58 (.step 45 (.step 49 (.sum 20 22 0x1582b64c06bb43a554441c82e3302c19026524484a40ac647629430b84363fc0e3fc3c31c187f400550565246ecf8722e4223306239402) (.sum 21 22 0x805780406222220380b81204ce04485823b1c10c13886c4040e2021e0b106022070804002202b3811bb5c0e46c0741c211088188bb0b41c402)) (.sum 17 18 0xa05664062a0b1409868902c401a05311d83860443652070d0628800446ec8391d0882098205a)) (.step 58 (.sum 19 21 0x32476260e9801c8e2370605438890191183e200643a3886c390c034171b02b6404c49080420c42c163c81ce10186a013c400) (.sum 16 16 0x182b5c061c1618263448144064761c3034360c3c1c189400346ed87248743c22))) (.step 49 (.sum 15 17 0x102b482d50eae124c44405de0b14133c0a58ed10d8e0c485670d821c90314402) (.step 47 (.step 46 (.sum 18 19 0x1382a4f0580c081d118d02c25028447668141a436670380c3c0500210540b06a346a0d088e42034170c85e) (.step 45 (.step 48 (.step 58 (.sum 15 9 0x240628185120618405620c081d042c085a) (.step 58 (.sum 18 19 0xc02b81018841679090c446780b0a02641120a476210c1a050210d8986029068e46a211b8e074061332420) (.sum 15 19 0x20a92031c16384860b0413144818ec30c1c281436209ce152235146e40e8f08042d105e))) (.sum 18 17 0x5c1631090282e300b040261d0284476210d8b40e05060806080150f46a211b8085a15008585e)) (.sum 17 15 0x500ad8868c40c421d190918058a026223b180e088356072302c51080c0b8585a))) (.step 45 (.step 48 (.sum 16 18 0x202b640634242446302c10263448341014761c30105090563060141a10725420085a185e) (.step 58 (.sum 20 21 0x8b02b3e4066b4347f40c0143a8b4440a02e3002c4a8261f448104760fc30044183a8388b0561f46e960728207445062144023f85e) (.step 51 (.sum 21 20 0x101582d05888848024460a8171100b06804c164100e2020d11d8a086c0c4180b2000170f8a00c142054230331411b8088401085e) (.step 58 (.sum 18 20 0x600ace4060f059843af10918444320bbc02c500987448511d83c30410d8541824180c0540d1a9046e701d19402) (.step 51 (.sum 19 18 0x100150a82e1c0582809836205d410608ecb10d8b6140c4180e070d100368332c46e580983e168aa013b85e) (.step 51 (.sum 16 15 0xc02bc434440cc444202e302644183038c0568066607240746062085ac402) (.sum 16 19 0x24060c16140c6424082e602c20261448240424760c3044363060c054141a3066146a446e1074))))))) (.sum 17 19 0x5c0ad2819c43a2a0425110405c702c64133902a68ec543c1c1c2900120ad70729a10261688804705e)))))) (.sum 15 20 0x60571018a0b1c3af8487118817782c504c9121e052c76286090d8c2a0c1a38d521b12372402))) (.sum 18 15 0x602a19058240c030905446320b05c1c0b1d8c85004148603846150841a0b08a2c20))))) (.step 23 (.sum 18 20 0x3e0ae840683058a4462c0b9802651120ac0a611d8a430510d8940e490004c3e401580c1a971a9446e19109a420) (.step 49 (.step 40 (.sum 16 19 0x502b64062c16e4247446282ef02c50263448740a54761c3070505436246a346e542010625402) (.step 48 (.step 50 (.sum 16 18 0x8406341610643c24482c182644480c0a1c76243078503436385610601c1a4c6a346e7c20) (.sum 18 19 0xa82b410182c160619154242b119382c1a09884482f0286c76110c0b8500b0d858601b0685c6a0b1ba0c20)) (.sum 18 20 0x511d9046e0d1a8906030158744861111843a410d83c30320bbc02c600ad4026f109054180f059c40a390199402))) (.sum 16 17 0x502b84069c241446782c282644483c0a2c76243078562c1a3c6a446e6c42cc202062))))))))))
  ⟨⟨⟨⟨⟨j,⟨x,b1⟩⟩,⟨⟨B,N⟩,⟨b5,I⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,a2⟩⟩⟩⟩,⟨⟨⟨E,⟨t,q⟩⟩,⟨⟨L,a1⟩,⟨e5,A⟩⟩⟩,⟨⟨⟨Xh,W⟩,⟨c0,c2⟩⟩,⟨⟨F,c4⟩,⟨h3,J⟩⟩⟩⟩⟩,⟨⟨⟨⟨g0,⟨j2,a6⟩⟩,⟨⟨s2,S⟩,⟨V,a3⟩⟩⟩,⟨⟨⟨g8,r5⟩,⟨d7,c3⟩⟩,⟨⟨e3,n⟩,⟨j5,r7⟩⟩⟩⟩,⟨⟨⟨v1,⟨u8,y1⟩⟩,⟨⟨l0,v0⟩,⟨C5,plusadv35⟩⟩⟩,⟨⟨⟨plusaug14,plusaug26⟩,⟨plusaug75,plush1⟩⟩,⟨⟨plush2,plusintI⟩,⟨plusparA,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v:=by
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
 refine tree65haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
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
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
