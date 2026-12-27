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
private theorem tree65eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (P:0≤ b)
 (a7:0≤ -i+e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (p:0≤ yy)
 (a5:0≤ -g∨0≤ -yy)
 (K:0≤ -s∨0≤ l-2*s+o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (q:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (c1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (d5:0≤ -2*l+4*i+3*m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut102:0≤ (2)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(4))
 (pluscut106:0≤ (-2)-(d+R)∨0≤ (d+R)-(-1))
 (pluscut114:0≤ (-4)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(0))
 (pluscut12:0≤ (0)-(g-yy)∨0≤ (g-yy)-(4))
 (pluscut150:0≤ (8)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(12))
 (pluscut170:0≤ (4)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(8))
 (pluscut172:0≤ (4)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(6))
 (pluscut55:0≤ (-8)-(4*R+2*xr)∨0≤ (4*R+2*xr)-(-4))
 (pluscut6:0≤ (-4)-(4*R+2*xr)∨0≤ (4*R+2*xr)-(0))
 (pluscut67:0≤ (-12)-(4*R+2*xr)∨0≤ (4*R+2*xr)-(-8))
 (pluscut70:0≤ (0)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(2))
 (pluscut80:0≤ (-1)-(d+R)∨0≤ (d+R)-(0))
 (pluscut84:0≤ (-2)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(0))
 (pluscut98:0≤ (0)-(4*R-2*xr)∨0≤ (4*R-2*xr)-(4))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusyz:0≤ z):
 0≤1*k-1*s+1*d+2*z+1*i:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_27 (.branch 2 row68_11 row68_7)) (.branch 4 row68_9 (.branch 5 row68_8 row68_17))) (.branch 9 (.branch 7 row68_10 (.branch 8 row68_2 row68_3)) (.branch 10 row68_33 (.branch 11 row68_26 row68_0)))) (.branch 18 (.branch 15 (.branch 13 row68_79 (.branch 14 row68_206 row68_1)) (.branch 16 row68_36 (.branch 17 row68_205 row68_108))) (.branch 21 (.branch 19 row68_15 (.branch 20 row68_123 row68_95)) (.branch 22 row68_81 (.branch 23 row68_29 row68_14))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_60 (.branch 26 row68_163 row68_61)) (.branch 28 row68_164 (.branch 29 row68_12 row68_187))) (.branch 33 (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.add (.add (.mulL (-1) (.var 3)) (.mulL 2 (.var 5))) (.var 6)))) (.le (.num 0) (.sub (.add (.add (.mulL (-1) (.var 3)) (.mulL 2 (.var 5))) (.var 6)) (.num 4))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.add (.var 4) (.var 10)))) (.le (.num 0) (.sub (.add (.var 4) (.var 10)) (.neg (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))))) (.le (.num 0) (.sub (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))) (.num 0))))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 14) (.var 9)))) (.le (.num 0) (.sub (.sub (.var 14) (.var 9)) (.num 4))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.num 8) (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))))) (.le (.num 0) (.sub (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))) (.num 12))))) (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))))) (.le (.num 0) (.sub (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))) (.num 8))))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.add (.add (.mulL (-1) (.var 3)) (.mulL 2 (.var 5))) (.var 6)))) (.le (.num 0) (.sub (.add (.add (.mulL (-1) (.var 3)) (.mulL 2 (.var 5))) (.var 6)) (.num 6))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.add (.mulL 4 (.var 10)) (.mulL 2 (.var 18))))) (.le (.num 0) (.sub (.add (.mulL 4 (.var 10)) (.mulL 2 (.var 18))) (.neg (.num 4)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.add (.mulL 4 (.var 10)) (.mulL 2 (.var 18))))) (.le (.num 0) (.sub (.add (.mulL 4 (.var 10)) (.mulL 2 (.var 18))) (.num 0))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 12)) (.add (.mulL 4 (.var 10)) (.mulL 2 (.var 18))))) (.le (.num 0) (.sub (.add (.mulL 4 (.var 10)) (.mulL 2 (.var 18))) (.neg (.num 8)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.mulL 2 (.var 5))) (.var 6)))) (.le (.num 0) (.sub (.add (.add (.mulL (-1) (.var 3)) (.mulL 2 (.var 5))) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.add (.var 4) (.var 10)))) (.le (.num 0) (.sub (.add (.var 4) (.var 10)) (.num 0)))))))) (.branch 45 (.branch 43 row68_809 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))))) (.le (.num 0) (.sub (.sub (.mulL 4 (.var 10)) (.mulL 2 (.var 18))) (.num 4))))) row68_89)) (.branch 46 row68_107 (.branch 47 row68_18 (.leaf (.lt (.add (.add (.add (.sub (.mulL 1 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 4))) (.mulL 2 (.var 6))) (.mulL 1 (.var 7))) (.num 0)))))))))
  (.step 20 (.step 39 (.sum 16 11 0x24040c2c445e4c0a402834106438084e845c4c0c1412) (.step 29 (.step 37 (.sum 17 11 0x111789094803a721c130b0805014121a082303118152404) (.step 44 (.step 38 (.sum 14 7 0x240430b0c0a50e084c4160c0c) (.step 45 (.sum 14 7 0xc2e901940a502084c616940c) (.sum 20 9 0x5f45ebfc5c4885a01c3041028144123f4100fc0803400))) (.step 45 (.step 44 (.sum 14 7 0xc2e901940a2129058616940c) (.sum 14 8 0x517a05850e0c3440a0c10503140a)) (.sum 20 9 0x5f45ebfc5c4885a01c3041028144123f4100fc0803400)))) (.sum 18 11 0x2c2e29018c45e27028c02825040803a0a13a045c270303412))) (.step 27 (.step 45 (.sum 13 5 0x140260540d90b4c0c) (.step 13 (.sum 20 9 0x4101a0340001c305f45e0fc083f4104885abfc5c14412) (.sum 15 9 0x245e88b8216981b0c2420345040e063402))) (.step 13 (.step 45 (.step 38 (.step 44 (.sum 14 7 0x240430b0c0a50e084c4160c0c) (.step 44 (.step 37 (.step 29 (.sum 20 12 0xa240428c2c04400024302845e32c0a13410a64385203a2884a32c0c05412) (.step 39 (.sum 16 11 0x445e845c084e64380c2c401a141234104c0c4c0a2404) (.sum 14 8 0x30ba406502903a213985a517140c))) (.sum 14 7 0xc2e901940a2129058616940c)) (.sum 16 11 0x2404401a0c2c445e4c0a34106438084c80584c0c1412))) (.sum 14 7 0xc2e901940a502084c616940c)) (.sum 20 9 0x4101a0340001c305f45e0fc083f4104885abfc5c14412)) (.step 44 (.step 38 (.sum 14 7 0x240430b0c0a50e084c4160c0c) (.step 45 (.sum 14 7 0xc2e901940a502084c616940c) (.step 17 (.sum 14 6 0x206945e2088c10416a45c) (.step 33 (.step 27 (.step 19 (.sum 15 9 0x101a104c917881110362870616a22e0c0c) (.step 21 (.step 12 (.sum 17 13 0x1c2e320314068604e602a600c29178584824100c261016a88b84c0c) (.sum 17 14 0x385c6406280d0c09cc054c018522f0b0904820c0420c261016a88b84c0c)) (.step 12 (.sum 15 10 0x80d102710550060a01245e2044616a22e0c0c) (.sum 15 11 0x4068813882a8030500922f10228084616a22e0c0c)))) (.step 12 (.sum 12 2 0x818836) (.sum 12 3 0x818836842))) (.sum 14 10 0x206945e2088c105058c3490e1042917140c))))) (.step 44 (.step 20 (.step 34 (.step 41 (.step 43 (.step 16 (.step 31 (.sum 14 7 0xc023079c1070e203e2080c12) (.step 40 (.step 42 (.sum 15 11 0x317a62e085670a920f86170828182cb0486082406) (.step 27 (.sum 17 12 0x80d1100848bc0c0a220f03091206cc4388029101508040240c) (.step 25 (.sum 17 12 0x80d4100848bc0c0a220f030912820c0328029101508040240c) (.step 32 (.step 12 (.sum 12 2 0x818836) (.step 33 (.sum 12 3 0x818836842) (.step 17 (.step 45 (.step 25 (.sum 12 2 0x836832) (.sum 15 10 0x6172406281480ca01f084020a06168a2e140c)) (.sum 14 6 0x206945e2088c10416a45c)) (.sum 14 10 0x206945e2088c105058c3490e1042917140c)))) (.sum 17 12 0x4202040684858245e1605030912820843810204014880a8440c))))) (.sum 17 12 0x80d1100848bc0c0a220f030912820c4382028401488040240c))) (.step 45 (.step 37 (.step 29 (.sum 20 12 0xa240428c2c04400024302845e32c0a13410a64385203a2884a32c0c05412) (.step 39 (.step 16 (.sum 16 8 0x2402141ea438084e0856405a1020440c) (.step 31 (.sum 14 9 0xc023079c10f0e203e41688205031412) (.step 42 (.sum 15 8 0x185c901a01f305410ac2169a2e2412) (.step 32 (.sum 15 14 0x61724064804717920f1828382db0e0420285260a8c169010440c) (.sum 17 12 0x4202040684858245e1605030912820843810204014880a8440c))))) (.sum 14 8 0x30ba406502903a213985a517140c))) (.sum 14 7 0xc2e901940a2129058616940c)) (.step 17 (.sum 14 6 0x206945e2088c10416a45c) (.step 33 (.step 27 (.step 42 (.sum 12 5 0x836c38854c5cc12) (.step 19 (.sum 15 9 0x101a104c917881110362870616a22e0c0c) (.sum 13 11 0x517b8b885a42a30e106d028413505a828c0c))) (.step 12 (.sum 12 2 0x818836) (.sum 12 3 0x818836842))) (.sum 14 10 0x206945e2088c105058c3490e1042917140c))))) (.sum 15 9 0x240418583029a08243880a421586061412)) (.step 42 (.sum 15 11 0x30b92030c5e1050304060b084490a4e15262e2c12) (.step 37 (.step 29 (.sum 20 12 0xa240428c2c04400024302845e32c0a13410a64385203a2884a32c0c05412) (.step 25 (.sum 13 9 0xc0262f3029050c16419214a8b8c0c) (.step 35 (.step 39 (.step 16 (.step 36 (.step 27 (.step 43 (.step 30 (.step 45 (.step 40 (.sum 15 10 0x617240628149038828405210ac6168a2e140c) (.step 32 (.sum 15 10 0x61724062814903881e084080a46168a2e140c) (.sum 15 12 0x480830b222f4c0a8051105901b543810804143a2e4c0c))) (.sum 14 8 0x517a45c216905240a14163030c0a)) (.sum 14 12 0x300a45e9028c1e80a241640db43820f3c5c208240c)) (.sum 15 12 0x480830b222f4c0a8051105901b543820a8215ba2e4c0c)) (.step 25 (.sum 12 2 0x836832) (.step 40 (.sum 15 12 0x185c9019a2f2c0a6050d059019084620a1c14ba2e2c0c) (.step 32 (.sum 15 12 0x185c9019a2f2c0a6050d05901908402091c14ba2e2c0c) (.step 30 (.step 43 (.sum 15 12 0x185c9019a2f2c0a6050d059019103ce0a4215ba2e2c0c) (.sum 15 12 0x480830b222f4c0a8050904220b543820a0215ba2e4c0c)) (.sum 15 12 0x480830b222f4c0a8050904220b543820782103a2e4c0c)))))) (.sum 14 12 0x300a45e9028c1e80a1410905b4382123c5c208240c)) (.step 16 (.sum 16 12 0x2402445e141e4028441664380846084e4052845c1020440c) (.step 40 (.step 25 (.step 45 (.step 43 (.sum 15 10 0x617240628149038828405210ac6168a2e140c) (.step 27 (.sum 15 12 0x480830b222f4c0a8051105901b543820a8215ba2e4c0c) (.sum 12 2 0x836832))) (.sum 14 8 0x517a45c216905240a14163030c0a)) (.sum 15 12 0x185c9019a2f2c0a6050d059019084620a1c14ba2e2c0c)) (.sum 16 14 0x142e44064c02a45e4c1ea0280c10a4168c3810467050d45c4820940c)))) (.sum 15 11 0x30b9203345e5814c0a1a0b103a109cc14ba2e2c0c)) (.sum 15 12 0x480830b222f4c0a8050904220b5438108c4153a2e4c0c)))) (.sum 15 11 0x30b9203345e5814c0a1a0b084a60a4416322e2c0c)))) (.sum 16 12 0x24040c2c445e4c0a40283410441664380844845c4c0c1412)) (.step 33 (.step 45 (.step 37 (.step 29 (.sum 20 12 0xa240428c2c04400024302845e32c0a13410a64385203a2884a32c0c05412) (.step 39 (.step 27 (.step 42 (.sum 12 5 0x836c38854c5cc12) (.sum 16 13 0x24040c2c4414445e0c0a402820369438084e1054745c441c0c0c)) (.sum 16 13 0x445e845c084ea43840360c2c4028441c141234100c0c0c0a2404)) (.sum 14 8 0x30ba406502903a213985a517140c))) (.sum 14 7 0xc2e901940a2129058616940c)) (.step 17 (.sum 14 6 0x206945e2088c10416a45c) (.step 27 (.step 42 (.sum 12 5 0x836c38854c5cc12) (.step 19 (.sum 15 9 0x101a104c917881110362870616a22e0c0c) (.step 41 (.step 21 (.step 40 (.step 29 (.step 12 (.sum 16 12 0x301a4027802aa018645e3022140e283a1854405a845c240c) (.sum 16 13 0x301a4027802aa018645e3022140e283aa0421854405a845c240c)) (.step 12 (.step 31 (.step 37 (.sum 16 14 0x2404201a0c2c08265414445e202228369c38103e084a18546c5c4c0c) (.sum 18 14 0x110b904061c0684027200a820183917870220c0d8783a10128385481170a40c)) (.sum 17 12 0x180d1009c4030645e1811050383074803e14281016a08b8240c)) (.step 31 (.step 37 (.sum 16 14 0x2404201a0c2c08265414445e202228369c38103e084a18546c5c4c0c) (.sum 18 15 0x442e41018701a1009c802a08060e45e1c08830361e0e8204210128385481170a40c)) (.sum 17 13 0x301a201388060c8bc30220a07060e9007c204214281016a08b8240c)))) (.sum 14 11 0x81a20a8c14517882220da4382140852717140c)) (.step 12 (.sum 15 10 0x80d102710550060a01245e2044616a22e0c0c) (.sum 15 11 0x4068813882a8030500922f10228084616a22e0c0c))) (.sum 16 13 0x445e845c105a1058205254381036302810270822341c081a2414)))) (.step 12 (.sum 12 2 0x818836) (.sum 12 3 0x818836842))))) (.sum 14 9 0x145e917104290e0c3440a141c5058c10))) (.sum 15 8 0x203491786050c24282110e202c240c))))))
  ⟨⟨⟨⟨⟨P,⟨a7,J⟩⟩,⟨E,⟨d8,d3⟩⟩⟩,⟨⟨w,⟨e0,j⟩⟩,⟨y,⟨a9,p⟩⟩⟩⟩,⟨⟨⟨a5,⟨K,r⟩⟩,⟨d4,⟨q,c1⟩⟩⟩,⟨⟨d5,⟨W,f⟩⟩,⟨rowX63,⟨L,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨b1,⟨plusaug0,plusaug14⟩⟩,⟨plusaug2,⟨plusaug26,plusaug90⟩⟩⟩,⟨⟨pluscut102,⟨pluscut106,pluscut114⟩⟩,⟨pluscut12,⟨pluscut150,pluscut170⟩⟩⟩⟩,⟨⟨⟨pluscut172,⟨pluscut55,pluscut6⟩⟩,⟨pluscut67,⟨pluscut70,pluscut80⟩⟩⟩,⟨⟨pluscut84,⟨pluscut98,plusparA⟩⟩,⟨plusparK,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤1*k-1*s+1*d+2*(a%2)+1*i:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree65eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - previous;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
