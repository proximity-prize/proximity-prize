import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

section ProofsCompanionEb65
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
end ProofsCompanionEb65

section ProofsCompanionLg68
set_option linter.all false

section UnitCompanionQb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (y:0≤ H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (d7:0≤ -d+o-z+i)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (c2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (M:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (d3:0≤ -2-k∨0≤ k)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintD:0≤ -d-1∨0≤ d)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparK2:0≤ -k∨0≤ k-2):
 0≤5*k-1*l-8*s-1*a+1*d+8*o-4*z+34*i-16*b+12*yy-4*R+7*H+6*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rB) (.leaf rC))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_7)) (.branch 4 row68_8 (.branch 5 row68_4 row68_5))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_13 row68_10)) (.branch 10 row68_2 (.branch 11 row68_3 row68_33)))) (.branch 18 (.branch 15 (.branch 13 row68_26 (.branch 14 row68_0 row68_80)) (.branch 16 row68_1 (.branch 17 row68_20 row68_205))) (.branch 21 (.branch 19 row68_15 (.branch 20 row68_19 row68_114)) (.branch 22 row68_29 (.branch 23 row68_14 row68_24))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_23 (.branch 26 row68_37 row68_72)) (.branch 28 row68_222 (.branch 29 row68_58 row68_66))) (.branch 33 (.branch 31 row68_74 (.branch 32 row68_60 row68_384)) (.branch 34 row68_189 (.branch 35 row68_387 row68_587)))) (.branch 42 (.branch 39 (.branch 37 row68_163 (.branch 38 row68_12 row68_16)) (.branch 40 row68_31 (.branch 41 row68_430 row68_588))) (.branch 45 (.branch 43 row68_293 (.branch 44 row68_428 row68_567)) (.branch 46 row68_62 (.branch 47 row68_424 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.sub (.mulL 5 (.var 0)) (.mulL 1 (.var 1))) (.mulL 8 (.var 2))) (.mulL 1 (.var 3))) (.mulL 1 (.var 4))) (.mulL 8 (.var 5))) (.mulL 4 (.var 6))) (.mulL 34 (.var 7))) (.mulL 16 (.var 8))) (.mulL 12 (.var 9))) (.mulL 4 (.var 10))) (.mulL 7 (.var 11))) (.mulL 6 (.var 13))) (.num 0)))))))))
  (.step 27 (.step 20 (.step 44 (.step 39 (.sum 19 13 0x1e4401406c5106a22000143e138282917828140941cc409c2a1610a0b32404) (.step 41 (.sum 17 18 0x485c443c1220090b0b810140e160a0917830500c1006050709888642446b2267213980a43c16) (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 42 (.sum 14 5 0x1c14312a0542168c16) (.sum 13 5 0xc4a82a61610b4c16)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.step 33 (.sum 12 2 0x84285a) (.sum 16 13 0x34402036441a1c14145e2042140aa44cc04e1053185844167404)) (.step 45 (.sum 13 4 0x606304289485a) (.sum 19 15 0x2d0e8381b0c4061c83441020160a0445e0e0502d0c836232cc4c8d09c4014d902d00c16))))))))) (.step 43 (.step 41 (.step 39 (.sum 21 13 0x4b440076043f10000387c0e4140f22f05a0a03a8380f4468d0270f01488082c78404) (.sum 17 18 0x485c443c1220090b0b810140e160a0917830500c1006050709888642446b2267213980a43c16)) (.step 39 (.step 46 (.sum 20 17 0xd42e1a43c264400d42c1a4180643e1145e0a8281841c1a432b804e1e05213056270584285c1a41619404) (.sum 15 13 0x1c40206c906b2001c1418bc302a827085330ac417120b3c04)) (.step 40 (.sum 19 18 0x5a171643c238802d0b0b20c0143e138bc100a09e0516432e6899a813974280a8533f0acd21607e1206c04) (.sum 15 16 0x2874510041b141a18bc5028a194c4cb09c6140829885620b0309060b3c04)))) (.step 39 (.step 41 (.sum 21 13 0x4b440076043f10000387c0e4140f22f05a0a03a8380f4468d0270f01488082c78404) (.sum 17 16 0xa1d0a0d90830d41a9e000717908707c10320e050cb009c6053442b0b090182cac04)) (.step 41 (.sum 17 18 0x485c443c1220090b0b810140e160a0917830500c1006050709888642446b2267213980a43c16) (.sum 17 17 0x143a141b190490830d41a0e2f210e0f820640a0a1961133309c6053742b0b090182cac04))))) (.step 41 (.step 39 (.step 42 (.sum 19 16 0xa8800c0d89a030641a06810070380e0643414048bc0c0a00a231304e0c0a558150e20b02404) (.sum 19 16 0x2874431004c1b1541826835150003a2f0a82817838050c822234304e2e0a45a150960b07404)) (.sum 17 16 0x1a1d09100a8101c0e0e060b05048bc30280a050d0c8588d4c4cdc2730148782c2404)) (.step 42 (.sum 16 11 0xc402c061c08bc140c5e1446444c1853f85444163c04) (.step 39 (.step 46 (.sum 17 15 0x90e868806418061f0d17860508c1c12191511b409c40531c2a22170182c9404) (.step 43 (.sum 15 13 0x1c40206c906b2001c1418bc302a827085330ac417120b3c04) (.sum 17 16 0xa1d0a0d90830d41a9e000717908707c10320e050cb009c6053442b0b090182cac04))) (.step 33 (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 44 (.sum 13 5 0xc4a82a61610b4c16) (.sum 18 14 0x11100241239060445e1c0a118422b040c40a21118344a81130c053241603c24)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.sum 12 2 0x84285a) (.step 45 (.sum 13 4 0x606304289485a) (.sum 21 17 0x3a43a2481b249068a081011c0e0a60605117846050034101d21907d119c68996104e280298a8151740b40b416))))))) (.step 40 (.sum 18 16 0xd0e864400e0d8741a0b178684211028343271132584e121404053061501c24170591c04) (.sum 17 16 0x1a1d19100706c741a162f0810888143432be267213890a040530c2a07090b82d1c04))))))) (.step 41 (.step 39 (.step 20 (.sum 21 13 0x4b440076043f10000387c0e4140f22f05a0a03a8380f4468d0270f01488082c78404) (.step 34 (.step 42 (.sum 22 16 0xb51001e0361c50183c04403902016c0e0050f816c0c7110500f45e03c0a09404e02814a5d0542f90582d404) (.sum 19 16 0x2874431004c1b1304450831150003a2f0a82817838050c822234304e2e0a45a150960b07404)) (.step 42 (.sum 19 17 0x241e08874490181022044080181c03031a20a0145e02050110c80a230d04e100a50c150920b03404) (.sum 18 17 0x641e310e8240618110c408d10001c0e07030345e0c0a0c4320d11a704e601487054090589404)))) (.sum 19 18 0x52171443c148585f0202a070640c1582819178220800c0a0684c510c842234844ccd09cc01483e0b02404)) (.step 34 (.step 42 (.sum 16 11 0xc402c061c08bc140c5e1446444c1853f85444163c04) (.step 20 (.step 39 (.step 46 (.sum 18 16 0x90791440040d82418050f8645e260a044101907044260511b904e0c149385c390584404) (.sum 18 16 0x19078343a37100b836441117418df0004c14151786c0a0d0cb504e1a14c585c3f05a3404)) (.step 33 (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 44 (.sum 13 5 0xc4a82a61610b4c16) (.sum 16 18 0x841e142e243c2440142c40361c12a418145e08286842240a2432244ac44c205378581404)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.sum 12 2 0x84285a) (.step 45 (.sum 13 4 0x606304289485a) (.sum 17 13 0x24400a0309048c810245e1c140e108888d044c80271814c40a8e05a))))))) (.step 40 (.sum 18 17 0x643a25100503628110441807038445e2c108740a190cae44cfc13878501c14c34241d059c404) (.sum 17 17 0x343a32200e0d8e0887418162f0810888143432be267213890a040530c2a07090b82d1c04)))) (.step 39 (.step 46 (.sum 17 15 0x90e868806418061f0d17860508c1c12191511b409c40531c2a22170182c9404) (.sum 18 16 0x19078343a37100b836441117418df0004c14151786c0a0d0cb504e1a14c585c3f05a3404)) (.step 33 (.step 45 (.sum 12 2 0xc4c85a) (.step 45 (.sum 15 9 0xc5e80b4614dc27144618803070a053c04) (.step 45 (.step 44 (.sum 13 5 0xc4a82a61610b4c16) (.sum 18 14 0x11100241239060445e1c0a118422b040c40a21118344a81130c053241603c24)) (.step 45 (.sum 17 11 0x910018246408122f1111a0898f84e302996168182ce404) (.step 45 (.sum 12 2 0x84285a) (.step 45 (.sum 13 4 0x606304289485a) (.sum 18 16 0x290e81440320d990440906074081f038d40c09178382817040a43279133304e1c14db05a))))))) (.step 40 (.sum 18 17 0x643a25100503628110441807038445e2c108740a190cae44cfc13878501c14c34241d059c404) (.sum 17 17 0x343a32200e0d8e0887418162f0810888143432be267213890a040530c2a07090b82d1c04)))))) (.step 42 (.sum 16 11 0xc402c061c08bc140c5e1446444c1853f85444163c04) (.step 39 (.step 46 (.sum 22 18 0x2850783fc2e1fd0f009c400ff0b0a10441fd060bfc0802d0f85a45e2510287f43231511b2804e3c214c0505455c17178404) (.step 26 (.sum 15 16 0x483c50c121d0c40206c50a8a047c0018bc3071219704e30a6417101a7c04) (.sum 15 12 0x283c30c0e2008367800317860e504e10a6505881a3c04))) (.step 33 (.sum 17 18 0x1283c1c2e1a1e070b0506c4044420c1702048bc984216050d0c8988c444a96262014c40a88404) (.step 26 (.step 17 (.sum 17 19 0x90c0a8740c40141b090a820881418120405178304468420e1007028a864f44cd4270e14c8068f404) (.step 17 (.step 40 (.sum 17 18 0x28bc385330285c139e89850420620110e8287010342219030c0185424240a0d0502858109404) (.sum 17 21 0x2c30221d03100406c2c2a0a0d0b0202804145e0811050e0608414200a05110c96899404e20280e14ca0691404)) (.sum 16 21 0x1c30243a10361c2a141a0c080c5e0822143830421410141c0c200c0a2432844cd04e2053085430349c04))) (.step 40 (.sum 15 16 0x18605100a0d0c5e28706108a0e644cf09c614082988541848305881a3c04) (.step 36 (.sum 12 3 0xc0284884e) (.step 36 (.sum 19 18 0xa20f0d4302488039048a0220c41a1781c21178621c0e40a78091691329027020501c0a613090d01a38404) (.sum 15 16 0x18605100a0d0c5e287050288244c4cb09c614082998541848305881a3c04)))))))))))
  ⟨⟨⟨⟨⟨b0,⟨b1,y⟩⟩,⟨P,⟨a8,e1⟩⟩⟩,⟨⟨b8,⟨b2,d6⟩⟩,⟨Q,⟨b9,u⟩⟩⟩⟩,⟨⟨⟨a3,⟨a5,d7⟩⟩,⟨A,⟨d8,c2⟩⟩⟩,⟨⟨r,⟨e5,c9⟩⟩,⟨V,⟨K,G⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,⟨h,w⟩⟩,⟨M,⟨d2,F⟩⟩⟩,⟨⟨I,⟨b4,J⟩⟩,⟨d3,⟨W,old62⟩⟩⟩⟩,⟨⟨⟨plusaug0,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusaug35,plusde⟩⟩⟩,⟨⟨plusintD,⟨plusintD2,plusintO2⟩⟩,⟨plusone62,⟨plusparK2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤5*k-1*l-8*s-1*a+1*d+8*o-4*(a%2)+34*i-16*b+12*yy-4*R+7*H+6*v:=by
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
 refine tree68qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - r32;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQb68

section UnitCompanionLg68
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68lg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (f:0≤ i-b)
 (b1:0≤ -i+e)
 (y:0≤ H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (d7:0≤ -d+o-z+i)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a0:0≤ 1-rB)
 (e0:0≤ 1-rC)
 (xv:0≤ v-xr+rB+yr)
 (yv:0≤ v+rC)
 (logscore:0≤ k-l+d+5*i-b+yy+v)
 (old62:0≤ k-l+5*i+yy+v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug13:0≤ -1+d∨0≤ -d):
 0≤3*k-2*l-1*s+3*a-1*d+1*o-4*z+15*i-3*b+5*yy+2*v:=by
 by_contra! bad62
 rcases plusaug13 with plusaug13|plusaug13
 ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
  ·linarith only[Q,a5,a8,b1,b4,b8,bad62,d6,d7,e1,f,old62,plusaug0]
  ·linarith only[D,Q,V,a0,a5,a8,b4,bad62,e0,e1,f,j,old62,plusaug0,plusaug13,xv,y,yv]
  ·linarith only[a5,a8,b4,bad62,e0,e1,f,j,logscore,old62,plusaug0,plusaug13,yv]
 ·linarith only[a5,a8,b4,b8,bad62,d6,d7,e1,f,logscore,old62,plusaug13]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68lg (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .lg k l s a d o i b yy P R H T v):
 0≤3*k-2*l-1*s+3*a-1*d+1*o-4*(a%2)+15*i-3*b+5*yy+2*v:=by
 have old62:=row_e r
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
 obtain ⟨na,nb,nc⟩:=op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 subst zd
 refine tree68lg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb we je ex ey;omega
 ·clear * - nc je na ey;omega
 ·clear * - pa;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionLg68
end ProofsCompanionLg68

section ProofsCompanionHb64
set_option linter.all false

section UnitCompanionQa64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64qa {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a9:0≤ -2*l+4*i+3*m)
 (p:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤2*k+1*a+3*z+6*i-4*b+2*T:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf w) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rA) (.leaf rB)) (.branch 25 (.leaf rC) (.leaf rD))))))
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_25 row68_9)) (.branch 4 row68_8 (.branch 5 row68_4 row68_18))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_33 row68_26)) (.branch 11 (.branch 10 row68_1 row68_36) (.branch 12 row68_39 row68_15)))) (.branch 20 (.branch 16 (.branch 14 row68_114 (.branch 15 row68_38 row68_160)) (.branch 18 (.branch 17 row68_816 row68_497) (.branch 19 row68_54 row68_12))) (.branch 23 (.branch 21 row68_16 (.branch 22 row68_20 row68_331)) (.branch 25 (.branch 24 row68_102 row68_69) (.branch 26 row68_89 (.leaf (.lt (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 12))) (.num 0))))))))
  (.step 23 (.sum 12 2 0x82ec28) (.step 22 (.sum 12 2 0x82cc28) (.step 23 (.sum 14 5 0xc3480b94127028c06) (.step 22 (.sum 14 5 0xc3480b14127028c06) (.step 23 (.step 16 (.step 22 (.step 25 (.sum 12 2 0x83282c) (.step 25 (.step 13 (.step 11 (.sum 15 13 0xc34306490c10171020483c406880b14142824f02a2021400) (.sum 15 13 0xc34506490c20171020483c406880b14142824f02a2022400)) (.sum 16 14 0x243430323430482e142824223020641e301a1c186410140ea40ac404)) (.sum 14 5 0xc3460c882c90a1412))) (.sum 13 6 0x1059426410507981940a)) (.step 11 (.sum 17 9 0x4c349218100b848548020820e0805828242c08) (.sum 17 11 0x130d24860802e121520082083820160a090b020480c2400))) (.step 16 (.sum 13 6 0x105d426410507981940a) (.step 18 (.step 11 (.sum 15 9 0x1434886020b861508243040d07040b0c02) (.step 25 (.sum 16 11 0x34341032c430202e1c2a40244020841c1816140a2c02) (.step 25 (.sum 14 9 0x143440c8c3080b8c2af0a0816d028c00) (.sum 15 9 0x1434806430c10170c2a78502058a040c00)))) (.step 18 (.step 11 (.sum 16 9 0x24348430082e142a18243820741c10161408) (.sum 16 11 0x24348430082e142a38243820741c1016140814061400)) (.step 18 (.step 11 (.sum 14 10 0x50d3c3030a8c28409102090708163019402) (.sum 14 9 0x143490c0c2a90a2024205940a5019c02)) (.sum 12 4 0x82e824c0ac00))))))))))
  ⟨⟨⟨⟨I,⟨g9,c5⟩⟩,⟨d6,⟨h2,c6⟩⟩⟩,⟨⟨h0,⟨h,M⟩⟩,⟨⟨F,S⟩,⟨C,a9⟩⟩⟩⟩,⟨⟨⟨p,⟨g8,a2⟩⟩,⟨⟨e5,score62⟩,⟨plusadv12,plusaug26⟩⟩⟩,⟨⟨plusaug29,⟨plusaug32,plusboost62⟩⟩,⟨⟨plusboost63,plusbs⟩,⟨plusparA,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤2*k+1*a+3*(a%2)+6*i-4*b+2*T:=by
 have score62:=row62c r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree64qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r3;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQa64

section UnitCompanionHb64
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0≤ i-b)
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (d4:0≤ -2*d+o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (D:0≤ 2+yy+v-g)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (h6:0≤ -4-xr+uu∨0≤ xr-uu)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (h0:0≤ -k+2*a∨0≤ -4+k-2*a)
 (score62:0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusaug96:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut10:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (pluscut2:0≤ (-4)-(4*g-1*xr+rB)∨0≤ (4*g-1*xr+rB)-(0))
 (plusnnB:0≤ b)
 (plusnnI:0≤ i):
 0≤2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_69 (.branch 2 row68_11 row68_25)) (.branch 4 row68_7 (.branch 5 row68_4 row68_5))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_13 row68_10)) (.branch 10 row68_2 (.branch 11 row68_33 row68_26)))) (.branch 18 (.branch 15 (.branch 13 row68_0 (.branch 14 row68_35 row68_80)) (.branch 16 row68_1 (.branch 17 row68_108 row68_19))) (.branch 21 (.branch 19 row68_123 (.branch 20 row68_95 row68_81)) (.branch 22 row68_29 (.branch 23 row68_14 row68_22))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_40 (.branch 26 row68_454 row68_181)) (.branch 28 row68_209 (.branch 29 row68_21 row68_124))) (.branch 33 (.branch 31 row68_117 (.branch 32 row68_455 row68_634)) (.branch 34 row68_398 (.branch 35 row68_347 row68_817)))) (.branch 42 (.branch 39 (.branch 37 row68_54 (.branch 38 row68_163 row68_164)) (.branch 40 row68_99 (.branch 41 row68_112 row68_252))) (.branch 45 (.branch 43 row68_187 (.branch 44 row68_604 row68_810)) (.branch 46 row68_27 (.branch 47 row68_6 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 9 (.var 7))) (.mulL 1 (.var 8))) (.mulL 2 (.var 9))) (.mulL 1 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 30 (.sum 13 7 0x5019818c10a2f20f28b5446) (.step 33 (.step 20 (.step 16 (.sum 19 17 0x84320686d4d028701004c2c05820200a09a2f02c2214824050d0a81e090421c80019021722e08418) (.step 43 (.sum 21 17 0xbc368d6050140801f858184142f20b10b1787c85c0a40e0261a009070aa0785d0421f02b1311702e88c1241a) (.step 44 (.step 42 (.sum 14 11 0x140a30b2028917a41c2108c384150858916a446) (.step 39 (.step 40 (.sum 17 11 0x50d848145c06420a191781869504ef82822150488c241a) (.sum 17 15 0xd0dae81420201616170408050b45e0e11310482868504232002014048b8441a)) (.sum 17 14 0x886df40a1e16050507821045e1e11090d0e084840048270c15028b8841a))) (.step 31 (.sum 17 18 0x786d2c0a6203140805858a41030145b178485c241e061a41070407c7042102c11169688c241a) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.sum 17 18 0xc86de40a2810130b258202028922f110c118444412320e141098800e026202b09170e834e418) (.sum 16 18 0x2436840a440630200c2c6c104028645e24300c222412441c203e10424400243a2026141a))))))) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.step 16 (.sum 16 14 0x345e845c283c143620260c221020141a241814120c10b40a34062400) (.sum 16 18 0x2436c40a20201c2c5c100828645e24221412441c203c304244004026145c1402241a4418)) (.step 18 (.step 39 (.step 40 (.step 36 (.step 37 (.sum 16 17 0x8240c36cc0a242c845e2422241e183c404220260848084a10505c5a445c6c46141a) (.step 37 (.sum 15 14 0x2a05142c10511178611141c2078810a025105088b49170a014446) (.sum 12 2 0x84a84e))) (.step 36 (.sum 14 10 0xd028c2c9178c2220f1042212245a5172446) (.step 36 (.step 37 (.sum 14 10 0xb028c2c9178c224108848212a45a3172446) (.step 37 (.sum 15 14 0x2a05142c10511178611141c2078810a025105088b49170a014446) (.sum 12 2 0x84a84e))) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.sum 15 17 0x1436c81450b0414445e18451079a09204228010098a04205028b85008a23241a)) (.sum 17 18 0x20482436c205110b01051045e1e112107840788042401309020609c645a3a2e05009488c441a)) (.sum 17 16 0x2012050d988144c061a160d0402051145e061a25070c0840c085a2d09009a88c241a))))) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.sum 19 16 0xc8640b0d9c605264060c85411050320b0ec5e018682a0f060210b4003004d091705a0d1e418) (.step 16 (.step 32 (.sum 15 16 0x286d902aa030c2a482cd178a18341e282420f12001040804c5021a2e241a) (.sum 16 15 0x1436840a140620200c2c2416345e142e141e1412183c240010401408545c)) (.step 18 (.step 40 (.step 37 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021288284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484a10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 37 (.step 38 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021308284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484c10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 38 (.sum 17 13 0x20240e1b43028980c3020262f120f068001c08102504130a0a0c45c) (.sum 12 2 0x84a84c))) (.step 38 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021308284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484c10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 38 (.sum 12 2 0x84a84c) (.sum 15 13 0x824386db02a603302098213178a0e34003810412a026245c))))) (.step 32 (.sum 15 16 0x286d902aa030c2a482cd178a18341e282420f12001040804c5021a2e241a) (.step 34 (.step 41 (.sum 15 14 0x3205140618589059a2f142e283c5048c22104040a0c149a2d3446) (.sum 15 13 0x824386df02a6033020882d304262f241268004140c29345c)) (.sum 15 13 0x824286d1029a032020482cb041a2f141248002111204345c)))) (.step 43 (.sum 15 15 0x609461b640a780c4080615141618207178a170c123078500082b4c5c) (.step 34 (.step 41 (.sum 16 13 0x2024c40a44060c2c2410645e24301042384460522056645a6446) (.step 20 (.sum 15 14 0xc129436b81550190100c2a582040a1a2f1c12208490004294c5c) (.sum 16 15 0x20252436a40a840640200c2a5c100828645e3412104244002052745c1402))) (.step 37 (.step 36 (.sum 15 13 0xc3618147018810241638bc5070a00184438108121025545c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.step 20 (.sum 14 13 0x82530dbc0a701902040a1c5e304941c5001848612a45c) (.sum 16 15 0x20252436fc0a840640200c2a0828645e34121042440024085848484abc5c)) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 37 (.step 20 (.sum 15 14 0x10128c3618147018810402838bc9048a0e140030887023025545c) (.step 36 (.sum 16 15 0x10251c36240a4c06302008284c5e2412141c3400484464084848fc5c3c04) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 15 15 0x4094a1b540a680c8080e08082868bc9049200084448104121025445c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46))))) (.step 20 (.sum 15 14 0xc129436b81550190100c2a582040a1a2f104248003020c254c5c) (.step 36 (.sum 16 15 0x10251c36240a4c06302008284c5e2412141c3400484464084848fc5c3c04) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 15 0x20252436b40a840640200c2a4c100828645e1042440024081048304a745c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))))))))))))))
  ⟨⟨⟨⟨⟨h,⟨q,y⟩⟩,⟨K,⟨p,J⟩⟩⟩,⟨⟨a7,⟨c6,a9⟩⟩,⟨d4,⟨U,V⟩⟩⟩⟩,⟨⟨⟨x,⟨t,e2⟩⟩,⟨d0,⟨M,c9⟩⟩⟩,⟨⟨C,⟨n,b9⟩⟩,⟨S,⟨Q,c4⟩⟩⟩⟩⟩,⟨⟨⟨⟨c3,⟨D,d9⟩⟩,⟨F,⟨l6,h3⟩⟩⟩,⟨⟨e7,⟨e5,h6⟩⟩,⟨g2,⟨h0,score62⟩⟩⟩⟩,⟨⟨⟨plusadv12,⟨plusaug0,plusaug2⟩⟩,⟨plusaug24,⟨plusaug81,plusaug95⟩⟩⟩,⟨⟨plusaug96,⟨pluscut10,pluscut2⟩⟩,⟨plusnnB,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-1*s+1*a-3*(a%2)+9*i-1*b+2*yy+1*H+1*v:=by
 have score62:=row62j r pr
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
 refine tree64hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey je na nb nc nd ne nf ng op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHb64
end ProofsCompanionHb64

section ProofsCompanionQa65
set_option linter.all false

section UnitCompanionTilt65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (f:0≤ i-b)
 (p:0≤ H)
 (M:0≤ a)
 (q:0≤ a-z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (c4:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (L:0≤ yy)
 (h:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (r:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ 2+2*w)
 (u:0≤ 2+2*w-xr+yr)
 (d9:0≤ -1-w∨0≤ w)
 (old62:0≤ 2*k-2*l+a-z+10*i-b+2*w)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug86:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusparK:0≤ -k-2∨0≤ k):
 0≤2*k-2*l+1*a-1*z+10*i-2*b+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf w) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_69 (.branch 2 row68_7 row68_8)) (.branch 5 (.branch 4 row68_4 row68_5) (.branch 6 row68_17 row68_10))) (.branch 11 (.branch 9 (.branch 8 row68_3 row68_33) (.branch 10 row68_26 row68_0)) (.branch 13 (.branch 12 row68_35 row68_1) (.branch 14 row68_15 row68_19)))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 row68_47 row68_95) (.branch 18 row68_29 row68_23)) (.branch 21 (.branch 20 row68_453 row68_533) (.branch 22 row68_626 row68_651))) (.branch 27 (.branch 25 (.branch 24 row68_12 row68_16) (.branch 26 row68_78 row68_252)) (.branch 29 (.branch 28 row68_588 row68_567) (.branch 30 row68_107 (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.mulL 2 (.var 1))) (.mulL 1 (.var 3))) (.mulL 1 (.var 6))) (.mulL 10 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 13))) (.num 0))))))))
  (.step 15 (.sum 12 3 0x81ec3cc2c) (.step 25 (.sum 14 12 0x3040c043098c0e90f140cb00140a5059c2c80c8c06) (.step 16 (.sum 12 2 0x832820) (.step 27 (.sum 12 2 0x832836) (.step 29 (.step 26 (.step 21 (.step 28 (.sum 15 9 0xc3c205450b2a172032106840dc81c103a) (.step 16 (.sum 14 13 0x2414309940870f140c3072400302941650b083440e2020) (.sum 14 11 0xc269048c3c505942e50c103840e8c068082418))) (.sum 13 7 0x3069879c0c81550c1074c06)) (.sum 13 7 0x306984cc3ce0650c106883a)) (.step 15 (.sum 14 8 0x3068c26607ac3cd00242c40e8c06) (.step 16 (.sum 14 13 0xc109050c263020c0e207a43c3072c005059c2c20ea020) (.sum 14 12 0x306981e50f24003058c24308a402501902050a1418))))))))
  ⟨⟨⟨⟨f,⟨p,M⟩⟩,⟨⟨q,a1⟩,⟨f8,c4⟩⟩⟩,⟨⟨⟨a6,B⟩,⟨b0,L⟩⟩,⟨⟨h,y⟩,⟨I,d0⟩⟩⟩⟩,⟨⟨⟨⟨a9,r⟩,⟨n,j⟩⟩,⟨⟨Q,u⟩,⟨d9,old62⟩⟩⟩,⟨⟨⟨plusaug26,plusaug29⟩,⟨plusaug86,plusaug95⟩⟩,⟨⟨plusde,plusintO2⟩,⟨plusparK,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65tilt (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤2*k-2*l+1*a-1*(a%2)+10*i-2*b+2*w:=by
 have old62:=row_h r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine tree65tilt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf nj;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - ;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionTilt65

section UnitCompanionQa65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65qa {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (d4:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (rowX63:0≤ -d∨0≤ -1+d)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug48:0≤ -rC∨0≤ rC-1)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut4:0≤ (2)-(d)∨0≤ (d)-(3))
 (pluscut8:0≤ (2)-(k-4*g)∨0≤ (k-4*g)-(4))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusqhero29:0≤ (2)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(4))
 (plusqhero30:0≤ (4)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(6))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA):
 0≤2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 18 (.branch 17 (.leaf e) (.leaf m)) (.branch 19 (.leaf π₀) (.leaf xr)))) (.branch 23 (.branch 21 (.leaf yr) (.branch 22 (.leaf uu) (.leaf zz))) (.branch 25 (.branch 24 (.leaf rA) (.leaf rB)) (.branch 26 (.leaf rC) (.leaf rD))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_104 row68_7)) (.branch 4 row68_9 (.branch 5 row68_8 row68_4))) (.branch 9 (.branch 7 row68_18 (.branch 8 row68_109 row68_105)) (.branch 10 row68_2 (.branch 11 row68_3 row68_33)))) (.branch 18 (.branch 15 (.branch 13 row68_65 (.branch 14 row68_0 row68_35)) (.branch 16 row68_1 (.branch 17 row68_116 row68_709))) (.branch 21 (.branch 19 row68_190 (.branch 20 row68_129 row68_130)) (.branch 23 (.branch 22 row68_135 row68_237) (.branch 24 row68_446 row68_523))))) (.branch 38 (.branch 31 (.branch 28 (.branch 26 row68_60 (.branch 27 row68_223 row68_119)) (.branch 29 row68_73 (.branch 30 row68_496 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 19)) (.var 25))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 19)) (.var 25)))))))) (.branch 34 (.branch 32 row68_55 (.branch 33 row68_576 row68_497)) (.branch 36 (.branch 35 row68_267 row68_12) (.branch 37 row68_16 row68_31)))) (.branch 44 (.branch 41 (.branch 39 row68_716 (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 25))) (.le (.num 0) (.sub (.var 25) (.num 1))))) row68_112)) (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 1))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 3))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.var 0) (.mulL 4 (.var 15))))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 4 (.var 15))) (.num 4)))))))) (.branch 47 (.branch 45 row68_293 (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))) (.num 6))))))) (.branch 49 (.branch 48 row68_575 row68_134) (.branch 50 row68_332 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 9 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 9))) (.mulL 1 (.var 12))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 41 (.sum 12 2 0xc48852) (.step 37 (.step 44 (.sum 16 14 0x6c140c201464243424080c0e1c160c0a204a88582462241a14100c42) (.step 29 (.step 24 (.sum 18 16 0x9079403a140c01414291902c24030c83c0a54128b0585118b241a0b0404442150715400) (.step 22 (.sum 18 18 0x15079403a0a0c06414140b02c26291900c3211020a404130282c2a4c1294462a1068544215070f400) (.step 17 (.sum 19 18 0xca0f3c03a0f06059050781602c203c8c8050c83c1112408128141f0aa20253c462f083429108520e32400) (.step 38 (.step 47 (.sum 18 17 0x5c1e2c0b014205b1901c320d038740a170aaf84ab413058585817ad462b50688c423d072fc00) (.sum 18 18 0xb078a4020d050f02c5b1901c32140889c08230287c2ab212ad04c1417ad462b5068a4423d072d400)) (.step 45 (.sum 16 15 0xc1e18301c6418220c160c0a384a604c3858305a3462c41a1c100c423c00) (.step 23 (.step 48 (.sum 12 4 0x83a84c860c1a) (.step 47 (.sum 16 13 0x146424624060405e205a304a8434082e302c1c2a241e14123400) (.step 31 (.sum 18 16 0x90786402680f88414440b01464c90d0302225020782e230a8304a40168305eb81802462) (.step 46 (.sum 15 13 0xc1e106080f86320c1210446129026105c28c510686081c00) (.step 40 (.sum 16 13 0x9060085e305c50500c469434182e302c1c2a08221c141c081402) (.step 43 (.sum 13 10 0x383c83063250d181184a828215a8c541a) (.step 42 (.sum 16 15 0x2402302c1464243410221408082e1c2a304a20542056105e2462241a8400) (.sum 16 15 0x641e24021830302c34646434102234081c2a904a2054105e6462641a8400)))))))) (.sum 14 4 0x80e943420b905a))))))) (.step 24 (.sum 22 17 0x2b24187580e83703018d05002c202d11901bc24cf90d00c43202d0202340e1390295004a5a11885a4421e107145400) (.step 23 (.step 43 (.sum 18 16 0x71061c03a210500c2039193843409030243221020702e0703a604a08159c462510718400) (.step 22 (.sum 15 16 0x483d906101d0830282840b06131464886850212020c2a609421592313400) (.step 47 (.sum 18 17 0xec1e75061d03a340b01c203b193a434030300c32130386c2aaa128705668179d462150738400) (.sum 17 17 0x741e1a0121061007418300a0a0c0b018404464821a110203854c04a082b0617908c4d400)))) (.sum 22 17 0x23a4185d80e83a0301410508a4640630928a4340210c83102e06303805416119028f204a4511884e442141070f2400))))) (.step 34 (.sum 12 3 0xc0284484a) (.step 29 (.step 24 (.step 41 (.sum 17 15 0x200e840603c140a101119028480c08060b09028f094805242315106888202442) (.step 41 (.sum 18 16 0x500e8503023050a4640b0900c320b0584c0a4d121184a061494462c90682c1015108541c) (.sum 17 15 0x200e840603c140a101119028480c08060b090290890784a20292118a88342442))) (.step 22 (.step 34 (.sum 15 17 0x1c1e2830c0e8818102c184c71906042404281430a88222c484094d18b20d1442) (.sum 15 17 0x1c1e607440c0a0a102c184c71906042404281430a88222c484094d18b20d1442)) (.step 38 (.step 47 (.sum 21 17 0x1641e0b20a1080b01184096464052190670386c8142142a972244b812a580988405e962314b1068808846441c) (.sum 16 17 0x641e340228301414302c0c2054643408240a1c2ab448b04aa04c185ea462a41a2442)) (.step 48 (.sum 12 4 0x83a84c860c1a) (.step 44 (.step 32 (.sum 15 16 0x2060f050a141464284890d22032040281c90d860b1c0ab0b0918920d1c42) (.sum 15 17 0x2414487080b0a131464486830210204404181450a9224584a50b0918920d0c42)) (.step 45 (.sum 16 14 0x1c1e18301c640c240c0a3c48384a304c2858205a3462941a0c100c42) (.step 23 (.step 47 (.sum 16 13 0x146424624060405e205a304a34488434082e302c1c2a241e1412) (.step 32 (.sum 17 14 0x883c3402221407091886904061a09090210080843608251016830bcc060) (.step 17 (.step 46 (.sum 19 17 0x641e600743a0c06a0a0902c048405d19030111440a0985475120e8251404c0c0b8b918b820d14442) (.sum 18 15 0x1241e600e8383025050702c0508094640c088a4080f0a9b44844128205c4918a441a)) (.step 41 (.sum 16 15 0x641e24021830302c34646434102234081c2a804a90522058105e6462641a) (.step 31 (.step 41 (.sum 16 13 0x1402503e1c14302c94340822182e1c2a0c461852305a085e9060) (.step 39 (.sum 16 17 0x803e5414502c2426146484342408182e404084042c2a3448904a404e205a40602462) (.step 30 (.sum 15 16 0x280480f8614202cc86890188111408205c40f0a15104e10a4816842f6060) (.sum 17 18 0x1a07c9414421c240b0884c3464621a0d020305d0404401e0502898547448a02508168c8c41442)))) (.step 46 (.sum 15 13 0xc1e106080f86320c1210447120c25204c20b8518a20d0c10) (.step 40 (.sum 16 13 0x9060085e305c50500c469434182e302c1c2a08221c141c081402) (.step 41 (.sum 16 15 0x641e24021830302c3464643410221c2a9448804a20503052105e6462641a) (.sum 15 15 0x7078a01302c38c8d0d10111c0838553122025105030a42179a31341a))))))))) (.sum 14 4 0x80e943420b905a)))))))) (.step 24 (.sum 22 17 0x2b24187580e83703018d05002c202d11901bc24cf90d00c43202d0202340e13902950448514129684621691087841c) (.step 44 (.sum 16 14 0x4418403a103044140c20246484341c0e240a2448204a605844622442) (.step 23 (.step 22 (.step 34 (.sum 15 17 0x1c1ee830c0e8818102c184c719321a0c0848085028615104458908129a311442) (.sum 15 17 0x1c1e607440c0a0a102c184c719321a0c0848085028615704458908129a311442)) (.step 47 (.sum 21 18 0x188830c403a1601600f080c48c9884340421902c0b81581c1e40a0b21532912194094160582c02f3111884c8845041c) (.sum 17 18 0xc83c3402520c280e850601414181603080a8c944341a04090283854b44858250617948c42442))) (.sum 16 15 0x1c1e9418503a18301c640c248434102e0c0a3c48384a285834620c100c42))))))))
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨c5,⟨d6,h2⟩⟩⟩,⟨⟨c6,⟨f0,r⟩⟩,⟨d3,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨M,⟨q,u⟩⟩,⟨F,⟨a9,d4⟩⟩⟩,⟨⟨c0,⟨b6,a4⟩⟩,⟨⟨j,a7⟩,⟨e1,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,g8⟩⟩,⟨a2,⟨P,g2⟩⟩⟩,⟨⟨rowX63,⟨e7,score62⟩⟩,⟨⟨plusaug2,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug42,⟨plusaug48,plusaug84⟩⟩,⟨plusboost62,⟨pluscut4,pluscut8⟩⟩⟩,⟨⟨plusintD,⟨plusqhero29,plusqhero30⟩⟩,⟨⟨plusqrr,plusred⟩,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 have score62:=row62c r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree65qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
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
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionQa65
end ProofsCompanionQa65

section ProofsCompanionHb68
set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (r:0≤ 1-i-H)
 (a0:0≤ a)
 (p:0≤ a-z)
 (h8:0≤ z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (d4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (t:0≤ -l+2*s-o)
 (d0:0≤ k+3*i+T)
 (G:0≤ 1+4*T+π₀)
 (a8:0≤ -2*l+4*i+3*m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (j:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (W:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (b2:0≤ -xr+yr∨0≤ yr)
 (d8:0≤ yr-uu∨0≤ yr-zz)
 (D:0≤ 2+yy+v-g)
 (b3:0≤ 2+yy+v-g+zz)
 (b1:0≤ 2+yy+v-g+xr-yr+zz)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (h2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (c2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (g3:0≤ 2-rA)
 (d5:0≤ yy+v-g+rA)
 (h3:0≤ 2-rB)
 (e6:0≤ yy+v-g+zz+rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (rowX63:0≤ -d∨0≤ -1+d)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (d3:0≤ -4-yy+g+rA∨0≤ yy-g-rA)
 (h7:0≤ -4-xr+2*zz+rB∨0≤ xr-2*zz-rB)
 (b5:0≤ -1-d∨0≤ d)
 (old62:0≤ 2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug112:0≤ -(g-yy)+(-2)∨0≤ (g-yy)-(0))
 (plusaug116:0≤ -(R-T)+(0)∨0≤ (R-T)-(4))
 (plusaug117:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusnnI:0≤ i):
 0≤2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_25 row68_7)) (.branch 5 (.branch 4 row68_9 row68_8) (.branch 6 row68_4 row68_18))) (.branch 11 (.branch 9 (.branch 8 row68_5 row68_17) (.branch 10 row68_13 row68_10)) (.branch 13 (.branch 12 row68_2 row68_3) (.branch 14 row68_33 row68_26)))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 row68_0 row68_35) (.branch 18 row68_1 row68_20)) (.branch 21 (.branch 20 row68_15 row68_19) (.branch 22 row68_47 row68_95))) (.branch 27 (.branch 25 (.branch 24 row68_29 row68_14) (.branch 26 row68_24 row68_23)) (.branch 29 (.branch 28 row68_22 row68_28) (.branch 30 row68_37 row68_72))))) (.branch 46 (.branch 38 (.branch 34 (.branch 32 row68_43 (.branch 33 row68_454 row68_629)) (.branch 36 (.branch 35 row68_630 row68_181) (.branch 37 row68_209 row68_287))) (.branch 42 (.branch 40 (.branch 39 row68_228 row68_180) (.branch 41 row68_537 row68_124)) (.branch 44 (.branch 43 row68_631 row68_117) (.branch 45 row68_55 row68_398)))) (.branch 54 (.branch 50 (.branch 48 (.branch 47 row68_538 row68_534) (.branch 49 row68_45 row68_724)) (.branch 52 (.branch 51 row68_54 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 14) (.var 9))) (.neg (.num 2)))) (.le (.num 0) (.sub (.sub (.var 14) (.var 9)) (.num 0)))))) (.branch 53 row68_725 row68_489))) (.branch 58 (.branch 56 (.branch 55 row68_61 row68_164) (.branch 57 row68_12 row68_16)) (.branch 60 (.branch 59 row68_31 row68_367) (.branch 61 row68_6 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 2 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 12 (.var 7))) (.mulL 5 (.var 8))) (.mulL 7 (.var 9))) (.mulL 2 (.var 10))) (.mulL 5 (.var 11))) (.mulL 3 (.var 13))) (.num 0)))))))))
  (.step 46 (.step 52 (.step 58 (.step 31 (.sum 19 22 0xaa0c0f4400e874910101e181141a02810290d01e0a07444148f405130da1b03c28620b86c0f98a270440c360d0a81d12a3c4a41e) (.step 48 (.sum 21 19 0x3970603b8804ec0401e1817d068878100bc3403a22420180258f41743800e260921703c07c24c4e06a0601d188770e872c1e) (.sum 19 19 0x370612e204640405860550685e1a054443a0c0431e8ba1c2a85c3807c0b119562700c4a078192e1d2423c7cc1e))) (.step 22 (.sum 16 19 0xc180c40243a1404143014320c082444147a285c2c4e0c0c482c0c623c6c3c7288741c20441e) (.step 22 (.sum 18 18 0x250609c40090e97c04050c08c1a050c82444171e8b85c2f138540c240b05462331c96874070823c1e) (.sum 17 19 0x190606880343a2202070c088341c32160a0d11048f42c28882e451396058b0685239281d07841641e)))) (.step 58 (.step 22 (.sum 17 19 0x2f0602880b43a2a181f068a864ec0852220510888f43422582e2d13b40583068a03a7f1e12841041e) (.step 22 (.sum 15 15 0x7060e202c042834302063d142230b87139016106850e891e06105c1e) (.step 43 (.sum 14 17 0xc18310143ab010c085108c7a908a85c415ac4e903202c51b28743083c1e) (.step 59 (.sum 18 21 0xd4183d0e894240d0105c30210685c322d1104442151eaa05c1215aa44e7c0b0940a141a19074241d994782b082f41e) (.step 59 (.step 48 (.step 30 (.sum 21 19 0x459060148801c43a3f2020390b8b0834424080721a0700f038885660600723d003130248441185609016085028840e81841e) (.sum 21 17 0xde4180d220029120c88085441a1ea040290d028079060600a23d0031300c0b80385603227065030ac0e83441e)) (.step 53 (.sum 15 14 0xe202c041834818063d142270b8f139016106a50e8b1e06105c1e) (.step 30 (.step 44 (.sum 15 16 0x283070ea6020c2e20b0502061a103c388431e8e11102c10d4a1d0e3c0c1e) (.sum 16 19 0xc181c40343abc04142e20581c081434203c34421c7a4422385c3c4e402c787464780c206c1e)) (.step 45 (.step 50 (.sum 19 19 0x51060c22001c24148603106822130847a0485069089402e1405a5089c400b0a0321006a500e8061da420f12c02) (.step 50 (.sum 17 12 0x2212130c088102422142b24168a81500649035101d888012406) (.step 50 (.sum 22 20 0x291060f24400891200d4242790109bc3021d068244262711e80fc4c0f304840c284dc168a40640d01aa6e0740341d83242063907897402) (.sum 19 19 0x61061522048404278607d06810301e47a0c8982b04812140a4224e0b48303044320a06acc0e823000f2104841e)))) (.sum 22 21 0x3041842110001c24c810103242e0d1068784343c00f0680601e11e80c44c019048224221901683040c0a01a9f80740061da91c780070018041e))))) (.sum 14 18 0x5060c4050e8c24b010c1a30214145108c7aa172c4e80b287421da4783083c1e)))))) (.step 22 (.sum 16 19 0xc180c40243a1404143014320c082444147a285c2c4e0c0c482c0c623c6c3c7288741c20441e) (.step 22 (.sum 15 15 0x5060e202c04183431e8a11185c389c80b0834146c58e4a1d06105c1e) (.step 59 (.sum 18 20 0x11060c43a1f0906430190c80c0831110447a0908a805ca1139c02c101a1046c511c978741e1d8440629082c41e) (.step 59 (.step 21 (.step 30 (.sum 17 19 0xb0603880643aa602090b878102434201e1910858f474221c2e0f1399054602c0834241d018407c1e) (.sum 20 18 0x1a41832c4084c0418c1a0dc341b03c1ac7a0244c014221785c17c4e1540c4d82a0d462010680546c5f87464c1e)) (.step 21 (.sum 18 22 0x11060c43a1f0906430190c8840831110447a0908a805ca1139e02a700b04068411b144725e1d078761f000440629082c41e) (.step 43 (.sum 16 23 0x1418343a24241c301c3224083444147aa05c7856a44ef40c802a702c1068446c947054722076240014062c20b41e) (.step 30 (.sum 16 22 0x14181440243a0c24140e9404142e1434203c2442147a105c1056144e202a202c140a5472687408760c00341e) (.step 53 (.sum 16 16 0x44185c40cc043c1a0c34103c2c7a785c10567c4e302c2462306a6c72c874fc1e) (.step 50 (.sum 14 19 0x14187100c24b010c1a30d103c31e985c713902a40b106441aac72a1d0876f078c02) (.step 50 (.sum 20 22 0x104180c4403e43a3dc241a4041f4307c408164343e4446a03c1e47a0144c0c40c2002c08462f6064d606a76472438743d8763dc002a41e) (.step 50 (.sum 23 20 0x2ba830ce910035e127084041b28343490d0d201e16847a01a8982cd0489b0160964620628143ec1903c0354de472d400e81ae1da5120f08fc02) (.sum 12 4 0xc0c82a864c00))))))))) (.sum 14 17 0xc18310143a3092c04505144231ea85cb13a02c51b2c72a1d08763083c1e))))))) (.step 52 (.step 43 (.step 31 (.step 58 (.step 48 (.sum 19 19 0x11d060a2021741a22810110d04e0802c14b80c0111e8421b07412140b829140401f00c4a02818201a0903a0441e) (.step 47 (.sum 18 22 0x291ea6478a81d1406814179605c15149645005131403e290e94436290d02c2ec9070b41a3d0609c1405048ac1011033c404) (.sum 17 20 0x120c11010a860841ad20e07098982900602a3d290e060b834500a232915130aca05ea2065c1d068f1941e))) (.step 22 (.sum 18 22 0x19060843a4d01044301106814321f04084441d1e864361f048805c21140603e15030f02c151886068511cad0740d080741e) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.sum 17 20 0x4a0c090eaf8081430460d7907048885c7a121b2617138a0203e2a061c0b0a8c4906866395a1d018405c1e)))) (.step 47 (.step 58 (.sum 19 20 0xa830290ea820207c2e0283429070521a0fc101d828291e80a26014122c0b859140a01f0f4521e0bc11031503a26478) (.sum 21 21 0xd4184721d7c90102785c1441a0d20e0690d00b8203a4442a23d0171300b8245c05c2e2281b80f8c28a46105e282060e9189948e528074)) (.step 48 (.sum 22 21 0x2544182450100a4303590689740806d0d02ac10b981802547a1290e02ac12104170414500d80f8144540111281405e0490300a46222d1c88341e) (.step 58 (.sum 17 20 0x120c11010a860841ad20e07098982900602a3d290e060b834500a232915130aca05ea2065c1d068f1941e) (.step 22 (.sum 16 19 0x247ae07474721462405e105c4454145044382430502c1420a41e341a44182c122c10140c2404) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.sum 17 19 0x1d061b8081430360d5107078f424382c2e1714048a8205e1a06140b068c4506846393a1d018407c1e))))))) (.step 58 (.step 31 (.sum 17 19 0x29060a81d9404420d79070a8680c102a3d03131486c0c12582e2d141407c38565034541d348f0541e) (.sum 17 18 0x14830540eca022106a883854340608151e948700c4c06092c17168a0a03e1c2b541d348f0f41e)) (.step 22 (.sum 16 18 0x1c18243a2c0e54040c1a0c102442147a0c12105c14502056402c1c0a5472b8741420141e) (.step 22 (.sum 16 15 0x3418140e7c042c1a741c1c7a385c3c501056302c14624c7288740c204c1e) (.sum 16 16 0x3418140e7c042c1aa41c1c7a385c3c501056302c146230684c7288740c201c1e))))) (.step 47 (.step 30 (.step 43 (.step 31 (.step 58 (.step 48 (.sum 21 22 0x22a8304c43a5920203b0b8ad8346e40807a1a0420f066885690600ca3d0370d81d8440e05c072280360f80a88c0cc520642f015030020d073074) (.step 51 (.sum 18 21 0x1a43ab90100c3039070a408050d02c261f0501444651088060291e8343625088303e09119105691030a066181a2e074) (.step 22 (.sum 17 18 0x68f5a478783a0c1a060cc8060182f0d1492888f43a26190d0c2a05834223e100506948103404) (.step 22 (.sum 15 21 0x1418a875d010617141c18649020a22147a88448171228185648a48179a06502c80d141d0e10241e) (.step 44 (.step 55 (.sum 16 21 0x147a5074c06e10683066205e685624523444743a1c320c30702c84222c20341c1418d40c44083404c400) (.step 55 (.sum 18 20 0x490ea24040f0b8c0582d0202434100f0c442111e904221215834520c178940c300b02066101a0a06e501d02420) (.sum 16 18 0x643ac4040c2e340844424060247a8422205c245038561452105e740c802ca06ea0742420))) (.sum 17 20 0x4a1d350104860841c12194416088885442263d0508830b88c160e280711920ad3c0c08164e1d078404c1e)))))) (.step 51 (.sum 20 18 0x5043af7c040c42e00c1a0c434044101803c504422847a0441200c460344a21c0c1b4622806606c6c6a47299874) (.step 53 (.step 22 (.sum 16 18 0x1418543a140414301c3234083444147a14221452105e702c10661068246c547290742c20) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.step 55 (.sum 12 3 0x86e874c00) (.step 55 (.step 44 (.step 59 (.sum 20 21 0x2247a1e8766a874504720a06e040684e0661e4623805e0c0583845248444b843a24432084307602c1ec24284201e40c21c088a404) (.step 59 (.step 21 (.sum 21 21 0x7243a852020550b8240b02140805e1a05c0f0988842647a08a110581702c8a00844609a2904c17810818ae02a0881605c1b90a0e80ac20) (.step 21 (.sum 18 23 0x747a1a1d96874451c810683c19864622c178b4523d112543a1f0c82430640b1a02a1b0908c200d070141819030d4086d0106c00) (.sum 20 23 0x4c43a0fc24bc4041642e3c0582e408114342203c384421447a0405c044500a4520a05e3e02a2e02c100683206e64472458740f8760fc0003420))) (.step 21 (.sum 21 21 0x7243a852020550b8240b02140805e1a05c0f0988842647a08a110581702c8a00844609a2904c17810818ae02a0881605c1b90a0e80ac20) (.step 21 (.sum 20 22 0x2247a1e8766a874504720a06e040684e0661e4623805e0c0583845248444b843a24432084307602c3d02a1ec24284201e40c21c088a404) (.sum 18 21 0x447a0e1d8d874511c8a06e101a0205e30160245231108603c410e83434110b8a02c300a83c240508054101b0224404))))) (.step 59 (.sum 21 21 0x2447a1c83b2a41d1268e41906805a3101c179dc0b00745230a221bd0e8618642d430680160e50900a84449c200b20f48d070bc82c0b40c) (.step 59 (.step 21 (.sum 16 19 0x1c3a9c040c2ea41c70580c34103c1c421c7a3c22305c24163450782a502c186a787414201c1e) (.step 21 (.sum 18 23 0x747a1a1d96874451c810683c19864622c178b4523d112543a1f0c82430640b1a02a1b0908c200d070141819030d4086d0106c00) (.sum 18 22 0x190e83c2499010242ea1071c058090d0403c19108647a30170841631140e02a500b0606a791ca18740e1d83c0011080641e))) (.step 21 (.sum 14 17 0x143a3092c04d072058505144231e885c3058c50a0aa02ca1d08763080c1e) (.step 21 (.sum 21 22 0x488f4390765483a24d1c8320d00b4620382f3b81600e8a46144437a1d0c30c85a860d002c390150e50900a84449c200b20f48d070bc82c0b40c) (.sum 14 17 0x143a3092c04d0720585108c7a2170c16314102a80b2c72a1d08763080c1e)))))) (.step 59 (.sum 19 19 0x211e8743b16874508e5201b840340405e088a461111021d0c43214860e00b07612064222884031068a20c11c08) (.step 59 (.step 21 (.sum 18 21 0x7418170e9d404050b8241a03110547a030d8b4223a170ec50020f82c520a179902a500b0986a2d1b2d06e641d05420) (.step 21 (.sum 18 23 0x747a1a1d96874451c810683c19864622c178b4523d112543a1f0c82430640b1a02a1b0908c200d070141819030d4086d0106c00) (.sum 18 23 0x547a0e1d95874651c8e06e08178505c09148545029108603c390e83434110b8e02c380a83c2409080141e150607408a50103c00))) (.sum 18 23 0x9c182d0e85c246901014300f068b41415110647a150d8d05c35140503e0d148305e600b0706a2d1b3606e791c9e074161d86420))))))) (.step 22 (.sum 16 18 0x1418543a140414301c3234083444147a14221452105e702c10661068246c547290742c20) (.step 22 (.sum 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e) (.step 59 (.sum 17 21 0x4418e21d1b09188082430620e270218888447a621b19089807c8452402f400b180cc406aa2392a1d0d0ec4420) (.step 59 (.step 21 (.sum 19 20 0xf8308f0eb560208c2e1a810230d0881e23c421e8f437088242e04c500588c0b03230150802c0b0d4da1d00e100f41e) (.step 21 (.sum 17 23 0x1106388746c246202090c1883904086222111e9886c6422601f2114900bda02a80163019880d54472543a1a1d8d8004420) (.sum 15 22 0xa0c343a2849d010617241c481030d081e344228f46159a06402a605841aaa39107420ec5000610141e))) (.sum 17 21 0x34185a1d0f0926808142e420e0f02018687414081e2510868f41452082f2c0b060d4f4725c3a0e1d85840141e)))))))) (.sum 19 21 0x641828875590102217124081c86841110723d0144c408444017082282c03e250ac03128c2291805e54818801a1e2390a41e)) (.step 58 (.step 22 (.sum 17 19 0x9060c874840e8202070b82868203c2221091e840b824502c2b0514820bc602c1a05281d308f01420) (.step 22 (.sum 18 21 0x6418650eb4404170b8b41c030c81444191e8e4224417114500e158c45230179902c1d028e068781d1e4781b080741e) (.step 53 (.sum 21 21 0x144181721d22903a0880820c2e1b20e0690d068078144420d23d005130640b83245023c2b0351481a0bc2002c00a050801a8f40e904478) (.step 59 (.sum 17 19 0x906108742c24360731010185c641c3221091e890ac1452082f200b05814206a503a0a1da18f02420) (.step 59 (.step 55 (.step 50 (.sum 15 22 0xa0c343a1848503ba020c2e483830d081e344228f4908842b302c40c841a8c37507410ed91e0610141e) (.step 50 (.sum 16 22 0x2418843a1c2444041c30641c2432242644442442247a28561452105e402c540ac064206aa0741876bc781c00) (.step 50 (.sum 18 23 0x5418310e83c241d03a9404110b8a41c110d0803c31108547a0c1703450300b0740a38190206a2a1b990740e1da047805080541e) (.sum 19 22 0x420c2043afc808310b8621a124143007881108823d04422140b82914012230e85601894100b0420512064940e9711e092001041e)))) (.step 55 (.sum 18 20 0x350eb4404170b8c41c170d0b03c35108647a39088505c151403856340b0740a041a8606e781d1e47803080641e) (.sum 18 20 0x19060d43ad10105c2e170d0b03c35108647a39088505c151403856340b0740a041a8c06e781d1e47803080641e))) (.sum 15 20 0x2830d0e8a127404185c907061a24142078d108a3d085660585028835507420ed51e0610141e)))))) (.step 22 (.sum 16 18 0x1c18243a2c0e54040c1a0c102442147a0c12105c14502056402c1c0a5472b8741420141e) (.step 22 (.sum 16 15 0x3418140e7c042c1a741c1c7a385c3c501056302c14624c7288740c204c1e) (.sum 18 20 0xd060e43a1503b7404150b85434280f0e4421d1e844220c1703450161580c4a100b024620d029b472981d0741e))))) (.sum 24 22 0x9a4181a443a9d840406942e0d841c08240812f434030c2625e03c1a447a02944c091c1217442239005c3904500d24520d205e0b840c0144621740686b04725b2478)) (.step 43 (.step 30 (.step 58 (.sum 18 21 0x14418310c1041a2107014340d0402c26080f0a47a690e0ac121908824466915120566817a640c181a2e074211e3e41e) (.sum 17 21 0x74189202030c0a834241c221a0904100781442223d210e0482424224a2a0312920bc140c1034491ca20e9641e)) (.sum 21 21 0x2d41803a1d6d1010078600941a1da041690d065820074445d81e1691e81289832c1264a112fc1717e8a08d8569fa063241a2f48e45a41e)) (.step 30 (.step 58 (.sum 17 21 0x4c180e0769010385c2c1a221a0304100785442223d0304848445454102b03128a0bc1c0a1034481d278f0e41e) (.sum 18 20 0x13060243a2b03a54040d0b82c1a150d0a03c19108547a03130105c0514044541a158405e0302954727e1d0d41e)) (.step 59 (.sum 18 21 0x4c18310e8dc2455010643003068f408250d0c444780f0947a03130905c251400c4a0d03360689d1c8d876551e0941e) (.step 59 (.sum 19 20 0x108300f092d2020241a1c868700f0923d0e4120c844a817152280244a1081811188a03446472070ed371e01e001241e) (.sum 22 22 0xfb0600443a107092694040090c00cc1a1f50d03a414011110fe03c1f51e80cc4c1250490f05c43d1401b856015029060688351c8418768351e07d41e))))))))
  ⟨⟨⟨⟨⟨q,⟨y,K⟩⟩,⟨⟨r,a0⟩,⟨p,h8⟩⟩⟩,⟨⟨⟨J,a7⟩,⟨c6,a9⟩⟩,⟨⟨d4,A⟩,⟨U,V⟩⟩⟩⟩,⟨⟨⟨⟨x,t⟩,⟨d0,G⟩⟩,⟨⟨a8,c9⟩,⟨j,n⟩⟩⟩,⟨⟨⟨S,Q⟩,⟨W,a3⟩⟩,⟨⟨c4,c1⟩,⟨E,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨d8,⟨D,b3⟩⟩,⟨⟨b1,d9⟩,⟨F,h2⟩⟩⟩,⟨⟨⟨c2,g3⟩,⟨d5,h3⟩⟩,⟨⟨e6,e7⟩,⟨rowX63,g2⟩⟩⟩⟩,⟨⟨⟨⟨d3,h7⟩,⟨b5,old62⟩⟩,⟨⟨plusadv12,plusaug112⟩,⟨plusaug116,plusaug117⟩⟩⟩,⟨⟨⟨plusaug14,plusaug2⟩,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug33⟩,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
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
 refine tree68hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex nc;omega
 ·clear * - ;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHb68

section ProofsCompanionEa66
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
end ProofsCompanionEa66
