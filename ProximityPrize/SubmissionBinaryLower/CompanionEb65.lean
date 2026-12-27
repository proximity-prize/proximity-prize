import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionEb65
set_option linter.all false
set_option Elab.async false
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

section ProofsCompanionPb66
set_option linter.all false
set_option Elab.async false
section UnitCompanionEb66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (d9:0≤ s)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e1:0≤ a-o+2*R-T-2*g+uu)
 (d6:0≤ -a+o+yy-R+g-zz)
 (a2:0≤ -xr∨0≤ -yr)
 (c3:0≤ -uu+zz∨0≤ -yr+zz)
 (h:0≤ 2-R-T+2*v)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (b3:0≤ -4-yy-R+T+g+rA∨0≤ yy+R-T-g-rA)
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug104:0≤ -(R-T)+(0)∨0≤ (R-T)-(2))
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug57:0≤ -(R)+(1)∨0≤ (R)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (pluscut12:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut16:0≤ (-12)-(xr)∨0≤ (xr)-(-8))
 (pluscut19:0≤ (0)-(2*a-2*z+xr)∨0≤ (2*a-2*z+xr)-(4))
 (pluscut29:0≤ (-4)-(yy-1*g+yr)∨0≤ (yy-1*g+yr)-(0))
 (pluscut3:0≤ (-2)-(-1*a+2*o+z)∨0≤ (-1*a+2*o+z)-(0))
 (pluscut33:0≤ (-6)-(l-o)∨0≤ (l-o)-(-4))
 (pluscut38:0≤ (2)-(a-1*z+2*R)∨0≤ (a-1*z+2*R)-(4))
 (pluscut4:0≤ (-4)-(R-T-rA)∨0≤ (R-T-rA)-(0))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z):
 0≤1*k+1*d+2*z+3*i-2*b+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 29 (.branch 14 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_11 row68_25)) (.branch 5 (.branch 4 row68_7 row68_9) (.branch 6 row68_8 row68_17))) (.branch 10 (.branch 8 row68_13 (.branch 9 row68_10 row68_3)) (.branch 12 (.branch 11 row68_33 row68_59) (.branch 13 row68_0 row68_35)))) (.branch 21 (.branch 17 (.branch 15 row68_1 (.branch 16 row68_36 row68_20)) (.branch 19 (.branch 18 row68_15 row68_95) (.branch 20 row68_29 row68_14))) (.branch 25 (.branch 23 (.branch 22 row68_24 row68_22) (.branch 24 row68_37 row68_70)) (.branch 27 (.branch 26 row68_154 row68_226) (.branch 28 row68_283 row68_180))))) (.branch 44 (.branch 36 (.branch 32 (.branch 30 row68_396 (.branch 31 row68_619 row68_570)) (.branch 34 (.branch 33 row68_712 row68_582) (.branch 35 row68_492 row68_164))) (.branch 40 (.branch 38 (.branch 37 row68_12 row68_16) (.branch 39 row68_31 row68_367)) (.branch 42 (.branch 41 row68_571 row68_331) (.branch 43 row68_102 row68_368)))) (.branch 51 (.branch 47 (.branch 45 row68_494 (.branch 46 row68_808 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.mulL 2 (.var 3)) (.mulL 2 (.var 6))) (.var 18)))) (.le (.num 0) (.sub (.add (.sub (.mulL 2 (.var 3)) (.mulL 2 (.var 6))) (.var 18)) (.num 4))))))) (.branch 49 (.branch 48 row68_573 row68_809) (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 6)) (.sub (.var 1) (.var 5)))) (.le (.num 0) (.sub (.sub (.var 1) (.var 5)) (.neg (.num 4)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.add (.sub (.var 3) (.mulL 1 (.var 6))) (.mulL 2 (.var 10))))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.mulL 1 (.var 6))) (.mulL 2 (.var 10))) (.num 4)))))))) (.branch 55 (.branch 53 (.branch 52 row68_572 row68_293) (.branch 54 row68_89 row68_107)) (.branch 57 (.branch 56 row68_424 row68_79) (.branch 58 row68_18 (.leaf (.lt (.add (.sub (.add (.add (.add (.mulL 1 (.var 0)) (.mulL 1 (.var 4))) (.mulL 2 (.var 6))) (.mulL 3 (.var 7))) (.mulL 2 (.var 8))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 45 (.sum 16 12 0x24060c2644742c0c24343412844a105a8472241c2c101414) (.step 38 (.step 43 (.sum 16 12 0x447484721056804c24340c26241c141434122c102c0c2406) (.step 30 (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 56 (.step 39 (.sum 19 23 0x30a012040a43806804280f1823a0542a140640d0680a1b1340c0683c0308852170a4344082580130182701056140e1951c8a6080b414) (.step 39 (.sum 19 21 0xa4380481c15008501e304740a854280c81a0d01436178180b07806110a42e148687904b00260284e240e1951c8aa0809414) (.sum 19 23 0x30a012040a43806804280f1823a0542a140640d0680a1b0d40c0683c0308852170a4344082580130182701056140e1951c8a6080b414))) (.sum 22 18 0x590a0584085f91d030c2a1840c823c1a0350d86142e041028074160250d0f1412bf01302c0561841c33d47202507059414))) (.step 56 (.step 52 (.sum 14 5 0xc0e303141281a2070) (.step 51 (.step 48 (.step 39 (.sum 16 16 0x2428840814382c0224742c1e14346412404c284e4056a86010668068ec729414) (.step 39 (.sum 15 12 0x280050e0a012474183c50d2026084e20cc81a22392410) (.sum 17 17 0x142822040d0e058046474160f0d0d10824c04c142708158d0c0306620344b1c8a8207414))) (.step 39 (.sum 15 14 0xa001438180491d12060c1e2868504a026084e10c04199e392410) (.step 39 (.sum 15 12 0x280050e0a012474183c50d2026084e20cc81a22392410) (.sum 15 14 0xa001438180491d0a060c1e2868504a026084e10c04199e392410)))) (.sum 14 7 0x1474813086641a24725070c3a))) (.sum 16 13 0xc0e203c44740c0c0c0a2c120c48804c20708472441c243a0c14)))) (.step 56 (.step 35 (.sum 12 3 0xc0284684c) (.step 35 (.step 47 (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 44 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10)) (.sum 15 12 0x2851102123a1434308d112b426205850c9b1c8a0e0c14))) (.sum 18 18 0xd0a0c4080b0390474150a82c22210d0a4183011a044a30130605628178a070811c8841c150404414)) (.step 33 (.step 32 (.step 30 (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 24 (.step 46 (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 22 21 0x6a40606b0984c43813b0384c03c5711d01c42a1080c81541a01d0d90840c1090b84c4342641184704cae01483505c028179860709c51c8b9c10) (.step 41 (.sum 17 19 0x29018584c4438201e211d04064ac0c1217110d0a08d044a102620148a0b8205e2038191c958201414) (.sum 15 17 0x2406184c50e06070830207891d1a0614342830411a225104c50a421718383472)))) (.step 39 (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 44 (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10) (.sum 15 12 0x2851102123a1434308d112b426205850c9b1c8a0e0c14)))) (.sum 19 20 0x2085101020421c1540210078411d020191541e0885c210d050232044a8809854138bc2b0885c080bc201c18a3902414)) (.step 39 (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 21 22 0x688700f0301aa010d00f1408e80842a110190190680486c1ac1e112170d10d0d008c0d04c0d4275001501e0b81205e1a0385a11c8d48201e414) (.step 42 (.sum 17 21 0x1c283204110e10804403c423a080c8883c242e221a1411a0894804c20272615060b8205e2038591c8d8201414) (.sum 19 21 0x84060484c510e04c181540228078a11d050190ac1e1485c510d0c8235044a140982a139502a0585c140bc501c2da3905414)))) (.step 54 (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 44 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10)) (.sum 14 7 0xc28902204c416106421b1472))) (.sum 15 11 0x50a22041402283c9120827185610b8c1b0a392410)) (.sum 17 21 0x24060613110e020602402201e211d04064241e1217110d0a08d044a58260813840bc486c2038411c888201414))))) (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 44 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10)) (.sum 15 12 0x2851102123a1434308d112b426205850c9b1c8a0e0c14))) (.step 18 (.sum 17 21 0x44288204090e0981c9030101e111d0b85420322e0d13030485cb024121a0c1190895b04c402b2c1c108e41414) (.step 18 (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 46 (.sum 18 20 0x110a10408110e0540e600c0403c211d0c42a31068940c6009044347106040464112a004c2e158385c241804410) (.step 53 (.sum 19 20 0x2085101020421c0dc0e7c060200f0823a1f42a2c83413089601208434688302011902255e04c400b84418268354f472) (.step 53 (.step 54 (.step 39 (.sum 14 9 0xc289020c02307904c213905621a886c) (.step 39 (.sum 14 10 0x30a24085008c1ed12084e415906aa1b2410) (.sum 14 10 0x30a24083008c1e512084e415886a61b1410))) (.step 39 (.sum 15 15 0x50e0601103c48e83078a1a1418208d112a826084e10c081b08383c72) (.step 39 (.sum 16 19 0x243820301402203c4474142a141a0c1e2024243444182046844a704c084e2060206c64722410) (.sum 15 16 0x2870300881e2474183c50d0a0c10468894c130427086020d841c1e391410)))) (.sum 16 19 0xc28240824382030203c4474242a20320c0c1422242e24342046844a304c10561060706a3c10))))) (.sum 13 7 0x50e2078c2a819306a85d024)))))) (.step 51 (.step 24 (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 16 13 0x24060c26103044742c0c24342046104c805210607472241c2c10) (.step 41 (.step 46 (.sum 15 15 0x9018613143848e8b030a1a104688944130c29105c10c04198e392c10) (.step 39 (.step 44 (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10) (.step 54 (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.sum 14 7 0xc28902204c416106421b1472)) (.sum 15 10 0xa14440828045079026104e30ac21708361472)) (.sum 15 13 0x1438180491d060f1434208d112a826084e10c041990363c72))) (.step 39 (.step 54 (.sum 16 17 0xc2824082438340244741c1e243420461448844a184e105c10602066286c94726410) (.sum 16 17 0x24060c2624381030140244740c1e24342046844a704c084e10602066286c74722410)) (.step 54 (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 44 (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10) (.sum 14 7 0xc28902204c416106421b1472))) (.sum 15 11 0x50a22041402283c9120827185610b8c1b0a392410)) (.sum 15 14 0xa1c0c0248e83078a1a10468894c130427086020cc41b1e391410))))) (.step 39 (.sum 15 14 0xa1c0c0248e8903060f1434208d1128826084e40a421808333c72) (.step 39 (.sum 16 17 0x24060c2624381030140244742c0c0c1e24342046844a204c084e4852106020667472) (.sum 15 14 0xa1c0c0248e8503060f1434208d1128826084e40a421808333c72))))))) (.step 46 (.step 53 (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 19 17 0x84381d81c200c1623a0442a06834050d8fe06084342608c30132c02908066220d4c81c2ea3911410) (.step 41 (.sum 12 2 0x85286a) (.sum 15 16 0x480c3098a1c0c0e48e8d030a051434208d1128826285220b841990382472)))) (.step 53 (.sum 15 15 0x9018613143848e8b030a1a18468894213082e106630d491c96080c14) (.sum 19 19 0x190180e130b4380481c200c1923a0442a06834050d8d6060b4344808d9112808260305c160cd8c1a8c6080e414))) (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 44 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10)) (.sum 15 12 0x2851102123a1434308d112b426205850c9b1c8a0e0c14))) (.step 54 (.step 39 (.sum 15 10 0xa14440828045079026104e30ac21708361472) (.step 39 (.sum 14 11 0xc289021402307b4482138856217286c51ca410) (.sum 15 11 0x50a22041402283c9120827185610b8c1b0a392410))) (.step 39 (.sum 15 13 0x1438180491d060f1434308d112a426084e20cc81b22390c14) (.step 39 (.step 18 (.sum 15 19 0x91d2239186c20cc415b826444a287050d1018142a18508090a0d1414482430386062408) (.step 18 (.sum 18 22 0xd0a0c408210e0540e280c09402280f10474150a8541a13078a024210d0c04681129504c1213860564819a0472350404414) (.sum 17 19 0x190e0281c20301a01211d02854141a0e0f0809088686046822524130309c60661836411c8a8202414))) (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 15 14 0xa1c0c0248e83078a1a18465098213a02a106620d911c8a080c14) (.step 42 (.sum 15 14 0xa1c0c0248e83078a1a184688952130427105420cc81b22390c14) (.sum 15 14 0xa1c0c0248e83078a1a18468894a130427105420cc41b22390c14)))))))))) (.step 43 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 15 0x24060c2644742c0c20402046844a104c1056106020667472241c243a2c10)) (.step 54 (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 15 10 0x60724741818411a029106640e111c920e143a) (.step 41 (.step 46 (.sum 15 11 0x91d0c230c488895214902b205c20cc9070a1d0c14) (.step 39 (.sum 15 10 0xa14440828045079026104e30ac21708361472) (.step 39 (.sum 14 11 0xc289021402307b4482138856217286c51ca410) (.sum 15 11 0x50a22041402283c9120827185610b8c1b0a392410)))) (.sum 13 4 0x60651210a486c)))) (.step 24 (.sum 16 14 0x24060c261030447420403046844a504c2066286c8472241c243a1414) (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 39 (.sum 15 11 0x308123a141288952130427086020cc81b1e39143a) (.step 39 (.sum 17 18 0x181c20301201211d02854141e061120100808d044a50260413840c040661836391c888745410) (.sum 15 14 0x6012474183c8100823444a60982138430106620d8f1c8a1d1410))))))))) (.step 43 (.step 54 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 44 (.step 46 (.sum 16 14 0x440614264474540c243420423046844a104c1858085c747254101414) (.sum 15 9 0xc2848108102224085a10b8a1b0a39241c)) (.sum 14 7 0xc28902204c416106421b1472))) (.sum 16 12 0x24060c26447424343046844a504c1056286c8472241c1414)) (.step 54 (.sum 15 8 0x18509020a05204088904159436241c) (.step 39 (.sum 15 11 0x91d2239206c109d01322251846208050d06100c14) (.step 39 (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 17 14 0x1840240e0601211d088684040202312130109d00541036201c208e4641c) (.step 42 (.sum 16 17 0x24282c2084080c0e2c022474440a143490401046444a684c284e9854405620704472) (.sum 15 14 0x6100c0e180491d0a1a1040208d1128c26084e30a821b10384472)))) (.sum 15 15 0x30a0a102408181c91d0a1a3040208d1129026104e20ac81c22391c10)))))) (.step 44 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10)) (.step 39 (.sum 16 14 0x24282c2084082474240a143490421846444a604c284e405844720c14) (.step 39 (.sum 19 17 0x24280584021020520702c02508e811028a21a1c0422808d4112834260284e080b0a01c282392641c) (.sum 15 15 0x30a0a102408181c91d0a1a3042208d1129026104e20b081c22391c10)))))) (.sum 12 2 0x846870))) (.step 34 (.step 35 (.sum 12 3 0xc0284684c) (.step 35 (.step 33 (.step 47 (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 44 (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10) (.step 50 (.sum 16 16 0xc0e4474342a1c22243444182042204420462448844a605e2060406424724410) (.sum 15 12 0x2851102123a1434308d112b426205850c9b1c8a0e0c14)))) (.step 30 (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 24 (.step 46 (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 20 21 0xa40602c260d43806c0e0d03c524740842a100320641a024362540c1042e0d4342704430046a40520505c2a070a44721ec100d414) (.step 41 (.sum 16 19 0x64061c262438203c447420325c0c242e243420442046844a104c5052305c205e407024725c10) (.sum 15 17 0x2406184c50e06070830207891d1a0614346088411a225104c50a421710383472)))) (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 54 (.step 39 (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.sum 14 14 0x51d08323030c2e30d0846912884c217886441c2c723070c10)) (.sum 15 10 0xa14440828045079026104e30ac21708361472)) (.step 39 (.sum 16 21 0x1428440824385402203c447420322c1e242e2434204420469448844a284e205c205e706c4070c472a410) (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.sum 14 14 0x51d08323030c2e30d0846912884c217886441c2c723070c10)) (.sum 15 11 0x50a22041402283c9120827185610b8c1b0a392410)))) (.step 39 (.sum 15 14 0xa1c0c02207891d060f14342088411a225504c109c21810363c72) (.step 39 (.sum 16 18 0x24060c26243810301402203c44740c1e243420442046844a704c084e1060286c74722410) (.sum 15 15 0x50e0601103c48e83078a1a1044208d1129826084e10c041b1e391410)))))) (.step 43 (.step 50 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.sum 14 14 0x51d08323030c2e30d0846912884c217886441c2c723070c10)) (.step 18 (.sum 16 21 0x2428840814382c0e4030103c2474342a2032341a2c0c242e6024143470441046444ae04c405680704472) (.step 18 (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 46 (.sum 18 20 0x110a10408110e0540e600c0403c211d0c42a31068940c6009044347106040464112a004c2e158385c241804410) (.step 54 (.step 39 (.sum 15 10 0xa14440828045079026104e30ac21708361472) (.step 39 (.sum 14 11 0xc289021402307b4482138856217286c51ca410) (.sum 15 11 0x50a22041402283c9120827185610b8c1b0a392410))) (.step 39 (.sum 15 14 0xa1c0c02207891d060f14342088411a225504c109c21810363c72) (.step 39 (.sum 16 19 0x243820301402203c4474142a141a0c1e2024243444182046844a704c084e2060206c64722410) (.sum 15 15 0x50e0601103c48e83078a1a1044208d1129826084e10c041b1e391410)))))) (.sum 13 7 0x50e2078c2a819306a85d024)))))) (.step 44 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10)) (.step 50 (.step 51 (.sum 15 11 0x303901e24741818411a225106640e111c920e143a) (.step 39 (.step 43 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 54 (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 15 11 0x303881e247418184110823405240e111c920e143a) (.step 41 (.step 46 (.sum 15 11 0x91d0c230c488895214902b205c20cc9070a1d0c14) (.sum 15 10 0xa14440828045079026104e30ac21708361472)) (.sum 13 4 0x60651210a486c)))) (.sum 15 11 0x308123a184688950130427106640d911c8a1d0c14))) (.step 39 (.step 43 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 15 11 0x303881e247418184110823405240e111c920e143a) (.step 41 (.step 46 (.sum 15 11 0x91d0c230c488895214902b205c20cc9070a1d0c14) (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 20 19 0x242800c20084080a40e04c022503c4a4740241e030442d8460284e04852940540405c280709c4724841c2543a08c14) (.step 42 (.sum 17 17 0x44280a104102128044474220f0c1190895004c28275015070ac485c1033451c848741414) (.sum 17 19 0x30a078402408160713008e078e474060f0c111008dc44a242610139b0a8105c5038791c8e8741414))))) (.step 54 (.sum 13 4 0x60651210a486c) (.sum 15 15 0x30806070c02207891d0822104688946130427185210d881c2239143a)))))) (.step 43 (.sum 17 13 0x124062613111d0d818243418232112108949056403209070d8201414) (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.sum 15 11 0x303881e247418184110823405240e111c920e143a) (.step 41 (.step 46 (.sum 15 11 0x91d0c230c488895214902b205c20cc9070a1d0c14) (.step 48 (.sum 12 5 0x846c48860c72c14) (.step 32 (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 15 9 0x2474208c214a02a086020ccf1c920e143a) (.step 42 (.sum 16 17 0x242884082c0224742c1e20401046444a904c284e50543056105c086010665c72143a) (.sum 15 14 0x601247428183079020104688944130427205410c04199e39143a)))) (.sum 15 17 0xc2828409020607103c48e88100822104688948130827105640e111c8a1d1c10)))) (.step 54 (.sum 13 4 0x60651210a486c) (.sum 15 12 0x184091d0c23444a40982138829106620d911c8a1d0c14))))))))) (.sum 15 12 0x2851102123a1434308d112b426205850c9b1c8a0e0c14))))) (.step 44 (.step 48 (.sum 12 5 0x846c48860c72c14) (.sum 16 13 0x24060c2644742c0c24342046844a104c105810607472241c2c10)) (.step 39 (.sum 16 14 0x24282c2084082474240a143490421846444a604c284e405844720c14) (.step 39 (.sum 19 18 0x121402c20108102903816012847408814510d0e021280442808d4112834260284e080b0a01c282392641c) (.sum 15 16 0x185050812040c0e48e850d18212044208d1129026104e20b081c22391c10))))) (.sum 12 3 0x844846870))) (.step 41 (.sum 12 2 0xc4a852) (.step 41 (.step 30 (.step 43 (.sum 16 12 0x24060c2644742c0c24343412805210568472241c2c101414) (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.sum 21 18 0x12850244084a23a0510a8500640f41a02a1b0a10b80f814044342ee0900e132500a412056140385051c80883822c14))) (.sum 15 11 0x40f123a0c0a38244110624405288e49070a1d0c14)) (.step 41 (.step 52 (.sum 14 5 0x1c12312085281a0c14) (.step 53 (.sum 12 2 0x85286a) (.step 53 (.step 30 (.step 33 (.step 44 (.step 32 (.step 51 (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 18 (.sum 16 20 0x24060c2624384474142a2032141a4c0c242e202424343412844a204c10582066207084724c101414) (.step 18 (.step 49 (.step 48 (.sum 15 16 0x2851102123a2c2aa06550b8a1a14128895c13102d206050c541c3239141c) (.step 47 (.sum 16 16 0x1428440824742c2a2c1a502414341412a418444a704c205a505e30601472141c) (.sum 15 15 0x9018613247420647030a1714342825112882c105e40e111c8a0e1c10))) (.sum 14 12 0x9018c265068c0c8091412906244841610623041414)) (.sum 13 7 0x50e2078c2a819306a85d024)))) (.sum 16 14 0x24060c2644742c0c34122040844a105820668472241c243a2c101414)) (.step 48 (.step 40 (.step 46 (.sum 14 11 0x24063098c0c504a448814085821710603041414) (.step 54 (.sum 15 9 0xc2848108102224085a10b8a1b0a39241c) (.sum 16 12 0x24060c26447424343412844a504c1058286c8472241c1414))) (.sum 16 13 0x1428440814740c340842244a304c5050205a6060906884724414)) (.step 40 (.step 54 (.step 46 (.sum 17 14 0x2080c4426223a1903048682412322421129c0a048581c2e0418048386410) (.sum 15 9 0xc2848108102224085a10b8a1b0a39241c)) (.sum 16 12 0x24060c26447424343412844a504c1058286c8472241c1414)) (.sum 16 14 0x24060c2644744c0c243424122042844a304c20501058106074724c10)))) (.step 47 (.step 18 (.sum 18 17 0x64286102064741f0a87c1a3c09034343d06030423112a504c30160f05e401a0206a311c85414) (.step 18 (.sum 16 16 0x1428440824742c2a2c1a502414344412a418444a404c2058505e4472141c3414) (.sum 16 18 0x142844085438503c24742c2a2c1a502414344412a418444a404c2058505e4472141c3414))) (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 43 (.step 50 (.sum 17 13 0x447440322415908948448121a13098483814141a091b040d8192406) (.sum 14 15 0xc28902147420c8c2e30d0c12912b84c416085e6191070f1c8c1c)) (.step 24 (.step 51 (.step 48 (.sum 17 15 0x19018384c30300a15280c81844a42e322420178c0c020689038191c838201414) (.step 39 (.step 54 (.sum 14 9 0xc289020c02307904c213905621a886c) (.sum 15 13 0x1438180491d060f14342825112a826084e10c041990363c72)) (.step 39 (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 15 14 0xa1c140248e83078a1a14122098213a02a086020cc21a9e392410) (.step 42 (.sum 16 17 0x242884081438540224742c1e14341412444a904c284ea054405608601066486a3c72) (.sum 15 14 0xa1c140248e83078a1a141288944130427205410c041984353c72)))) (.step 54 (.sum 14 10 0x30a24083008c1e512084e415886a61b1410) (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 15 14 0xa1c0c0248e83078a1a14126098213a02a086020cc41b1e391410) (.step 42 (.sum 15 14 0xa1c0c0248e83078a1a141288954130427105410c041990363c72) (.sum 15 14 0xa1c0c0248e83078a1a14128894c130427105410c041988363c72)))))))) (.step 48 (.sum 17 15 0x19018384c30300a15280c81844a42e322420178c0c020689038191c838201414) (.step 55 (.step 39 (.step 54 (.sum 14 9 0xc289020c02307904c213905621a886c) (.sum 15 11 0x308123a141288952130427086020cc81b1e39143a)) (.step 39 (.step 54 (.sum 14 10 0x30a24085008c1ed12084e415906aa1b2410) (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 15 9 0x247428250150430106610d4f1c920e143a) (.step 42 (.sum 15 14 0x6100c0248e8504a225484c109c8150430106610d481b1e39143a) (.step 32 (.sum 16 17 0x24060c261030140244740c1e24124040844a704c084e205410602066286c7472243a) (.sum 14 11 0xc283082408300a040f12084e815105641aa86e)))))) (.step 54 (.sum 14 10 0x30a24083008c1e512084e415886a61b1410) (.step 32 (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 15 9 0x247428250150430106610d4f1c920e143a) (.step 42 (.sum 15 14 0x6012474183c5049020444aa098213882a086020cc81b1e39143a) (.sum 15 14 0x6012474183c5049020444a6098213882a086020cc41b1e39143a)))) (.sum 14 10 0x30a0c209022040712084e415886a61b9410))))) (.sum 15 15 0x9018613103048e840c8a17143428251129826105e30dc81c2239141c)))) (.sum 12 3 0x83084485e)))))) (.step 54 (.sum 15 8 0x18509021021444820b441a9436241c) (.step 47 (.step 18 (.step 44 (.sum 16 12 0x24060c26447424343412844a504c1058286c8472241c1414) (.sum 18 17 0x642861020c4741f0a87c1a3c09064343d061844a94130c0583c1796068081a98472190705414)) (.step 18 (.sum 15 15 0x91d06150c1a282c8090a1a241268304108a24444a20bd11c920e1414) (.sum 15 17 0x2438407891d06150c1a282c8090a1a241268304108a24444a20bd11c920e1414))) (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 24 (.sum 16 16 0x24060c261030547428322c2e2c342c1230421c48a44a285e186a5070a4725c1c) (.sum 12 3 0x83084485e)))))) (.step 54 (.step 33 (.step 44 (.sum 16 15 0x24060c26203c44742c0c341220422044844a10588472241c243a2c101414) (.step 50 (.step 43 (.sum 17 13 0x447440322415908948448121a13098483814141a091b040d8192406) (.step 39 (.sum 14 9 0xc289020c02307904c213905621a886c) (.step 39 (.sum 14 10 0x30a24085008c1ed12084e415906aa1b2410) (.sum 14 10 0x30a24083008c1e512084e415886a61b1410)))) (.sum 14 7 0xc28902204c416106421b1472))) (.sum 15 8 0x18509021021444820b441a9436241c)) (.step 39 (.sum 15 12 0x184040f123a1c122089112a026084e40d911c8a1d0c14) (.step 39 (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 14 8 0x20f1474211205441a24725070c3a) (.step 42 (.sum 15 13 0xc20180440f123a104488952130427205440d081b2239143a) (.sum 15 12 0x1840300881e247420891128426084e40a881a2239143a)))) (.step 42 (.sum 12 2 0xc4a854) (.step 42 (.sum 14 8 0x20f1474211205441a24725070c3a) (.step 42 (.sum 15 13 0xc20207891d0e09104488950130427105440d911c8a1d0c14) (.sum 15 13 0xc20207891d0e09104488948130427105420d911c8a1d0c14)))))))) (.step 25 (.sum 14 10 0x51d083230b8c2c30d0844912906881a941c) (.sum 18 17 0x16474090a84032070680c3613030442e110d0cc120b122c44a0c1a2e86a101c0441c130404c14))))) (.step 54 (.sum 13 4 0x60651210a486c) (.step 44 (.sum 16 12 0x24060c26447424343412844a504c1058286c8472241c1414) (.step 39 (.step 30 (.step 47 (.step 18 (.sum 16 15 0xc2044740c2a0c1a102424343c121418844a904c084e105e406c84721c14) (.step 18 (.sum 16 16 0x1428440824742c2a2c1a502414344412a418444a404c2058505e4472141c3414) (.sum 16 18 0x142844085438503c24742c2a2c1a502414344412a418444a404c2058505e4472141c3414))) (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 51 (.sum 15 13 0x247488e481b0833084e90991128a1c1434183c3050e090c02) (.sum 16 17 0x14200c02447420320c1e242e0c0a2412844a804c184e205e2066406c40708472243a)))) (.sum 15 12 0x184040f123a1c122089112a026084e40d911c8a1d0c14)) (.step 39 (.step 31 (.step 30 (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 24 (.step 51 (.sum 16 17 0x24060c2624381030140244740c1e24343412844a604c084e20522066286c84721414) (.step 55 (.step 46 (.step 32 (.sum 15 14 0x12030c2648e87028e0920408895613082e106650d891c8a1d0c14) (.step 43 (.step 33 (.sum 16 13 0x440614264474243434122042844ab04c1856085c506c74721414) (.sum 14 11 0xc283082408301103e81094482139052416186e)) (.sum 17 17 0x6c283a106902048e8ac040e09460fb4080444a38272a149e0ac205c08333c1b828740c14))) (.step 32 (.sum 16 17 0x24060c261030140244740c1e34124040844a604c084e20522066286c8472243a1414) (.step 47 (.step 18 (.sum 15 14 0xa1444082854506901214124830c130c2c085c40bc41b8a391414) (.step 18 (.sum 15 12 0x18509020a15141a4048504a20c104c20b081784371414) (.sum 13 7 0x50e2078c2a819306a85d024))) (.sum 16 19 0x14282c2044082c0244742032242e243424128040bc48844a284ea052205c205e706e4070c472)))) (.sum 16 15 0xc2024060c2610300c02447424343412844a584c084e2052286e84721414))) (.step 47 (.step 18 (.sum 15 15 0x50e0818103c48e830a860d102428689048a0c444aa09881b22391414) (.step 18 (.sum 16 16 0x1428440824742c2a2c1a502414344412a418444a404c2058505e4472141c3414) (.sum 13 7 0x50e2078c2a819306a85d024))) (.sum 12 3 0x83084485e)))) (.sum 15 14 0x610103c48e8704841f104488944130427185210d911c8a1d0c14)) (.step 31 (.step 51 (.sum 15 15 0x50e0a012474183c3028a1a1c12407d112a426084e20cc81b22390c14) (.step 43 (.sum 16 15 0xc2024060c260c02447424343412203e844a984c084e1056486c84721414) (.step 32 (.sum 15 15 0x500923a0c1e1814704901f204088952130427106640d911c8a1d0c14) (.sum 16 17 0x24282c2084082c0224744c0a1c12a03e8040444a604c284e405610664472143a0c14)))) (.step 31 (.step 55 (.sum 13 6 0x1804c0a41f51210a486e) (.step 24 (.sum 16 15 0xc2024060c2610300c02447424343412844a584c084e2052286e84721414) (.step 47 (.sum 17 17 0x14200a01211d028540c220605110d0d8242418822516130209c5852102f0a1ba08e42c14) (.sum 12 3 0x83084485e)))) (.step 30 (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 24 (.step 51 (.sum 16 17 0x24060c2624381030140244740c1e24343412844a604c084e20522066286c84721414) (.step 55 (.step 46 (.step 32 (.sum 15 14 0x12030c2648e87028e0920408895613082e106650d891c8a1d0c14) (.step 43 (.step 33 (.sum 16 13 0x440614264474243434122042844ab04c1856085c506c74721414) (.sum 14 11 0xc283082408301103e81094482139052416186e)) (.sum 17 17 0x6c283a106902048e8ac040e09460fb4080444a38272a149e0ac205c08333c1b828740c14))) (.step 32 (.sum 16 17 0x24060c261030140244740c1e34124040844a604c084e20522066286c8472243a1414) (.step 47 (.step 18 (.sum 15 14 0xa1444082854506901214124830c130c2c085c40bc41b8a391414) (.step 18 (.sum 15 12 0x18509020a15141a4048504a20c104c20b081784371414) (.sum 13 7 0x50e2078c2a819306a85d024))) (.sum 16 19 0x14282c2044082c0244742032242e243424128040bc48844a284ea052205c205e706e4070c472)))) (.sum 16 15 0xc2024060c2610300c02447424343412844a584c084e2052286e84721414))) (.step 47 (.step 18 (.sum 15 15 0x50e0818103c48e830a860d102428689048a0c444aa09881b22391414) (.step 18 (.sum 16 16 0x1428440824742c2a2c1a502414344412a418444a404c2058505e4472141c3414) (.sum 13 7 0x50e2078c2a819306a85d024))) (.sum 12 3 0x83084485e)))) (.sum 15 14 0x610103c48e8704841f104488944130427185210d911c8a1d0c14))))) (.step 30 (.step 43 (.step 33 (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 47 (.step 18 (.sum 15 14 0x123a0c2a18344090a1a24122830410a225504c20bc81b22391414) (.step 18 (.sum 16 16 0x1428440824742c2a2c1a502414344412a418444a404c2058505e4472141c3414) (.sum 13 7 0x50e2078c2a819306a85d024))) (.sum 15 15 0x90186132474206450b8a1a14128894c13082b105e30d881c2239141c))) (.sum 16 15 0x14282c2044086474140a34344c127042c44a304c284e50522058c4721c14)) (.step 47 (.sum 18 18 0x130a02c204902144741d0a83c2205028a4344b048e418a1129104c0a138f85224158e05ea11c88c14) (.step 25 (.sum 12 5 0xc3883c832c2ec2c) (.step 24 (.step 32 (.step 51 (.sum 16 20 0x24060c2624381030140244742032141e242e24342412844a604c104e2052205e2066286c40708472) (.sum 16 20 0x24060c261030140244742032141e242e24124040844a604c104e2052205e2066286c40708472243a)) (.sum 17 18 0x28505c202204311d0c064642e1605190d0c8250040c22506130b09cb052102b1817980e18472)) (.sum 12 3 0x83084485e))))) (.sum 15 13 0xc20207891d0e09104488948130427105220d911c8a1d0c14)))))))))))))
  ⟨⟨⟨⟨⟨N,⟨a7,d7⟩⟩,⟨⟨J,E⟩,⟨d8,d3⟩⟩⟩,⟨⟨V,⟨w,j⟩⟩,⟨⟨y,d9⟩,⟨p,d0⟩⟩⟩⟩,⟨⟨⟨r,⟨d4,C⟩⟩,⟨⟨d5,f⟩,⟨L,B⟩⟩⟩,⟨⟨⟨c2,e1⟩,⟨d6,a2⟩⟩,⟨⟨c3,h⟩,⟨d1,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨t,⟨b3,plusadv14⟩⟩,⟨⟨plusaug104,plusaug105⟩,⟨plusaug107,plusaug2⟩⟩⟩,⟨⟨⟨plusaug26,plusaug29⟩,⟨plusaug30,plusaug33⟩⟩,⟨⟨plusaug57,plusboost62⟩,⟨plusboost63,pluscut0⟩⟩⟩⟩,⟨⟨⟨pluscut12,⟨pluscut16,pluscut19⟩⟩,⟨⟨pluscut29,pluscut3⟩,⟨pluscut33,pluscut38⟩⟩⟩,⟨⟨⟨pluscut4,plusintD⟩,⟨plusparA,plusparK⟩⟩,⟨⟨plusparK2,plusred⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤1*k+1*d+2*(a%2)+3*i-2*b+1*v:=by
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
 refine tree66eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - r26;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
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
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - red;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionEb66

section UnitCompanionPb66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (w:0≤ H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (b1:0≤ 2*a+2*i+4*R+m)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (t:0≤ -k∨0≤ -2+k)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a3:0≤ -rA∨0≤ -1+rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc11:0≤ o-2*d-1∨0≤ a+R-rA∨0≤ -a-R+rA-2)
 (pluspbc25:0≤ (R+a-rA+o)-4∨0≤ 2-(R+a-rA+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R)):
 0≤3*k+3*a-4*d+6*o-9*z+18*i-6*T+6*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 row68_6 row68_27) (.branch 3 row68_7 (.branch 4 row68_32 row68_4))) (.branch 7 (.branch 6 row68_5 row68_17) (.branch 8 row68_10 (.branch 9 row68_2 row68_3)))) (.branch 15 (.branch 12 (.branch 11 row68_33 row68_26) (.branch 13 row68_35 (.branch 14 row68_80 row68_19))) (.branch 17 (.branch 16 row68_114 row68_29) (.branch 18 row68_24 (.branch 19 row68_70 row68_433))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 row68_60 row68_30) (.branch 23 row68_131 (.branch 24 row68_177 row68_371))) (.branch 27 (.branch 26 row68_519 row68_63) (.branch 28 row68_52 (.branch 29 row68_164 row68_112)))) (.branch 35 (.branch 32 (.branch 31 row68_271 row68_187) (.branch 33 row68_293 (.branch 34 row68_428 row68_491))) (.branch 37 (.branch 36 row68_46 (.leaf (.alt (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))) (.alt (.le (.num 0) (.sub (.add (.var 3) (.var 10)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.neg (.var 3)) (.var 10)) (.var 22)) (.num 2))))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.add (.var 10) (.var 3)) (.var 22)) (.var 5)) (.num 4))) (.le (.num 0) (.sub (.num 2) (.add (.sub (.add (.var 10) (.var 3)) (.var 22)) (.var 5)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.var 10) (.num 1))) (.le (.num 0) (.sub (.neg (.num 2)) (.var 10))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.mulL 3 (.var 0)) (.mulL 3 (.var 3))) (.mulL 4 (.var 4))) (.mulL 6 (.var 5))) (.mulL 9 (.var 6))) (.mulL 18 (.var 7))) (.mulL 6 (.var 12))) (.mulL 6 (.var 13))) (.num 0)))))))))
  (.step 24 (.step 34 (.step 36 (.sum 15 11 0x110aa01874001818b070a272408c84dc111024340e) (.step 36 (.sum 16 10 0x2410403094001c0c1c1c144e642690444048340e) (.sum 14 11 0x342a40c14007070c4e702241ad0990448121c0e))) (.step 26 (.step 37 (.step 31 (.step 38 (.sum 16 11 0x24100830c400342c340c144e940a3426384a304c340e) (.sum 16 11 0x14103400242c1c1c0c4e840a1426383e204a504c1c0e)) (.step 29 (.sum 14 10 0xd0ab030d001c1c313b40ad09a03a60f9c0e) (.sum 16 9 0x641094001c0c1c1c144e940a6426803a340e))) (.step 23 (.step 33 (.sum 15 10 0x101a242a406030712091408808441104170c0e) (.step 36 (.sum 15 10 0x101a242a183850220211044409081284170c0e) (.step 36 (.step 35 (.step 25 (.sum 15 10 0x627184a208580c8c18342c3838d068e071c08) (.step 15 (.step 18 (.step 27 (.sum 14 6 0x80da032411a048207882e) (.sum 14 11 0x103490a8c2080d9030303140840910444128c0e)) (.sum 18 14 0x2908b2034a10a8a4185105834106e0c0142845021402448110c84a3c0b82402)) (.step 18 (.sum 18 15 0x32034a10a8a4182908144160d041b830050a1140850091204432128a01e3c0b82402) (.sum 18 14 0x2908b2034a10a8a4185105834106e0c0142845021402448110c84a3c0b82402)))) (.step 35 (.sum 14 8 0x80d242a40c0c1c411904a20b8c0e) (.sum 12 2 0x844846))) (.sum 14 8 0x80d242a3071408411204820b8c0e)))) (.step 33 (.step 30 (.step 18 (.sum 15 10 0x12150c2040609048a041024808441104172404) (.sum 17 14 0xa8459034a21515061482d40305a09030a11810a0243c1e6410920881402)) (.step 38 (.sum 15 9 0x5400189c5048e04441a684c60f0822304c) (.step 35 (.sum 15 10 0x81a1c1c189c504a20d0c0a684c61198261c0e) (.step 35 (.sum 15 10 0x1a153030680070706274c0a684c8108c231c0e) (.sum 12 2 0x844846))))) (.step 36 (.sum 16 9 0xc4001c1c144e940a642680426048182e1c0e) (.step 36 (.step 35 (.sum 15 9 0x640068583139a0d1c0a20846119824182e) (.step 35 (.step 18 (.sum 14 8 0x90a8c2040c1024411904a20ba404) (.step 30 (.sum 18 14 0x2908b2034a10a8a4185105834106e0c0142850090f03c041111046321282402) (.step 31 (.sum 15 9 0x640068583139a0d340a307860f88213048) (.sum 14 11 0x342a5001c1c313a414502b426e0fa042c129c0e)))) (.sum 12 2 0x844846))) (.sum 14 9 0x342a7070c4e702341ad099042c121c0e)))))) (.step 36 (.sum 15 11 0x1c0d221540301818b070a272408e8159099024340e) (.step 36 (.sum 16 10 0x9034241040301c0c1c1c144e940a64264048340e) (.sum 14 11 0x1034d0a90307070c4e702241a502b4268121c0e))))) (.step 32 (.sum 16 9 0x3030342c1c0c0c4ec41264144c08e0401c0e) (.step 15 (.step 34 (.sum 14 10 0xc0c3400d0b1c0c3139c14706a840c111c0e) (.step 23 (.step 26 (.step 18 (.step 37 (.step 33 (.sum 16 10 0x4c00342c1c0c0c4e4c121c144c0a8042304a1c0e) (.step 31 (.sum 15 8 0x6060d0b0e060c4ec83460fa0211c0e) (.sum 15 10 0x18184400685870306272414881420f90211c0e))) (.step 35 (.sum 15 9 0x303068587030627641a80806110c231c0e) (.step 35 (.step 27 (.step 25 (.sum 16 11 0xa0341c20c0321c1c441430248040a046c04a64041c0e) (.sum 14 8 0x40d203680c20325049414207882e)) (.sum 15 11 0x140d32151c20c06c703120a30248081411b0251c0e)) (.sum 12 2 0x844846)))) (.step 31 (.step 33 (.step 37 (.sum 15 9 0x640068587030627640a307c81098251c0e) (.step 35 (.sum 15 9 0x303068587030627641a80806110c231c0e) (.step 35 (.step 28 (.sum 17 15 0x1508b80685418520b51018185034145012500e0608008440c2314079905c1402) (.step 28 (.sum 14 5 0x83430518388108846) (.sum 19 14 0x7a1168034788543d0600e141d4143c048780e18820018446d08cf0128b41703402))) (.sum 12 2 0x844846)))) (.sum 15 8 0x6060d0b0e060c4ec83460fa0211c0e)) (.step 28 (.sum 18 15 0xa422e60d0a4185105a84061304814281f0514024a00e0483e16110a01e640b82402) (.step 28 (.sum 14 10 0xc0c3c00d0b1c0c313ac14f02983840f9c0e) (.sum 19 15 0x79088f20c75c001e818511386e09034287d829ef02bc2133c02478070d60f832010f40e))))) (.sum 14 10 0xc0d3030d0b1c0c3139c14706b40aa101c0e)) (.sum 15 9 0x30307800d0b06272c1238291068605182e))) (.step 23 (.step 26 (.step 34 (.sum 14 10 0xc0c3400d0b1c0c3139c14706a840c111c0e) (.step 37 (.step 33 (.sum 16 10 0x4c00342c1c0c0c4e4c121c144c0a8042304a1c0e) (.step 31 (.sum 15 8 0x6060d0b0e060c4ec83460fa0211c0e) (.sum 15 10 0x18184400685870306272414881420f90211c0e))) (.step 35 (.sum 15 9 0x303068587030627641a80806110c231c0e) (.step 35 (.step 28 (.sum 17 13 0x1c0342a0c2905a880c0c281a0a500e0608008440c2314079905c1402) (.step 28 (.sum 12 6 0x834830c1483884684a) (.step 18 (.sum 19 15 0x1a00d1e2150f4181e840070a0ea0a1e0243c070c41000c2236846780943c078b41703402) (.sum 19 14 0x7a1168034788543d0600e141d4143c048780e18820018446d08cf0128b41703402)))) (.sum 12 2 0x844846))))) (.sum 14 10 0xc0d3030d0b1c0c3139c14706b40aa101c0e)) (.sum 15 9 0x30307800d0b06272c1238291068605182e)))))
  ⟨⟨⟨⟨⟨a6,u⟩,⟨w,⟨b5,h4⟩⟩⟩,⟨⟨h8,b0⟩,⟨x,⟨V,c7⟩⟩⟩⟩,⟨⟨⟨h,Q⟩,⟨M,⟨h6,b1⟩⟩⟩,⟨⟨q,N⟩,⟨B,⟨p,j⟩⟩⟩⟩⟩,⟨⟨⟨⟨e4,L⟩,⟨a9,⟨t,a2⟩⟩⟩,⟨⟨a3,G⟩,⟨a0,⟨plusaug2,plusaug75⟩⟩⟩⟩,⟨⟨⟨plusaug87,plusaug90⟩,⟨plusintD,⟨plusintD2,plusintz⟩⟩⟩,⟨⟨plusparA2,pluspbc11⟩,⟨pluspbc25,⟨pluspbc78,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤3*k+3*a-4*d+6*o-9*(a%2)+18*i-6*T+6*v:=by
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
 refine tree66pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r34;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r15 eu na;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionPb66
end ProofsCompanionPb66

section ProofsCompanionEb68
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree68eb_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (c7:0≤ -8-4*yy+4*g-xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_25 (.branch 4 row68_7 row68_9))) (.branch 8 (.branch 6 row68_32 (.branch 7 row68_8 row68_17)) (.branch 9 row68_10 (.branch 10 row68_2 row68_3)))) (.branch 17 (.branch 14 (.branch 12 row68_33 (.branch 13 row68_0 row68_35)) (.branch 15 row68_1 (.branch 16 row68_20 row68_395))) (.branch 20 (.branch 18 row68_29 (.branch 19 row68_14 row68_24)) (.branch 21 row68_70 (.branch 22 row68_226 (.leaf (.le (.num 0) (.sub (.num 2) (.var 20))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 row68_45 (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) row68_581)) (.branch 27 row68_54 (.branch 28 row68_570 row68_163))) (.branch 32 (.branch 30 row68_582 (.branch 31 row68_492 row68_61)) (.branch 33 row68_12 (.branch 34 row68_16 row68_31)))) (.branch 41 (.branch 38 (.branch 36 row68_367 (.branch 37 row68_503 row68_583)) (.branch 39 row68_331 (.branch 40 row68_102 row68_727))) (.branch 44 (.branch 42 row68_494 (.branch 43 row68_368 row68_89)) (.branch 45 row68_107 (.branch 46 row68_18 row68_728))))))
  (.step 41 (.step 38 (.sum 12 2 0x84cc42) (.step 38 (.sum 17 13 0x445c822d0c14a00981440321507088c83844121e080f038a8186406) (.step 38 (.sum 17 13 0x445c822d0c148a09904420a20190a83844641c22090f040781c6406) (.sum 17 13 0x445c822d0c148709904420a20190a83844641c22090f038a8186406)))) (.step 34 (.step 35 (.step 42 (.sum 17 13 0x445c822d0c15200881440321507088c83844121e080f038a8186406) (.sum 17 15 0x917108b480549a28161190089342c1a1511090b83c241236062f0289810bc04)) (.step 35 (.step 42 (.sum 17 13 0x445c822d0c15200881440321507088c83844121e080f038a8186406) (.step 37 (.step 28 (.step 36 (.sum 16 10 0x1054245028488038242c0c24241c140c240a6402) (.step 29 (.sum 16 12 0x245c845a304a58488044303a342a1c222412140c6406c400) (.sum 17 13 0x545ca22d0812a8088383a181c1f0a82844b41c2a0921030880c3402))) (.step 28 (.sum 14 4 0x215203830c2418) (.step 27 (.sum 16 13 0x245c845a34500846804420382036342c342a0c1e441c240c1c04) (.step 27 (.sum 17 16 0x122e2116900a934502c2320110407160369a160d0a888485c1e62061702958100c00) (.step 27 (.sum 17 14 0x88b9045a182540110288040381c1b190a83844641c1e0823030c80c3c02) (.sum 16 13 0x245c845a34500846804420382036342c342a0c1e441c240c1c04)))))) (.step 20 (.sum 12 2 0x84a828) (.sum 17 16 0x222e41168109500440620090c81860442a1014050988838141a120c0305858244c0c)))) (.step 42 (.sum 17 13 0x445c822d0c15200881440321507088c83844121e080f038a8186406) (.sum 17 16 0x322e6116840a8d4502c2360111a858942a0a1217078c824b41046060702858101c04)))) (.step 44 (.step 42 (.step 38 (.sum 12 2 0x84cc42) (.step 38 (.sum 17 13 0x445c822d0c15200981440321507088c83844121e080f038a8186406) (.step 38 (.step 43 (.sum 12 2 0x85684c) (.step 43 (.sum 15 9 0x285820ac414922844404858309120e2408) (.sum 17 13 0x545ca02b0815078a0804ca2210d10078587c2a0a112d070a8244406))) (.sum 13 4 0x42c2132880c0e)))) (.sum 15 9 0x285820a89142220242c18489070a062408)) (.step 42 (.step 35 (.sum 17 13 0x445c822d2616060a818469c2241108c8541c220e0f1104878186406) (.step 35 (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 17 12 0x222e4116870b03054802718110c8541c22320e11048a8186406) (.step 39 (.sum 17 15 0x1117208b49858182a18138308d38448221190a838441c1e220915030c80c1c02) (.step 26 (.sum 17 15 0x1117208b48858182a04138308d50448221140d0c8541c220e0f11048c80c3c04) (.step 26 (.sum 17 15 0x1117208b49858182a0611a70890442301a190a838441c1e220915030c80c1c02) (.step 26 (.sum 17 15 0x11170d8b430540c232211208849834321507088383c44121e0715030c80c8404) (.sum 12 4 0xc5a84e834c02))))))) (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 17 12 0x222e4116870b03054802718110c8541c22320e11048a8186406) (.step 39 (.sum 17 14 0x88b9045a4c2c0c150609c18469c2241108c8541c220e0f1104878186406) (.sum 17 14 0x88b9045a342c0c150609c18466c2241108c8541c220e0f1104878186406)))))) (.step 35 (.sum 17 14 0x48b8845a402a4d140b08cb84442214d0b0685444242e0f09048d8190408) (.step 35 (.step 36 (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.step 28 (.sum 12 3 0x844838c02) (.step 28 (.sum 14 4 0x215203830c2418) (.step 20 (.sum 17 12 0x222e4116870b1004e3022100e0c85430280e1119070a8186406) (.sum 20 18 0x3445cd045a0385803054d004e2203818432064303642a180280c42601c223641c0c41a18418064163b40c06406)))) (.step 39 (.sum 14 12 0x41524508138848211884490b0c24307940c9020c02) (.step 26 (.sum 14 12 0x41524504139848211944040d242c3090c1e9020c04) (.step 26 (.sum 14 12 0x41524502120846211203490b0c24307940c9020c02) (.step 26 (.sum 16 16 0x245c1054545048482046844224408034542c342a0c24241e2412540c24086404) (.sum 12 4 0xc5a84e834c02))))))) (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.step 20 (.sum 17 12 0x222e4116a009c38483022190a860501c22320e11048a8186406) (.sum 19 18 0xe22e7045ae009c0e12018220c43206860790a86014064260384479070320d0c4180682c4d049020606406)) (.step 39 (.sum 16 14 0x245c845a3450604e4048184678448442342c342a1c1e2412440c1c02) (.step 28 (.sum 12 3 0x844838c02) (.step 28 (.sum 14 4 0x215203830c2418) (.step 26 (.sum 16 14 0x245c845a3450204e204818466044844220384034342c342a1c1e2c04) (.step 26 (.sum 16 14 0x245c845a3450404818467844844220386034342c342a1c1e440c1c02) (.step 26 (.step 16 (.sum 17 13 0x445c5e2d0e120308ca8448221100e09068642a0c1007078a8183404) (.sum 17 18 0x88b8845a042406118e0890442181c200d02860642a061108080383c44180a0b19030480c6c04)) (.sum 12 4 0xc5a84e834c02)))))))))) (.step 16 (.step 28 (.sum 12 3 0x844838c02) (.step 28 (.sum 14 4 0x215203830c2418) (.step 36 (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 17 12 0x222e41168d0b1004e0c23361108070642a0c100707838203c0c) (.step 39 (.sum 14 11 0x1054914104e2120846211242c3090c1e3032408) (.sum 14 11 0x1054914104e6120846710242c3090c1e3032408)))) (.sum 17 12 0x222e41168d09018466c22411088070642a0c100707838203c0c)))) (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 18 17 0xc45cc1168a854c013848460c1106c30490a82424340804c1e690606c16170496410450308408) (.step 39 (.sum 17 18 0x48b8845a502a2d141609c38465c22211084860b42c1a151109080403c1e420c09058d8190408) (.step 36 (.sum 14 10 0x615104e612144050f8c3030910209062408) (.sum 17 17 0x445c822d14138709018463422411082860642a061108080383c44180a0b0d04898182406))))))))))))
  ⟨⟨⟨⟨⟨N,a7⟩,⟨d7,⟨J,E⟩⟩⟩,⟨⟨a8,⟨d8,d3⟩⟩,⟨w,⟨e0,j⟩⟩⟩⟩,⟨⟨⟨y,⟨p,d0⟩⟩,⟨r,⟨C,F⟩⟩⟩,⟨⟨L,⟨B,c2⟩⟩,⟨a2,⟨h,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨c4,⟨c7,score62⟩⟩,⟨plusadv12,⟨plusadv14,plusaug0⟩⟩⟩,⟨⟨plusaug105,⟨plusaug107,plusaug14⟩⟩,⟨plusaug26,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug33,⟨plusaug86,plusaug92⟩⟩,⟨plusboost62,⟨plusboost63,pluscut3⟩⟩⟩,⟨⟨pluscut4,⟨pluscut8,plusparA⟩⟩,⟨plusparK,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68eb_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_25 row68_7)) (.branch 4 row68_9 (.branch 5 row68_32 row68_8))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_13 row68_10)) (.branch 10 row68_2 (.branch 11 row68_3 row68_33)))) (.branch 18 (.branch 15 (.branch 13 row68_0 (.branch 14 row68_35 row68_1)) (.branch 16 row68_20 (.branch 17 row68_395 row68_19))) (.branch 21 (.branch 19 row68_81 (.branch 20 row68_29 row68_14)) (.branch 23 (.branch 22 row68_24 row68_70) (.branch 24 row68_226 (.leaf (.le (.num 0) (.sub (.num 2) (.var 20))))))))) (.branch 38 (.branch 31 (.branch 28 (.branch 26 row68_45 (.branch 27 row68_620 row68_621)) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) (.branch 30 row68_581 row68_54))) (.branch 34 (.branch 32 row68_163 (.branch 33 row68_582 row68_492)) (.branch 36 (.branch 35 row68_61 row68_12) (.branch 37 row68_16 row68_235)))) (.branch 44 (.branch 41 (.branch 39 row68_367 (.branch 40 row68_503 row68_583)) (.branch 42 row68_331 (.branch 43 row68_102 row68_727))) (.branch 47 (.branch 45 (.leaf (.le (.num 0) (.sub (.var 18) (.neg (.num 4))))) (.branch 46 row68_368 row68_89)) (.branch 49 (.branch 48 row68_107 row68_214) (.branch 50 row68_18 row68_728))))))
  (.step 41 (.sum 12 2 0xc48852) (.step 42 (.sum 12 2 0xc48854) (.step 31 (.sum 12 3 0xc0083ec4a) (.step 45 (.step 41 (.sum 17 13 0x446482310c16a00a41446321707098c83844121e080f030a8146404) (.step 46 (.step 41 (.sum 12 2 0x85285c) (.step 30 (.step 47 (.sum 13 4 0x60651190a485e) (.step 38 (.sum 17 13 0x1c1e32020709888c83c0a2209190ba08913c4a0c260c16930bd0462) (.step 38 (.sum 17 15 0x7078c8081c2622320f0088824642e281e41122a894184c08290c16910bd0462) (.sum 17 14 0x88c90462342f0c16860a4184c6e2541120c85c1c260e0f1104878146404)))) (.step 30 (.step 47 (.sum 13 4 0x60651190a485e) (.step 38 (.sum 17 13 0x1c1e32020709888c83c0a2209190ba08913c4a0c260c16930bd0462) (.step 38 (.sum 17 15 0x7078c8081c260e0011190a81444123217180f208913c4a0c260c16930bd0462) (.sum 17 14 0x88c904624c2f0c16830993c4a82240c0f0c85c1c260e0f1104878146404)))) (.step 30 (.step 38 (.step 47 (.sum 13 4 0x60651190a485e) (.sum 17 13 0x1c1e32020709888c83c0a2209190ba08913c4a0c260c16930bd0462)) (.step 38 (.sum 17 15 0x7078c8081c2622320f0310804540a2209190b93079044846250613060b46c62) (.sum 17 15 0x11190d8c4305a0c262912a0890983c321707098383c441236060f028c8089c02))) (.sum 12 4 0xc0083c852c62))))) (.step 46 (.step 47 (.sum 15 9 0xc28480c90c2223245628b0417142f241c) (.sum 17 12 0x22324118870bc505c182d1912a0890642e0e131907088246404)) (.sum 17 13 0x4464802e0c16a08901446321707098c83844121e080f030a8146404)))) (.step 38 (.sum 17 14 0x48c88462402d4d158b098bc4a42244d0c0685c44282e0f09048d8150406) (.step 47 (.sum 15 9 0xc28480c90c0a05444648ac416942f241c) (.step 27 (.sum 14 3 0x203670e085a) (.step 38 (.step 30 (.step 46 (.sum 17 16 0x12322118940b8805a9a2b1613388948448b01e4d0c0685c44282e0f0904a080d0c02) (.step 42 (.sum 15 14 0xa32446220bc715a02a084c689480f0e181c2e183c5070a091c02) (.step 46 (.step 42 (.sum 16 14 0x1c1e34301c0024642412342e84487c4a184c60543456405c405e8462) (.step 39 (.sum 14 12 0x417105a915a054a13884cf11a43030a0c1e9018c00) (.sum 16 14 0x2464846234562054204e184c644a8448403c3430342e1c1e24122c02))) (.sum 15 14 0x60f1c3028c87008a091c2e40791121a25084c38ad017082f141c)))) (.step 30 (.sum 17 16 0x12322118900b534562c262f1290891603c9a180d0b888505c1e12093102a080c5c00) (.step 33 (.step 25 (.sum 14 6 0x303a0323031414810a460) (.step 30 (.step 39 (.sum 16 16 0xc28241e2406543024646402540a2412342e803c24468448204c484e5456105a) (.step 40 (.sum 17 15 0x1119148c430501c270613188950448301e190b8384c1c1e220915028c8084c02) (.step 18 (.step 46 (.sum 18 18 0x130a01c1e240d9240619039802407000446441048642e54109044897128184c0e138705cc11810462) (.step 31 (.sum 19 18 0x52321a4620e8ac301402c263044a50891000f8701e074301e85c190a1001205c1e3482421038c20308c02) (.sum 17 16 0x22322f18988c0384e0c263712a0890c042381f120f0c85c60240e0f0703848143402))) (.sum 20 18 0x1442805c1e50406074301602431c000a4641040a364120f42eb0042284487bc4a0584c2805007456b046028462)))) (.step 46 (.step 41 (.step 42 (.step 32 (.step 18 (.sum 17 16 0x60f0903900480c00223221048c85c204080214312810990052302f4118208c4241c) (.sum 18 15 0x1c1e18090dc0029190840a59048f42e241030042df128184ca0149405ec11828462)) (.step 39 (.sum 15 8 0x20b4a13a223204018509070a052406) (.step 18 (.sum 19 16 0x208c9011898230400521c09c061312e25300423085c600900e0f1241c3882419038420501c00) (.sum 19 15 0x41192023130460800a4381380c2625c4a60084610b8301201c1e2483871048a2050dc00)))) (.step 42 (.step 32 (.step 18 (.sum 17 16 0x60f0903900480c00223221048c85c204080214312810990052302f4118208c4241c) (.sum 18 15 0x1c1e18090dc0029190840a59048f42e241030042df128184ca0149405ec11828462)) (.step 39 (.sum 15 8 0x20b4a13a223204018509070a052406) (.sum 15 12 0x2850507860044084814e0f2020104c509de15102d3c62))) (.sum 12 4 0xc0083c854c62))) (.step 41 (.sum 12 2 0x85285c) (.sum 12 4 0xc0083c852c62))) (.step 42 (.step 46 (.step 22 (.sum 17 13 0x5464a2312017078ad40541a230f0c0f85c202c0a132d070a8244404) (.sum 19 18 0x923248462280b80d15a402a0084c0388c210e81a181342e10058110a8060f1441c0883439048120700c00)) (.sum 12 4 0xc0083c85cc10)) (.step 46 (.step 42 (.sum 14 13 0xc624171458915a8542131c4a20f243030a0c1e9019400) (.sum 12 4 0xc0083c854c62)) (.sum 12 4 0xc0083c85cc10)))))) (.step 39 (.sum 15 7 0x30a12030c22287101088270c10) (.step 22 (.sum 13 3 0x20d9059842) (.step 31 (.sum 12 3 0xc1883e842) (.step 41 (.sum 17 15 0x1119208c50052062308108507c243a2217080b02854441c0a0d09060182c4c0a) (.step 16 (.sum 19 17 0x144280b83ca00da5603160200e8601702052321040a1e85c280fbc0212844889894161303a2b28462) (.step 30 (.step 26 (.sum 18 16 0x211910c620c130fc4a81120803e3e0f040360c0d0c42e030a03c220d078a40a09018cc02) (.step 25 (.sum 18 18 0x210a01c1e810189c22400d0fc0e070004464f80c8540a190b9b41408109044883128184cf91810462) (.step 18 (.sum 17 18 0x28501c1e101b11018204080242232280c8b804140a32171c0f1a07d0448722506130c8c09462) (.sum 18 16 0x13078702004090c464380c91c023d029242e19061803c540f86042c1121544a121318462)))) (.step 42 (.step 26 (.sum 17 16 0x101b080d0405844640a150506898142c12221709060188d005482311107048740c16) (.sum 21 20 0x321400f0783080c0c034072070e00b007800604640e215071068b8814444122c2170c01083f8940384cc002a601188948383843a)) (.step 42 (.sum 14 10 0x30a1036308a40880f3042512984ea152462) (.sum 12 4 0xc0083c854c62)))))))))))) (.step 30 (.step 41 (.sum 16 13 0x1c1e343024642c0a2412342e1c4a184c80523456105e84623410) (.step 41 (.step 46 (.sum 12 2 0x85285c) (.step 46 (.step 42 (.sum 15 13 0x146488c46170e2b405410983118e181c2e183c5070a091410) (.step 42 (.sum 16 13 0x24648462405e285c34563054184c7c4a84483430342e1c1e2412) (.sum 16 13 0x24648462285c34564054184c84480c463430342e1c1e2412140c))) (.sum 15 13 0x146480b87158c29084c88903118e181c2e183c5070a091410))) (.sum 17 16 0x223241188e0b5445624291a13248950448441e510c0c85c3c28360f11049c80c8c02))) (.step 30 (.sum 17 15 0x919108c4805a9a2b1613178948448581e4d0c0685c44282e0f09048d8150406) (.step 41 (.sum 16 13 0x1c1e343024642c0a2412342e1c4a184c80523456105e84623410) (.step 30 (.sum 17 16 0x32323518840b4d4562c263312b0890b03c6a18250b828505c1e320923028880cb402) (.step 46 (.step 41 (.sum 12 2 0x85285c) (.sum 12 4 0xc0083c852c62)) (.step 46 (.step 42 (.sum 15 13 0x146488c46170e2b405410983118e181c2e183c5070a091410) (.step 42 (.sum 16 13 0x24648462405e285c34563054184c7c4a84483430342e1c1e2412) (.sum 12 4 0xc0083c854c62))) (.sum 12 4 0xc0083c85cc10)))))))))))))))
  ⟨⟨⟨⟨⟨a7,⟨d7,J⟩⟩,⟨E,⟨a8,d8⟩⟩⟩,⟨⟨d3,⟨V,w⟩⟩,⟨e0,⟨j,y⟩⟩⟩⟩,⟨⟨⟨p,⟨d0,r⟩⟩,⟨C,⟨F,G⟩⟩⟩,⟨⟨rowX63,⟨L,B⟩⟩,⟨⟨c2,a2⟩,⟨h,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨c4,⟨M,D⟩⟩,⟨c7,⟨score62,plusadv12⟩⟩⟩,⟨⟨plusaug0,⟨plusaug105,plusaug107⟩⟩,⟨⟨plusaug14,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug33,⟨plusaug86,plusaug92⟩⟩,⟨plusboost62,⟨plusboost63,pluscut3⟩⟩⟩,⟨⟨pluscut4,⟨pluscut8,plusparA⟩⟩,⟨⟨plusparK,plusred⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68eb_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases plusred with plusred|plusred
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
    (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 7 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))))) (.branch 14 (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 20))))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4)))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7))))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 0))) (.le (.num 0) (.sub (.var 0) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 1))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1)))))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 20)) (.num 4))))) (.branch 28 (.leaf (.le (.num 0) (.sub (.var 18) (.neg (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))))) (.branch 31 (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0))))) (.branch 32 (.leaf (.le (.num 0) (.neg (.var 14)))) (.branch 33 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.sub (.add (.add (.add (.sub (.add (.mulL 2 (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 3 (.var 13))) (.num 0)))))))))
    (.step 30 (.step 28 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 17 13 0x444282200c0e200601426320f07068c82844121e080f030a8146404) (.step 24 (.step 29 (.sum 12 2 0x83a830) (.step 29 (.sum 15 9 0x283c207450d921a44264840307120a2406) (.sum 17 13 0x5442a01d080e078688030a2140d09878407c1e0a0d2d050a8244404))) (.sum 13 4 0x41e20c284cc0c)))) (.sum 15 9 0x283c207090d2213242018389050a052406)) (.step 28 (.step 22 (.sum 17 13 0x44428220260f06070182c9e15410a0c83c1c1a0e0b1104878146404) (.step 22 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 17 12 0x222141100707830388018190a8c83c1c1a320a11048a8146404) (.step 24 (.step 29 (.sum 12 2 0x83a830) (.step 29 (.sum 17 12 0x2221411007078503a181c190aa0850641e0e0d1905088246404) (.sum 17 12 0x22210e0f2007430382818190aa0850641e0e0d1905088246404))) (.step 17 (.sum 17 15 0x1110a0880883c181c040c03059542a821414088c83c1c1a0e0b11048c8083c02) (.step 17 (.sum 17 15 0x1110a0880983c181c060b27855042830111907838341c16220915028c8081c00) (.step 17 (.sum 17 15 0x11108d88030380c16230aa08509822320f07068382c44121e0615028c8088402) (.sum 12 4 0xc40830822c00))))))) (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 17 12 0x222141100707830388018190a8c83c1c1a320a11048a8146404) (.step 24 (.sum 17 14 0x88850440341e0c0e07060182c6e15410a0c83c1c1a0e0b1104868206404) (.sum 17 14 0x88850440341e0c0e06060182c6e15410a0c83c1c1a0e0b1104878146404)))))) (.step 22 (.sum 17 14 0x48848440401c4d0d0b058bc2a42144d080683c441c2e0b09048d8150406) (.step 22 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.step 12 (.sum 19 17 0x1044280881410f8701e08038800600a0b1f6151841e08838a0060160b0e4144882429038820302c00) (.step 18 (.sum 18 14 0x2910a8440c10f9403ca00c0182cdf0a890243d078601807059641221028dc00) (.sum 18 14 0x2910a8440410fa8030020b01c261c090f41e080600c1651050e412410284c00))) (.step 24 (.step 29 (.sum 12 2 0x83a830) (.step 29 (.step 25 (.sum 12 2 0x832c28) (.step 25 (.step 12 (.sum 18 16 0x2910a8440410f8c03a1d0d28032020b01c261d080f41e200600c1651050e412090380c00) (.sum 19 15 0x4d10a62202043e02078780e8661a4c0320205833080e60f040180282c95050da0909400)) (.step 25 (.sum 17 16 0x122121101807480389a1a580c8b058bc2a42144d080683c441c2e0b0904a080c5c00) (.step 23 (.sum 14 12 0x40e903890d2032a0b882cf09a4203070c169018c00) (.step 17 (.sum 16 14 0x2442844034342032202e182c642a842840223420341e1c1624122c02) (.step 17 (.sum 16 14 0x24428440403a3434402e182c7c2a842860223420341e1c1624121c00) (.step 17 (.step 12 (.sum 18 16 0x291094440410f8c03a1d0d0582c490aa84285008874203d078801817058e41209038ec02) (.sum 18 15 0xa44251101043e400e87434160b0e42aa10a140221d080f41e080605c1639048ac02)) (.sum 12 4 0xc40832822c00)))))))) (.step 17 (.sum 15 14 0xa21103c807470d0416342a88508088e101c1e182c5050a091c02) (.step 17 (.sum 17 16 0x1221200e9007134346018160b178548428b0114d080683c441c2e0b0904a080c5c00) (.step 17 (.step 12 (.sum 18 16 0x29109043e500e87434300c0582c490aa84285008874203d078801817058e41209038ec02) (.sum 18 15 0xa442410f9403a1d0d10030160b0e42aa10a140221d080f41e080605c1639048ac02)) (.sum 12 4 0x83a822c10c00)))))) (.step 23 (.step 17 (.sum 14 12 0x40e243440c182e20b1426408a4203070c169018c02) (.step 17 (.sum 14 12 0x40e243420b882c30aa0229080c1c305940a9018c00) (.step 17 (.sum 16 16 0x244210385434482e202c8428242680225420341e0c1c24162412540a24066402) (.sum 12 4 0xc40830822c00)))) (.step 12 (.step 18 (.sum 16 15 0x24428440843e1030302e082c8c2a84281024341e40180c164412140e0c00) (.step 29 (.sum 20 17 0xa44228440b043e1c03a280380582c7bc2a28428070240f41e1441c5801805c16364121640e5040605c00) (.step 29 (.sum 18 15 0xa442a1101043e300e94030160b03c2aa10a070243d078801817058e412090385c00) (.sum 17 15 0x11109887d003a24180e0b83058ac2a821419078c0301c163a090703848141c00)))) (.step 18 (.sum 18 14 0x2910a8440c10f9402e060b37c2aa10a090243d078601807059641221028dc00) (.step 17 (.sum 17 15 0x1910b0880403850181a0b1c8558428881240089283c241c360b19049080c9c02) (.step 17 (.sum 17 15 0x9109088080382c16030a908513024b0110d07888385c16120931028b810ac06) (.step 17 (.sum 18 14 0x291094440410f8582c390aa84281c09140223d078201817058e41241028ac02) (.sum 12 4 0xc40830822c00)))))))))) (.step 12 (.step 23 (.sum 15 13 0x443e607110d1817102c8840707100c1416282470406076406) (.sum 18 16 0x2110a0440710f81038340b8302c910aa0428310780c1c3806034163d0482c100f0382406)) (.step 23 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 16 13 0x24428440103c34348030182c1c2a3420341e1c16241234102c0a) (.step 24 (.sum 14 11 0x103890d083060b882c709a4203070c165042406) (.sum 14 11 0x103890d103060b882c709a4203070c16302a406)))) (.sum 17 14 0x88850440621f1a0b830590c2a82141907830301c163a090704078143400)))))))
    ⟨⟨⟨⟨⟨a7,d7⟩,⟨J,E⟩⟩,⟨⟨a8,d8⟩,⟨d3,V⟩⟩⟩,⟨⟨⟨w,e0⟩,⟨r,C⟩⟩,⟨⟨rowX63,L⟩,⟨B,⟨h,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨plusadv12,plusaug105⟩,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug33⟩,⟨plusaug86,plusboost62⟩⟩⟩,⟨⟨⟨plusboost63,pluscut3⟩,⟨pluscut4,pluscut8⟩⟩,⟨⟨plusparA,plusparK⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68eb_part1 a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree68eb_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases pluscut4 with pluscut4|pluscut4
 ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
  ·linarith only[plusaug29,plusboost62]
  ·linarith only[J,L,bad62,d3,d8,e0,h,plusaug26,plusboost62,pluscut4,plusyz,r,w]
  ·linarith only[J,L,bad62,d3,e0,h,plusaug26,plusaug29,plusboost62,pluscut4,plusyz,r,w]
  ·linarith only[J,L,bad62,d3,d8,e0,h,plusaug26,plusaug29,plusboost62,pluscut4,plusyz,r]
 ·exact tree68eb_part2 a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree68eb_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
    (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 8 (.leaf (.le (.num 0) (.var 16))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 9))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))))) (.branch 31 (.branch 26 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13)))))) (.branch 24 (.leaf (.le (.num 0) (.sub (.num 2) (.var 20)))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18))) (.le (.num 0) (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 14))) (.var 18))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.mulL 3 (.var 9))) (.mulL 3 (.var 14))) (.var 18))) (.le (.num 0) (.add (.sub (.mulL 3 (.var 9)) (.mulL 3 (.var 14))) (.var 18)))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)))))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))))))) (.branch 36 (.branch 33 (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 14) (.var 9))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 14) (.var 9)) (.num 2))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 34 (.leaf (.le (.num 0) (.neg (.var 8)))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 0))) (.le (.num 0) (.sub (.var 0) (.num 2)))))))) (.branch 39 (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.num 0))) (.le (.num 0) (.sub (.var 18) (.num 2))))) (.branch 38 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 20)) (.num 4)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.branch 41 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.sub (.add (.add (.add (.sub (.add (.mulL 2 (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 3 (.var 13))) (.num 0)))))))))
    (.step 38 (.sum 17 13 0x445282280c13208841440321607090c83844141e090f038a8186406) (.step 34 (.sum 17 14 0x48a4845040264d128b08884429a170d0b0884c5c1e120a1b0320810bc00) (.step 34 (.step 28 (.step 35 (.sum 16 16 0x24528450604cf44a704628448442a038f42e342c34262c1e841c2414c4087c04) (.sum 15 14 0xa294450389441184224442407070b8e160c1e28385050e023400)) (.step 29 (.step 28 (.sum 17 16 0x1229211410099344a2c222110ac071342e1a1611098b83c241462061702958100c00) (.step 35 (.sum 16 16 0x24528450604cf44a704628448442a03af42e342c34262c1e841c2414c4087c04) (.sum 15 14 0xa294450389441184224442407470b8e160c1e28385050e023400))) (.step 28 (.sum 17 16 0x1229211410099344a2c222110ac071342e1a1611098b83c241462061702958100c00) (.step 29 (.sum 17 16 0x1229211410099344a2c222110ac075342e1a1611098b83c241462061902948100c04) (.step 21 (.step 35 (.step 29 (.step 30 (.sum 16 14 0x2452845008468442303c603a342c302a1c2424146412740c64066402) (.sum 15 8 0x2098a11a220203c184c9070a062408)) (.sum 16 16 0x24528450604cf44a704628448442a03af42e342c34262c1e841c2414c4087c04)) (.step 30 (.sum 16 12 0x2452845058468442303c342c302a1c242414140c6406c400) (.sum 16 12 0x2452845008468442103c342c102a0c24441c2414340c2406))) (.step 28 (.sum 19 18 0x92293445006894161124221140381086c0d0b89a160802a0885017078220d0e4140482051030760212400) (.step 29 (.step 36 (.step 30 (.sum 16 14 0x2452845030488442303c583a342c1c2424145c126c0c140a74064c02) (.sum 17 12 0x2a2951140409144421a200e0f0f85814245a0e1505108184406)) (.step 35 (.sum 22 20 0x20114a004500d9128db0483ce1180c044801108c04360d90b8c002a1810a06dc260310780641c181068204140c10405b40c6d90200c402) (.step 25 (.sum 14 3 0x84870d2032) (.step 24 (.sum 17 16 0x22294114208840c40121b080c84060442c1015050a08838141a120c0305858284c0c) (.step 31 (.step 17 (.step 39 (.sum 18 17 0x9452d1143404e0f12880480e11a4442400e03c2e370b0442668089141c590509c121b041040a) (.sum 18 18 0x2514b4450d01383c4a2012038469110b403e400e03c2e370b0442668089141c590509c121b041040a)) (.step 39 (.sum 15 9 0xc50809c412041c0c2610445050e050c08) (.sum 15 10 0x628404e209100f841c0c2610445050e050c08))) (.sum 19 18 0xc22963c50c0884300f81c1c0e43606060590b07015074280384c590703a0d11414078205d0301e0502c08)))))) (.sum 17 14 0x68a5445010262312988841440401d200e1185c4c2c0a133507068284408)))))))) (.sum 17 16 0x3229611404098d44a2c2261109a85c942c0a1317078c828b41246060702858101c04))))
    ⟨⟨⟨⟨⟨N,a7⟩,⟨d7,⟨J,E⟩⟩⟩,⟨⟨a8,d8⟩,⟨d3,⟨V,w⟩⟩⟩⟩,⟨⟨⟨e0,y⟩,⟨p,⟨d0,r⟩⟩⟩,⟨⟨C,⟨G,rowX63⟩⟩,⟨L,⟨B,c2⟩⟩⟩⟩⟩,⟨⟨⟨⟨a2,h⟩,⟨Q,⟨M,D⟩⟩⟩,⟨⟨c7,score62⟩,⟨plusadv12,⟨plusadv14,plusaug105⟩⟩⟩⟩,⟨⟨⟨plusaug107,plusaug26⟩,⟨plusaug30,⟨plusaug33,plusaug86⟩⟩⟩,⟨⟨plusaug92,⟨pluscut3,pluscut8⟩⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68eb_part3 a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree68eb_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases c7 with c7|c7
 ·exact tree68eb_part0 N a7 d7 J E a8 d8 d3 w e0 j y p d0 r C F L B c2 a2 h Q c4 c7 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusyz bad62
 ·exact tree68eb_part4 N a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 140000000 in
private theorem tree68eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (0)-(R-1*T+rA)∨0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z):
 0≤2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v:=by
 by_contra! bad62
 rcases pluscut3 with pluscut3|pluscut3
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
    (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.branch 11 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 22)))) (.branch 14 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 1))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1)))))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.num 0) (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 22))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0))))) (.branch 24 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.sub (.add (.add (.add (.sub (.add (.mulL 2 (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 3 (.var 13))) (.num 0))))))))
    (.step 15 (.sum 16 11 0x1c12140024302c0a1408240e801e3426842e3418440c) (.step 18 (.sum 12 2 0xc1c824) (.step 17 (.sum 12 2 0xc1c822) (.step 18 (.sum 16 11 0x2430842e34268024101e34181c12240e440c2c0a1408) (.step 17 (.sum 16 11 0x1c1224302c0a1408240e101e80223426842e3418440c) (.step 20 (.sum 16 13 0x2430842e30283426841c34181c14240e5c0c5c0a140864041400) (.step 22 (.step 17 (.step 21 (.sum 12 2 0x82282a) (.step 21 (.step 16 (.sum 14 9 0x82c20a9028208101e3058c109018c02) (.step 18 (.step 16 (.sum 14 10 0x40b102860910222080c163040c0c9019402) (.sum 14 10 0x40b082a40a08242080c163040c0c9018c02)) (.sum 13 4 0x4162092834c0a))) (.sum 16 11 0x1c1224302c0a240e841c101e10223426802a3418440c))) (.sum 13 4 0x605506904482c)) (.step 18 (.sum 16 11 0x2430842e402c34261824901e841c34181c12240e1408) (.sum 16 11 0x2430842e282c34261824601e841c34181c12240e1408)))))))))
    ⟨⟨⟨⟨N,⟨a7,J⟩⟩,⟨E,⟨d8,d3⟩⟩⟩,⟨⟨w,⟨e0,d4⟩⟩,⟨G,⟨L,B⟩⟩⟩⟩,⟨⟨⟨t,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusaug33,plusboost62⟩⟩⟩,⟨⟨plusboost63,⟨pluscut3,pluscut8⟩⟩,⟨⟨plusparA,plusparK⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68eb_part5 N a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤2*k+2*a-2*d+1*o+4*(a%2)+6*i-4*b+3*v:=by
 have score62:=row62g r pr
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
 refine tree68eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - red;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionEb68
