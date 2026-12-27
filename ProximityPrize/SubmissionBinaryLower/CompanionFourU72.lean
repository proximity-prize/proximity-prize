import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part0 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (g6:0≤ -g)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf xr)))) (.branch 21 (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))) (.branch 22 (.leaf rA) (.branch 23 (.leaf restU) (.leaf restZ))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 8)))) (.branch 3 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 7 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))) (.branch 11 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14)))) (.branch 19 (.leaf (.le (.num 0) (.neg (.var 14)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 16))))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14))))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))))) (.branch 30 (.branch 29 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18)))))) (.branch 31 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19))))))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20))))) (.branch 35 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))))) (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 4) (.var 10)) (.var 12)) (.var 13))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 9 (.var 0)) (.var 1)) (.mulL 10 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.var 5)) (.mulL 3 (.var 6))) (.mulL 31 (.var 7))) (.mulL 3 (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 12 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 6))) (.mulL 30 (.var 7))) (.mulL 2 (.var 11)))))))) (.branch 44 (.branch 42 (.branch 41 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 8 (.var 0)) (.var 1)) (.mulL 4 (.var 2))) (.mulL 4 (.var 3))) (.mulL 4 (.var 4))) (.mulL 3 (.var 5))) (.mulL 2 (.var 6))) (.mulL 26 (.var 7))) (.mulL 8 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 4) (.var 21))))) (.branch 43 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 4)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 8)) (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.var 21)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.var 4))) (.le (.num 0) (.add (.neg (.num 3)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.var 17))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17)))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.var 3)) (.var 4)) (.var 6)) (.mulL 8 (.var 7))) (.var 13)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.num 0))) (.le (.num 0) (.sub (.var 18) (.num 8))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.num 0))) (.le (.num 0) (.sub (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 8)))))) (.branch 55 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))))) (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.le (.num 0) (.sub (.num 4) (.var 23))))) (.branch 59 (.leaf (.le (.num 0) (.var 22))) (.leaf (.alt (.le (.num 0) (.var 18)) (.le (.num 0) (.sub (.neg (.var 18)) (.num 8))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.var 17) (.num 8))))) (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 21) (.var 23)) (.var 22))) (.num 0))))) (.branch 63 (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 21))))) (.num 0)))) (.branch 64 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 4))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 1 (.var 6))) (.mulL 19 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 11))) (.mulL 3 (.var 13))) (.num 0))))))))))
  (.step 43 (.sum 14 5 0x20563062424305941e) (.step 52 (.step 56 (.step 63 (.step 45 (.sum 18 17 0xdc1a3112a4452350806480610f80c4e0504a405a2d020dc16301c1807e6d07864642d0030422) (.step 59 (.step 44 (.sum 17 17 0x643a6e135c15b08a89480c02c11138881c7c4872090d0914810c06890381907868c89428) (.step 26 (.sum 18 17 0x6c3c580d0c45411200405805138141c050386c4819049005ac10906408201c0d0763d0a01400) (.step 60 (.step 49 (.sum 15 10 0x61c20584814503aa09205a50c511b0c3c2428) (.step 21 (.step 46 (.sum 19 18 0x3e1b14c3c17054191501240340580189d9c170220720448740b5a50910a040f062080e0a41d9c60f1b410) (.step 48 (.step 35 (.sum 17 19 0x110e988941c38201518180c8a44480221f0513a80b868461c31061a100e0407e52142100208441410) (.sum 17 19 0x110e988941c38201518180c8a44480221f0513a80b868461c31201a100e0407e52142100208441410)) (.sum 18 17 0x2c3a29128b02a68181a45431200344e650388c4849048c4244902050684d1b180707907ad428))) (.step 46 (.step 51 (.sum 14 11 0xc3c20aa0588171448816a424501906641d941e) (.step 51 (.sum 14 12 0x30f082a816205c5039448816a424419946c41d941e) (.step 51 (.step 25 (.sum 14 19 0xc2630f182a7150c80816105cb12385ad0934065022832c19907041da41ef002c10) (.step 25 (.sum 13 5 0xc2682c312206547c) (.sum 19 19 0x350f0381a0c82a128a80d200c02c2e05c0c81c67121082d634240880c190204819120660c0e0681d8920f0f410))) (.step 24 (.sum 16 17 0x1c1a34041c36343c08306058e05c3448605ae4246408306230666076741e34003410) (.sum 18 18 0x3f0106c36150983c3c05130f8314c163105c27121305ae5091740834188f8661c1d96c1e3f0007c10))))) (.step 48 (.step 25 (.sum 14 12 0x7150c804171c0e304985a502183241c141ed0a0c00) (.step 25 (.sum 13 5 0xc2682c312206547c) (.sum 15 15 0x7128c301c52190070fa02e0c1c18245020c19107030fcd0a06004c22))) (.sum 18 18 0x19010f426311283034060a9206049150a48015138e40e431214412d9090a408211b1407039078f428))))) (.sum 19 19 0xf0e862250d8341c8706d03022401740a0289c45070220705c480c825c1090261607068100e0701e00a1415400)))) (.sum 17 16 0x321d3709b089570564a4011138881c7c4872090d09148112070603b1907868c89428))) (.sum 19 18 0x1221d04c1a4884cc112982202805624900271382a071f4123084845020260b48068480e0c01f8620f06464)) (.step 45 (.step 25 (.sum 15 17 0x1c3ac8347099a25605668a4520060c141260b490230196c1660d091bb8381422) (.step 25 (.sum 17 19 0xf0e888345c261a2a11080290024480a092c1684810e032220b1c1a048dc1070723e1d07848511422) (.sum 17 18 0x7874441a1e130d12968a444200a400504960b42408501911058e0d0246e08381d07848511422))) (.step 47 (.sum 17 18 0x78744c26321c04158289824540a400b0bb2814c05e12240b06040b474243834091b828c95414) (.step 44 (.sum 16 16 0x1c3634266454448060580c4e240e305e344854126424d408846ed070841e6464) (.step 35 (.step 59 (.step 21 (.sum 19 18 0xa21d16c38560544915032400a058a281407138a20717448128247016832122d046188dd001c0283b0f41e) (.step 26 (.sum 20 18 0x1343c4203400c381e4540e4800c05801c4e13448054122a05a8e42401046174081c46e17070270760c46422428) (.step 49 (.sum 20 20 0x2c3a224040f426110341e4380882a0a4802a0586440a1341c1540e15448644122a05a9c4243c062050681446e210701e464) (.step 25 (.sum 18 18 0x39098143c0f0e0645409201205829028f4486016a04243e1188862880c8446ec01c1187619078f410) (.step 25 (.sum 13 5 0xc2682c312206547c) (.step 48 (.sum 18 20 0x19010143619128143c0c0d0182a18180645209200585e0b12164242811884081a1886032111ba0070301d81428) (.sum 22 20 0x330e83840432b0986644a0700d00f4380380a899060265150554800dd1385e40e331120c341290d0901e0460fd1b0aa46e0141d85941e))))))) (.step 48 (.sum 19 18 0xae1d15c2662894070e2c02b1f0603e8a47520026270304656810e91b9d038280761e83c9919092142b422) (.sum 18 18 0xf0e96c2639128d06035150948019138840e511201c185504a7424030b064082d1b1246e1c1d8f41e))) (.step 59 (.step 21 (.sum 19 18 0xa21d16c38560544915032400a058a281407138a20717448128247016832122d046500d0311ba00380f41e) (.step 26 (.sum 20 18 0x1343c4203400c381e4540e4800c05801c4e13448054122a05a8e42401046174081c46e17070260760c46422428) (.step 49 (.sum 20 20 0x2c3a224040f426110341e4380882a0a4802a0586440a1341c1540e15448644122a05a9c4243c062050681446e210701e464) (.step 25 (.sum 18 18 0x25098143c050e064540920080580a178a448381696424341188862600c8446e981c0207619078a410) (.step 25 (.sum 13 5 0xc2682c312206547c) (.step 48 (.sum 18 20 0x19010143619128143c0c0d0182a18180645209200585e0b12164242811884081a1886032111ba0070081d81428) (.sum 20 19 0x164041e4261844a0b034054380582a2406024454144800a44e1c40e23c4828412944240a0460646c2846e1241e19428))))))) (.sum 21 18 0xc6874ae4267822509d0e0a09005e40a18a27059038f089043c18592094e10902d8584e046502370d81c18c0ec8e41e))))))) (.step 26 (.step 25 (.sum 17 17 0xb41a32250b0f0c068248016170b120482504242204180c9182c506822370d07828508400) (.step 25 (.sum 16 18 0x541a2c3c6034645424802c2e2c482412a424440860322c165068446e647c341e74282400) (.sum 16 17 0x541a644a2c3c603424802c2e2c482412a424440860322c165068446e341e74282400))) (.step 60 (.step 56 (.step 45 (.step 25 (.sum 16 18 0xc41a644a143c445224803c2e140e14482412405a4424440860328c1620684070641e7400) (.step 25 (.sum 17 20 0x820d05010c84c243c041a3115089007c2e42241104980b48408c0192505880d08070c23e2d07908505400) (.sum 17 19 0x410682808c44a121e020d188a444803e17091208824c05a4204300c9282c406840382d07908505400))) (.step 44 (.sum 18 18 0x4b068443cc11512480410bb00580f139140e11121341241091d4080b0588068901c2c41e191928428) (.step 49 (.sum 15 10 0x61c20584814503aa09205a50c511b0c3c2428) (.step 25 (.sum 15 17 0xc261878d150a402058881c5120a09505a68489022019106840e0d07b2141400) (.step 25 (.sum 13 5 0xc2682c312206547c) (.sum 18 18 0x1b0d8e44a0d0f044541920034481016a6408221892032181a0c070121e1241e890a0c40019088b410)))))) (.step 46 (.sum 18 18 0x19068940419128343c120d0448028170140e0d123042421020ac16181a0846e401c0541e191902410) (.step 45 (.sum 16 16 0x341a3404344a183434522480105c305ac42444084c16446e8070141e34641414) (.step 44 (.sum 17 19 0x506888080c3c101a19150890060580a0703122484884081a0b041a108dcb0702a0f19190a8502410) (.step 49 (.sum 15 10 0x61c20584814503aa09205a50c511b0c3c2428) (.step 25 (.sum 15 17 0xc261878d150a402058881c5120a09505a68489022019106848dc41c1a0f6428) (.step 25 (.sum 13 5 0xc2682c312206547c) (.sum 16 17 0x2c36644a143c24801448e408486260322068446e80700878641e4414a42824223410)))))))) (.sum 19 19 0x611280e1e0a0341687051030424008c2e1881409138420702c481882561090061603068208dc581e09a1408400)))))
  ⟨⟨⟨⟨⟨⟨w,m2⟩,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨t,p9⟩⟩,⟨⟨f3,C⟩,⟨d6,r⟩⟩⟩⟩,⟨⟨⟨⟨b6,x⟩,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨h6,c1⟩⟩⟩,⟨⟨⟨a9,n⟩,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨N,k6⟩,⟨e4,h7⟩⟩,⟨⟨e8,L⟩,⟨a5,d3⟩⟩⟩,⟨⟨⟨h,b0⟩,⟨b4,a4⟩⟩,⟨⟨c5,g0⟩,⟨d5,e7⟩⟩⟩⟩,⟨⟨⟨⟨a7,j0⟩,⟨score62,plusadv12⟩⟩,⟨⟨plusaug125,plusaug199⟩,⟨plusaug26,plusaug29⟩⟩⟩,⟨⟨⟨plusaug30,plushirestZ⟩,⟨pluslorestU,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,⟨plusuu0,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part1 {k l s a d o z i b yy R H T v g m xr zz rA restZ:ℤ}
 (w:0≤ i)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestZ:0≤ restZ)
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 17 (.branch 16 (.leaf m) (.leaf xr)) (.branch 18 (.leaf zz) (.branch 19 (.leaf rA) (.leaf restZ))))))
  (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 11)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))) (.branch 7 (.leaf (.le (.num 0) (.var 15))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 15)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 15)))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.branch 13 (.leaf (.le (.num 0) (.neg (.var 9)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 15))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 15)))) (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 15)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 15))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 15)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14))))))))))) (.branch 28 (.branch 23 (.branch 21 (.branch 20 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 16))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 16)))))) (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 17)))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 4) (.var 10)) (.var 12)) (.var 13))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.branch 27 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 18)))) (.leaf (.le (.num 0) (.sub (.neg (.num 1)) (.var 4)))))))) (.branch 33 (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 12)) (.var 18))) (.le (.num 0) (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.var 16))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 16)))))) (.branch 31 (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 17) (.var 19)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 19)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 0))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.le (.num 0) (.sub (.num 4) (.var 19))))) (.branch 36 (.leaf (.le (.num 0) (.var 19))) (.branch 37 (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 18))))) (.num 0)))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 1 (.var 6))) (.mulL 19 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 11))) (.mulL 3 (.var 13))) (.num 0)))))))))
  (.step 28 (.sum 14 7 0x243680e0c0e9060c0c9121412) (.step 18 (.sum 15 12 0x6070d0d060a144a780c502920130244884f04b20e0c00) (.step 15 (.sum 19 16 0x2d03c8d0d8781c3c43428894cd018b6171740a5a830a10081a192844044884b512226094b41c) (.step 18 (.sum 15 17 0x1410183480e1a1a144a2840501861734162814900a012143c48845121a09541c) (.step 17 (.sum 15 17 0x181e486c80e081134342894d018e17140a28309009812244048845122209641c) (.step 29 (.step 31 (.sum 14 13 0xc1030a08223052404d05a40a40e942a30f103e5110c12) (.sum 15 10 0x321b0c20280c90b06076418407c51012233412)) (.sum 18 16 0xd09864300607ae4360c08cb414091284406070b90402180e860241110a841225070a408)))))))
  ⟨⟨⟨⟨⟨w,j⟩,⟨c6,e0⟩⟩,⟨⟨y,f7⟩,⟨p9,⟨f3,C⟩⟩⟩⟩,⟨⟨⟨r,b6⟩,⟨f,⟨g6,J⟩⟩⟩,⟨⟨u,a1⟩,⟨c1,⟨a9,n⟩⟩⟩⟩⟩,⟨⟨⟨⟨I,a0⟩,⟨k6,e4⟩⟩,⟨⟨e8,L⟩,⟨p7,⟨b4,a4⟩⟩⟩⟩,⟨⟨⟨a7,j0⟩,⟨plusaug14,⟨plusaug198,plusaug26⟩⟩⟩,⟨⟨plusaug29,plushirestZ⟩,⟨pluslorestZ,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part2 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf xr) (.branch 19 (.leaf yr) (.leaf zz))) (.branch 21 (.leaf rA) (.branch 22 (.leaf restU) (.leaf restZ))))))
  (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))) (.branch 10 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 9)))) (.branch 18 (.leaf (.le (.num 0) (.neg (.var 9)))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 21 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 16))))))) (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14))))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))))) (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18)))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 19))))))))) (.branch 47 (.branch 39 (.branch 35 (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 19)))) (.leaf (.le (.num 0) (.sub (.var 17) (.var 18))))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 14))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 4) (.var 10)) (.var 12)) (.var 13)))))) (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 17 (.var 0)) (.mulL 22 (.var 2))) (.mulL 5 (.var 3))) (.mulL 6 (.var 4))) (.mulL 5 (.var 6))) (.mulL 58 (.var 7))) (.mulL 8 (.var 8))) (.var 9)) (.mulL 2 (.var 10))) (.mulL 5 (.var 11)))))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 12 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 6))) (.mulL 30 (.var 7))) (.mulL 2 (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 8 (.var 0)) (.var 1)) (.mulL 4 (.var 2))) (.mulL 4 (.var 3))) (.mulL 4 (.var 4))) (.mulL 3 (.var 5))) (.mulL 2 (.var 6))) (.mulL 26 (.var 7))) (.mulL 8 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13)))))))) (.branch 43 (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.sub (.num 4) (.var 20)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 20))))) (.branch 42 (.leaf (.le (.num 0) (.var 4))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 4)) (.var 20))))))) (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.var 4))) (.le (.num 0) (.add (.neg (.num 3)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.var 17)))))) (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 12)) (.var 20))) (.le (.num 0) (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))))))))) (.branch 55 (.branch 51 (.branch 49 (.branch 48 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.var 3)) (.var 4)) (.var 6)) (.mulL 8 (.var 7))) (.var 13)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7))))))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.num 0))) (.le (.num 0) (.sub (.var 18) (.num 8))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 0))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.num 0))) (.le (.num 0) (.sub (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 54 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))))) (.branch 59 (.branch 57 (.branch 56 (.leaf (.le (.num 0) (.sub (.num 4) (.var 22)))) (.leaf (.le (.num 0) (.var 21)))) (.branch 58 (.leaf (.le (.num 0) (.var 22))) (.leaf (.alt (.le (.num 0) (.var 18)) (.le (.num 0) (.sub (.neg (.var 18)) (.num 8))))))) (.branch 61 (.branch 60 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.var 17) (.num 8))))) (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 20) (.var 22)) (.var 21))) (.num 0))))) (.branch 62 (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 20))))) (.num 0)))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 1 (.var 6))) (.mulL 19 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 11))) (.mulL 3 (.var 13))) (.num 0)))))))))
  (.step 54 (.step 50 (.step 24 (.sum 17 21 0x24381e1211110486d34521a28111f0481c1c424a1011100887890302032201b088dc347a2a2f1d099e8001410) (.step 24 (.sum 16 16 0xa4524c500c1c1c7c0c0edc201c1234084c3c48304864306c4c6e4c7a94261400) (.sum 16 15 0x4c44a4520c1c1c7c0c0edc201c1234084c3c48304864306c4c6e94261400))) (.step 25 (.step 24 (.sum 17 22 0x48703c243019090d968a47450223e0d038887c2c421a09450882898444048181019088e044781a3d0d178a84cb400) (.step 24 (.sum 18 20 0x30e02c1611090d032030da14525d140947c0b0b0140e17108d41209130144041021b030081b1747a8d0984400) (.sum 19 19 0xb059b81908452428a02d1f0161603c0e4287c031206e0963c2227810580c108321206c428e0851e1ba1305400))) (.step 44 (.step 42 (.sum 19 16 0x3b82c3b0d8d229424502c8f8770b2102a1d40a3a0b00d1201a112b468280d8b106a121315410) (.step 23 (.step 45 (.sum 19 20 0x26808190904c1918436980b4111f01e1620054b08144d061802c10442f0844191301215284020e8d1b11ea320a0a410) (.step 24 (.sum 18 22 0x30e084240d0d9c05a49140647c60151a40e1d0f850581f109c4220510220301c190c06c1d1c074781d1e9241a990984410) (.step 24 (.sum 13 5 0xc2482a310a06147a) (.sum 18 19 0xd4442d0d8b05a120b8b450251f0dc2c690296058071083422071315030711a0606c610690414d50990410)))) (.sum 16 17 0x2c162c0418322c36402e0c0c40549c0a3418443e5058c42240644470447884142410))) (.step 42 (.step 49 (.sum 18 17 0x7c38070d0f4248114a4450311f2405417128740e0c1607c427504934083c189806c250695426) (.step 24 (.sum 16 20 0x2c16143a14366450247c2c2c2054540e08581442341244222c4060304862406c447a641a84264400) (.step 24 (.sum 16 22 0x74160c3a1c369450347c742c9054140e243e18580c42342064124c40903058622064606c2472941a84265400) (.sum 18 19 0x7c16090100c34110e8103261140847c230b1805431038105811108a41249021803020189006c5906a8426)))) (.step 20 (.step 46 (.sum 23 21 0xea43804e80800d09009c191e04365320504e11406923e24c054bb88146fd0392f2215e841298484427d130036151d44403d80b8d51009c223d11141a) (.sum 22 22 0x2a90e0a14441190d9160282e11409e47c0491285740e2e10f8acc42aa508840c4c551100c805c321008b80642e11c0b84784d5068e54002cd0784d410)) (.step 46 (.step 49 (.sum 19 20 0x29870470107a120b0322d86c160a0260624054b58140b128da0c0d40e4887d7d04b62112d05c520c490191223824478) (.step 45 (.sum 26 21 0x2da44403cd0e84400320c770d8220028942816888040c0a2914026447c0e6906026b40e05421603f744200a912079f412a6190880e444c1e2f1003a840225c618a79447a) (.step 23 (.step 24 (.sum 17 22 0x38706c24121b5416988a0447c802a51038e87c54423209550886880105cc8181c19100d874703a3c3106ae84c7400) (.step 24 (.sum 13 5 0xc2482a310a06147a) (.sum 18 18 0x3511058282c168482e2d140947c0b0b1040e1d108c4120d0881c4c490215030291a0646a6106aa426))) (.sum 20 19 0xc7c161740403434a544452c3a0b8329d452d302e3747c34c0e0605852c4207c4868c1207c2254c08a50623206c2941a)))) (.step 43 (.step 48 (.sum 15 14 0x414205440ac50f86214422280c4180832147028f051e8a0d241e) (.step 48 (.sum 20 23 0x11c3805436260281e4500c47c1e0540244a0a40e2b43e17c42984220344c234401905c4c0602b0642b4702b4781147a1a41a0e4007c41e1c410) (.step 48 (.step 24 (.sum 19 22 0x3e1c0cc240486c29140223e0e0542687c1910a02110144c1e8802c171081813064268e04d1e02a3d0a41a0684ca5000da0f10410) (.step 24 (.sum 13 5 0xc2482a310a06147a) (.step 23 (.sum 21 23 0x350d0230642102802417061140108f86e0547502b1d10f8428856e4222220406817030060230603a0320401b0e88e0744780923d1a9068208004f410) (.sum 17 21 0x283224140a0b898a01c7c302a34159587c4c42fe11110186810483048302a19060d8ac70563c1906868007c10)))) (.step 23 (.sum 19 23 0x250e0da0204c240686c2c0b832060347c420a91015862072143e2a825b1088262612440180b879009083021064428e0851e1120d0741e) (.sum 14 17 0x14167010c3420bd054c15943ed08a4084171860419147051e1c1a7000c10))))) (.step 49 (.step 45 (.sum 23 21 0x9343806c808b111100d81902243601b0503801687022716847c0388952b01581a6213064122e88442e913025a2021040800e0b8c010086d83117b426) (.step 59 (.sum 18 15 0x4c3449110c05a31140a47c0b128a05641038f41285020b468501b090765106aa426) (.step 51 (.step 24 (.sum 15 17 0xc38284830d982d345028f90159a070c4210b940c0831206c30ec506aa134400) (.step 24 (.sum 13 5 0xc2482a310a06147a) (.sum 15 14 0xe220c7c80ac30626100c12281070f0c18186620d871b9a130c00))) (.sum 19 22 0x5a1c0e4040f84849110381903828368a03d1f02a251a40e3687c6504a8a11144082c0c46c1983a341e06c368e06d1e0aa0d2d426)))) (.step 24 (.sum 17 19 0x50e0a84814363228091f100ac18582221190892880585c80181c18880d8647a120d1109b48006410) (.step 24 (.sum 13 5 0xc2482a310a06147a) (.sum 18 18 0x9010943461110443a040c80828211f040581310b440838171803020189006c5906a742689000c410))))))))))) (.step 50 (.step 45 (.sum 19 21 0xc3801848a1110061b60452480b40d140ba3e01c4aa2840051014a042843c500c8b91a970362846e4e8f415068d22f2e426) (.step 20 (.sum 19 17 0x16c382d86cb40a02a291e05a3c8a0291f2320519c0e2d8842f0496a2001c46228d4c81b0ba0d0f426) (.step 24 (.sum 14 12 0x514985a7140c7c7038c12502183051a886c506b426) (.step 24 (.sum 15 17 0x14161848914902d345028f850b0a070c4268405049204403048d451e920d5426) (.step 23 (.sum 18 18 0x3511058282c168482e2d140947c0b0b1040e1d108c4120d0881c4c490215030291a0646a6106aa426) (.step 46 (.sum 14 12 0x3058c36514882e307240ad082412417143c419146e) (.sum 17 18 0x28689444041449148205e347c0621550814810205c3a1e240c0e0c8646a30361d1ba284c1410))))))) (.step 25 (.step 45 (.sum 18 19 0x24242c0c814522c1687450191f0743e0f10814128d0881c4c3102070642c1b074701d1e0b47a15068845e) (.step 23 (.step 24 (.sum 14 12 0x514985a7140c7c7038c12502183051a886c506b426) (.step 24 (.sum 15 17 0x14161848914902d345028f850b0a070c4268405049204403048d451e920d5426) (.sum 18 21 0x2203210168182e61140847c070b0740e510f824422104bc422050a90408600c14064411a8106c511c144781d06b0426))) (.sum 19 19 0x1505806121e0320c8a4140b8aa280747c0481c550f806210144818825010884a04150640c8d4551c0aa3c14426))) (.step 42 (.step 44 (.sum 19 16 0x3b82c3b0d8d229424502c8f8770b2102a1d40a3a0b00d1201a112b468288d4b106a121315410) (.sum 18 15 0x7c343514a14502d1f210542b038f058071230c120708acc08291a9706c5906a1426)) (.step 20 (.sum 20 22 0x364383643668028314501247c17054be40a3240e1043e34c4202448214126f42202c4c6c440100648f06c10470104783847a2b41a4b41e) (.step 46 (.step 49 (.sum 19 20 0x29870470107a120b0322d86c160a0260624054b58140b128da0c0d40e4887d7d04b62112d05c520c490191223824478) (.step 45 (.sum 19 21 0x1a4040e8880b0e868190a4360d051bc16842280a47c28814190604a070bc420a825f1088162614440320c4d01b3ba3d0a45e) (.step 23 (.step 24 (.sum 14 12 0x514985a7140c7c7038c12502183051a886c506b426) (.step 24 (.sum 13 5 0xc2482a310a06147a) (.sum 18 18 0x3511058282c168482e2d140947c0b0b1040e1d108c4120d0881c4c490215030291a0646a6106aa426))) (.sum 21 22 0x19582c3a4042122214b0e83a064e782e31a280dd1f0cc81c6343e2962101f120b982530c2224604294188c60c81ac681923518d1c0c68f054c1a)))) (.step 58 (.step 43 (.sum 22 22 0x10901028c340840c8108280851400b47c39c152030564210f810c4200712319c222c30205105c4201900a46a1641b1084704211e0dc41a0050508ec10) (.step 45 (.sum 21 21 0x3043800e0b0cd01008868ff4440cc190360a19a0b47c44e3623e03f12ab40ac9642211626181101928106805c1e20142c1b0a28f483426) (.step 51 (.step 24 (.sum 14 12 0x514985a7140c7c7038c12502183051a886c506b426) (.step 24 (.sum 13 5 0xc2482a310a06147a) (.sum 17 18 0x28689444061d0d1f240ac0c42aa102902040b8743c48181c198c8d4606c3a37041d2284c1410))) (.sum 22 22 0x69010854346a11100d03201a0a0684502c11f06843e01b1081844854108afc408428170680662811a98a06c1a11c0684786b90681041480d098dc410)))) (.sum 22 22 0x2bb0e0264046cd090d844404c0c809828511140b447c08d128b640e5110f90e4420b5121db412fe508841408510191034685111c15d0745111e12941a))))))))
  ⟨⟨⟨⟨⟨w,⟨m2,D⟩⟩,⟨⟨g9,j⟩,⟨c6,b3⟩⟩⟩,⟨⟨⟨e0,y⟩,⟨f7,t⟩⟩,⟨⟨C,d6⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨⟨x,f⟩,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨h6,c1⟩⟩⟩,⟨⟨⟨a9,n⟩,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,k6⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨e4,h7⟩,⟨e8,L⟩⟩,⟨⟨p7,f4⟩,⟨d3,h⟩⟩⟩,⟨⟨⟨b0,b4⟩,⟨a4,c5⟩⟩,⟨⟨d5,e7⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusadv12⟩,⟨plusaug125,plusaug198⟩⟩,⟨⟨plusaug199,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨⟨plushirestZ,pluslorestU⟩,⟨pluslorestZ,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part3 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf xr) (.branch 19 (.leaf yr) (.leaf zz))) (.branch 21 (.leaf rA) (.branch 22 (.leaf restU) (.leaf restZ))))))
  (.branch 32 (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 8)))) (.branch 3 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 7 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))) (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 14))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.neg (.var 9))))) (.branch 19 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))))) (.branch 22 (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 16)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16)))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.var 16))))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16)))))) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))))) (.branch 30 (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18)))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 19)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 19))))))))) (.branch 48 (.branch 40 (.branch 36 (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 14)))))) (.branch 35 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 4) (.var 10)) (.var 12)) (.var 13)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))))) (.branch 38 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 9 (.var 0)) (.var 1)) (.mulL 10 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.var 5)) (.mulL 3 (.var 6))) (.mulL 31 (.var 7))) (.mulL 3 (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 17 (.var 0)) (.mulL 22 (.var 2))) (.mulL 5 (.var 3))) (.mulL 6 (.var 4))) (.mulL 5 (.var 6))) (.mulL 58 (.var 7))) (.mulL 8 (.var 8))) (.var 9)) (.mulL 2 (.var 10))) (.mulL 5 (.var 11)))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 12 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 6))) (.mulL 30 (.var 7))) (.mulL 2 (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 8 (.var 0)) (.var 1)) (.mulL 4 (.var 2))) (.mulL 4 (.var 3))) (.mulL 4 (.var 4))) (.mulL 3 (.var 5))) (.mulL 2 (.var 6))) (.mulL 26 (.var 7))) (.mulL 8 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13)))))))) (.branch 44 (.branch 42 (.branch 41 (.leaf (.le (.num 0) (.sub (.num 4) (.var 20)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 20))))) (.branch 43 (.leaf (.le (.num 0) (.var 4))) (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 4)) (.var 20))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.var 4))) (.le (.num 0) (.add (.neg (.num 3)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.var 17)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 12)) (.var 20))) (.le (.num 0) (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))))))))) (.branch 56 (.branch 52 (.branch 50 (.branch 49 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.var 3)) (.var 4)) (.var 6)) (.mulL 8 (.var 7))) (.var 13)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7))))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.num 0))) (.le (.num 0) (.sub (.var 18) (.num 8))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 0))))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.num 0))) (.le (.num 0) (.sub (.add (.sub (.var 19) (.var 22)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 55 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))))) (.branch 60 (.branch 58 (.branch 57 (.leaf (.le (.num 0) (.sub (.num 4) (.var 22)))) (.leaf (.le (.num 0) (.var 21)))) (.branch 59 (.leaf (.le (.num 0) (.var 22))) (.leaf (.alt (.le (.num 0) (.var 18)) (.le (.num 0) (.sub (.neg (.var 18)) (.num 8))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.var 17) (.num 8))))) (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 20) (.var 22)) (.var 21))) (.num 0))))) (.branch 63 (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 20))))) (.num 0)))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 1 (.var 6))) (.mulL 19 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 11))) (.mulL 3 (.var 13))) (.num 0)))))))))
  (.step 46 (.step 50 (.step 51 (.sum 19 21 0xb42412888190da582e0c4520c838211f8420510c420c828350480e270242a18880790f012231e0663c8e15d1f0aa0d07400) (.step 43 (.sum 18 19 0x7c3825090143695150705c61148a47e7c158344c111094412150882c4e09100a4083c190146025098741e) (.step 47 (.step 25 (.sum 20 22 0x3c3864832034361485c2ec521447e1a8560541845c3e01c4a28412f142203c4e14c080605e070644586645c7245c7a1847c06c6032426) (.sum 20 24 0x224381940412424138322a4362405c0e40c0c47e340568240a184181740e3443e9c412c64220344e06c2a5405e4406434066344723447a2447c1e460)) (.step 44 (.step 20 (.sum 22 21 0xfc362de0a0714520a91f90b056005132190581510387143e2f91080444a9bd08806c4e22b1006b85e1c4198714721c51e90b47c5bf0688a410) (.step 49 (.sum 15 14 0x414205640b050f86214422280c4188833147228f451f0a0d241e) (.step 25 (.sum 13 8 0x41921590b0c3ee1121998e4c7a) (.step 55 (.step 24 (.sum 18 21 0x104240b0d8e452151f93056150f90c42b10880c4e4f100e85eb40c05066181b85472151e9c47c390689426dd0017410) (.step 49 (.sum 21 22 0x2d86cc20284b2290e11f9180ac0b44c1121f32d10af08440944e5de2023a17b080c422066140370891c8448f50047c4020d1c10022083cbd410) (.step 24 (.sum 13 5 0xc2482b310a06147c) (.step 49 (.sum 21 23 0x1f0e008868130320e4140551480e8fc500564f02c039038ca87c1544297a11079020100bc150301303103c190ca0cc0e46c32a391951e87c8342f410) (.step 23 (.sum 19 24 0x12870910102612094367a0b8580b8f2060347e120ad001604a1f614220989ce5101382f1e402840c448190483309472128f4f51f1020d2a400) (.sum 14 17 0x14167010c3420bd056c16143ed08a4084179862419947251e9c1a7000c10)))))) (.sum 23 24 0x12e870521010962220a403207586c1480a18602e0424521508fc04d130d821f73842208a89c55f100202040e285e1b08044b8190d803329806e3608e46c11e8cf23e06d410))))) (.sum 20 19 0x19c386f44400c362805c284503647e0544cbe0586c4123342219c4e04c40604080385e60402330640641a474263341e))))) (.sum 22 19 0x364162351104243a5a4170584522291f83642c0e90389ec420091294d4129f10885cc4e429021e04022101907346a7051f0df41a)) (.step 24 (.sum 14 12 0x515185c7148c7e7038c12502183051b141ad098c00) (.step 24 (.sum 15 17 0x14161848915102e345228fc50b0a070c4268405049204403048d851f120d5426) (.step 20 (.sum 18 18 0x50587444240a1105c45148947e050b1340e2b108c4120d0881c4e490215030351a8646c6106a9426) (.step 23 (.sum 18 18 0x3511058282c170482e2d148947e0b0b1040e1d108c4120d0881c4e490215030291a8646c6106aa426) (.step 50 (.step 51 (.step 55 (.sum 16 15 0x4c44a4540c1c1c7e0c0edc201c1234084c3c48304866306e4c7094261400) (.step 47 (.sum 14 12 0x3058c36515082e307240ad082412417943c4199470) (.sum 17 18 0x28689444041449150205e347e0621550814810205e3a1e240c0e0cc646c30371d1c2284c1410))) (.step 43 (.step 47 (.step 45 (.sum 21 22 0xa08705a4243121b0411501c890304520823f0a10b34c8143043e3b42d061108508280444a4a211136179400c8300660a2350c11c8608f404410) (.step 55 (.sum 18 17 0x7c38070d0f424811524452311fa405617130740e0c1687c427504934083c191806e250695426) (.step 59 (.sum 19 18 0x921a06c3a608a4411f9802b1440e480b41b1080a255d412028458d020d0181846c7e0dc341d96a0d3d426) (.sum 23 21 0xd9438414848501110a42290d847e0548982f1038a421f1444420398280d91291d20940e422013854139020a403314646a2908e46c81d8a423d19241a)))) (.sum 19 18 0x61c10c34028487d1525a291947e960ac031081e2503c22c58108417808321646c6283529099920017c10)) (.step 47 (.step 25 (.sum 20 22 0x3c3807416600320243603828274520d47e1a0560c4184143e0144a1a412c44220d4080405e1103007064410661246c414724147a38426) (.sum 19 20 0x29870470107a120b0322d86c160a0260624056b58140b130da0c0d40e4887d7d04b62112d05e520c89019922392447a)) (.step 59 (.step 60 (.sum 22 21 0x5443408d090c9444344171444522f91f92e40e1cd0f839c420651296841267d08816c4e93d020730664691a8734722a01e07347a70906a6b426) (.step 49 (.sum 20 21 0x13c3a0243656028e005c904523047e5005669c420344a3f41203422ac406494084e030ac0624846c27076040788741aeb42621400) (.step 49 (.sum 19 20 0x3874310d920143d05c108a40d1f9a82b2a40a4481c991080a1100c4e040bc1c0c240310246c060ec681e0420d0e400) (.step 52 (.step 44 (.step 25 (.sum 13 8 0x41921590b0c3ee1121998e4c7a) (.step 49 (.sum 21 23 0x1f0e008868130320e4140551480e8fc500564f02c039038ca87c1544297a11079020100bc150301303103c190ca0cc0e46c32a391951e87c8342f410) (.sum 14 17 0x14167010c3420bd056c16143ed08a4084179862419947251e9c1a7000c10))) (.step 55 (.sum 15 14 0xe220c7e80b030626100c12281070f0c18186820dc71c1a130c00) (.sum 17 18 0x28689444061d0d1fa40b00c42aa102902040bc743c48181c1a0c8d8606e3a38041da284c1410))) (.sum 20 21 0x2d43879c244a4444f4523347e0442c2c40e4f43e4cc42044141244a8d412ff4220c4082a4025a0644f0685346a4f4724f47a6341a))))) (.sum 23 21 0xd9438414848501110a42290d847e0548982f1038a421f1444420398280d91291d20940e422013854139020a403314646a2908e46c81d8a423d19241a))))) (.sum 18 17 0x27c16611112c3a7a0b8847e250b0a40e4b1080c4a2b0480c2237020d030941904c6a311b16c1a)))))))
  ⟨⟨⟨⟨⟨⟨w,m2⟩,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨f3,C⟩⟩,⟨⟨d6,r⟩,⟨b6,x⟩⟩⟩⟩,⟨⟨⟨⟨f,g6⟩,⟨J,u⟩⟩,⟨⟨a1,h6⟩,⟨c1,a9⟩⟩⟩,⟨⟨⟨n,rowX63⟩,⟨I,a0⟩⟩,⟨⟨A,P⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨h7,e8⟩,⟨L,p7⟩⟩,⟨⟨a5,f4⟩,⟨d3,h⟩⟩⟩,⟨⟨⟨b0,b4⟩,⟨a4,c5⟩⟩,⟨⟨d5,e7⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusadv12⟩,⟨plusaug125,plusaug198⟩⟩,⟨⟨plusaug199,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩,⟨⟨⟨plushirestZ,pluslorestU⟩,⟨pluslorestZ,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part4 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases h7 with h7|h7
 ·exact tree72fourU_part2 w m2 D g9 j c6 b3 e0 y f7 t C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
 ·exact tree72fourU_part3 w m2 D g9 j c6 b3 e0 y f7 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part5 {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases a4 with a4|a4
 ·exact tree72fourU_part1 w j c6 e0 y f7 p9 f3 C r b6 f g6 J u a1 c1 a9 n I a0 k6 e4 e8 L p7 b4 a4 a7 j0 plusaug14 plusaug198 plusaug26 plusaug29 plushirestZ pluslorestZ plustail75 bad62
 ·exact tree72fourU_part4 w m2 D g9 j c6 b3 e0 y f7 t f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part6 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases g6 with g6|g6
 ·exact tree72fourU_part0 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L a5 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact tree72fourU_part5 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part7 {k s a d o z i b yy R H T v g m xr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (u:0≤ k+3*i+T)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (e8:0≤ -2*yy-2*R+2*T+2*g)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf s)) (.branch 3 (.leaf a) (.branch 4 (.leaf d) (.leaf o)))) (.branch 7 (.branch 6 (.leaf z) (.leaf i)) (.branch 8 (.leaf b) (.branch 9 (.leaf yy) (.leaf R))))) (.branch 15 (.branch 12 (.branch 11 (.leaf H) (.leaf T)) (.branch 13 (.leaf v) (.branch 14 (.leaf g) (.leaf m)))) (.branch 18 (.branch 16 (.leaf xr) (.branch 17 (.leaf uu) (.leaf zz))) (.branch 19 (.leaf rA) (.branch 20 (.leaf restU) (.leaf restZ))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 10)))) (.branch 3 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 6)) (.var 10)))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.sub (.var 2) (.var 5))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.var 14)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 4)) (.mulL 4 (.var 13))) (.var 14)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 6))) (.var 14)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 3))) (.var 4)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 2)) (.mulL 2 (.var 3))) (.mulL 3 (.var 4))) (.var 6)))) (.leaf (.le (.num 0) (.var 13)))) (.branch 13 (.leaf (.le (.num 0) (.var 8))) (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.neg (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 6))) (.var 11))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 2)) (.mulL 2 (.var 6))) (.mulL 4 (.var 9))) (.var 14)))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 1)) (.var 8)) (.var 9))) (.le (.num 0) (.sub (.sub (.neg (.var 1)) (.var 11)) (.var 13))))))) (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 2))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))))) (.branch 19 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 2))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 2) (.var 4)) (.mulL 2 (.var 9))) (.var 11)) (.mulL 2 (.var 13))) (.var 16))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 2)) (.var 4)) (.mulL 2 (.var 9))) (.var 11)) (.mulL 2 (.var 13))) (.var 16)))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 2) (.var 4)) (.var 8)) (.var 9)) (.var 13)) (.var 17))))) (.branch 23 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 2)) (.var 4)) (.var 8)) (.var 9)) (.var 13)) (.var 17)))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.sub (.mulL (-2) (.var 8)) (.mulL 2 (.var 9))) (.mulL 2 (.var 11))) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 17 (.var 0)) (.mulL 22 (.var 1))) (.mulL 5 (.var 2))) (.mulL 6 (.var 3))) (.mulL 5 (.var 5))) (.mulL 58 (.var 6))) (.mulL 8 (.var 7))) (.var 8)) (.mulL 2 (.var 9))) (.mulL 5 (.var 10)))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 9)) (.var 11)) (.var 12)) (.var 18)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 3))) (.le (.num 0) (.var 3))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.var 15))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 5))) (.var 15))))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 1))) (.var 2)) (.var 3)) (.var 5)) (.mulL 8 (.var 6))) (.var 12)))) (.leaf (.le (.num 0) (.add (.num 1) (.var 4)))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 17) (.var 20)) (.mulL (-2) (.sub (.var 13) (.var 8))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.sub (.var 17) (.var 20)) (.mulL (-2) (.sub (.var 13) (.var 8)))) (.num 0))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.sub (.var 6) (.num 1))))) (.leaf (.le (.num 0) (.sub (.num 4) (.var 20))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.var 19))) (.branch 37 (.leaf (.le (.num 0) (.var 20))) (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 18) (.var 20)) (.var 19))) (.num 0)))))) (.branch 39 (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 13) (.var 8)) (.mulL (-1) (.sub (.sub (.var 9) (.var 11)) (.var 18))))) (.num 0)))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.var 16) (.num 4))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 1))) (.mulL 3 (.var 2))) (.mulL 6 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 19 (.var 6))) (.mulL 2 (.var 7))) (.mulL 2 (.var 10))) (.mulL 3 (.var 12))) (.num 0)))))))))
  (.step 30 (.step 16 (.sum 21 19 0xb9041f88645f4142a2283250188385ced41802a181b50291e8047942a470100b9030f2078804403ca223f1132988257541c) (.step 16 (.sum 15 16 0x386430506280c0698303028a011c2a304050e8c1e144038887131209341c) (.sum 16 17 0x34321414145014061c2e9418140a2402342a3020243a303c24403444344c4412641c))) (.step 33 (.step 26 (.step 13 (.sum 14 5 0x2034303a01a3031412) (.sum 15 10 0x301a0c1e280c90b0607601a407850f92243412)) (.step 39 (.sum 17 18 0x2821d834761919141884ccc2e520c030c0a8149c020a0620109d898c04e1e1c41070e800dc16) (.step 13 (.sum 19 18 0x1c2080d4288486459140e60f074065e85c650601a182540a6c03475008de06140428489834139ca091941c) (.step 16 (.sum 16 18 0x44102428643224501c1e5406142e240a401a440260202c0c4042644c204e6412841c3400) (.step 16 (.sum 15 17 0x24102850d0c8a281c1e280c30b8a0c140a4804c080606204268984139a09441c) (.sum 15 17 0x24102850d0c8a281c1e280c90b8a0c140a4804c080606204268984139a09441c)))))) (.step 27 (.step 26 (.sum 16 10 0xc100c24803424140c1e24041036243e64122408) (.step 13 (.sum 21 18 0x10182038c243401a4210c8b08a077c1e372021c40d91485c0c4300600d0250314c87c50440842262c1049f88384e408) (.sum 19 17 0x1dc101d848680d21219164503b83c75010e81b2142e068600c0695a1f1444084898b104a120e15408))) (.step 13 (.sum 20 21 0x19c1017c222c432164500842c2f0362842e13418014306340a2401a8540219c0c0803c2444085042084460844a2444c3441216438) (.sum 19 21 0x6c102b845090c8b228154061a858ac0d90a1703430f68147406b9a0106c0c1a0785110240210d4461a894d5131ca093541c)))))
  ⟨⟨⟨⟨⟨w,j⟩,⟨c6,⟨e0,y⟩⟩⟩,⟨⟨f7,p9⟩,⟨f3,⟨C,r⟩⟩⟩⟩,⟨⟨⟨b6,x⟩,⟨f,⟨g6,u⟩⟩⟩,⟨⟨c1,n⟩,⟨I,⟨a0,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,k6⟩,⟨e4,⟨e8,f4⟩⟩⟩,⟨⟨b4,a4⟩,⟨e7,⟨score62,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug198,plusaug26⟩,⟨plusaug29,⟨plusaug30,plushirestZ⟩⟩⟩,⟨⟨pluslorestU,⟨pluslorestZ,plustail2⟩⟩,⟨plustail75,⟨plusuu0,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part8 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases e8 with e8|e8
 ·exact tree72fourU_part6 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact tree72fourU_part7 w j c6 e0 y f7 p9 f3 C r b6 x f g6 u c1 n I a0 c0 N k6 e4 e8 f4 b4 a4 e7 score62 plusaug14 plusaug198 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plustail2 plustail75 plusuu0 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part9 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf xr)))) (.branch 21 (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))) (.branch 22 (.leaf rA) (.branch 23 (.leaf restU) (.leaf restZ))))))
  (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.branch 9 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.var 14))) (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 16)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))))) (.branch 24 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.branch 23 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19))))) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.add (.neg (.var 18)) (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 4) (.var 10)) (.var 12)) (.var 13)))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 9 (.var 0)) (.var 1)) (.mulL 10 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.var 5)) (.mulL 3 (.var 6))) (.mulL 31 (.var 7))) (.mulL 3 (.var 11)))))) (.branch 34 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 17 (.var 0)) (.mulL 22 (.var 2))) (.mulL 5 (.var 3))) (.mulL 6 (.var 4))) (.mulL 5 (.var 6))) (.mulL 58 (.var 7))) (.mulL 8 (.var 8))) (.var 9)) (.mulL 2 (.var 10))) (.mulL 5 (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 12 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 6))) (.mulL 30 (.var 7))) (.mulL 2 (.var 11)))))))) (.branch 38 (.branch 36 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 8 (.var 0)) (.var 1)) (.mulL 4 (.var 2))) (.mulL 4 (.var 3))) (.mulL 4 (.var 4))) (.mulL 3 (.var 5))) (.mulL 2 (.var 6))) (.mulL 26 (.var 7))) (.mulL 8 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.num 4) (.var 21)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 21)))))) (.branch 40 (.branch 39 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.neg (.var 21))) (.le (.num 0) (.add (.neg (.num 4)) (.var 21)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 8)) (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.var 17))))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 21))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.var 3)) (.var 4)) (.var 6)) (.mulL 8 (.var 7))) (.var 13)))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.num 0))) (.le (.num 0) (.sub (.var 18) (.num 8))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 0))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))))) (.branch 53 (.branch 51 (.branch 50 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 52 (.leaf (.le (.num 0) (.sub (.num 4) (.var 23)))) (.leaf (.le (.num 0) (.var 22))))) (.branch 55 (.branch 54 (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.var 17) (.num 8))))) (.leaf (.le (.num 0) (.add (.neg (.add (.sub (.var 21) (.var 23)) (.var 22))) (.num 0))))) (.branch 56 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 21)))) (.num 8)))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 1 (.var 6))) (.mulL 19 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 11))) (.mulL 3 (.var 13))) (.num 0)))))))))
  (.step 29 (.sum 12 5 0xc48c3283ac36c6e) (.step 16 (.step 47 (.sum 22 21 0xbc301890586343c011100634481690682647005c0ea0f41e0091084b4103fc08007c460d9018854341890509c05e2711986346e2bd06001400) (.sum 21 22 0x3686174416b721e4711200e8349c470556140d80e91086c0c4426f2084700803688cfc40664e0a148178a48d05246cb72375a5060608b05a400)) (.step 28 (.step 47 (.step 40 (.sum 21 22 0xd086036416292113a90f06885cea44835e0d1a11c06c8506803a12e0629107904820ea0500b2231a00e02087c6805e342334db060448b008c00) (.step 45 (.sum 19 19 0xd30c1a6114b43c1e85d2d1211a0d1947014810210334a0f224103c0a0780e04a1f4b05a1e8b88118b4a3753418) (.step 19 (.sum 20 21 0x8c4303c43c4b42e8c0263c448cfc0a02c1a144708c03a34c083fc0c8c4361741050050cfc04960380343e0a05a224628c46e35c18) (.step 21 (.sum 16 21 0x7430b4161c22643c142e58266448241a2470c03a840cc436141e241070502038902a4462d46e84183400) (.step 21 (.sum 15 20 0x48617059a1e0c2e404cd120a0d14703850c0e8a063436a83c504102810386054918aa374418) (.sum 13 7 0x30c184544881d50da05546e)))))) (.sum 19 23 0x410c18a0b03c22a4878410b8ca2425470628501511032063943688821c808066232003834804e4179ca343946ca48dd29060222c0741c)) (.step 43 (.step 40 (.step 38 (.sum 16 19 0x14300c160c222c3ca84c2c48341a24700c28203a3c0c24360c10285030200c464406c4182c58) (.sum 17 19 0x150c0382cc43c061738131889084700e14280e9486d0410602850080a88c1038720361008c8302458)) (.step 38 (.step 53 (.step 39 (.step 42 (.sum 17 19 0xb0c018581c22ac26121509894641a2238140e9209c7c0c2a1b03040e04014465203041ab08305c58) (.sum 19 14 0xf02a1e44a148e067031c608144062d0ac070f8162e41460228c45a1a8ce0c3c424)) (.sum 15 10 0x617204e48105032a08205050ad1180c352424)) (.step 41 (.sum 16 10 0xc160c2e804c241a0c282408105224606418240e) (.step 21 (.sum 16 18 0x2c302c22343c0c2e0c1a1470503a4c0c5436285264105020802a2462386a3c1834249c00) (.step 21 (.sum 18 15 0x1c2c0d0f2604c2906814702903048520d078a41021018302a09188186a810603424) (.sum 13 7 0x30c184544881d50da05546e))))) (.step 39 (.step 42 (.sum 17 19 0x150c0382c0c2e702630151889484700e14280eb009ca436820850080a88c1038720361008c8302458) (.step 21 (.sum 14 12 0x41318547128c707030c10501982a5189418d090c00) (.step 21 (.sum 14 15 0xc1641310547128c7030a084e3031c1e304140660a94625062c24) (.sum 13 7 0x30c184544881d50da05546e)))) (.step 53 (.sum 15 10 0x617204e48105032a08205050ad1180c352424) (.step 19 (.step 42 (.step 41 (.step 21 (.sum 14 12 0x50c142230ba40a80ea436214a020901202a21a940e) (.step 21 (.step 50 (.sum 16 20 0x24304416443c2c2e2026244a24704428403a640844362852241e2050602a4064286a64188424340e) (.sum 15 20 0x2860f059a1e242e204c81512241470785080eb204243610a450798152462c0c8e1a9a0c1424)) (.sum 13 7 0x30c184544881d50da05546e))) (.step 21 (.sum 16 18 0x2c302c22343c0c2e0c1a1470503a4c0c5436285264105020802a2462386a3c1834249c00) (.step 21 (.sum 15 20 0x28609059a1e0c2e204c81512241470485080e921b2852283d9041815246270d4d060a126400) (.sum 13 7 0x30c184544881d50da05546e)))) (.step 21 (.sum 14 12 0x41318547128c707030c10501982a5189418d090c00) (.step 21 (.sum 16 19 0x1c300c160c3c18264054444a1c700c28303a3c0c34361c1e1c103406482a246034624c188c24) (.sum 13 7 0x30c184544881d50da05546e)))) (.step 21 (.sum 14 18 0x70c341670f18264131c4831c303a70334363041850501982a518b46e5060c00) (.step 21 (.sum 15 19 0xb0c320b343c504c8131a241470285140e8a065436683c504102824066054918aa372418) (.sum 13 7 0x30c184544881d50da05546e)))))))) (.step 40 (.sum 21 19 0x2f0c04e8586343c0222018d12018834264700b81d05d0d804884630501401001f11876070d24064482b1850618e82513400) (.step 53 (.step 38 (.step 21 (.sum 19 14 0xe160643c980985106812380a40c09070290183c2b0602a088c50106032120d40e) (.step 21 (.sum 18 15 0x1c2c0d0f2604c29068147009030341e060e0840612158302a0918a04180d090840e) (.sum 13 7 0x30c184544881d50da05546e))) (.step 50 (.step 21 (.sum 15 15 0x30b121e304c589471c14281838a80ca15a41530646831d093e003c0e) (.step 21 (.sum 17 16 0x1616050f0c098844a1a382507900a104061c2b240a8c0c8186a320c45090c800440e) (.sum 13 7 0x30c184544881d50da05546e))) (.step 21 (.sum 17 14 0x3858643c2026091c09070a4063c2b180a888c54064220c29048c848340e) (.step 21 (.sum 16 14 0x1c2c343c204c1470341e183884064856302a2462a064241884123424) (.sum 13 7 0x30c184544881d50da05546e))))) (.step 21 (.sum 18 18 0x250c09422310f01c2e090684470480e924364808024062a159e02a21188d86a39060c42499001140e) (.step 21 (.sum 16 15 0x1c2c343c0c1a1470341e84064856302a2462186a3c187c1234249c000c0e) (.sum 13 7 0x30c184544881d50da05546e)))))))))
  ⟨⟨⟨⟨⟨w,⟨m2,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨y,⟨f7,t⟩⟩,⟨⟨p9,C⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨x,⟨f,g6⟩⟩,⟨⟨J,u⟩,⟨a1,c1⟩⟩⟩,⟨⟨n,⟨I,a0⟩⟩,⟨⟨A,c0⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h7,⟨c4,L⟩⟩,⟨⟨p7,a5⟩,⟨f4,d3⟩⟩⟩,⟨⟨h,⟨b0,b4⟩⟩,⟨⟨a4,c5⟩,⟨g0,e7⟩⟩⟩⟩,⟨⟨⟨a7,⟨j0,score62⟩⟩,⟨⟨plusaug125,plusaug14⟩,⟨plusaug198,plusaug26⟩⟩⟩,⟨⟨⟨plusaug29,plusaug30⟩,⟨plushirestZ,pluslorestU⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part10 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (plusuu0:0≤ -uu∨0≤ uu-4)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 rcases plustail75 with plustail75|plustail75
 ·exact tree72fourU_part8 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact tree72fourU_part9 w m2 g9 j c6 b3 e0 y f7 t p9 C r b6 x f g6 J u a1 c1 n I a0 A c0 k6 e4 h7 c4 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 e7 a7 j0 score62 plusaug125 plusaug14 plusaug198 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU plusplX plustail2 plustail75 bad62

set_option maxHeartbeats 14000000 in
private theorem tree72fourU_part11 {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestU:0≤ 4-restU)
 (pluslorestZ:0≤ restZ)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ (rA-restZ+restU)-(8))
 (plustail35:0≤ -(yr+(-1)*(uu-restU))+(0)∨0≤ (yr+(-1)*(uu-restU))-(8))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf xr)))) (.branch 21 (.branch 19 (.leaf yr) (.branch 20 (.leaf uu) (.leaf zz))) (.branch 22 (.leaf rA) (.branch 23 (.leaf restU) (.leaf restZ))))))
  (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))) (.branch 10 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.var 9))) (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 7))) (.mulL 2 (.var 14))) (.mulL 2 (.var 16))))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14))))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 17)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 18))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 19))))) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 20))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.alt (.le (.num 0) (.sub (.var 17) (.var 18))) (.le (.num 0) (.var 17)))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.add (.neg (.var 18)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 14)))) (.le (.num 0) (.add (.add (.sub (.mulL (-2) (.var 9)) (.mulL 2 (.var 10))) (.mulL 2 (.var 12))) (.mulL 2 (.var 14)))))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 4) (.var 10)) (.var 12)) (.var 13)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 9 (.var 0)) (.var 1)) (.mulL 10 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.var 5)) (.mulL 3 (.var 6))) (.mulL 31 (.var 7))) (.mulL 3 (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 17 (.var 0)) (.mulL 22 (.var 2))) (.mulL 5 (.var 3))) (.mulL 6 (.var 4))) (.mulL 5 (.var 6))) (.mulL 58 (.var 7))) (.mulL 8 (.var 8))) (.var 9)) (.mulL 2 (.var 10))) (.mulL 5 (.var 11)))))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 12 (.var 2))) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 6))) (.mulL 30 (.var 7))) (.mulL 2 (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 8 (.var 0)) (.var 1)) (.mulL 4 (.var 2))) (.mulL 4 (.var 3))) (.mulL 4 (.var 4))) (.mulL 3 (.var 5))) (.mulL 2 (.var 6))) (.mulL 26 (.var 7))) (.mulL 8 (.var 8))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 13)))))) (.branch 40 (.leaf (.le (.num 0) (.sub (.num 4) (.var 21)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 21)))))) (.branch 43 (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 8)) (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.var 21)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 12)) (.var 21))) (.le (.num 0) (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.var 0)) (.mulL 2 (.var 6))) (.var 17))) (.le (.num 0) (.sub (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.var 17))))))))) (.branch 52 (.branch 48 (.branch 46 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 2 (.var 2))) (.var 3)) (.var 4)) (.var 6)) (.mulL 8 (.var 7))) (.var 13)))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.num 0))) (.le (.num 0) (.sub (.var 18) (.num 8))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5)))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.neg (.num 8)))) (.le (.num 0) (.sub (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9))))) (.num 0))) (.le (.num 0) (.sub (.add (.sub (.var 20) (.var 23)) (.mulL (-2) (.sub (.var 14) (.var 9)))) (.num 8)))))) (.branch 51 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8))))))) (.branch 56 (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.leaf (.le (.num 0) (.sub (.num 4) (.var 22))))) (.branch 55 (.leaf (.le (.num 0) (.var 23))) (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.var 17) (.num 8))))))) (.branch 58 (.branch 57 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 21) (.var 23)) (.var 22)) (.num 8)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.var 18) (.mulL (-1) (.sub (.var 19) (.var 22))))) (.num 0))) (.le (.num 0) (.sub (.add (.var 18) (.mulL (-1) (.sub (.var 19) (.var 22)))) (.num 8)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 21))))) (.num 0))) (.le (.num 0) (.sub (.add (.sub (.var 14) (.var 9)) (.mulL (-1) (.sub (.sub (.var 10) (.var 12)) (.var 21)))) (.num 8))))) (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.sub (.mulL 6 (.var 0)) (.mulL 3 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 1 (.var 6))) (.mulL 19 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 11))) (.mulL 3 (.var 13))) (.num 0)))))))))
  (.step 58 (.step 32 (.step 57 (.step 16 (.step 21 (.step 41 (.sum 14 5 0x2052305a020305141a) (.step 52 (.step 46 (.sum 17 21 0xdc30260c3708a48852436802949138c8ec3c4a1206350412040540618151305120b8c0689236491c240e4341a) (.sum 16 21 0x2430c418242264426436644e24762c28340c241080204406a02a9c14205c4068646c64706072641a9400)) (.sum 16 21 0x3430c4183422644264364052644e24761c28340c241060204406c02aac144466b068646c64706072441a))) (.step 21 (.sum 13 8 0x618308a86d02aa3651c20e5074) (.sum 13 8 0x618308a86d44e81551b28e1072))) (.step 21 (.sum 16 18 0x7c307c22f442f4365476c40c6410f020a406a02a14448466f46cf470f072f074c41af424) (.step 21 (.sum 13 8 0x618308a86d02aa3651c20e5074) (.sum 13 8 0x618308a86d44e81551b28e1072)))) (.sum 13 5 0xc32a1a21028d5072)) (.sum 13 5 0x840a3551b28e1074)) (.step 31 (.sum 12 5 0xc4ec3483ec3a874) (.step 16 (.step 41 (.sum 14 5 0x2052305a020305141a) (.step 49 (.sum 19 22 0xea180341819844d110a20294144e3e8ece80f81a252d43a7c821040808626384068c8040d05068310d46a1a8e0d01d0820d0845a) (.sum 21 21 0x1b430ba20c5b910adc89c0741c4e23b2ab0a06c07c8843a06224379042380401b44c7e203327050a40c45246cb703a5a5068608b45a400))) (.step 30 (.step 48 (.step 21 (.sum 22 22 0x3190c0b8c22235108c642e6311395cc1c0e11daa84083270336f41e1550400dc4c6300f0ff4386ec0a8024443fc180ff46a3fd1c08d07478f06bb0c00) (.step 21 (.sum 16 23 0x1430141814221c42142e244e241c0c76142834088c1e0c10203c1c38382a186014661c6a1c7008743c1a14243c00) (.sum 13 7 0x30c184544e81f50ea055074))) (.step 41 (.sum 15 10 0x30290c28281890e860b602040c05191236341a) (.step 46 (.sum 20 21 0x4ac303f4226944205c2e880526944e2e4764283e10c4a5943a5c410340200bc4c0b03c254064785c1686016c6c690740941a0a45a) (.sum 22 23 0x6a43064f0628c4422230ba8c44e0310292047664f0a03a408089031b843a05112258410e100800c4041a91311103c6c10083d05c6e0181b846ca301d25041a)))) (.step 44 (.step 42 (.step 41 (.sum 16 19 0x14300c180c222c42a8522c4e341c24760c28203e3c0c243a0c10285430200c4c4406c41a2c5a) (.sum 17 19 0x150c03830c442061738149889c84760e14280f948750410602a50080a898103c720361008c834245a)) (.step 55 (.sum 15 12 0x185c9020a06541040a8a162232246a48d861b92382424) (.step 21 (.sum 17 19 0x1f0c0f84434421a172902818381476781f27031e87414107810290124054246630370f06868489c00) (.step 21 (.step 43 (.step 41 (.sum 19 17 0x10c18188841f0bbc0290c0561889c81070223b10c282c81069030620f04410180542119878376841a) (.step 19 (.step 52 (.sum 16 21 0x24306c1864423c2e20264056444ea40a24766c28403e443a241e2410a404602a4068706e641a24242400) (.sum 16 20 0x24306c1864423c2e20264056444e24766c28403ea408443a241e2410602a4466c068706e641a2424)) (.sum 15 19 0xb0c320c3442504c8149a271476285140f8a06543a683c504102a24066054919a83a241a))) (.sum 14 15 0xc1831090565140c7630a0c0c7078c10501982a3179466706ac24)) (.sum 13 7 0x30c184544e81f50ea055074))))) (.step 42 (.sum 21 19 0x2f0c04e858634420222318d13818838264760b81f05d0e804890630541401001f13076078d24064482c1850698e82513400) (.step 55 (.step 41 (.step 21 (.sum 19 14 0xe1606442980a451070123b0a40c09078290183c2c0602a088cd0106832120d40e) (.step 21 (.sum 18 15 0x1c2c0d10a605229070147609030341e060f0840612160302a0919a041a0d090840e) (.sum 13 7 0x30c184544e81f50ea055074))) (.step 52 (.step 21 (.sum 15 15 0x30b1221305258a071d942a183ca80ca16241530686835d093e003c0e) (.step 21 (.sum 17 16 0x161605108c0a484501a3b2507900a904061c2c240a8c0d0186e320d45090c800440e) (.sum 13 7 0x30c184544e81f50ea055074))) (.step 21 (.sum 17 14 0x385864422029091d89078a4063c2c180a888cd4068220d29048c848340e) (.step 21 (.sum 16 14 0x1c2c344220521476341e183c84064858302a2466a068241a84123424) (.sum 13 7 0x30c184544e81f50ea055074))))) (.step 21 (.sum 18 18 0x250c09422311081c2e090704476480f9243a4808024062a161e02a21198d86e39068c42499001140e) (.step 21 (.sum 16 15 0x1c2c34420c1c1476341e84064858302a2466186e3c1a7c1234249c000c0e) (.sum 13 7 0x30c184544e81f50ea055074))))))))))
  ⟨⟨⟨⟨⟨w,⟨m2,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨t,p9⟩⟩,⟨⟨f3,C⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨f,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨c1,n⟩⟩⟩,⟨⟨⟨I,a0⟩,⟨A,P⟩⟩,⟨⟨c0,N⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h7,⟨c4,e8⟩⟩,⟨⟨L,p7⟩,⟨a5,f4⟩⟩⟩,⟨⟨⟨d3,h⟩,⟨b0,b4⟩⟩,⟨⟨a4,g0⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨score62,⟨plusaug125,plusaug14⟩⟩,⟨⟨plusaug198,plusaug199⟩,⟨plusaug26,plusaug29⟩⟩⟩,⟨⟨⟨plusaug30,plushirestU⟩,⟨pluslorestZ,plusplX⟩⟩,⟨⟨plustail2,plustail35⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 140000000 in
private theorem tree72fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (D:0≤ -i+e)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (e0:0≤ a)
 (y:0≤ a-z)
 (f7:0≤ z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (r:0≤ 1+2*d-o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (u:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (N:0≤ -a+o-2*R+T+2*g-uu)
 (k6:0≤ a-o-yy+R-g+zz)
 (e4:0≤ -a+o+yy-R+g-zz)
 (h7:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (e8:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (L:0≤ 4-R-T+v)
 (p7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (f4:0≤ 17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)
 (d3:0≤ 9*k-12*s+2*a+4*d-2*z+30*i+2*H)
 (h:0≤ 8*k-l-4*s+4*a+4*d-3*o-2*z+26*i-8*b+2*yy+2*R+2*v)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (a4:0≤ -1-d∨0≤ d)
 (c5:0≤ -rA∨0≤ -4+rA)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (d5:0≤ 2-d∨0≤ -3+d)
 (e7:0≤ -4-k+2*z+xr∨0≤ k-2*z-xr)
 (a7:0≤ -R+T+rA∨0≤ -8+R-T-rA)
 (j0:0≤ -k-2*z+xr∨0≤ -4+k+2*z-xr)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug125:0≤ -(yr)+(0)∨0≤ (yr)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug198:0≤ -(zz-restZ+(-2)*(g-yy))+(-8)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug199:0≤ -(zz-restZ+(-2)*(g-yy))+(0)∨0≤ (zz-restZ+(-2)*(g-yy))-(8))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plushirestU:0≤ 4-restU)
 (plushirestZ:0≤ 4-restZ)
 (pluslorestU:0≤ restU)
 (pluslorestZ:0≤ restZ)
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plustail2:0≤ -(rA-restZ+restU)+(0)∨0≤ (rA-restZ+restU)-(8))
 (plustail35:0≤ -(yr+(-1)*(uu-restU))+(0)∨0≤ (yr+(-1)*(uu-restU))-(8))
 (plustail75:0≤ -(g-yy+(-1)*(R-T-rA))+(0)∨0≤ (g-yy+(-1)*(R-T-rA))-(8))
 (plusuu0:0≤ -uu∨0≤ uu-4):
 0≤6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v:=by
 by_contra! bad62
 rcases plustail2 with plustail2|plustail2
 ·exact tree72fourU_part10 w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 plusadv12 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact tree72fourU_part11 w m2 g9 j c6 b3 e0 y f7 t p9 f3 C r b6 f g6 J u a1 c1 n I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 g0 a7 j0 score62 plusaug125 plusaug14 plusaug198 plusaug199 plusaug26 plusaug29 plusaug30 plushirestU pluslorestZ plusplX plustail2 plustail35 plustail75 bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤6*k-3*s+3*a+6*d-2*o+1*(a%2)+19*i-2*b+2*H+3*v:=by
 have score62:=row62k r pr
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
 refine tree72fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pd;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear * - r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
