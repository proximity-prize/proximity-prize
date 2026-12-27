import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

section UnitCompanionHaU63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63haU {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee restU restX restZ:ℤ}
 (d3:0≤ i)
 (F0:0≤ i-b)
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
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (l9:0≤ rB)
 (h9:0≤ 2-rB)
 (t3:0≤ rB-rD)
 (n1:0≤ -rB+rD)
 (b6:0≤ -1-d∨0≤ d)
 (u:0≤ -R+T∨0≤ -4+R-T)
 (b4:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug111:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug204:0≤ -(zz-restZ+(-2)*(g-yy))+(-4)∨0≤ (zz-restZ+(-2)*(g-yy))-(0))
 (plusaug226:0≤ -(uu-restU+(2)*(R-T))+(-4)∨0≤ (uu-restU+(2)*(R-T))-(0))
 (plusaug227:0≤ -(uu-restU+(2)*(R-T))+(0)∨0≤ (uu-restU+(2)*(R-T))-(4))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut6:0≤ (0)-(xr-1*rB+restU)∨0≤ (xr-1*rB+restU)-(4))
 (pluscut7:0≤ (-4)-(R-1*T+uu-1*restU)∨0≤ (R-1*T+uu-1*restU)-(0))
 (pluscut8:0≤ (0)-(-1*R+T-1*xr+2*yr-1*uu+rD)∨0≤ (-1*R+T-1*xr+2*yr-1*uu+rD)-(4))
 (plushirestU:0≤ 2-restU)
 (plushirestX:0≤ 2-restX)
 (plushirestZ:0≤ 2-restZ)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusred:0≤ -g∨0≤ -yy)
 (plusuu:0≤ 2*fee+restU)
 (plusux:0≤ 2*fee+uu-xr+restX∨0≤ 2*fee+uu-zz+restZ):
 0≤2*k-2*l+a-z+10*i-b+4*fee:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf v)) (.branch 15 (.leaf w) (.leaf g))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf e) (.leaf m)) (.branch 19 (.leaf π₀) (.leaf xr))) (.branch 22 (.branch 21 (.leaf yr) (.leaf uu)) (.branch 23 (.leaf zz) (.leaf rA)))) (.branch 28 (.branch 26 (.branch 25 (.leaf rB) (.leaf rD)) (.branch 27 (.leaf rE) (.leaf rF))) (.branch 30 (.branch 29 (.leaf fee) (.leaf restU)) (.branch 31 (.leaf restX) (.leaf restZ))))))
  (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_69 row68_104)) (.branch 5 (.branch 4 row68_167 row68_7) (.branch 6 row68_9 row68_8))) (.branch 11 (.branch 9 (.branch 8 row68_4 row68_18) (.branch 10 row68_5 row68_115)) (.branch 13 (.branch 12 row68_109 row68_105) (.branch 14 row68_2 row68_3)))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 row68_33 row68_65) (.branch 18 row68_0 row68_35)) (.branch 21 (.branch 20 row68_1 row68_116) (.branch 22 row68_191 row68_129))) (.branch 27 (.branch 25 (.branch 24 row68_130 row68_135) (.branch 26 row68_179 row68_343)) (.branch 29 (.branch 28 row68_152 row68_237) (.branch 30 row68_307 row68_344))))) (.branch 46 (.branch 38 (.branch 34 (.branch 32 row68_60 (.branch 33 row68_38 row68_284)) (.branch 36 (.branch 35 (.leaf (.le (.num 0) (.sub (.var 24) (.var 25)))) (.leaf (.le (.num 0) (.add (.neg (.var 24)) (.var 25))))) (.branch 37 row68_45 row68_208))) (.branch 42 (.branch 40 (.branch 39 row68_117 row68_309) (.branch 41 row68_301 row68_233)) (.branch 44 (.branch 43 row68_271 row68_267) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 22) (.var 31)) (.mulL (-2) (.sub (.var 15) (.var 9))))) (.neg (.num 4)))) (.le (.num 0) (.sub (.add (.sub (.var 22) (.var 31)) (.mulL (-2) (.sub (.var 15) (.var 9)))) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 21) (.var 29)) (.mulL 2 (.sub (.var 10) (.var 12))))) (.neg (.num 4)))) (.le (.num 0) (.sub (.add (.sub (.var 21) (.var 29)) (.mulL 2 (.sub (.var 10) (.var 12)))) (.num 0))))))))) (.branch 54 (.branch 50 (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.neg (.add (.sub (.var 21) (.var 29)) (.mulL 2 (.sub (.var 10) (.var 12))))) (.num 0))) (.le (.num 0) (.sub (.add (.sub (.var 21) (.var 29)) (.mulL 2 (.sub (.var 10) (.var 12)))) (.num 4))))) row68_12) (.branch 49 row68_16 row68_31)) (.branch 52 (.branch 51 row68_253 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.var 19) (.mulL 1 (.var 24))) (.var 29)))) (.le (.num 0) (.sub (.add (.sub (.var 19) (.mulL 1 (.var 24))) (.var 29)) (.num 4)))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 21)) (.mulL 1 (.var 29))))) (.le (.num 0) (.sub (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 21)) (.mulL 1 (.var 29))) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.add (.sub (.add (.mulL (-1) (.var 10)) (.var 12)) (.mulL 1 (.var 19))) (.mulL 2 (.var 20))) (.mulL 1 (.var 21))) (.var 25)))) (.le (.num 0) (.sub (.add (.sub (.add (.sub (.add (.mulL (-1) (.var 10)) (.var 12)) (.mulL 1 (.var 19))) (.mulL 2 (.var 20))) (.mulL 1 (.var 21))) (.var 25)) (.num 4)))))))) (.branch 58 (.branch 56 (.branch 55 row68_450 row68_568) (.branch 57 (.leaf (.le (.num 0) (.sub (.num 2) (.var 31)))) row68_428)) (.branch 60 (.branch 59 row68_134 (.leaf (.le (.num 0) (.add (.mulL 2 (.var 28)) (.var 29))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 28)) (.var 21)) (.var 19)) (.var 30))) (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 28)) (.var 21)) (.var 22)) (.var 31))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.mulL 2 (.var 1))) (.var 3)) (.var 6)) (.mulL 10 (.var 7))) (.var 8)) (.mulL 4 (.var 28))) (.num 0)))))))))
  (.step 39 (.sum 13 5 0xc18a08213982945e) (.step 46 (.step 51 (.step 28 (.step 30 (.step 38 (.step 45 (.sum 16 15 0x2c18c42014028432341e084c147a14002c142430341c405a646c2476403c) (.step 36 (.sum 18 17 0x640805008840e090c8941e050324048051e81c2c0c0e0384e090c1b41c04170346c091d8103c) (.step 49 (.step 41 (.sum 15 13 0x342628648130e060c7a782050c2029105a10c451da202203c) (.step 41 (.step 43 (.sum 15 13 0x342628648130e060c7a782050c202b105a10c451da202203c) (.step 43 (.step 57 (.sum 19 17 0x3c4081781c65098ca1a1740c198f43d0b0f01c0143e1e86140149002b1905a150c5181c8ca3b0a424) (.sum 16 15 0x842054267432204c0c0c1c7a2c10441a3430105c1862446c80723476603c)) (.sum 12 2 0x852856))) (.step 43 (.sum 15 13 0x342628648130e060c7a782050c202b105a10c451da202203c) (.step 43 (.sum 12 2 0x852856) (.sum 14 14 0x3009c26b0c884cc120c7a3041430614b0562171c6c51da03c))))) (.step 43 (.sum 12 3 0x856862c04) (.step 43 (.step 41 (.sum 12 3 0x852862c04) (.step 41 (.step 57 (.sum 19 17 0xcc7a328ed181c856301905a400ad401480a1f1e038328683d0c07a1619426148482f038ba063c408) (.sum 17 17 0x347a323b401c928d83062182e06131607810387219190c01858842682102106848103402)) (.sum 12 2 0x852856))) (.sum 16 15 0x2402140e4c26bc322c1e084c5048247a4430f056385c20627c6c4476803c)))))) (.sum 16 14 0x6408140224328412384c147a1c2c940030382430105c346c2476103c)) (.step 38 (.step 53 (.step 36 (.sum 17 17 0x2408121b03008781c4c1e06064012018f40c2c0c27050c02884cc1c0833051d84844203c) (.sum 15 18 0x160c64362804507921a084c409051e8a001414185050c1223206640d491db211603c)) (.sum 15 16 0xc8111060a012432109851e8e161400882890c1a21106640d451b123b2444)) (.sum 15 16 0x481090d86010c1e7824613063d0c2c880050c0a210c1c20cc51d9211203c))) (.step 30 (.step 45 (.sum 15 15 0x50632100c02886470786090c7a28005050a181c1c40b4d1b0a3b203c) (.step 53 (.sum 20 20 0x642010c0206c0e204320941e0d41216c7a23c00b70380ac1603c280343e084307a4464d05c7a0667a06a2d4761e4244d03c) (.sum 17 18 0x308107c023e0755099e864340c3e3d190b09800f43062211c16880cc806a22363d1d90888e03c))) (.step 38 (.step 53 (.step 36 (.sum 17 17 0x2408121b03008781c4c1e06064012018f40c2c0c27050c02884cc1c0833051d84844203c) (.sum 15 18 0x160c64362804507921a084c409051e8a001414185050c1223206640d491db211603c)) (.sum 15 16 0xc8111060a012432109851e8e161400882890c1a21106640d451b123b2444)) (.sum 15 16 0x481090d86010c1e7824613063d0c2c880050c0a210c1c20cc51d9211203c)))) (.step 29 (.sum 12 4 0x83ac40866c6c) (.step 44 (.step 30 (.step 28 (.sum 12 5 0x83a838c40866c6c) (.sum 18 21 0xe43607008342e31028a4322b0781c12071e8f400040e0343019100ac1c38160505c18198e46c391c03476a9088503c)) (.sum 16 19 0x84360c02142e440a3c1e0c120c7a303a5400143024403c1c30582066346c34701476e422503c)) (.step 30 (.step 52 (.step 60 (.sum 18 21 0x5418a90808402a10c8d41e25048a47a4d0004c1627050143e290c14440290714066a01a3c46c511b9407829091403c) (.sum 23 24 0x8108401d10d825a0105442e2a08148e10c888a0f0514120ae8f47e10001460b00dc2800c87c15d0c0542200ff41c0740b02a01991c0342e046c0e88e02b81e01e2120ae03c)) (.sum 22 21 0x1c4201690081a42e1a1028ec4320a9078684121d91e9ca03a5190005ec1607f0a00e43e0850c03444083017034066cb01a0ec4762310920c03c)) (.step 52 (.sum 15 17 0xc7a28ecd1b1034203c486c90c8a18242288407078e0e1418282830486011400) (.sum 22 22 0xfb10d84a4021490b94840a429079504341410485647ad080e9ee4000a30580dc280190f855430291100f841c290199500682b11d83c424fb108bec03c)))))) (.step 51 (.step 37 (.step 30 (.sum 17 20 0xa20421009281ca42652190b0781818a47a2a16270001834143e52182910940b8a066a23b290928095403c) (.step 38 (.step 53 (.step 36 (.sum 17 17 0x2408121b03008781c4c1e06064012018f40c2c0c27050c02884cc1c0833051d84844203c) (.sum 15 18 0x160c64362804507921a084c409051e8a001414185050c1223206640d491db211603c)) (.sum 15 16 0xc8111060a012432109851e8e161400882890c1a21106640d451b123b2444)) (.sum 15 16 0x481090d86010c1e7824613063d0c2c880050c0a210c1c20cc51d9211203c))) (.step 50 (.sum 12 2 0xc60864) (.step 50 (.step 30 (.step 38 (.sum 15 12 0x684c50c90261c0c18f4f040a18105c88bc2190a3b203c) (.step 28 (.step 42 (.sum 15 15 0x11021607542668642130e3d142c4070d0c0c2a105c30c891b1a3b403c) (.sum 14 14 0x9020c02303942650c8c7a30b1c0040e1430215146c51d903c)) (.sum 16 17 0xa4083402440e84266432084c347a2c2c34006038643054425066146c6476204a603c))) (.sum 16 19 0x4408a4362c022c0e64262c1e0c0c2c7a142c2400543024422c1c2066346c5476a422604aa03c)) (.step 50 (.step 30 (.sum 14 14 0x7009c0ed0994325031c7a300142850c105cc19246cd1da03c) (.sum 14 17 0x2436500940e9098c1e303147a3000c2850c0c1c619246c91da422812a03c)) (.step 40 (.step 60 (.step 38 (.step 30 (.sum 17 15 0x2300b084c84326e031c13068188c7a2e08130a10860d850402e251b228ed003c) (.sum 15 18 0x221b1c02884c5078e03104c281871e86080c2848605070c28346c68ed108a025403c)) (.step 30 (.step 42 (.step 49 (.sum 15 15 0x11021607542668642130e3d142c6860615082e186248dc51d903c603c) (.sum 14 14 0x9020c02303942650c94122130c7a30b1430618946e41e203c)) (.sum 14 13 0x24083008c0e509943231e8c2c7001430215146e41e203c)) (.sum 15 16 0x481090d86010c1e7824613063d0c2c880050c0a210c1c20cc51d9211203c))) (.step 30 (.sum 14 17 0x2436500a4263079412701947a9000c2850c0c1c614247081e2422812a03c) (.sum 16 19 0x4408a4362c022c0e64262c1e0c0c2c7a142c2400543024422c1c2066346c5476a422604aa03c))) (.step 40 (.step 30 (.sum 14 14 0x7009c0ed0994325031c7a300142850c3050417246cd1da03c) (.sum 14 17 0x2436500940e9098c1e303147a3000c2850c0c1c614246c91da422812a03c)) (.step 40 (.step 38 (.sum 14 10 0x300ac066130c0c31e941430a285051b1476) (.step 60 (.step 30 (.step 42 (.step 49 (.sum 15 15 0x11021607542668642130e3d142c6860615082e186248dc51d903c603c) (.sum 14 14 0x9020c02303942650c94122130c7a30b1430618946e41e203c)) (.sum 14 13 0x24083008c0e509943231e8c2c7001430215146e41e203c)) (.sum 15 16 0x481090d86010c1e7824613063d0c2c880050c0a210c1c20cc51d9211203c)) (.step 30 (.step 28 (.sum 18 22 0xa1021c4363f0093c0e9d09914321d078204c3f1e8a42c3f00110387d0c034421d0703066711c03476701e1c4225812ad03c) (.sum 16 17 0xa4083402440e84266432084c347a2c2c34006038643054425066146c6476204a603c)) (.sum 15 16 0x481090d86010c1e7824613063d0c2c880050c0a210c1c20cc51d9211203c)))) (.sum 12 4 0xc10850864c04)))))))) (.step 29 (.sum 12 4 0x83ac40866c6c) (.step 30 (.step 60 (.sum 16 17 0x84082c022c0e74265432140c2c7a242c103a1c0054301440105c1066546e5078b03c) (.step 37 (.sum 19 18 0x5a010440e28864150784a090f47a50074610003e0b02c2802834090f82a181e05c3c8ec5109280253203c) (.step 28 (.sum 12 5 0x83a838c40866c6c) (.step 44 (.step 36 (.step 50 (.sum 12 2 0xc60864) (.step 50 (.sum 15 16 0x486c3038a131432483c50320240c7a2861107082c086448e041e2211203c) (.step 50 (.sum 16 12 0xc7a1476146c1864104ea0480c282c1e7c1c2c0e0c0c0c02) (.sum 16 17 0x44361c021c0e3c1e1c0c80481c7a103a142814307c1c10583064447030786422303c)))) (.sum 16 16 0x64361c020c0e34263432241e141240481c7a2c003430305864703078c422603c)) (.step 58 (.sum 19 20 0x5a86c430081e0719434208245b1e8501d26c001e82c150a04a0d0343e0a860b51c2583a2d0783c848b5088c8251403c) (.step 21 (.step 41 (.step 40 (.sum 14 17 0x2436500a4263079412701947a9000c2850c0c1c614247081e2422812a03c) (.step 40 (.sum 14 14 0x7009c0ed0994325031c7a300142850c3050417246cd1da03c) (.step 40 (.sum 16 16 0x2402402a6412247a203a84000c161c28241a143040504052405880744078403c) (.sum 16 16 0x64182402402a247a203a44000c161c28241a143020504058807440782404403c)))) (.step 41 (.sum 16 18 0x441844362402402a44342412247a440020380c161c28241a1430c052447040784422404a) (.sum 16 15 0x44182402402a2412247a203a44000c161c2814302052405880744078403c))) (.sum 18 18 0x2d008940e140a844123d1e9403a750002c160b0a1041a090f8543078163c074781e1442429011e03c))))))) (.sum 15 15 0x110d86010c0e284c5078a1a0c7a40743000a18141c20b851da211403c))))))
  ⟨⟨⟨⟨⟨d3,⟨F0,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨⟨I,d0⟩,⟨b0,e4⟩⟩,⟨⟨d5,C⟩,⟨g5,p⟩⟩⟩⟩,⟨⟨⟨⟨a2,E⟩,⟨t,q⟩⟩,⟨⟨L,e5⟩,⟨W,c0⟩⟩⟩,⟨⟨⟨M,h⟩,⟨Q,a5⟩⟩,⟨⟨F,d4⟩,⟨c1,y⟩⟩⟩⟩⟩,⟨⟨⟨⟨g7,⟨l9,h9⟩⟩,⟨⟨t3,n1⟩,⟨b6,u⟩⟩⟩,⟨⟨⟨b4,e3⟩,⟨plusadv12,plusaug0⟩⟩,⟨⟨plusaug111,plusaug2⟩,⟨plusaug204,plusaug226⟩⟩⟩⟩,⟨⟨⟨⟨plusaug227,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩,⟨⟨plusboost63,pluscut6⟩,⟨pluscut7,pluscut8⟩⟩⟩,⟨⟨⟨plushirestU,plushirestX⟩,⟨plushirestZ,plusintD2⟩⟩,⟨⟨plusred,plusuu⟩,⟨plusux,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63haU (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha true (k+4*H) o l a g yy R T v fee):
 0≤2*k-2*l+a-(a%2)+10*i-b+4*fee:=by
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
 obtain ⟨a₀,a₁,a₂⟩:=det
 refine tree63haU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) (restU:=((uu)%4)) (restX:=((xr)%4)) (restZ:=((zz)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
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
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - previous;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - ;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHaU63

section UnitCompanionHb63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0≤ -i+e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (f6:0≤ k+2*i)
 (d4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (c0:0≤ -g∨0≤ -yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a8:0≤ -2*l+4*i+3*m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (D:0≤ 2+yy+v-g)
 (f9:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (g3:0≤ 2-rA)
 (d5:0≤ yy+v-g+rA)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (f5:0≤ -4-k+2*z∨0≤ k-2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (k5:0≤ -zz+rA∨0≤ -2+zz-rA)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (d3:0≤ -4-yy+g+rA∨0≤ yy-g-rA)
 (score62:0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (pluscut3:0≤ (-4)-(4*v-1*xr+rB)∨0≤ (4*v-1*xr+rB)-(0))
 (pluscut5:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (plusnnB:0≤ b)
 (plusnnI:0≤ i):
 0≤2*k-l-s+a-3*z+9*i+2*yy+H+v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_7 row68_4)) (.branch 4 row68_5 (.branch 5 row68_13 row68_10))) (.branch 9 (.branch 7 row68_94 (.branch 8 row68_2 row68_3)) (.branch 10 row68_33 (.branch 11 row68_26 row68_0)))) (.branch 18 (.branch 15 (.branch 13 row68_79 (.branch 14 row68_35 row68_80)) (.branch 16 row68_1 (.branch 17 row68_108 row68_15))) (.branch 21 (.branch 19 row68_123 (.branch 20 row68_95 row68_81)) (.branch 23 (.branch 22 row68_29 row68_14) (.branch 24 row68_22 row68_40))))) (.branch 37 (.branch 31 (.branch 28 (.branch 26 row68_28 (.branch 27 row68_37 row68_454)) (.branch 29 row68_60 (.branch 30 row68_181 row68_209))) (.branch 34 (.branch 32 row68_180 (.branch 33 row68_537 row68_21)) (.branch 35 row68_124 (.branch 36 row68_632 row68_455)))) (.branch 43 (.branch 40 (.branch 38 row68_635 (.branch 39 row68_398 row68_538)) (.branch 41 row68_817 (.branch 42 row68_54 row68_163))) (.branch 46 (.branch 44 row68_164 (.branch 45 row68_112 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.add (.sub (.mulL 4 (.var 13)) (.mulL 1 (.var 18))) (.var 23)))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 13)) (.mulL 1 (.var 18))) (.var 23)) (.num 0))))))) (.branch 48 (.branch 47 row68_604 row68_27) (.branch 49 row68_6 (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.sub (.mulL 2 (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.mulL 3 (.var 6))) (.mulL 9 (.var 7))) (.mulL 2 (.var 9))) (.var 11)) (.var 13)) (.num 0)))))))))
  (.step 35 (.sum 14 7 0x240650094622118c0c9179450) (.step 39 (.step 16 (.sum 16 15 0x343634063c0228204462304e1c0e0c3a3046343e2c04145ee4600c1a6416) (.step 18 (.sum 15 15 0x2090e1e6c069804c0826054c62809c5038a0e443e3808717aa304416) (.step 45 (.step 12 (.sum 12 4 0x81884ec3ec16) (.step 38 (.step 20 (.step 41 (.step 42 (.sum 14 14 0x7189c603178854214a04e90f8c3c408141c9059c0a9019c02) (.step 42 (.sum 12 4 0x84ec3e854c16) (.sum 16 16 0x30242c3cbc061c2c1c0a6c6240181c080c3a284c0c424054085a3c5e3460341a))) (.step 41 (.sum 15 12 0x1878d008810241468c45070c230c0440a4f17ae301c50) (.step 41 (.step 42 (.sum 14 13 0x1c62d180c5e615185230f102820950205070c0ef019c02) (.step 42 (.sum 12 4 0x84ec3e854c16) (.sum 16 16 0x30242c3cbc061c2c1c0a6c6240181c080c3a284c0c424054085a3c5e3460341a))) (.sum 13 8 0x60130298c4852a2f3181800c50)))) (.sum 17 13 0x141010121501868041c2c0e05020a128c4441c18264917828009450)) (.step 44 (.sum 15 17 0x10254879501b20110201854502a231401828386130621305810b4917b230141a) (.step 41 (.step 42 (.sum 14 14 0x7189c603178854214a04e90f8c3c408141c9059c0a9019c02) (.step 42 (.sum 12 4 0x84ec3e854c16) (.sum 16 13 0x2c3cbc0664026c6240180c3a084c0c424054085a3c5e9460341a))) (.step 41 (.sum 15 12 0x1878d008810241468c45070c230c0440a4f17ae301c50) (.step 41 (.step 42 (.step 20 (.sum 15 13 0x82518793018e01102020507188e07185230a8416062f4460) (.sum 16 14 0x10251c3cc4064c02302008284c62340e1c044852385410581c5eac60)) (.step 42 (.sum 12 4 0x84ec3e854c16) (.sum 16 13 0x2c3cbc0664026c6240180c3a084c0c424054085a3c5e9460341a))) (.sum 13 8 0x60130298c4852a2f3181800c50))))))) (.step 19 (.sum 15 11 0xd18be303c5e38a0611861e2026283850686023402) (.step 19 (.sum 16 16 0x341020241436143c140644021820540a4462804e841c843e4026145e1c1ad416) (.step 36 (.step 38 (.step 20 (.sum 19 18 0x186314845e070b48b140842603848038700f0b83616130281804c3f0793a0e0e41a3882c17041220316c02) (.sum 17 13 0x141010121501868041c2c0e05020a128c4441c18264917828009450)) (.step 41 (.step 20 (.sum 15 18 0x1812cc06c8048080a15140a205091886172c1e181c2120c2620263808216be304416) (.sum 17 22 0xe04a2c3ca6034f009a040142a7605060a1f8c4242e520f3013968382048621f20098f8083052102d0b17a48c1c416)) (.step 41 (.sum 15 12 0x1878d008810241468c45070c230c0440a4f17ae301c50) (.step 41 (.step 20 (.sum 15 18 0x1812cc06c8048080a15140a205091886172c1e181c2120c2620263808216be304416) (.step 42 (.sum 16 15 0x2025243cfc06840240200c2a08286462340e104c240458524854245efc60) (.step 42 (.sum 12 4 0x84ec3e854c16) (.sum 16 15 0x2025243cb406840240200c2a4c0a08286462104c240410523054245eb460)))) (.sum 13 8 0x60130298c4852a2f3181800c50))))) (.sum 18 19 0x11024910194402070a8dc0a4118944300f020640e090e940485d111402629010305a1117a0460310698416))))))) (.step 16 (.sum 16 14 0x34063c02282064144462304e1c0e34400c3a30462c04145ee4600c1a) (.step 18 (.step 46 (.step 41 (.step 43 (.sum 19 16 0xf04829018a201140206482803028a2311404e0681c51100c42301438220a444158122f6a460) (.step 43 (.step 44 (.sum 20 15 0x140240a43c364021e020364620a04e0a4402a84600c3812c040b0562d0582745e9f4600e450) (.step 19 (.sum 15 11 0xd18be303c5e38a0611861e2026283850686023402) (.step 19 (.sum 16 18 0x3406440218200c2a9414340a2462142e204e340e2440184630266058105c94600c1a3416) (.sum 15 15 0x2091a031c0230417050e051c62383c61386071c40304c701082c3460)))) (.sum 17 15 0xc091e80ca40250102d02948c4a04e52200d070308c0c3846027015828bd4460))) (.step 41 (.sum 15 12 0x1878d008810241468c45070c230c0440a4f17ae301c50) (.step 41 (.step 43 (.sum 16 14 0x8241c3cb4064c02302044144c62140e141c1c04485248561c5e9c60) (.step 43 (.step 44 (.sum 20 15 0x140240a43c364021e020364620a04e0a4402a84600c3812c040b0562d0582745e9f4600e450) (.step 19 (.sum 15 11 0xd18be303c5e38a0611861e2026283850686023402) (.step 19 (.sum 16 18 0x3406440218200c2a9414340a2462142e204e340e2440184630266058105c94600c1a3416) (.sum 15 15 0x2091a031c0230417050e051c62383c61386071c40304c701082c3460)))) (.sum 17 15 0xc091e80ca40250102d02948c4a04e52200d070308c0c3846027015828bd4460))) (.sum 13 8 0x60130298c4852a2f3181800c50)))) (.step 20 (.sum 18 18 0x1e092540650080542c47029e02851188a43050138d40e51100a41c0a11814381d010a05c0917ad460) (.step 41 (.sum 21 19 0x500917680c144023c0100650b087814258283c2310c90c0f009c5d40e3c2200e61180c87034404258290c8170188bd95460) (.step 41 (.sum 15 12 0x1878d008810241468c45070c230c0440a4f17ae301c50) (.step 41 (.sum 22 19 0x32024a6101843c023980802d42c1af028438284251885a430398138c940e39910011c3a0130e0f440421c1485a05c0b117a6c460) (.sum 13 8 0x60130298c4852a2f3181800c50)))))) (.step 46 (.sum 19 17 0x1202505878af00848100642a1c8285118862170404e0881c11100061d12846180b84b17a363007c50) (.step 37 (.sum 16 17 0x1025243cc4061c2c2412c41424224c0a6462b43234300c08b04eb04a305c245ea460) (.step 20 (.sum 20 19 0x46825104348cc064e4025a0200342c6dc0aaf0285a462064304a04e26c0e5a4407d41c04c381004a0605c0945e83c60) (.step 38 (.sum 17 13 0x141010121501868041c2c0e05020a128c4441c18264917828009450) (.step 44 (.sum 20 18 0x25462b44600945e0405c390581c04e3604c1c44004c3a044301942a30025180200441a0f4105140619c0484c02) (.step 41 (.sum 22 19 0xa024931018e60200e70b0d740a1540a0e64622090c0e604e405038e644002f0e00f04c16b010aa0521a41608205c05d17a53460) (.step 41 (.sum 15 12 0x1878d008810241468c45070c230c0440a4f17ae301c50) (.step 41 (.sum 21 19 0xa00963680c46c022a0100190b0528141d02834a310310c0a809c6f40e2a22002b0e89f8083a0521582c0301702a8bd06460) (.sum 13 8 0x60130298c4852a2f3181800c50)))))))))))))
  ⟨⟨⟨⟨⟨q,⟨K,p⟩⟩,⟨J,⟨c6,a9⟩⟩⟩,⟨⟨f6,⟨d4,A⟩⟩,⟨U,⟨V,x⟩⟩⟩⟩,⟨⟨⟨c0,⟨t,e2⟩⟩,⟨d0,⟨M,a8⟩⟩⟩,⟨⟨C,⟨n,b9⟩⟩,⟨⟨S,Q⟩,⟨c4,c3⟩⟩⟩⟩⟩,⟨⟨⟨⟨c1,⟨E,D⟩⟩,⟨f9,⟨d9,F⟩⟩⟩,⟨⟨g3,⟨d5,l6⟩⟩,⟨h3,⟨f5,e5⟩⟩⟩⟩,⟨⟨⟨k5,⟨g2,d3⟩⟩,⟨score62,⟨plusadv12,plusaug0⟩⟩⟩,⟨⟨plusaug2,⟨plusaug81,pluscut3⟩⟩,⟨⟨pluscut5,plusnnB⟩,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-l-s+a-3*(a%2)+9*i+2*yy+H+v:=by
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
 refine tree63hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionHb63
