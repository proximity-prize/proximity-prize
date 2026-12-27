import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree69QaRoot {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD Pay rem67:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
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
 (U:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (K:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (f1:0≤ -a+o+yy-R+g-zz)
 (f8:0≤ -xr∨0≤ -yr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (b5:0≤ -s∨0≤ -1+s)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (d8:0≤ -yy-g-rA∨0≤ -2+yy+g+rA)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusbs:0≤ i-b)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusred:0≤ -g∨0≤ -yy)
 (plusrhi:0≤ 2-rem67)
 (plusrr4:0≤ Pay-(0)∨0≤ (-2)-R+T)
 (plusrr6:0≤ Pay-(4)∨0≤ (2)-R+T)
 (plusrr8:0≤ Pay-(8)∨0≤ (6)-R+T)
 (plusv1:0≤ v-g+yy+rA):
 0≤4*k-4*s+1*a+2*d+1*o+21*i-8*b+4*yy+2*T+2*v+1*Pay:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rC) (.leaf rD)) (.branch 28 (.leaf Pay) (.leaf rem67))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 6))) (.branch 7 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.branch 13 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 9))))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17)))))))) (.branch 20 (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17)))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 15)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19))))))) (.branch 21 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 20))))) (.branch 22 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22))))))))) (.branch 34 (.branch 28 (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.neg (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 21)) (.var 22))) (.le (.num 0) (.add (.neg (.var 20)) (.var 22)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 1) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))) (.le (.num 0) (.add (.add (.sub (.mulL (-2) (.var 9)) (.mulL 2 (.var 10))) (.mulL 2 (.var 12))) (.mulL 2 (.var 15)))))) (.branch 27 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 23))))))) (.branch 31 (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 2)) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 23))))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.add (.add (.add (.neg (.num 2)) (.var 9)) (.var 15)) (.var 23))))) (.branch 33 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.var 4)) (.var 6)) (.mulL 7 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 12))))) (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.var 15) (.num 1)))))))))) (.branch 40 (.branch 37 (.branch 35 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 36 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.le (.num 0) (.sub (.var 7) (.var 8)))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.le (.num 0) (.sub (.add (.mulL 4 (.sub (.add (.add (.add (.var 15) (.var 3)) (.var 10)) (.var 4)) (.var 5))) (.mulL 2 (.add (.add (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 3)) (.var 16)) (.var 7)) (.num 1)))) (.var 17))))) (.branch 39 (.leaf (.le (.num 0) (.add (.add (.sub (.var 27) (.var 10)) (.var 12)) (.var 28)))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9)))))))) (.branch 43 (.branch 41 (.leaf (.le (.num 0) (.sub (.num 2) (.var 28)))) (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.var 27) (.num 0))) (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 10)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.sub (.var 27) (.num 4))) (.le (.num 0) (.add (.sub (.num 2) (.var 10)) (.var 12))))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.var 27) (.num 8))) (.le (.num 0) (.add (.sub (.num 6) (.var 10)) (.var 12))))) (.branch 45 (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 23)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.mulL 4 (.var 0)) (.mulL 4 (.var 2))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 21 (.var 7))) (.mulL 8 (.var 8))) (.mulL 4 (.var 9))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 1 (.var 27))) (.num 0)))))))))
  (.step 41 (.step 31 (.step 28 (.sum 20 16 0x1041e3e41807414280381e45a044343c03e0ec0e0ec0c12408bc4481e0523c4587841a1644028400) (.step 18 (.sum 12 2 0x824838) (.step 25 (.step 17 (.step 23 (.step 29 (.sum 20 20 0x8403a524140a03807c261e45a06c343c03e1e4041e40e0f02e0d4161e40c08c080a446bb4481e44c1e4503c4587841a0f440) (.sum 22 20 0x580e8aa41801508008c2612d16811c342580f8230320890100f40e0440b805c0881d1202244c089140290522591612c41a05d1001941c)) (.sum 22 19 0x12041806608812414067080074281d9168184343b00f8300320380b820408c411201c44c0711405a0523b1161d841a0e11000441c)) (.step 37 (.step 18 (.sum 20 17 0x1841e0c02418418010220441403c201745a044342e03e070320bc0ea84480a04a170522e4586841a04440) (.sum 16 13 0x441e402410230c20145a203e10320c0e8448204a10522458441a)) (.sum 21 20 0xba010250602b0460b4201fe2d025028208680b412072031fc0f86e065ce44805c2500d130068a03c8523fa2c3f90680e8802141c))) (.step 23 (.step 29 (.sum 20 20 0x8403a524140a03807c261e45a06c343c03e1e4041e40e0f02e0d4161e40c08c080a446bb4481e44c1e4503c4587841a0f440) (.sum 18 17 0x303a11078a41805098545a050d0a03e080c8440407038202e07032444814148a458610681440)) (.sum 20 18 0xc41e204180841402c20054281445a044342803e0a03209c0e0a02e024160240c9044814052284586441a04440))))) (.step 18 (.step 28 (.sum 20 14 0xfc14280381e45a784360443404c063c03e0cc161a408ac4481e0523c4581e44023c00) (.sum 12 2 0x824838)) (.step 18 (.step 23 (.sum 21 17 0x2241e190120890501984c3245a6421b01f0d0c807c324040c81705d058338113f448190291911606483421440) (.sum 20 17 0x1f41e64024384141942825c5ac8436054347d03e3202e2cc1611408f6448258524b4583241a164401941c)) (.step 25 (.step 17 (.step 37 (.sum 22 18 0x2e90792802408a0882641408b0805445a5410d8024342a00f8450320e9022244480501281444c051140400522a11603c440) (.step 39 (.sum 23 20 0x3e80400905009e100b445a5a086c0390281621a0114062d007c1dc0c815a0750c44801f0940f91310b02703e4500ec0a45a11600f22005041c) (.step 23 (.sum 20 20 0x3a41e60024098220e41409c20024261845a744364403e13032084040402e14408984480844c1404e08450100523045814440) (.sum 19 19 0x610794012048220c828130800a140a45a6086c700f840190202e108110112022260804e088a018148a22c08440)))) (.step 29 (.sum 16 18 0xe03a6024082294140c201c5a34361032240e241634086448144c145008523458341a3440) (.step 37 (.step 39 (.sum 16 14 0x441e402410230c20145a4436203e10320c0e8448204a404e10522458) (.step 43 (.sum 16 16 0x103a641e602408230c201c5a34361032140ec448204a144c145008563458341a) (.step 30 (.sum 18 17 0x583a090785022070507c5a070d02c0e3c0f02416d91207c4c1f14028563d161e41a0b0401c40) (.step 42 (.sum 16 13 0x441e402410230c20145a443610320c0e203c8448204a10542458) (.sum 15 14 0x101d141e4048408862d6436a07c305a224404e10a48150a2c1410))))) (.step 43 (.sum 20 20 0x803a0641e024020702201c201b45a3643606434090320ac0ec04480104a1244c1245009056364583641a064400641c02400) (.step 30 (.sum 18 17 0x583a090785022070507c5a070d02c0e3c0f02416d91207c4c1f14028563d161e41a0b0401c40) (.step 39 (.sum 23 20 0x3e80400905009e100b445a5a086c0390281621a0114062d007c1dc0c815a0750c44801f0940f91310b02703e4500ec0a45a11600f22005041c) (.step 42 (.sum 19 17 0x54020a0460b0807a2d3c43608814110d01209034061e064780f012236e448050943c150f22c0a41c) (.sum 15 14 0x101d141e4048408862d6436a07c305a224404e10a48150a2c1410)))))))) (.step 28 (.sum 20 14 0xfc14280381e45a784360443404c063c03e0cc161a408ac4481e0523c4581e44023c00) (.step 23 (.sum 18 18 0x6d07a802431050a038150987c5ac90da303e280c94404280b86c1611020a446a912078523d1604440) (.sum 17 16 0x320f3c090c8282c28162d510d9e07c50322817130584811044814291516048802c1c))))))) (.step 23 (.step 31 (.step 29 (.step 28 (.sum 20 20 0x5803a41414040380ac261545a0440a044342a03e2a4041540e1502e0c41637c0ca04481544c15450150522a4585441a22c10) (.sum 20 20 0x8403a524140a03807c261e45a06c343c03e1e4041e40e0f02e0d4161e40c08c080a446bb4481e44c1e4503c4587841a0f440)) (.step 24 (.sum 18 21 0x503a0907a8418500c1442a07098545a050d0a03e19011442c0c0b814160b032444815130545054148a4580b0401440) (.sum 18 22 0x100e94418180c01c2005098342815168140a050d0a03e11010642c080b81c0c0511a544815130545014148a458390686410))) (.step 18 (.step 28 (.step 29 (.sum 16 18 0xc03ab41440380c26145a44364406203e2404102e44164c0c8448144c1450105224584c10) (.sum 19 19 0x580e8c01c05c26168b4b10d80a05014342c07c5901058170341645819591205a260b450160a459161160817400)) (.sum 12 2 0x824838)) (.step 18 (.step 24 (.sum 15 20 0x283c809220c14146060d0a86130c5a286c9011a16102e182c70322240c4c18a0a148a2c1c10) (.step 33 (.step 28 (.step 29 (.sum 16 18 0xc03ab41440380c26145a44364406203e2404102e44164c0c8448144c1450105224584c10) (.sum 19 19 0x580e8c01c05c26168b4b10d80a05014342c07c5901058170341645819591205a260b450160a459161160817400)) (.sum 18 24 0x150088024190603414380c03c20100e01c261d0a0645a490d8140a050d0603e19010e42c0c0b85042b9120644c19140605231160ac10)) (.step 33 (.sum 16 19 0x4024403014200c262428145a4436203e2404442c102e1c0c10428448144c1450105224584c10) (.step 29 (.step 28 (.sum 16 18 0xc03ab41440380c26145a44364406203e2404102e44164c0c8448144c1450105224584c10) (.sum 17 18 0x1a074bc14501c0b098a8b544360e05070d1407ca404281713059788d9c482a2615140a0a4a458)) (.sum 18 22 0x100e860300708014260d0a0545a290d8140a050d04404190b0202e07030a0420511a544815130545014148a458110686410))))) (.sum 15 18 0xa0f2024483050506130c5a486c40f9202102e182c70322240c4c18a06148a2c1c10)))) (.step 18 (.step 28 (.step 29 (.step 31 (.sum 21 20 0x5901d20d05014070154281522d029028148685403e1a6070a80b83c82c46c0c9e2240a9130548a02a0522a22c2a1068248201541c) (.sum 17 19 0x780eb6828a0380a1409169086ca406201f03038405ca416460641120489824501029111610820141c)) (.step 31 (.sum 19 20 0x2c074dd060781c05c28168b409028121a1603e1605c19058720654448168982d14058291645858834390402e0e0d400) (.sum 19 20 0x2c0742d060781c05c28168b4b10d81205024342c07c2c0b8320b0e40ca88902d1305a280b0522c8b0390402e0e0d400))) (.sum 12 2 0x824838)) (.step 18 (.step 31 (.step 29 (.step 28 (.sum 21 20 0x5901d20d05014070154281522d029028148685403e1a6070a80b83c82c46c0c9e2240a9130548a02a0522a22c2a1068248201541c) (.sum 17 12 0xa01d3009208280c20401c0d0a0381c602e320b211118834241c)) (.sum 19 20 0xc074c90603a0a02c200a850291681205024342807c280b8320b02c0c0488d2912052260a450140a451161420d0a410)) (.sum 19 20 0x340486705036100d4281c8b5490d8060501c346c07c680b8860b0c40c0188dab12072260e450180a471160fe0801440)) (.sum 15 18 0xa0f4024e8309050a140c5a286c80b8e0b140c88903130628385228b05068a08141c)))))
  ⟨⟨⟨⟨⟨vb65,I⟩,⟨f,⟨d6,h2⟩⟩⟩,⟨⟨c6,⟨h0,f0⟩⟩,⟨r,⟨d3,a0⟩⟩⟩⟩,⟨⟨⟨h,⟨M,q⟩⟩,⟨u,⟨F,a9⟩⟩⟩,⟨⟨U,⟨K,b6⟩⟩,⟨b9,⟨b0,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f8,a6⟩,⟨e1,⟨d1,c2⟩⟩⟩,⟨⟨b5,⟨A,f5⟩⟩,⟨d8,⟨score62,plusaug2⟩⟩⟩⟩,⟨⟨⟨plusaug26,⟨plusaug29,plusbs⟩⟩,⟨plusqrr,⟨plusrcap,plusred⟩⟩⟩,⟨⟨plusrhi,⟨plusrr4,plusrr6⟩⟩,⟨plusrr8,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69QaRoot (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay):
 0≤4*k-4*s+1*a+2*d+1*o+21*i-8*b+4*yy+2*T+2*v+1*Pay:=by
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
 refine tree69QaRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - rootLoc;omega
 ·clear * - red;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
