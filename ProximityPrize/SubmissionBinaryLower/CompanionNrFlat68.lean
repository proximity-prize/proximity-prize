import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68Part4
set_option Elab.async false
set_option linter.all false
private abbrev _zz5 {a b c d e:Prop}(x:a)(y:b)(z:c)(w:d)(u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop}(x:a)(y:b)(z:c)(w:d)(u:e)(v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop}(x:a)(y:b)(z:c)(w:d)(u:e)(v:f)(q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop}(x:a)(y:b)(z:c)(w:d)(u:e)(v:f)(q:g)(r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section UnitCompanionNrFlat68Part5
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
theorem uDpR {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b0:0<= g₁)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(f:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-uu)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZOL k o R)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(y:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubg:bZb e g₁ o d)(ucf:bZZ g)(ucd:bZZ d)(ucA:bZn s)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(t:0<= 0-(P-d))(ae:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(h:bZBF R T)(ab:bZBV R T)(ac:bZCZ R T)(ad:bZDM R T)(aa:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz g₁ zd P rA rB)
   jFDo
    (jP 19 (jP 43 (wDC 0x5484a08b00f022c0061430618084a1e0c306b80fe81fd0ad0f1b3a9f86bd273) (wDf 0x32380e0e5a2b206430184d9d4fabd73)) (jP 19 (wEe 0x6df378545e7f1f83d08251287c1617e3e3b0e8301e650eb3d9efc09f) (jP 43 (jD 1467285 0x366123636e04148db8c0af1bc172505445b3088de1076c29c056aa40e8cea743702fe62c09f) (jP 40 (wCN 0x32380e0e5f4792406103a9f428d333) (jP 38 (wDD 0x109af440010c90c4e0484c26810984d026632f065e870534260422032f9d11d9f089e8025ee8409f) (jP 39 (wGB 0x32380e0e40d00d09d1d11c1a73abf424a04e0372a33) (jP 39 (wB2 0xa88ea90835530342d0043b004450193b0ec62d47aea2d8eb7748891e683bc097f3409f) (wBa 0x4627ad168e6170985c16a3060305a21c37029b98ecf497408a09604bcac09f))))))))
    (_zz8 (_zz5 M U W a0 j) (_zz6 N d4 Q e2 b0 b3) (_zz5 a1 x p s3 L) (_zz6 f a3 b8 c b4 b7) (_zz5 b2 B J r C) (_zz6 K c0 F d2 e0 n2) (_zz6 e9 m4 y ubT ubU ub5) (_zz6 ubg ucA ucE t h aa))
    (by decide +kernel)
 .exact uDpQ M U a4 W d9 a0 j d1 N d4 Q w e2 b0 b3 a1 n x p s3 L f a3 b8 I c b4 c7 b7 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 e0 j8 n2 e9 r9 g5 r7 m4 y ubc ugU ubT ubU ubW ub5 ubg ucf ucd ucA ubZ ucE t ae uce ubb h ab ac ad aa
set_option maxHeartbeats 14000000 in
theorem uDpT {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ag:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-uu)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(f:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZr k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ah:bZAS k l s a d o z i b P R v yy)(ab:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucf:bZZ g)(ucd:bZZ d)(ucA:bZn s)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(t:0<= 0-(P-d))(aa:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(h:bZBF R T)(ad:bZBV R T)(ae:bZCZ R T)(af:bZDM R T)(ac:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpP M j4 U W d9 j N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ag c5 p s3 L d6 a3 b8 I a5 c b4 b7 b2 B J a8 c8 r n3 a2 C K c0 F d2 e0 j8 f e9 q2 r9 g5 q4 r7 m4 ah ab ubT ubU ubW ub5 ubk ubg ucO ucA ubZ t aa ubb udd h ac
 .exact uDpR M U a4 W d9 a0 j d1 N d4 Q w e2 b0 b3 a1 n x p s3 L d6 a3 b8 I c b4 c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 e0 j8 f e9 r9 g5 r7 m4 ab ubc ugU ubT ubU ubW ub5 ubg ucf ucd ucA ubZ ucE t aa uce ubb h ad ae af ac
private def bKA:=tree85 jP (fun i=>[jGAJM,jGAJN].getD i jGAJM) (fun i=>[(wJa),(wGp),(wAc),(wLa),(wA),(wBD),(wLV),(wLn),(wC3),(wBS),(wDs),(wAA),(wBc),(wAw),(wAu),(wDc),(wPL),(wMm)].getD i (wJa)) (wJa) 6 1 5
set_option maxHeartbeats 14000000 in
theorem uDpU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(x:0<= a)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(r:bZF3 a o yy R g zz)(n3:0<= xr)(c4:bZAR xr yr)(C:0<= yr-uu)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(t:bZAS k l s a d o z i b P R v yy)(n:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubg:bZb e g₁ o d)(ueA:bZS o)(ucA:bZn s)(ucE:bZAO R g₁)(h:0<= (P-d)-(2))(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(f:0<= 0-(R-T))(q:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDp
  (bKA 0x333468770d19a6d889ee8229c1ef8d043be0434889a2056a8673697807e812cd9911cdac737a41c0c7ab781ae29c7b264c9910286486182382630f01803158dc813110082c031858e73ff67c0dc10bc8770fe15530f10640313f8554aa59f061210e33831c4fe628315065fc9e8612108d821c4fe880c5417771805c6c8e1920f8cf838c84bbc89c38c0c0921e3a5f678de08790d1bd50b02ce300cf48de57997ecbf17b1a7b0c7f0a72d185c5b04d0db39bd43031e3f05fbd8057892ce345806768bc9e7b158ec1a056016c6fe6c5fc18160f3b8ec737cb818f7e3e7b015e21a3b3107910c3560c70a3805c2ae09106b80ac01087f066e80a814243cc0220a31cffd7bc6b7d094bfb373468201f8e9801e172f08c34715006c1428170982c013393f2b18fe22f41babaad0e1a3984c3e1f01947c3cc98152021311f9c9fc30606883b1cc87ea1b278d1601dde4f3f9fc1ed23107c2fc7c2a350d8f89e45128dc72fd03e031efe080578848fa3c2a4403bdcae7b119cec1a1962119e361438d86c76029cb919e71f91f1674de817c0c7a1e19e05789c7ea280777275532632d1bf34799461cec74713a5ba5e031efcd015e1a9b89e16009121ac2828498a14906397f240b15909a8505f0dd06803138c1cc803bf9781139b81808f61830210e7167ce47b304ab40cf8663ed1a679585043e09583c0310c313641908c42620700c271ccfdb89d8afd06e2ea28067717273f3f076a5be5996634618306a5c0c73beb5e031ef81ae1c07904439038c704e5c2b8090aa000b8602e73bfaedbd0540e2f)
  (_zz8 (_zz7 M U a4 W d9 x j) (_zz8 N d4 a9 Q w e2 b9 b0) (_zz8 b1 b3 a1 p s3 L d6 a3) (_zz8 b8 I a5 c b4 c7 b7 B) (_zz8 J r n3 c4 C K c0 F) (_zz8 d2 e0 j8 e9 r9 g5 r7 m4) (_zz8 t n ubT ubU ubW ub5 ubg ueA) (_zz8 ucA ucE h uce ubb udd f q))
  (by decide +kernel)
private def bKB:=tree85 jP (fun i=>[jGAJO,jGPh,jGAJP,jGAJQ,jGIU,jGAJR,jGAJS,jGPi,jGDC,jGAJT,jGPj,jGAJU].getD i jGAJO) (fun i=>[(wLS),(wAb),(wFu),(wDr),(wAU),(wCi),((fun t=>jD (t%268435456) (t >>> 28))),(wDA),(wC),(wBp),(wBQ),(wA5),(wJ5),(wGZ),(wU),(wAW),(wAA),(wBx),(wB1),(wBl),(wGT),(wAT),(wF3),(wDi),(wW),(wAF),(wHs),(wIO),(wBn),(wBA),(wCZ),(wIy)].getD i (wLS)) (wLS) 6 4 5
set_option maxHeartbeats 14000000 in
theorem uDpV {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(t:0<= zd)(aa:0<= d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(x:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(C:0<= yr-uu)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ab:bZAS k l s a d o z i b P R v yy)(n:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:bZn s)(ucE:bZAO R g₁)(h:0<= (P-d)-(2))(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(f:0<= 0-(R-T))(q:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain n3|n3:=n3
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDq
    (jP 43 (bKB 0x352ac4d1a1add05d69cbfe3ed90a8271f68ad1a1211f716f8acde4f00ae438d351b279279481cb688739fd7b6c021ece06b878dec1829354874c2a601b249871400c09302a0572c3441a200f1308872ce7fef0a9d0b9617aa2d0a8950fb11b2374510e201b05102c0b0f0e20e2019e4dc447ce7ff1f2c6861e1b045f2a203fac48cb940bc2bca4836405c25028fc3483481682a28af109f39ff2c4b2a11f84bf128a88cee2e068d3264386ceec7f591707c721f00ae2479b5e1fd9657d0a39dcc64d6057dfc0d70edbd6a810e00e21c03422e805003a5faef5e82167a776e64c99321dafe8190217f94b0f0e08b060c8a159e015ce49707229829dc1308be14e2e3706a1ca9e58391f400fe9605797cb2530057890aea4458b8971ee01c3b8170868801b863e1f8240c80a428325c478601c8f6cfc00afc7c6f14002be2727bb0658150dc04a3d2805f61cb9f2e0c01f922aaf94280d99608171d0a9d0eb40afbe0fb2a05787a7f99830654ac1f8c3973e0973c3892c04734a2f9428037394bc9a4e4f29b53aae815e5f2d346902bc040ce644f37a9100beb0b95cee0f1b85c4e011cd2a3e5028029969ab97c4d2727ccc9e992057c7c97d1a40af134bf8705510dcb60290b0148196a42bc10c04c24c184639bf821910557e83327450286472f03080fc2e0318d4d964130988084c737ed6193d65e8331f15a34807e3a580385cac230d1c7401b050a05c41b031caf95907eb17a0d05f1722221a988e1239e46172817a0f770ce80bdc13a03e888e2728e3fd1a8e0b8e37823c45e43bb9395513c3cd245c00c03bd140c683022c9808f224a09826a17395ebc6940af85a0e47) (bKB 0x1a34bb0245d94ed63adde5778106541818634181be23081866002254eb47007e610312070830e6a619d4f4e808784bc0d717bff06ad1c950c0ced8fe6879799fa3f1ece7c57f0dcbb871f43b38fe4023c9815f7f3805787def2b264c990ed7f40c810bf0f0e19955b220812e570c71ff25b30ca831deb120812970871ff15c832a0b73aa568229129600919c9f80071e0c6fbac3072e04ac2c046366ce412132002473ff2c0339c0df216ebaa804e19c6261261ce14e02654c13ec9103230121261a6ce3fe80c502265f609c399510f3d1299c2e7b08a8af850280361a61e0710a9ccff0d6d6f80f8cad43427268c260f90220e40182811c2840770f41e80704602821828e737ff02af2efa0fb1c1d4ab15ba2c033bc9e7f2f83da4620f8df8f8546a1b1f13d0a1d1cef40f80afbf82015e1fdfe2e465134033b39339935865126b0ce264011c94c13599b7066e3047042d519c72c97471fdc1a6bb4a719e02be6de129815e305b9a4c1165bc0985300017c2f80f35226c1a501c0b50c84df395fd7221d52d0735f40914628e791e1ad326348d2392f3afe7eee06bc26a7c03202e1824361de15e01e12e12e0169520d460780b843d8ea7ebf398ede1f41ecf9c0786533e17c0284f09e01d26830705809a87224fce7ff63a5db67d0712e2f))
    (_zz8 (_zz7 M U a4 W d9 j N) (_zz8 d4 a9 Q w e2 b9 b0 b1) (_zz7 b3 t aa p s3 L d6) (_zz8 x b8 I a5 c b4 b7 b2) (_zz7 B J r n3 C K c0) (_zz8 F d2 e0 j8 e9 g5 r7 m4) (_zz7 n ubT ubU ubW ub5 ubg ucO) (_zz8 ueA ucA h uce ubb udd f q))
    (by decide +kernel)
 .exact uDpU M U a4 W d9 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 t p s3 L d6 x b8 I a5 c b4 c7 b7 B J r n3 c4 C K c0 F d2 e0 j8 e9 r9 g5 r7 m4 ab n ubT ubU ubW ub5 ubg ueA ucA ucE h uce ubb udd f q
set_option maxHeartbeats 14000000 in
theorem uDpW {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(ab:0<= d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(C:0<= yr-uu)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ac:bZAS k l s a d o z i b P R v yy)(t:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucd:bZZ d)(ucA:bZn s)(ucE:bZAO R g₁)(h:0<= (P-d)-(2))(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(f:bZBF R T)(aa:bZBV R T)(x:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpV M U a4 W d9 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 ab p s3 L d6 a3 b8 I a5 c b4 c7 b7 b2 B J r n3 c4 C K c0 F d2 e0 j8 e9 r9 g5 r7 m4 ac t ubT ubU ubW ub5 ubg ucO ueA ucA ucE h uce ubb udd f x
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDr
    (jP 20 (wLP 0x51a9038f62564191818db3d7f5814f) (jP 20 (jD 660367 0xbee1388e47000ee35cd6c300f87ac0a7) (jP 44 (jP 28 (jP 39 (wAY 0x1424044a513100a202140030543005417130f270189e02995c6673abe5f442b278f814f) (jP 45 (wDe 0x5151a040890e141831279cf026788f16ce979607a4acf7814f) (wDA 0x4aae4c6c1851614394007f74324e0ca410939c3a5c81f01fc9807f7c0a7))) (jP 16 (wDv 0xf17bc5ebca72558a61a8d61a87e2a803f4e4a6497837c4e6740284af4ac9d3e7f80fe75807f7fb4e4087) (jP 39 (wCx 0x141420f96a0b82a894c149290a66ad4506ba299ba25c090f10ea753e2e00aff401ffdec50087) (jP 48 (wAE 0x2713b9ccc33e19f24f8a7c13e34b28902bba3f8e7c00e2aa04a539fe7e34fe8aea9f3f7f312010f) (wBZ 0x3e57d538bb24e9fc1f93f0fe72d4904c71fce39ff32aa0ea9cfe3ccff80fe5fc03fbfec90087))))) (jP 16 (jP 28 (wC3 0x20a41c49eb49a398fc661f0990d9814aae0b04519199bc757f403f9c01ff7b60087) (jD 1204889 0x1e5ef2f47fdc8027caaca635358d47e55007d395349786f939ba02895e75b56407e75807eff007a72043)) (jP 19 (jP 28 (wF8 0x5292d024248e28619200fed781aa008f3abc901ff007f783c09f) (wBZ 0x3e23c2faa717649d3f83f27e1fce5a92098e3f9c73fe6554ea73aa03f97f00feff83fe890087)) (jP 19 (jD 1340057 0x192cc1155d123009923498ce897b9c12f0b96600fc20bae3fea94a429267d843a99f102fc8f10bd08043) (jP 28 (wGC 0xc965f2999c2607238bc4e0f0791dac8f0d92c065f0b0ea75501fde00fefc5bab0087) (wB2 0x132ac8bf2782e2a92e9784e5387e72a9726f3bc8b0ccd513a9d7901fcaf00ff1f14da2e4087))))))))
    (_zz8 (_zz6 M U a4 W a0 j) (_zz6 N d4 Q e2 b0 b3) (_zz6 a1 n p L d6 a3) (_zz7 b8 I c b4 c7 b7 b2) (_zz6 B J r c4 C q) (_zz6 K c0 F d2 e0 e9) (_zz6 r9 g5 r7 m4 t ubT) (_zz7 ubU ubW ucd h f aa x))
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpX {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ab:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-uu)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZr k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ad:bZAS k l s a d o z i b P R v yy)(aa:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucf:bZZ g)(ueA:bZS o)(ucd:bZZ d)(ucA:bZn s)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(f:bZCK P d)(ag:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(h:bZBF R T)(t:bZBV R T)(ae:bZCZ R T)(af:bZDM R T)(ac:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpT M j4 U a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ab c5 p s3 L d6 a3 b8 I a5 c b4 c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 e0 j8 n2 e9 q2 r9 g5 q4 r7 m4 ad aa ubc ugU ubT ubU ubW ub5 ubk ubg ucO ucf ucd ucA ubZ ucE f ag uce ubb udd h t ae af ac
 .exact uDpW M U a4 W d9 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n ab p s3 L d6 a3 b8 I a5 c b4 c7 b7 b2 B J r n3 c4 C q K c0 F d2 e0 j8 e9 r9 g5 r7 m4 ad aa ubT ubU ubW ub5 ubg ucO ueA ucd ucA ucE f uce ubb udd h t ac
private def bKC:=tree85 jP (fun i=>[jGJX,jGAJV,jGct,jGAJW,jGcu,jGAJX,jGAJY].getD i jGJX) (fun i=>[(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wAu),(wDY),(wTC),(wAB),(wOF),(wAc),(wKC),(wFj),(wLV),(wC),(wE),(wDP),(wAt),(wDy),(wGy),(wI0),(wJJ),(wBQ),(wAn),(wDv),(wHM),(wAO),(wAW),(wBB),(wBe),(wAL),(wK9),(wNU),(wAM)].getD i (wA)) (wA) 7 3 5
set_option maxHeartbeats 14000000 in
theorem uDpY {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(w:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:0<= xr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:0<= -d+2*g₁-P)(g5:bZDx k o i T)(q4:bZG0 k o yy R g rA)(r7:bZLW k o T g₁)(m4:bZIW a o T g₁ rB)(ab:bZAS k l s a d o z i b P R v yy)(t:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ueA:bZS o)(ucA:0<= (s)-(1))(ucE:bZOI R g₁)(h:bZCK P d)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(f:bZBF R T)(aa:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDs
  (jP 20 (bKC 0x6464d8606060604523411367320488449102d31ec497338a637803f790e09d220f4d315fce57ac40e75e44bade014e2857c0562fcfc82c3df1070bc8a483ee27907b90a7c674253e34e14e04190ac719e37a129fb277020f381ffe8737039f81e036031e2ed3c054b0fd0600303ec9fbf3fa3cbe0f4f9fc5e456d091cac7e8302fb792c727a8073d7c235e805387f3e46c1e013d4493c63c94423d30c52c70c584494111058e7d96b1c340538f2970891c9ef4c0e7dbe11f818e2acbbf3f19041c88235006660c9909c880bbc121a0b53020b8705c141610a7182982c18c2620182e11fe708bb1ca78e07e9a918cdc8dee40a6a0d71e5f012e4b273993c42432f0267b267999923d88e2f732e612679d2822cc69402676c38f8e07d5004728d81cf1b3847014e30c39e65df013c86c85132910d84f32b0f73f717b2336ff1c915c1f741303974f66ce381cfcc047f701cf75f3fc0538b4fef8f900fcfc16e6cccb8211961ad2305309212ac0504a03c368731bffa5d07905ef8ab24d40e9dda924663ce7080080008170ee09cf2e537f8160ac03805c8ae387f124095825fdff9105bcc0c0c0c31da0ca0c30600c678949142029170037ffd3818a02e2f0f906180c04afbd3a202bdcdd95494cb56fbd0e651872b0d1bfe952968107be3cf405386aaf4010a389f83f406a7a02bdcdd95494cb4b4afce651872b0d1bfe953811fbe3cf40538668ed85c5ccc2f088d61da4c1138a42ab0282a0785c06864e727e97cab0cb889e81c1fa9ca3587609889b949b28046694d30282a0387a14de0334e0fc913d2fc34c2d088cda08a6efcfd55b87719e29c55845114428f8160ac0b80eb2fc0289c0fdc050ec3e47c25f114682117d56e1dc678a71561144510a3e0582b02e03ac570be0144e07d4430f91f097c451a0845e17e7e807a26270138038809c64f136009a3bc0b615b05b81c8e37d7804e015047993f9df91009db86322b015d49b3366d755729922ee298da293614814f0a58bb9c1e5bc33166ae2c6701cf26e177029c511f4949142029170037ffc0948a02e2f00dcd4942ccf0f101ce4c1453d87065c713a7049e7819e018271a1607e3b41900c0e4d) (bKC 0x32327e7e6ec96d846355b8085ad6f007036f07dc7f70bec4ab30a8271713000b60fb8408030580111821c0fa91fe403bf0cb41500a78c1ee5c5c7000ce063123022ae12e90235e07235e1467462a247cc5bec6868c9b8cae9ff99ed9e6fdc66c0516f814e2abfc80773a842e7713a207a40c03f0b607ee581670b039dc4fb842e02f9c0e93c12f2de6b3a2b205389dde33012e3f227a0bc0042cf0c39e1c58646760c8c71943002c30e30f0cc843d1986e91c0f0c025f36671a419014e2d73b764f61fe7681d03e03752d0fe2fc07f99fe3f8a7312143c5f01e03fe3f1966703fd3a5a077eff424053c51df6c30303030c76832830c180319e004c6470f824f81c16b8182c1622a19337ff84a3e5724502dd78bf3f23148b0ec123d039160c0a0a82b2627381f822dc8302072a0619e5c5c44e4468c38c12cf600082c459ec0882880b87486639c0f92476e4f6174c58a81fe3a9ca3587609889b949b28046694d30282a0387a14de066ce07d5f452fc34c39e88cda08a6f55b87745a02c290510a3e0582b02e03ec570c96703e72107c8f84be29281dbbc3f41800c0f99e1e2039c9828a7b0e0cb8f4f9e13818e018271a1487d56e1dd1680b0a414428f8160ac0b80fb13c03844b393f41f23e02f8e4a076ef00dd9a6ec3d100421e8a0a0604140c4c23d9bff8a5105003f90320f680204b261e079ea2de0b783ee1fb825a59b86ec00f851c197835ce093064c15b516486636723e49a0db72b9c91ca0a17e61a70817098646fffd3610280c5be3b41900c0e29))
  (_zz8 (_zz8 U W d9 j N d4 a9 Q) (_zz8 e2 b9 b0 b1 a1 n x w) (_zz8 c5 p s3 L d6 a3 b8 I) (_zz8 a5 c b4 b7 b2 B a8 ⟨c8,r⟩) (_zz8 n3 a2 C q c0 F d7 d2) (_zz8 e0 j8 n2 e9 r9 g5 q4 ⟨r7,m4⟩) (_zz8 ab t ubT ubU ubW ub5 ubk ubg) (_zz8 ueA ucA ucE h uce ubb udd ⟨f,aa⟩))
  (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[jGPk,jGAJZ,jGAJa].getD i jGPk) (fun i=>[(wAd),(wCe),(wAl),(wCw),(wAB),(wAt),(wBr),(wBm),(wDI),(wPF),(wLV),(wGp),(wH6),(wAe),(wCq),(wFh),(wCr),(wFW),(wE),((fun t=>jD (t%268435456) (t >>> 28))),(wEv),(wZ),(wIE),(wIy),(wVm),(wGr),(wCO)].getD i (wAd)) (wAd) 6 2 5
set_option maxHeartbeats 14000000 in
theorem uDpZ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(w:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:0<= -d+2*g₁-P)(g5:bZDx k o i T)(q4:bZG0 k o yy R g rA)(r7:bZLW k o T g₁)(m4:bZIW a o T g₁ rB)(ab:bZAS k l s a d o z i b P R v yy)(t:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:0<= (s)-(1))(ucE:bZOI R g₁)(h:bZCK P d)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(f:bZBF R T)(aa:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain n3|n3:=n3
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDt
    (bKD 0x6e6cdbb208d24404b41013e0d3029911c50358161588a933d34d341b8e2fb4c0ffe9c0df883aeb0844ee44511148b145bb05c7b0444b007e90220dd360c6709c895e1b0e278ce4e06fe664802dc4ccff1e15d004f556295c67a88842e8a33d431d89a13426084c5099109520a27ec65a59aacaf59c04f84e389f7884633e12037f28bc3f602dc6ac764804f276e81a50193ce21d006e083886e2839836a8e89aa2f219fa164f3d7610de389f5608ecca0b037e4f386a80b717efcc51c8f98c49de5e4bcc49df8abe079e4abe18c7cd3a08556483e7e471c02bb191e7ce2753b8c7339481bf3bf82ab02dc60b758c55f05cd4e47fb7882c09d7ece5c3b3468d1a60e41a41b63a0192f49f05c6709d1708625678601804863f0c62713f21a4c1c1d33c0bb18c6c1dd38804f0f808fcbb29e14eb234d2f9c38436f953c1a4e27a4a70eb175035cbe0b6cd205b80819cb09b3f22025dc9d95094cb56fdd09a9cac34713a8e828004b035ef8f3d016e1bafb468d1a60e41a41b63a0192e93e4384e328842985a1684be970ac0d1c4fb84a027839f4be04d1eac1c0bc9f21c27194e42994c2348b422fa5c2a780d2713ee129c0eb060f45f0134669b0811f22025dc9d95094cb4b4afe9a9cac34713b928004b035ef8f3d016e1aabf8f129a0187818498314945609c0484912a57ce27e0d70603baaf619438c027ba993a18797837daac1fe954047578ab836936db2ff9c4e2d6771011a9035d5e06f890ff1620290e278c6021c8fb8ac0fcb60e3baf0f558988ea72e499b1ab826c4f20792c508f3c3942e82ea31af01cb857866c73613cf389e916b5c204df5e601ffd46879e05bc616f308e2e411e62ccc4ecb3089d84ee0186615fb104038010e63cc29dce2797f441613bc067d0cf01ff7ed13b816f1699fb72404bb93b2a12996adfba1cca30e561a385d2951d051f01af7e680b70dd7d5012ee4eca84a65a5a57f7328c395868e174a5c947c06bdf9a02dc3557403f93a4fbca7c1998f24e0868dda4be13c4598b3c164a0e50e723d591f035d7c0df1113c522c6cdbe3009e7f4ec5b8478eefc25c2b9971e25609850dc1fd905f7e55e1c707df822f7f04d004b8908e3d25ec42a0698031707b85ee09e94b8317823e36286161dc87d2383f6f73305eea9c85e1b124261fb26422cb3784730836053c2a7826f28641c0821c81231683e18d831b04121d3c32e79c8fd1dba0f8591e2aeac2a9be97b0a69a43680d0520602685870cc1982471ec34f9c8fe4f7870dcc445b0785e49d2064012c04f113e1d02611c5ef84d6198293034444f1bc723ed1df7c29f11c382422938b66c4804f4fd44370b52320c2304fa4b89c8567d53ea5063a41898a732c723c240dfefc7cd2012e258f992e218260181e17826500e465af0c82e1218ac327391f33dd7908c6090742e2d9b0da77c68213d068022c1d614103797dc02e1f7037842c01e30625daafc41006f117807c723fc006fe9fc6f80978b41ec990927c8812050385d0e030c897c05c1c1e09b1f1ccfa9ddf0a7317906c0e249f22048140e174380c3225f0170707826c7c733f4777c29cc5e41b039390540e174380c3a25f030383c136046020f1ccfa9ddf09f317906a0e251)
    (_zz8 (_zz8 U W d9 j N d4 a9 Q) (_zz8 e2 f3 b9 b0 b1 b3 a1 n) (_zz8 x w c5 p s3 L d6 a3) (_zz8 b8 I a5 c b4 b7 b2 B) (_zz8 c8 r n3 C q K c0 F) (_zz8 d7 d2 e0 j8 e9 r9 g5 q4) (_zz8 r7 m4 ab t ubT ubU ubW ub5) (_zz8 ucO ueA ucA h ubb udd f aa))
    (by decide +kernel)
 .exact uDpY U W d9 j N d4 a9 Q e2 b9 b0 b1 a1 n x w c5 p s3 L d6 a3 b8 I a5 c b4 b7 b2 B a8 c8 r n3 a2 C q c0 F d7 d2 e0 j8 n2 e9 r9 g5 q4 r7 m4 ab t ubT ubU ubW ub5 ubk ubg ueA ucA ucE h uce ubb udd f aa
private def bKE:=tree85 jP (fun i=>[jGAJb,jGAJc,jGcv,jGAJd,jGAJe].getD i jGAJb) (fun i=>[(wDm),(wHT),(wAh),(wAT),(wZ),(wA),(wB5),(wC1),(wD4),(wBn),(wA7),(wA5),(wbl),(wBe),(wKp),(wB2),(wAl),(wAd),(wAp),((fun t=>jD (t%268435456) (t >>> 28))),(wA1),(wHW),(wM),(wPJ),(wAM),(wCP),(wKL),(wBD)].getD i (wDm)) (wDm) 6 3 5
set_option maxHeartbeats 14000000 in
theorem uDpa {k l s a d o z i b yy R H v g e m π₀ xr yr zz y g₁ zd P rA:ℤ}(M:0<= i)(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b1:bZBk a o i y)(b3:0<= g)(w:0<= zd)(n:0<= yy)(x:0<= -d+P)(p:0<= d+P)(c5:bZAa i R g P a o m y)(s3:bZBl R e π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:0<= -s-R-zd)(b4:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e9:0<= yy+g-rA)(r9:0<= -d+2*g₁-P)(q4:bZG0 k o yy R g rA)(h:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:0<= (s)-(1))(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZOI R g₁)(f:bZCK P d)(ubb:bZQ a z)(udd:bZDb k)(t:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H v g e m π₀ xr yr zz y g₁ zd P rA)
   jFDu
  (bKE 0x1daf2a13589c0e092eb8a0504ae16030988a884ce2fe168f3150b5bda898182175949256140424c50849c5f92b6f24d428dfe981572e831b375f81e6fee2e01c136c9fb8740d0437436e717e5383c0b23bd007f936ea1febc220057c8111c7e1185e11fc59b53fcfe066c5a068763f09ff38fe5e83420b47fe029e9ff67f815f13b3c94d2d4a003011a5c44072b58a0214bd992c240744bd8eec1bb0c246971203ce3f94e40bae0714479c25edb5ac80e057c60c719b6b603361632090438285a9848338bf1485911307648350c2fe172c3744e7d1c56c6d8e40e3e6685274c7c510221fc6d892738fe6d8c68a8c376927693815f122df764c9d22d4f48887053cb52b25ed13721a8bc802e55e494e37291b4e97b01e037a780be6e05780711cb88d3e633872d0ec9b08de5b06c2288e26aa38e05898e4190dc7b128e71fcef1f8766a3c06fd28ed4702be2857f23c641c99dca40410491bf11272a62921c7667c293d31d894f029e258cdf89279c7f4aa3c5157c3fb69ad27815f16a9f764c9d0ad4f4290e292536c94e93e8a645ec892ce21793c83cd654f2d938dc7a1b774a8c700de9f017c9605780819cc0a53e3996f9e82d84b317c49191c60f8680ddeaa38ee2bbc4c7031d5f128e71fd731fc2f9a8f0fdb8ad4702be2a4baad9c85061f0f917c54060e12f84a80a84d82d88086c0871bf42c31fce54368f4c68387e1f917e2401c1612fc2561505545e2680a38df5743080ff2c0ea61d438f010f289ce2745c0ff47f8fceff5b13697f9b42d24742e3fa6e38fd5f011dcd07f819ed8b7e04f89eff010f216222e8ae455eb8d0511523e73fc9aa90605fe15bba81058442e4571008992b868142522a2133a1f2a06c93a85cdecbef061176c8abdb14088a94395f810d205fe12b3b264c9934a3ebfc810bf0ed0640317aa0c2c038a4d8038bfb29c1950515fa66601c526c01c5fc7629c1950593f9742df408146e2d0006f9d1af83709048741847c8638dee0702959833f0dd1c4f20250760000246e71bf0030c10fc1e3fb8406e370291373f1c88dc1bc241225f231d39c6f55172e808fa9821f0e4de1d20c8062f63e96103e28737f215904c9d5074721a4f01e6df8ce0d44bf0940283b035429a078951c5fd81588f6be1d550e47e152701cb206f8cc1d0742be5e6146070ec0d1c5fa50baea3f87aa8682e349e03ca580b06fc6d06a0ec2bf05c028050bb42820786be0a8e2fd742f5ee3fc3aaa2287e3d49840760900840e6fe067a0320e51)
  (_zz8 (_zz7 M U W d9 j d1 N) (_zz8 d4 a9 Q e2 f3 b9 b1 b3) (_zz7 w n x p c5 s3 d6) (_zz8 a3 b8 I a5 c b4 b7 b2) (_zz7 B c8 r n3 C q K) (_zz8 c0 F d7 d2 e9 r9 q4 h) (_zz8 ubT ubU ubW ub5 ubk ubg ucO ueA) (_zz8 ucA udO ubZ ucE f ubb udd t))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpb {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA:ℤ}(M:0<= i)(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ac:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(t:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(h:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(w:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e9:0<= yy+g-rA)(r9:0<= -d+2*g₁-P)(q4:bZG0 k o yy R g rA)(r7:0<= -4+k+2*o+2*T+4*g₁)(ab:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:0<= (s)-(1))(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZOI R g₁)(aa:bZCK P d)(ubb:bZQ a z)(udd:bZDb k)(f:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 rcases c with c|c|c
 .linarith only[c,ucA]
 .exact uDpa M U W d9 j d1 N d4 a9 Q e2 f3 b9 b1 b3 a1 n x ac c5 s3 d6 a3 t I a5 c h b7 b2 B w r n3 C q K c0 F d7 d2 e9 r9 q4 ab ubT ubU ubW ub5 ubk ubg ucO ueA ucA udO ubZ ucE aa ubb udd f
 .linarith only[B,C,F,M,N,U,h,t,f,c,w,d7,e2,j,n,p,ubU,q,q4,r7,r9,x]
set_option maxHeartbeats 14000000 in
theorem uDpc {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(w:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:0<= -d+2*g₁-P)(g5:bZDx k o i T)(q4:bZG0 k o yy R g rA)(f:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ac:bZAS k l s a d o z i b P R v yy)(t:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:0<= (s)-(1))(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZOI R g₁)(h:bZCK P d)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(ab:bZBF R T)(aa:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpZ U W d9 j N d4 a9 Q e2 f3 b9 b0 b1 b3 a1 n x w c5 p s3 L d6 a3 b8 I a5 c b4 b7 b2 B a8 c8 r n3 a2 C q K c0 F d7 d2 e0 j8 n2 e9 r9 g5 q4 f m4 ac t ubT ubU ubW ub5 ubk ubg ucO ueA ucA ucE h uce ubb udd ab aa
 .exact uDpb M U W d9 j d1 N d4 a9 Q e2 f3 b9 b1 b3 a1 n x w c5 p s3 d6 a3 b8 I a5 c b4 b7 b2 B c8 r n3 C q K c0 F d7 d2 e9 r9 q4 f t ubT ubU ubW ub5 ubk ubg ucO ueA ucA udO ubZ ucE h ubb udd aa
private def bKF:=tree85 jP (fun i=>[jGPl,jGAJf,jGAJg,jGPm,jGAJh].getD i jGPl) (fun i=>[(wA),(wEs),(wF8),(wCx),((fun t=>jD (t%268435456) (t >>> 28))),(wSa),(wEH),(wC3),(wLn),(wBe),(wAX),(wAN),(wAT),(wDW),(wC4),(wAU),(wU),(wA3),(wNI),(wEv),(wE),(wD3),(wBI),(wB2)].getD i (wA)) (wA) 6 3 5
set_option maxHeartbeats 14000000 in
theorem uDpe {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(t:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:0<= -d+2*g₁-P)(g5:bZDx k o i T)(q4:bZG0 k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ac:bZAS k l s a d o z i b P R v yy)(h:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:0<= (s)-(1))(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(f:bZCK P d)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(ab:bZBF R T)(aa:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain ucE|ucE:=ucE
 .exact uDpc M U W d9 j d1 N d4 a9 Q e2 f3 b9 b0 b1 b3 a1 n x t c5 p s3 L d6 a3 b8 I a5 c b4 b7 b2 B a8 c8 r n3 a2 C q K c0 F d7 d2 e0 j8 n2 e9 r9 g5 q4 r7 m4 ac h ubT ubU ubW ub5 ubk ubg ucO ueA ucA udO ubZ ucE f uce ubb udd ab aa
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDv
    (bKF 0x2e5c2cd17453d2fd720b8543c8de248ca069a2fc5e22003f71cc605fcbcef14c731e8f73817e245fa4b8cce426a4e97fb642408dbda2631783c126c0a095c2c061310d0899d2fc03ab5c9120b13f314082c3217298584ae1a0509f84846ce6fd8ad5ae4c90589e281058642e5153d70d02845427ce87c991481ab5ee1557ecb96b12c58b1660c4164176320194f4cf05c3705d0704624678600800863f086272bf23a4c1c1ab3c0bb18c641dcfba4c0f9783cb29918269217c380c006c7c1a780d272bf477582eaf5394be02d8cd3210a5f0080670fde3c02f94e3134c2f9c18036f8d3c1a4e57aaa72eb17501fd4f4be0b6cd204b80819cb09a4fbb74cf284050dc2d0004a1af81b824090341a20708c72bee028acc5eadfb8731e663e51e21e11b6029c9f0c5f81b707807803619e0d3e72bf40058b982bc827d7a5e52fee2443c1643700c0f152e0f41825497c280401b0d307038454e57e89c35b5be03e32b20d1fdbc1d319ef1f0fc31291c14b936e1501401b8781f012e72be630d8f4100fde4b2edc8979086efd9df013e210c8832f9126a92910f149e6be4a70538dcdf049ce5752cae00feaf1f807fa575f893812e2937e21a4f05e81c1a897e128050360ea81340f0aa391fb02b11e1fd5bf25520e59daa9528c48250520ac238080be580136935e1c81900e1f02369d2f98edaf0b8446d907ebe6e63305a82e44e601d0b99660142e4fd61fe07f03f8645c485ce57cb8fa2edfac3314485e4252ba81058642e5008992b868142521a1133a5f2b6ae16113905c9fa127ae5ebceb85a2b3386027b476bb11bd6c36228e51d60713390c85cf60a39cae779f8ed68f03780fe51dc4e28e04b89e8f00cef318bc4eaf2781c50d92e8afd830d038a38c8e47e0fc4e8f011f155f99012e211ff0b457b393013e409238fc923a38e1f8d1651e8a8e93263c18f164df828f395d4694a2fd68f8fe01ff1ae938a3c097164dc428493c9f9c9ee6d00087703bc1a2f0ba198c03f454d32c111dc7ea17f2aa0ee5cce570f2a5587d021ceebfc3f4007f00e23981149c591f00fd887647700fcef47786237e2962ae4b104ec60df983ce570acb4ca42820439bf557852a801fc048ce605a271e019ff9ad19643c8b8270fe59c1f8047ae97f9f2424390bf2ae395e072fd61502deff95c9e007f13c7ef5e339ed13cea7a3c6a1258de1b9688c648e57b71e05fdf12ac07f0cc5c39bde750b9645d70625ba6712d9f0c4110c38db395eaeb605fe79cad80fe1d87c1763200c0e49)
    (_zz8 (_zz7 M U W d9 N d4 Q) (_zz7 w e2 b9 b1 b3 a1 n) (_zz7 t c5 p s3 d6 a3 b8) (_zz8 I a5 c b7 b2 B c8 r) (_zz7 n3 C q K c0 F d7) (_zz7 d2 e0 e9 g5 q4 m4 h) (_zz7 ubT ubU ubW ub5 ubk ucO ueA) (_zz8 ucA udO ubZ ucE f ubb udd aa))
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpf {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ac:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(f:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZG0 k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ad:bZAS k l s a d o z i b P R v yy)(h:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:0<= (s)-(1))(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(ab:bZCK P d)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(aa:bZBF R T)(t:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpe M U W d9 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ac c5 p s3 L d6 a3 b8 I a5 c b4 b7 b2 B a8 c8 r n3 a2 C q K c0 F d7 d2 e0 j8 n2 e9 f g5 q4 r7 m4 ad h ubT ubU ubW ub5 ubk ubg ucO ueA ucA udO ubZ ucE ab uce ubb udd aa t
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDw
    (jP 26 (wA 0x834c70) (jP 26 (jP 25 (jP 21 (jP 52 (jP 58 jGAJi (jP 53 jGAJj (jP 33 jGAJk jGAJl))) (wCi 0x38077b8ec7643419040205481135dfc0c1c2e098d2c9547c8e065399daa067dfc1fd9340af)) (jP 53 jGAJm jGAJn)) (jP 25 (jD 1061775 0x1937e90c746021c194436a7c0d933be4479bd3c29c0cf) (jP 21 (jP 52 (jP 53 jGAJj (jP 58 jGAJi (jP 33 jGAJk jGAJl))) (jP 25 (jP 58 (jP 57 jGDC (jP 33 (jP 57 (wC1 0x15080941d800409179c7fc00bb043f) (wCh 0xe00fcffae3f1f8057180c0a91225bbf8384462131dc960b7818ce37388f80bf3b5fe12c0af)) (wA7 0xd440a4b8038dfb09c195))) (wCI 0x1803f3fd63636662662448c4528c2fcb0b048bbaf33538dcbee2819f7f0a40af)) (jP 25 (wKE 0x1803f3fd636366666848e44eefca8a848bcaf333399efc0cfbf05ac9c0af) (wE 0xc1e832834c70)))) (jP 53 jGAJm jGAJn)))) (jP 52 (wDa 0x25289007e3226a1560e225603227e72e1b65b60da47c8286a9e76cd4ec8ca4b9be8e6725f033e0cc0d7) (wF3 0xdc01f9bfad91091a712f0d901b22709b12574ce1022260c885c7196481e8a89396f9278648e67483033e9fc0d7))))
    (_zz8 (_zz7 M U W d9 j N d4) (_zz8 a9 Q w e2 b9 b0 b1 b3) (_zz7 a1 n x p s3 L d6) (_zz8 a3 b8 I a5 c b4 b7 b2) (_zz7 B c8 r n3 C q K) (_zz8 c0 F d7 d2 e0 e9 q2 f) (_zz7 g5 q4 r7 m4 h ubT ubU) (_zz8 ubW ub5 ubg ueA ucA ubb udd t))
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(U:0<= -i+e)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(t:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ad:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(f:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZG0 k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ae:bZAS k l s a d o z i b P R v yy)(aa:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(ac:bZCK P d)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(ab:bZBF R T)(h:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain ucA|ucA:=ucA
 .obtain f|f:=f
  .linarith only[B,C,F,M,Q,a9,h,c8,d2,t,e2,e9,j,f,ucA,q4,aa]
  .obtain ueA|ueA:=ueA
   .linarith only[B,C,F,K,Q,a0,a3,b1,b9,h,d2,t,e2,e9,j,n,ueA,ucA,aa]
   .obtain ubW|ubW:=ubW
    .linarith only[F,M,Q,h,t,e9,j,ubW,ueA,ucA,q,q4]
    .linarith only[B,C,F,Q,W,a0,b7,h,c0,c8,d2,t,e2,e9,j,f,n,ubW,ueA,ucA,aa]
 .exact uDpf M U W d9 j d1 N t a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ad c5 p s3 L d6 a3 b8 I a5 c b4 b7 b2 B a8 c8 r n3 a2 C q K c0 F d7 d2 e0 f n2 e9 q2 r9 g5 q4 r7 m4 ae aa ubT ubU ubW ub5 ubk ubg ucO ueA ucA udO ubZ ucE ac uce ubb udd ab h
set_option maxHeartbeats 14000000 in
theorem uDph {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(a0:0<= a)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(aa:0<= d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZH0 a i m π₀)(a3:bZm l i m)(b8:bZAK a i R m)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(K:bZFx yy v g zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZKl k o yy R g rA)(r7:bZLW k o T g₁)(m4:bZIW a o T g₁ rB)(ac:bZAS k l s a d o z i b P R v yy)(t:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ucO:bZS yr)(ucA:bZn s)(h:bZCK P d)(q:bZBX g yy rA)(ubb:bZQ a z)(udd:bZDb k)(f:bZBF R T)(ab:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDx
  (jP 58 (jP 61 (wLS 0x806fa1450b2a0c08346029c89282609ac5ce17ae981d7) (jP 28 (wA 0x87a838) (jP 28 (jP 64 (wBb 0x19e719e000f3380a2201f81cf07c35828b13871feb1144c59779fc) (jP 59 (wVM 0x1080764cc8609002e43c1601bcc4ac4531421b60843e62f719c6bf0867d802e6fce369bc31e077c5e073) (jP 65 (wW 0x19e719e89c0883104e00c0f817e0f80104204c1e10b481e2c4703e926fbb7fc) (jP 64 (wCx 0x1a01df881b66e023cd83e17c0e38523bc29f1bc38871e3883746eaf8703a5e3523463780efa7c0e7) (wAI 0x107270088c8c0108c2061013c28e050608e027013f0272e10e07e600682f60a16022ed07c))))) (jP 64 (wEI 0x44037d28051a3952823947a478a3a0d1c48448c581a8c7a888fc123a9a8e0f476993a8f01dfa1c0e7) (jP 64 (wCx 0x4003b9433266454821f2e8c3446644088de617003043d45065c45586b1c707d9543c0efcbc0e7) (wDa 0x1f806f932731ff2930ff0201f74f717b41d30e00e180b0b83ee69f64fc02b9d8ea0dffde527303bedec0e7)))))) (jP 28 (wEf 0x41761a0421d8060f89e0b984091ca270b7c0803a4227399f89f64fc) (jP 28 (jP 38 (wDT 0x12953601281280c38cf0ac1700209528479638ff2813fd3581cf) (wCS 0x25151b002818909233c1580f2ae14082c224e3fdf9a4d7c)) (wBQ 0x1402797db456ad0b917e17cdd0463018b8c4457e7627f31220dd4a38fd66077c7c0e7))))
  (_zz8 (_zz8 M j4 U d0 a4 W a0 j) (_zz8 N d4 a9 Q w e2 b9 ⟨b0,b1⟩) (_zz8 b3 a1 n x aa p s3 L) (_zz8 d6 a3 b8 c b4 A c7 ⟨b7,b2⟩) (_zz8 B a8 c8 r n3 c4 a2 C) (_zz8 K F d2 e0 j8 n2 e9 ⟨r9,g5⟩) (_zz8 q4 r7 m4 ac t ubT ubU ubW) (_zz8 ub5 ucO ucA h q ubb udd ⟨f,ab⟩))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpi {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(t:0<= d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZH0 a i m π₀)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZKl k o yy R g rA)(f:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ad:bZAS k l s a d o z i b P R v yy)(q:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ac:bZCK P d)(h:bZBX g yy rA)(ubb:bZQ a z)(udd:bZDb k)(ab:bZBF R T)(aa:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDph M j4 U d0 a4 W a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x t p s3 L d6 a3 b8 c b4 A c7 b7 b2 B a8 c8 r n3 c4 a2 C K F d2 e0 j8 n2 e9 r9 g5 q4 f m4 ad q ubT ubU ubW ub5 ucO ucA ac h ubb udd ab aa
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDy
    (jP 46 (jP 50 (jP 40 (jP 49 (wEO 0x6a2c00b1ee5cb0618c2052510b39bf58624a4828f) (wFA 0x76f887e0c735904fe8607d86822e431071c7ce6fd8c1c42b5f028f)) (wD7 0x172854420f1e81d6a1f2381145149c0239b39bebe7e56028f)) (jP 26 (wA 0x864834) (jP 26 (jP 47 (wBD 0xec1c00f242492b0a020a62852418e87c9029d7a) (jP 49 (jP 34 (jP 33 (jP 40 (jP 51 (jP 55 (wAa 0x39a784f9318b088b83f817f043c0880880f81b50ba41a8e7fd0a3541478bf4effa) (wBl 0x2222029869845b96d1ecb02de0b40b443ace7fc95199a07bc0b785130129d97a)) (jP 55 (wW 0x19a709e79c0883109607c0bf07c0280503606e85940b162393f4518c4fa77fa) (wQr 0x4404fc738e49ae97dad45af89ae23788de3ea131cef7dddb19ae63c823f58180ded7c0d7))) (wCw 0x700ee48922a8afda4c3e252d63592e0bf17f0f96e0d72983e75979ce7724bf5c0037dfc0d7)) (wCR 0xe021)) (wA 0x862844)) (jP 51 (jP 33 (jP 55 (wBo 0x5a6275010c12190a87c17c3c4e0e62cc1c86091c9f52a22f609af81af) (wK 0x16d2800a15e852190404048e291c9182983059d31bd1a47397e4ecc681e581cb194217d848db0581af)) (jP 55 (wD4 0x2d313a8086090c8543e0be1e270731660e43048e4fa98f609af81af) (wK 0x2da500142bd0a4320808091c523923053060b3a637a348e72fc9d98d03cb0a6194217d848db0581af))) (wEH 0x3801bc390f02818d3188f16281c0eb93ae8b81f0a364180306e0d4718f28c737de120e63069013f46c0d7)))) (wDD 0x2b00cf8e35e35e0165fe7fe0fe4528280282a2e57c3fd22cda04e8d4c1c24e6f67322f027e37c0d7)))) (jP 26 (wEf 0x41760a0020d8061787e03964091c827037c0803a44273adf89ce4fa) (jP 26 (jP 33 (wDT 0x29122c021024018719e1582e0000aa510f0c74be5ccd581af) (wDd 0x5224580485244933c2b03cd71411301274bdfc4d581af)) (wFY 0xb00ae479cc6f1bc032fcff07c8820115f2b87e9290e098ae688e977ac09f8bc0d7))))
    (_zz8 (_zz7 M U W d9 a0 j d1) (_zz7 N d4 a9 Q e2 b9 b1) (_zz7 b3 a1 n x t p s3) (_zz7 L d6 a3 b8 I c b4) (_zz7 b7 b2 B c8 r n3 c4) (_zz7 C K c0 F d2 n2 e9) (_zz7 q4 f q ubU ubW ub5 ubg) (_zz8 ucO ucA udO ubZ h ubb udd aa))
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpj {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(aa:0<= d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZEV i e m π₀)(a3:bZm l i m)(b8:bZAK a i R m)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZKl k o yy R g rA)(r7:bZLW k o T g₁)(m4:bZIW a o T g₁ rB)(ac:bZAS k l s a d o z i b P R v yy)(t:bZt k l s a d o z i b P R v yy)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ucO:bZS yr)(ucA:bZn s)(h:bZCK P d)(q:bZBX g yy rA)(ubb:bZQ a z)(udd:bZDb k)(f:bZBF R T)(ab:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFDz
  (jP 59 (jP 61 (jP 62 (wD7 0x36582c2a4b0987c9e31303a0c000fe3672f383f5e061703bf) (jP 29 (wA 0x87c83a) (jP 29 (wDY 0x4201bdd843621e108057d6cd41b0b60ee487c6af0f3c7103be3892fb595b68e1fd606bcc301dfabc0ef) (jP 60 (wCY 0xf2438786d91b0e5b60816c258102f02062641670be58100fedfd) (wGy 0x3800cec5138ab141c600b2bca5e4566011e3411a13f284309a0cf6458325668d768d0e1f3e48088235c5fc077c9240ef))))) (jP 62 (wIu 0x138067ff0ff02d0514ff05b01804354323b12164314305b02c1b753b1ace03c1b39861871c7fc6c5d8d481df) (jP 29 (wA 0x87c83a) (jP 29 (jP 60 (jD 1610391 0xb201be1c2cc01bb38108076c327206f04c24c061f54e0b3e415d93993abf0599a2803644338b96d420381de0ae077) (wGB 0x72360091309318f05b00f2991c2a7387f5e16a05db7d)) (jP 60 (jP 67 (wBZ 0x1500df7c0282c19675c02b8b4e2494ca598205cb98f319275d8e39beee7e9705520af81df07c0ef) (wEI 0xf80676727b17f26707f3ff4ff17f40b302002188e57c3fcffc71d1fd8687686f3c7803fff01df7fc0ef)) (wCh 0x4019d2255482cea9515a04e01013884096cd453a4e8b6a0e1f3e80820c5c077c340ef)))))) (jP 29 (wEf 0x41561a0421d8061789e0b984091ca270b7c0803a4227399f89f64fd) (jP 29 (wDU 0x94446c0100181833c1580f2b2240052ce37d7ed7d) (wCh 0x7009e7f5715adc2e4703fc379fa1cc40219b8b8b7cfc7e2f218fda438ddca077dfc0ef))))
  (_zz8 (_zz8 M j4 U d0 a4 W d9 a0) (_zz8 j N d4 a9 Q w e2 ⟨b9,b0⟩) (_zz8 b1 b3 a1 n x aa p s3) (_zz8 L d6 a3 b8 c b4 A ⟨c7,b7⟩) (_zz8 b2 B a8 c8 r n3 c4 a2) (_zz8 C K c0 F d2 e0 j8 ⟨n2,e9⟩) (_zz8 r9 g5 q4 r7 m4 ac t ⟨ubU,ubW⟩) (_zz8 ub5 ucO ucA h q ubb udd ⟨f,ab⟩))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpk {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(t:0<= d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZEV i e m π₀)(a3:bZm l i m)(b8:bZAK a i R m)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZKl k o yy R g rA)(f:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ad:bZAS k l s a d o z i b P R v yy)(q:bZt k l s a d o z i b P R v yy)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ucO:bZS yr)(ucA:bZn s)(udO:bZAA a z)(ac:bZCK P d)(h:bZBX g yy rA)(ubb:bZQ a z)(udd:bZDb k)(ab:bZBF R T)(aa:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpj M j4 U d0 a4 W d9 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x t p s3 L d6 a3 b8 c b4 A c7 b7 b2 B a8 c8 r n3 c4 a2 C K c0 F d2 e0 j8 n2 e9 r9 g5 q4 f m4 ad q ubU ubW ub5 ucO ucA ac h ubb udd ab aa
 .exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
   jFD0
    (jP 21 (jP 28 (jP 34 (jP 38 (wHp 0x8858061eaf840946136767d1a5cd5815f) (wGT 0x2a5c030f28105f17c604154ecfe90d5815f)) (wFA 0x835850021b0183c1e0739048e82706f8201d22273c1f13c93815f)) (wRr 0x2ad291625806043821c42011cf021e15e1fd2fe9b4b1b3c7de6a4c0af)) (jP 21 (jP 34 (jP 36 (wGT 0x8008700cc191b000e8c28cedfc62b3015f) (jP 35 (jP 37 (wGT 0x138700525eb14084923cf1daf24530595815f) (wE8 0x126c36022a02432483150285648c44e163b5e825641815f)) (wbm 0x422c018989331e16c079993829cee7af06a0b2d815f))) (wNw 0x1524b01408633c560f6ca4012cef75c067ac0af)) (jD 1610390 0x6f005ca3ef6cefcefc09c11fc23f91f0574040042cc75ae08fe013a3a2185787395a08c49eae8be057)))
    (_zz8 (_zz5 M U a0 j N) (_zz5 d4 a9 Q e2 b9) (_zz5 b1 b3 a1 n x) (_zz5 t p s3 L d6) (_zz5 b8 c b4 B c8) (_zz5 C F d2 n2 e9) (_zz5 q4 f q ubU ubW) (_zz5 ub5 ucA udO h aa))
    (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem uDpl {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ab:0<= d+P)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(f:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZKl k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ad:bZAS k l s a d o z i b P R v yy)(aa:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(q:bZCK P d)(t:bZBX g yy rA)(ubb:bZQ a z)(udd:bZDb k)(h:bZBF R T)(ac:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpi M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x ab p s3 L f a3 b8 I c b4 A c7 b7 b2 B a8 c8 r n3 c4 a2 C K c0 F d2 e0 j8 n2 e9 r9 g5 q4 r7 m4 ad aa ubT ubU ubW ub5 ubg ucO ucA udO ubZ q t ubb udd h ac
 .exact uDpk M j4 U d0 a4 W d9 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x ab p s3 L f a3 b8 c b4 A c7 b7 b2 B a8 c8 r n3 c4 a2 C K c0 F d2 e0 j8 n2 e9 r9 g5 q4 r7 m4 ad aa ubU ubW ub5 ucO ucA udO q t ubb udd h ac
set_option maxHeartbeats 14000000 in
theorem uDpm {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ab:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:0<= yr-zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZDx k o i T)(f:bZr k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ad:bZAS k l s a d o z i b P R v yy)(aa:bZt k l s a d o z i b P R v yy)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ueA:bZS o)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(t:bZCK P d)(ae:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(h:bZBF R T)(ac:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpg M U W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ab c5 p s3 L d6 a3 b8 I a5 c b4 b7 b2 B a8 c8 r n3 a2 C q K c0 F d7 d2 e0 j8 n2 e9 q2 r9 g5 f r7 m4 ad aa ubT ubU ubW ub5 ubk ubg ucO ueA ucA udO ubZ ucE t uce ubb udd h ac
 .exact uDpl M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x ab p s3 L d6 a3 b8 I c b4 A c7 b7 b2 B a8 c8 r n3 c4 a2 C K c0 F d2 e0 j8 n2 e9 r9 g5 f r7 m4 ad aa ubT ubU ubW ub5 ubg ucO ucA udO ubZ t ae ubb udd h ac
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNrFlat68Part5
section UnitCompanionNrFlat68
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem uDpn {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ab:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:bZ2 yr uu zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(e0:0<= 1-rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZr k o yy R g rA)(r7:bZY k o T g₁)(m4:bZIW a o T g₁ rB)(ad:bZAS k l s a d o z i b P R v yy)(aa:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucf:bZZ g)(ueA:bZS o)(ucd:bZZ d)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(h:bZCK P d)(t:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(f:bZBF R T)(ae:bZBV R T)(af:bZCZ R T)(ag:bZDM R T)(ac:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 rcases C with C|C
 .exact uDpX M j4 U a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ab c5 p s3 L d6 a3 b8 I a5 c b4 c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 e0 j8 n2 e9 q2 r9 g5 q4 r7 m4 ad aa ubc ugU ubT ubU ubW ub5 ubk ubg ucO ucf ueA ucd ucA ubZ ucE h t uce ubb udd f ae af ag ac
 .exact uDpm M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ab c5 p s3 L d6 a3 b8 I a5 c b4 A c7 b7 b2 B a8 c8 r n3 c4 a2 C q K c0 F d7 d2 e0 j8 n2 e9 q2 r9 g5 q4 r7 m4 ad aa ubT ubU ubW ub5 ubk ubg ucO ueA ucA udO ubZ ucE h t uce ubb udd f ac
set_option maxHeartbeats 14000000 in
private theorem uDoC {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(af:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(c1:bZBj b a k i m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZBD a d o i R e m g₁)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:bZ2 yr uu zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(h1:0<= rB)(e0:0<= 1-rB)(c9:0<= yy+v-g+zz+rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZr k o yy R g rA)(r7:bZY k o T g₁)(f:bZ1 a o T g₁ rB)(ah:bZAS k l s a d o z i b P R v yy)(ae:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ucX:bZAl e g y)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucf:bZZ g)(ueA:bZS o)(ucI:0<= 1+o)(ucd:bZZ d)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(ac:bZCK P d)(ai:bZg e i a m y o d)(ad:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(h:bZBF R T)(t:bZBV R T)(aa:bZCZ R T)(ab:bZDM R T)(ag:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDpL M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x af c5 p s3 L d6 a3 b8 c1 I a5 c b4 A c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 h1 c9 j8 n2 e9 r9 g5 q4 r7 f ah ae ubc ugU ubT ubU ubW ub5 ucX ubg ucf ueA ucI ucd ucA udO ubZ ucE ac ai ad uce ubb udd h t aa ab ag
 .exact uDpn M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x af c5 p s3 L d6 a3 b8 I a5 c b4 A c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 e0 j8 n2 e9 q2 r9 g5 q4 r7 f ah ae ubc ugU ubT ubU ubW ub5 ubk ubg ucO ucf ueA ucd ucA udO ubZ ucE ac ad uce ubb udd h t aa ab ag
set_option maxHeartbeats 14000000 in
private theorem uDoD {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ag:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(c1:bZBj b a k i m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(f:bZP a d o R g g₁ i e m)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:bZ2 yr uu zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(h1:0<= rB)(e0:0<= 1-rB)(c9:0<= yy+v-g+zz+rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZDx k o i T)(q4:bZr k o yy R g rA)(r7:bZY k o T g₁)(m4:bZ1 a o T g₁ rB)(ai:bZAS k l s a d o z i b P R v yy)(af:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ucX:bZAl e g y)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucf:bZZ g)(ueA:bZS o)(ucI:0<= 1+o)(ucd:bZZ d)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(ac:bZCK P d)(ad:bZg e i a m y o d)(ae:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(h:bZBF R T)(t:bZBV R T)(aa:bZCZ R T)(ab:bZDM R T)(ah:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDo4 M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ag c5 p s3 L d6 a3 b8 c1 I a5 c f A c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 h1 e0 c9 j8 n2 e9 q2 r9 g5 q4 r7 m4 ai af ubc ugU ubT ubU ubW ub5 ucX ubk ubg ucO ucf ueA ucd ucA udO ubZ ucE ac ad ae uce ubb udd h t aa ab ah
 .exact uDoC M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ag c5 p s3 L d6 a3 b8 c1 I a5 c f A c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 h1 e0 c9 j8 n2 e9 q2 r9 g5 q4 r7 m4 ai af ubc ugU ubT ubU ubW ub5 ucX ubk ubg ucO ucf ueA ucI ucd ucA udO ubZ ucE ac ad ae uce ubb udd h t aa ab ah
set_option maxHeartbeats 14000000 in
private theorem uDoE {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(b3:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ae:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(c1:bZBj b a k i m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZP a d o R g g₁ i e m)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:bZ2 yr uu zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(d7:0<= 1-rA)(d2:0<= yy+v-g+rA)(h1:0<= rB)(e0:0<= 1-rB)(c9:0<= yy+v-g+zz+rB)(j8:bZH g)(n2:bZCA k o R)(e9:0<= yy+g-rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(f:bZEN k o i T)(q4:bZr k o yy R g rA)(r7:bZY k o T g₁)(m4:bZ1 a o T g₁ rB)(ag:bZAS k l s a d o z i b P R v yy)(ad:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ucX:bZAl e g y)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucf:bZZ g)(ueA:bZS o)(ucI:0<= 1+o)(ucd:bZZ d)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(ab:bZCK P d)(ai:bZg e i a m y o d)(ac:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(h:bZBF R T)(t:bZBV R T)(aa:bZCZ R T)(ah:bZDM R T)(af:21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v<0) : False:=by
 obtain f|f:=f
 .exact uDoN M j4 U d0 a4 W d9 a0 j d1 N a9 Q w e2 f3 b9 b0 b1 a1 n x ae c5 p L d6 a3 b8 I c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F d7 d2 h1 e0 n2 e9 q2 r9 f q4 r7 m4 ag ad ubc ugU ubT ubU ubW ucX ubk ucf ueA ucI ucd udO ubZ ucE ab ac uce ubb h t aa af
 .exact uDoD M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 b3 a1 n x ae c5 p s3 L d6 a3 b8 c1 I a5 c b4 A c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F d7 d2 h1 e0 c9 j8 n2 e9 q2 r9 f q4 r7 m4 ag ad ubc ugU ubT ubU ubW ub5 ucX ubk ubg ucO ucf ueA ucI ucd ucA udO ubZ ucE ab ai ac uce ubb udd h t aa ah af
set_option maxHeartbeats 140000000 in
private theorem uDn8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}(M:0<= i)(j4:0<= b)(U:0<= -i+e)(d0:0<= 1-e)(a4:0<= H)(W:0<= 1-i-H)(d9:0<= -H+e)(a0:0<= a)(j:0<= a-z)(d1:0<= z)(N:0<= 1-z)(d4:0<= m)(a9:bZAT o g m)(Q:0<= k+2*i-m)(w:0<= -2*d+o)(e2:0<= 1+2*d-o)(f3:0<= y)(b9:0<= 1-y)(b0:0<= g₁)(b1:bZBk a o i y)(h:0<= g)(a1:0<= zd)(n:0<= yy)(x:0<= -d+P)(ai:0<= d+P)(c5:bZAa i R g P a o m y)(p:0<= k+3*i+T)(s3:bZBl R e π₀)(L:bZAh T π₀)(d6:bZN a i m π₀ e)(a3:bZm l i m)(b8:bZAK a i R m)(c1:bZBj b a k i m)(I:bZd b m k i)(a5:bZu b a k R)(c:bZG s R zd T g₁)(b4:bZP a d o R g g₁ i e m)(A:bZAF g a d i e m g₁)(c7:bZq k a R H xr)(b7:bZj k a R H xr)(b2:bZl l a o R g yr)(B:bZh l a o R g yr)(J:bZAs a o R T g uu)(a8:bZBJ a o R T g uu)(c8:0<= a-o-yy+R-g+zz)(r:bZF3 a o yy R g zz)(n3:bZ9 xr yr)(c4:bZAR xr yr)(a2:bZAZ uu zz yr)(C:bZ2 yr uu zz)(q:0<= 1+yy+v-g)(K:bZFx yy v g zz)(c0:bZFv yy v g xr yr zz)(F:bZL k l s a d o z i b P)(t:0<= 1-rA)(d2:0<= yy+v-g+rA)(h1:0<= rB)(e0:0<= 1-rB)(c9:0<= yy+v-g+zz+rB)(j8:bZH g)(n2:bZCA k o R)(f:bZGZ yy g rA)(q2:bZBH g g₁)(r9:bZk d g₁ P)(g5:bZEN k o i T)(q4:bZr k o yy R g rA)(r7:bZY k o T g₁)(m4:bZ1 a o T g₁ rB)(aj:bZAS k l s a d o z i b P R v yy)(ah:bZt k l s a d o z i b P R v yy)(ubc:bZC a e i m k z)(ugU:bZA3 a e i m)(ubT:0<= 1-i)(ubU:0<= 1-b)(ubW:bZs b i)(ub5:bZA1 k i m)(ucX:bZAl e g y)(ubk:bZR e g₁ o d)(ubg:bZb e g₁ o d)(ucO:bZS yr)(ucf:bZZ g)(ueA:bZS o)(ucI:0<= 1+o)(ucd:bZZ d)(ucA:bZn s)(udO:bZAA a z)(ubZ:bZi P d g g₁)(ucE:bZAO R g₁)(ae:bZCK P d)(af:bZg e i a m y o d)(ag:bZBX g yy rA)(uce:bZAd a z)(ubb:bZQ a z)(udd:bZDb k)(aa:bZBF R T)(ab:bZBV R T)(ac:bZCZ R T)(ad:0<= 12-(R-T)\/0<= (R-T)-(16)):
 0<=21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v:=by
 by_contra! bad62
 obtain f|f:=f
 .exact uDoE M j4 U d0 a4 W d9 a0 j d1 N d4 a9 Q w e2 f3 b9 b0 b1 h a1 n x ai c5 p s3 L d6 a3 b8 c1 I a5 c b4 A c7 b7 b2 B J a8 c8 r n3 c4 a2 C q K c0 F t d2 h1 e0 c9 j8 n2 f q2 r9 g5 q4 r7 m4 aj ah ubc ugU ubT ubU ubW ub5 ucX ubk ubg ucO ucf ueA ucI ucd ucA udO ubZ ucE ae af ag uce ubb udd aa ab ac ad bad62
 .linarith only[h,t,f,n]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem u5H (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .nr k l s a d o i b yy P R H T v)(q:(R-T)%4=0)(am:bZOs d g g₁ P)(af:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1):
 0<=21*k-4*l-24*s+4*a+11*d-4*(a%2)+74*i-8*b+8*yy+3*P-2*R+4*v:=by
 have ai:=row_r r pr
 simp only[grade] at ai
 have ag:=u2t r pr
 have c:=r.data.site
 have x:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have ac:=r.data.plane_upper
 have aa:=r.data.determinant
 have ao:=r.data.companion
 have ab:=r.data.source
 have ad:=r.data.second_source
 have ap:=r.data.denominator
 have n:=r.data.second_factor
 have aj:=r.data.second_wronskian
 have aH:=r.data.polar
 have aq:=r.data.polar_lower
 have aI:=r.data.leading_odd
 have ar:=r.data.quartic
 have au:=r.data.fourth
 have av:=r.data.second_companion
 have ak:=r.data.parity37
 have aw:=r.g0
 have ax:=r.g1
 have ae:=r.node
 have t:=r.par
 have aJ:=r.s0
 have p:=r.ke
 have al:=r.boost
 have ay:=r.h0
 have az:=r.hc
 have aA:=r.tp
 have aB:=r.ro
 have aC:=r.one
 have aD:=r.sharp
 have aE:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have aF:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have an:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ah:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine uDn8 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-c;omega
 .clear*-x;omega
 .clear*-c;omega
 .clear*-c;omega
 .clear*-ay;omega
 .clear*-az;omega
 .clear*-hh;omega
 .clear*-r5;omega
 .clear*-r5;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r9;omega
 .clear*-ac r8;omega
 .clear*-aa;omega
 .clear*-ad n;omega
 .clear*-ad n;omega
 .clear*-ab;omega
 .clear*-ab;omega
 .clear*-ax;omega
 .clear*-r6 r7;omega
 .clear*-aw;omega
 .clear*-ap;omega
 .clear*-aF;omega
 .clear*-r43;omega
 .clear*-r44;omega
 .clear*-r46 r7 r8;omega
 .clear*-aA;omega
 .clear*-aB;omega
 .clear*-au;omega
 .clear*-ar r6 r7 r9;omega
 .clear*-ac ao r8 r9;omega
 .clear*-ac aq r8 r9;omega
 .clear*-c x al r5;omega
 .clear*-c x al;omega
 .clear*-c aa x aC r9;omega
 .clear*-n av;omega
 .clear*-n aj aD r8;omega
 .clear*-n aj aE;omega
 .clear*-ex;omega
 .clear*-ex;omega
 .clear*-ey;omega
 .clear*-ey;omega
 .clear*-eu;omega
 .clear*-eu;omega
 .clear*-ez;omega
 .clear*-ez;omega
 .clear*-tx;omega
 .clear*-ty;omega
 .clear*-tu;omega
 .clear*-tw;omega
 .clear*-ah;omega
 .clear*-nc;omega
 .clear*-nd;omega
 .clear*-an;omega
 .clear*-;omega
 .clear*-ah;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nc;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r45;omega
 .clear*-eu ex nb;omega
 .clear*-eu ex na nb;omega
 .clear*-eu ex nb;omega
 .clear*-eu ex nb;omega
 .clear*-ai;omega
 .simp only[ue7] at ag;linarith only[ag]
 .clear*-ak p c aa;omega
 .clear*-ak;omega
 .clear*-c;omega
 .clear*-x c;omega
 .clear*-x c;omega
 .clear*-aa;omega
 .clear*-ae c;omega
 .clear*-ae n c;omega
 .clear*-ae n c;omega
 .clear*-q p t n r45 na nb;omega
 .clear*-q p t n r45 na nb;omega
 .clear*-q p t n r45 na nb;omega
 .clear*-c r7 r6 r5 ab;omega
 .clear*-q p t n r45 na nb;omega
 .clear*-q p t n r45 na nb;omega
 .clear*-;omega
 .clear*-am;omega
 .clear*-q p t n r45 na nb;omega
 .clear*-r45;omega
 .clear*-af r7 n ad ab c;by_contra! bad;have aG:=af (by omega) (by omega) (by omega) d (by omega) (by omega);omega
 .clear*-na nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-p;omega
 .clear*-q na p;omega
 .clear*-q na p;omega
 .clear*-q na p;omega
 .clear*-q na p;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNrFlat68
