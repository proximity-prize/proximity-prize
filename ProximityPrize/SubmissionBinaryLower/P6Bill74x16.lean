import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev q := Formula.le (.num 0)
private abbrev o := Formula.alt
private abbrev k := Expr.num
private abbrev a := Expr.add
private abbrev m := Expr.mulL
private abbrev v := Expr.var
private abbrev s := Gap74.Tree.s
private abbrev d := Gap74.Tree.d
private abbrev JA:=(uR 0xc08283548720248982)
private abbrev JB:=(uB6 0x182143590234720524c2)
private abbrev JC:=(uA 0xab4246)
private abbrev JD:=(uA 0xb34044)
private abbrev JE:=(uMS 0x292687e31c7d05f3a28a3d9268f4123a5da)
private abbrev JF:=(s 4 9 14 0x24042619be024020b0c86301a3258081)
private abbrev JG:=(uIC 0x90109866c60306024020b0c86301a3258081)
private abbrev JH:=(uKk 0x3149e104917e7c10cd3ce0136c31411)
private abbrev JI:=(d 12 JH (uAm 0x32a788527579c231e8fc7c0279bc6509))
private abbrev JJ:=(jU 6394385 0x3929f8c75497ae8f2e7b3e02265db619609)
private abbrev JK:=(jU 7473685 0x786a1d91e908ca2587f9f34f1e47f16c418931ecb9143)
private abbrev JL:=(uA 0xa74051)
private abbrev JM:=(jU 6392214 0xfd44f2c411325391939581d28d1f9c8d97d26266883)
private abbrev JN:=(jU 5280392 0x7cdbe9c8080a637)
private abbrev JO:=(uZN 0x7e4bd7002d27332263120362701e701)
private abbrev JP:=(jU 6359446 0x1f9597045528d1abc0ce1d3851e69b511803)
private abbrev JQ:=(uA3 0x7ee4cb80924d294be018f0852611ea34e2)
private abbrev JR:=(uMA 0x128c1e213a5085200c04327d601)
private abbrev JS:=(jU 6392212 0xe279be6175eb290923e71b0179c9d9fd26266ca3)
private abbrev JT:=(uAw 0x32902263358444812021604229696041)
private abbrev JU:=(jU 10719639 0x6c5b73c9e24632f016d5582a31a56559ead78e610845e1fb9636d59f8d778189)
private abbrev JV:=(uAx 0x3290226335808344812021604229696041)
private abbrev JW:=(uAN 0x988deaf)
private abbrev JX:=(jU 5280394 0x7cdae9c8089e2002f)
private abbrev JY:=(uEH 0xc89f11a9173c3cb3d46132db42501)
private abbrev JZ:=(uI4 0x27e3bfcf82fc13d19c5913ec93617af8f814c14c88f8622988ba38f33e28297f879)
private abbrev Ja:=(uAA 0x98404026202032)
private abbrev Jb:=(uA 0xa44051)
private abbrev Jc:=(d 45 (uL 0x32c7) (uAN 0x94f53a7))
private abbrev Jd:=(uL 0x3347)
private abbrev Je:=(uFK 0x983030)
private abbrev Jf:=(uA 0xaf4248)
private abbrev Jg:=(uAw 0x41c08345a455a14041805011488a8051)
private abbrev Jh:=(uA 0xb74044)
private abbrev Ji:=(uZN 0x7e7d7a802d273322e3120361f01eb01)
private abbrev Jj:=(uVQ 0x3f797940929a52b7806787a7847a8df42401)
private abbrev Jk:=(uA3 0x7e68bae0924d294de018f0852601ea3562)
private abbrev Jl:=(jU 6357397 0x1fb2f408944515b00330415001e50dd0442)
private abbrev Jm:=(uBk 0x20b040411bd418d1235195222)
private abbrev Jn:=(jU 5278097 0x93a391825e9a4b1641a7de03)
private abbrev Jo:=(uab 0x1bf88e8491c098837ad2479a5a7b5bc180818961f1ea7c8ff8a)
private abbrev Jp:=(jU 5278098 0x49d1c8c12f4c9cb1641a7de03)
private abbrev Jq:=(jU 8526355 0x8fb938050650e051e082e42335103103833034710)
private abbrev Jr:=(uK5 0x1fd443d52022fa45d2492dd1053d1059e0f27d4d0452)
private abbrev Js:=(d 45 Jr (uOK 0x3fa8874bca90117d22e92496e8829e882cf085c27d4d0452))
private abbrev Jt:=(d 45 (uI 0x44814a6d) (uAN 0xa2f102f))
private abbrev Ju:=(d 45 (uCx 0xc07703a41a7e4fcf18c7a3f49f427d01) (uU8 0x601ee07d8a869f0cfce663a3e2a39e744f403))
private abbrev Jv:=(uP1 0xbc174b471e4663b0ce00010f1)
private abbrev Jw:=(uVQ 0x3f7d79409247c94ade019e1e9e1e8df42401)
private abbrev Jx:=(uSz 0xcf138d9c321995963e9e58f9d04e3d10844f549c3)
private abbrev Jy:=(uFK 0x943232)
private abbrev Jz:=(uA 0xb1404a)
private abbrev J0:=(uA 0xbb4045)
private abbrev J1:=(uA 0xab4054)
private abbrev J2:=(uFz 0x98daf2816b43858629e64e3cfc904a460)
private abbrev J3:=(jU 6390164 0x9c76be58175d4a0525c38b005cc9e3fc982698d0)
private abbrev J4:=(jU 3181319 0xf16406802b)
private abbrev J5:=(uF8 0x1c4bbe0c6f9605df42816ab00005add880)
private abbrev J6:=(d 48 (d 46 J5 (uKp 0x3125e00de502de48208a6a4a8832dd2)) (d 46 J5 (uFz 0xc4978037940b79228a6a4a8832dd2)))
private abbrev J7:=(uAc 0x24880419008099)
private abbrev J8:=(uCt 0x832360440622b0b91622)
private abbrev J9:=(uN3 0x1362f47301142e1f20018c2b975f850)
private abbrev JAA:=(uAx 0x26c1103225844582202110422a4b605040)
private abbrev JAB:=(uSN 0x166d7981687ce38528e53e8f620)
private abbrev JAC:=(uCM 0x4d40c12a246c12a2)
private abbrev JAD:=(d 39 (uF3 0xb913018e602285dd1144b9d6048414bdf850) (uPz 0xb36bcc0b43da0423985203f29f7e20))
private abbrev JAE:=(d 39 (uF3 0x9917a39808a1774453c8006048572f4bd850) (uU6 0x1c8b037981687b408e1100606f3e8f620))
private abbrev JAF:=(d 39 (jU 3183120 0x846ee217931199b37af000) (jU 4233745 0x5081ba956811c2a3279ef8000))
private abbrev JAG:=(d 49 (uL 0x3448) (uI 0x92604748))
private abbrev JAH:=(uL 0x34c8)
private abbrev JAI:=(uAN 0x92f90b0)
private abbrev JAJ:=(d 49 (uI 0x48408871) JAI)
private abbrev JAK:=(jU 6394260 0x73d3d7d60bdd72985cae39602e89fcfc4c27f668)
private abbrev JAL:=(uMH 0xf41f977c5d0143d93e999b1c01d30fa781df8a10)
private abbrev JAM:=(d 39 (uAj 0xbc268b6e3b0221745a5cfc9a51fa0060a1597be28) (uU6 0x3c166d79816072391dd02385203f29f7e20))
private abbrev JAN:=(uEv 0x6278476bd618e39a80868260868001f9fbc0)
private abbrev JAO:=(uBH 0x26a354e102d)
private abbrev JAP:=(uKo 0x189e11511bd618e39a808682a1a431fbc0)
private abbrev JAQ:=(d 39 (uFy 0x10ae215018d405984b6a021ac184317bc0) JAP)
private abbrev JAR:=(jU 6324628 0xfdcc5faea738c625b0e2124c020a82c)
private abbrev JAS:=(uKy 0x3fff1575e27502217a82f12496e882a68f69364f412081440)
private abbrev JAT:=(uIZ 0x3278f4ebed6dd424da897cf890953f0)
private abbrev JAU:=(uAB 0x9c45412620202c48)
private abbrev JAV:=(jU 5280404 0x3a38fabd82e1e18b44045c4367a4079790)
private abbrev JAW:=(d 46 (jU 6396557 0x743ef95f5cfa140b58001fb4b80) (uZg 0x3a1f7cafae7d08130b58001fb4b80))
private abbrev JAX:=(uDo 0x7a07cb3f3793b0445d461792947ab103d387a9d19f42a20)
private abbrev JAY:=(jU 6396557 0x74e7cafae7d0a05ac002b5380)
private abbrev JAZ:=(uA 0xa94043)
private abbrev JAa:=(uP 0x4240d99a1)
private abbrev JAb:=(uPm 0x8b876a8711308794099e8890)
private abbrev JAc:=(uEH 0x2f13105dbb0e328fc79a24cf8909130)
private abbrev JAd:=(jU 6392212 0x2f93985d7a4a4248f9c6c05e736693ea4c4cc74)
private abbrev JAe:=(uA 0xa3404c)
private abbrev JAf:=(jU 5280394 0x3f2e9c808964001b)
private abbrev JAg:=(uFK 0x92302b)
private abbrev JAh:=(uK 0x834043426642)
private abbrev JAi:=(uIE 0x42e588043100809287)
private abbrev JAj:=(uFx 0x77c16a75d73dcf8f00f901272)
private abbrev JAk:=(uR 0x422020c2222c544422)
private abbrev JAl:=(d 40 (uAI 0x808bfd6386) (uDh 0x7050088713f4c686))
private abbrev JAm:=(d 52 (d 55 JAl (d 39 (uDk 0x1cba23ea5e9312888811302f90) (uQI 0x1fbf37d60bdcf4d324a618a2841829a0803f93f3648))) (jU 4227471 0x1385d4a9408a14390f220))
private abbrev JAn:=(uOK 0x1ff6497a454d31c33c35c14430410815d0441ec74ca)
private abbrev JAo:=(uA 0xa34051)
private abbrev JAp:=(uAA 0x82422062543623)
private abbrev JAq:=(uIE 0x42658804310080928c)
private abbrev JAr:=(uAk 0xa2616030926f4110113319283121)
private abbrev JAs:=(uA 0xb04045)
private abbrev JAt:=(uAA 0x92844043202056)
private abbrev JAu:=(s 4 8 10 0x2040c010322d461d4813)
private abbrev JAv:=(uFV 0x16132390230bcd05dc8030f13978e29)
private abbrev JAw:=(uAC 0xc78a2340404023222033)
private abbrev JAx:=(uNh 0x393700b51e24821f173978911)
private abbrev JAy:=(uEH 0x13337882edf871947e3c95cf5c909531)
private abbrev JAz:=(uA 0xae4048)
private abbrev JA0:=(uZN 0x7e9cd7002d27332263120362701e311)
private abbrev JA1:=(uCD 0xfb7cdf182f75d394c31450832e82007f27e3649)
private abbrev JA2:=(uAf 0x3edf37c60bdd74c992530c51420c12682007f27e3649)
private abbrev JA3:=(uPp 0x1dc2f1e384203100c767)
private abbrev JA4:=(jU 6394260 0x2739be305eeb94c264f1cb0173c9dcfdc984d669)
private abbrev JA5:=(jU 9634198 0x8fda8e2f25c08f2885e688a268a903785e2b9906c91a5fd28c14658000281)
private abbrev JA6:=(uVQ 0x3f9a4b80929a52af806787a7887a8d742421)
private abbrev JA7:=(d 34 JAv (uKm 0x881cbc82e1f3a01cfa3133d70191))
private abbrev JA8:=(jU 6359444 0xcc1ebec2ea3ed483ca83df07a93f688f1a3)
private abbrev JA9:=(uAN 0x908deaf)
private abbrev JBA:=(uIW 0x4e5ab21196be4d2790060a13a8e29)
private abbrev JBB:=(uNp 0x883cbc82e1f73d153a3133d32091)
private abbrev JBC:=(jU 6361493 0x3fbe307cbe60bc3e3f0b9c98b9e27d47d3f352329)
private abbrev JBD:=(uBW 0x4f5c99cdf182f749f3c78e2064c882134ea75a8a0641)
private abbrev JBE:=(uIW 0x3d75af8f661c622e8844f39d4a1e0)
private abbrev JBF:=(uEW 0x2f9f7f4f8e580bdd9b4471c70c3207b0cd87e3641)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JI,JH,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ].getD i JA) (fun i=>[(uFK),(uAQ),(uIC),(uHR),(uCP),(uBg),(uF1),(uCX),(uAd),((fun t=>jU (t%268435456) (t >>> 28))),(uBH),(s 3 7 19),(uCb),(uOA),(uMf),(uKu),(uCx),(uAm),(uB0),(uBv),(uBP),(uDb),(uWk),(uFb),(uJZ),(uGC),(uQI),(uS0),(uEv),(s 3 8 20),(s 4 7 20),(uCz),(uSL),(uAv),(uR7),(uKo)].getD i (uFK)) (uFK) 6 5 6
theorem uClB {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZBg x23 x11)
 (r1:bZAz x23 x11)
 (r2:bZAg x24 x23 x30)
 (r3:bZGJ x25 x30 x11 x9)
 (r4:bZx x25 x30 x11 x9)
 (r5:bZBg x25 x15)
 (r6:0≤x26)
 (r7:bZGJ x26 x30 x11 x20)
 (r8:bZx x26 x30 x11 x20)
 (r9:bZBg x26 x16)
 (r10:bZAt x27 x18)
 (r11:bZAt x27 x19)
 (r12:bZAE x27 x18 x19)
 (r13:bZKP x3 x4 x17)
 (r14:bZAy x19 x33 x12)
 (r15:bZJd x19 x13)
 (r16:bZDj x9 x14)
 (r17:bZAf x9 x14)
 (r18:0≤x9)
 (r19:0≤x20)
 (r20:bZCB x9 x20 x28 x31)
 (r21:bZAy x30 x28 x18)
 (r22:bZBM x30 x28 x18)
 (r23:0≤x23)
 (r24:bZAz x23 x30)
 (r25:bZE8 x11 x21)
 (r26:bZAt x22 x24)
 (r27:bZDk x31)
 (r28:0≤1+(-1)*x0)
 (r29:bZEv x28 x10 x0)
 (r30:bZBM x2 x10 x19)
 (r31:bZBO x30 x23 x11 x9 x3)
 (r32:bZCr x28 x18 x9 x3 x15 x2)
 (r33:0≤x19)
 (r34:bZEn x18 x23 x9 x2)
 (r35:0≤x32)
 (r36:bZES x6 x21 x9 x3)
 (r37:bZBn x5 x28 x18 x4 x9 x3)
 (r38:bZB3 x5 x28 x18 x4 x9 x3)
 (r39:bZB9 x8 x28 x18 x32 x9 x3)
 (r40:bZBs x7 x6)
 (r41:bZA2 x6 x7)
 (r42:bZAE x5 x8 x7)
 (r43:bZAE x7 x5 x8)
 (r44:bZMH x19 x33)
 (r45:bZA2 x19 x33)
 (r46:bZPb x18 x3 x16 x1)
 (r47:bZIX x10 x27 x1)
 (r48:0≤(-1)*x3+x4+16*x17)
 (r49:bZBM x19 x33 x12)
 (r50:bZPh x13 x29)
 (r51:bZLV x22 x10 x14 x1 x29)
 (r52:bZV x13)
 (r53:bZBP x26 x16)
 (r54:bZCu x18 x10)
 (r55:(0≤x10+x14+x1+2*x29∨0≤-1+(-1)*x10+(-1)*x14+(-1)*x1+(-2)*x29))
 (r56:bZCu x28 x2)
 (r57:bZB4 x15)
 (r58:bZV x14)
 (r59:bZDZ x17 x13)
 (r60:bZGm x9 x17)
 (r61:bZL5 x19 x33 x12 x14)
 (r62:bZHP x19 x13 x12)
 (r63:bZV x10)
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 32 (b 16 (b 8 (b 4 (b 2 jVb4 (b 3 (l jVte) (l (q jVtf)))) (b 6 (b 5 (l (o jVCX (q jVtg))) jVPR) (b 7 jVCT (l (q (a (a (a jVV jVy) jVG) jVS)))))) (b 12 (b 10 (b 9 (l (o jVCv (q (a (a (a jVs jVa) jVJ) jVl)))) (l (q (a jVFr jVAn)))) jVth) jVti)) (b 24 (b 20 (b 18 (b 17 jVVc jVRq) (b 19 jVDD jVB1)) jVtj) (b 28 (b 26 (b 25 (l (q (a jVR jVBf))) jVQa) (b 27 jVQb jVKv)) (b 30 jVtk (b 31 jVNR (l (o (q (a jVRQ jVJ)) (q (a (a jVRQ jVC) jVAV))))))))) (b 48 (b 40 jVtl (b 44 jVtm (b 46 jVtn (b 47 (l jVjU) (l jVto))))) (b 56 (b 52 (b 50 (b 49 jVb6 (l jVtp)) (b 51 (l (q (a jVCr jVd))) (l (q (a jVjV jVLO))))) (b 54 (b 53 jVCf (l (o (q (a jVEg jVc)) (q jVb7)))) (b 55 (l jVtq) (l (o (q (a (a (a jVB jVK) (v 1)) jVBu)) (q (a (a (a jVEX jVq) jVe) jVCI))))))) (b 60 (b 58 (b 57 (l (o (q (a jVHL jVH)) (q (a jVu (v 2))))) jVIg) (b 59 jVCw (l jVb8))) (b 62 (b 61 (l (o (q jVb9) (q (a jVER jVT)))) (l (o (q (a (a (a jVi jV0) jVI) jVq)) (q (a (a (a jVEu jV4) jVN) jVK))))) (b 63 (l (o jVtr jVts)) jVFT))))))
  (d 52 (uFK 0x92312f) (d 45 (bKA 0x366e3113810a57c97545aba3e040a25485f3830cd068444f2aa6468903302caf197dd2cf1bb004f660a224140c13c465f74b98013ccc1444a20162784d441f44e460ca70fcc0f9182f5a7181e7e3f58044f1f97c242623a9302128d10846f230f2a6c479208e1160deb33e3478f91feac2062663ecbc852178fd4883a34c444e7ce1aa5ab6b8e08200e5c005135e7e190886e64a887d1391130950f22274c446e7932969eb3d51e4404d722a773c04e62508c5e64abee444698119a5cf2f75d95c620ba68944d73e122c2c5c2509c4e90209866f8888042c3120d18e3018300e21107c49889236198494434008040106110820111a325841205c2819840432020560301e43) (d 54 (uAQ 0x984043202056) (d 55 (d 2 (d 12 JA (d 34 JB (jU 4229648 0x173bce7cc73a40f2c500497cde5))) (d 34 (bKA 0x1f6a215ba52698a28dc830fab9e78fe3ac4e0fea908e978110994e60ca40898cd6110581860480858108a5a58104244fcd5bcba18e3aa28ee407662af3ef1871f07f548267de6978110a52f4bb50a905ad5f1461cee1371b51c074f8ca5e3e7ebc987e5a42df3d5c10c1c626583327cd5a20c1953c42966f708c7a3f1f009bdc9e32848428fe9da8547ad6a396b498c95a36b74a4481083e231f28c61f0944d219bc5d40f21e2ada5cbb54a0607e74ae008944514c79c00cc10540d01e770818406542b27c13f53c599c81178b7a5290f4091084c049e2c8e54c5de010b8fed7a17e78f11e5c17aa7d2951ea5e8b062e50e0f44fe5dd056775a20c0d229f861d2b3b2a08282044c7c0f9044ecdc8926108566fe9daa507ae5ab15a34c30918640a5452810d9306602a3660a232b01484a671848c32052a2cb260cc0546cc144656029088be24c192a53) (d 31 (bKA 0x31d3d5816b457ec1e8316593403cccc4cb44d2f3c430610a150ac9e9cf9c35534ed71c10401cb800a26bcfc32110dc4264cd191544902350490a940441b57ad2a09) (d 53 JC (d 58 JL (d 8 (bKA 0x2b525bc30bc205bcb1c73cf3013440087d52051019409c9e75183c4274a10a401808a7ac0208103261093f952ed5287cb05f3f38a7d09c408be92e92495e8829e882d704b853aba41735df9c53e88710117d22e92495e8829e882d708a757482a67d91f8b938b67411716e8d1a30e824888e02ab8c6a45dc03061099a0d09e2ff200321817785205f04f78c4f05ea27a8100164149127104617cd12911a012413382293d7e19bc479705ea9f4a54f55e8b062e50e2e8ffaee81c846503127c5a423b54a063e5817cfc1607c1390234225d4a53e304117c78f97102df2426010c58efc0b01f08720234222ea528f8c10227c3c4680b3e484c0217afecbd7e139135ba03ae26e42319194f1c20e04a8f525227702307189970d49e33f82528c267f0d2128470af047315e0cea2bde430002a0d262a322433cdcaa4635014513342593e7f3504ba09d4b609f533aa4ca63d32f2168345b1f70fd93eaa51296c2443b5b8d8a23) (bKA 0xadea97e4910203e10ce28618e3913894f0154010823fe1c80d004a061160e0893cc58cb3cfcf0e9c19f5a9b175e3c0813e190a12a9fa102bf8720c423301a13e6d2f9f4c3c89f076667c144f9f5247bd781040919809c9e61d2a5730ce81142701f8a34f8041a8bcde5ea95831da854f85f3f0583e69c8119192ea52ae3c120f811f90499711a42bc021931ec97e92d638804478983e09a3e543f11410001021e8c1081f434e90690f2fbfa6fef0be1798dc6317ae9a763f82f782b0ada78c591e9e5739bd4415f8e3082099d11c9fc77f7d351bc2f862c49518c58d6759465807204010f3d86230519e67aade286105133a2313fe76a153f3f7265c04943d4a52f8063c214988788d3882523d3e6d73e2404530001782707abe28a1c1dc47d86c51801d3c1852e3cfae487ca9215f3ab010840c0cb06a4fb2211081f118f8977c210f47c94e04ba021021cc5879f953f303cc8bb59347e0598c62185261207979f090adff071c3450a2238182110808909022524c04211bdd0b04460cc0529152a4e0e60148e840358c5601642877dd3a210407c219c05e78208d38942e00aa00848e71063d52b1da854f82fcfe10d34f282384c24bd6596789a495bea64831178c13c0048234121cb7ecff3d51e2148f0b04c0b44cd098282000823c30883f1a7505cbffeeb4d3ed853be31bd7e5a953a8732d413c2384744d8a4c48946737f4a147b1a3092899b1209fe3bfc558afbf85f8e5c1fd4e5c773dcbd2ac1dc2184340f9ee38102c8e7fe8ae15cfe546125133a2793f0d8cb857993227c46a25d70f2cf5188b4b6d094042243d2ed5283d73749f8d02dc80da04f290d1a45269520e8342d324b28d35e2d82d96858420a06583f27c91a4d))))))) (bKA 0xe8622708a257a5d375210bf2f3051120b0689e554c8d120660595e097b4338a9ccc1024a2414278825ed1171982049838244f5a09)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,r63⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Js,Jr,Jt,Ju,Jv,Jw,Jx].getD i Ja) (fun i=>[(uAZ),(uNf),(uDb),((fun t=>jU (t%268435456) (t >>> 28))),(uAa),(uKm),(uBO),(uAw),(uDF),(uIY),(uZa),(uDy),(ua5),(uPm),(uMS),(uBv),(uCw),(s 3 8 20),(uOK),(uQr),(uTK),(uVQ),(uSi),(uAN),(uGC),(uQI),(uMZ),(uJZ),(uS),(uCG),(uAX),(uES),(uAd),(uNq),(uAe),(uac),(uSN),(uBH),(uEX),(uWI),(uBK),(uMG),(uKu),(uI),(s 5 10 9),(uIE)].getD i (uAZ)) (uAZ) 7 5 6
theorem uClC {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:bZBg x23 x11)
 (r1:bZAz x23 x11)
 (r2:bZAg x24 x23 x31)
 (r3:bZGJ x25 x31 x11 x9)
 (r4:bZx x25 x31 x11 x9)
 (r5:bZBg x25 x15)
 (r6:bZAz x25 x15)
 (r7:bZDW x19 x26)
 (r8:0≤x27)
 (r9:bZGJ x27 x31 x11 x20)
 (r10:bZx x27 x31 x11 x20)
 (r11:bZBg x27 x16)
 (r12:bZAt x28 x18)
 (r13:bZAE x28 x18 x19)
 (r14:bZKP x3 x4 x17)
 (r15:bZAy x19 x34 x12)
 (r16:bZJd x19 x13)
 (r17:bZAf x9 x14)
 (r18:0≤x9)
 (r19:0≤x20)
 (r20:bZCB x9 x20 x29 x32)
 (r21:bZAy x31 x29 x18)
 (r22:bZBM x31 x29 x18)
 (r23:0≤x23)
 (r24:bZAz x23 x31)
 (r25:bZE8 x11 x21)
 (r26:bZAt x22 x24)
 (r27:bZDk x32)
 (r28:0≤1+(-1)*x0)
 (r29:bZEv x29 x10 x0)
 (r30:bZBM x2 x10 x19)
 (r31:bZBO x31 x23 x11 x9 x3)
 (r32:bZCr x29 x18 x9 x3 x15 x2)
 (r33:0≤x19)
 (r34:bZAt x0 x26)
 (r35:bZGb x18 x23 x9 x2)
 (r36:0≤x33)
 (r37:bZES x6 x21 x9 x3)
 (r38:bZBn x5 x29 x18 x4 x9 x3)
 (r39:bZB3 x5 x29 x18 x4 x9 x3)
 (r40:bZB9 x8 x29 x18 x33 x9 x3)
 (r41:bZBs x7 x6)
 (r42:bZA2 x6 x7)
 (r43:bZAE x5 x8 x7)
 (r44:bZAE x7 x5 x8)
 (r45:bZMH x19 x34)
 (r46:bZA2 x19 x34)
 (r47:bZPb x18 x3 x16 x1)
 (r48:bZIX x10 x28 x1)
 (r49:0≤(-1)*x3+x4+16*x17)
 (r50:bZBM x19 x34 x12)
 (r51:bZPh x13 x30)
 (r52:bZLV x22 x10 x14 x1 x30)
 (r53:(0≤x10+x14+x1+2*x30∨0≤-1+(-1)*x10+(-1)*x14+(-1)*x1+(-2)*x30))
 (r54:bZV x10)
 (r55:bZV x14)
 (r56:bZDZ x19 x12)
 (r57:bZNs x31 x18 x30 x23)
 (r58:bZFM x13)
 (r59:bZBP x27 x16)
 (r60:bZDZ x31 x18)
 (r61:bZB4 x15)
 (r62:bZDZ x17 x13)
 (r63:bZEW x12 x13)
 (r64:bZL6 x10 x28 x30)
 : False := by
 exact Gap74.uci (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34)
  (b 32 (b 16 (b 8 (b 4 (b 2 jVb4 (b 3 (l jVtt) (l (q jVtu)))) (b 6 (b 5 (l (o jVCX (q jVtv))) jVPR) (b 7 jVVe (l (o (q jVEu) jVCv))))) (b 12 (b 10 (b 9 jVCR (l (q (a jVhq jVS)))) (b 11 (l (o jVDN jVtw)) (l (q (a jVEw jVAn))))) (b 14 (b 13 (l (q (a jVz jVZ))) (l (o (q jVcA) (q jVVf)))) (b 15 jVjS (l jVtx))))) (b 24 (b 20 (b 18 (b 17 jVjT jVRq) (b 19 jVDD jVB1)) (b 22 (b 21 (l jVty) (l jVtz)) (b 23 (l jVt0) jVBy))) (b 28 (b 26 (b 25 (l (q (a jVR jVCL))) jVQa) (b 27 jVQb jVKO)) (b 30 (b 29 jVBh (l jVt1)) (b 31 jVNR (l jVt2)))))) (b 48 (b 40 (b 36 (b 34 (b 33 (l jVt3) jVBe) (b 35 jVcB (l jVjM))) (b 38 (b 37 jVCZ jVVd) (b 39 (l jVt4) (l jVt5)))) (b 44 (b 42 (b 41 (l (q (a jVt6 (v 3)))) jVI3) (b 43 jVHf jVI5)) (b 46 (b 45 jVHE (l (o jVDW (q jVAC)))) (b 47 (l (o jVDW jVFK)) (l jVjU))))) (b 56 (b 52 (b 50 (b 49 (l (q jVjW)) jVb6) (b 51 (l jVt7) (l (q (a jVCr jVa))))) (b 54 (b 53 (l (q (a jVjV jVGk))) (l (o (q (a (a (a jVB jVK) (v 1)) jVBf)) (q (a (a (a jVEX jVq) jVe) jVCE))))) (b 55 jVFT jVCw))) (b 60 (b 58 (b 57 (l jVt8) (l (o (q (a (a (a jVt jVn) jVa) jVR)) (q (a (a (a jVI4 jVZ) jVy) jVU))))) (b 59 (l jVbY) (l (o (q (a jVGC jVc)) (q (a jVX jVr)))))) (b 62 (b 61 (l (o (q (a jV1 jVZ)) (q (a jVJ9 jVn)))) jVIg) (b 63 (l jVb8) (b 64 jVjX (l (o (q (a (a jVB jVu) jVa)) (q (a (a jVEX jVz) jVy)))))))))))
  (d 53 (d 2 (d 13 (uAZ 0xc0835240418120204320238a82) (d 7 (uNf 0x58774bc2007a00406f5e3a) (uDb 0x1821ad410d0908a408202715242))) (d 31 (bKB 0xe1a6e46727423393404d6605102026002e3ae26020e13e05c5418df0418284808184418d044057959180442823a0e041a6402040d0a14088a442a240288403f0b81069a85428502228640470a8900a20f0dc69b1b9c1711a720b60b134753ac3e23e8c0b8fae041e1794c16136044528b54d68fc8030f0b918bd70484a271a24281b0ece1e49832e409b102dd5dc210401a8e0883e19) (d 58 (d 55 Jb (d 54 Ja (d 57 (bKB 0x161d950512504616221d16a66666e71f1ce694494215dc0a42847883f4200463e518c3e27134865f1f503c871a0e62388c220152e008c477af040b03cc950e1a62a8f8a4ac10956dfbbf0c5010004d252a14a894244cbd0aa509038c0ca0581f41c08345a0a35242a1428050114885448051090fffb64c9011242991264e901a4860f4065ed4440c303281607c5fba60bdcb9261744f4c010f467d7e4d804233bb82e3b0d0e43c89003b2786020f119d590326f547a147c5652523fcea6f42021944f9e796bb3042833d37c04f6d3081210323301987c41f2d41f010de0431f698418208106083b30658f34d5041017ed5286240288465c420fcfe3e753f52086c13ea6754994cf4db90b41a2d9f72d400fea79e8f0d848878677c565253f81d8af50057cf9992f20203cdcf9f5040c1232e1407c6f95be02b43e986c1a06c1bb8802e5c340780880401c24660310fcff6a7ea410d827d4cea93299e9b72168345b291b8f41fd5f6d04988ca0741f087c56524a87f9f0e250900927ac6b360083c3f8d588202f8fc4f3552045229e493cb60d14a3f9e4665fe4c26a10858573a64a8d123d) (d 59 Jf (d 10 (bKB 0x3c2c2a2041f01220669638e7a481e832e102880c90461f6ae0a8f8a4ac8c1034fcb82f1fd84f0ba0442ea305e4a53d5880f7c7a787a35a684c021837ffb10f05d011918179294f56201ef8f4f0f46b4d098042c6bcd4ab4f4fcb8bc7e53427aa40885ea0bc4925ba20a7a20b3c1e4fafa416b3df94d10f54808be8178924b74414f4416783c9f5f482a63d17881780ebf3b242069fbdbca0494d294fd6019e1e9e1ca37d09004245ba51a3f7d7b824a694a78fb00cf0854c481e6da1220955eb60bd72d551f14959182168ff4459c084791481c3e248e8c8c8cf02787089e83d67a511c19f14ce0e500643f53bfd1167026290387c491d191919e04f0e113d07acf49e33e299c1ca00c8749f8a10b43fb8a7003f3a6065fc8fa4924f0b8c39ecfa7c43e13fa6c32c120e323361d87ffb8a701e98197f23e92493c2e30e7b3e9f0f27f4d8658242f4bc582f5cb5222f44814fbf131171f9f2040920e0743e3b) (bKB 0xf0b0a8223707a40d7d1e9e9ef3e64be078ec0e9bbe020a1232c1687d18689e6519413b2f934a3f1a0211e80041e3eb4242583ddaae0b8a834f8aca4fc8c105e3f7a795022177082f2529fa4009be6c2a40f402600c0217b7d78fde9e1740885e16179295b160905be3f526a849c30080430ab9151aa6a8160172f9a8d7a7905b0583a3a39f11e21f11f03e1e7d7021253df9f5d1e2810ca7494a438f0a1200d83d1ab004268bbf9f5e8f8472451cb3cf02e722e342e9b1e811e4a0884c756506547bfda9c0fc33e0be18b0207619b367db6297871f3c6b0ac84ccb815ffc510ee7ef8aca410956a117f3f5f11c91531fc09ce44e05e13a6c7a04792822105ceaca0ca6edfef48648f0331837d6c123d4d96cf6dbb0cc26319e42de84134d7afc61e21e99c691af4f20b60b0747473e4c43e23e07c3cfae0423279151aa6a8160172fba1ca8f88caca434fdedee03ab460fa919193f3807de248c8e1483e610be0060e313301b07c22c9fbebdc1248f9295bc033c21531237d09103088ca8521f9ec79509be0f744e0d3e67416bd17a23061099409c3e7dce0a680a222810b066010ee0cc9d59482069fbebca0493a4a53f5806787a787a37d09004245bd97ef0eb4a8117a0ba919196d214e8eca924a849430080307189980d03e7ef381344bf840398c44b0b6721d9e20c134201307df1efbb2020298ec1424a20160fb7f3c8491c098837ad2479a5a7b4f82c18289fe590a6d232a09c43086f1f469ec79509be0f7520d3e67416bd17a2306109930983f546a3043d515a1a175710bcd40ad84979c49e0267c6c212e8f4013846090b22e5d390f9404d47ce50039e1f1f47a3be383a1212c3c6975713a815b092f3893c04cf8d841e3d004e118242883974e4d01351f39400e787c7c98ef8e0e848444f7aa275682068715e304f25202b8439279e9589163d07da70689d34e4d42940c4347f9c57982f827405711c97cf90b8260b9f078bdc345eb5c9d14c18868f720f801e2401dc479e28426394c794004010509a160a43e103438af18ca405708724f3d2b122c7a0fb4e0c99a726a14a062183bce2bcc44e80ae2392f9f21704c173e0f17b864dae4e8a60c43073c3e0d00e7c8f39444787d51c9808083a4f4972c860a7be246c1f3c030408a0f0743e5f)))))) Je))) (bKB 0x373a116c1a810808021210b8a64d04adf010b0312a20086100402411a0b59e210511c008af810a0b))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[Jy,Jz,J0,J1,J2,J3,J4,J6,J7,J8,J9,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAI,JAU,JAV,JAW,JAX,JAY].getD i Jy) (fun i=>[(uGX),(uNh),((fun t=>jU (t%268435456) (t >>> 28))),(uUq),(uZg),(uAQ),(uAB),(uGj),(uU1),(uP1),(uHF),(uDM),(uYe),(uS4),(uSl),(uU),(uFV),(uIZ),(uU6),(uR8),(uR7),(s 4 7 8),(s 4 8 10),(uCD),(uBo),(uZN),(uNH),(uY5),(uAu),(uZP),(uZU),(uN2),(uEx),(uAe),(uAt),(uDt),(uTG),(uDk),(uD6),(uZ7),(uAd),(uDs),(uVn),(uCz),(uC8),(uLG),(uEL),(uA4),(uDl),(uKo),(uEv),(uAV),(uDQ),(uDx),(uAG),(uCA),(uDm),(uD5),(uBA),(uDn),(uN8),(uZY),(uFb),(uS0),(uSF),(uF7),(uBv),(uZb),(uQI),(uSH),(uVz),(uCB),(uBI),(uKp),(uJe),(uQG),(uAj),(uF8),(uCP),(uFy),(uML),(uWp),(uC0),(uA5),(uIg),(uEP),(uFz),(uHt),(uKz),(uVp),(uJp),(uGy),(uBh),(uQu),(uMf),(uBz),(uYL),(uF2)].getD i (uGX)) (uGX) 7 6 7
theorem uClD {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:bZAz x23 x11)
 (r1:0≤x24)
 (r2:bZAg x24 x23 x31)
 (r3:0≤x25)
 (r4:bZGJ x25 x31 x11 x9)
 (r5:bZx x25 x31 x11 x9)
 (r6:bZBg x25 x15)
 (r7:bZAz x25 x15)
 (r8:bZDW x19 x26)
 (r9:bZGJ x27 x31 x11 x20)
 (r10:bZx x27 x31 x11 x20)
 (r11:bZBg x27 x16)
 (r12:bZAz x27 x16)
 (r13:bZAt x28 x18)
 (r14:bZAE x28 x18 x19)
 (r15:bZKP x3 x4 x17)
 (r16:bZAy x19 x34 x12)
 (r17:bZGw x19 x13)
 (r18:bZJd x19 x13)
 (r19:bZDj x9 x14)
 (r20:bZAf x9 x14)
 (r21:0≤x9)
 (r22:0≤x20)
 (r23:bZCB x9 x20 x29 x32)
 (r24:bZAy x31 x29 x18)
 (r25:bZBM x31 x29 x18)
 (r26:0≤x23)
 (r27:bZAz x23 x31)
 (r28:bZE8 x11 x21)
 (r29:bZAt x22 x24)
 (r30:bZDk x32)
 (r31:0≤1+(-1)*x0)
 (r32:bZEv x29 x10 x0)
 (r33:bZAy x2 x10 x19)
 (r34:bZBM x2 x10 x19)
 (r35:bZBO x31 x23 x11 x9 x3)
 (r36:bZCr x29 x18 x9 x3 x15 x2)
 (r37:0≤x19)
 (r38:bZAt x0 x26)
 (r39:bZGb x18 x23 x9 x2)
 (r40:0≤x33)
 (r41:bZJv x6 x21 x9 x3)
 (r42:bZBn x5 x29 x18 x4 x9 x3)
 (r43:bZB3 x5 x29 x18 x4 x9 x3)
 (r44:bZB9 x8 x29 x18 x33 x9 x3)
 (r45:bZBs x7 x6)
 (r46:bZA2 x6 x7)
 (r47:bZAE x5 x8 x7)
 (r48:bZAE x7 x5 x8)
 (r49:bZMH x19 x34)
 (r50:bZA2 x19 x34)
 (r51:bZPb x18 x3 x16 x1)
 (r52:bZIX x10 x28 x1)
 (r53:0≤(-1)*x3+x4+16*x17)
 (r54:bZBM x19 x34 x12)
 (r55:bZPh x13 x30)
 (r56:bZLV x22 x10 x14 x1 x30)
 (r57:(0≤-1+(-1)*x11+(-2)*x16+(-1)*x13+(-1)*x32+3*x18+(-1)*x8+x33+(-1)*x3∨0≤x11+2*x16+x13+x32+(-3)*x18+x8+(-1)*x33+x3))
 (r58:bZV x13)
 (r59:bZEW x12 x13)
 (r60:bZD9 x9 x14 x29)
 (r61:bZB4 x16)
 (r62:(0≤-1+(-2)*x15+(-1)*x3+x17+x9+(-2)*x14+x18+(-1)*x1∨0≤2*x15+x3+(-1)*x17+(-1)*x9+2*x14+(-1)*x18+x1))
 (r63:(0≤x17+(-1)*x31+(-1)*x29+(-2)*x18∨0≤-1+(-1)*x17+x31+x29+2*x18))
 (r64:(0≤x28+3*x13∨0≤-1+(-1)*x28+(-3)*x13))
 (r65:bZV x14)
 (r66:bZB4 x15)
 (r67:bZV x10)
 (r68:bZDZ x19 x12)
 (r69:bZCu x18 x10)
 (r70:(0≤x31+(-1)*x18+2*x13+x30+x14+x1+(-1)*x23∨0≤-1+(-1)*x31+x18+(-2)*x13+(-1)*x30+(-1)*x14+(-1)*x1+x23))
 (r71:(0≤(-1)*x11+(-1)*x9+x14+x29+x18+(-1)*x3+(-1)*x15+(-1)*x2+x10+x28+x30+(-2)*x13+x12∨0≤-1+x11+x9+(-1)*x14+(-1)*x29+(-1)*x18+x3+x15+x2+(-1)*x10+(-1)*x28+(-1)*x30+2*x13+(-1)*x12))
 (r72:bZKV x29 x10 x18 x3)
 (r73:bZKr x9 x17 x13)
 (r74:bZDZ x17 x13)
 : False := by
 exact Gap74.uci (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34)
  (b 37 (b 18 (b 9 (b 4 (b 2 jVjY (b 3 (l jVtt) jVBv)) (b 6 (b 5 (l (q jVtu)) (l (o jVCX (q jVtv)))) (b 7 jVPR (b 8 jVVe (l (o (q jVEu) jVCv)))))) (b 13 (b 11 (b 10 (l (q (a jVhq jVS))) (l (o jVDN jVtw))) (b 12 (l (q (a jVEw jVAn))) (l (q (a jVm jVAj))))) (b 15 (b 14 (l (q (a jVz jVZ))) (l (o (q jVcA) (q jVVf)))) (b 16 jVjS (b 17 (l jVtx) (l (q (a jVh jVCr)))))))) (b 27 (b 22 (b 20 (b 19 jVjT jVVc) (b 21 jVRq jVDD)) (b 24 (b 23 jVB1 (l jVty)) (b 25 (l jVtz) (b 26 (l jVt0) jVBy)))) (b 32 (b 29 (b 28 (l (q (a jVR jVCL))) jVQa) (b 30 jVQb (b 31 jVKO jVBh))) (b 34 (b 33 (l jVt1) (l (q (a jVRn jVAs)))) (b 35 jVNR (b 36 (l jVt2) (l jVt3))))))) (b 56 (b 46 (b 41 (b 39 (b 38 jVBe jVcB) (b 40 (l jVjM) jVCZ)) (b 43 (b 42 (l (q (a jVtQ jVBA))) (l jVt4)) (b 44 (l jVt5) (b 45 (l (q (a jVt6 (v 3)))) jVI3)))) (b 51 (b 48 (b 47 jVHf jVI5) (b 49 jVHE (b 50 (l (o jVDW (q jVAC))) (l (o jVDW jVFK))))) (b 53 (b 52 (l jVjU) (l (q jVjW))) (b 54 jVb6 (b 55 (l jVt7) (l (q (a jVCr jVa)))))))) (b 65 (b 60 (b 58 (b 57 (l (q (a jVjV jVGk))) (l (o (q (a (a (a (a (a (a (a jVDn jVAn) jVk) jV5) jVHT) jVA) jV0) jVP)) (q (a (a (a (a (a (a (a jVG jVAj) jVL) jV3) jVJU) (v 8)) jV4) (v 3)))))) (b 59 jVCf jVjX)) (b 62 (b 61 (l (o (q (a (a jVER jVq) jVw)) (q (a (a jVC jVK) jVd)))) (l jVRL)) (b 63 (l (o (q (a (a (a (a (a (a jVcC jVP) jVT) (v 9)) jVAi) jVZ) jVe)) (q (a (a (a (a (a (a jVAX (v 3)) jVg) jVC) jVAg) jVn) (v 1))))) (b 64 (l (o (q (a (a (a jVT jV1) jVw) jVAq)) (q (a (a (a jVFq jVt) jVd) jVA0)))) (l (o (q (a jVu jVFX)) (q (a jVHL jVFE)))))))) (b 70 (b 67 (b 66 jVCw jVIg) (b 68 jVFT (b 69 (l jVt8) (l jVtq)))) (b 72 (b 71 (l (o (q (a (a (a (a (a (a jVt jVn) jVAT) jVa) jVK) (v 1)) jVR)) (q (a (a (a (a (a (a jVI4 jVZ) jVAf) jVy) jVq) jVe) jVU)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVJ jVC) jVK) jVd) jVZ) jVP) jVo) jVH) jVB) jVu) jVa) jVAf) jVI)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVHO (v 9)) jVq) jVw) jVn) (v 3)) jVM) (v 2)) jVD) jVz) jVy) jVAT) jVN))))) (b 73 (l (o (q (a (a (a jVM5 jVD) jVZ) jVP)) (q (a (a (a jVw jVB) jVn) (v 3))))) (b 74 (l (o (q (a jVb9 jVL)) (q (a (a jVER jVT) jVk)))) (l jVb8))))))))
  (d 47 (d 14 (bKC 0xe8290514088d0cc0b839b3eddfae0be316acd9b3ed3b5dc81b4afba50afb9200e4232c1a02f362f47301142ee8ae40030242b97bf0a0108eeb9cd9f6efd705f18b562c59b3ed3b5dc81b4afba50afb920170de5a32524a421af508f104c009148cb931c037202b94633a546325c40c0ce30cf2bca05bd1384d5d208a04a51e922782c60130be5243144a430d00fcf809148cb85d3cd81c1c7d2538b90038fb8b0b9b101b1379738f7ab26de74198ae5a5243144a42be1f42e7d880227df8033edf60c89ff48b50a02997cf9f983a0a114180d82e08fc8cb8fcfe00079fd5f2be0bf403fafc7c3f3f100fc4ff2ef8fbd780adf4126242a1e82f86186595ca0b7a282ea80efaa48a40e88f3564cbad8465c3d0030785697c500e07e3fd3f8f90be98451f8bf8fe9ca12958fd3fa5f9e12f1fc10224241a82f02810e40c4ac74440806f0cb6809242660605e1b0c088d043a1a7f71be58175d0e558c1e9d4fafb1000f04e3e8dc80aab708014a9d7c40b03e3214f10408c08cb8b8901bca05acd1453502c314c965e3f960b48c00a2032c1702e2a22b88c2e2406f2816b3410453502c314c965e3f960b48c00a2032e1802e228c2a22e46ee816a7c49043e3673f14200d01e1a45ba990a052811204a0900e120a025f) (bKC 0x104e90c08fc8cf118c0b99314906f4c99d1a34e97147e04294eee0a334221382e82b83e4f89e23d5d379cf8800f87fd1f07d3f0803f17d2f938f2e789fd7612724281f82e82206ac0b89706c82438c67428caea08b440c94e7ab92e0d9048708467428caea08b440d13e7a28c0b9c930379816c7518ce82d98aaaf09fc400a134261382e72b8392606f302d8ea108ce82d98aaaf09fc401112e72f43a0a9c21186939bbed6cc39423c2e8007cfdc00e11e6a624d16dc76046179a4bba0061e2b2f7c501010f4f429d07f4e4bd05303ee0a74f58d69c00a6853a0f68000f14f7029f7829c162242c2202e328dee824ad85facbc40a225140d02f0150201004620108a6090fe021a2f)) (d 57 (s 4 7 8 0x9918e408856149) (d 58 Jy (d 2 (bKC 0x10d150438824d8220645c8e3c96240a16e4a1a423209) (d 65 J1 (d 69 J7 (d 61 (d 10 Jz (d 8 (d 67 J4 (d 14 (bKC 0x110c9088cb8c02353ab90154e319d0a3944a750b840081032a1282f28b5fff4f45d0494d295bc034c3d4908f91a42f840131df5fffbe6e480e24a546a35152a8920912028d6644a84d9e4f1300404012503301f82e3f8ecd3a628089214c8932c0a85147c8990a5d1304dfa180181cea2c3d3af505da18b1943f449f3e2424fa60109be14ec8d24c0b84fd7a2187842dbf0ec206462167d102447344095449a35705c30879499c4842ef9870c3d08e10269ae9f2e1213f90a6fc3a84321428f0901208c84809222024991a8010050808a804e1210bbf3e27d21161014824362c82f28b4aaf41f9bae805a4e6645ca240ce03de200f99eb8a208e4e2b31404490a64499605428a3eae5df9304d21801718f309b69ce6efac17b9724c172b8e580bab3ef9309ccd01617eb8c02119e9d7a82ecf4a53d4c508a79313f3e2425e012600a223321902fffa69d31404490a64499605428a3e44c3dc5d1304fa1800c3032e1a82ea2229a12928a27) (d 35 (d 39 (uZU 0x2645e8e602285e74f20018c572f4bd850) JAB) (d 68 JAG (d 50 JAH (d 70 (bKC 0xed28b4149c4fcf756cf14ef0248674461833d264c8f11ce0015d10278d89a27208f0811e60d712022a4e3f8eb572044a228a63d600681a62a03c6c8240801423e7eeae7c17300e07a80f518d838807939049300e0140640c134341a02e9cfcf699fe33b01519a5a24924163c0e4826007d1320bdf0801822efd71f26eba08653a4a521c78909006c2e8d784013a1e14c0b84be26b377a861cb3cd34d1f49a26021ec800ff464908801720eb2b85fdca3384f3f9da990650c593160c6b1aceb5c4a114c8fd2b1e4f560c3a04164350105133a2502eb2b8c195c56e95eb1c528014c30c3e269767c4495ea20bec800a323321982e2ff79c6786bd9373987387173509071ae35cebaf129314e6724d6b1beb35d6b2b3b0305cc6a8126133a2982efc1f3b5f381707c8f27d8b928bb847ea9f8e8238a0151fe9a19) (bKC 0x10928b4ece29adab8c0e5f8e547babf38f2e7cd9b363ec9a934262504102fe8c1a7101935e5feff8cf03253f39077f838b819d838d71ae75db4a404aa300fde397e3e2a4548ea812613362582e38bf1c1876beb81f3c4fba896a1146c08173f8913200c3032c1902ef014f924c0b9cbf1cbb8937e71e5cf9b366c7d9354e28c11027e8c1a71017b4ed2b528ec9c63c6e8d478fec03511dd28f2952a3f518007e9c1311e04d41bbea1541201db3e3d01fad5c811288a298f5801a06a7a03c6c82408014a3e9ab9dba14ac416ef06c091fec8d26416371a41b1b4373a4e91fa4d8a9cf6d363edd360d8788082029db016724342b82e9c2c4f08a88deb0c71cd40434150d4f3f7801132e285710a80c6a02cc25b5010d60c4f2f7801131eb89cc4f08a88deb0c71cd04c10d05434863f78011b2e85710a80c6a02cc25b4130435830862f78011b1ed29cc0b89b89bcde42d4adce71f935b8426b16e0fb0ecab97fbe4e025e3cae3c9fc0c2c7c8cacac7ad387947538cd45d5b3fd5154ea01e2fecac3289cb4edfc69342f13b0221745a5e4a51fac00ba72309a0bbe8544017aee9a2edf2f895323447af4d4a952464f102798823ecf52e940ff628489101c2dec2b8c02c78cbfbb024b382b431f2f3f3131311f126247072e057f3e10126001c2cf97b90e6718c638d6e30a4870cb810b30c771dcf768b2a000bb1459f194590b2e0009b012513362682e53633cb3a24ca34c1392653ba895140848e1a54f9933000c3032e1a82e12ec1528b49c3f8d2685e2760442ea305e4a51f8f00f4e36989a3484fc40182bffff80d98481e3ba08691ace73c4e4a987c86f3c01f0905017aae9cfcfc9a5c799d00d322dd25290e3c03cf0001f80052682f78401929e3f3d23c4c4c35e4653a4a521c786c1e2346dc01328e9cc0b9e5fcf063dbbfbc1fbe4fd2f4bd2f797ced39444cc897cffe2053001b27ebab82ff7f89e018fe6dafe0382e01876038ae2b9aed4a008a88016024c395615a7aa020a6eba2e038e9ab7048d5ac626203f3f12600f25e129a51))))))) (bKC 0x118388d0d202d49e3f57a026dd9ec4d00f4a304b67c84f8401337f0928b4c4ecc8e27ff8568728045d017444896a102a2364989a044080a1000e303301a82ef27ff8568728045d117244896a102a2364989a044080a1000e303301a82edab8c073a1ce95f5cf93162cda5408440757c1891232013c1e7dc684712508310218ca7852bc110418010b1f385aea74a14b8a570084100000cc0e9c1528b4c4ecc87ffb0575f13da08c2f44c20be6596789c495cea648313609e001e8254901dbfe7f1a6e1d808d840bc94a3f48009a71b0a4d01f001e0144017beef27f1a6e1d808d848ba94a3f48009a71b0a4d01f001e0144017beefd8796ce40350b918c421d807b00061c00310ea05ef8400c134341a82eb8c1f2839db7d7979e0e0e1e0ce4e74b2213cffb1a48143de2ff318c7f5183d87f7cac7f3b83fbdc773dcbf3a41fddcb48e36f3fd5830fe3c9a812513342502e5c8bd8ea2d45de946818f3183469e11797b160080c2132e1782e1214c9e3d3afb5b33c06100486e44be7c484a1004e013b6e12fa9ce9dafae5d9c810e2c18914ac10200c7e93f2012bce2d2da3d595b39828179725145304040462faa7e600e434241802ec88c1508ec63d18f9af1f6339d78500486e497df244a208a013bbec4f38f463d3afb5ad58500486e44be7c484a208a012b6eed24b44fc853e6a2157a393390a28d42aa390a142784a208c28b86cc33a085af858630d330822bae9fc859f35885aef79d3c8587ba85a7bc49249244519f4463d318f1115f3922175e32b98b9a66182739eb8c039e473d5d7eeb9ecb2cf65a29909d2017f9f8a85564009d00c323321b82e7eaa534e9951214c8932688126844c3dc5d1304ca7800c3032c1982ee9cd3abeb97528099126609913e7d1304cb7a00c303261682ec4f2c9e3d3afb5ad58500486e44be7c484a1004e012b7f08ec31e847dd78fb19cebc280243725a177cb1687e013b8ec4f2c7a11ebd7dad6ac280243722d0b9f161687e012b7e12ea8c14c9e3d3afb59d78500486e44be7c484a1004e012b7f9347af5f6b3af0a0090dc8b42e7c585a1004e01336eea6a53))) (d 45 (bKC 0x118388d0a28132ee94754abb973088104ac11a42e512470013bce8d0a3063cd7962d0f4e30fd000a245140e02e206b0c388cb839e7b57d60bdd7a29e97a986086126496cfa5107eec9016c4ee79ed5f582f75ea697a986086126496cfa5107eec9015c3f028cb84d8220644b01068b04404220845496c0a0801242e5a523217) (d 8 (bKC 0x10c8d2032274e9472808ba7f8a840b3897440e84f10c8c0b911834e9472808ba5060c389150816b74410cae5b3caf2816f45058a085008312e8800f49eb9252814ec9c3912aa387a07d2e79ba08653a4a51fac03260f53a33e8504014c8eaa9aede81f2cf2dbc9d8222f162f2529b2c242d38874ea384a416c7e9ac908627e7e8e05e547c9454d5a898185c50716ee414c6e5fb13f3f4702f2a3e4a2a6ad44c0c2e28387932ee41546f395c80ae94295002010c9780000d45e928a3902523223) (d 70 JAC (bKC 0x388d0d0910f0c91d2528ec7a037451f4de4ea088bd42f12493744149a20b4e59a41661e9ac0b8218d80dc0402220f0994c06e0c60e2096279c13c11bd619619a82ec1a9f86a928125feb8cb157935c3fc013f0214f812a547a9ba3e85158816e15dee82589e118d006f58628219a82cc189fb78011b2ec0b8e2fc3b48df4e1e2e3e363636768a7e22264209eee0c434261802e21c5d8e04c44839d1307cf13eea25c05500249e8f32681698eb8bfaf89c023e3e8013e03058043a03158acd6d43f50a8f2786ee19dde717e383068c6fae07cf13eea25ac8d9163f8913200c3032a1802f287f0f87a9356602c23d294d930093887c05e59c70145cec0b8a0a38c2b58af6aca8ab3a3a3a7a862a8e68a9e12a4420042018dbf60e30e3d1d7c88081b9b1377288a6366208769fe06aa4a222e019daeb87f580b9c83d89d0f382026b1cf5402cab8a7b78612015d9fc38cf1d1dfb3e789f751291e88f916ecc8812a013d8e2686795e4025e19bd08140414c4b840f56ec928ec3f7e8e3e821789d40885ea0bc4924dd1051e0220b2003659a41922e9ab8c0d4780dc0402221e26263603e06e0da5e5fbf132357e149e020a3e022a2a6ad48a48282a0a7e202de1857ee2fc712ed831beb81f3c4fba896a3146c1813f3e4914720179ce43e0b1e3937a048f1c1dbc0a43c046409e40a125281502ec444f286795e4025e3b3a1028082989b78410cfe2686795e4025e399d08140414c4b840f56e151124c89d28ed129ac0b870e5cc98e64d5d0079f262c51b4a81125e0442013d5f4297361cf95f5cfa140b582bc814200f54eb9bf8fcbf13c0302cc7e7eafe0382e01876038ae2b9aed4a008a8808e3880401581622a02353ea2ae5fac71fd5fb83ef27cfa4d26aa65943d868cfad30c9049901a52ec379386c810ac855c19480ab642825d0421084d286412a247127848ef83e4909e02051eb8c1cc98e64d5f5cf93162cda5408440f47040a044201441e3ea3c238928418810c653c397ba0a000fd0fcd873e57d73e8502d60d5dc814200c3341e1182ec444f286795e4025e3b3a10281a7269e8240801232e9a19e57900978ece840a069cee824080104fe12fa3278f55f6b6e83d9252e8401367a2027c0114ee8cc0b8e9cf95f5cf93162cda5404448800095e104df1ab92528147a0f65c805548c6c3800f0763d407f090400a1032c1502fffe5d0492694a6f00c98429308f919f428411cce840524712508310218c8fc119e0a2351e1082e7d4925c49420c4086323f045433e0e4bf1a3a76beb976f6449a416ae7eb3f000c3341a1182e5f)))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩,⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,r52⟩,⟨r53,⟨r54,r55⟩⟩⟩⟩⟩,⟨⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩,⟨⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩,⟨⟨r70,r71⟩,⟨r72,⟨r73,r74⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JAZ,JAa,JAb,JAc,JAd,JAe,JAf,JAg,JAh,JAi,JAj,JAk,JAl,JAm,JAn].getD i JAZ) (fun i=>[(uZa),((fun t=>jU (t%268435456) (t >>> 28))),(uVQ),(uDa),(uA6),(uCc),(uGW),(uR),(uU0),(s 5 10 9),(uAA),(uP4),(uPi),(uPp),(uFx),(uCD),(uEL),(uQE),(uAN),(uK7),(uJZ),(uZP),(uP3)].getD i (uZa)) (uZa) 6 4 5
theorem uClE {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:bZAz x22 x11)
 (r1:0≤x23)
 (r2:bZAg x23 x22 x28)
 (r3:bZx x24 x28 x11 x9)
 (r4:bZBg x24 x15)
 (r5:bZAt x25 x17)
 (r6:bZAt x25 x18)
 (r7:bZAE x25 x17 x18)
 (r8:bZKP x3 x4 x16)
 (r9:bZAy x18 x31 x12)
 (r10:bZGw x18 x13)
 (r11:bZJd x18 x13)
 (r12:bZAf x9 x14)
 (r13:0≤x9)
 (r14:0≤1+x19)
 (r15:bZCB x9 x19 x26 x29)
 (r16:bZAy x28 x26 x17)
 (r17:bZBM x28 x26 x17)
 (r18:0≤x22)
 (r19:bZAz x22 x28)
 (r20:bZIQ x11 x20)
 (r21:bZIx x21 x23)
 (r22:bZDk x29)
 (r23:0≤1+(-1)*x0)
 (r24:bZEv x26 x10 x0)
 (r25:bZBM x2 x10 x18)
 (r26:bZCJ x28 x22 x11 x9 x3)
 (r27:bZCr x26 x17 x9 x3 x15 x2)
 (r28:0≤x18)
 (r29:bZEn x17 x22 x9 x2)
 (r30:0≤x30)
 (r31:bZES x6 x20 x9 x3)
 (r32:bZBn x5 x26 x17 x4 x9 x3)
 (r33:bZB3 x5 x26 x17 x4 x9 x3)
 (r34:bZB9 x8 x26 x17 x30 x9 x3)
 (r35:bZBs x7 x6)
 (r36:bZA2 x6 x7)
 (r37:bZAE x5 x8 x7)
 (r38:bZAE x7 x5 x8)
 (r39:bZMH x18 x31)
 (r40:bZA2 x18 x31)
 (r41:bZIX x10 x25 x1)
 (r42:0≤(-1)*x3+x4+16*x16)
 (r43:bZBM x18 x31 x12)
 (r44:bZPh x13 x27)
 (r45:0≤-3+x21+(-2)*x10+(-2)*x14+(-2)*x1+(-3)*x27)
 (r46:bZB4 x15)
 (r47:bZFM x13)
 (r48:(0≤(-1)*x23+2*x13+x27+x10+x14+x1∨0≤-1+x23+(-2)*x13+(-1)*x27+(-1)*x10+(-1)*x14+(-1)*x1))
 (r49:bZV x14)
 (r50:bZDZ x16 x13)
 (r51:bZHP x18 x13 x12)
 (r52:bZV x10)
 (r53:(0≤x10+x25+3*x13∨0≤-1+(-1)*x10+(-1)*x25+(-3)*x13))
 (r54:bZa x28)
 (r55:bZa x12)
 (r56:bZa x16)
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (ef5 jVcD jVBy (l (o jVCj (q (a jVcE jVz)))) (l (o jVCW (q (a (a (a jVp jVu) jVJ) jVC)))) (l (q (a jVGl jVAe))) jVTz jVaX (l jVT0) (l (q (a jVDc jVEa))) (l (q (a (a jVZ jV1) jVAP))) (l (q (a jVZ jVCr))) (l (q (a jVaE jVDU))) jVRq jVDD jVK6 (l (q (a (a jVcF jVBl) jVd))) jVT5 jVQ2 jVCH (l (q (a jVb jVBd))) (l (q (a jVMM jVS))) jVVg jVK5 jVBh (l (q (a (a jVs jVAG) (v 0)))) (l jVjZ) (l (o (q (a (a jVu jVb) jVJ)) (q (a (a (a jVGm jVb) jVC) jVAV)))) (l (q (a (a (a (a (a jVs jVg) (v 9)) (v 3)) jVM) (v 2)))) jVBo (l (o jVCk (q (a (a jVb (v 9)) jV7)))) jVC2 (l (q jVt9)) (l (q (a (a jVrj (v 9)) jVAr))) (l (q (a (a jVrk jVC) jVAV))) (l (q (a (a (a (a (a (v 8) jVs) jVg) jVy) (v 9)) (v 3)))) jVI3 jVHf jVI5 jVHE (l jVQ5) (l jVQ6) (l jVtC) (l (q (a jVD9 jVJf))) (l (q (a (a jVn jVt) jVAL))) (l (q (a jVCr jVX))) (l (q (a (a (a (a jVYp jVAA) jVAi) jVBs) jVKE))) jVIg (l jVbY) (l (o (q (a (a (a (a (a jVR jVAT) jVX) jVB) jVK) (v 1))) (q (a (a (a (a (a jVGA jVAf) jVm) jVD) jVq) jVe)))) jVCw (l (o (q (a jVr jVL)) (q (a jVGg jVk)))) (l (o (q (a (a jVQx jVAf) jVN)) (q (a (a jVFu jVAT) jVI)))) jVFT (l (o (q (a (a jVB jVv) jVFX)) (q (a (a jVEX jV9) jVFE)))) (l jVcG) jVCd jVEI)
  (d 7 (bKD 0x2e60c579d6813562cac300c6208d2620401082c9f33648a66d656608a5cd14c40060484f521401d47608343206253215022048fe4648d28fe2e60124f4a55f00cf0854c03e469881844650270f650d830c4c9a4086920902488ca462801e37d9c06b1c33404490a44499503428a183d0217888186064c2b0f4e66bc00a6128cea1844211e1078205081930903f043408d135a0880e2f86c186264d2224824092232918a00709f54b0ea94221b0618993e8240a9948c5002e3f0aa2869982f3a11a48be5ec2ea3d71e3cf9d18f0f0672660075a4fa9717631606109980d03d134916f3b80234918b24a8df892e8249e94abe019e1e9e11f23484040110b9f935d00b4f9992631206c9c0798803048ca0481ecbf29613881148a892795c1a2947f3c8dcbc4c262300540eaa269228247) (bKD 0x315e75d6009aaec71e094210188062cfc1426a301b0fd8d2648a7591c234acd727644f3bc5c52e4118b57529575c245e844398454b885e720b2df5e39a16408a817253d4c5981642108a44b0889979c82b8f7fb4c70b90230b4ba94ab970485e844398453d05e720aebc34ec827cef8bc560588e2eaf739cf26e57c01734002265e617d8c0b501a539d71e1751f508cd82eac6cecb4a4175288a7634212cbd79ca36038c4cd8741effb263c6282385d2f59659e26b25f0153200061ec17cc31490194f83423a278ac07970dfed31d8118585e4a53f38017812e00a7a0bc8444014c7ff1c76046161792947a47902f22214a130f417b1890550fcca1ff747de721da93b98638cc66392a84e9244243398820c8e627cc8cc072099b0fc3f91fa0efc014c2519d4810d09e20609a0f0803f5d047c5eaaf28b3133a72008124180d07ee9df5f9beb05ee7a7298628a1065d0400fe4fa6c9013bf8e5d11f52f3944440d817c802eef8e086811a26b41101c5fa2dd438a5e3c7084062018e7e0a37c22e0d011a5c14b8800aabf1802610d087820409a1007c3c3164917bb013f1e2eec440802cce0ea108e94bd05b9005c4e5a714032bf6cb42202190102881cae2aa47))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[JAo,JAp,JAq,JAr,JAs,JAt,JAu,JAv,JAw,JAx,JAy,JAz,JX,JA0,JA1,JA2,JA3,JA4,JA5,JA6,JA7,JA8,JA9,JN,JBA,JBB,JBC,JBD,JBE,JBF].getD i JAo) (fun i=>[(uFK),((fun t=>jU (t%268435456) (t >>> 28))),(uAj),(uCw),(uPl),(uCP),(uEH),(uMS),(uMf),(uP),(uW),(uJt),(uBH),(uAG),(uBg),(ua6),(uCk),(uCi),(uLG),(uBh),(uC5),(uMZ),(uS0),(uIV),(uF1),(uBP),(uF3),(uEz),(uQs),(uCy),(uN0),(uPp),(uAC),(uQI),(s 3 8 24),(uST),(uMA),(uQE),(uCc),(uS4),(uSF),(uGt),(uN2),(uML),(uBi),(uBW),(uJZ),(uKy),(uAB),(uCx),(uMe),(uP3),(uTC),(uAe),(uK7),(uBQ),(uSx),(uZH),(uIX),(uBA),(uFb),(uAu),(uKn)].getD i (uFK)) (uFK) 6 5 6
theorem uClF {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZBg x23 x11)
 (r1:bZAz x23 x11)
 (r2:0≤x24)
 (r3:bZAg x24 x23 x30)
 (r4:bZGJ x25 x30 x11 x9)
 (r5:bZx x25 x30 x11 x9)
 (r6:bZBg x25 x15)
 (r7:bZAz x25 x15)
 (r8:bZEE x26 x30 x11 x20)
 (r9:bZBg x26 x16)
 (r10:bZAt x27 x18)
 (r11:bZAt x27 x19)
 (r12:bZAE x27 x18 x19)
 (r13:bZKP x3 x4 x17)
 (r14:bZAy x19 x33 x12)
 (r15:bZJd x19 x13)
 (r16:bZDj x9 x14)
 (r17:bZAf x9 x14)
 (r18:0≤x9)
 (r19:0≤1+x20)
 (r20:bZCB x9 x20 x28 x31)
 (r21:bZAy x30 x28 x18)
 (r22:bZBM x30 x28 x18)
 (r23:0≤x23)
 (r24:bZAz x23 x30)
 (r25:bZIQ x11 x21)
 (r26:bZIx x22 x24)
 (r27:bZDk x31)
 (r28:0≤1+(-1)*x0)
 (r29:bZEv x28 x10 x0)
 (r30:bZBM x2 x10 x19)
 (r31:bZCJ x30 x23 x11 x9 x3)
 (r32:bZCr x28 x18 x9 x3 x15 x2)
 (r33:0≤x19)
 (r34:bZEn x18 x23 x9 x2)
 (r35:0≤x32)
 (r36:bZES x6 x21 x9 x3)
 (r37:bZBn x5 x28 x18 x4 x9 x3)
 (r38:bZB3 x5 x28 x18 x4 x9 x3)
 (r39:bZB9 x8 x28 x18 x32 x9 x3)
 (r40:bZBs x7 x6)
 (r41:bZA2 x6 x7)
 (r42:bZAE x5 x8 x7)
 (r43:bZAE x7 x5 x8)
 (r44:bZMH x19 x33)
 (r45:bZA2 x19 x33)
 (r46:0≤1+(-1)*x18+x3+x16+x1)
 (r47:bZIX x10 x27 x1)
 (r48:0≤(-1)*x3+x4+16*x17)
 (r49:bZBM x19 x33 x12)
 (r50:bZPh x13 x29)
 (r51:0≤-3+x22+(-2)*x10+(-2)*x14+(-2)*x1+(-3)*x29)
 (r52:bZV x13)
 (r53:bZV x10)
 (r54:bZV x14)
 (r55:bZB4 x15)
 (r56:bZB4 x16)
 (r57:(0≤x10+x27+3*x13∨0≤-1+(-1)*x10+(-1)*x27+(-3)*x13))
 (r58:bZHP x19 x13 x12)
 (r59:bZDZ x17 x13)
 (r60:bZNY x23 x16 x30)
 (r61:bZa x12)
 (r62:(0≤(-1)*x30+x10+x27+x29+(-1)*x13∨0≤-1+x30+(-1)*x10+(-1)*x27+(-1)*x29+x13))
 (r63:(0≤(-4)*x17+3*x13∨0≤-1+4*x17+(-3)*x13))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (b 32 (b 16 (b 8 (b 4 (b 2 jVb4 (b 3 jVB5 (l jVte))) (b 6 (b 5 (l (q jVtf)) (l (o jVCX (q jVtg)))) (b 7 jVPR jVVe))) (b 12 (b 10 (b 9 (l (o jVCv (q (a (a (a jVEg jVa) jVJ) jVl)))) (l (q (a jVFr jVAn)))) jVth) jVti)) (b 24 (b 20 (b 18 (b 17 jVVc jVRq) (b 19 jVDD (l jVPS))) jVtj) (b 28 (b 26 (b 25 (l (q (a jVR jVBf))) jVcH) (b 27 jVcI jVKv)) (b 30 jVtk (b 31 jVNR (l (o (q (a jVRQ jVJ)) (q (a (a (a jVIf jVR) jVC) jVAV))))))))) (b 48 (b 40 jVtl (b 44 jVtm (b 46 jVtn (b 47 (l (q (a (a (a jVFu (v 3)) jVc) (v 1)))) (l jVto))))) (b 56 (b 52 (b 50 (b 49 jVb6 (l jVtp)) (b 51 (l (q (a jVCr jVd))) (l (q (a (a (a (a jVKn jVAA) jVAi) jVBs) jVLO))))) (b 54 (b 53 jVCf jVFT) (b 55 jVCw jVIg))) (b 60 (b 58 (b 57 (l jVRL) (l (o (q (a (a jVB jVX) jVFX)) (q (a (a jVEX jVm) jVFE))))) (b 59 (l (o jVtr jVts)) (l jVb8))) (b 62 (b 61 (l (o (q (a (a jVGA jVc) jVy)) (q (a (a jVR jVr) jVa)))) jVCd) (b 63 (l (o (q (a (a (a (a jVy jVB) jVX) jVd) jVk)) (q (a (a (a (a jVIf jVD) jVm) jVw) jVL)))) (l (o (q (a jVCa jVFX)) (q (a (a jV2 jVCm) jVFE))))))))))
  (d 52 (uFK 0x92312f) (d 45 (bKE 0x89b3706d5c8c11a0e4d160124f12f887363cc78e0be3160bf3b162c7b9036953a8526e4885247cd1cc7182f11417ce8a28f649acd044d8f0887ef62a171ff2a7464e4122081241a0d83d0f2317238f04a1080c40316ce0a135180d83c48515a8c0618422f105d9d5c3cb3d46133d74252107c6e6433e4ccde20bb3b3401108a3c93c95cf5cb0b5310905ea52a12204c6ad819f0a6317882ed9e708c7a43a73d7425210743fb84c5c02d673011e23262678c3c1913913a64095d819f0a66f105d97f33cc1e7a4103e73d7c65290803fb882f5f305ec617e65c1e173f30c1793931f21279084e17596f42cb22f92c38b3c390b4c91ca04c70508a130a01e479091bc84850241) (d 55 (d 5 JAs (d 43 (d 56 (bKE 0x86cd46033e894bb54a1d2c1fc5f98253ca08e13092f59659e269256fa9920c45e304f000a08d24870b71fcd30e4046c245d4a53f28009be6c29e80f801006210b15f65fc20262dc401d427081062448c24026e01326cc813c7824430539fae8ae0248f46138560405002e0083d1a30784a9f17f8414c1f8437c17db03f7d9b3ed7032a076ff3ed0367f8001148297cd10f12f544c45c02d673011e1f436780404441c47d13219f52ed42a4d6339cdf182f75c82784c9e39602e793b9fb9309acd20c3232a1803e4c55296218e50433ef562976a943fcf08c7e60bab19d8d8d9f1c6dce21a4888727367290a58c0c1c6266c39078fd3a38ce2046a4c924905a038a2841003c8410f6482f1a2086287fe921d7894563b38c3e31784523084412d08303b3a2470718a190d01e79bfde579fa7c17eae3f4385cae7ae9d458ec42210807cf5ca010091e393fef58acbe552241fde9e9c3936171ebce53d64404b819c4c883e775e79ee309a82c5dcaf5c3cb108025c03342521098dfe3d5872e16e2f30f241a0f80a061141a0c83c7829c0e2c60a38e19ea1e480583e1c102285025079715a940990816670a19f52ed5281ff30981308e00914f9e7afcf08220f4bb033780d8139b0c8248665f6ac47f2308a58408a453c92795c1a2947f44765e2211400518418646643607a779be305eeb94c264f1cb01744f67e26139b34830c8ca05c0f5296064a110110810d2d010c84162b815a4f) (bKE 0xd910c06f56293eed42a741f8bd8005a9c811a112ea529f18208be3c7cb88177426210bdef647f4cd70029f501c90e5073e40003c4004e9c3c18248602d078f4d39bc417213a423c271840081040047e74690850ef39bfdd0573e9e0beac04748c2cacf5af43010000f3f440003e78c8d7a8a97951101cee5f3d727898e408c2e2f38b3cb9f2349975f19c01211b7c5f478463880882e4592f5c5b2ee4750bdc31c0044296bea33ca0850cfa976a9426b563262a94a6033e1319bc22a6cf860800841123e0f85f97a292510999e263378454d9f1c82c3247b1f0bf2f0424a211b1f93700b599c39f12411f2e75e24441c5f867d4bb54a135add93154a5023d)) (bKE 0xd9a8c067d1290f0583cbe60bc3df9ce7e3481f033d200899fbe33948572fab0842e0055678c0131cca7b088420dc9e8990cfa917308bc41767a529e9e18453c979373ee585a9884f1f8aa52c4f560c067d4b18870040c8898105050d0c848080a04c44a0a02d8584984c308bbd73ed877029629fb201600738cf10e08114221103c33ea42f39be305ee7b2cb3d9e4f1c00cf2680015b9fb970bacd217c3e2a94b911246808080464440660a41cf3f5b3b3ab8e1080c4027c167f950229))) (d 12 (bKE 0xadb39090cfa91f4960ba3dae572bb5d96e0c512cc10cdf98475fc234281e4276067ddaa507ef22e008944515700330415011e50d1c308aafff7f8933b88394a7e7cf974dcc89281cf57fc04f374e14003212423301c83d8d2f9c3f0c7df89a902290c14491e4b930428b393f468784d4f3c1ec640698ca33ac4a0a4699e78e307a8e406afe575d30315469ea54f55c8f8f2c795c569267f1585736344339fadc88a123a886a2303a6f846850225) (d 54 JAo (d 3 (bKE 0x3519e5120950a07) (bKE 0xe1a9f7cf55a94bc0c25d90f3e2c1c1c3c28603a3e9a8a3845f7cba281385683a421960a254921e810a879085a4c57190c830820a150dc1f63b74a940fc2f3428514e1011744b92244ad0814d081660cb829e8c2ef78e5bf9c07e988dc41c843933a74e964e89832818f93d118d069faf088004908ce8820f7f07dc632de202cfc87bac6b58c6808f48000f0f34e8f0b7cf6691cdfee1c04e10df05f6c084e262cd8fb27c05270ff3446a9aa32438fc7875dfd22e483a073c32de48e1e9910e08114220f83ed3241d038a585cc91c3d3221c102284c2007bac03a5d22946c00f0ca32746382045090420fcb13941f562b3ea43ee2b8f8228a69830412810498e39249801175c7eae5f8fc8a0423c385106c2854e3c7952a64026e7f1ecfa854fec4c8b81f9f8e3a858002c4104a04118b9d524c00a78e3f9e16878bf3eb1ad20088422e0843f397523c013efea0e6ff281bddf0c5a10a4cd9b36553828100030a7c00004d18b069ead068004108cf8860fbf88e4897004793eaa2aa9841a202e4120f3572880800b36fb7f527d8fbe98b09b022a059e947aa40160f07988a538cd978e1e176bfabe5f77f9c38b00baea500b221c387060c000360d83f1d8810bb4fd693e7d3e67a7d85dc9ee339fae5b8c03292d0023f39dbcf0af3fc5f13f7273cdf8e0bef49f6a6c9e9f1e243863cc4894d3d4f5d4a90e4486f97dbf623505da5e7879616164120f84fd1e0f8dcbcf3ec46a0b1772bd70f2c2c2c8241f09fa3c25c7e9623031a0b910110218721a9f7aad4b8e08e2f8c17b9ecb2cf6b8a3a419f4a18a4cfcc34d9242dbfe719cbe6175eb2907e53948c0563231949f5214b191830c4cc8640fb1dba54a0fc5f0f05a9c8119192ea52ae3c120f811f90499711a429c4218dddfb8b5ae015698e38c7920000e0063c0f32c1c182266c2c07bf83f07896f1017e43dd635ac63405a4111079b421485838808e8680fb348f37fc579d82410ebe0bf571fa1c2e573d74fb148ed1c1f3f5270e8b48727fd58ad37caa4483fe9e0b84317c60bdd75e5ca0bc831f4a18a267e61936490aede3e9f05c218be305ce79eccb94179063e943144cfcc326c921859f2c837be40d1260028481845460300f5a59)))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r32,r33⟩,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,r49⟩,⟨r50,r51⟩⟩,⟨⟨r52,r53⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,r63⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcR {zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zsec zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r14:(zy≤1))
 (r16:(zF≤1))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))→((((zth-zm)-zi)-za)=(2*zR))))
 (r22:bZDU zo zg za zR zth zm zQ)
 (r29:(zg1≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r41:((zg>0)→(((zm+zi)-ze)≤(za+(2*zQ)))))
 (r42:(zyy≥0))
 (r44:bZGH zX zk zH za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r54:bZE9 zg1 zzd)
 (r58:bZGv zg zi zR zth zm zh zP)
 (r59:bZOf zd zg zg1 zP)
 (r63:(((zR-zT)%16)=0))
 (r64:(((zg1-zzd)%2)=0))
 (r88:((zg1-(zg1%4))≤zsec))
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(2*zi))+(2*zP))+(3*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx6:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/16)
  let zdq10:ℤ:=((zg1-zzd)/2)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uClB (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq10) (x13:=zdq11) (x14:=zdq12) (x15:=zdq3) (x16:=zdq7) (x17:=zdq9) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=zmx1) (x25:=zmx2) (x26:=zmx6) (x27:=zmx8) (x28:=zo) (x29:=zsec) (x30:=zth) (x31:=zy) (x32:=zyy) (x33:=zzd)
   om30
   om5
   om22
   om28
   om15
   om16
   om151
   om144
   om131
   om132
   om123
   om142
   om113
   om147
   om60
   om111
   om2
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r29
   (om190 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om133 r58)
   (om120 r59)
   (om262 r63)
   (om82 r64)
   (om152 r88)
   (by clear * - no;omega)
   om146
   om287
   om154
   (by clear * -;omega)
   om154
   om93
   om6
   om478
   (by clear * -;omega)
   (by clear * -;omega)
   om475
   om8
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx5:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx6:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/16)
  let zdq10:ℤ:=((zg1-zzd)/2)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uClC (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq10) (x13:=zdq11) (x14:=zdq12) (x15:=zdq3) (x16:=zdq7) (x17:=zdq9) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=zmx1) (x25:=zmx2) (x26:=zmx5) (x27:=zmx6) (x28:=zmx8) (x29:=zo) (x30:=zsec) (x31:=zth) (x32:=zy) (x33:=zyy) (x34:=zzd)
   om30
   om5
   om22
   om28
   om15
   om16
   om81
   om42
   om151
   om144
   om131
   om132
   om123
   om113
   om147
   om60
   om111
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r29
   (om102 r30)
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om133 r58)
   (om120 r59)
   (om262 r63)
   (om82 r64)
   (om152 r88)
   (by clear * - no;omega)
   (by clear * -;omega)
   om8
   om6
   om571
   (by clear * -;omega)
   om681
   om287
   om384
   om93
   om478
   om474
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx5:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx6:ℤ:=(max (0) (zth-zdq0-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/16)
  let zdq10:ℤ:=((zg1-zzd)/2)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uClD (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq10) (x13:=zdq11) (x14:=zdq12) (x15:=zdq3) (x16:=zdq7) (x17:=zdq9) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=zmx1) (x25:=zmx2) (x26:=zmx5) (x27:=zmx6) (x28:=zmx8) (x29:=zo) (x30:=zsec) (x31:=zth) (x32:=zy) (x33:=zyy) (x34:=zzd)
   om5
   om41
   om22
   om33
   om28
   om15
   om16
   om81
   om42
   om144
   om131
   om132
   om201
   om123
   om113
   om147
   om60
   om31
   om111
   om2
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r29
   (om102 r30)
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om133 r58)
   (om120 r59)
   (om262 r63)
   (om82 r64)
   (om152 r88)
   (by clear * - no;omega)
   (by clear * -;omega)
   om146
   om474
   om699
   om286
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   om93
   om8
   om571
   om154
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om478
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/16)
  let zdq10:ℤ:=((zg1-zzd)/2)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uClE (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq10) (x13:=zdq11) (x14:=zdq12) (x15:=zdq3) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=zmx1) (x24:=zmx2) (x25:=zmx8) (x26:=zo) (x27:=zsec) (x28:=zth) (x29:=zy) (x30:=zyy) (x31:=zzd)
   om5
   om41
   om22
   om15
   om16
   om123
   om142
   om113
   om147
   om60
   om31
   om111
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om17 r22)
   r29
   (om129 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om120 r59)
   (om262 r63)
   (om82 r64)
   (om152 r88)
   (by clear * - no;omega)
   om93
   om681
   (by clear * -;omega)
   om6
   om478
   om475
   om8
   (by clear * -;omega)
   om18
   om181
   om264
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (0) (zth-zdq0-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx6:ℤ:=(max (0) (zth-zdq0-zh-1))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/16)
  let zdq10:ℤ:=((zg1-zzd)/2)
  let zdq11:ℤ:=((zg1)/4)
  let zdq12:ℤ:=((za)/2)
  exact uClF (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=zdq0) (x12:=zdq10) (x13:=zdq11) (x14:=zdq12) (x15:=zdq3) (x16:=zdq7) (x17:=zdq9) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=zmx1) (x25:=zmx2) (x26:=zmx6) (x27:=zmx8) (x28:=zo) (x29:=zsec) (x30:=zth) (x31:=zy) (x32:=zyy) (x33:=zzd)
   om30
   om5
   om41
   om22
   om28
   om15
   om16
   om81
   om282
   om260
   om123
   om142
   om113
   om147
   om60
   om111
   om2
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om17 r22)
   r29
   (om129 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om191 r54)
   (om38 r54)
   (om283 r58)
   (om120 r59)
   (om262 r63)
   (om82 r64)
   (om152 r88)
   (by clear * - no;omega)
   om146
   om8
   om6
   om93
   om578
   (by clear * -;omega)
   om475
   om478
   (by clear * -;omega)
   om181
   (by clear * -;omega)
   (by clear * -;omega)

end ProximityPrize.SubmissionBinaryLower.uhf
