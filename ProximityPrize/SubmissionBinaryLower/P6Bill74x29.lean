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
private abbrev JA:=(uA 0xa34053)
private abbrev JB:=(uUx 0xf358c6fc4146101700bc41b)
private abbrev JC:=(uB0 0x2786e4e2713a7cbb2601f412627099c327c75e01f41099)
private abbrev JD:=(uAB 0x8156606141566164)
private abbrev JE:=(uMf 0x2fc00764ae1c38da52e43f8f0f62c1411350acf8d91)
private abbrev JF:=(d 47 JE (uS5 0x17e002301408106c29526a4e0c0f326149152a159c23))
private abbrev JG:=(uCX 0xbf001d86b870e362cdab1f6b8f0f62c2c915362d9f23)
private abbrev JH:=(uBW 0x17c289a11947d1f4545ca3ea2e73c02e0030a329a5ea3)
private abbrev JI:=(uBH 0x29a1569d8a1)
private abbrev JJ:=(jU 6427154 0x8e2f59ab6b363d4aa556119f69788519d846dda3)
private abbrev JK:=(uEJ 0x200e3f09c8211808920129803e282189c1c1905e23)
private abbrev JL:=(uA 0xb9404c)
private abbrev JM:=(s 4 12 19 0xa708f14303d170581002a2512522548f51f06216220617c675225170c)
private abbrev JN:=(jU 7344662 0x1c049678d6cd005824320a2466a54d2b04367c1a28f97d7bf20bf063)
private abbrev JO:=(uG 0x127201688244)
private abbrev JP:=(uGx 0xa1a3fd1df3d5b22d923d0a2452081a94bc42a14c4dcb24a81023e4fa8)
private abbrev JQ:=(jU 7506452 0x19de4f2bb9dcee9b96b2442f9f62fbc5c59372eb885f6ac3)
private abbrev JR:=(jU 7344662 0x19dc1f3b1d8ee5eaf979ebcf042f3cd8bc3c2f45a5d5e2fbc10be3)
private abbrev JS:=(d 39 (ua6 0x1388fd2bd7c35e13e25e56235f9fc467f2593fde4f860304e3b3d92db8d38c46b93e984c459) JK)
private abbrev JT:=(uDy 0x7d2b23cc1b9af173c4146150805a62176c41b)
private abbrev JU:=(uA 0xa24053)
private abbrev JV:=(uA 0xad4249)
private abbrev JW:=(uB0 0x1c646ca660a4c8f1c3f2c31c317c713c81cb0a31b)
private abbrev JX:=(uP 0x466099ba8)
private abbrev JY:=(uR8 0xf24e1c42c51e33946809fb8a52a0)
private abbrev JZ:=(uR 0x9740254821202b4027)
private abbrev Ja:=(uD 0x13982c)
private abbrev Jb:=(uD 0x17902d)
private abbrev Jc:=(jU 5310993 0x7af62ecfc9c7434430044445d7)
private abbrev Jd:=(uP 0x58488102e)
private abbrev Je:=(uA 0xa54048)
private abbrev Jf:=(uAA 0x93454420204a46)
private abbrev Jg:=(s 4 8 7 0x846c4d1010254b)
private abbrev Jh:=(uA 0xa44052)
private abbrev Ji:=(uA 0xab424a)
private abbrev Jj:=(jU 7440792 0xe31f3fb87f7d6c6563e967181808118000adaced63)
private abbrev Jk:=(jU 4196884 0xa1b987064a1075bc652941a196c64b81731)
private abbrev Jl:=(uEg 0x424120c141454a101e124717)
private abbrev Jm:=(jU 4264590 0x79ace339c5f2b008f8f8859)
private abbrev Jn:=(jU 8555033 0xb930feefbe3bc75e634b8bf0e1c338ca63299f054d98a12a2a3df0e5a83)
private abbrev Jo:=(jU 6359576 0xcc1e7ec3f944c5c00c3c3c74c78547c5cc0b43)
private abbrev Jp:=(uDC 0xf81d4e1305798793857d3bc42af1794011ea61d33a4cba8f080f041e0f1eb8f54025d13a3)
private abbrev Jq:=(uOs 0x209236098480251234262c030180d06a6340e44d01008604c0301a8d481)
private abbrev Jr:=(jU 7508381 0x2b9f1bef7f25c7979eaeabcaed4578330ebc70701cc3cf154de1e16abf70e3c71713)
private abbrev Js:=(uC0 0x65cf99ce179c7f0571c807d629e99aa8089a282ba20aa3a3)
private abbrev Jt:=(uA 0xa24050)
private abbrev Ju:=(uA 0xaa4148)
private abbrev Jv:=(uU8 0x3c797b1764a581e1a1e3a62846167514cb0)
private abbrev Jw:=(uBX 0x1fa7e5f9e17cf1e64d1913ebc782045cb911249f7f240908)
private abbrev Jx:=(jU 5310871 0xf33d7b17695607aa3ce98e0183880a7ea6b0)
private abbrev Jy:=(jU 5310999 0x3c65af62ec94b0743c74c30048c003114cb0)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JF,JE,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT].getD i JA) (fun i=>[(uD),(uP),(uAB),((fun t=>jU (t%268435456) (t >>> 28))),(uBP),(uDx),(uDh),(uSr),(uKu),(uBh),(uS5),(uTQ),(uLB),(uAc),(uEi),(uK),(uBH),(uHG),(uO2),(uFv),(uA4),(uWf),(uAo),(uOP),(uEB),(uAV),(uCJ),(uLl),(uI),(s 3 11 26),(uL7),(uEH),(uYn),(uDX),(uBq),(uH4),(uMy),(uSG),(uZF),(uB4),(uI4),(uQW),(uBm),(uEx),(uEr),(uEh),(uKg),(uUx),(uAS),(uCq),(uGG),(uDz),(uEX),(uFa),(uDy),(uHv),(uCW),(uFi)].getD i (uD)) (uD) 7 5 6
theorem uCnC {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:bZBg x21 x10)
 (r1:bZAz x21 x10)
 (r2:bZGw x22 x21)
 (r3:bZGG x22 x21 x8 x19)
 (r4:bZEd x22 x21 x8 x19)
 (r5:bZBf x23 x22)
 (r6:bZCX x23 x8 x22)
 (r7:0≤x24+x18+x3)
 (r8:bZAV x24 x35 x2 x18 x3)
 (r9:bZBz x25 x28 x35 x0 x3)
 (r10:0≤x26)
 (r11:bZGJ x26 x31 x10 x8)
 (r12:bZx x26 x31 x10 x8)
 (r13:bZBg x26 x15)
 (r14:bZFC x2 x3 x16)
 (r15:bZAf x5 x11)
 (r16:bZC3 x17 x34 x12)
 (r17:bZAf x18 x13)
 (r18:bZDj x8 x14)
 (r19:bZAf x8 x14)
 (r20:0≤x8)
 (r21:0≤x19)
 (r22:bZCB x8 x19 x27 x33)
 (r23:bZAy x31 x27 x17)
 (r24:bZBM x31 x27 x17)
 (r25:0≤x21)
 (r26:bZAz x21 x31)
 (r27:bZE8 x10 x20)
 (r28:bZDk x33)
 (r29:0≤x0)
 (r30:0≤x35)
 (r31:bZCa x27 x9 x0)
 (r32:bZBM x1 x9 x18)
 (r33:bZAt x28 x23)
 (r34:bZHR x28 x3)
 (r35:bZBI x29 x24)
 (r36:bZEY x29 x25)
 (r37:0≤x18)
 (r38:bZCr x27 x17 x8 x2 x15 x1)
 (r39:bZEn x17 x21 x8 x1)
 (r40:0≤x34)
 (r41:bZES x5 x20 x8 x2)
 (r42:bZBn x4 x27 x17 x3 x8 x2)
 (r43:bZB3 x4 x27 x17 x3 x8 x2)
 (r44:bZB9 x7 x27 x17 x34 x8 x2)
 (r45:bZFU x7 x27 x17 x34 x8 x2)
 (r46:bZBs x6 x5)
 (r47:bZA2 x5 x6)
 (r48:bZAE x4 x7 x6)
 (r49:bZAE x6 x4 x7)
 (r50:bZHW x2 x3 x16)
 (r51:bZNz x17 x34 x7 x5 x11 x32)
 (r52:bZE8 x12 x32)
 (r53:bZE8 x13 x30)
 (r54:0≤-1+x29+x9+(-2)*x27+(-2)*x14+(-2)*x34+(-1)*x32+(-3)*x30)
 (r55:bZV x13)
 (r56:bZV x14)
 (r57:bZV x27)
 (r58:(0≤x12+x13+x30+x14+x34∨0≤-1+(-1)*x12+(-1)*x13+(-1)*x30+(-1)*x14+(-1)*x34))
 (r59:(0≤-1+(-1)*x27+x9+(-3)*x3+(-3)*x21∨0≤x27+(-1)*x9+3*x3+3*x21))
 (r60:bZa x16)
 (r61:(0≤-1+x21+(-1)*x8+(-1)*x14+(-1)*x5+(-2)*x2+(-1)*x1∨0≤(-1)*x21+x8+x14+x5+2*x2+x1))
 (r62:(0≤-1+(-1)*x11+(-1)*x27+(-1)*x1+(-1)*x18+(-2)*x3+(-1)*x8+(-1)*x2+x30+(-1)*x21∨0≤x11+x27+x1+x18+2*x3+x8+x2+(-1)*x30+x21))
 (r63:(0≤-1+x21+(-1)*x10+(-1)*x26+(-1)*x31+(-1)*x8+x15+x14∨0≤(-1)*x21+x10+x26+x31+x8+(-1)*x15+(-1)*x14))
 (r64:(0≤-1+(-1)*x2+(-1)*x3+6*x16+x17+x18+(-1)*x13+(-1)*x8+2*x14+x9+(-1)*x1+(-1)*x4+2*x30+(-2)*x21+x6∨0≤x2+x3+(-6)*x16+(-1)*x17+(-1)*x18+x13+x8+(-2)*x14+(-1)*x9+x1+x4+(-2)*x30+2*x21+(-1)*x6))
 (r65:(0≤-1+x21+(-2)*x10+(-2)*x26+(-2)*x8+2*x15+2*x14∨0≤(-1)*x21+2*x10+2*x26+2*x8+(-2)*x15+(-2)*x14))
 (r66:(0≤(-1)*x26+x3+2*x17+x18+(-1)*x31+2*x27+x1+x30+x14∨0≤-1+x26+(-1)*x3+(-2)*x17+(-1)*x18+x31+(-2)*x27+(-1)*x1+(-1)*x30+(-1)*x14))
 (r67:(0≤-2+x17+x27+(-1)*x9+(-1)*x1+2*x30∨0≤1+(-1)*x17+(-1)*x27+x9+x1+(-2)*x30))
 (r68:(0≤-1+2*x17+x27+x3+(-1)*x8+(-1)*x2+2*x30+2*x14∨0≤(-2)*x17+(-1)*x27+(-1)*x3+x8+x2+(-2)*x30+(-2)*x14))
 (r69:bZPL x13 x30 x14)
 (r70:bZF9 x21 x10 x27 x1)
 (r71:bZB4 x15)
 (r72:(0≤1+(-1)*x2+x3+x16+x18+(-1)*x13+x27+x17+x9+(-1)*x8+x30+x14∨0≤-2+x2+(-1)*x3+(-1)*x16+(-1)*x18+x13+(-1)*x27+(-1)*x17+(-1)*x9+x8+(-1)*x30+(-1)*x14))
 (r73:bZF9 x21 x10 x14 x1)
 (r74:bZCu x3 x21)
 : False := by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35)
  (b 37 (efl jVM8 jVMA (l (q (a jVO jVFI))) (l jV3E) (l (o (q (a jVb jVFs)) jV3F)) jVMO (l jVUy) (l jV3G) (l jVoa) (l (o (q (a (a jV9 jVu) jVLL)) (q (a (a jV9 jVj) jVBC)))) jVCT (l (q jV3I)) jVob jVTT jVLW jVYA (l (q jVoc)) jVgR jVgS jVQD jVBJ jVBe (l jVod) (l jV3J) (l jVoe) jVCU (l jVof) jVKQ jVOf jVA9 jVD7 jVJV jVIN (l jVRM) jVNa (l jVeo) (l jVwy)) (b 56 (b 46 (b 41 (b 39 (b 38 jVBo (l (q jVog))) (b 40 jVoh jVEx)) (b 43 (b 42 jVI7 jVNc) (b 44 jVNd (b 45 (l jVoi) (l jVoj))))) (b 51 jV3K (b 53 (b 52 (l (q jVok)) jVdY) (b 54 (l jVol) (b 55 (l (q (a (a (a (a (a (a jVM5 (v 9)) jVB3) jVAi) jVDY) jV5) jVGk))) jVCf))))) (b 65 (b 60 (b 58 (b 57 jVCw jVOO) (b 59 (l (o (q (a (a (a (a jVI jVL) jVa) jVK) jVAC)) (q (a (a (a (a jVFU jVk) jVy) jVq) jVAR)))) (l (o (q (a (a (a jVGC (v 9)) jVCo) jVIw)) (q (a (a (a jVX jVC) jVCi) jVGG)))))) (b 62 (b 61 jVEI (l (o (q (a (a (a (a (a jVF6 jVA) jVq) jVE) jV8) jVe)) (q (a (a (a (a jVTt jVK) (v 5)) jV7) (v 1)))))) (b 63 (l (o (q (a (a (a (a (a (a (a (a jVDn jVm) jVe) jVn) jVAV) jVA) jVH) jVa) jVx)) (q (a (a (a (a (a (a (a (a jVG jVX) (v 1)) jVZ) jVAr) (v 8)) (v 2)) jVy) jVW)))) (b 64 (l (o (q (a (a (a (a (a (a jVF6 jVD) jVs) jV1) jVA) jVM) jVK)) (q (a (a (a (a (a (a jVx jVB) jVV) jVt) (v 8)) jVo) jVq)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVE9 jVP) jVTV) jVT) jVZ) jVk) jVA) jVAg) (v 9)) jVe) jVY) jVBf) jVA6) (v 6))) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (v 2) (v 3)) (m (-6) jVc)) jVg) jVn) jVL) (v 8)) jVAi) jVC) (v 1)) (v 4)) jVCE) jVBX) jVQ)))))))) (b 70 (b 67 (b 66 (l (o (q (a (a (a (a (a jVF6 jVAA) jVBp) jVAJ) jVAX) jVAg)) (q (a (a (a (a (a jVx jVAG) jVBl) jVAE) jVAe) jVAi)))) (l (o (q (a (a (a (a (a (a (a (a jVs (v 3)) jVAz) jVZ) jV1) jVBt) (v 1)) jVa) jVK)) (q (a (a (a (a (a (a (a (a jVHC jVP) jVAo) jVn) jVt) jVB3) jVe) jVy) jVq))))) (b 68 (l (o (q (a (a (a (a jVTW jVX) jVC) jVe) jVBf)) (q (a (a (a (a jVFt jVm) (v 9)) (v 1)) jVCE)))) (b 69 (l (o (q (a (a (a (a (a (a (a jV2 jVAz) jVX) (v 3)) jVA) jVH) jVBf) jVAg)) (q (a (a (a (a (a (a jVAo jVm) jVP) (v 8)) (v 2)) jVCE) jVAi)))) (l (o (q (a (a jVL jVy) jVq)) (q (a (a jVFo jVa) jVK))))))) (b 72 (b 71 (l (o (q (a (a (a jVF6 jVD) jVm) jVe)) (q (a (a (a jVx jVB) jVX) (v 1))))) jVIg) (b 73 (l (o (q (a (a (a (a (a (a (a (a (a jVTe jVc) jVZ) jVk) jVX) jVT) (v 9)) jVA) jVa) jVK)) (q (a (a (a (a (a (a (a (a (a jVTf jVr) jVn) jVL) jVm) jVg) jVC) (v 8)) jVy) jVq)))) (b 74 (l (o (q (a (a (a jVF6 jVD) jVq) jVe)) (q (a (a (a jVx jVB) jVK) (v 1))))) (l (o (q (a jVHV jVx)) (q (a (v 3) jVW)))))))))))
  (d 55 (uD 0x1459b1) (d 35 (bKA 0xe0e4e8fa5e47983732f172787a5508059f17860e2251c1387e01890101410c84f4100bae254081a0120f0207) (d 57 (uP 0x5c4a81034) (d 58 (d 36 (uAB 0x806240404f44213d) (d 9 (d 4 (d 6 JB (d 8 (bKA 0x312f13c549c4e27bcfaf1fe3c07903213923c9973e3d780f204098622f12bcecf047e09a560472d2954d4da767a017c44a6cf5164472c88f717c11fe124232e1e87cbc02302444445429a4e9b44f61118a51a68acd18c29138d120b) (d 59 JD (d 56 JA (d 48 (bKA 0x784e3a8588c4022100e05c080dd8978c952209) (d 39 (d 46 (uSr 0x4199f83060f3268c898ee1c1e8508863aff0d89) (d 12 (uKu 0x17cbc3e2f0fbf3ad62b83e3e4203c2e978babe7ad633cfb193) (uBh 0x3f3cf87c3e7e758fbe0f8f9080f0ba5e26afaf18f3ec649))) (d 46 (bKA 0xbcf0f4f8a52a117e003b2570e1c6d2852643f8f0f62c1411350acf8d910b4aef0f4f8a52a12a0f) (bKA 0x3d3e46420c3c4043487b980887c8b85087281e7c3f17c6eb282291a5204e458b408c0302b8498d0a07c1f8a8e2c2102416705182d4b09612c8690b23e87d259424969e82f15e859a8025b2c25852f02111dde996b6e2993dcf7f0504f088432ea757816132f15047aaf59f2df54f172393fc6dc210623342507e4a51eb9a1535141021cec42a5cf8fa7e7952ec1e71daa61b906698ae88f8d07bb44fcba6ea7a04e38ecbb2eecf8a023b7eb538fbe55764b1da5c370381cec687bba5825133d05d8edf76f8a01c048583d0fd5c73af4318a171c747473c77c7350b2c72b5401c048558b6b471bb05053c78838050c88c1f28f4178f8305180591f65020ca18a7898aa27079793d1f8a4088fa1b290e96ebd1cf11521be20c2dd724f44ccd3a546a8e51da5076a6f82440cd63a4660cd45ac334fe9f1682135e01884944ff69a861419149a19149a8dd364828d1741e2703121502263e803867c4316becc440ac9203049c84c46248bc9243040a28609048a553017b1cf18f42b7ed9d49cd1d2d320f5271232a674296ac5c155c80305f972682f7f020a69044507450dd7dd513840c05494d0d45484da07d11870b75a4b7926ff9e35339109b810f5b0239b0f3b29303e2ba2e6e5285b98d3b32cda8bf6021abde2384a4e22f1f025a1d43f4d47b65b4dad4cab54913d3ea21203c92fd35288f88ea8c20c4864480f9e9bd77f7dcdc37973d65696ae5eae00003e3676868e78cb797270f4ee4040983948ce08c1f5e62b2f1f020ee10ac11c23847622262a23ee4c8f2c58d844947c444994bac91e30f94e8cbe5f0482ce0028c6b1ac59044650ecbb2453b37ad23108c20a49d25ca90a4b91268ceb462527d48f2c7966cf8484ae366304dc29e12b0502cebc8a3d42e4de1060d3469978507962f17ab2c9378c4f4b97952540cd0816875e787e808284621f247222ff60dcec797c383a2f84f8be24d90c01004174041b0f8bf0dd1f0d111518304ff0aac44a2b81585f828af3a24f293d24f9c2a9fc5d8dda71b44f25602e0e01c62e48ee22148342e2887e3a406fc4fc2839f8f945e2fb6563563963269f9762c7986b8f49861869aeaaf0c4024a4a54460fb15a5e54950334205a1c5bb24cccc13e12d3b55a685120f236d04b36bd3dc12ec1c84848340fda030eda14a524a8a3aaa9aaca1e7cb5248c97ca4afcb1830090a06a1f538fbe55764b1da5c370381cec7e7bba5825120a5c5029a0bb1dbeee307012171003e590252fb1e1953cca95c4abc6d1b86d1725525a56781b56d45c209c2f5c4a85e08be3195d822100233a2987f06b2120625040c3fc11c2326010186e01208580a361101229a2030182c56405a77248c7422051241038dec43b9d0fe2baf093333270727471fb08a7cd2787270c262d2c0c2731d373461e19c6b9a8bf89f590898cc6570592c996631f0f8d23c349a1427174a8142718d4dc68c422fa38bd66adacd8f50a152ab08cfb4bc428cec236ed18543f4253)))))))) (d 6 JB (uL7 0x1e51c387fc860e44bc1ef2192))) (d 4 (d 6 (uEH 0x2f1b971717fe30896a225d672c0008f) (d 59 JD (d 48 (bKA 0x847383c0aef70380140e709148840080a018025238452f625e1d577f8183bc01763b1d9bc2251488f44babb4e8a8d42f2595cde2f67da30f24e3b577fc0e0ef84d771dc7737d112e213b5dd3b154d5134080389d3344d67dcd8822137d79eaeff060af3c5705705745f1e5e4de3de443e9e367c3e566e7e3ebc43e8c3c8f9502e0309cf0758979d577f062e0aa17c8f84714e11db8292a28fe98a23d118382773f757171e476d64418b8bd5dfe0e2f04f85f91f8478a7847b7a14b842f31a23e8c6271212a4fdea9148f23db5c88f0f5e2d5efc00118c2808081b051545481833134557505386210b97e56b7c07bc30cc300202e00472011516d39616f6842783ad02c4bd160af25e092e2e2f221623168a969ae7942e14228a96a2239af1830090b06c1f8223) (bKA 0x4171e139c251ea4a3a404878f87c38ac9955565693ea7c10351934352d6c8fc7c701424a6c360fc0311157b82220e5447c51daa82a5bce4cbd184377848a8c8818422196994ba570401f19483a163393cdbc0851e23041121a0c03e8ec2e2b050c96b66131192ea5080c0823469918658155bd79a99510d334213a7acf08cf1e61c3a7243c9fab1a7492771e7fd18662f82a945404252030fe4ac7a7ba12078910d144d7b822e460ed9e64d977cfa686ca3d1492a5aab8c72088f05b2923d9a8c2daf9f25bcda68021eb54a8a69033ab0423179184757188a521757b3e33e49b3258ccf122661d3d9d4c82c123cbb11fcc66c170b9ece3060921c1103ef56d0a9a8a0810e742e408c3fddc178e7d9b569c78f4e0000f166d373ec392f1cb870e7b90208c86f4f7fbb82f1cfb36ad38f1e9c0001e2cda32e798725e3970e1cf7204130de9ec4bc645fe060ef275d8ec766f4b972c99c4db3505c164d70baf38f96424c484c3a0f91707a7c5e7892f0f17fa8f9924f84f86f8478702fdb1b071e12e4fdf037a379a0127a19664f9e0002122351de24bc3c5fea3e6493e13e1be11e1c0bf6c9c784b93f7c0de8de68049e865993e78000848893f4e4a238ee9f9ae40d06359067a9aa729c2e47c340bc5e1caa9591a2e11ae340bc6100242e2287d39091992222223e9aa945751511ecb292d13688473702bcc515e23f869b823d72ac6b4ac774dce905f92286b1dc6a1458b8c47ae311f62fc23fc28a2664460fdfe0c11e0d08e08e08e8be5cdc9dcba09bce05cacdcdc5d7a13849490a0741f8245)))) (d 6 (uUx 0xf358c6fc200a601700bc41b) (uL7 0x1e51c387fc4064a4bc1ef2192))))) (bKA 0x7048120c081f4ac8f306e6bc5cf080299400170442ed8821309f5f28c0b830afc7e97c7f9c1bce3c928a17ac91ec53d42176f817c4144f821973d3f1f4ac7f306e63c2210ba907a23a885a61c0bc0109c2ce38afc7e97c8f9c1bce3c9289005e7926cd2042137c5ed93e0861bf187bf2bd3dcb7c9849c98f18f181a21d1920f18598271f9309381fe080a21f010fb1ef7e57a7796f93093931e31e303443a3241e30b304f3f2632703fc101444e1e47dcbe9591e60dcd78b9e1005328402d310bb620d84bb7080c1f4ac8f306e6bc5cf105185400170442ed8821309f5f3430425181706057e3f4be47ce0de71e49450bd6ba629aa10bbe2f8823f9b0431d393f1f4ac8f306e63c2210baad2232885a6217800fd18579f57e3f4be47ce0de71e4944802fb9e3d96408426f8bdfe6c10c32e30f7e57a7b97f93093931e31e303443a30b33430b2b4e3f26143fc1011f336021f63ddf95d3b97f2424c91e23c40a21a214ca10a5539f26287f0001f28c36c3b9184fa7395781388b813de3bb9c671805c09c05e0750fd3481e0ef2158ce741091121b10c3f3d3795702622c09de3b6626201604c05c0f43e9c81c1dc051332610124341e07e6be9791e60dccbc5c7e2695420167c5e1838894704e1f0229)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r37,r38⟩,⟨r39,r40⟩⟩,⟨⟨r41,r42⟩,⟨r43,⟨r44,r45⟩⟩⟩⟩,⟨⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩,⟨⟨r51,r52⟩,⟨r53,⟨r54,r55⟩⟩⟩⟩⟩,⟨⟨⟨⟨r56,r57⟩,⟨r58,r59⟩⟩,⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩,⟨⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩,⟨⟨r70,r71⟩,⟨r72,⟨r73,r74⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JU,JV,JW,JX,JY,JZ].getD i JU) (fun i=>[(uD),((fun t=>jU (t%268435456) (t >>> 28))),(uP),(uKn),(uCu),(uP3),(uAz),(uEv),(uB0),(uL),(uCG),(uCX),(uAo),(uUk),(uDk),(uZZ),(uMA),(uV0),(uVY),(uCw),(uBI),(uCy),(uAA),(s 4 6 18),(uA9),(uAG),(uYJ),(uOw),(uDK),(uFe),(uZ6)].getD i (uD)) (uD) 7 3 5
theorem uCnD {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36:ℤ}
 (r0:bZAz x21 x10)
 (r1:bZJ0 x22 x21)
 (r2:bZGG x22 x21 x8 x19)
 (r3:bZBt x22 x21 x8 x19)
 (r4:bZBf x23 x22)
 (r5:bZCX x23 x8 x22)
 (r6:bZAV x24 x36 x2 x18 x3)
 (r7:bZDW x17 x25)
 (r8:bZDS x18 x26)
 (r9:0≤x27)
 (r10:bZOO x27 x32 x10 x8)
 (r11:bZEE x27 x32 x10 x8)
 (r12:bZBg x27 x15)
 (r13:bZFC x2 x3 x16)
 (r14:bZAf x5 x11)
 (r15:bZAy x17 x35 x12)
 (r16:bZC3 x17 x35 x12)
 (r17:bZAf x18 x13)
 (r18:bZDj x8 x14)
 (r19:bZAf x8 x14)
 (r20:0≤x8)
 (r21:0≤x19)
 (r22:bZE2 x8 x19 x28 x34)
 (r23:bZCB x8 x19 x28 x34)
 (r24:bZAy x32 x28 x17)
 (r25:bZBM x32 x28 x17)
 (r26:0≤x21)
 (r27:bZAz x21 x32)
 (r28:bZE8 x10 x20)
 (r29:bZDk x34)
 (r30:0≤x0)
 (r31:0≤x36)
 (r32:bZCa x28 x9 x0)
 (r33:bZBM x1 x9 x18)
 (r34:bZAt x29 x23)
 (r35:bZHR x29 x3)
 (r36:bZBI x30 x24)
 (r37:0≤x18)
 (r38:bZAt x34 x25)
 (r39:bZBf x0 x26)
 (r40:bZCr x28 x17 x8 x2 x15 x1)
 (r41:bZGb x17 x21 x8 x1)
 (r42:0≤x35)
 (r43:bZES x5 x20 x8 x2)
 (r44:bZB3 x4 x28 x17 x3 x8 x2)
 (r45:bZB9 x7 x28 x17 x35 x8 x2)
 (r46:bZFU x7 x28 x17 x35 x8 x2)
 (r47:bZBs x6 x5)
 (r48:bZAE x4 x7 x6)
 (r49:bZHW x2 x3 x16)
 (r50:bZNz x17 x35 x7 x5 x11 x33)
 (r51:bZE8 x12 x33)
 (r52:bZE8 x13 x31)
 (r53:0≤-1+x30+x9+(-2)*x28+(-2)*x14+(-2)*x35+(-1)*x33+(-3)*x31)
 (r54:bZV x13)
 (r55:bZV x14)
 (r56:bZV x28)
 (r57:(0≤-2+4*x21+(-1)*x10+(-1)*x22+(-1)*x27+x32+(-1)*x8+x15+(-1)*x17+(-1)*x28+x13+x18∨0≤1+(-4)*x21+x10+x22+x27+(-1)*x32+x8+(-1)*x15+x17+x28+(-1)*x13+(-1)*x18))
 (r58:bZBP x27 x15)
 (r59:(0≤(-1)*x17+(-1)*x3+x2+(-1)*x16∨0≤-1+x17+x3+(-1)*x2+x16))
 (r60:(0≤-2+(-1)*x10+x32+(-1)*x35+(-1)*x12+(-1)*x14+(-1)*x28+x13∨0≤1+x10+(-1)*x32+x35+x12+x14+x28+(-1)*x13))
 (r61:(0≤-2+(-1)*x27+x10+(-1)*x8+(-1)*x5+(-2)*x35+(-1)*x28+(-1)*x2+(-1)*x3+(-1)*x16+(-1)*x33∨0≤1+x27+(-1)*x10+x8+x5+2*x35+x28+x2+x3+x16+x33))
 (r62:bZa x16)
 (r63:bZDZ x28 x9)
 (r64:bZV x12)
 (r65:(0≤(-1)*x17+(-1)*x19+(-1)*x8+x28+x34∨0≤-1+x17+x19+x8+(-1)*x28+(-1)*x34))
 (r66:bZKr x28 x17 x9)
 : False := by
 exact Gap74.uci (jYh x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36)
  (efAF jVMA (l (q (a jVFG jVFI))) (l jV3E) (l (o (q (a jVDx jVFs)) jV3F)) jVMO (l jVUy) (l (o (q (a (a jVp jVAU) jVH)) jV3H)) (l (o jVJ4 jVCX)) (l (o jVCh jVO3)) jVCR (l (q (a (a (a jVEw jV5) jVB) (v 8)))) (l (o jVDN (q (a (a (a jVGC jV3) jVD) jVA)))) (l (q (a jVEw jVAe))) jVLW jVYA (l (q (a (a jVT jVAW) jVAP))) (l (q (a jVeT jVAL))) jVgR jVgS jVQD jVBJ jVBe (l (q (a (a jVT3 jVBn) jVAR))) (l (q (a (a jVM9 jVBd) jVAC))) (l (q (a (a jV3 jVz) jVAo))) (l (q (a (a jV5 jVu) jVAz))) jVCU (l (q (a jVx jVDg))) jVKQ jVWw jVA9 jVFA (l (q (a jVY6 jVj))) jVIN (l (q jVZS)) (l (q (a jVHt jVBA))) (l (o jVEz (q jVet))) jVBo (l jVkY) jVVl (l (q (a (a jV3L jVM) (v 1)))) (l (o jVCk (q (a (a jVJK (v 8)) jVBR)))) jVD7 jVI7 (l jV3M) (l (q (a (a (a (a (a (v 7) jVz) jVg) jVAW) (v 8)) (v 2)))) (l (q (a (a (a (a (a jVF jVu) jVT) jVAO) jVA) jVH))) jVDI jVDe jVN1 (l (q (a (a (a (a (a jVg jVAO) (v 7)) (v 5)) jVAD) jV0))) (l (q (a jVAP jV0))) (l (q (a jVAf jVt))) (l (q (a (a (a (a (a (a jVIf (v 9)) jVBn) jVAi) jVEo) jV4) jVYB))) jVCf jVCw (l (o (q jVHL) (q jVu))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVAc jVFs) jVD) jVb) jVm) jV3) jVA) jVM) jVg) jVz) jVL) jVZ)) (q (a (a (a (a (a (a (a (a (a (a (a (k 1) jVFI) jVB) jVO) jVX) jV5) (v 8)) jVo) jVT) jVu) jVk) jVn)))) (l (o (q (a jVGC jVM)) (q (a jVX jVo)))) (l (o (q (a (a (a jVg jVP) (v 2)) jVr)) (q (a (a (a jVG7 (v 3)) jVH) jVc)))) (l (o (q (a (a (a (a (a (a jVZc jV3) jVAW) jVN) jVq) jVz) jVL)) (q (a (a (a (a (a (a jVLy jV5) jVAO) jVI) jVK) jVu) jVk)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVAc jVm) jVB) jVA) jVE) jVEo) jVz) jVH) jVP) jVr) jV4)) (q (a (a (a (a (a (a (a (a (a jVEw jVD) (v 8)) (v 5)) jVDs) jVu) (v 2)) (v 3)) jVc) jV0)))) jVEI (l (o (q jVVR) (q (a jVGm jVC)))) jVDM (l (o (q (a (a (a (a jVg jVi) jVA) jVu) jVAC)) (q (a (a (a (a jVG7 jVh) (v 8)) jVz) jVAR)))) (l (o (q (a (a jVz jVg) (v 9))) (q (a (a jVGm jVT) jVC)))))
  (d 54 (uD 0x1419b1) (d 7 (bKB 0x20e090dce818a4fcc00c145df265f385e747c127c10431e4b930a5d1f1c128821523a6f3ebee2f7478076708423a140a8344f479c2584f2e14bc2cf9e1ff773711e5d2c2d2cdc3c3c6d5c10102f9b6cebacc7974707075b3704244302047c27ef4a8d3c44d444d8005032205391001df5f82334e02203054030c4ce0761ef8be3fbd7e39b88f2eb636b66e57c5ab800005f1698c9d7998f2e8e57e59b80101e0e5233a2407c1ec213801404c1188de10107030370e2ef2ebee2f7158c5613849e000c928917a7c018148153f99de8f6bc4735c47891ce3984741078f25c9a47891c475843122841050b0761e2c3f531f62ecb97319e79f2ed0568f33a29d600a2132e1587c988b80a1100c8791b88098780d836eed30c70113c59fa2d7e3c941c42c51e33946250842e293716079bda50ab721651d14797c54f84f82049070381eb4950a068048bb72438060539033c3b0b68fa682996b3614e6d1d0ec7ed6c6cec34bb4b49d10c34356c406cd86ecef1e6e539a14cd47a747ead1a74697d3a4f50860cb458d3617afbd303729cd0a6e815a8f46860c58b23d37a6fc6863a5885abfc79185e3f9611cb47e4ec5820454a9371e64d7a7b044c803018abba0b3e291fbefde2fac31cc7b09d3e208278dc66f5f16c330c97f59e20683839050c0781e618e02278beec230ba5a88d475b474f4b4a3a03b186d4d2b094a8032030c4cd86e1ec0ec95e17914fa660a4c506e379bb8c53f28a2954d7962716fa1331b0c51de1e9f0d8434c37182e12c32c05c334510f57454d8233fe1124d247024dc7d326368d9b3636ceadba76df0db3b6873c14228482a0fbdccf61773f3d773f000633a67ddf977538fb9c04580acbdd9241220384e0382f108e091397e6c78f62ed1cbc00343493d279f1cf19e35d980eeb01442860320f187af62ed1c9cc0034340b0309d1cc0b0807c590f5ec5da3878f8b99988a08686938e88a7b32c014428642e0feba2d461c78b2492e1c98e029c74d0408a150903d692a140d009177af62ed1cbc74348b83887d1cf0510a0f0843c255) (bKB 0x6e7480480c060a3e33cbcc2e68cf3e18c00294dc490670c05210973c7c4f5ec5da279e33000d0d360e166302c211f820a167c60105e523f7e8da5c8e17b1ac9709984604b9082f11ef210896385ece91802e464806111a11083ffefcb82f1d58b565c78f169c0001e2db74cd178e9c387565c0104601c846743e0f527da77a5f762cedc0c6d8d818db0d37151e6223ec2020accce6a511a276cdc6181a73113b0819053409309a215c3cff4fafb8bcc63e718f8c617363e70006cedecec6c6963e0182b018626783b0f522f19fbefde2fac31cc72f13a7c4104f1b8cdebe49864bf8fc40d070dbdd78fd7747e5f9e17cf460d193f17c71fe08107166c997a64f197bebc1125603bef1fc67e5f9e17cf460d18107e2f9fe3c1022e5c8a274c9e32749ef0449580efbc7db4f2fc987726a6a62653d797198000078898a672e2e064b134307073dc2600408601ca46804c0f69fdee8bc7f2c23965dbb2e50d80001c4994dcc14088c5a6e7a0b004118072119e1083df1817843fbd7ef9b88f2eb636b66e57c47166e000017c4798c9cacac9cc797472bf238b1700203c1ca46804e0f7de5c94162b1aca4b42a2cced84212c524bb005b0a0bffd45ec2e78c787b18f690cce8d1e71e060e4e631e1ea1b4184266c360f3de50700a154495112013623c084781b040919909c3c81d7df507905936c7646a26d8a88d79e16c14246602a0f7e27d7dc5ee89f3d39c210d86cda2e669c8211450618a160bc3dfae5727960159c3c081024a28190f16107e8d47c6797985cd19ee63ac6318f026300fa14790cb8029a7107e1e1d3a8390b28d6c8d4cf8889d8f8f09b0879c8ebd0155044919405c12df75ca2c0508d51120001b1170f2801b07b5c7c4f5ec5da279e0f1d0d360e2663c144283c240f480c0a067c6797985cd983180052a4e42933e306020f0933e0980417858fdf29f3f717b958cacfce11f000e76f191929787e79784e0182b0186267c3c0f3f7e8b8fce179d30d33f8e09e00038e9b3c92493c1f9f5c11c020f061919f0f43c70be25e8f0b91c2e5e7178c7a005c2e000e8ec9111800e5efa005c0302b01c62874430f5e16fdfa3e5f385e74c34cfe49e00038e7a7c92453cfcfae08e01098061919e0ec3c78faf74717e3c2f8f4b0b4b3ee7bc00005c4ccd0c9cbcf5afa775f2f00203c1ca4670450f382f8cbc8f2c23969c3a7064c058b0000a95264e08001e5f180b0041180eb1c5a67f74a9dbc4cec4d69694f4e4c00538f940f8c9d919cd4930182a018626703d0f99fdd2f37899d89ad2d29e9c9800a71f2b1f1937a32339a9260307061899c0f43cf1f13d7b176cc66001a1a2e19e52510e7c6300c1c1442860300f1f13d7b176c866001a1a2a26181849f10c0b0510a160ac3c41f859ec9c579ecbb571171713261694579e958d10f2e010428602f0f8284810953810c1a4d24574d182451606efe691910808141200eb794921640a2a0c185061e472b83c921c0d0308a180a03ea2c3d7d1e5e61735790eb18c68102d0801e7a7a3c065d015d78f5f48bcc2e6af21d6318d4205a10c8f4f4780cd8514ef8d32f30b9b30e3d2a42321104f8c3e0fcf9425b)))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r33,r34⟩,⟨r35,r36⟩⟩,⟨⟨r37,r38⟩,⟨r39,r40⟩⟩⟩,⟨⟨⟨r41,r42⟩,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩⟩⟩,⟨⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩,⟨⟨⟨r58,r59⟩,⟨r60,r61⟩⟩,⟨⟨r62,r63⟩,⟨r64,⟨r65,r66⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[Ja,Jb,Jc,Jd,Je,Jf,Jg].getD i Ja) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uGt),(uP),(uFx),(s 3 8 20),(uCx),(uAa),(uBg),(uZY),(s 4 8 9),(uEs),(uZD),(uDy),(uMe),(uDk),(uHF)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 6 3 4
theorem uCnE {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:bZAz x20 x10)
 (r1:bZJ0 x21 x20)
 (r2:bZBt x21 x20 x8 x18)
 (r3:bZBf x22 x8)
 (r4:bZCX x22 x8 x21)
 (r5:bZAV x23 x34 x2 x17 x3)
 (r6:bZDS x17 x24)
 (r7:0≤x25)
 (r8:bZEE x25 x30 x10 x8)
 (r9:bZBg x25 x15)
 (r10:bZAf x5 x11)
 (r11:bZC3 x16 x33 x12)
 (r12:bZAf x17 x13)
 (r13:bZAf x8 x14)
 (r14:0≤x8)
 (r15:0≤x18)
 (r16:bZCB x8 x18 x26 x32)
 (r17:bZBM x30 x26 x16)
 (r18:0≤x20)
 (r19:bZAz x20 x30)
 (r20:bZE8 x10 x19)
 (r21:bZDk x32)
 (r22:0≤x0)
 (r23:0≤x34)
 (r24:bZCa x26 x9 x0)
 (r25:bZBM x1 x9 x17)
 (r26:bZAt x27 x22)
 (r27:bZHR x27 x3)
 (r28:bZBI x28 x23)
 (r29:0≤x17)
 (r30:bZBf x0 x24)
 (r31:bZCr x26 x16 x8 x2 x15 x1)
 (r32:bZGb x16 x20 x8 x1)
 (r33:0≤x33)
 (r34:bZJv x5 x19 x8 x2)
 (r35:bZB3 x4 x26 x16 x3 x8 x2)
 (r36:bZB9 x7 x26 x16 x33 x8 x2)
 (r37:bZFU x7 x26 x16 x33 x8 x2)
 (r38:bZBs x6 x5)
 (r39:bZAE x4 x7 x6)
 (r40:bZNz x16 x33 x7 x5 x11 x31)
 (r41:bZE8 x12 x31)
 (r42:bZE8 x13 x29)
 (r43:0≤-2+x28+x9+(-2)*x26+(-2)*x14+(-2)*x33+(-1)*x31+(-3)*x29)
 (r44:bZV x13)
 (r45:bZV x14)
 (r46:bZV x26)
 (r47:bZB4 x15)
 (r48:(0≤-1+(-1)*x26+(-1)*x17+(-1)*x33+(-1)*x31+x12∨0≤x26+x17+x33+x31+(-1)*x12))
 (r49:bZDZ x26 x9)
 (r50:bZKr x26 x16 x9)
 (r51:bZHS x33 x12 x26)
 : False := by
 exact Gap74.uci (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34)
  (ef0 jVI1 (l (q (a jVGd jVE1))) (l (o (q (a jVHM jVE2)) (q (a (a jVVo (v 8)) jVn)))) (l (q (a jVO jVA))) (l jV3N) (l (o (q (a (a jVR jVAR) jVH)) (q (a (a jVR jVg) jVP)))) jVmV jVBv (l (o jVCX (q (a (a (a jVG6 jVa) jVD) jVA)))) jVPR jVYA (l (q (a (a jVHU jV0) jVAL))) (l (q (a jVFt jVAT))) jVQD jVBJ jVBo (l (q (a (a jVU2 jVBl) jV3))) (l (q (a (a jVy jVV) jVAj))) jVB1 (l (q (a jVl jVBf))) jVPB jVKO jVA9 jVEx jVMB jVRa jVSp jVfL (l jVSq) jVB2 jVVs (l (q (a (a (a (a jVfP (v 8)) (v 2)) jVM) (v 1)))) jVi8 jVCZ (l (q jVsw)) (l (q (a (a (a (a (a jVY jVV) jVAj) (v 3)) jVA) jV8))) (l (q (a (a (a (a jVQ4 jVr) jV4) (v 8)) (v 2)))) (l (q (a (a (a (a (a jVF jVV) jVc) jV0) jVA) jVH))) jVDI jVDe (l (q (a (a (a (a (a jVr jV0) (v 7)) (v 5)) jVAD) jVt))) (l jVkV) (l (q (a jVAf jVd))) (l (q (a (a (a (a (a (a jVNy (v 9)) jVBp) jVAi) jVDR) jV1) jVLO))) jVCf jVCw (l jVaf) jVIg (l (o (q (a (a (a (a jVEg jVg) jV4) jV1) jVI)) (q (a (a (a (a jVV jVT) jV0) jVt) jVN)))) (l (o (q jVVa) (q (a jVHC jVC)))) (l (o (q (a jVfP (v 9))) (q (a (a jVHC jVc) jVC)))) (l (o (q (a (a jVGo jVN) jVs)) (q (a (a jV0 jVI) jVV)))))
  (d 39 (bKC 0x558b4e0404fafb8bddfcfce108d8d8c646c66017af84680309a3dcc19330c21a1fa7de2fbced6cb3377669f800166a9bb861ab9e6a38269e0181980e4123e1f0776de42c9a89989a8ab8a01897065f906f627bbc4e7713bf5f3cd1dfa938003cf3f1ddc71dc9db8e761380c0cc072091e10438d32cbcc2e6758c9eeb584a24e110e509c6b82888cc0561c8e672dc1e2f305e34e9e001bc8f5d3af8088246edb901e5e6178d278005151b27ae97c04410afc1b040c02060e783e0200809111221458520090a0a13b5ebd8bb7e7cc0068d118022205d78241442658250e9286c38b432e1011ce96be391cb252297462094803089970843dec593342834e4593e35534f0e0bcb82e7f35425e958a6024bc5b70810eba2d7c72cb249c571880ea402044cb0421ef601c704df385f1b3d75c71c7482147f2c9af39709478f664e62e5e5e21a28026ea820850703c1e2d2da494239) (bKC 0x2e60716b358142027575911f2e11f19c9dc1414acad048ca8a89cbdc14a81085dff24cbc3313f57ae1f9e2f9e6c5ab3e57867c0000bc34ccb9f61f9e998f004103108cd8781d097a56298092f40d80a08108d14091889a82e0c778040630167b2edf90d27800b275383d8d11a580c1802084cd0581d805af62edf91f000b1264ca7078d119ec060c014426642d0f1207e5f9e17cf260d19f07e3af040838b36a497dfc9835e089110196f8c010fafb8bdc6c6561384fc0019474213909faf806064061899b0c83e53ebee2f31f3978ca135673b1b1b582d5f000036030c4cc0601f0aeda2f23cb08f1993b04089ba6f592f5ccbd822481c8484c310fa1788c8f05c478f262e4221685c0023e397172261467203075f175235791d28e9694a923391711a180a549027be75f23a88d5e474b4b4a529c8ce46468600baa4813c7197b20c6a4b21123e180650049e0b02608b83d5eb176c7511abc8e969694a52908cf46468432eab06189950b038725cd61e6e3cb08e59f32763d4aa0000558b26bc1c8483c280e1cc0b243a1c4880812a58253da35))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩,⟨⟨⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,⟨r33,r34⟩⟩,⟨⟨r35,r36⟩,⟨r37,r38⟩⟩⟩⟩,⟨⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,⟨r46,r47⟩⟩,⟨⟨r48,r49⟩,⟨r50,r51⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js].getD i Jh) (fun i=>[(uD),((fun t=>jU (t%268435456) (t >>> 28))),(uCw),(uF2),(uBX),(uKg),(uAf),(uAG),(uK7),(uMe),(uMa),(uWI),(uS),(uEx),(uER),(uAm),(uDm),(uUh),(uL8),(uP4),(uCJ),(uD5),(uI7),(uAV),(uS0),(uBK),(uCI),(uEL),(uBr),(uU8),(uZD),(uFe),(uA9),(uOr),(uNf),(uZc),(uMb),(s 3 11 28),(uE2),(uaD),(uAt),(s 2 10 32),(uWJ),(uFw),(uDY),(uH1),(uRl),(s 3 13 26),(s 3 10 27),(uFv),(uKi),(s 3 7 26),(uFA)].getD i (uD)) (uD) 7 4 6
theorem uCnF {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:bZBg x21 x10)
 (r1:bZAz x21 x10)
 (r2:bZH7 x22 x21)
 (r3:bZGF x22 x21 x8 x19)
 (r4:bZBa x22 x21 x8 x19)
 (r5:bZJk x23 x8)
 (r6:bZBf x23 x22)
 (r7:bZDH x23 x8 x22)
 (r8:bZAV x24 x35 x2 x18 x3)
 (r9:bZDS x18 x25)
 (r10:0≤x26)
 (r11:bZGJ x26 x31 x10 x8)
 (r12:bZx x26 x31 x10 x8)
 (r13:bZBg x26 x15)
 (r14:bZFC x2 x3 x16)
 (r15:bZAf x5 x11)
 (r16:bZC3 x17 x34 x12)
 (r17:bZAf x18 x13)
 (r18:bZAf x8 x14)
 (r19:0≤x8)
 (r20:0≤1+x19)
 (r21:bZCB x8 x19 x27 x33)
 (r22:bZAy x31 x27 x17)
 (r23:bZBM x31 x27 x17)
 (r24:0≤x21)
 (r25:bZAz x21 x31)
 (r26:bZIQ x10 x20)
 (r27:bZDk x33)
 (r28:0≤x0)
 (r29:0≤x35)
 (r30:bZCa x27 x9 x0)
 (r31:bZAy x1 x9 x18)
 (r32:bZBM x1 x9 x18)
 (r33:bZAt x28 x23)
 (r34:bZHR x28 x3)
 (r35:bZBI x29 x24)
 (r36:0≤x18)
 (r37:bZBf x0 x25)
 (r38:bZCr x27 x17 x8 x2 x15 x1)
 (r39:bZEn x17 x21 x8 x1)
 (r40:0≤x34)
 (r41:bZES x5 x20 x8 x2)
 (r42:bZBn x4 x27 x17 x3 x8 x2)
 (r43:bZB3 x4 x27 x17 x3 x8 x2)
 (r44:bZB9 x7 x27 x17 x34 x8 x2)
 (r45:bZFU x7 x27 x17 x34 x8 x2)
 (r46:bZBs x6 x5)
 (r47:bZA2 x5 x6)
 (r48:bZAE x4 x7 x6)
 (r49:bZAE x6 x4 x7)
 (r50:bZHW x2 x3 x16)
 (r51:bZNz x17 x34 x7 x5 x11 x32)
 (r52:bZE8 x12 x32)
 (r53:bZE8 x13 x30)
 (r54:0≤-2+x29+x9+(-2)*x27+(-2)*x14+(-2)*x34+(-1)*x32+(-3)*x30)
 (r55:bZV x13)
 (r56:bZV x14)
 (r57:bZBP x26 x15)
 (r58:(0≤-1+x8+(-1)*x27+x2+(-1)*x34+(-1)*x32+x12+x30∨0≤(-1)*x8+x27+(-1)*x2+x34+x32+(-1)*x12+(-1)*x30))
 (r59:bZKr x8 x16 x30)
 (r60:(0≤-1+(-1)*x3+(-1)*x34+(-1)*x12+(-1)*x27+(-1)*x21+x9+x30∨0≤x3+x34+x12+x27+x21+(-1)*x9+(-1)*x30))
 (r61:(0≤1+x3+x34+x12+x13+2*x30+x14∨0≤-2+(-1)*x3+(-1)*x34+(-1)*x12+(-1)*x13+(-2)*x30+(-1)*x14))
 (r62:bZDZ x10 x13)
 (r63:(0≤-2+(-1)*x8+2*x14+x27+(-1)*x1+(-3)*x3+2*x34+(-1)*x16+x32+3*x30+(-3)*x21∨0≤1+x8+(-2)*x14+(-1)*x27+x1+3*x3+(-2)*x34+x16+(-1)*x32+(-3)*x30+3*x21))
 (r64:(0≤(-1)*x10+(-1)*x26+(-1)*x13+x17+x1+x2∨0≤-1+x10+x26+x13+(-1)*x17+(-1)*x1+(-1)*x2))
 (r65:bZGm x16 x26)
 (r66:(0≤1+(-1)*x2+x3+2*x17+(-1)*x34+(-1)*x12+x27+(-1)*x1+x18+(-1)*x8+3*x30+x14∨0≤-2+x2+(-1)*x3+(-2)*x17+x34+x12+(-1)*x27+x1+(-1)*x18+x8+(-3)*x30+(-1)*x14))
 (r67:(0≤1+x21+(-2)*x10+(-1)*x2+x3+2*x17+(-1)*x13+2*x27+(-1)*x9+(-1)*x8+2*x30+x14+(-1)*x26∨0≤-2+(-1)*x21+2*x10+x2+(-1)*x3+(-2)*x17+x13+(-2)*x27+x9+x8+(-2)*x30+(-1)*x14+x26))
 : False := by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35)
  (b 34 (efi jVM8 jVMA (l (q (a jVKn jVFI))) (l (q jV3O)) (l jV3P) (l jVjB) jVMO (l jVbb) (l jVoa) (l (o jVCh jVHw)) jVCT (l (q jV3I)) jVob jVTT jVLW jVYA (l (q jVoc)) jVgR jVQD jVBJ jVK6 (l jVod) (l jV3J) (l jVoe) jVCU (l jVof) jVPY jVOf jVA9 jVD7 jVJV (l (q jVdi)) jVIN (l jVRM)) (b 51 (b 42 (b 38 (b 36 (b 35 jVNa (l jVeo)) (b 37 jVBo jVRl)) (b 40 (b 39 (l (q jVog)) jVoh) (b 41 jVEx jVI7))) (b 46 (b 44 (b 43 jVNc jVNd) (b 45 (l jVoi) (l jVoj))) jV3K)) (b 59 (b 55 (b 53 (b 52 (l (q jVok)) jVdY) (b 54 (l jVol) (l (q jV3Q)))) (b 57 (b 56 jVCf jVCw) (b 58 (l jV3R) (l (o (q (a (a (a (a (a (a jVCy jVm) (v 2)) jVAR) jV5) jVI) jVa)) (q (a (a (a (a (a (a jVA jVX) jVH) jVAC) jV3) jVN) jVy))))))) (b 63 (b 61 (b 60 (l (o (q (a (a jVA jVr) jVa)) (q (a (a jVCy jVc) jVy)))) (l (o (q (a (a (a (a (a (a jVHV jVAR) jVN) jVm) jVx) (v 9)) jVa)) (q (a (a (a (a (a (a (v 3) jVAC) jVI) jVX) jVW) jVC) jVy))))) (b 62 (l (o (q (a (a (a (a (a jVam jVAC) jVI) jVL) jVBf) jVK)) (q (a (a (a (a (a (a jVAc jVP) jVAR) jVN) jVk) jVCE) jVq)))) (l (o (q (a jVD jVL)) (q (a jVDV jVk)))))) (b 65 (b 64 (l (o (q (a (a (a (a (a (a (a (a (a jVWH jVAg) jVX) jVe) jVCo) jVDZ) jVr) jV3) jVOj) jVIw)) (q (a (a (a (a (a (a (a (a (a jVJZ jVAi) jVm) (v 1)) jVCi) jVDY) jVc) jV5) jVGk) jVGG)))) (l (o (q (a (a (a (a (a jVD jVs) jVk) jVT) (v 1)) (v 2))) (q (a (a (a (a (a jVDV jVV) jVL) jVg) jVe) jVH))))) (b 66 (l (o (q (a jVr jVs)) (q (a jVGg jVV)))) (b 67 (l (o (q (a (a (a (a (a (a (a (a (a jVTe jVAz) jVAR) jVN) jVX) jVe) jVZ) jVA) jVOj) jVK)) (q (a (a (a (a (a (a (a (a (a jVTf jVAo) jVAC) jVI) jVm) (v 1)) jVn) (v 8)) jVGk) jVq)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVGd jVAA) jVH) (v 3)) jVAz) jVk) jVBt) jVC) jVA) jVBf) jVK) jVs)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVAc jVx) jVAG) (v 2)) jVP) jVAo) jVL) jVB3) (v 9)) (v 8)) jVCE) jVq) jVV)))))))))))
  (d 55 (uD 0x149931) (d 35 (bKD 0x139c048797985cd7e9393524004a10acda9c1d0bde479611cb5f60c7da732641920c149831f66fd3839090985e0f05c3d7b1765f0f1f128342c4166e841442a3821078209) (d 56 Jh (d 8 (bKD 0x24e8c4bc72263f9c1f9e3e8fc3e793ccf26c730c1009b0428b36c7461819c95e0e081e46e3fcf07f7f9f4fcba73e0c1a71e44c913a2188976dc784201130dcbeecf031e7a1ce78471ee11ef3e9f91ba62c91e33608ef9e23f7c7910e06f0815608fb02104233a2383f8f3f39c231ec23b9e4f91b48a48e2682379e47de392181b800a8238c382b8b9c7e3596bc7bcd63d9f9ce74f3977e77dd63c0f09df359767796fd761d9eefa1d377cd63c2f09849c8ce0ac0f3f9e4fdf3dc13a4f3275d39f040938f226c97a2043dcedb8f048930d89fc8d8fe707efe7a7cb4cf0414c720c1009a0020b6d8e0be1711c917afa7af8faefa7ac9e9e0f514004a2220b0faf83e30ac7e309ce4a0b91ca11957d045551378a382a0a4823e8fa9394da2160dc5e5c8595f072aa622820edd0481c9b10785ee4e9c7810fe383fcccfa75e6c38b00502092000b131fe8fc7461789cbc61f795c9d79db6ba668e28e40009e3939e6b8e8c2a0f8a1f) (d 9 (bKD 0x747218080e4e171307f3be7c3bc3af9868baf8383833a534a67a0551c7cd045523cf83a3a510fdce3181e3f307f34235800339c9e81247eb1810921337d3997581383870e08e43c138872d7f8d0e84e20404746e8dd3b2627c7d9306704e2244a43c6bb21cb8789c7e37e3e1be1e7964b45a5c4e274f81008273198d39cf6d2e7ceaf0f8110893210623382503d2241b99e68670da954a4840c12b4081126cd9252e54394a340a14e41c804783e07ba9c1ca408d06112091c1c00b886288884213193199ada5052988444a4a860e313381f03d9324b2b945613a9d452c964954b2371b9d093994cf25d15a8306209990e01ec0b9c17843f9c1fa7cf5d325f745e8fa3e028214800e2c797c9e74619b3dc70363f9c1fcf9eb9619ebae79e00651200041678984f1db4432639c7850fe383f4dc7b87567d3af366c1120414902284c7fa2f1d1868bf15c861f18139f878687967517696856cec1a5cd27a8bc7da8df49d49d4da2711d41a012d1682c65a8c445bbd07043e0ab3b41ab0c6c19f069db07a6c362c162349a4cd59964b63cd2696c58b32318c084af19f340deb1a57664c198a4673e8cb9ab26674ce9ab73ee7d3d26e747eae199333b67531194ef35a9dce5f5601dab3e8078700ca7cfcbde8bdbcbcbc8d5753432a55eafcdb9b763d1e31e94b4b3cbfcc8186266c3e07ae24f5a7124aca989a295a24c44d2796294952d184c9753dd7348887a61d91ba24c4483c3de11a30891e9c4af5047c90149c7c1f021291c128495d3a10f22810c1b3c93921f700c423361f03e4f5b8489c6949542b2126109a4f9034952a8c2543bd070418d650f7397d580661167c42482089080400f55176353877a5fb4847d41cec1963a0b4dd4e908494a41e99d6dd6dc192665246031f487552bc7107da8424c46705307e939c230974982b632695420b6c09bd18407f605c1c71470c30c78d31d34de39d55425c824279eb0e304012190c01e9cecf4101dad5dce5f56019a559f1244082241c0e83d10e7c7e3789887193bf88d2cc783e3cf8806a9899880699894c0131ca78fc7a187d127d127d4c1fd89131c0680693247cc7a30d4921b1941ebfc8c11f0e2734b97786fd798cc6a32887c5ae4eaef2f52f52ff6f76f7517db2f9f3ac3cbbcbd6bd66126233c2c83d544d33c458471ce5cca28b9032564ac8b92b24b0bf8474e6947bba7749619126addca7d06a61b8e6d8890a4119c15c1e3d78f318c3ece1ee537b1a694a0105f7ef6d208223301603d39d9e92b4498608b062d593b5a650a92a542174085888b5291828c303b9a7958893a9aa9480a8cba8c88508c9d3aeae87454707274c8dd89c60c024341e83cbc61f795c9ee977ae386ba669a39000278e4e798fe8c2c378a5b) (d 57 Ji (d 7 (bKD 0x9ce831c383f37cf0de3afb2e2cf83061cda42010494082158f7563c197321b41c70e0fcdf3c378ebecb8b3e0c1873690a041250200563dd58f067c357fbe6f9f739c7edfb23a3e108c74b0a4b0803bf74e17854f716bd8bb5f0f1a66002a4c416903cd4c0f085de07) (d 4 (d 12 (bKD 0x7a7c60745e5c7e4e82ad970924a434f9aa342404526654531932ca43515b644263050921a0dc1ebefd08cde131d84da9c9b4724c000a7a859e60840209af4ce09810261c4dce17afde2fbce6332997c3f3963f0821c769b197c98fcee5b3c229241c8266c3e07c03b0bf79fdd7ce71ee09d03ad35a734e13baf1d6b9c490921debae39a0b42e9cc39a271ee09dfaf9d639c49492984808cf8be0f82dfdcf95fc67dce22f339faceb5ad672bf893b9c040102fea4f3324ca72cc3351799c9739fc9399c044113093919f1701e4f4a4246f350d29f1403170d26954a18cd4eca7ce070273da9cba7b3389cf18f957613e70b83d4010623402b03e8040548500c40b616c4d91203a1800c21843417448126020040098542200982e820030a6140844d97947f0c0d916707e9f0409dcc0cb14f4cd4041ec00082c7f0cd1d186b275c28fe181b22ce0fd3e04ceb9819629e99a8083d8001058fe19a3a30d64e51fc3036459c1fa7c11d73032c53d3350107b00020b1fc3347461a49d73a60c89b0e2cd9eb572e9a30a9e1a594ba85206678e2878c1404864360799360d99ce178c35cf0cf2c32c53d33520c7b08220b0d70cd1d18691f74625e29fc302e459c1fbc5ce05e273a2f58a7a66aa51a68a4967b5477d00d98f0af14fe181722ce0fde2e1382f139d17ac53d335528d34524b3daa3be806ec78652b309ce1276728021a1c158b8d62f7627b8dc8f31ada47cd947ce718ea60c4f47ccacb4e72f29a9838c4ce07c0f834080808080404546406182416241112140384b42426083080b0d21e25) (bKD 0xf4f904c4bcc09d2710499532a98cc23f19a3c27a1d51e13d2517190cc3326654d1e9ccd1347d4210a7464334626e3e749c412654caa63308fc66ba8f43aa3c27a4a2e32198664cca9a3d399a268fa84214e8c8668c4cc7b00cb9f339c2f3ae382b8e403eb14f4cd54044d1415d10551d186337b5e17139d97981d21201fa187aac023973d09ac5b23d0b126121522a4c54e109907a380bd2422f01b4b29a3065a611082966e00f48c290486c5a0792143022c6108090f43f1152228a2231419118192f53d26741af445204c14643dd1c8898717f8dfbc0bebfe4be0fe85e1934ccb871cf0d3aff8ae8ae917ad3efd313c97c73fd34e3fe2bb2bb39092119e1601e8707e3dcf1f3d8442f14c56714cfc3386b0d7d92a697fbb28513b7028050b3088f03ab73b214db1f214823362c03ce7407919e0ca0764a522ba1318574114a9e34f4a78cec18020a198d93a014c1e69d887443c40a098f03c455bf9f4d16565d79338fcf7871f25ddf673675674c3e1eccb4fbd3dccb56d0f0f9da0da105161f40643ea5a3ded83c85a48ce0c20f3a70a0c792c8d9e0fe7a1184904712412c6b0cc9f4e6568f73a34788502ea47a3082121d1201ec19cae7f85645856f2492591a02730fc62b08268fcac225862a827df0561289506104133c2383cf4ea50c7a0d9d7610f8dce10f9f9a195668cd2640ddc43352487e87352a401920f320240841ed20243d54821f8c5bbbbc9fe2bea629ea9c8b8a7534f98b426106a9e6fa838a1f192814272c5ccc7c690629db448916f607d372a9830e46730857e613d595695a880a694c3d385532f5be67cb3144420cf34f4616dc90a3919b1441e3a3e9f07cbe70bce3c89e442321189c73d73cd9f3f9e3904fdc7461b51d81386795c7f82b1160adf26549402718f915820469f4c11360c9409f7e0560a1484208467446079eb92e4f9299383bc9402a934804d25412826d4c4e272698f511e3d152804024f4989d188f675e2e920624c9992b4660ff8cd4b05a4968b49a12034c84c59a32532803d2180200f98410181224c19a3146bf6b02f272e3a3f49a7ba528d599bc1b218e4289a189ce1791ed70de7a4df1e0c6b6489a21527384e6c9288d578017ef7d4e1defe27e7e9b2da6d94f88f270b77f0f0782bd5bee1f30c37c4fbe1f2dcfc3c9e499083119d14c1e65721c70cf0ea753c9cf22bd618dc6e375ec613a6180c07956bd35e90c6f3780a0e024362403e7e89f8a7e3ff9967d80fccfe2b79c1fde97ba97bc97bd577856ca04ed6f09582560adca04f25bef27e52df12df7d5de82724fd204e56f09592564c356467c7d07d32a72e0aef9beefe973c6f3ab95caeaae752bc31c39bce1c0e38757954bc78b2d7ec39e70bc483944cf09a0fa6528871c68a08450942cb72d0b6d24a098508380e02866245d41451146d438a541550a60420e2388691429e6fa863f0262b10422393c3842963101f48011520fa769024618d1f585ef613ce3388f186bb4c7d629e38e19a9a226f687c69aa38eba3943863a70fbf0f8f8f8f8b9afa7846175f8f578f7e4f0f15b1ad2e3e0402482888cf0780f3e7bc7c7c7c7c3c3d77aefe3c5cfd3cdd3594f7d0f7a7ab8f8212022390ea7e43)) (bKD 0xf47c9b467c3857875f74307070909432652b5030373630709502641a69c6139ef878f1e3c595e9c042d7c7571e89387134552c7ec41024670320790d04081020204a9502063090b2344109830ed1226118885d9ff3f0f1e3c798cbe6f0b5f65764004e318fd6963e30a72e07)))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r34,r35⟩,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨r42,r43⟩,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨r53,r54⟩⟩,⟨⟨r55,r56⟩,⟨r57,r58⟩⟩⟩,⟨⟨⟨r59,r60⟩,⟨r61,r62⟩⟩,⟨⟨r63,r64⟩,⟨r65,⟨r66,r67⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[Jt,Ju,Jv,Jw,Jx,Jy].getD i Jt) (fun i=>[(uD),((fun t=>jU (t%268435456) (t >>> 28))),(uCw),(uAN),(uCP),(uCx),(uIq),(uES),(uCA),(uJW),(uY3),(uGX),(uIY),(uBr),(uBW),(uKg),(uK7),(uVm),(uSi),(uKn),(uU8)].getD i (uD)) (uD) 6 3 5
theorem uCnG {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:bZAz x21 x10)
 (r1:bZH7 x22 x21)
 (r2:bZGF x22 x21 x8 x19)
 (r3:bZBa x22 x21 x8 x19)
 (r4:bZDH x23 x8 x22)
 (r5:0≤x24+x18+x3)
 (r6:bZAV x24 x35 x2 x18 x3)
 (r7:bZDS x18 x25)
 (r8:0≤x26)
 (r9:bZx x26 x31 x10 x8)
 (r10:bZBg x26 x15)
 (r11:bZFC x2 x3 x16)
 (r12:bZAf x5 x11)
 (r13:bZAy x17 x34 x12)
 (r14:bZC3 x17 x34 x12)
 (r15:bZAf x18 x13)
 (r16:bZAf x8 x14)
 (r17:0≤x8)
 (r18:0≤1+x19)
 (r19:bZCB x8 x19 x27 x33)
 (r20:bZBM x31 x27 x17)
 (r21:0≤x21)
 (r22:bZAz x21 x31)
 (r23:bZIQ x10 x20)
 (r24:bZDk x33)
 (r25:0≤x0)
 (r26:0≤x35)
 (r27:bZCa x27 x9 x0)
 (r28:bZBM x1 x9 x18)
 (r29:bZAt x28 x23)
 (r30:bZHR x28 x3)
 (r31:bZBI x29 x24)
 (r32:0≤x18)
 (r33:bZBf x0 x25)
 (r34:bZCr x27 x17 x8 x2 x15 x1)
 (r35:bZEn x17 x21 x8 x1)
 (r36:0≤x34)
 (r37:bZES x5 x20 x8 x2)
 (r38:bZBn x4 x27 x17 x3 x8 x2)
 (r39:bZB3 x4 x27 x17 x3 x8 x2)
 (r40:bZB9 x7 x27 x17 x34 x8 x2)
 (r41:bZFU x7 x27 x17 x34 x8 x2)
 (r42:bZBs x6 x5)
 (r43:bZA2 x5 x6)
 (r44:bZAE x4 x7 x6)
 (r45:bZAE x6 x4 x7)
 (r46:bZHW x2 x3 x16)
 (r47:bZNz x17 x34 x7 x5 x11 x32)
 (r48:bZE8 x12 x32)
 (r49:bZE8 x13 x30)
 (r50:0≤-2+x29+x9+(-2)*x27+(-2)*x14+(-2)*x34+(-1)*x32+(-3)*x30)
 (r51:bZV x13)
 (r52:bZV x14)
 (r53:bZBP x26 x15)
 (r54:bZD9 x17 x34 x12)
 (r55:bZCu x27 x18)
 (r56:bZa x16)
 : False := by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35)
  (ef5 jVMA (l (q (a jVKn jVFI))) (l (q jV3O)) (l jV3P) (l jVbb) (l jV3G) (l jVoa) (l (o jVCh jVHw)) jVCT jVob jVTT jVLW jVYA (l (q (a (a jVT jVAR) jVAP))) (l (q jVoc)) jVgR jVQD jVBJ jVK6 (l jVod) (l jVoe) jVCU (l jVof) jVPY jVOf jVA9 jVD7 jVJV jVIN (l jVRM) jVNa (l jVeo) jVBo jVRl (l (q jVog)) jVoh jVEx jVI7 jVNc jVNd (l jVoi) (l jVoj) jVDI jVDl jVDe jVCu jVN1 (l (q jVok)) jVdY (l jVol) (l (q jV3Q)) jVCf jVCw (l jV3R) (l (o (q (a (a jVG7 jVAR) jVN)) (q (a (a jVg jVAC) jVI)))) (l (o (q (a jVGC jVn)) (q (a jVX jVZ)))) jVEI)
  (d 51 (uD 0x14982f) (d 31 (bKE 0x11b40e1e5e61735fa4e3d490010842b369f0745c5e8f588eb5ec31ec5724390c321850c31ecdf3c1c8284c2e0f0e81ebd8bb5f0f3e3a1a2c416bdd0510a0e0803c209) (d 35 (bKE 0x6819b04063d2cbcc2e6cf58c002954005a113e400f0851ec12a9fa7e5f9e17cf1e64d18ff0ebc1020e2cda925f39835e481210191fb6a3f4bcbf3c2f9e7993467f875e08107166d592f79ae60d7920478666ed253cd1dde273b89df3e65c2f631713b3305cc5d474cfdd5a25273cca00e213381f0789ccfbb899d89bcf2585d18b13490598b51e67deb029339383044cd86e1fe965e617367ac60014aa102cf13e4260f97d140d1700e3fab6121c3a39d2d664871648e23a5d70e4b0061142c1187ba1d745acc8b16491443d619d2c020450a8441e3ad567d7985cd6758fc1ea71e8c79212267e8d19b0909d358f57d8bb2e3d3971a3ce87b92249be6f43dac14426542b0f4c0760a32028500050238d0706818450a0401f450345c038f94225) (bKE 0x6819b04063d3cbcc2e6ff18005280a70057e400f07c9c73c78fb176ca1e1e00664a1e3a67e618038434ef1e5ec5db28f8019878a878ea398600e104f9e33d7b176fe6001a1a01a2600be18483f3e384063e9f2f9c2f3af3e134f0410c5509c1c79f6e8e484410addf758e1507f7f25e4785ef65a68bc2f51d2f30c17c479b3cf2723c2fb9e8e17b863c3b873f72e3e2e8e1ecb8f31e341e2667ccba2138fbad166e1e799cf8b9c454061099f1043eb5a1f983e8b17982e6719d679f939ea9384425f68db0a25c7f305e8585e605cc8799d3c8fc9cf549c2211fda36c2b8f7f381f46c5f382f39e9ae40fccf3da209e40208fed8e800480c61f5701fba3c2ecf9f328f631678003c2d4480382ecb9c5b1807061099b0d43c97f68e385e47588eb0dd3f0dc90ec000724d7248de4b872586000a6039050d87a1e3d3810700a0939501202130202a62036103f945dc3e5e62e6bf187436001ca2e271842f368c3001c1462860310f3e9f2f9c2f3af3e134f0410c5511304011f6e8e4930a9df7080c2c3dc5e61735e7a7800529b4a4f6d19024211a3f0f87716fcf17cb0658c9b931de10209ed87b45e1dc31831dfcf0c81070728a180fc3c97f9d04f6e1de4c1dc997a727af5300000f11312671e724f3ce0e4a64c80010c07edef8387cb905934e5b551347259e02593610338b0f4b2f30b9af3d3c00295184f6d19098422e734d010a0448502a4e092fea1d6b6563ea2f30b9aceb6d39e8c87183c0065ae8db08d3eb58fa797985cd6759efc9cf464999212097da36c14446542c0f8ecade68fb1765c7a74a3ce87983cc3c00e37a1ed612abd6b2f4f1f30b9ace9e5f939e83d26648481c3fb41e6b8529f1d84af585e8f588eb644b16c5f34b3410c8a08c20a3619facb501c82860360f1ec4bd8bb6f171733300e20b001c6e19ecd0510a170a83c9285d1d446abd0945a293729c22c28423d26869d4b4030c50c0621fc25828ba8c2850001203aa41c1a061142a110794247))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩,⟨⟨⟨⟨r28,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨⟨r38,r39⟩,⟨r40,r41⟩⟩⟩⟩,⟨⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩,⟨⟨⟨r49,r50⟩,⟨r51,r52⟩⟩,⟨⟨r53,r54⟩,⟨r55,r56⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBce {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zm zo zpi zs zsec zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r14:(zy≤1))
 (r15:(zF≥0))
 (r17:(zzd≥0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)→((zs≤(max ((-zzd)-zR) ((-zg1)-zT)))∧((4*zs)≤(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r29:(zg1≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r40:bZFe zo zg za zR zth zm ze zi zQ)
 (r41:((zg>0)→(((zm+zi)-ze)≤(za+(2*zQ)))))
 (r42:(zyy≥0))
 (r44:bZGH zX zk zH za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r62:(((zR-zT)%8)=0))
 (r66:((((zg-zyy)-zZz)-(zX%2))≤zv))
 (r68:(((zg-zyy)-((zg-zyy)%2))≤zv))
 (r83:((zg1-(zg1%2))≤zsec))
 :0≤((((((((((0+((-1)*zs))+(1*za))+((-1)*zd))+(2*zo))+((-1)*(za%2)))+(1*zi))+(2*zyy))+(1*zH))+(1*zv))+(3*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx2:ℤ:=(max (za+3*0) (zmx1))
  let zmx3:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx4:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zmx7:ℤ:=(max (0) (zth-zdq0-za-0+0))
  let zdq8:ℤ:=((1+zmx7)/2)
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zg1)/2)
  let zdq13:ℤ:=((za)/2)
  exact uCnC (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zm) (x22:=zmx1) (x23:=zmx2) (x24:=zmx3) (x25:=zmx4) (x26:=zmx7) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zsec) (x31:=zth) (x32:=zv) (x33:=zy) (x34:=zyy) (x35:=zzd)
   om30
   om5
   om137
   om160
   om138
   om170
   om139
   om67
   om35
   om73
   om549
   om550
   om335
   om336
   om39
   om0
   om24
   om0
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
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (om141 r23)
   (om12 r24)
   (om36 r25)
   (om83 r25)
   r29
   (om378 r40)
   (om190 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om48 r62)
   (om272 r66)
   (om52 r68)
   (om155 r83)
   (by clear * - no;omega)
   om6
   om6
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om109
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om476
   om154
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx2:ℤ:=(max (za+3*0) (zmx1))
  let zmx3:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx5:ℤ:=(if 0<zg then 1 else 0)
  let zmx6:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx7:ℤ:=(max (0) (zth-zdq0-za-1+0))
  let zdq8:ℤ:=((1+zmx7)/2)
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zg1)/2)
  let zdq13:ℤ:=((za)/2)
  exact uCnD (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zm) (x22:=zmx1) (x23:=zmx2) (x24:=zmx3) (x25:=zmx5) (x26:=zmx6) (x27:=zmx7) (x28:=zo) (x29:=zpi) (x30:=zs) (x31:=zsec) (x32:=zth) (x33:=zv) (x34:=zy) (x35:=zyy) (x36:=zzd)
   om5
   om85
   om88
   om75
   om100
   om76
   om35
   om42
   om45
   om172
   om209
   om162
   om163
   om39
   om0
   om60
   om24
   om0
   om2
   om0
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r29
   (om104 r30)
   (om77 r30)
   (om164 r40)
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om46 r49)
   (om48 r62)
   (om272 r66)
   (om52 r68)
   (om155 r83)
   (by clear * - no;omega)
   om6
   om6
   om8
   (by clear * -;omega)
   om397
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om109
   om384
   om193
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx2:ℤ:=(max (za+3*0) (zmx1))
  let zmx3:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx6:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx7:ℤ:=(max (0) (zth-zdq0-za-1+0))
  let zdq8:ℤ:=((1+zmx7)/2)
  let zdq10:ℤ:=((zX)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zg1)/2)
  let zdq13:ℤ:=((za)/2)
  exact uCnE (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq8) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=zmx1) (x22:=zmx2) (x23:=zmx3) (x24:=zmx6) (x25:=zmx7) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zsec) (x30:=zth) (x31:=zv) (x32:=zy) (x33:=zyy) (x34:=zzd)
   om5
   om85
   om75
   om103
   om76
   om35
   om45
   om172
   om162
   om163
   om0
   om24
   om0
   om0
   r5
   (om27 r6)
   (om7 r7)
   (om1 r8)
   r9
   (om10 r10)
   (om34 r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r29
   (om77 r30)
   (om164 r40)
   (om145 r41)
   r42
   (by clear * - r44;omega)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om46 r49)
   (om272 r66)
   (om52 r68)
   (om155 r83)
   (by clear * - no;omega)
   om6
   om6
   om8
   om249
   (by clear * -;omega)
   om384
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx2:ℤ:=(max (za+3*1) (zmx1))
  let zmx3:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx6:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx7:ℤ:=(max (0) (zth-zdq0-za-1+1))
  let zdq8:ℤ:=((1+zmx7)/2)
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zg1)/2)
  let zdq13:ℤ:=((za)/2)
  exact uCnF (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zm) (x22:=zmx1) (x23:=zmx2) (x24:=zmx3) (x25:=zmx6) (x26:=zmx7) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zsec) (x31:=zth) (x32:=zv) (x33:=zy) (x34:=zyy) (x35:=zzd)
   om30
   om5
   om70
   om80
   om62
   om97
   om89
   om63
   om35
   om45
   om606
   om401
   om316
   om289
   om39
   om0
   om24
   om0
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om4 r19)
   (om1 r19)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   r29
   (om77 r30)
   (om324 r40)
   (om129 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om48 r62)
   (om272 r66)
   (om52 r68)
   (om155 r83)
   (by clear * - no;omega)
   om6
   om6
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx2:ℤ:=(max (za+3*1) (zmx1))
  let zmx3:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx6:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx7:ℤ:=(max (0) (zth-zdq0-za-1+1))
  let zdq8:ℤ:=((1+zmx7)/2)
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zX)/2)
  let zdq11:ℤ:=((zg-zyy)/2)
  let zdq12:ℤ:=((zg1)/2)
  let zdq13:ℤ:=((za)/2)
  exact uCnG (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq13) (x15:=zdq8) (x16:=zdq9) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zm) (x22:=zmx1) (x23:=zmx2) (x24:=zmx3) (x25:=zmx6) (x26:=zmx7) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zsec) (x31:=zth) (x32:=zv) (x33:=zy) (x34:=zyy) (x35:=zzd)
   om5
   om70
   om80
   om62
   om63
   om67
   om35
   om45
   om606
   om316
   om289
   om39
   om0
   om60
   om24
   om0
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om3 r14)
   r15
   r17
   (om9 r18)
   (om1 r19)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   r29
   (om77 r30)
   (om324 r40)
   (om129 r41)
   r42
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om48 r62)
   (om272 r66)
   (om52 r68)
   (om155 r83)
   (by clear * - no;omega)
   om6
   om6
   (by clear * -;omega)
   om345
   om154
   om109

end ProximityPrize.SubmissionBinaryLower.uhf
