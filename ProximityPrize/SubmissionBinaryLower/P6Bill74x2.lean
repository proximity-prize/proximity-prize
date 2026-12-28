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
private abbrev JA:=(uAx 0x43222570a12014119180a5727a112010af)
private abbrev JB:=(s 3 13 18 0x17300d010012403c1a0158f0928d028ca58d2c6aaa35561309a0119d550)
private abbrev JC:=(uOx 0x6048084c6d1218860244893682448)
private abbrev JD:=(d 48 (jU 11833871 0x8e39e09e43e19e4e0e3d06691db78130132b7b79c2b78131f) JC)
private abbrev JE:=(uOq 0x511031d1812313393a81108110e7202138383b11e0)
private abbrev JF:=(d 48 (jU 7475727 0x58a420d2171e65fdf265321547cbcbaa) JC)
private abbrev JG:=(s 3 12 17 0xf605a12403222e638c38a2e52c52e02d00410b13885b022c2c0)
private abbrev JH:=(uFs 0x1ba058)
private abbrev JI:=(uFs 0x1076d8)
private abbrev JJ:=(uAA 0x97443661655b63)
private abbrev JK:=(s 6 7 4 0xa9070c3)
private abbrev JL:=(d 57 (jU 8589974 0x3f4385c5e73babcce071f0d560337abc000017bcee3e3ef178bd008047) (d 68 (uC2 0x5efd978d1b08e8c0cc48ce3c8e20212c578b33b78fc4750508f) (uC2 0x5efd978d1b08e9c0cc48ce3c8e20212c578b33b78fc4750508f)))
private abbrev JM:=(uI 0x9d447543)
private abbrev JN:=(uB 0x541008c)
private abbrev JO:=(jU 6427279 0x472c8ed18f88bb75c3d58e46e60429991c2847)
private abbrev JP:=(s 5 7 13 0x5740922a048a71224999b46)
private abbrev JQ:=(uW 0x454d3841204122242a9820)
private abbrev JR:=(uGX 0x21a04b4a1c98ef10a4)
private abbrev JS:=(d 23 (s 5 10 15 0x2a78004288025822044096650566d358550974) (jU 6298258 0x149fbe0350806bed38fc3d2153098102b9f6f5ea695a7))
private abbrev JT:=(s 5 6 5 0x3183c838)
private abbrev JU:=(uAA 0x974421a0485d54)
private abbrev JV:=(uE 0x9d41427543)
private abbrev JW:=(uAA 0x58444182395b23)
private abbrev JX:=(uB 0x5054482)
private abbrev JY:=(uBb 0x2310480981109d5008c5683)
private abbrev JZ:=(uBb 0x2304450980503d2008c5683)
private abbrev Ja:=(uPs 0x9d4ca22279dea11dc0b4304f7f)
private abbrev Jb:=(uK 0x9ee441404f41)
private abbrev Jc:=(uB 0x521029d)
private abbrev Jd:=(jU 5247768 0x2a208cbc6409a218b824870e19206403ee27480531e387a4493c2)
private abbrev Je:=(uJY 0x38bf2facb933e373ed368f730ca9ebaea939379bd9647)
private abbrev Jf:=(uCc 0xa5569d4409aaa1)
private abbrev Jg:=(uB7 0x14aad3aa9aaa1)
private abbrev Jh:=(jU 3185421 0x14dc327e5104444291ccbf)
private abbrev Ji:=(uAU 0x959e23604227872121404823)
private abbrev Jj:=(uDd 0x781185121751301a463412103710141212303a101c)
private abbrev Jk:=(uG 0x42921048051)
private abbrev Jl:=(jU 6394512 0x8f7eae264656d09e3ec0f661f3f48e9f90f4e563)
private abbrev Jm:=(uFy 0x6482d393f3bf4f99607bf014c923c1f5d051c3)
private abbrev Jn:=(uES 0x1531c9b34dc4237224ac9527d8d92656b1b24cad535d022b905631d26d0233)
private abbrev Jo:=(uDe 0x8283a028a4c13b0d6c21c0140a0c260094e6a72018441822914cc06c)
private abbrev Jp:=(uQ9 0x167e9239f8c7e0b42fe0be60fbf11df7c477a202a1cf561f01de7940a8e23)
private abbrev Jq:=(uWX 0x63c77ca7f1f15348739ccb19d5d077c24e729c13e620892747d1df9ce2288f10c57f10)
private abbrev Jr:=(d 47 (uI5 0x19f47f2f2ccbb51c8c7f5971f7045cb49238dc909067d2cc67d1fe1fc99665ccf274fb1bd25247) Jh)
private abbrev Js:=(d 93 (uDx 0x2d5a710b9a727cacf04fdc5b8cf2448952391a2fe13e9523d0233) (uDe 0x8283a00ca4c13b0c86e210e00a0506130052a72018441822914cc06c))
private abbrev Jt:=(uEB 0x1a185071e721218864ce023bd28421d08512241730443464)
private abbrev Ju:=(jU 8592019 0x9dabcee160b08223a4a711923f539592215b959221d52f102dd2ca7)
private abbrev Jv:=(uDe 0x10aa551459431008c254678b00e074a20d1225013101e0c2391ece064)
private abbrev Jw:=(uM5 0x294c6a1b14e62788d1086a0812a14b12a25086072542895546)
private abbrev Jx:=(uDe 0x10aa551459432008c254678b00e074a20d1225013101e0c2391ece064)
private abbrev Jy:=(jU 4268691 0xcdb1f2f40facd01e0f000115014f01e4086a3)
private abbrev Jz:=(s 4 11 22 0x622c55580dc41952a0708830ac1214608c09522a2589531b319428c51aa6)
private abbrev J0:=(uHC 0xc75795cf011a3f89895d93cfd7a650c258e650ae54ec63109e610c7525c0887)
private abbrev J1:=(uHu 0x1eb7278bdd491d0a9f0c789ee62d6f82f8c7180c1359fa3addff863ac1608e475f)
private abbrev J2:=(uC7 0x13d6f57bfb46a8ee81316459cca9387732a084ec9c00d11da427752528f)
private abbrev J3:=(uSU 0x1fe795a97b132e5c7ae4d7212f9f2f4a47)
private abbrev J4:=(s 4 10 26 0x2020ab2ac51b28319012b19f1700f03d2842d11124065100407c1c23c8fb3c064)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun _=>JA) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(s 5 12 11),(s 4 10 17),(uID),(s 4 13 16),(s 4 14 18),(s 4 12 16),(s 4 10 19),(s 3 14 17),(uHR),(uMS),(uA),(s 3 10 24),(uIq),(s 4 11 16),(uZH),(uLc),(uVZ),(uBW),(uEK),(uSF),(uSc),(uAx),(s 4 11 13),(s 4 12 17)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 1 5
theorem uCi7 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29:ℤ}
 (r0:bZAz x18 x9)
 (r1:0≤x19)
 (r2:bZIh x19 x18 x27)
 (r3:bZAg x19 x18 x27)
 (r4:bZGJ x20 x27 x9 x7)
 (r5:bZx x20 x27 x9 x7)
 (r6:bZBg x20 x12)
 (r7:bZAz x20 x12)
 (r8:bZGw x21 x18)
 (r9:bZGG x21 x18 x7 x15)
 (r10:bZEd x21 x18 x7 x15)
 (r11:bZBf x22 x7)
 (r12:bZBf x22 x21)
 (r13:bZCX x22 x7 x21)
 (r14:0≤x23+x14+x3)
 (r15:bZAV x23 x29 x2 x14 x3)
 (r16:bZGw x4 x10)
 (r17:bZDj x7 x11)
 (r18:bZAf x7 x11)
 (r19:0≤x7)
 (r20:0≤x15)
 (r21:bZE2 x7 x15 x24 x28)
 (r22:bZCB x7 x15 x24 x28)
 (r23:bZAy x27 x24 x13)
 (r24:bZBM x27 x24 x13)
 (r25:0≤x18)
 (r26:bZAz x18 x27)
 (r27:bZE8 x9 x16)
 (r28:bZAt x17 x19)
 (r29:0≤x28)
 (r30:bZDk x28)
 (r31:0≤x29)
 (r32:bZCa x24 x8 x0)
 (r33:bZEv x24 x8 x0)
 (r34:bZBM x1 x8 x14)
 (r35:bZCr x24 x13 x7 x2 x12 x1)
 (r36:bZBf x25 x22)
 (r37:bZAt x25 x22)
 (r38:bZHR x25 x3)
 (r39:bZBI x26 x23)
 (r40:0≤x13)
 (r41:0≤x26)
 (r42:0≤x3+x16)
 (r43:bZHR x25 x2)
 (r44:bZES x5 x16 x7 x2)
 (r45:bZDu x5 x16 x7 x2)
 (r46:bZCR x6 x24 x13 x17 x7 x2)
 (r47:bZBb x6 x24 x13 x17 x7 x2)
 (r48:bZBn x4 x24 x13 x3 x7 x2)
 (r49:bZB3 x4 x24 x13 x3 x7 x2)
 (r50:bZA2 x5 x6)
 (r51:bZBf x13 x14)
 (r52:bZAt x13 x14)
 (r53:bZBf x28 x0)
 (r54:bZAt x28 x0)
 (r55:bZGf x4 x10)
 (r56:0≤7*x16+(-1)*x17+(-7)*x26+x7+3*x8+(-1)*x24+2*x11+x2)
 (r57:0≤5*x16+(-3)*x17+(-4)*x7+2*x8+(-3)*x24+11*x11+x2)
 (r58:0≤4*x16+(-2)*x17+(-1)*x26+(-3)*x7+x8+(-1)*x24+8*x11+x2)
 (r59:bZNg x16 x17 x26 x7 x8 x11 x2)
 (r60:0≤17*x16+(-3)*x17+(-16)*x26+(-1)*x7+10*x8+(-5)*x24+12*x11+2*x2)
 (r61:0≤9*x16+(-12)*x26+(-10)*x7+(-12)*x8+8*x24+24*x11)
 (r62:0≤-1+(-8)*x16+2*x17+6*x26+x7+(-4)*x8+3*x24+(-8)*x11+(-2)*x2)
 (r63:bZa x28)
 (r64:bZV x2)
 (r65:bZBC x7 x11)
 (r66:bZAN x10)
 (r67:bZBK x8)
 (r68:bZBK x12)
 (r69:bZa x2)
 (r70:bZa x10)
 (r71:bZa x11)
 (r72:bZa x13)
 (r73:bZBK x9)
 (r74:bZEq x20)
 (r75:bZH6 x15)
 (r76:bZDg x1)
 : False := by
 exact Gap74.uci (jYd x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29)
  (efAP (l (q (a jVn jV6))) jVBe (l (q (a (a jVh jVAq) jVX))) (l (o jVDW (q (a (a jVi jVA0) jVm)))) (l (q (a (a (a jVS jVm) (v 9)) (v 7)))) (l (o jVDa (q (a (a (a jVl jVX) jVC) jVF)))) (l jVjy) (l (q (a jVl jVAL))) (l jVjz) (l (q (a (a (a jVW jVAq) jVF) jVM))) (l (o jVj0 (q (a (a (a jVx jVA0) (v 7)) jVo)))) (l (q (a jVO jVF))) jVMV (l (o (q (a jVb (v 7))) jVWI)) (l (q (a (a jVU jVK) (v 3)))) (l (o (q (a (a jVR jVw) jVH)) (q (a (a jVR jVq) jVP)))) (l (q (a (v 4) jVD6))) (l (q (a (v 7) jVAD))) (l (q (a jVD5 jVAH))) jVLh jVCY (l (q (a (a (a (v 7) jVM) jVBN) jVz))) (l (q (a (a (a jVF jVo) jVBS) jVu))) (l (q (a (a jVX jVp) jVAf))) (l (q (a jVNP jVAT))) jVBo (l (q (a jVn jVBt))) (l (q (a jVAF jVc))) (l (q (a jVg jVh))) jVC4 jVKJ jVCz (l (q (a (a jVf jVAJ) jVj))) (l (q (a (a jVp jVAE) (v 0)))) (l (q (a (a jVe (v 8)) jVAg))) (l (q (a (a (a (a (a jVp jVk) (v 7)) (v 2)) jVI) (v 1)))) (l (q (a jVv jVb))) (l (q jVdF)) jVRb (l (o jVCv (q jVR4))) jVCA jVCT (l (q (a (v 3) jVc))) (l (q (a jVGe jVBB))) (l (q (a (a (a jVA8 jVr) jVAk) jVBB))) (l (q (a (a (a jVAv jVc) jVAh) jVBi))) (l (q (a (a (a (a (a jVAx jVp) jVAf) jVT) jVAk) jVBB))) (l (q (a (a (a (a jVbx jVAT) jVg) jVAh) jVBi))) (l (q (a (a (a (a (a (v 4) jVp) jVAf) jVP) (v 7)) jV7))) (l (q (a (a (a (a (a jVY jVf) jVAT) (v 3)) jVF) jV8))) jVDl (l (q (a jVL jVq))) (l (q (a jVk jVK))) (l (q (a jVu jVj))) (l (q (a jVz (v 0)))) (l (q (a jVY jVDo))) (l (q (a (a (a (a (a (a (a (m 7 jVc) jVg) (m (-7) jVV)) (v 7)) jVR5) jVp) jVAH) (v 2)))) (l (q (a (a (a (a (a (a (m 5 jVc) jVGh) jVI8) jVAE) jVLR) jVOw) (v 2)))) (l (q (a (a (a (a jVu9 (v 8)) jVp) jVI9) (v 2)))) (l (q (a (a (a jVu9 jVHH) jVR6) (v 2)))) (l (q (a (a (a (a (a (a (a (m 17 jVc) jVGh) (m (-16) jVV)) jVF) (m 10 (v 8))) (m (-5) jVf)) (m 12 jVG)) jV7))) (l (q (a (a (a (a (a (m 9 jVc) (m (-12) jVV)) (m (-10) (v 7))) (m (-12) (v 8))) jVPZ) (m 24 jVG)))) (l (q (a (a (a (a (a (a (a (a jV2 jVPa) jVAz) jVUR) (v 7)) jVIj) jVKR) jVKS) jV8))) (l jVcG) jVPH (l (o (q (a jVF jVAH)) (q (a jVFB jVAD)))) jVLm (l jVap) jVKx jVIL jVE6 jVES jVCn (l jVVq) jVj1 (l (o (q (a (k 20) jVo)) (q (a jVG2 jVM)))) (l jVdG))
  (bKA 0x9c34c83c140c49b91b2eaebf911e857f1f0af2bb60967987859bc3cd92d80e524261b83b088e00b08a1a183809818c1b80d00382a192188f40e9b858f18678e282f5d4071d41bd9b63ee4113a97e792faedce1138881107dcafb91e99e913ab845c5c95c46168242a2803837ac249e1cb378f0d1c32ae39c75ea1ab3ea267afc4e21ea15ab049c5088740f527a091aafc326c398cc26790ca995d4334760304c60e534241903bc8a80060741034c34cb301b3b6b082fc5b78497efc3d05101514286f893ebdf80303e97c7cb893f3bb7a4f8380707cba349f4b954e7c9f5c0a989724c527893d393014824302a83c622111112b850900a08c8c052b93d0908578456e8884e240862340c2422622e300cb455cde115b8adc4d4ad8184c85fb2be2a3945f48b9a8e68f8a8f4afa2bf080947a8f1d2094200514d0a8920f7a808a032fdadf5841ee3e7b604b81b563ec589f4feedf83109080560f10150d140c5e972d895543c6f1cd8302445716b4df3e8e408aeaf01657c6471424619095210980c020a92488a8630b118449f20ffaca8844cca43f975317f4ff4a5149547e37fbea60e434221883c942158e0e8c182d95a5e1765180fe6bbf307a9e52108a138c578c9af09e7bea70001f208e84d63633905869272005d3f2d31f97b67cfeb8f6539c7b2efd3e4f1048f89e4f5b3ccf5249cb8194b9f1a67ffd75db93e6dbf5f93c0013eb79fdf96b9e189e840fe3a6c06d1e4061211064221885c14312c0a80180db894ac220b8e821a0e310c01b4394f711b04909b08d6654be23ac9923a78b0475ea050fe4f3122511182029c554be2a820291d9d5f460a334241583b010421c8d88421c64c310a85283887106252644fb17858ee297864d5a6e79191ebae65dd5f23c204791dcbda2256f8f4911f62d3501c37b00a0844320869048222842f0981200300da4492988a1c820d0366018830078cf7a808a032f88ea6082938bd093cbb32d4e4b3d188d8ce0f97f850ae2880e3e0c60169d257a0c36f074f041cfe2740c31f3687a6877e26864ccc1a1cf68701653428250391301026a38ff293dae4f5375ebf92ebcf2a17afd3baf7a9ea3aa785e051c9090800e3c882444065884048a2180c020b1d089861e11278a1440018075118cc9a2934001e807e450a0ca45185a64349060450807e8300788e4409088062c44528a039c0239c4301c222b983008e43cc20181fb20313dc9b70ac4b7846a8dd91badbefcd49a6c0559a604c699269851cd080720e3c22137c1c8bf3b00ac799b954fc2b014028ec15810eaff45588a4f0e612734261f83e50a401309819a931198ab100b29a88b01a888d2708b58898606e3c8a000c014112067a076025228a43a20f601d8003600d99e847a51a27d80837a1f978a08b6030197453d1d342a403aaf543a449ced1566fabf52ea3d5f68051c0c907a0efd00ec145000c02844833d13214c89d853d0f600f45dd1eecf63bba01a13c142431108468231c98e426318c8064e17304a426c7004c3fc6183e682366ee7d5a6ed3b4042fd67000c3341e1403a5ca8857482387d4c8c2d391380912591301f0b62217dc4c1b84149098720e6070982110c644a2740a2640d004140304d028e400150bd050880899d11a8841bf30742fdb72de7bf30cedc0310d090600ec99028c01c288004ab0658ab006a63828621087c4c0202651cfc9515509d7df25e4b433a1dea97d0c049cd470620e5d)
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨r19,r20⟩,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r38,r39⟩,⟨r40,r41⟩⟩,⟨⟨r42,r43⟩,⟨r44,⟨r45,r46⟩⟩⟩⟩,⟨⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩,⟨⟨r52,r53⟩,⟨r54,⟨r55,r56⟩⟩⟩⟩⟩,⟨⟨⟨⟨r57,r58⟩,⟨r59,⟨r60,r61⟩⟩⟩,⟨⟨r62,r63⟩,⟨r64,⟨r65,r66⟩⟩⟩⟩,⟨⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩,⟨⟨r72,r73⟩,⟨r74,⟨r75,r76⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCi8 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:bZBg x16 x7)
 (r1:bZAz x16 x7)
 (r2:0≤x17)
 (r3:bZIh x17 x16 x26)
 (r4:bZAg x17 x16 x26)
 (r5:bZAt x18 x7)
 (r6:bZCW x18 x7 x26 x16)
 (r7:0≤x19)
 (r8:bZGJ x19 x26 x7 x5)
 (r9:bZx x19 x26 x7 x5)
 (r10:bZBg x19 x10)
 (r11:bZJ0 x20 x16)
 (r12:bZGG x20 x16 x5 x13)
 (r13:bZBt x20 x16 x5 x13)
 (r14:bZBf x21 x5)
 (r15:bZBf x21 x20)
 (r16:bZCX x21 x5 x20)
 (r17:bZAV x22 x28 x2 x12 x3)
 (r18:bZGw x4 x8)
 (r19:bZAf x5 x9)
 (r20:0≤x5)
 (r21:0≤x13)
 (r22:bZE2 x5 x13 x23 x27)
 (r23:bZCB x5 x13 x23 x27)
 (r24:bZAy x26 x23 x11)
 (r25:bZBM x26 x23 x11)
 (r26:0≤x16)
 (r27:bZE8 x7 x14)
 (r28:bZAt x15 x17)
 (r29:0≤x27)
 (r30:bZDk x27)
 (r31:0≤x28)
 (r32:bZCa x23 x6 x0)
 (r33:bZEv x23 x6 x0)
 (r34:bZBM x1 x6 x12)
 (r35:bZBM x18 x5 x2)
 (r36:bZCr x23 x11 x5 x2 x10 x1)
 (r37:bZBf x24 x21)
 (r38:bZAt x24 x21)
 (r39:bZHR x24 x3)
 (r40:bZBI x25 x22)
 (r41:0≤x11)
 (r42:0≤x25)
 (r43:0≤x3+x14)
 (r44:0≤x24+4*x2)
 (r45:bZBn x4 x23 x11 x3 x5 x2)
 (r46:bZB3 x4 x23 x11 x3 x5 x2)
 (r47:bZBf x11 x12)
 (r48:bZAt x11 x12)
 (r49:bZBf x27 x0)
 (r50:bZAt x27 x0)
 (r51:bZGf x4 x8)
 (r52:0≤7*x14+(-1)*x15+(-7)*x25+x5+3*x6+(-1)*x23+2*x9+x2)
 (r53:0≤5*x14+(-3)*x15+(-4)*x5+2*x6+(-3)*x23+11*x9+x2)
 (r54:0≤4*x14+(-2)*x15+(-1)*x25+(-3)*x5+x6+(-1)*x23+8*x9+x2)
 (r55:bZNg x14 x15 x25 x5 x6 x9 x2)
 (r56:0≤17*x14+(-3)*x15+(-16)*x25+(-1)*x5+10*x6+(-5)*x23+12*x9+2*x2)
 (r57:0≤9*x14+(-12)*x25+(-10)*x5+(-12)*x6+8*x23+24*x9)
 (r58:0≤-1+(-8)*x14+2*x15+6*x25+x5+(-4)*x6+3*x23+(-8)*x9+(-2)*x2)
 (r59:bZBC x5 x9)
 (r60:bZa x7)
 (r61:bZBK x10)
 (r62:bZa x0)
 (r63:bZa x8)
 (r64:bZC2 x5 x9)
 (r65:bZa x2)
 (r66:bZAN x18)
 (r67:bZFf x19)
 (r68:bZDg x1)
 (r69:bZFQ x23)
 (r70:bZAN x8)
 (r71:bZDA x6)
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (efAK (l (q (a jVNW jVAh))) (l (q (a jVr jVAk))) jVB2 (l (q (a jVaC jVV))) (l (o jVCk (q (a jVaD jVs)))) (l (q (a jVn (v 7)))) (l (o (q (a jVZ jVF)) (q (a (a jVZ jVs) jVc)))) jVBe (l (q (a (a (a jVh jVs) (v 7)) (v 5)))) (l (o jVDW (q (a (a (a jVi jVV) jVF) jVE)))) jVR0 (l (q (a jVI0 jVCs))) (l (q (a (a jVdH jVE) jVL))) (l (o (q (a jVGU jVCM)) (q (a (a jVdI (v 5)) jVk)))) (l (q (a jVW jVE))) (l jVj2) (l (o (q (a jVx (v 5))) (q (a jVx jVS)))) (l (o (q (a (a jVb jVz) jVH)) (q (a (a jVb jVN) jVP)))) (l (q (a (v 4) jVIj))) (l jVj3) jVLv jVCA (l (q (a (a (a (v 5) jVL) jVA2) jVm))) (l (q (a (a (a jVE jVk) jVBD) jVX))) (l (q (a (a jVV jVR) jVAD))) (l (q (a jVR4 jVAH))) jVCP (l (q (a jVAh jVK))) (l jVj4) jVCR (l (q jVIs)) jVC4 (l (q (a (a jVU jVAy) jVj))) (l (q (a (a jVR jVAx) (v 0)))) (l (q (a (a jVe (v 6)) jVAL))) (l (q (a (a jVn (v 5)) jV7))) (l (q (a (a (a (a (a jVR jVJ) (v 5)) (v 2)) jVB) (v 1)))) (l (q (a jVf jVx))) (l (q (a jVp jVW))) (l (q (a jVGl jVBA))) (l (o jVCX (q jVdF))) jVEc jVBv (l (q (a (v 3) jVK))) (l (q (a jVf jVBB))) (l (q (a (a (a (a (a (v 4) jVR) jVAD) jVP) (v 5)) jV7))) (l (q (a (a (a (a (a jVY jVU) jVAH) (v 3)) jVE) jV8))) (l jVPb) jVdJ (l (q (a jVX jVj))) (l (q (a jVm (v 0)))) (l (q (a jVY jVOa))) (l (q (a (a (a (a (a (a (a (m 7 jVK) jVo) (m (-7) jVv)) (v 5)) jVWJ) jVR) jV6) (v 2)))) (l (q (a (a (a (a (a (a (m 5 jVK) jVD8) jVEA) jVAx) jVGM) (m 11 (v 9))) (v 2)))) (l (q (a (a (a (a jVvA (v 6)) jVR) jVIO) (v 2)))) (l (q (a (a (a jVvA jVJA) jVJB) (v 2)))) (l (q (a (a (a (a (a (a (a jVWK jVD8) jVdK) jVE) (m 10 (v 6))) (m (-5) jVU)) jVR7) jV7))) (l (q (a (a (a (a (a (m 9 jVK) (m (-12) jVv)) (m (-10) (v 5))) (m (-12) (v 6))) (m 8 jVU)) (m 24 (v 9))))) (l (q (a (a (a (a (a (a (a (a jV2 jVKz) jVAX) (m 6 jVv)) (v 5)) jVGs) jVIo) jVNf) jV8))) (l (o (q (a jVE jV6)) (q (a jVEJ jVAF)))) (l jVj5) jVND jVEs jVHj (l (o (q (a jVFc jV6)) (q (a (v 5) jVAF)))) jVIL jVMC (l jVvB) (l jVdG) (l jVsA) (l jVcv) (l (o (q (a (k 5) jVQ)) (q (a jVBm (v 6))))))
  (d 16 (d 40 (jU 9673231 0x8980404ca39f94507d79509e4bc95e22f1a9eb50ef789) (d 13 (d 17 (s 4 13 17 0x8a001805089067a44f9f6053e87a1ec01e8af2179514976013fd791) (d 6 (d 59 (jU 7475857 0xa0bd3561fe27c7b07f67c9f0c509faf272da7ca43) (uOO 0x9e0bc19f9b78bf92e6fc5f84042f16f4dedd4955f844ff471)) (s 4 17 17 0x1890001a0240001e026c0806a1508081a84a10721612840c7d6624d00bc985e51420842c1))) (jU 9673233 0x1ce8020a98423cccb26c5d8858e20cf083ddb5d856c6da7cf1))) (d 59 (d 13 (d 40 (jU 7477776 0x2817932b3f4639f2c9e5e4ff955f8c07afbf9) (d 6 (d 17 (jU 9673234 0x2e17c4792f37e8f3fc6bcbf19fc3f27ff0a29fc5a1b41699af96b9) (d 60 (uCD 0x888174aa3f89e9bf6793c20ac7ae9c9d3c289bc4f9) (d 61 (jU 8458901 0x1ae0ec059774ee09d3397438f8fa4f24e002d709635e1c9c10364b279) (d 62 (d 4 (uab 0x2bd5923a3176dff37baff1fe00014cabe6b7e69fe0101b995a19) (uSF 0x16ce4165c59785c8ae004312ebc451)) (d 63 (d 4 (uQB 0x9cfc115226102a8555f29b08147daacd13) (uFy 0x336c1e640430417ee2102685d1af6fc4d4d9)) (d 64 (d 4 (uGC 0xbdc56259e523fcddd7f1fc002e4a6296be3b3f8106f9a99) (uMA 0x2e9498148bc52220942515caaf12a59)) (d 65 (uCG 0x7efa3062c9b8ff11e9a6f5fc8f0812377d7af311e122366e9d9) (d 66 (uJp 0x1782f3e66168e7e11e4c9bcbf88f04049e5e9e6e4c23c111317cb1) (d 67 (d 68 (uBo 0x38304228108f0915c04c914089be087162c8e4413cd0dd) (uBm 0x10cb405d3105d20924095e0a52b2f04c7a3)) (d 69 (d 9 (uL 0x3cc9) (d 70 (uGV 0x20102c2229088621705084302a006038e272311c5400d06d8e61) (uSb 0x4e192e4a922b81330a12728e2c4980c04efd5))) (d 70 (d 71 (uP 0x4166bd13e) (d 4 (jU 6427154 0x31eae42211e668378cbf638ddba5454fb26f9a93) (uCi 0x1cf38470b492bc5a735305a3e4175cd1d))) (uB0 0x1f5f97eb976e4f5a7ebf278005cb79bcecb13c081be4d9)))))))))))) (d 9 (d 4 (jU 11637142 0x1f0ead983de9a7de23ec8dbec511c4f3111ee04617dc7b7fcb2223088e4f344ec1174bed) (jU 8589841 0x1387a8209cca6f8f5b8c1838d7c4356e1bf038431c5355)) (d 4 (s 4 13 15 0x30427e27700508eaef0aa662b831c978659d5e00580ae4bc1) (jU 7475729 0x15c517829f7facfc607eb988c378fc4fe3d31319c5))))) (jU 9673233 0x1689da0ac3680f0465c124ac94e0b153808c3925c05327c51)) (d 6 (d 40 (s 4 9 14 0x140600990dd18420b89c530aa9b48951) (d 13 (d 17 (s 4 14 18 0x228003005084831ea1d844f847a176007a25e58102760086121808664f92181) (d 61 (uHv 0x2fbbf0be09cf1f9f3f4be795e2f80025f382f93fa7f997c081be4d9) (d 9 (uA 0xb24049) (d 65 (uJW 0xf7e71ad76c9e6faf9380116b73735f9c1090a2e79) (d 63 (uQI 0x1f79f1bbc1f7b2fde595f2f0004fa7c7f3f9f7d78105c77d9) (uQI 0xfbf8ebae9ce5a7f4f0004fa7c4f279f4d96278105c77d9)))))) (s 3 16 18 0x42d09510078834422f2322f415792003157a1e5122f500dc22f5157a22f10d7c1e541001))) (d 40 (s 4 14 16 0xb2400703b846802a0c3a7a9811a454c43a20e8953254ccf0d54d1531) (d 9 (d 4 (uCT 0x112300aa8f25faf883828a49b761a840051) (jU 8589841 0xf50413994df1eb7183071af886adc139d1f038431c5355)) (d 4 (jU 7344661 0x58f2aa15a14f84d7ad587c5642a12204d15dca856560b044ad) (uF1 0x22770e5d95faf883866654119b761a85255)))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r36,r37⟩,⟨r38,r39⟩⟩,⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩,⟨⟨⟨r45,r46⟩,⟨r47,r48⟩⟩,⟨⟨r49,r50⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩⟩,⟨⟨⟨⟨r54,r55⟩,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,⟨r61,r62⟩⟩⟩⟩,⟨⟨⟨r63,r64⟩,⟨r65,r66⟩⟩,⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCi9 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26:ℤ}
 (r0:bZBg x14 x6)
 (r1:bZAz x14 x6)
 (r2:bZIh x15 x14 x24)
 (r3:bZAg x15 x14 x24)
 (r4:bZCW x16 x6 x24 x14)
 (r5:0≤x17)
 (r6:bZGJ x17 x24 x6 x4)
 (r7:bZx x17 x24 x6 x4)
 (r8:bZBg x17 x8)
 (r9:bZJ0 x18 x14)
 (r10:bZGG x18 x14 x4 x11)
 (r11:bZBt x18 x14 x4 x11)
 (r12:bZBf x19 x18)
 (r13:bZCX x19 x4 x18)
 (r14:bZAV x20 x26 x2 x10 x3)
 (r15:bZDj x4 x7)
 (r16:bZAf x4 x7)
 (r17:0≤x4)
 (r18:0≤x11)
 (r19:bZE2 x4 x11 x21 x25)
 (r20:bZCB x4 x11 x21 x25)
 (r21:bZAy x24 x21 x9)
 (r22:bZBM x24 x21 x9)
 (r23:0≤x14)
 (r24:bZE8 x6 x12)
 (r25:bZAt x13 x15)
 (r26:0≤x25)
 (r27:bZDk x25)
 (r28:0≤x26)
 (r29:bZCa x21 x5 x0)
 (r30:bZEv x21 x5 x0)
 (r31:bZBM x1 x5 x10)
 (r32:bZBM x16 x4 x2)
 (r33:bZCr x21 x9 x4 x2 x8 x1)
 (r34:bZAt x22 x19)
 (r35:bZHR x22 x3)
 (r36:bZBI x23 x20)
 (r37:0≤x9)
 (r38:0≤x23)
 (r39:0≤x3+x12)
 (r40:0≤x22+4*x2)
 (r41:bZBf x9 x10)
 (r42:bZAt x9 x10)
 (r43:bZBf x25 x0)
 (r44:bZAt x25 x0)
 (r45:0≤1+7*x12+(-1)*x13+(-7)*x23+x4+3*x5+(-1)*x21+2*x7+x2)
 (r46:0≤4+5*x12+(-3)*x13+(-4)*x4+2*x5+(-3)*x21+11*x7+x2)
 (r47:0≤4+4*x12+(-2)*x13+(-1)*x23+(-3)*x4+x5+(-1)*x21+8*x7+x2)
 (r48:0≤1+4*x12+(-2)*x13+(-1)*x23+(-3)*x4+(-3)*x5+10*x7+x2)
 (r49:0≤7+17*x12+(-3)*x13+(-16)*x23+(-1)*x4+10*x5+(-5)*x21+12*x7+2*x2)
 (r50:0≤-5+(-8)*x12+2*x13+6*x23+x4+(-4)*x5+3*x21+(-8)*x7+(-2)*x2)
 : False := by
 exact Gap74.uci (jYK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26)
  (efz (l (q (a jVL8 jVAy))) (l (q (a jVq jVAx))) (l (q (a (a jVM jVAi) jVf))) (l (o jVED (q (a (a jVo jVAg) jVp)))) (l (o (q (a jVc jVQ)) (q (a (a jVc jVp) jVK)))) jVB2 (l (q (a (a (a jVT jVp) (v 6)) (v 4)))) (l (o jVCk (q (a (a (a jVg jVf) jVQ) jVY)))) (l (q (a jVIM jVAJ))) (l (q (a jVGr jVFk))) (l (q (a (a (a jVZ jVAi) jVY) jVG))) (l (o (q (a jVHo jVEC)) (q (a (a (a jVn jVAg) (v 4)) jVJ)))) jVaF (l (o (q (a jVi (v 4))) jVaG)) (l (o jVvC (q (a (a jVl jVD) jVP)))) (l (q (a (v 4) jVAh))) (l jVj6) (l jVOL) jVEc (l (q (a (a (a (v 4) jVG) jVA6) jV9))) (l (q (a (a (a jVY jVJ) jVBX) jVv))) (l (q (a (a jVf jVx) jVAF))) (l (q (a (a jVp jVW) jV6))) jVCJ (l jVj7) (l (q (a jVk jVM))) jVBv jVK1 jVCT (l (q (a (a jVW jVAv) jVj))) (l (q (a (a jVx jVA8) (v 0)))) (l jVvD) (l (q (a (a jVr (v 4)) jV7))) (l (q (a (a (a (a (a jVx jVC) (v 4)) (v 2)) (v 8)) (v 1)))) (l jVQ0) (l (q (a jVFG jVBA))) (l (o jVCj jVh9)) jVDD jVBy (l (q (a (v 3) jVI))) (l (q (a jVO jVBB))) (l (q (a (v 9) jVD))) (l jVj8) jVZ3 jVL3 (l (q (a (a (a (a (a (a (a (a (k 1) (m 7 jVI)) jVk) (m (-7) jVU)) (v 4)) jVFw) jVx) jVAk) (v 2)))) (l (q (a (a (a (a (a (a (a (k 4) (m 5 jVI)) jVFE) jVBq) jVA8) jVIw) (m 11 (v 7))) (v 2)))) (l (q (a (a (a (a (a (a (a (a (k 4) jVDu) jVAf) jVR) jVHe) (v 5)) jVx) (m 8 (v 7))) (v 2)))) (l (q (a (a (a (a (a (a (a (k 1) jVDu) jVAf) jVR) jVHe) jVEm) jVWL) (v 2)))) (l (q (a (a (a (a (a (a (a (a (k 7) (m 17 jVI)) jVFE) (m (-16) jVU)) jVY) (m 10 (v 5))) jVL2) (m 12 (v 7))) jV7))) (l (q (a (a (a (a (a (a (a (a jVBU jVGf) jVAT) (m 6 jVU)) (v 4)) jVEA) jVGG) (m (-8) (v 7))) jV8))))
  (d 13 (d 36 (uHR 0x24040648908e022389449c0e51898456e1) (d 11 (d 14 (jU 6296080 0x411d0c158240fcd40f81cc82a4a63cc42fa5) (uEH 0x269f6732f513b7978087e7673c717937)) (jU 7475601 0x5087629278112dc95e07f1d0b6ff46895f3efe9))) (d 4 (d 11 (d 36 (uFV 0x2a213a2b43dfb0f2b159986d7327c64ecd) (d 14 (s 3 8 19 0x4810348a2381212189808a7609308021262281) (uA3 0x4660ba70c7f375f8fc0047b0e873a4b8fc086c7d9))) (jU 10719634 0x11fc2a610b6f8aa515d657b2619457149b1a7c17b27812c9c3442d)) (d 36 (jU 7508496 0x1d438d918c9995d5c78fa999a66aaa8f033aaa9) (d 7 (d 3 (jU 7506450 0xb520941cc00ebe7a8f73a5cd78b66562c5e860c3c3) (jU 4231570 0x704409ff3a74820f534fe27c9d)) (d 3 (s 3 10 21 0x3d0561610ca7950d83281602827a9e4484e9152f8501496012561) (s 3 8 19 0xa0384469874028406a69184a25162022281959))))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩⟩⟩,⟨⟨⟨⟨r25,⟨r26,r27⟩⟩,⟨r28,⟨r29,r30⟩⟩⟩,⟨⟨r31,⟨r32,r33⟩⟩,⟨⟨r34,r35⟩,⟨r36,r37⟩⟩⟩⟩,⟨⟨⟨r38,⟨r39,r40⟩⟩,⟨r41,⟨r42,r43⟩⟩⟩,⟨⟨r44,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,r50⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCjA {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ}
 (r0:bZAz x16 x8)
 (r1:0≤x17)
 (r2:bZAg x17 x16 x25)
 (r3:bZx x18 x25 x8 x6)
 (r4:bZBg x18 x10)
 (r5:bZH7 x19 x16)
 (r6:bZBa x19 x16 x6 x13)
 (r7:bZDH x20 x6 x19)
 (r8:bZBz x21 x23 x28 x0 x3)
 (r9:bZDj x6 x9)
 (r10:bZAf x6 x9)
 (r11:0≤x6)
 (r12:0≤1+x13)
 (r13:bZE2 x6 x13 x22 x26)
 (r14:bZCB x6 x13 x22 x26)
 (r15:bZAy x25 x22 x11)
 (r16:bZBM x25 x22 x11)
 (r17:0≤x16)
 (r18:bZAz x16 x25)
 (r19:bZIQ x8 x14)
 (r20:bZIx x15 x17)
 (r21:0≤x26)
 (r22:bZDk x26)
 (r23:0≤x28)
 (r24:bZCa x22 x7 x0)
 (r25:bZEv x22 x7 x0)
 (r26:bZBM x1 x7 x12)
 (r27:bZCr x22 x11 x6 x2 x10 x1)
 (r28:bZAt x23 x20)
 (r29:bZHR x23 x3)
 (r30:bZEY x24 x21)
 (r31:0≤x11)
 (r32:0≤3+x3+x14)
 (r33:0≤x23+4*x2)
 (r34:bZES x4 x14 x6 x2)
 (r35:bZDu x4 x14 x6 x2)
 (r36:bZCR x5 x22 x11 x15 x6 x2)
 (r37:bZBb x5 x22 x11 x15 x6 x2)
 (r38:bZA2 x4 x5)
 (r39:bZBf x11 x12)
 (r40:bZBf x26 x0)
 (r41:bZAt x26 x0)
 (r42:bZAt x27 x28)
 (r43:0≤24+5*x14+(-3)*x15+(-4)*x6+2*x7+(-3)*x22+11*x9+x2)
 (r44:0≤17+4*x14+(-2)*x15+(-1)*x24+(-3)*x6+(-3)*x7+10*x9+x2)
 (r45:0≤50+15*x14+(-3)*x15+(-13)*x24+2*x6+13*x7+(-7)*x22+6*x9+13*x27+3*x2)
 (r46:0≤59+17*x14+(-3)*x15+(-16)*x24+(-1)*x6+10*x7+(-5)*x22+12*x9+2*x2)
 (r47:0≤-31+(-8)*x14+2*x15+6*x24+x6+(-4)*x7+3*x22+(-8)*x9+(-2)*x2)
 (r48:bZBC x6 x9)
 : False := by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28)
  (efx jVQw jVB2 jVj9 (l (o jVCh (q jVvE))) (l jVkA) (l (q (a jVOr jVCs))) (l (o (q (a jVOs jVCM)) (q (a (a (a jVOt jVAj) (v 6)) jVk)))) (l (o (q (a jVaH (v 6))) jVQj)) (l jVvF) (l (q (a (v 6) jVAF))) (l jVkB) jVE3 (l (q jVJL)) (l (q jVvG)) (l jVvH) (l jVvI) (l jVkC) jVCP (l (q (a jVr jVCG))) (l jViD) (l jVrW) jVCT jVL6 jVC4 (l jVvJ) (l jVvK) (l jVkD) (l jVvL) jVOp (l (q (a jVEy jVBA))) (l jVvM) jVEc (l (q (a jVJC jVK))) (l (q (a jVU jVBB))) (l jVkE) (l (q (a jViF jVBi))) (l (q (a jVvN jVBB))) (l (q (a (a (a (a (a jVAv jVO) jVAH) jVo) jVAy) jVBi))) jVK2 (l jVPb) jVZ8 jVTo jVTJ (l (q (a (a (a (a (a (a (a jVEW (m 5 jVK)) jVD8) jVGs) jVAk) jVHg) (m 11 (v 9))) (v 2)))) (l (q (a (a (a (a (a (a (a (k 17) jVEC) jVAe) jVp) jVJA) jVCF) jVJB) (v 2)))) (l (q (a (a (a (a (a (a (a (a (a (k 50) (m 15 jVK)) jVD8) (m (-13) jVf)) jVAx) (m 13 (v 7))) (m (-7) jVO)) jVDt) (m 13 jVX)) jVC6))) (l (q (a (a (a (a (a (a (a (a (k 59) jVWK) jVD8) (m (-16) jVf)) jVQ) jVWL) jVdL) jVR7) jV7))) (l (q (a (a (a (a (a (a (a (a jVJ7 jVKz) jVAX) (m 6 jVf)) (v 6)) jVI8) jVHh) jVNf) jV8))) (l jVvO))
  (d 30 (d 7 (jU 7475599 0x2f0d5af6d94facbd7a7f5fee6a2a66dfc) (d 6 (s 3 9 16 0x2c04420222f06a021a2d169a275358603ad0) (s 3 11 17 0x5a83e22c0b114e2b4904ad14a0b4ad478068326560aeab0))) (d 7 (d 3 (d 8 JB (d 38 JD (jU 12880404 0xc7f917e3df86a73b37c66f1e6c5301fb0d9e14058866f19bccf7cd36678b1173666c7))) (d 2 (d 8 JB (d 38 JD (jU 9671185 0x2eb399363b935bdb63e6716f2c818062b24e5a3d8ac8184e5a))) (d 8 (jU 9570712 0x10f0c722d9c3f70531e08790f316de316c799db721dc993ce666148710e43da43e) (jU 9570712 0x21e18e463387ee0a619821e43cc5b518c799db721dc993ce666148710e43da43e)))) (d 3 (d 6 (d 2 (d 38 (d 8 JE JF) (d 8 (uQd 0xa93a522a3d9cc96172120c8ca9a309a75020202160603198) (jU 7508499 0xa93a522a4859cc960f9922c8c932032b5020f606032))) (uF1 0x3844d99ef4c4d690c190280105b5e083164)) JG) (d 6 (d 2 (d 8 (d 38 JE (s 3 14 22 0xc120b600e010b01682d81916548129114802d84b62916a4592fc2d8720a8b602d80b632fc6d80)) (d 38 JF (jU 7508496 0x304d9a89a4d57db8fdf17cd9385935ea3e2d97ea))) (d 38 (d 8 (jU 6326681 0xb83cc6bd38f1c2e2e7079c2e72e2dc7979c918b0b1737e) (uJ8 0x602421c0130941126061122060ab3340c113303061c0)) (uIf 0x7ca4e97e12119f0fb55074667e1fc375f8e0eaec))) JG))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨r21,⟨r22,r23⟩⟩⟩⟩⟩,⟨⟨⟨⟨r24,⟨r25,r26⟩⟩,⟨r27,⟨r28,r29⟩⟩⟩,⟨⟨r30,⟨r31,r32⟩⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩,⟨⟨⟨r36,⟨r37,r38⟩⟩,⟨r39,⟨r40,r41⟩⟩⟩,⟨⟨r42,⟨r43,r44⟩⟩,⟨⟨r45,r46⟩,⟨r47,r48⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def uAHA : RArray Formula := (efA2 (l (q (a (a (v 7) jVl) jVAF))) (l (q (a (a jVD5 jVS) jV6))) jVPA jVI1 jVBy (l (q (a (a jVU jVA7) jV3))) (l (o jVCj (q (a (a jVR jVBO) jV5)))) (l (q jVdM)) (l (q (a (a jVp jV3) jVl))) (l (o (q jVc4) (q (a (a jVf jV5) jVS)))) jVBv (l (q (a (a (a jVv jV5) jVB) (v 7)))) (l (o jVCX (q (a (a (a jV9 jV3) jVD) jVF)))) jVQZ jVZM (l (q (a jVMK jVE1))) (l (q (a (a (a jVNB jVA7) jVF) jVT))) (l (o (q (a jVMD jVE2)) (q (a (a (a jVO4 jVBO) (v 7)) jVg)))) (l (q (a jVLu jVF))) jVNg (l (o (q (a jVM1 (v 7))) jVR8)) (l (q (a (a jVu jVAO) (v 2)))) (l (q (a (a jVu jVc) (v 3)))) (l (o (q (a (a jVz jVAW) jVH)) (q (a (a jVz jVr) jVP)))) (l (o jVKl jVDB)) (l (o jVDb jVKm)) (l (q (a (v 5) jVDm))) (l (q (a (v 4) jVEq))) (l (q (a (v 7) jVAf))) (l (q (a jVD5 jVAT))) (l (o jVDa (o (q (a (v 7) jVl)) (q (a (a jVF jVS) jV6))))) jVLh jVNX (l (q (a (a (a (v 7) jVT) jVCI) jV4))) (l (q (a (a (a jVF jVg) jVBu) jV0))) (l (q (a jVOY jVAe))) (l (q (a jVOZ jVAX))) jVB1 (l (q (a jVl jVDg))) (l (q (a jVIl jVZ))) (l (q (a jVOt jVU))) jVCZ jVOf jVD7 (l jVqL) (l (q (a (a jVw jVAE) (v 0)))) (l (q (a (a jVe (v 8)) jVAj))) (l (o (q (a (a jV3 jVl) jVD)) (q (a (a (a jVJT jVl) jVF) jV8)))) (l (q (a (a jVHY (v 7)) jV7))) (l (q (a (a (a (a (a jVw jVo) (v 7)) (v 2)) jVK) (v 1)))) (l (q jVV3)) jVdN (l (o jVDA (q jVWM))) jVCY (l (q (a jV4 jVW))) (l (q (a (v 0) jVb))) jVCl (l (o jVDa (q (a jVIr jVZ)))) (l (q (a jVJC jVZ))) (l (q (a jVa jVBB))) (l (o (q jVF) (o (q jVQ9) (o (q jVWN) (o (q jVGr) jVPG))))) (l (q (a (a (a jVA8 jVn) jVAk) jVBB))) (l (q (a (a (a jVAv jVZ) jVAh) jVBi))) (l (q (a (a (a (a (a jVAx jVw) jVAe) jVh) jVAk) jVBB))) (l (q (a (a (a (a (a jVAy jVd) jVAX) jVi) jVAh) jVBi))) (l (q (a (a (a (a jVZG jVAe) jVP) (v 7)) jV7))) (l (q (a (a (a (a (a jVY jVd) jVAX) (v 3)) jVF) jV8))) jVEr jVDI jVDl (l (o jVDb jVFD)) (l (q (a jVM jVr))) (l (q (a jVo jVc))) jVZH jVTP (l (o jVDA (q (a (a jVi jVCL) jVw)))) jVTQ (l jVhr) (l (q (a jVE jVDT))) (l (q (a jVY jVDu))) (l (q (a (a (a (a (a (a (a (a jVDv jVUh) jVi) (m (-7) jVt)) (v 7)) jVR5) jVw) jVAT) (v 2)))) (l (q (a (a (a (a (a (a (a jVC3 (m 5 jVZ)) jVK0) jVI8) jVAE) jVLO) (m 11 jVL)) (v 2)))) (l (q (a (a (a (a (a jVvP jVCF) (v 8)) jVw) jVEk) (v 2)))) (l (q (a (a (a (a jVvP jVCF) jVHH) jVPc) (v 2)))) (l (q (a (a (a (a (a (a (a (a (a (k 26) (m 15 jVZ)) jVK0) (m (-13) jVt)) jVAk) (m 13 (v 8))) (m (-7) jVd)) jVWO) (m 13 jVAC)) jVC6))) (l (q (a (a (a (a (a (a (a (a (k 43) (m 17 jVZ)) jVK0) (m (-16) jVt)) jVF) (m 10 (v 8))) (m (-5) jVd)) (m 12 jVL)) jV7))) (l (q (a (a (a (a (a (a (a (a jVD2 jVIB) jVAt) (m 6 jVt)) (v 7)) jVIj) jVMW) jVIm) jV8))) (l (o (q (a (a (a (a (a (a (a (a (a jVDK jVAR) jVEv) jVAt) jVPd) (v 8)) jVd) (m (-9) jVL)) jVH) jVt)) (q (a (a (a (a (a (a (a (a (a (k 9) jVAC) jVEH) jVAs) jVCF) jVA) jVw) (m 9 jVL)) (v 2)) jV1)))) (l (o (q (a (a jVFB jVl) jVC)) (q (a (a jVF jVS) (v 9))))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVBm jVBu) jVHH) jVA8) jVJU) jVPd) jVC6) jVAR) jVh) jVFE) jVt)) (q (a (a (a (a (a (a (a (a (a (a (k 5) jVCI) jVR5) jVAv) jVHT) jVCF) jVDp) jVAC) jVi) jVFX) jV1)))) (l (o (q (a (a (a (a jVWP jVAE) jVZ) (v 7)) jV1)) (q (a (a (a (a jVR9 jVAJ) jVn) jVF) jVt)))) (l (o (q (a jVGr jVH)) (q (a (a jVAc jVn) (v 2))))) (l (o (q (a (a (a (a jVbc (v 5)) jVn) (v 7)) jV7)) (q (a (a (a (a jVbd jVE) jVZ) jVF) jV8)))) (l (o (q (a (a (a (a (a (a (a (a jVBU (v 7)) jVFE) jVd) jVM) jVAq) jVh) (v 5)) jVKT)) (q (a (a (a (a (a (a (a (a (k 4) jVF) jVFX) jVw) jVo) jVA0) jVi) jVE) jVG8)))) (l jVQh) (l (o (q (a (a (a jVd jVAJ) jVF) jVAT)) (q (a (a (a jVNN jVAE) (v 7)) jVAf)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (k 3) jVF) jVAT) jVP) jVM) (v 5)) jVA0) jVH) jVQ) jVi) jVCe) (v 8)) jVl)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVBE (v 7)) jVAf) (v 3)) jVo) jVE) jVAq) (v 2)) (v 6)) jVh) jVCL) jVA) jVS)))) (l (o (q (a (a (a jVG jVd) jVh) jVCe)) (q (a (a (a jVDn jVw) jVi) jVCL)))) jVES (l (o (q (a (a (a (a (a (a (a (a (a (a jVH1 jV5) jVE) jVAh) jVL) jVd) jVAX) jVZ) jVDp) jVt) jVA)) (q (a (a (a (a (a (a (a (a (a (a jVU jV3) (v 5)) jVAk) jVk) jVw) jVAe) jVn) jVC6) jV1) (v 8))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVR jVA7) jV5) jVK) jVY) jVWQ) jVAX) jVOa) jVAn) (v 7)) jV8) jVCo) jVE) jVHT) jVh) (m (-6) jVt)) jVAf)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a jVGA jVBO) jV3) jVq) (v 4)) jVWR) jVAe) jVIj) jVAj) jVF) jV7) jVCi) (v 5)) jVJU) jVi) (m 6 jVt)) jVAT)))) (l (o (q (a (a (a (a (a (a (a jV3 jVCI) jVDj) (v 7)) jV7) jVP) (v 4)) jVN)) (q (a (a (a (a (a (a (a jVJ0 jVBu) jVDf) jVF) jV8) (v 3)) jVY) jVI)))) (l (o (q (a (a (a (a jVL jVP) (v 5)) jV7) jVAC)) (q (a (a (a (a jVFo (v 3)) jVE) jV8) jVAR)))) (l (o (q (a jVGU jVB)) (q (a jVS jVD)))) jVCf (l (o (q (a (a (a (a (a jVEX jVK) jVG) jVM) jVr) jVH)) (q (a (a (a (a (a jVB jVq) jVJ) jVo) jVc) (v 2))))) (l (o (q (a (a (a (a (a (a (a (a (a jVIr jVAG) jVE) jVAH) jVAe) jVZ) (v 6)) jVh) jVCe) jVL)) (q (a (a (a (a (a (a (a (a (a jVQ7 jVAA) (v 5)) jVAD) jVAX) jVn) jVQ) jVi) jVCL) jVk)))) (l (o (q (a (a (a (a (a (a (a (a jV9 jVF) jVK) jVQ) jVd) jVM) jVH) jV1) jVG)) (q (a (a (a (a (a (a (a (a jVKr (v 7)) jVq) (v 6)) jVw) jVo) (v 2)) jVt) jVJ)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVET jVE) jVDT) (m 5 jVd)) (m (-9) (v 8))) jVbD) jVAh) jVH) jVAt) (m (-9) jVAC)) (m 5 jVt))) (q (a (a (a (a (a (a (a (a (a (a jVEN (v 5)) jVDm) (m (-5) jVd)) (m 9 (v 8))) jVUh) jVAk) (v 2)) jVAs) (m 9 jVAC)) (m (-5) jVt))))) (l (o (q (a (a (a (a (a (a (a (a (a jVEt jV3) jVAe) jVAJ) (v 2)) (v 6)) jVh) jVPe) jVJ) jVl)) (q (a (a (a (a (a (a (a (a (a jVk jV5) jVAX) jVAE) jVH) jVQ) jVi) jVWS) jVG) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (v 5) jVJ) jVk) jVd) (v 8)) jVH) jVQ) jVAX) jVCe)) (q (a (a (a (a (a (a (a (a jVFc jVG) jVL) jVw) jVA) (v 2)) (v 6)) jVAe) jVCL)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 3) jVK) jVM) (v 8)) jVAh) jVDp) jVA0) jVQ) jVi) jVCe) jVAT)) (q (a (a (a (a (a (a (a (a (a (a jVBE jVq) jVo) jVA) jVAk) jVC6) jVAq) (v 6)) jVh) jVCL) jVAf)))) (l (o (q (a (a (a (a (a (a (a (a (a (a jVA7 jVAG) jVK) jVG) jVM) (v 8)) jVr) jVH) jVP) jVZ) jVCe)) (q (a (a (a (a (a (a (a (a (a (a jVdO jVAA) jVq) jVJ) jVo) jVA) jVc) (v 2)) (v 3)) jVn) jVCL)))) (l (o (q (a (a (a (a jVER jVK) jVo) jVP) jV1)) (q (a (a (a (a jVC jVq) jVM) (v 3)) jVt)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVR jV5) jVAh) jVL) jVBu) jVM) jVAJ) jVP) jVE) jVZ) jV8) jVc)) (q (a (a (a (a (a (a (a (a (a (a (a jVGA jV3) jVAk) jVk) jVCI) jVo) jVAE) (v 3)) (v 5)) jVn) jV7) jVr)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 2) jVAv) jVAH) jVA0) jVF) jVH) (v 6)) jVw) jV1) (v 8)) jVAT)) (q (a (a (a (a (a (a (a (a (a (a jVAa jVA8) jVAD) jVAq) (v 7)) (v 2)) jVQ) jVd) jVt) jVA) jVAf)))))
private def bKB:=tree85 d (fun i=>[JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT].getD i JH) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uAC),(uR),(uEh),(uM6),(uF8),(uaW),(uWS),(uVy),(uaV),(uCQ),(uSV),(uLZ),(uDN),(uOO),(uOW),(uGo),(uPz),(uEt),(uDn),(uFB),(uUC),(uCo),(uBp),(uAj),(uC3),(uJr),(uEl),(s 4 13 21),(s 4 14 22),(s 4 16 27),(uQC),(uQ0),(uDp),(uJH),(uDA),(s 5 17 16),(uIk),(uBX),(uRE),(uLl),(uFv),(uai),(uAn),(uFT),(uBw),(uAZ),(uLg),(uBv),(uHM),(s 4 10 24),(uJF),(uZm),(uJz),(uEi),(uHt),(uUL),(uSg),(uOf),(uVA),(uFk),(uSd),(uMy),(uHe),(uFr),(uaH),(uGy),(s 4 13 24),(uMX),(uW),(uKz),(s 4 13 19),(uWo)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 4 7
private theorem uCoD {c:Context} (h:known c (follow uAHA.get 87 false)) : False :=
 Gap74.udp (d 24 (d 25 JH (d 70 JI (d 69 (bKB 0x12cf0d0f050f044a68265a2bc96cc257d726b98555f0ac38eb5cc4202095f26180fef05c88d21035b1d3bfa6958ff524654864bd1b4fc98310d480580397222746c7e4de3849fa06011a3a2f24a8f2d3e6da392f4444df66190ee6970870c345e276be725f35557020217a9dc68fa8f8f938129839494986c03bc3c268045438efd1951fb047060fe16c6a7e1828cd4805203a6963e4dcc11f8054468d1732a3779ad192ea5384e379b0c5c50e4459f4789af92f38030e991f986ac99b530e300c160bc4abc0f8f736861c30eb02c11e218cebc32bc1f4f63e8d46aa70909948c6d1b8c7a1f2789898e160bfabc1f4f27c1a8554e12132919b4dc67a1f278989dc1e160ae445b413ca727b2027953807bf03808923a58a2780155f2a3b0b58827827a11be610134322300e4fb8d9fd37c5f4fe71f602e95c651f17c000ba3ddcdc7a3c2f85f8208e103252c2080e4e871bfceeaf3f81c7c3051ad23ebc00001747bb9b8f47978bd00a610625281f00e50444b413cb725b312de7809ab62aa78ac7196ad89422fa610234261980e6352c9f28b827167ea181a6b34773aab386f9f856b32775a5ade6f61b89f242de3a8649e48d069a3563aa8dde6b466cb54e0c435221700e18e4bc78811fdac7ea164d2707e8581e4730bec1bc05f8f39c1608ff1091fecd1f982e4c9391fa4b21f239c2fd83bc82fe3ce68861907fdd7b49ca4e49c28a9911948c2d5e16c111776e163d1e82681806e45a8b28e4a38a3838ecda0913225eae97b895e096978da3e2c12535221c80e79082ac8ea4808fc16cac7f694343f8eed5f460c435201680ed05cbe834cddf08b0ce88f8095e2fc6e1b7c871f8ebe0c325221780eae804dcf46176d8fc8293facecc90ed61c6fa9fc61485fc108123080e288e1018ec4086b0acfecac61184e444010d8a80a094c4e153d0810711d994c86772896e261583f0ce4b825c5a2e1f34c87e0d92fd15c54665e0a3361c1380ef0f0f0f0a009894a1c52af28e6ee86822bb3fe0a3351c1280e2e15cb09ae3ed0790f80c9dd2b95560a3261a1280e6940d0b310f4d029cfcff83f94f4112627c44ed37f11c89444c78490d4807003b41631079340a777fa1fc566089844b6b79089a7841114705e03d95a5b1300dcc2c68e5ec4d47e0902f00828044aa80c8d4e4f20a01f10aa410122862e06cab65739290eeacae0aeae0e0361c1680fe21502741660bc06e7064eaa41904632269006c97c898e148361c1a80e4d) (bKB 0xd12c5d0c50e444730e39fae6ae10eb6373682d262faa1c4020a9a1ce7dcc06fa2fc43a815c4cfe201af71743111b089363d393476347662c4f030311512c13c8db540c2f43436808ce0a034361f00e6f7cafe7e4010664e7e2e5e0606ae1e5f1176948708e3c8c8d1e1a19efd9b8ea73f11f3cc7b0006b31fbee7c774207a1661498ffde67e2f3c1194e1ba6a41a378dc60c89cf04eced5bac591e1897ea915b85110c23eadc6c9ae90e4fec863e86b2826b8d069500b757d3202be1aeb45a478845b8bbe10c8a3c1f7d5df1aa4bce8edc9bfbed0df45e78bce2f02f1977d7e3da67c2f3abc2bc47896578badc20529cb0512c514e6f57a7d8f289752778f28961277368893ec73ec0fb02e8892d110cebe3ec7bec29872c94a0bc038614395c5d1117f5d61069faeb5705ba1a84566572d14b7160b2a843ae7dcd9a91e1a22fe16eac57103f890538c2f0f127abc9e9d2fac001946719bcdae599d081e8598524ff8532be795d54b0002490d965a5841e32084784a4bfab46516388f3c63b28c6c85edc77c053042479f0dc67d172c08a6ca8187f4cb04ce0c794adf304e43ab3742389acde54b9378689cd403488c66af19b42217db719813e3d0c12535261f00e4968478aad032a5e5031b179d40ed22ebc8b7148afc9722c09f68041a11e2c145342a2280e53500cb2a5464a8319360468957897057fd712351f0c1608e3baf69394cc8b895461085a71fc2ddf76e16241d7e104351e1880f2c0178fa4b0de9a88fe0af012df8f8fd8e00d4fe60c435221800f2c0178fa4bc6a23f826e7f012df8f8fd8e00d4fe60c435221800e29)))) (d 25 (d 17 (d 67 (bKB 0x16418e4871c69c8e1c984912d64c0aaff490d1b012c441a01444c1352b33034bbc5344b17605c14612f09212c09c22345400804285432044228840b7ba26995c8b2a13ce6c08fe8709c408499a2d93d5284ea1447862b3af0f0376cf3cc9f78159470fe7fa49791c2787f10105628e7cccd593cc51c3fa82847886afbf8376cf3cc9f78459470fe7fa47f91c2787f10105628e7cc9d593fc51c3fa82847886afdb644a60667fa871525fc33b9816d1e4e17e2814643cfafd5c04623f870abb92acf86a81e08514bd4c190a44344db902fb1d2d46031fd2098d28f0d3ee161da0e516188bc304ffacf81a939b3e058d649a79e9f18300c059e890b3dd60f9d64cbdce4fc9fee3461181e59c2cf1d91e29a9f792b37fef26879fda5f850f1975f28be7df8be1439405046bd7e8cd7a63c997f5f850f50541beb1e25a8e63e567473c3324d0c727832319cea6d89c7f184e360589189e978cec2b11e1ea7ee5898c18bd0a8af9d488f14e689d791a8ec180008adb91f66c915c68102bf544886c9b8ab63fdf3c74e7196e05cde5476f43b60d56b7a882d6f6f318cf3fddde5bd5cc62351874c861cd0a0a003bfaf60e86ae5211d23b03ed20bc471010922e48621a69211d4142ff1a887497a7c51e1c0e232138b824ae52b074386010676da20508f839114906803b2f3dc35e6d1f04b5371a62e4313d9e4dce180009a6ea3f2d371a36535c3663848c94c08c0396e2910c47975b9b082d7864fe3c867c8ebe35cd0d0ba02dd423b5ed29841494a88203c80098d90a9002a018116823c33c007a1e0154730079048e23240cd551432019c19188873ed0e402c5384a666392590203f98227f3139ddc73638300d4886403aff0895c20ec003c02b72213c63a01244190501c80f09e041404301a13e0bda384fc08893cb34175e5f146061394408f1d13b33d1c0e72261191ba9e4ae7237071231c0e284822131adbec8d70b84321af88a8fcbe8da6514168d86349665c5c3b966944ca3f76c9c3f71f83f01b23625c8b97eebd7eebf17e4789a8b88f927f465954ea104260138d53278a796fda6098080229d92d4c8b792ca0b7c78518d4a09003b92f0f8b8bafc7db9f3e5d87ae3cf1f002caf1bd69f842385687fe170bdf9f771f7c5c8f2678f0f8016af37a1f1f84374785c639fe38064db54e0956d066ae10c2546746cb458e08f6a1df2e08c1300c4787683ba24d80a81669f762c17745143700f11eec3b87039581b1623ddd394e0e5352a1f00f96298cd09c2249713467a3713454540e34ee2297e0e435201800e3170517d1181b0cace1ed3c7b2db20d49a823e6050284d268f6a227337342a159209ce0c034322080eee0610f8020eaab1bb4b0396eeab12c2a687f2c5505014cddaa4fbb6aa288a478380d4b08403fc2828aa09db2a323628760ac492262abf828d14805203ba4aba2640b64c225d1c88fe33a38702051d29b67774722451e189fff28d9c040441704d64c0c1c33ec178040f82ee0677006f4f3ec0738178005e005e093ec364ca7ca0f9573ec178045e0cf940f9507ca6361eee4ab10335106a28e90340801008847092405321c463883b686991250494189453012546201890cb989a77b3200263642a400a806045a0bc0cf001e8780551cc01e412388c903355450c80670646221cfc2e320417808161905866093b01818660f49b0131bfb43900b14e129998e5164080fe6089fcc4e7771cd8e0c035221900e5d) (bKB 0x1792c50e4d18c18bd446390c8ea2c42934ec17030544a4732da8c1240e4d7d04b64b5d1b2ab07d59c565e5347cd4611bff945d77a7934cdf7d1a7e3509b8ce1d2059f4dd3221984ce4cebb3d720d2ed35d74ecd66acf36243ee9d79764a8e5042e5d8b9596b4d6c5b79655a37626b2b2fb73af59468ed96cae736126242c2480e3e53bf40973654baa61769a03cb87100538d6ceff32455d3c18bde245c3f96ce86ae4616afec631c40405858d818b93a27a68611d4141fd9afa1ca5e9fbe7f0e68ba7f34ce4f2ea730f32e2b37417334068d9bef34e4e7eb36791c81fbce5c6e6caba581f5cd6162f8c30c0b38629687d5307d659f96cb18461a3be9fbe798ac78263402cebce2e2503032e0e6540c8dfc4a09acc501034e1387f99d8110326243ae3e85b3a1079440eeefa44ce8743844c30323e59ae1164120111e1a39e7650d4046c0530405a4bd3cca0491d17b39702f49831fc0bd64892441231e123352c2200ed17d6d5040c5f15ed1a9889e1e2cb174ab9c1a2093c23174099d3c015915831767d7abb175c700a98a857957a3ab90b0e3df6f302ea54375f301aef9fbc7b4a7a68a98be57cbce3efa29d38400d4907603dbd60a4a16b60763589e4a3adb5b4b6742c5875191eddfb0333e986adf940c4b3934175c63062f4e980158417dee891510099f10ae02cb90184d0b05003bdb085011198a02361a646e6148188acc6478c06af33105adb89c1326314c0da63ca605cb881383b3e05389b30580b027a4f0e254f22df711668b11633106344f0400d0e0ac03e509f8e727f86d27dbfc2e59e4e6fb1e98f8bccf71e582c09f93e33dfcfce7d34cf31f58ac1f389d989ed797cb7c6966e76565e1eb1e7b78bf14140e4e1e364e75eff83f54546606c9e87ad3aa633673c7e903b673c8e54b98d9f22c7e52ebe779022f11714bb6ddbeead7b8a5c7cf725c87f71dd1bb1e2a33e435801954d601435811d01563411044056363114c05664892049900440861e32e868c849f0490829c46864240620d2eff420754e844e7903c7f307438e4c2df439fb0971cb2090086381d1e360c035302000eccb0c345c17264265d800553aec129a20c725622a4f94413c318180d1288ddd090137e8831a68c1202738400d0d0a003898a517700254f2ee04b2a289a25708b468c51498e4d18a298fea412af3051418e8d1c904b3896c7c231b33132c2412231a230b719b1a8098da1848c3f4dc74c0cac063e1d162ca49425242cce8816bd42d9714163898280d0c87403b2a406ab00da42673afc3d2133684ccd2eeb3cda14e0c035221800e3f)) (bKB 0x10d2c5018e5a7408ae75732d3edd1b2806d32dd40ad385cccb22d4b44b16cbc7808b13ba3dac20c8f4a6040218b2c58660c94425113e09eb3008b0f3805cc9e37d413c93c24f817307d1fb45f5ae8dfa06922a116628a60db5451551e1754835f8aeea8ef0ba9546afe12534261f80eaa500424f00c5a080f0602ad6c3591c92022859392404682978099c94e14035222080e50c0211814ac0a09b428230a1858701a19204612208ee0616b6f38e44c23a9c4f25f7948650b94edf9b6f23c325872fbf61746f2c313c46c0844f0e4244828c460b45ed05c50e43b0c73ebb2a4bf966a0a403275c3f0e10aa43b30dfe192bf505826fe1c44f3001d1e416600040760c1114065002810144647a4082010408caec0980d7dce730422311cc45be2743e71c192b20a9d71c43016303c4fdcf09e41174710388011545838e45a3e075154e127352a2400e503b0c73ebb2a759a82942d83f30aa47b30ccae192bf505826bf261a42ee3061580a9ae31080ac9f7384e512a7c40cc4a2879c8a8f81a894e10635261e80ef0637b0c498dd4e5a6daf3dacf3eb3359a75a3950d8a86cf7c03e03e092a7cb86eb90d086b21ab14262900e507702ee7ebb8670b78fd8f81f453f455b0ee625a9b2d93f11692bfe0e1342a1e80e730b39bae619c2bef9bc1e405f90155c399836aeea823f01546afe1b41e21)) JT)) h (by decide +kernel)
private def bKC:=tree85 d (fun i=>[JH,JN,JI,JU,JV,JW,JJ,JX,JY,JK,JZ,Ja,Jb,JM,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,JT].getD i JH) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uMY),(uGX),(uYd),(s 5 7 14),(uPs),(uR),(uAZ),(s 6 11 9),(uW),(uHU),(uPz),(uOO),(uFk),(uU),(uK8),(uXB),(uKw),(uQC),(uC1),(uUl),(uJM),(uMX),(uLm),(uDt),(uEX),(uCB),(s 4 7 21),(uKh),(uMB),(uNx),(uQQ),(uD6),(uKR),(uQZ),(uBc),(uJo),(uDr),(uDL),(s 4 10 21),(uKq),(uXe),(s 4 10 22),(s 4 15 22),(uVJ),(uIb),(s 4 9 26),(uBp),(uFT),(uAU),(uYO),(uB0),(uR5),(s 4 10 18),(uQz),(s 4 12 25),(s 4 12 24),(uM1),(uOf),(uM4),(uLg),(uVh),(uBv),(ubA),(uAt),(uDF),(s 4 14 21),(uGy),(uSt),(uHn),(uIe),(uKA),(uES),(uJp),(uOt),(uJY),(uHm),(uSZ),(uGo),(uKH),(ubD),(uLQ),(uJj),(s 5 12 14),(uAv),(uJ0),(s 4 11 28),(uGD),(uC7),(s 3 8 25),(s 3 11 29),(uD1),(s 4 10 23),(uAf),(uA5),(uSg),(uAx),(uA6),(uWV),(uaH),(s 4 14 23),(uFj),(uOL),(uJr),(uCE),(uDe),(uFD),(uG7),(uME),(uFJ),(s 4 12 20),(uH6),(uDv),(uI5),(uCx),(s 4 13 23),(uLY),(uIk),(uHM),(uNR),(uRf),(uAV),(uEU),(uGu),(uQM),(uBb),(uIo)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 7
private theorem uCoE {c:Context} (h:known c (follow (follow uAHA.get 87 true) 94 false)) : False :=
 Gap74.udp (d 24 (d 25 JH (d 12 JN (d 52 (bKC 0x8c8a864d02ba63b7ebdfac2b11e65403b4e2463f9c67262425ce056c70a39a900e8074d02ba63b7ebdfac1b11e65403b4e2463f9c67262425ce056c70a39a900e8078672b2422846484381228726854123390683f2c4902c431092b352ab0178844516e5294c452f0701b0f0b807b6336900e0c68e50ccc4d47e0906e50443090acfa476f8a3b063f11110ec3810f0546957e320d90f3870391e12435281f00f64708889a88de29a4f0694860a3e0d05e9d370562a0889e16b55e10cb20e45e22cb54b5af88620891e10635221c00f65704181094469197147c8863a3f20c84ef0f0f0f05488d908f693e4560ec4727a3b8c87a706c1f20bb428902054c9aa304817b01382282e056450824f06b4bc00ce418450472d25aa79100801b100d407b813ad6c0b82d20643e25b4549604c7eb047b7c8a915271cb8f9690801b110ec071bd68990b79c9792799d50b71eb492526f21fd21dbb0ac0f319709366176141c4b6ec1268120cfe067d900a005bc70829a900d0071227) (d 23 (bKC 0x1191520313222917d070ea63fa271fd20888fc42e81c1d3e2610435241a00f0c519d60e5704ed5e76ed02c1610447494e23dc7ed56b22df443a844975bdbac010635241e00ed6cae16db19c040a2486425d584800487710e126270905110d336d32b061b6d52442d9329332e5ade400831a910e007221099e636d2f1dd02bc748d08928206057314290bc02b40cadd95cc5054053af8130b39a1512407c60c5497d85890c11623be313bf64723ee2e22ea563523cf4b84bd4b94585494290f86f7296b8186edb0ef89b33927a56fdacc0a3c8f30c4fad9cec7a82857b60cc676bc4161640a1c9a56da8a4a093e107ce5e8a455d0a8442fdc20e025241b80ec5c8c59ea134554b5b209363d3fdc4c1cd19e4c420886c550567a308c67c5020c68544101d89db632f1659d70b5e1e1e1000eb884482b9c4008311680c1911d4a54276c065824f0ee0dc26a216934df3148b0a6d424f236e62e64b919120121921de4c02906a4c4601f1832ecc3e0018150b54a822841006e2c1c01e5ae3388dda3a57897cf363cd02782d89a7ab7d82117cebfd3a82b5e2588a57921e3fd484bac88290aced23e80799ebff98418d0987603bc3c3c0b4c160b08223a4a25b988a5249e1266773bc45122d31f5a48498d88070038b4161640a1c4d2b6d4525048f84271da29109968f2c8380988066038d2c2c412389ca56ec4a552726935962751a749c4a2574ed308312900d8072d67944f13533fa6e1d3f944c32cb31314b47b55832c73231fed40831a130f007b2b8b41418840d0ee883406010250d150f170785780422846484044aaae23b90584f60082a81900ae718030c65b030644787338482888699b6995830db6a320fcb64ca4ccb96bf0831a8f0cc072cf32c61f8c9f4e7ed95c478ccf38cef345729cef15da429ee28ae2dc73cd4544870920a1612807124d) (bKC 0x86d08c28b8223169d1dd8e9763120931936b33d9011dd9538ea5ca65e329d611c11c5ca07e3a9907e3251dda785590e06410e18e88eb31854f9612dcde8a5ee01f3df6f1397a28df22074f072a88b66fd5552f05092940b4077b0578e2fcbeb2e4cf8dea26d428f730ca9eba56a4e4de6f6591c2f51e09c010a45c8a86042c3b02ad981209801104409846e2059104452486a9fbf4fbe9d4ff25d68e781b2c0004b7a12cbabbc72083f2e785e9bf5f1ae55b2c4f5a31ce41094d359136c9be4f450fb05185a97f97939371a4c6dddb2a09d8747247610209aa5523e2364e13ae1122387093b935a9a05044461a0172464020522a306d1fe873061163b640de64d13c927d8686a11115d99bc379571aa70c91712e6325888a0673e50eaf9fb2737e78e044f6a5e23f3e3c479b8246ee448892eca7ccd0e0e9370416fc44f5ac44a20d5f09983346323c6143dae5f129e67ec005bcf0e8bf7785ed1124e2d0b561604c017d6208bc2de630b480101fc4641ca2284acb41c85d111238d11b884e000a60a038390447c0c28a4c2801cf69ea706d1290fdd672c7ad07bc44d9894558002a2cba281719041948294524a4fc433fdce039443e9d1c277996b39e4e20932caf89f1f13a8a4784c7bad33c2271373b4e4c4287303ab8531e26a54784a77a6371440a279bfad16e99fac195a09689cc9734c7cb976ba8f2e411c9af849494a08403b962685c2f5d6e6f7079ed6e13179c784de0049c820b959be2221784873bd76571553245570a880408123311bc2244e04c094df1c525518d4a542c810c2a171890039078573eb7cc9e8d7327a85dd9a69ae422a5291e974baf4a3ea70b8d71cbbfef2ad9604f387e71390424308eb4cb936d0fd0f827a287c86b88cf0eccf6ae47e4be4a3f1e50464f16345608528509959338a3f53c2b31c91a3366989539d8e771ec621aa10247128cee0740ebbf53403b91a78ee4748e9ff51ea8e884a2fdcae2ebc35559ec23a11533153748e20212cad750d2c5f88ea0a0ff4351c352ddf8e9c8ebc714658373c1a954f1b8c19193263fe25eb758b23c3227da9a797f128f99fe404915ce7f843127f78213e88ae64c915c450452c999fad64c1d7c22ba8a28a4789e57e0395c590908f47323cdc89c00a33c46070e844784053af468ec9ec509512cb2658b1b592c40845495456959193896a14478684fb364ccec28f0bcfcb3f2f102131e2c3ab4229c7c5ea144785e4bb549c6b8de7749cf24e92b23e5598518f2a615f0948f8f32a5088db8b8d583aa0104110a8426471c0a11f06222910c00732a5d893b985c81257e74fa2deed85b67c48dc570aeaf8cef95f042f0afcc30aea710c872761212702a5dcc8c463c44111fd02b06647240199cf570b87f125b))))) (d 12 JN (d 25 (d 67 (bKC 0x12d7cd05c4544a3437b1b703389c8f0f2e17a6f3b6f2b2ea9caeb93f0f32a3ebcae50a4ad5ab36e8557a9523864f7b59322420a6869c744a9355420abcf108126a0d884b6808a8280460c31f60441ce1030441e806200286588c0242043ab0c40410a424426b00b10584b001fbbf2a1677509f7f3120e39e3378d77a8768f784dc4c1329e47a3bf3cdd4c531ce13aa7c21ca66253ae7097efdd94f4964b1a55e7b368c2be9eac0500a05bd2de9f5cafef956428851d70ae4756624b9e4d71466300640952083c40846d1c80720720cc4cca414146f03c8472472640040cd422062438e88c650cf04643d0982288606740312580160160d84d82984988b15802584164166b00b1058625b7ee59d0efb149eaae93f3f9e8b8cec30314d12323a78f672e1a8e478919c1c828583f01ccc10efcb24d1d918d1f33c0f4fccb72dc590cc593783d40564e734ff43d4778c406dda089c622a92440c80225a208828241243956b4812824c2d6bda0b888f4c1f587d4a09939f1189183c1969ca37310df1d8d009d33c9f82087f3f9cfa65114d9bde8a23cf87e3e3c3267f01cae388f0f3183221282a25e32502b4a8ca5091c86849e02d82165f097944d94d0904812494848a055c1863c71e49d23f28b8de73624f92e1f1b8c18932ba3a71b2e3758b23c3461c537b17e2874fbd3539e20685512ea950a6f408f8d02f0ed8305fca688ca1470e18309234829cc080c0040286459a5180a530608241aa01d43b5dcf6e9cada233e22cda6b2103e3c44c1303c1992e22ba517a25c325be4c56f0e182d37415744a3576490f221726032228edc1722cc4636c36bed80e5676a229bde0af870534b33d964b72c16534924c22dd2f5b0532c8b23b7378e8e0c414342180f6bab89de7ce4f472b8c6e0e77009c781c47688846e3e1723e10445261c00e43fd6be299e4395d31be26e939cec193f7be1d614142be557cfa257a672f9f3e56294294395e2be358e12614362d00ee43bc55271c8ae93f3f9e7c8e33b0c0c5324f2323a4c5b233970d4723c48ce0e414342280fda0688e1f041a32a4126046710d418d401a92a90980130083220c8904910862f382a92591032283226292be2044e0d1422824881900438a2d1044100ae482489aac02d240941261baaf138c453b42d02488190043b4811040d3920921c4d12c0d5240941261baae45) (d 103 JX (d 91 (d 17 (d 60 (bKC 0xe4d1705c512da1c47878bd37f47f2fa3a25730b18f35440c7f9c20203f28c3f365688efa5f39d21223c3b8be4c5ca7ebd1dd4d5dc9daccc1c9bc9e20203cbd5dcfcce7a8283707670ce274f1fc9fc7d5167333f3905f040c8d58181c9d3edff6263d0d5f900d61f7354de2c37eb62b4cb8bd4f8165dc4e8418ac2ef633d8e5c9cb0d636418628643c01f8601a1611004016441200e94ee406a8c20149cee24b092c828c0a37018a7213ba4a3028f04985dacc0b890c980f2118a909081c0a0909181d080c2985107dc4b683417141f1bc6cbf5cab6482f59f0a3f11c272081a60a36bc84f4507b0d986b03fcde2c37eb2ab0c85ea7d8b2713a1062b09ec6b913961ac6c830c50c870038c39e918d2d3ae7c893681a84522355e91f8fa0728f28ed25487d81615d56a073d8161988effc04c10e0120d11153013d12124181d55981e048fbb9aaf0d0f5785147c58512454fb40a126082451e1200e25) (d 60 (bKC 0x68288a962e3c3cdce25e9a23e6be91233165c9a2c48fa87efca288f53c8f4c631269e5d1c781eedfd5537271e21d2ecfafd7e395cf1bcff147c2c4f1ccef07f998264bc8ecf4f3c6f398a6367867a3e64cf02351f74d7df9321e7fb45f850e9972bfbca17c47abf0be1438a01411fa3b5f5afafc287540a81b5e1af8facc51a1f5f7e4c879fed17e143a65cafef285f173ebf0be1438a01411fa3b5f5afafc287540a81b5e1af8facc51a1cabefcf33d8af95c14fa57e47fb2be3f130b5716bf9716bf957d753e1706beaa1a82a355e157c72aec519fc5e0e430ccc0020596024b0d780ac032f00580569a92c825905e1d70192c305e20bc017997802f102f0c5357e59cae0bafb2bd53a757275776b330326f2788080f2f5775b1339ea0a0dc1d9c3387f8b017be1b5f657de32e540956df1b8408a95eb277748923c2a9dc7c6ea46caf7269dd5053e3df37104a95d1b4cbef2491c2d9bcfc38e1232b1234269cba33903fc6181f8fa923f5ef5963fe43199d3df7f74a54c8cdd7d417c101273f16066fa7a51d898e4257e403389d78e464ad95c9e63e4351cb8f9390444ae8c97ae4f4511c2c97fa22e4ad95c9e23e434fcb8f9390444ae8c97ae4f4511c2d51c8e0a1a10802608108560289e78ce3258726586a6168a058322284a028c501703f95dad959ff918badb93b16857285bc7a1dbf43baf2955ec0edf979a82a3bfb0e24f96b82e2ce2b0efd6914e78c3f8ef55f04113f17cee71127e7942aff1dcb134a1590728a1810c0712b1c99f4dc4237224ac9569e20e2656b1bc4cad535d022b905631dc6d02330fa4742c400402b2cdaf78ecd10fe59bf96a7b37f4e0c4351e1580e50a3942293180a21a41a2e0092461c8249232c3214e508a046324448c500a89061fc7f9fe5a79b1a3f87ca90861b29ca186df809fe581b68720a38618c6e31) (d 68 (d 75 (d 60 JK (d 60 Jm (jU 8557200 0xc8a3e476c061e3087827e63e5ec476374cc1431663))) (d 60 JK (d 60 (bKC 0x457134171e1e2f4d2829f592f25a9f1fc13e643e9d7e20829d238a749712c991c9b053387cbd5fc9237118f081929913007d7962f3e25e4b59e3dc13e33e4eef081053a4714e92e25932393c06b1c3e5ebbe243118f1232f9314871c0a2021c8810801142420460321003070805446080544521c10e41d15140080144943810e821cc51c9ffbf198da0250e9219f9c01e7e516bc53f787d12ef40aaff0fa3bcc36c7ca3717bed2683f30cd19429288d63e90a0f520fc6235601044c542e01ecf29ef8267687a5d5ec193c7ed0c76c16274da46ef261a84a86d0fb1581eb31668fb4b3048c5ee8cf2fe3f12ba7266fcbf7e1e40861e381a863faa21e7433d68621a3a14cc07917dc346817581e1463062f14add491b926d0b04cca31f2056b039879253729115c1b20e20b0231943179012d304583e91715138c7e48a23253b862ecfcb8922349357e974f0553be55d69b574c4f4343c39165313a10fd3c984c4e0904c4ea6ee989d12898f0daff15e0bf058b3e5f647dfe23b6667921e8524de5e7ff85e0c030df1bcf54af260983ac2b57d5f0132f73ce2bf747985e0cf3d828a271df28a17cbd082720bb14f6fd555e8d70d2efcabad394a050a2110879184a21ea54500501414150c51295e0d0451146a02981cdce6f1dc9fcbb6a8b7998bac82fc5670f1a0a47479bbee74547a1ace9a01c5bf910081180ca50cc18c209c058420812356383f00c4188404800e293218aa14e07c231462d2024730827daf004ccaa48f458426471e82d0d0444c166ae2ccd4d6a0ac41081959f7d7f1b0f2cece3556c3b1dcaa7b5b6c5f3bb8e26d155ec7729390740d455ccc0e414342300e503f11eaf1efc4caea2e08e8c0cc493f381f84710108e7757ae08ea0a10ee01e58efc47abc7b432caf47823a60cc927ee07e11c088119cee437823a119f2101dd7e5194805847c34025088388150061921be6503e00d81b0604c0142a2330e309407823646ccc018a20226d6fe33fcb73e9b5c92439ce618be1da420ef86b3e178760c0308fa3e6efbe1d9304c1da16abea225d5efe21c70d614b3e191272cf46d223e4e1212922f936491272896cb20c114301e80e5040c626d4a7c08c7c93809d0facb09e2c6c0771d98a9b64f5c59831d141e4e13e620d4f95ce656628b1040063020991863b63190bc31968d319c0554fb9352245) (bKC 0xd05da051a985ac78797195e5e6e91e99f8aba08d9a38f3c4040797b69bab899cf50506e0ece1a96fc4bd3467d1fcbcb32ed47231fd65c7dc1772d248e37242419f4b319f47f87f26599733c9d3ec6f49491c4ee3e78fc9fb688e96e011ae05f2b303e70646aca9e68cf1632609df26036e1dc9a951c87fcb239f9cfc88f027e2128623f98bebc07f04f8984d1e8e7419c12f5e04fa994d0e8e3312f7f1c87fcb239f9cfc88f027e2128623f98bebc07f04f8984d1e8e743fc12f5e04fa994d0e8e3312f7f9022063c248704c0842802f33400e70802070851232431c415108a6c124b0f377b8dcd6e23c3c828c84578042826882828628414140819708b6f93e6bcef83edb4d377ae07dc2e98e271caf8e5e124248f79ef3bbd71da5b45c35d97c498929bbeb01a12024342b80e7a7b3e9a5f50b2db079414c8f8ff1873493c32fe014ece4042adba046edaa1560902f95748afcfa3bb596ec987a5af3b9a61a71042f2af1a69dba38cda189ca4290f65b20c414382300e5d5a793eb9d3c9f55cf427d68adf4cf931313531d2e8b257f44fd3531e909661febe31e9653f479d5726ce7060a919c134101deb104c7f391204a4ea994fd5d309cc92251e236aee4d4a9e1e710c330492c715180828341a88f1828140484415909040c330407122016073a7ee1ba5ecfa287267a33da749d206f6960c09d2715512f84d1726cd3c58d785ebe6c083a3e511cecbeee7574373388dc2271efd5c20101f2fb6cde733384495d20906f07b387f9fbfb6f39ea7fb8be2774e3b138774c09cefe3f3022f2e24ea7e78bd851dd1d07b9beeb0cf1f3ed595bc0ba6570daccfafc1f82e2089f46cba39e36f02f2487b0d987f539f2bb8e7aa971e648f28f3c75e1f6004e8a49f2338f1e628283a2c830850d07a038fcf3d570f09d27e91f1c3af07c4e0904a73c124d5b84e5096a2883838850c07c03b9da288605608e157f0be72f70277d837b97618e105351a1580e39)))) (bKC 0x787868962e28d072b8e23c3ceb262e579e2d7f3d9f95762c09e1fc1f30e895301f04e204468e50ff302750a19028e0c3afddc93478f827f06b8f2c2ff0a4bf75f2ff82fc35c683427f9bb326ff06bcd29849894a08603edc8a3e476c061e307f827e63e5ec476374cc143166308292900c40719f1691b0c87e83e30ea3624ec36e01225962c03748140307102140d807d06896ca2e8a232222110d822a2841c865705fef28d472b8f2d4795fbdd99f726e1bdbb2e0cabd4f383f1bcc184dd3f9f34e1be295c14efe3c3ef3dcae8f2f1befdfeb67d3d38e1cb8dbad05e27860604e938d523979c2c1f9d09e9898e4259c45f9cb4b4f9e1a3c428998da542a2bda9898d830349d2bbcc6d191a3c1406a603b01e3a3bcec95995828c8fa08c54234b983e11b64fc6c0208ac150c111c37f7ee0459f23c5d32bb8b827a53b34b208e07e13c404a393fd7c4c9c13d4a9c39f5d4c5084e8e1520220384c29848288363083629a0d538020592d03506986a9fb95c14206393169b8846e44959289df5950f22b58d42656a9b68ae4158c72241e811987fe7e56b7050bd8e4e3a6e211b912564a277ddd43c8ad6350995aa6da2b905631c8907a04661ff9f948ec146d627c9df59fdf7c0b5ed0e75f96e2b396c7357380e077d3be4e7473cb3f4e4678cfe1c4719de0ef8fd98a17b9e1e17395c7175e2d67ea1fc8fbf0d8876388e13a7e0cbb7d08f4383e138340d20e8f57bffcc709c9a268c8f047c78cc4ebde7e121a9ff413ed67f2a19313f920b288c0cefea7227fb0093fe804bcf617d727f10027f827f2c0b00c196782cf8e2cec60f1cb87e583f967df8d9079983d4f09732f027f122e45c67cfd3c27c25c21821913d1fbbe967d4f09728628632cf059f1eccc5fefdd05f54fe4fdf8d8a73747380f61f77f47385c28146fcbe8ce46212b950a864f827e389ec48edcb87ca1fc8fbf0d8876388e13a7e0cbb7cfc707c270681a41d1eaf9f811f4709c9a268c8f047c78cc4ebddd2cafe6efc5ac57a32348e8c0078fecfcc8d35d005210715e2d1f4351d8c3cebd7c24de4cfe69f9d8671511ac006223212ca6e455456893018012084446bd07df89b0986703a38cc4fe9cb87c5a7da8fbc6694eb3971de0fe7dc670fe79cf973468939e23b2f4892d397174691e23e2239c24a286c5301c4fe9ebf8f7efccc43d07ae73c4cc83cc1c057e170e40c6bd3f3c1e81e99fdc267f27143c73c9e987be07bf1fdcc31068686201d5fd243a545e70ff19501a0c400082080811e5512a70900910144851af81a02554240124048c4be7f0e90a33f37d73d9ed60f7c093d28f0fad0a30784bcbb94a5b)))) Ji) JJ))) JT))) h (by decide +kernel)
private def bKD:=tree85 d (fun i=>[Jc,JX,JI,JH,JM,Jk,Jt,JY,Ju,Jv,Jw,Jx,Jy,Jz,JK,JV,J0,J1,JQ,J2,JT,J3,Jb,JP,J4].getD i Jc) (fun i=>[(uCN),(uGE),(s 5 11 18),(uA0),((fun t=>jU (t%268435456) (t >>> 28))),(s 4 14 22),(uUs),(uLQ),(uSS),(uUn),(uUL),(uXn),(uH4),(uFX),(uWo),(uQ1),(uOe),(uD2),(uMY),(uEP),(uCM),(uYf),(uOb),(uYj),(uPq),(uFZ),(uBj),(uE7),(uV2),(uMD),(uAn),(uDP),(uSH),(uIC),(uOu),(uJN),(uHu),(uG0),(uEK),(uFS),(s 4 8 24),(uA2),(s 4 10 26),(uXG),(uBp),(uId),(uDe),(uEU),(uI2),(s 4 11 24),(uD6),(uCr),(uGL),(uC3),(uWu),(uNz),(uSg),(uNs),(uVY),(s 4 10 18),(uQC),(uRY),(uJl),(uIi),(uOB),(uEY),(uHS),(uSq),(uJ0),(uHI),(uHn),(uGS),(s 4 15 24),(uQP),(uaA),(uPo),(uMc),(uH1),(s 4 12 24),(uJ5),(s 4 13 22),(uQA),(uF8),(uOv),(uHA),(uCH),(uHW),(uYL),(uGA),(s 4 13 27),(uE9),(uM6),(uDO),(uOH),(uWW),(uA5),(uLd),(uEi),(uCm),(uU4),(uFz),(uCo),(uLE),(uAV),(uSI),(uGB),(uB1),(uOE),(s 5 10 15),(uDL),(uNo),(uVj),(uC2),(uEy),(uJq),(s 4 10 22),(uB3),(uAu),(uAe),(uLb),(uMX),(uL6),(uWS),(uK),(uET),(uKL),(uAf),(uGq),(uVy),(uBw),(uAo),(uJw),(uZ4),(uG1),(uQh),(s 4 15 26),(uAv),(uKh),(uOO),(uBi),(uCR),(s 4 11 25),(uES),(uKg),(uLZ),(s 4 13 20),(uBX),(uHs),(uFJ),(s 4 12 27),(uKi),(s 4 11 20),(uM0),(s 4 10 21),(s 4 12 26),(uAU),(uOg),(uMl),(uIw),(s 4 13 26),(s 4 12 20),(uBb),(uCd),(uaG),(s 5 10 17),(uGl),(s 6 7 5),(s 4 12 23),(uaW),(s 5 12 17),(uDM),(s 5 11 19),(s 5 12 18),(s 6 13 8),(uKM),(uOF),(uLD),(uCk),(s 4 11 22),(uG9),(uSk),(uLl),(s 4 9 26),(uG7),(uW),(uV9),(s 4 13 25),(uBs),(s 4 13 23),(uUZ),(uLK),(uJG),(uEt),(uFA),(uGf),(uM7),(uDZ),(uJr),(uRW),(uKR),(uA4),(uUu),(uFv),(uIk),(uYi),(uLC),(uWl),(uJj)].getD i (uCN)) (uCN) 7 5 8
private theorem uCoF {c:Context} (h:known c (follow (follow (follow uAHA.get 87 true) 94 true) 91 false)) : False :=
 Gap74.udp (d 69 (d 104 Jc (d 60 (bKD 0xce5ec8c12560e808638184cb0500fdc441603847c1aca394642813c080c813a0c14504d014a368d09a586405cae1cd1dfcabd655601f2f3723b0c38cdc741c0081b54e6e8dd7c3401e60701154320698e06131d860b8070a09) (d 24 (bKD 0x34676f19464b11147b1c5e4865ea5b213e7054b74e8d325b8d52298d338e0ce8d92d879b840181481c8e3f498594d4c89e09e184ff4705bf1990deb590a94ad6b2052cc9f3525c7c533fb27807bc91432d7c20468684404e2a382efc61219ea8c856515469990250c939148d8f4519d6c9300fb8485052abe12334322402772282e33f1e76ce72c7384fc3c49ac00149c0d54ec981e32082495f0c437b11e4f8e2ecddaef49d1644fa09c8b290f0969cb90f1b0ba3e790e640971d1d3131788819e1a3bf1c4f5b0b374c2d25084a10094314a50c78aa26ca1023b6004c21128a3a0824a685c4604e5d7f7e39121e3d89321ab45c7126999990324b8ca4a8b805068a5258f7d5136ca4a042e0b94001662c2f95f475e42d05fbf3f1c89f16c499d54c31a333190192343292a171345292c75f544db2928f301724000b30b05f25f472f21542b943c9efc3404bb000c5582813ca87e9c8c58304b51274b552452a89c190c94a4e804f32293c8c1c88a503a04e246c61914111e1cf3f2cc699b1662b108c9851e0ae232d92076214a3f985e11e8e1e867fa89428247747462b40b02499884a989d9ceb019809f649125394e3f9cc4207e28759f948499d9c31d0b41d4ae076594be110371a242c614114bdfc812a29d23b440e3bae25b7889520974518cb020268a0a25ec490929652cfdb9849cd0b89609d4c720c42a111122220b4e220089c1182b1c2d428cca600b440521f914c60a002812988a67140c4d05e25efe409514e91da2071dd712dbc44a904ba2dc6581012050512f6256594b3f6e6127342c24827122b) (d 25 (d 60 (d 103 JX (d 105 (d 17 (bKD 0x10ce570d1b85c50744eae9ca7a4cfc2fa3b192366d1511c37183272ba46584a86eb113090e1d8ff7a58c5a3d8d1d333f843a847263c5623c378d0d4f2baa39309586f5a4a0a870f847940e4e6ae6ccb8599c9ce263a2996ca0e6d3133bb4622638ca8dc6920a1828094d08009fd2c62d1ec68e999fc2ca11c98cea158f06f3a9e2de8ea8e4c2561bd69282a1c3f1ef2d945cc6fb1d42ba492717136cd6595ef718e77e110ef2877369e8d3d4f27b171f70d9a9589a20bf43d253e594f5213e4f16568f8e2c27c949471147389cdc0a393024ec50fa0b2e70491c931644f09db22548c2471cecc0774a987837ca09e276ff2729e96e66c515eb92f44cb143f21169547f91b690a23c351ae27c7cbf473f72cc7812899c34017a268f920a6477f85bc3354e198cf7a385f46649089e70520804f80c70706393858cd63a96729c22881992c97642c06008784a2fc89415de96b8682e43578742a8fe2442751fa372261384e0481308ab9284c2742500870609a970f413aceaece4de2246f232571f31f63b32946158ecc4caea9d1909cc231e9a2022187e2dc9a3acdece575baa454334b4bc411d60c021c2415eb1120a04299eb046080a73fced9b9aafd713e5282a49632b295c13f1954000f3e570b84f89e1df9fb188fc8acfce41c64308f8165624447fb4c5385a25e5ae1a0b8a04757472df5cdd846c27d18933114324960be15c506a5ac99e06c15d696a3c3d11e2b32b4759c1974d1e3eb9fc61eb0be1e79619b5596f25e4a2513fcad51f28aac97d2a542a862588731abb199581e0451c3ca492b0c6b30c5b452bd9d8458efc5677d8c44a3f182ec3bea504a870801a99144139f95ff1fd4b32da21443f2d4516e213c315c4116207912bbe3f3c7167c1f4387c1fdc889d5c718aef969482223a1aef5060c90e9c14d01af1d14fb14b1045a6b02c674758821de23d5a6e6a31c52ee50845237904bbfa95d43952ef96380e6774c20c684c3b04e33) (d 52 (d 20 (d 67 (uMY 0x59a747d57efc3c55804521f8ce4134aec2c6fda960a7) (uSH 0x7e311c237c39483c0a49c0804f8067a7)) (uIC 0x21920d8600a146821432c05c618298483b03)) (d 67 (bKD 0xc696be0cb87d2d80f2fd17e27a1cfcb3f7d1e701dc2323d53e7e0a8e7b9111c9fd80e33ba11a23ff8474ecdd06d92892afb23fc5632228a82b752b0831a941001397b2b202e7e433cfd12bcbdae2d47bd1d1478251625209068b3f7a2d87071c31c9d69e0e3f067a1c9b145d707cfea142044a91e8fe4cc2b37ecea9dba419c7e00af2c42867449dc9052cbf283d770e7cfc295f88f15323dd1e9da666231b72fb2dad0bcfc0afe2a0be5f6bc5b3ff0be7ea925612cc8caa8fa3efab30e8d78c353b5938c1986d083e55d56219f9c571c47386d5e38380d4806609e2388b9273f4fd0dcbad87dd20ce688dc0c68327d97e4089138178024f618086c8703649e52642046a6c4d04f7d71b42ba79cf2457ba325c83af2214abda0ca47f071073ff254cce3c3e55141e5ce81f9a72833e792674c730db36466f41824eeb324d2239b7639a063739750bb50822c939ecb32cd9c94128cfab4f21d98f1ce364ca141c88359308a96635b20e6b51020fb58ae02088d58a0eab7f21e08e65eeb4a46f44883e674531a4c1b4120a7ece19cfca5a7c4f0524a527d678f0d236c2006a584704e6ab12238c884f40d9cdc04c0da049a735440c40f1ce2ae354184984fdaa2072e298120352a25027d42e2819a86d5348cf01f026c6f9481f47fa28a6f6fb8709b26d161a8bd15be5e0bc5f634432840728a1c13c13a2655805c8a170e84144f1a0220ac43807403a0750bcaa034269d887423bea811188463c57e94ee0ad60c98a6832c76bb098ffe02c2ef851a19fca1c0f04927c177979415ec4330f8451b4e5705dc91ddd1d9ccbf237eac3cdc947052dab8770a04b6499884ad7abba2544b1e1d97f10a7539459435020c8543313c580703a525825013101e0c2391ec80c40e4bb8ebcafd61d4bd044caed32440a6904e2f21411f8318a4505e8104786c5bc8ab55e9f5726768011135460bf5417a88cae471a1c34e144786059d77cf6b11b576a13d5641506bc02efa9a05ded77ab51bb4373bb4f0150790bab80026bbe0dceecaed9dad0552bea3245218c28128e1e12888264421c868502282684c8c0238a269ae0210963194020957325d8570517dc826ee9e3e85f87379a4598145c3e00d624740495abeb2d1e1794fea77c2751c43104322d860505449914012938162525b50940c0a3939f9eb3a99d70bb3de5090334460b84245ecb11d10ba8a478624ffeeb3f433c05d106649b2120705c206913ea8480ba6ff502e26e3e5a3fb784e05eb0f3605ecbdf12fdd0fcf817c78f93f61712f325171b48f6e7366bb139a6bbfe0abb4f381822813c6b982bb8d1c2876a81506ba81417e6a211277fd7ae7236ebaa4847aa7f15b34892147da3ce8e48165fe98f1b78bfd1124c49a919b6c92806a651f18f0b793fc9fe8f1808fddcde9221f67681b533da7214998c0e7266208d63503ca94123019d19466fa726d8380d0d09209e3ec17c42c68f0cbf01d090201d0c3a27684ac443463c12b10bf98f804e1138c2721d010d08f08acf8f905422e45) (bKD 0xa381cae0b98ed4f77abefb46a9dd0262c8bf3233da71dcca811d3801a27690bba929478728dc316f59eaecfb112884ec38b4af65985b4ab7b2578d86d95e7868eefe5f578da1cef84245f3ab2ebb2e8c609922ef5a04e819265a8a6938ce29a6833f4e9ce4600cd384e1392649abbac2522723705cc48750d58da28c9d18c0932814e309429e4019e013941447c2f43e2c4482810e662ad12d460a21796dcc0ca2b97671afe2bbfd3b47307ba10b838325120c720c331c919baf920b312b8c04fc20a20f7d2129078647afc9cf63dee8c9898e9d0b29e9285fd2171480c2bad1014ea0ba245663f507c81cdebf26fd6f7ba326263a6a4b3e84c2382e2a0aa5f3012ec1c9c2856e1d2b83d3ffbd7198b13b36ba661b342a3692329474c119a78819251d2931e0a035281a0272e0ce4cf1f0edde96b23f512ce9bea18247ef2c1aa8a2b1c0edf02525a94d1d932bbbe100fbc42d4b11c8a56f2294b061e9e41ebf126d45cc3002872f0e280810503980a052020618ecc3c040a2e1879805011e249ef2636f4b70f43f3e64b45c29a010da1880a6be9a40a692412c2721b0711a190f41391866f4cc67fccecd5ab92102026c83288cbe41112024e144786479f1f7e816b378962070e3e5a6c70c32f07247e54e2639f55527f8f9c92a4b45ff4c410fe6198de0a4ae21c30022879a2892c4a181ce79a248ec46169dfb82e23d5fad8ed1a27a9f182609c9d0a4d5c2304e5a280c2e470bceba13a35)))) (d 75 (jU 8552979 0xffabf4e8fa378a563d0aee4e0697a4e8ba0e97ede83a980e0a) (d 67 (bKD 0x345f17712f14113e7efebe494f3348f3f9c0012f745d63f7cce82c607dbe7e783c86853f1831cb0c188872960170ce0592a34176ad9896c18235bef1f3f3538e85a8666b17ca3b23b16ffc66c789aa358c75d7e50d052bab93781f2d75bdbf0058b0243f60844b154718d810201a9409413a3353084d4fc898f1b0937e07e1c1d2484acafcb8bacfa830c10a06a09c87900c81e7904223a2120c14cc8332010041ec40090011808c4d020510291a192022d8054c2a09434a401045759e442747eecaf3494488738cd410126960522081462014027b828c21c7491d3234158f3cdc4405bc238808246ae8f4ac750508f0c163ee1d9bb543a73f51f71c0295c9e9e22383cafc8e77511d49d2095a4ea87cd98f41dcd3b3c1886c342a04ff47bee3bdcf790006031e8c208246160f8277223511684893910869082092b728b8225e667e6f6137c7a3163c78f9a939fbe3d78109e984210a72d7904b272e907dc769a42a414c1033d039cc814d3ff0061d1e0dff96bd53f1557aedafd1c338a0a227a816044e480a49f59d51511999db080abdd1e6dff96bd53f1557aedafd1c338a0a27540b0227240524facea8a88ccced83f55f9f439c33f492d6e7731a1ce3f183c201022ad453d14aa6957940aa240399cae1faa7c27c1c2c725048c071062a5119c3052c1010302052560ac2dc03700b302ce92b40ad1a440ac0dc22cc8de00afcf8016d4f88efe77e3204e2ad546668e76983cf0304825496519188c522943d18031114b07e09dc8893aee1a03a3f5393b2627944eda747528eea35ceed854a5f9030c1a3e833834e48e4c68343f049269b02149ca802751fa5ea01a748bd31a0d0f0ce92c984088d0fcc082452415827c3be7bc379eff9e7dc558b1c669ef331c22b4ef15e2744ef5875a46b2bca4efd873bc0928a17130138e093c4108cc06383121380cf063c010090d8f012c71204b041e27040a88562590703385090a1cb978a08887d5e7d7a3167e1a52638964d18f22478607d371304c97f6397de97fa39f5fd4de8e5008e90f3d0fac524ff707a75c1da4b8a7c38b57434eb03975dec38385d445c5cbb922bd73b8e8e8e0c025322182772230120c5016082404606486d06680c82744c48880220224c54c4e1443028842242248068142427711f63ef9e8c33f1ae4ae431ec73f10f988bae1f1172211267aba367deb88bd602479211e7a3eb13537944411779fd199fe26bd7f5118ce50a75f8af142a52bd76b2a83e6382f954120ecf77588081ee1d3b86d9713e24d5ba418e504bab61045d629796ee2971451c1004a683804ee444adc110e30efcbd53da7e480a383b656c5535aa66e07c258e1d11e8bde8e6e12d72e4cdab88699c47ce4ccb8ac521c7c3c9605d21c79115092e77691f551c2e4bee44463832b9a682b23b2310e5898d4023a3a93f878cce14ec6c2f4af703dcf7cbec35c2df50ba8e33d6c645d2c6f1dc1d0764a3c6953a58ef108a4e3f5620a4fc71aa64e8a6a39c8d0e312e0478aa7c598f039389cbc22ec670720a140e413c009609043043229000a2827c05490c0034106410042093d573e082028a329254008434486bb9f0a290800d0050b491de27a1d735cc3230cc6279b0ecc305f92b693a677d1b601001866a1a87e4ea78e6395c4547e53) (bKD 0x1a37319783351c860f5b0e7e03f1b627b2b084c79fbcbc3cb1323f31de5db82f63e308f2fec6f383f2770a3db5b206653d57bebca144ec33dd1da3b1bc1bb17a1c820b6c150cf82649919f0661d019b45a95594ca7660b587b50cb81a356e117682fd27db288b1057a2c8a34a8a267236ede0b4dfb911263d264a1c462493a12084914352899a08183b5c22e282216f2b7b4dca6ae49fe486183fe6ca4b8357f17fc7e1fa1877e1074e52dc3f07fd7e5f916ecb789bd1417f9f5772b279f94fd49104f8e5d80d623de3a1d05f4be22af57292f88877ae9757dde88649c7f2fecc4d5c4fc8628a7b59963eaa1e05e141515fd5140bd138d3d03f67f0d43f55e3fcf677896ae29fc4918a1d9cb082ab18b5f462d7709a29fd8460d78ff9fe8e822821af7f57657a71f919e067a7e80ac22f4bc423b0e6ef10882f10c70c577f74fa9e7488e4b090c2a298f43e83ec5f25f1a8aa17a7a3d7cf839514987409ff97a74fa5196d7ce2aed176a950aa7dbe8527996655c2c5ce1d))))) (d 52 (d 60 JK (d 60 (uFz 0x3d699e47472baf519d1e8f0b0002575c2c7) (uFz 0x1e9f99e47472baf519d1e8f0b0002575c2c7))) (d 60 JK (d 60 (bKD 0x3388ae0a3722368bb90307d66eb7ebabf29e260f3f485f4e170017d448a615175cbc2158f6c3676e5abafaf0e8afb8af6e665428a61628ae54285644025ab64848af6c1b3c75b363067ecb2bcb568275550ba6911177a600cbb6fd651cc880f322225d3ccface3fbbc203ce20033a3c5077e5dc8183eb375bf5d5f94f2079fa42fa70b800bea24530a8bae5e10ac7b61abb72f5d7d76759b3fa2febe101d1384e42d2c208ba07553a0415cbe0d1d7a5da9aeaf6af975c6d308dcbc13359a49ccdd2a32e6e9e1c773239201cd30a84bab95d1e213a7a182a4952370ca408288500621e07408d412156450a843c4805847f0ddcf970feafd6c768d13d4f8c1304e4e85269e4708c13968a030f85e75d0b9117b2d705110bd6124bafb4b7300f1b98dfc4c4ccfa3195b39fba7b3f716e38384cfc4c6fabe3774356f39391c3e72ed1896dcb12bceef96eae195f060e5d893c9b4c591e1538fbe393eb8318f7c93c7232323d8c91e388080b2b6569e9ec750508f0d9c392e9e612eb9cbac3ce3675378ba7d1ea05d3e27c98e15cc9c8f4927ee2e23841494a88809c4efa711bb4f0689ac2aa4f261b3c6d01b5207238442223918a5745da923c4623f814446ff04bb1afa1832736023da925fcd2df9a2d0b44ddade78206efa42cc5ce0cc68d0e098d6de22d9de9e46864aa78adf2f3c16b1f5ea602e5fa2ba53a25f9e553c1e10d5d258b511eb2d5d60b9b7861218c5228c44388c804064021082c952312d2304cd9e03b0ce2814a23004d502c3301c8642ddb18235bfe3fe3cd72e65627c997161ea999bf2dc60c3d78f17d3bf0de64c8e1b35f6382205ca2c40308cf2640f00e070412010840219a901c2391ed40240e0bbc12ed2dce2c0865eb92c9cf15e8ed1254608517487518e18304e4d84e2aa146d5cf8a11d3268f0f5ab8b1164e5c57a39a122a183d5652ca31c1818273a09c2ac9695fc1423a3234787cd3f0b517964f51b15e8e28aaed28e9c8b91e186060b1562c9eaf09a730d31323c3835f14d9747d3c1ecb97c1779ae99d83e17daaa9e96382e8e9a47443127efab7118be1e26133b4a6e81c2c0012854ace7305a111e16b472fac9b9737eed9f43be527b02bb785f398330cc5795d952bd500674d19c67fd91019fec96831a91ee30f4a67886cd66b259d10771f0703922b827c482310f9389c8768082cdd07263748e8cc6d6cb9be399327c7b5760cd1a0d289b5db130881104dc9b1765d4add1e2ec89c448891c2404a685a04e4baba5cb9eaccec71984dd174fd1e509304f84f8987126b327bca43304fae1711e2132f825c435787519623013a23f47a02709c40890fed2027514e162e715dd5768f82343e11c2579ba75ec6c21862c78d842bc54f825261831e588040880250f093229613413b9117a70c69104a7510200d14031e061451c0f0270a5d) (bKD 0x25a22190d3d1cfd955717c0dd38e8bbe2768e91ce1617d0e3f3c2d80e434f473f6555c55706e9c745df13b4748e70b0be871f9e174072eceb82228375787533e05d8f79291a818171049acb18f80175148f0b5ffccf599d61d942f7c32fc9f9c273826551c23acbd22e4fc2784f497ef8e44bd27e513ca0cf848450c0a009d7922863181092c0c7bf85a8510c329ce8dfa8d727c9763d85e9933df4e410726ce9cb34f451178bde1b3f78b85dba1d2edd904e500a1d10c5dab32a4c6c5353a215f862e3106243a34e7443175894e233ef27d3cd6f523f733d093e4f46a1ced02bb91c090a5a2c1fb8999a579fa0e5f3bc2f778d6f85c8863f5d14aeba1ee4605b566b8d6a928ecba29f3841494987809dc88c02e20a13aa1818f7c29fd9d3f1663678d4165fc7da8b1f5458f04020295d615063df864f5c93c4f06692115de904021c4031c1b79e1d))))) JT)))) (d 103 JX (d 104 Jc (d 111 (uBw 0x221873191c450142b35048114884469c) (d 52 (jU 7479952 0xddfd67e8439472356fedc2f13900208fe8f4de3) (d 67 (d 17 (d 24 (bKD 0x5d1850652db910e5cc753d1f899aac26cc3171364a20ac47695123773b6479e16c27aabe5d7f1fa5e379fa453eedd5823cb1b75a048726262f32790fac004bc4fab1344d24862341f7bf59fb959b9ba7333702123d694a6aaa67ea4c43ca5ccf0c5413c9a32a2af0fa0b9ff9c78e5419c49a670ca2c231ba3680d2af3374895830810986409ebafa1166c22ac9549372551d571ff95fc8a3aa89afc049cfa9557c24a684c3d04e344b9fa9a320fbe50b58a48869d06e5f9423b41b89ee7bc44f53a11c84084175fa3a985f97148f9478847b7a16841417e6a6aa6bc31248706e04e256d9862d5e6e772cdeb928ed478a29fb9f4b22d2b8a6815e6e1dd1f1b9eb8070cfc4c28e68544b04e13) (d 75 (uG1 0x2bcfb3c8647b1c96de44658fcc51cb71162441f331c00095b2b57) (d 95 (bKD 0xc0b02e5e72f162d7cfa4e2b326a943f4b5f256216b8b5eb1f1a95680b65b8f8a80b7249a4aa370aa7050a3c3955f815b011546daf547ef830094a87209ca31b88ca886615c122a409c0180c500420738922a07222c19609132a03807201c81c93f0aa4335aa07211c91c90c10c58a32bdc88ee12e2dcc158ad9c784696f911f38e08ed2b27babb9d38afabf1892d0049d14908009c9374cfbc246a15f06946cff2ac43193a6986fe1869ff1f84fa2bea6869a7d46020c4a5c4704f71b69a4637a33ac68b70acb0f180022e25cbeb1904124a4c4a08234361b8274320818042cc27432099754244a061226008a53a0e1a891071a7740acbde174b1fe3c7f813bc3929bc46a6bf83f971b94cfa07b27dbe476dbb9b3717d3b5693db3763c8102d58374fc993d66e47d0a17a3864c3c92f8da8182413c21c8c566882a8081dc2540830b011a070a48a2479200906488391120950020c8f8c4ef871ba80a7487abec8c3f44ae39aa045a3ee8723dff40d0f40a4a9438d1c4be811243973db9977e693e448b51d49ca73be25a803cece04f1fe3e5f6cb91bf66d1c777cbe776d1da72040b5611d3b2891eb4729e87666219f00408ee99ed19a1886d02705318213446046bb61d0c994980711c240483b60d1098d3313234022c6f2e728890f8cfc609912d41a544e148713a4fc19e44d7890401a940bc13dc14170854ad482b8981ac58a474a058d040a453c0d4489fc88200d4c06a09c5f902d5f42ba2886da6936d2442e1b10488d3a21b529c2d8ce46e0a0cedb05ece7a74aba518fdf29b9ece4e3f1f986268eb29d38fec8885d9343b8be676d82f673e92ae9463f7ca6e7c49c7e3f30c4d1d653a71fd9105da21c45f63832577e69a0ac8ec8c43c735008f1d53f94ce1b8399d8c9590ce2bc19f10407c22637b828b0b6865a0878447083cf3781e01ee3368abb217733787b8a5d81762831a0ccbb18a845cca8944417730ff9e7f10ebc2e87d3f933fb078be4c9e2fcf9fdc0008790e1fcde41ebcfe68423840894c09209dcaaa7cbd8291e4ae24bd7a292f6be9012bd194e17c815084785c25ca4046209610d1aa414d04a012905ec552005275dc14808018a050290d71201d770a900a4415c057c028c5422e3b78239588ca4393391f288202983ea8e10c4fb82e4dfef7ceeef5e2b1d5649f7e2776d7c8f27c2709d3596c965275f27e290121183e2b11223a91e0c3a382830a260422337412102800c523a0c10f689c8052037410f688028394a7206e842d001c883900e42148c2950c30fd4fbcbbd7a65760092e2734117efce1f19049449ea5299ce44a050d0e8cd6c3d86e41) (bKD 0x5cbc518c18e5752faf0e5a0545cb3c1d193e754aa4f5e0c1af81466a442c04f0872905a464048e862689486a41290b006801a01a480486486989868420206021508c22d3fade7adef24fa2e1020224a912a5b94296b504122920a813b168e8483071f50d5e43bf87a0c7c7ca15f2ae542a5fa507ff2f93942af549f0fa1841894c09409f4ac0c99e54e876409a6f817051cda7ee9752d15bccf048ef171044b575ed6ea291e13d2f31240e8522842a108270bc8a00601a94c60a82188710ae93a3cf8c4ddb0fcf54a247a2de4ee1e9231fb86f1818b6b4b427b336f989ece07b47dc88c42346a82621342002145ca33e7e28675d9db468c8eb3fe3d39881019d2719d2388d327aebd350a1bca3303e67e320cd0d3e988e820118b9000bd0f28c0e072b83a1e5d31b38c4ae815b797358b4e66de31c582c486ae87b6b8eac562198c8e311015391b321f60320e08660c345d886847c458f200b801e01f4b98484b841e41fc6841e5071411c801e322053041841411f8d182c45a303425c80ab05581a054006895031715c84ab2559070c3904411567fdc78e7cfce2aff462a43ccd5af0cc457e7eff0f703d03da72ad7ba22833307372b8813df3a8383a10e27e652b433bc82de39fc2c0402532a23e72bacb417270217d06c3e9de518c1985daee2b75d9f8a7e399e3bf93f69f0cf8ea71471405055f4790c95f24266b47541620427ee4eb626ce7dc728c815e42232385464d5342230626fa1e4b17300333102d2849c6a386b62b1582da8e7f6251831114906809c7f0fab9f3fa7cd9251c51a575a836ca91ff2e0d1af528765cc322cf00b886c8100e6a4040c8f163289886c41a91b002800a00ab165169892404284202160215884806274d7203a206222bc24949141d00f00f03c84615015217c23c8fb6c4230d667ff4e859fcfa8404473f50caf6327c7c107d1cbe2ae2a0a8bd44d0d9f3e7d2af2a47c1f66fc789731d8410338e791208c33001a1804473c1104988a41621a2228500b828c3797e37)))) (bKD 0x258c360ca8d847cf1110102113c390972002d71cb8a35ae3730b13aca939971b33887b65da027ee2fc8720204ce5d24de53e7ab9b887a0ae4cfc3eb7f11c818fae6e4fafea7e4de29d8f79217e9c17000b9424602917a5d042b8fc1b86ff43995c4ccc0f45fb0042dc3c8efc78ff49d3c54548fe87f60c57790aa24168a27225104612a33c580703a51068912809880f0611c8f670320776df9031f5cdc1f5fd4fd3c53b1ef242fd382e00172848c0522f4ba08571f8360df1eaf0a8e90a986a9827c0c7e23dc61a91e3e11e7fc146049a3ca82a11d1f0ea3c2087f7ebcf3acf49f949e13053e74ae30649e2444c02cc1d0bac597f0540519a1a0f413c45f096cd03b0eed65c999e8bdf53ea279d930e989f66e227220885d4fcd1d6a5e99ba6913d1153239f89f6bf98475e8f9f0fa93e728c9a35bc5c997199f42630001f8f88cda7411a134211c3db4e20e3d621267b033882dde4d6d499b32c0419411c472b4022a389f2b2c9651e1f59f3d89ebfc4ba2575b361666ecad1e96421701084b585862706040e50508f0ec479e18b5165344500819e278238281181207401510780e83ac73d040e43843f87b65dc88a3e11c6a7670a04902c840a14e2071a2a4a2047c2d3d0f4671c5247a549841410a88409dfe6fe2f1758f66cfb4278cf8cf80c272084e9b67a86f9013d1436fe3a43ab1f7051fc3d5e1f5c4106b08780b74340121f7017e16e2c164e29f80b75651188ae1f22f4ae2c53cf2c9a444d35cfa8cbbda0d78a29d85963b43f2722d818ba5631c30930a1511013f30e7ecdd6eae62e3c66e7c26f7ba68eaebc56f3fdd0a8e1f3edd1bb45007c0a12fee83e7471b31b239588a75dca36b1831c9c5b149fa4be04329c0469d3f4ce2d1689c66da70d39fbf21ab14188b1541534f0fa584536f64196423049e982dc240255825ed3010ba4301c306900240e97909441819ca272aaf849040b262c99e8c2a117e3524f5f6779a13a37045d5ae61923f43a3f45524552f17af8ba87690450eec3969e9f3918a476470307c26308c31cc21222210638a42c11d4142ff28715fd5883d7ada1a8463e111d04a34ca3049245100f3ccd21223c1406a5c3704e377b1f23757ea91df79a10fb154f223ab9261e7499f79d25fb27e67c17c560e15397deb4943cc3cae28d77be346451cd007412018ac850469a06ab7f344681a31346070024a40863140b70ca14320104e3b7225125037a37c06d59fbe7ecf399025b84ee510c1d0ae84b043bbd412ef07788d087ab20283fc20a8a4c4104e18e5034f5542da170c4820460d0148888841080041086686f0c9120c1a55f7e66bcd28a3a253b9259e4ba3a7144114cd3095e3d60aeabb035bab10bf43b0ca2b028c35444a22028a08a1a90f30d48a0306753e30c83051f3f1dc87fb3f21b98b3f00bd02df96b5caf6a631a3ecb5013e86049458244685c4304e6a3ecfc61c867ea8f215e4c551e013cbcf6076245ae46ee68d1319d7b245014f8c260693526c1653432298271a250f3e9f9063bd3f249be4332e8724a27b3030712123f3790d90d5c35a8e49)) (d 23 (bKD 0xd424719f9f0b087e4156678cfd17d19f2cfb43426e9f9f9f97c40f3f33899c98fb9fa3922c91ccfb0a01a96154139839592d884c24c6ad101020848e12418d84dc24899a4c9811c74811c8c3a41e10f2898a390b635b509779c88a2e2fb6afd47aba3ef0fa91f44433d319e8a8516980c711f2a5211cbe223c2992c5811f4a2523c46bbe6cde8d3f0844fa661519a26c6485290a512e64b409d9a26ce4474ba91491e1ea2f4476839809a0a85110099934068981111a04d02d02340e804d0889b10811dcd01a023411a0844622a146eb91c3ebd1c915a06210f649ec97ed7d571e8c3980292645f465f949917d53afa12fd24ca61d987570b01a9515013c5fdfc560a588eed0877689bde23d926e21ea65248cd0f78421f5a25765159d34668843d65019418bce2f2b8628d4b8bc09f998a73210280252f187035d0673a2524245e809f0676a18a00016ba019e1234a83fb9e654488a1a370bc718907e67a279b9a179aaa9fa47948190c67948527a2c1f82021eb445ccb3d241241215a155c2406a685904f5ae0efc0c0a107cd6870cba15338a3519940cd65028e21c775612e5ad20541682ae100352e250276cdfefde0511b43b59ec50d7c86686b830f965782dc5a3c087b0080fcfe570f6cf861f6c7ea13f1f94cfecd8dff9cf38106727e7fc6c5be33e09fdcf8540d40ff3f8cfe8efa6fa73e49fd8a35ddc3e3d209f8f2a67f63079fcd5f77a0abd3f3fe182df14ff7187187f9fc67f47e13e134ff82906a545004e1d) (d 105 (bKD 0x60504560365cff599d77faeb4e97a64c64e9cae28283d3cfacdc7fc7ccbd15e52f9a2ffa3f821e47e69579e2eae2e5ea65e3e456507d3c186df8565d35c7477f96397c4af12a12a4f06ac8e5c47f9612be4d10204d374595490b4921b19c13cb395c061951e4c88ef27dbb7b724b6d4cba78997afd0d93b7968d4034074f04b7285cbf04029a7ab4e253eba3bb3c285e2018806371e6e3c87db1971f8adf791fa47df95d65cdfaf533df232ca4585d5bfce4e83455ea9368f29e4218f8244675b34268aea2f0a78df0f213ebdd5eea8369ff067d4c76690a910526ee13c91785844f231423a7a21115d3f0838bcca8e1230dbb8f8008b74a315394e2c2de370c1aa22788f998a14dd696971f0ae0c43630200272dee17b2d6ebd9c724412f5ac5a14aba2ece065812024844ae985c9eb1dc2e02591222457cefb25314313b95c622f73428c59068330e8030842300300c0c0a00c4a18c10c43885b87c307f3d6e2490966b4c000484118b10214181048a442804f432662c9ac24220986c4600c0724d8130864321188c8c16b0f6b2df3bc25bab647d0479106aca9870c01803d098e1ea4c77c425b930e580b068630930216128139e3e967678e4f1eb199b80f959a458403a0f5071297264241ea2c117c21f8870ba48b53c5821faba2ba478ab85c8ecb9feb33deb4e97a64c64e4dfe995c50507a79f59b9f997a2bc557e0abbfc787f83ee063fdabee8691e0bc4925e82e2e209253c1752a695c2ac0e329b27e5ce21311b89e9d81bdd806f029829b880587a0d140116a660e4042c1f02796288c2247eb91f7e63caf128f26f90821423599be099d98044ccdd6961a83540abe1420aa318fe1a5a6a51c48afc7315eff9939732f7a9ec7e2736ae13736627137ce16c474600001626162473f363bb239320204787f7dcf53b1f13b62ee26ed87989b9b716363f8c000064c191fbb3b8f1f9e0d020468cbc2084a6c4904f5489f983a744fdfebca8665b27073b32881cc2eec1ce1c4ebf12113267dba681b9030818bc0e9e073f139797c40de819103a40ecc89f3c6cbde344886af967e36636d0e2520efd21f39c70e0de9ecdc330332149663218510d12880e670cdd332a1921af8520d0c8b209ebd5ebcfcb9aaec32642bd4d91369a07e1cc92bc57448491cd92b3374eaec2006a504304e3b) (bKD 0x96b4793ee7deceb76b329e5e3d33838cf329859ab340309cfc384825f0729a940f0139114440f772e1b1f3d27ce3c3e48dc94a72f28a27c5c5425ae1ae1f2e5f54f6b78f63ded58879fc7bb970d8f9e93e71e1f2c6e4a539794513e2e2a12d70d70f972faa7b5bc7b1ef6ac43cff0f9f887e18e3e43c793cafe3d8727f9393e2613133c6d333a3c983e4fc4a9b13c91a21e3d0f5626e7788d628e65e2eb4f0caed3a392218116d77d27a45163117a7a2e220881af28b86bf0248be35517511448f1291f9879f0afad35960334dcee1133d879f73308107b31e3a37dee2712245877828090e08209c7fa75f5f79fd2e0bf0e7f0676b55f080417c6e575397efc2fa4120ae571f8cc3fb3ee554af3fb3b3b43797ac9d33ac77d2f8faf268e20205d64eb4b573d48f21502cecec40cde3e187c08b087e1e7392ecff9b2e4f08ff24f84c1307c5f3ac3738884f91520409902087999f41254530298271bc8f2f9794e22a40604307303740ba07f33eb391473182f51a72701c274676ac7c9ad934f5ae2303c79f8d64d6e4f60c200806353c6313d1a7af4f20e208823840094d8ae09eda74e174e4d58f26dc9a769c6c863cf94c9a393b2c24121da9c7627469d7a725c4a251c1c04a684e04eadf995a7baf89da482f7286148be2f0a0a92524062ae93c2f4a4a4a42be1de5fabdcfbf0ef9eff30e3ce9f4567855d1cfb973b273e748e48120735cc854152b35d9a479358764f3b23e33d79d62c65755c2bc62e1daab12aed3af84153c7698b3f994caf937a1d2eb2063570829a930fc13b7952f9794e22814e03021838c4ba05d04193cdbf4c4cbec0e8e37ec0affc947931f117146be42de1ca3d17fb317106f20defcde6e6cdcd5c2c86a585204e25))))))))) h (by decide +kernel)
private theorem uCoG {c:Context} (h:known c (follow (follow (follow uAHA.get 87 true) 94 true) 91 true)) : False :=
 Gap74.udp (d 67 (d 24 (d 52 (jU 9640467 0x35e8f470e9479173364194f41f48463ad4cd71f0fc799c2f3cd746bdf) (d 75 (jU 9640595 0x1af47a3874b20e645ccd90650f2118eb5335c7c3f1e670ba79ae8d75f) (d 23 (s 4 15 22 0x264125c410620b0431223c11c801259261926024d28f1c2489d02264699010c8a197e2808f21321264b) (d 20 (uE9 0x1fa343336b1505785eec2d3d5c50522918a73f02524aff1c2baa5f2f5f) (d 17 (d 57 (uCr 0x6bd1e8799ecc8ae083cccd90651078838802045c8c75a99ae09724bbfc7c20ea02808d746bdf) (uZI 0x3446588c09dde79388112142be169389d4288f)) (uQv 0xe8733b6c560bf86f7b0d9ad57e281445912dfe450efe5e17ea8453347f)))))) (d 110 (s 4 13 20 0x6478f08e08612350130c648d75461aa8122ed786ba83cc3c6172ad1b5e43c41eb) (d 47 (d 25 (d 75 (jU 8592019 0x3d7eb1cad073100e8976e83e3f888f13300c0628d121c8603844c7) (d 97 (jU 9673362 0x63f57757169b982231d359b50ce8f224449602c0b292c858e308ecf) (d 52 (uDO 0x395d9b32444d07721b420f9fd1d7ab1f07c3f955d8ac7) (d 104 Jc (d 103 JX (d 57 (d 23 (jU 13998742 0x3ef6597ebb0f19e098b132a6b2c283751784c5a642ed90b0b1fa7d06e7f17975286a506a5cc5e18bcc62c6837bf) (d 68 (d 92 (uIg 0x13ea322d28063ef83787d9c2b1e20439d3b) (d 88 (d 20 (uOc 0x3eeafee5d04cd3c7c24fe35c7ac3caa0e6cfe2fc6b9a1a133f9f0199fc6bda4b01) (d 17 Jb (uGq 0xbeaf7c6899f02ec7bc9bb1680c0b8824cbf18f80175148f))) (s 4 11 21 0x2c09d0905e00827c21d43305420620931b120a051c2c92a0b2488951f0))) (jU 9673362 0x14d6ef572e250d18a3edb91b4bd60cfc7a32465642c82cf12f45c91fcf))) (d 23 (jU 12884627 0x4f7ef3acf1e154cacc7066790923c59a1b7dedc2f49a3992476f840712c108d5d663247bf) (d 92 JM (d 20 (jU 8555156 0x798f571e9898051891a5064531d5639a4531cc760c0922d24531c5c29) (d 17 (jU 6296089 0xb636dcc2d3261df0d7ceeb64f867cbcec383a4d7e316f7cee3a3a3636f) (uF5 0x7eae38c4d87b23a13ab463ca40b89c8226691b4811f413d1447))))))))))) JT) (s 4 13 22 0x151e8c2dc50c1818b083180115c54d1e106288c63c0d810f08780d848411508aa48c446b)))) JJ) h (by decide +kernel)
theorem uCjB {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:bZAy x7 x20 x9)
 (r1:bZC3 x7 x20 x9)
 (r2:bZBg x20 x10)
 (r3:bZAz x20 x10)
 (r4:0≤x23)
 (r5:bZIh x23 x20 x32)
 (r6:bZAg x23 x20 x32)
 (r7:bZAt x24 x10)
 (r8:bZF8 x24 x32 x20)
 (r9:bZCW x24 x10 x32 x20)
 (r10:0≤x25)
 (r11:bZGJ x25 x32 x10 x7)
 (r12:bZx x25 x32 x10 x7)
 (r13:bZBg x25 x14)
 (r14:bZAz x25 x14)
 (r15:bZH7 x26 x20)
 (r16:bZGF x26 x20 x7 x17)
 (r17:bZBa x26 x20 x7 x17)
 (r18:bZJk x27 x7)
 (r19:bZBf x27 x26)
 (r20:bZDH x27 x7 x26)
 (r21:0≤x28+x35+x2)
 (r22:0≤x28+x16+x3)
 (r23:bZAV x28 x35 x2 x16 x3)
 (r24:bZDW x15 x21)
 (r25:bZDS x16 x22)
 (r26:bZGw x5 x11)
 (r27:bZGw x4 x12)
 (r28:bZDj x7 x13)
 (r29:bZAf x7 x13)
 (r30:bZHi x20 x7 x9)
 (r31:0≤x7)
 (r32:0≤1+x17)
 (r33:bZE2 x7 x17 x29 x33)
 (r34:bZCB x7 x17 x29 x33)
 (r35:bZAy x32 x29 x15)
 (r36:bZBM x32 x29 x15)
 (r37:0≤x20)
 (r38:bZAz x20 x32)
 (r39:bZIQ x10 x18)
 (r40:bZIx x19 x23)
 (r41:0≤x33)
 (r42:bZDk x33)
 (r43:0≤x35)
 (r44:bZCa x29 x8 x0)
 (r45:bZEv x29 x8 x0)
 (r46:bZBM x1 x8 x16)
 (r47:bZCJ x32 x20 x10 x7 x2)
 (r48:bZC3 x24 x7 x2)
 (r49:bZCr x29 x15 x7 x2 x14 x1)
 (r50:bZAt x30 x27)
 (r51:bZHR x30 x3)
 (r52:bZBI x31 x28)
 (r53:0≤x15)
 (r54:bZAt x33 x21)
 (r55:bZBf x0 x22)
 (r56:0≤x31)
 (r57:bZKO x20 x18)
 (r58:0≤3+x3+x18)
 (r59:0≤x30+4*x2)
 (r60:bZKa x7 x18 x2)
 (r61:bZES x5 x18 x7 x2)
 (r62:bZDu x5 x18 x7 x2)
 (r63:bZCR x6 x29 x15 x19 x7 x2)
 (r64:bZBb x6 x29 x15 x19 x7 x2)
 (r65:bZBn x4 x29 x15 x3 x7 x2)
 (r66:bZB3 x4 x29 x15 x3 x7 x2)
 (r67:bZBs x5 x6)
 (r68:bZBs x6 x5)
 (r69:bZA2 x5 x6)
 (r70:bZA2 x16 x35)
 (r71:bZBf x15 x16)
 (r72:bZAt x15 x16)
 (r73:bZBf x33 x0)
 (r74:bZAt x33 x0)
 (r75:(0≤(-1)*x31∨0≤(-1)*x19+2*x31+(-1)*x29))
 (r76:bZBf x34 x35)
 (r77:bZAt x34 x35)
 (r78:bZGf x5 x11)
 (r79:bZGf x4 x12)
 (r80:0≤15+7*x18+(-1)*x19+(-7)*x31+x7+3*x8+(-1)*x29+2*x13+x2)
 (r81:0≤14+5*x18+(-3)*x19+(-4)*x7+2*x8+(-3)*x29+11*x13+x2)
 (r82:0≤9+4*x18+(-2)*x19+(-1)*x31+(-3)*x7+x8+(-1)*x29+8*x13+x2)
 (r83:0≤9+4*x18+(-2)*x19+(-1)*x31+(-3)*x7+(-3)*x8+10*x13+x2)
 (r84:0≤26+15*x18+(-3)*x19+(-13)*x31+2*x7+13*x8+(-7)*x29+6*x13+13*x34+3*x2)
 (r85:0≤43+17*x18+(-3)*x19+(-16)*x31+(-1)*x7+10*x8+(-5)*x29+12*x13+2*x2)
 (r86:0≤-15+(-8)*x18+2*x19+6*x31+x7+(-4)*x8+3*x29+(-8)*x13+(-2)*x2)
 (r87:(0≤-10+(-1)*x34+(-4)*x18+2*x19+3*x7+x8+x29+(-9)*x13+(-1)*x2+x31∨0≤9+x34+4*x18+(-2)*x19+(-3)*x7+(-1)*x8+(-1)*x29+9*x13+x2+(-1)*x31))
 (r88:bZD9 x7 x20 x9)
 (r89:(0≤-6+2*x29+(-3)*x8+2*x5+(-3)*x18+3*x7+3*x2+(-1)*x34+x19+(-3)*x13+x31∨0≤5+(-2)*x29+3*x8+(-2)*x5+3*x18+(-3)*x7+(-3)*x2+x34+(-1)*x19+3*x13+(-1)*x31))
 (r90:(0≤2+(-1)*x29+2*x8+x18+x7+(-1)*x31∨0≤-3+x29+(-2)*x8+(-1)*x18+(-1)*x7+x31))
 (r91:(0≤1+x18+(-1)*x2∨0≤-2+(-1)*x18+x2))
 (r92:(0≤-1+x20+(-1)*x10+x5+(-1)*x18+x7+2*x2∨0≤(-1)*x20+x10+(-1)*x5+x18+(-1)*x7+(-2)*x2))
 (r93:(0≤-5+x7+(-3)*x13+x29+x15+(-2)*x18+x19+x5+(-3)*x11∨0≤4+(-1)*x7+3*x13+(-1)*x29+(-1)*x15+2*x18+(-1)*x19+(-1)*x5+3*x11))
 (r94:bZB4 x14)
 (r95:(0≤x29+(-2)*x8+(-1)*x7+2*x13∨0≤-1+(-1)*x29+2*x8+x7+(-2)*x13))
 (r96:(0≤3+(-1)*x7+2*x13+(-1)*x3+x15+x5+2*x18+(-1)*x2+(-1)*x6+(-1)*x19+(-2)*x31+x8+(-1)*x20∨0≤-4+x7+(-2)*x13+x3+(-1)*x15+(-1)*x5+(-2)*x18+x2+x6+x19+2*x31+(-1)*x8+x20))
 (r97:(0≤x11+x29+x19+(-2)*x31∨0≤-1+(-1)*x11+(-1)*x29+(-1)*x19+2*x31))
 (r98:bZa x11)
 (r99:(0≤-1+(-1)*x23+(-1)*x32+(-1)*x5+(-2)*x7+x13+x29+2*x15+x18+(-3)*x2+x31+(-1)*x8∨0≤x23+x32+x5+2*x7+(-1)*x13+(-1)*x29+(-2)*x15+(-1)*x18+3*x2+(-1)*x31+x8))
 (r100:(0≤(-1)*x23+(-2)*x20+(-1)*x32+x14+(-1)*x4+3*x12+2*x15+4*x8+(-2)*x16+x7+(-2)*x2+(-3)*x3+(-1)*x5+3*x18+x19+(-6)*x31+(-2)*x13∨0≤-1+x23+2*x20+x32+(-1)*x14+x4+(-3)*x12+(-2)*x15+(-4)*x8+2*x16+(-1)*x7+2*x2+3*x3+x5+(-3)*x18+(-1)*x19+6*x31+2*x13))
 (r101:(0≤x32+(-2)*x29+(-4)*x15+x7+2*x2+(-1)*x3+x4+(-1)*x12∨0≤-1+(-1)*x32+2*x29+4*x15+(-1)*x7+(-2)*x2+x3+(-1)*x4+x12))
 (r102:(0≤x13+(-1)*x3+x5+2*x2+x34∨0≤-1+(-1)*x13+x3+(-1)*x5+(-2)*x2+(-1)*x34))
 (r103:bZBP x20 x10)
 (r104:bZV x13)
 (r105:bZJw x10 x14 x11 x15 x16 x2)
 (r106:(0≤1+(-1)*x20+2*x10+(-1)*x5+2*x11+(-2)*x15+x18+x6+x19+(-2)*x31+x13∨0≤-2+x20+(-2)*x10+x5+(-2)*x11+2*x15+(-1)*x18+(-1)*x6+(-1)*x19+2*x31+(-1)*x13))
 (r107:(0≤(-1)*x25+(-1)*x7+x14+(-1)*x6+x29+x15+(-1)*x2+(-1)*x31+x11∨0≤-1+x25+x7+(-1)*x14+x6+(-1)*x29+(-1)*x15+x2+x31+(-1)*x11))
 (r108:(0≤-12+(-1)*x5+4*x11+5*x29+(-9)*x8+(-7)*x18+(-2)*x7+(-1)*x2+2*x19+(-9)*x34+5*x31∨0≤11+x5+(-4)*x11+(-5)*x29+9*x8+7*x18+2*x7+x2+(-2)*x19+9*x34+(-5)*x31))
 (r109:(0≤-1+x13+x32+(-2)*x15+(-2)*x8+x2+x6+x19+(-3)*x34+(-1)*x11+(-1)*x20∨0≤(-1)*x13+(-1)*x32+2*x15+2*x8+(-1)*x2+(-1)*x6+(-1)*x19+3*x34+x11+x20))
 (r110:(0≤x5+(-1)*x11+(-1)*x13+x29+x8+(-1)*x2+(-1)*x6+2*x15+(-2)*x31∨0≤-1+(-1)*x5+x11+x13+(-1)*x29+(-1)*x8+x2+x6+(-2)*x15+2*x31))
 (r111:(0≤3+x14+x15+x8+(-2)*x7+(-3)*x2+2*x18+(-1)*x6+(-1)*x19+(-2)*x31+2*x13∨0≤-4+(-1)*x14+(-1)*x15+(-1)*x8+2*x7+3*x2+(-2)*x18+x6+x19+2*x31+(-2)*x13))
 (r112:(0≤(-2)*x20+2*x10+x14+x11+x15+x8+(-1)*x16+(-1)*x2+(-1)*x3+x18+(-2)*x31∨0≤-1+2*x20+(-2)*x10+(-1)*x14+(-1)*x11+(-1)*x15+(-1)*x8+x16+x2+x3+(-1)*x18+2*x31))
 (r113:(0≤-1+x9+x14+(-1)*x15+(-1)*x3+(-1)*x31∨0≤(-1)*x9+(-1)*x14+x15+x3+x31))
 (r114:(0≤(-1)*x23+(-1)*x32+(-2)*x7+x13+2*x29+x15+(-2)*x8+(-1)*x3+(-1)*x5+x18+(-2)*x2+x16∨0≤-1+x23+x32+2*x7+(-1)*x13+(-2)*x29+(-1)*x15+2*x8+x3+x5+(-1)*x18+2*x2+(-1)*x16))
 (r115:(0≤2+(-2)*x5+2*x11+2*x18+(-1)*x7+(-1)*x2+x6+(-1)*x29+(-1)*x31+x8+2*x13∨0≤-3+2*x5+(-2)*x11+(-2)*x18+x7+x2+(-1)*x6+x29+x31+(-1)*x8+(-2)*x13))
 : False := by
 have r:present (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35) uAHA:=⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨r30,r31⟩⟩,⟨⟨r32,r33⟩,⟨r34,r35⟩⟩⟩,⟨⟨r36,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,r45⟩⟩,⟨⟨r46,r47⟩,⟨r48,r49⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,r53⟩⟩,⟨⟨r54,r55⟩,⟨r56,r57⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r58,⟨r59,r60⟩⟩,⟨⟨r61,r62⟩,⟨r63,r64⟩⟩⟩,⟨⟨r65,⟨r66,r67⟩⟩,⟨⟨r68,r69⟩,⟨r70,r71⟩⟩⟩⟩,⟨⟨⟨r72,⟨r73,r74⟩⟩,⟨⟨r75,r76⟩,⟨r77,r78⟩⟩⟩,⟨⟨⟨r79,r80⟩,⟨r81,r82⟩⟩,⟨⟨r83,r84⟩,⟨r85,r86⟩⟩⟩⟩⟩,⟨⟨⟨⟨r87,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,r93⟩⟩⟩,⟨⟨r94,⟨r95,r96⟩⟩,⟨⟨r97,r98⟩,⟨r99,r100⟩⟩⟩⟩,⟨⟨⟨r101,⟨r102,r103⟩⟩,⟨⟨r104,r105⟩,⟨r106,r107⟩⟩⟩,⟨⟨⟨r108,r109⟩,⟨r110,r111⟩⟩,⟨⟨r112,r113⟩,⟨r114,r115⟩⟩⟩⟩⟩⟩⟩
 exact (bk 87 uCoD (bk 94 uCoE (bk 91 uCoF uCoG))) (load r)
theorem uBcE {zF zH zQ zR zT zU zX zY za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)∧(((za+ze)-zi)<zm))→(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r13:(zy≥0))
 (r14:(zy≤1))
 (r17:(zzd≥0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))→((((zth-zm)-zi)-za)=(2*zR))))
 (r21:bZF4 zm zth zi za zR)
 (r22:bZDU zo zg za zR zth zm zQ)
 (r23:bZCT zpi za zi zm ze zh)
 (r24:bZD0 zpi zT)
 (r25:((zs>0)→((zs≤(max ((-zzd)-zR) ((-zg1)-zT)))∧((4*zs)≤(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r28:(zg≥0))
 (r30:((ze=1)→((zy=(if (zg>0) then 1 else 0))∧(zF=(if (zg1>0) then 1 else 0)))))
 (r32:(zs≥0))
 (r33:(((zb=1)∧((za=0)∨(zm>0)))→((zm+1)≤(zk+(2*zi)))))
 (r37:bZMG zT zk zi)
 (r38:bZLd zpi ze zR)
 (r39:(((zb=1)∧(za=1)∧(zk=(-2)))→(zR≥0)))
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r48:bZBu zX zY)
 (r54:bZE9 zg1 zzd)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r59:((zs>0)→(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r64:((zX%4)=0))
 (r66:((zU%4)=0))
 (r75:((((((((((((7*zk)-zl)-(7*zs))+(2*za))+(3*zd))-zo)-(za%2))+(23*zi))-(8*zb))+zH)+zR)≥0))
 (r76:(((((((((((10*zk)-(6*zl))+(3*za))+(4*zd))-(6*zo))-(11*(za%2)))+(49*zi))-(21*zb))+(2*zR))+(9*zH))≥0))
 (r78:((((((((((((4*zk)-(2*zl))-zs)+za)+zd)-zo)-(4*(za%2)))+(17*zi))-(8*zb))+zR)+(4*zH))≥0))
 (r80:(((((((((((4*zk)-(2*zl))-(1*zs))+(2*za))-(3*zd))-(5*(za%2)))+(17*zi))-(8*zb))+(1*zR))+(1*zH))≥0))
 (r84:(((((((((((((15*zk)-(3*zl))-(13*zs))+(5*za))+(13*zd))-(7*zo))-(3*(za%2)))+(50*zi))-(24*zb))+(13*zyy))+(3*zR))+(23*zH))≥0))
 (r85:((((((((((((17*zk)-(3*zl))-(16*zs))+(5*za))+(10*zd))-(5*zo))-(6*(za%2)))+(59*zi))-(16*zb))+(2*zR))+(7*zH))≥0))
 (r86:(((((((((9*zk)-(12*zs))+(2*za))-(12*zd))+(8*zo))-(12*(za%2)))+(40*zi))+(144*zH))≥0))
 :0≤(((((((((((0+(8*zk))+((-2)*zl))+((-6)*zs))+(3*za))+(4*zd))+((-3)*zo))+((-4)*(za%2)))+(30*zi))+((-16)*zb))+(2*zR))+(4*zH)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq13:ℤ:=((zU)/4)
  let zdq14:ℤ:=((za)/2)
  exact uCi7 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=za) (x8:=zd) (x9:=zdq1) (x10:=zdq13) (x11:=zdq14) (x12:=zdq5) (x13:=zg) (x14:=zg1) (x15:=zh) (x16:=zk) (x17:=zl) (x18:=zm) (x19:=zmx2) (x20:=zmx4) (x21:=zmx6) (x22:=zmx7) (x23:=zmx8) (x24:=zo) (x25:=zpi) (x26:=zs) (x27:=zth) (x28:=zy) (x29:=zzd)
   om5
   om41
   om43
   om22
   om28
   om15
   om16
   om81
   om137
   om160
   om138
   om205
   om170
   om139
   om67
   om35
   om31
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
   (om49 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om17 r22)
   (om206 r23)
   (om141 r23)
   (om12 r24)
   (om36 r25)
   r28
   r32
   (om61 r37)
   (om220 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om47 r48)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om37 r66)
   (by clear * - r75;omega)
   (by clear * - r76;omega)
   (by clear * - r78;omega)
   (by clear * - r80;omega)
   (by clear * - r85;omega)
   (by clear * - r86;omega)
   (by clear * - no;omega)
   om18
   om8
   om69
   om208
   om119
   om565
   om18
   om108
   om74
   om18
   om237
   (by clear * -;omega)
   om481
   om174
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq13:ℤ:=((zU)/4)
  let zdq14:ℤ:=((za)/2)
  exact uCi8 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=za) (x6:=zd) (x7:=zdq1) (x8:=zdq13) (x9:=zdq14) (x10:=zdq5) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=zmx2) (x18:=zmx3) (x19:=zmx4) (x20:=zmx6) (x21:=zmx7) (x22:=zmx8) (x23:=zo) (x24:=zpi) (x25:=zs) (x26:=zth) (x27:=zy) (x28:=zzd)
   om30
   om5
   om41
   om43
   om22
   om54
   om44
   om33
   om28
   om15
   om16
   om85
   om88
   om75
   om103
   om100
   om76
   om35
   om31
   om0
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om91 r21)
   (om17 r22)
   (om232 r23)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r28
   r32
   (om61 r37)
   (om64 r38)
   (om21 r46)
   (om23 r46)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om37 r66)
   (by clear * - r75;omega)
   (by clear * - r76;omega)
   (by clear * - r78;omega)
   (by clear * - r80;omega)
   (by clear * - r85;omega)
   (by clear * - r86;omega)
   (by clear * - no;omega)
   om69
   om117
   om565
   om18
   om108
   (by clear * -;omega)
   om18
   (by clear * -;omega)
   (by clear * -;omega)
   om174
   om280
   om208
   om233
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx7:ℤ:=(max (za+3*0) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zdq14:ℤ:=((za)/2)
  exact uCi9 (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=za) (x5:=zd) (x6:=zdq1) (x7:=zdq14) (x8:=zdq5) (x9:=zg) (x10:=zg1) (x11:=zh) (x12:=zk) (x13:=zl) (x14:=zm) (x15:=zmx2) (x16:=zmx3) (x17:=zmx4) (x18:=zmx6) (x19:=zmx7) (x20:=zmx8) (x21:=zo) (x22:=zpi) (x23:=zs) (x24:=zth) (x25:=zy) (x26:=zzd)
   om30
   om5
   om43
   om22
   om44
   om33
   om28
   om15
   om16
   om85
   om88
   om75
   om100
   om76
   om35
   om2
   om0
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om34 r11)
   (om49 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om91 r21)
   (om17 r22)
   (om78 r23)
   (om12 r24)
   (om36 r25)
   r28
   r32
   (om61 r37)
   (om64 r38)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (by clear * - r75;omega)
   (by clear * - r76;omega)
   (by clear * - r78;omega)
   (by clear * - r80;omega)
   (by clear * - r85;omega)
   (by clear * - no;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx9:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let zdq14:ℤ:=((za)/2)
  exact uCjA (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zX) (x5:=zY) (x6:=za) (x7:=zd) (x8:=zdq1) (x9:=zdq14) (x10:=zdq5) (x11:=zg) (x12:=zg1) (x13:=zh) (x14:=zk) (x15:=zl) (x16:=zm) (x17:=zmx2) (x18:=zmx4) (x19:=zmx6) (x20:=zmx7) (x21:=zmx9) (x22:=zo) (x23:=zpi) (x24:=zs) (x25:=zth) (x26:=zy) (x27:=zyy) (x28:=zzd)
   om5
   om41
   om22
   om15
   om16
   om70
   om62
   om63
   om73
   om2
   om0
   r5
   (om50 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   (om83 r25)
   r28
   (om112 r37)
   (om64 r38)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om47 r48)
   (om11 r55)
   (om11 r56)
   (om13 r56)
   (om13 r60)
   (by clear * - r76;omega)
   (by clear * - r80;omega)
   (by clear * - r84;omega)
   (by clear * - r85;omega)
   (by clear * - no;omega)
   om69
 ·let zdq0:ℤ:=((za+1-1-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(min (zdq1) (zth-zm))
  let zmx4:ℤ:=(max (0) (zth-zdq1-za))
  let zdq5:ℤ:=((1+zmx4)/2)
  let zmx6:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx7:ℤ:=(max (za+3*1) (zmx6))
  let zmx8:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let zmx10:ℤ:=(if 0<zg then 1 else 0)
  let zmx11:ℤ:=(if 0<zg1 then 1 else 0)
  let zdq12:ℤ:=((zX)/4)
  let zdq13:ℤ:=((zU)/4)
  let zdq14:ℤ:=((za)/2)
  exact uCjB (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=za) (x8:=zd) (x9:=zdq0) (x10:=zdq1) (x11:=zdq12) (x12:=zdq13) (x13:=zdq14) (x14:=zdq5) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zl) (x20:=zm) (x21:=zmx10) (x22:=zmx11) (x23:=zmx2) (x24:=zmx3) (x25:=zmx4) (x26:=zmx6) (x27:=zmx7) (x28:=zmx8) (x29:=zo) (x30:=zpi) (x31:=zs) (x32:=zth) (x33:=zy) (x34:=zyy) (x35:=zzd)
   om250
   om276
   om30
   om5
   om41
   om43
   om22
   om54
   om51
   om44
   om33
   om28
   om15
   om16
   om81
   om70
   om80
   om62
   om97
   om89
   om63
   om107
   om67
   om35
   om42
   om45
   om31
   om31
   om2
   om0
   (om477 r4)
   r5
   (om50 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om59 r11)
   (om90 r12)
   r13
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om1 r19)
   (om101 r20)
   (om121 r21)
   (om17 r22)
   (om65 r23)
   (om12 r24)
   (om36 r25)
   r28
   (om104 r30)
   (om77 r30)
   r32
   (om254 r33)
   (om112 r37)
   (om64 r38)
   (om582 r39)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om53 r48)
   (om55 r48)
   (om47 r48)
   (om38 r54)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (by clear * - r59;omega)
   (om11 r60)
   (om13 r60)
   (om37 r64)
   (om37 r66)
   (by clear * - r75;omega)
   (by clear * - r76;omega)
   (by clear * - r78;omega)
   (by clear * - r80;omega)
   (by clear * - r84;omega)
   (by clear * - r85;omega)
   (by clear * - no;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om108
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om685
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

end ProximityPrize.SubmissionBinaryLower.uhf
