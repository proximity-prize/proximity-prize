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
private abbrev JA:=(uUi 0x54041580b4ec8041e4712)
private abbrev JB:=(uDh 0x4444020118806831)
private abbrev JC:=(uAd 0x1fc8d5f417c5c8f2f73a47a31688d91b04a94f13477766e)
private abbrev JD:=(uA 0xb34047)
private abbrev JE:=(uAd 0x1fc8d5e1761e5c8f2f73a47a31688d91b04a94f43477766e)
private abbrev JF:=(uA 0xad404b)
private abbrev JG:=(uBV 0x9d0ce10b75e80264a4c93f4f3d22600a2a)
private abbrev JH:=(uDQ 0xfd35e21210eb11e5e993423d18b44692d0852b71d3470209ea)
private abbrev JI:=(uAF 0x4024a8041100809a)
private abbrev JJ:=(uUi 0x3bb87db0a04c43e046035639)
private abbrev JK:=(uAB 0x4a4040c020743a22)
private abbrev JL:=(jU 4262665 0x3349787c44140135)
private abbrev JM:=(uK 0xb74045574040)
private abbrev JN:=(d 88 JM (jU 3150603 0x3872d0092961632766f2))
private abbrev JO:=(uP 0x485691fd0)
private abbrev JP:=(d 88 JM (jU 5247757 0xf873b7062d399b45c609793bcbccce))
private abbrev JQ:=(uP4 0x9acb0923208a33d003213abd32)
private abbrev JR:=(uFx 0x73e6c056fe2442a6dcf89b12)
private abbrev JS:=(d 7 (uQV 0x3f9c3be558474be32684f232811bc38ea3d90d628e985f7a1887408442ea) (s 3 9 27 0x41326c23048584211104d2058489e0f2727d32025211060d90ca241291272))
private abbrev JT:=(uBW 0x7f29549ebca4b91d414acb447a9168a53364294f2a3ac56e6e)
private abbrev JU:=(d 65 (d 16 (uCb 0x2684810e020c502042888a6486193686c1b1c) (uP 0x2b48aaa50)) JK)
private abbrev JV:=(d 16 (uCb 0x26868701062810214445320466193686c1b1c) (uP 0x2b48aaa50))
private abbrev JW:=(uCt 0x9740104802510880530a)
private abbrev JX:=(uA 0xa54053)
private abbrev JY:=(uK 0xad4045564040)
private abbrev JZ:=(uA 0xb8404c)
private abbrev Ja:=(uDh 0x4404020118e44e29)
private abbrev Jb:=(uAd 0x11bebcf7efaf8b91e5ee749f462d11b189b04a95312c73766e)
private abbrev Jc:=(uB 0x5150087)
private abbrev Jd:=(uKs 0xc6f7df5e2c8d5e0d0e05f442845393936793698c0cbdf84864136)
private abbrev Je:=(uHR 0x207004060a290a2241900a28882a142242)
private abbrev Jf:=(uGV 0x25d87076118244c110888241c482e1221b380a53829900983e72)
private abbrev Jg:=(uDr 0x1a6573c3f8ee2f9fcc15c6c5d7e9b80caf4f8e81327a)
private abbrev Jh:=(uGu 0x305e3bf3e4ea11c5d65a2687a5c172fd3480202f187b0d21327a)
private abbrev Ji:=(uKC 0x474a23842215111013852a)
private abbrev Jj:=(uAG 0x3efce5808a92a09ebe21974063e83dcba126a)
private abbrev Jk:=(jU 6359572 0x4117efc32e416c3cc7c47514dc74f4434b09)
private abbrev Jl:=(uKe 0x11b23cd80b44d0d1c5e033)
private abbrev Jm:=(uJU 0x63e21e6e217633a4e8e87a3e847c13)
private abbrev Jn:=(uLc 0x15b0e0f123048982211104838905c244367014a7a40260c9209872)
private abbrev Jo:=(uJ9 0x7b61c1f64609130442220907120b84886ce49e900983248288205272)
private abbrev Jp:=(uCt 0x9640104802510880570b)
private abbrev Jq:=(uA 0xa54056)
private abbrev Jr:=(uK 0xa54144594041)
private abbrev Js:=(uP 0x2248c1952)
private abbrev Jt:=(uA 0xac404e)
private abbrev Ju:=(uAk 0xab226010312f82717112794d4112)
private abbrev Jv:=(uDh 0x40c5a201008c7233)
private abbrev Jw:=(uMQ 0x2326fcfaf17c5c8f2f73a46d18b446c626c12a526268e6866e)
private abbrev Jx:=(uB 0x5050087)
private abbrev Jy:=(d 74 Jw (d 7 Jx (uKs 0xc537df5cf2c8d5e0d0e05b4428453939367936a8c0cbe784864136)))
private abbrev Jz:=(uEB 0xc242a0e0680c09019ac06031500116198f0282301a46282)
private abbrev J0:=(uIf 0x1353bc2f4fcecbf0dd2480393041457aff767a)
private abbrev J1:=(uAF 0x4b10280229048057)
private abbrev J2:=(jU 6427291 0x52fe1f87d88e984e993426922b0acbea74810998e18752243d05d0ea)
private abbrev J3:=(uHR 0x20b004060a29082241900a289832182242)
private abbrev J4:=(uBh 0x234dfbebc5f1723cbdce950f462d11b0f360952a6268e67e466e)
private abbrev J5:=(uJ9 0x19483b0cc1216108444123da40b0913d9c9f8da900830c7a884491272)
private abbrev J6:=(d 73 (uR7 0xb5dec014d3c048446228df1822) (uFy 0x27b5f3d5e305c9f3c35ca0a019a008afef072))
private abbrev J7:=(d 38 (uBv 0x40a1c020614a441243224355825052463122) (d 7 (uQW 0x1ffe443d611d2f8c9a15c7919408de3f51ebd0d628e185f90c43b9408442ea) (s 3 9 28 0x83b03246090b084222091ed2058489ece4fb6404a4020c1321947a241291272)))
private abbrev J8:=(uAm 0x3136e216e9de69e8b1eac7a577c91366e2a)
private abbrev J9:=(uD 0x17902d)
private abbrev JAA:=(uR 0x9240c02061522b8721)
private abbrev JAB:=(uAc 0x24e80411008092)
private abbrev JAC:=(d 64 JAA JAB)
private abbrev JAD:=(uZE 0xbf77cfa78befa3d748200e6a0018bf9)
private abbrev JAE:=(jU 5313166 0x4e596464114b67a006411ae5d31)
private abbrev JAF:=(uBc 0x60c49018020305244015414c241)
private abbrev JAG:=(uJo 0x159dfef0e0bc71e044c4009b97362cb0d2524dcf93f4c189b1)
private abbrev JAH:=(uDu 0x563cad7e4b9261d8c138d305313a518464783e57cc5d99e505079)
private abbrev JAI:=(uB 0x5190086)
private abbrev JAJ:=(d 78 (uK0 0x11fb7ec9b11d5e9a3421e8ca08de1c74215e93631c317cfe9) JAI)
private abbrev JAK:=(s 2 9 24 0x80b04c1216088844134816122783c9c0cafb094804181241284a71)
private abbrev JAL:=(jU 4229775 0x3c736050e7e40120049cf03)
private abbrev JAM:=(d 80 (uNm 0x2d7a305f4746c0453f424507e279c6921) (uQF 0x13ab637d7a5c8eaf35a4e12b9a6c20a4263c78a4523e3b7d42824d))
private abbrev JAN:=(uD 0x17902f)
private abbrev JAO:=(uK 0xa04045524040)
private abbrev JAP:=(uW 0x8c40c020615121808889a2)
private abbrev JAQ:=(uA 0xa84047)
private abbrev JAR:=(uOx 0x10c4060080c145b9480318441ce342)
private abbrev JAS:=(jU 4199053 0x3576665822a71c445d1b9f666)
private abbrev JAT:=(jU 4229647 0x74d8147764024180e7985)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV].getD i JA) (fun i=>[(uD),(uAA),((fun t=>jU (t%268435456) (t >>> 28))),(uNm),(uY1),(uEA),(uMK),(uJ),(uHh),(uWL),(uAm),(uNq),(uLc),(uDm),(uP6),(uMG),(uDx),(uAD),(uGl),(uAU),(uJV),(uCt),(uA6),(uU),(uAZ),(uK),(uE),(uYK),(uAB),(uKe),(uR5),(uAC),(uAk),(uEu),(uFx),(uAx),(uAG),(uN8),(uCw),(uIB),(uEH),(uSc),(uI4),(uOw),(uHU),(uUi),(uI),(uAV),(uA9),(uBi),(uUh),(uBV),(uKu),(uFl),(uGV),(uDa),(uQB),(uP3),(uNl),(uF1),(uCA)].getD i (uD)) (uD) 7 5 6
theorem uClG {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29:ℤ}
 (r0:0≤x21)
 (r1:bZIh x21 x20 x27)
 (r2:bZAg x21 x20 x27)
 (r3:bZBg x20 x10)
 (r4:bZAz x20 x10)
 (r5:0≤x22)
 (r6:bZGJ x22 x27 x10 x8)
 (r7:bZx x22 x27 x10 x8)
 (r8:bZBg x22 x13)
 (r9:0≤x23)
 (r10:bZGJ x23 x27 x10 x18)
 (r11:bZx x23 x27 x10 x18)
 (r12:bZBg x23 x14)
 (r13:bZAz x23 x14)
 (r14:bZAt x24 x16)
 (r15:bZAt x24 x17)
 (r16:bZAE x24 x16 x17)
 (r17:bZFC x3 x4 x15)
 (r18:bZDj x17 x11)
 (r19:bZAf x17 x11)
 (r20:bZDj x8 x12)
 (r21:bZAf x8 x12)
 (r22:0≤x8)
 (r23:0≤x18)
 (r24:bZCB x8 x18 x25 x28)
 (r25:bZAy x27 x25 x16)
 (r26:bZBM x27 x25 x16)
 (r27:0≤x20)
 (r28:bZAz x20 x27)
 (r29:bZAt x19 x21)
 (r30:bZDk x28)
 (r31:0≤1+(-1)*x0)
 (r32:bZEv x25 x9 x0)
 (r33:bZAy x2 x9 x17)
 (r34:bZBM x2 x9 x17)
 (r35:bZBO x27 x20 x10 x8 x3)
 (r36:bZCr x25 x16 x8 x3 x13 x2)
 (r37:0≤x17)
 (r38:bZEn x16 x20 x8 x2)
 (r39:0≤x29)
 (r40:bZCR x6 x25 x16 x19 x8 x3)
 (r41:bZBb x6 x25 x16 x19 x8 x3)
 (r42:bZBn x5 x25 x16 x4 x8 x3)
 (r43:bZB3 x5 x25 x16 x4 x8 x3)
 (r44:bZB9 x7 x25 x16 x29 x8 x3)
 (r45:bZAE x5 x7 x6)
 (r46:bZAE x6 x5 x7)
 (r47:bZPb x16 x3 x14 x1)
 (r48:bZIX x9 x24 x1)
 (r49:bZHW x3 x4 x15)
 (r50:bZE8 x11 x26)
 (r51:bZLV x19 x9 x12 x1 x26)
 (r52:bZV x11)
 (r53:bZV x9)
 (r54:bZV x12)
 (r55:bZa x0)
 (r56:bZV x3)
 (r57:bZBC x8 x12)
 (r58:bZa x14)
 (r59:bZBC x17 x11)
 (r60:bZa x13)
 (r61:bZAN x10)
 (r62:bZOH x22 x13)
 (r63:bZa x15)
 (r64:bZa x3)
 (r65:bZV x1)
 (r66:bZBK x2)
 (r67:bZAN x7)
 (r68:bZCi x2)
 (r69:bZDy x16)
 (r70:bZFc x16)
 (r71:bZBK x9)
 (r72:bZHX x24)
 (r73:(0≤-1+(-1)*x1+(-1)*x9+4*x15+(-1)*x20+x21+(-2)*x26∨0≤x1+x9+(-4)*x15+x20+(-1)*x21+2*x26))
 (r74:bZV x16)
 (r75:bZa x2)
 (r76:bZDy x1)
 (r77:bZAN x2)
 (r78:bZa x10)
 (r79:bZa x27)
 (r80:bZa x17)
 (r81:bZFf x25)
 (r82:bZJO x24)
 (r83:bZDg x9)
 (r84:bZKU x1)
 (r85:bZa x26)
 (r86:bZKU x16)
 (r87:bZBC x25 x9)
 (r88:(0≤-1+(-1)*x9+x16+x20+(-1)*x21+x25+(-1)*x27∨0≤x9+(-1)*x16+(-1)*x20+x21+(-1)*x25+x27))
 : False := by
 exact Gap74.uci (jYd x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29)
  (efAb jVCU (l (q (a jVcY jVX))) (l (o jVDB (q (a jVVo jVm)))) jVPA jVI1 jVCH (l (q (a (a (a jVO jVm) jVB) (v 8)))) (l (o jVDJ (q (a (a (a jVb jVX) jVD) jVA)))) jVcZ jVBy (l (q (a (a (a jVU jVm) jVB) jVZ))) (l (o jVCj (q (a (a (a jVR jVX) jVD) jVn)))) (l (q (a jVEy jVAi))) (l (q (a jVR jVAg))) (l (q (a jVp jVc))) (l (q (a jVp jVT))) (l (o (q (a jVf jVr)) (q (a jVf jVg)))) (l jVjf) (l (q (a jVT jVAD))) (l jVjg) jVLr jVKu jVBJ jVBo (l (q (a (a jVU2 jVCG) jVu))) (l (q (a (a jVX jV9) jVAn))) (l (q (a (a jVm jVv) jVAj))) jVB1 jVRZ jVNV jVKJ jVBh (l (q (a jVca (v 0)))) jVRy jVRz (l (o (q (a (a jVX jVl) jVD)) (q (a (a (a jVX jVl) jVA) jVAV)))) (l (q (a (a (a (a (a jV9 jVr) (v 8)) (v 3)) jVL) (v 2)))) jVB2 (l jVuK) jVCz (l (q (a (a (a (a (a jVAx jV9) jVAn) jVh) jVAE) jVBA))) (l (q (a (a (a (a (a jVAy jVv) jVAj) jVi) jVAJ) jVBC))) (l (q (a (a (a (a (a (v 5) jV9) jVAn) jVY) (v 8)) jVAr))) (l (q (a (a (a (a (a jVE jVv) jVAj) (v 4)) jVA) jVAV))) (l (q (a (a (a (a (a (v 7) jV9) jVr) jVw) (v 8)) (v 3)))) jVHW jVHX (l (q jVjh)) (l (q (a (a jVC jVBN) (v 1)))) (l jVji) (l jVjj) (l (q (a jVjk jVIz))) jVCb jVDy jVDM jVEs jVNA (l jVVp) jVEh jVjl jVCn jVLm (l (o (q (a jVH6 jVAT)) (q (a jVJ6 jVAf)))) jVEf jVHG jVL5 (l jVcb) (l jVUM) jVPT (l jVcc) (l (o (q jVcd) (q jVce))) (l jVVq) (l (o (q jVcT) (q jVVn))) (l (o (q (a (a (a (a (a jVKA jVC) jVDf) jVl) jVW) jVBp)) (q (a (a (a (a jVcf jVDj) jVS) jVx) jVBl)))) jVFa jVIL (l (o (q jVTv) (q jVTu))) (l jVVr) jVE6 (l jVac) jVJ5 (l (o (q (a (k 8) jV9)) (q (a jVCS jVv)))) (l (o (q (a jVBU jVp)) (q (a (k 4) jVf)))) (l (o (q (a (k 4) jVC)) (q (a jVBU (v 9))))) (l jVuL) (l jVbB) (l (o (q (a jVBm jVr)) (q (a (k 5) jVc)))) (l (o (q jVca) (q (a jVKr jVAF)))) (l (o (q (a (a (a (a (a jVDq jVc) jVS) jVx) jVv) jVm)) (q (a (a (a (a (a (v 9) jVr) jVl) jVW) jV9) jVX)))))
  (d 52 (uD 0x1398b3) (d 53 (uAA 0x94404025202036) (d 46 (d 54 (uD 0x17d035) (d 16 (d 55 (bKA 0x223381113602b6654031e2efb901849078381772167e740e322f413842dd7a00992932d0e9e7ac5c01454119bd6839fd35f0dda33e2f23e5f79e98f4716c476a37014b6e3de8c8c2384537839479d37a6a0490944212811020310303c5121024cdc16102198a0bd0efb7103ab90592391f0474022d5713624101fdd0abf070961b7085baf40132525bd3df02d4915040575a3a4fa6c05432454c30360d8269237182e001f4899457e158ffe4cb1304d8c82224b10f402ea9213afa8213b8b3f3a0719170304e10b75e80264a4cb3f4f3d62e00a2a090deb4f01d02ca1e1846090b08422209a40b0913d1c9f6da908830f1089224e41b19c68927d363d8648a98606c1b04d246e305c0002a44ca2bf0ac7efaf114b90592391f0474022d14f136241017dd0a873c13932c216ebd004c9493db69efac5d15040577a7e5a22dfd67c38b021ee05f78f0570ae0dd7257acd91342f4283217a378e1b13df3280445800a2309c04718664b8c1c23814c7e781ab4449f4d823d922a6181b06c13491b8c170004a91328afc2b1f9f2794232b882c4e10f4046a0265f103c3776781af4f86700208020c4818514c0a0c2248062ed966884130bdf968485fb541258029310f81183c6b60f0684e06e3c0600bb179ead6245a2c45b1e109e8200f9c7378c2ef66574c43d3bf782d028c90704217226c056fe80029df72030920d0642e4b) (d 35 (d 57 (d 58 (bKA 0x1e0103a950700818530490104890d561d4148c488228f8d0e75e6c056fe24423e5ddf8a120622e34120a0ca39924af569fa094ca399676846b8fc69e6bf2e2214016a0a215140d05e61f1707777937e3cbdfaec49e0057cf81e87c5432511e4021080404988028af9a8cb05a363a644220614d342150598d720720ec6123a42022d91088185299ce888147fc44e2e5a93a05656ad44949dd9c1030f79e53644220614a64404122498d220698f4169a93a0567f120012776e40b3be8a920105d52a380a6bd354202e20e0103a1d11020e7aa5f7453f8900093bb72049bf590280c4bf200535ebac2011dce015e080c67b15b644220614a67202020498d220698f0098a0104402022620092fd05b90c4a9062b621020411959a481c5be1f7af1f110a0093d082085450321743069c81a00804210080b40a2be1d3f03401008420101681457ad80c7e8e0cb905b30787c48e616205a63e10610a9109c2eed04a6121a2230b95dbf5f6fa3c5e9f675cc2278002d7c39e82453c748202322a1a0e01031289725910309f924a64787c9e2efa7d9da1402457f40a2251a1085d0c55e5d7cbbe3df8f2f9f66bb1278011bbe19f046276644f35f97110a00b50510a8a0642ec31bd78d1e30ba7ad34c504708205e7c3e411a5f33127b16f939bc442802d41442a341d0bdc7e1e3cc4de62f3d5e7284e2105dfd020894904c1730f99722c5cccc2a0f2a00b50410a8f07c2e5d) (d 11 JF (d 2 JR (uAx 0xa341c020614c1240412242568350563122)))) (bKA 0x2414194732cf56c1296a0b)) (bKA 0x11d059f9316a4d3f1cc5ca4748c3c3c0e60e60a69c8e71800514802001748a6096751c1cd8c85081575a92147e36e8c610220830204c80478104952edcf87662482aa795924ab538e0dde4b3df4fb29504cb909103cb4d764c1051de9f9e03859ded9ed58d384f51054824663e2b4cb7e499178100485c2f0b8de61316f898a1444d84068408a325857420867ff6a1f258029310f811810d6c1e0d09c6bcbb259efa7d94a83e848222359c498209b953bbf57e4fae2c5914a4c1890424ea367424d04d2f37659e8c560158b118c2438f5004947a4d77a0964f04a651ccb355a25))) (bKA 0x9388ce098428106020c54922090e4d240befc3b57a28ac010a4f79c20d02cc579d504c008224b8baf59456008527bce091a0598af3aa09c01048979e780e4c7e5a4094a301898242c21088822aa08550e61324c8441872814852720d36f1fac214082d48c54544484d4408c92d10103840f30383951f9882bbe10140284206bff8bdcb85c8e0b11982ee7e159c97783590005d7fc783ece830d3a3d6f1456008527bce3a0598af3aa425221046971b243f3cbacc6162319c7e1279c7835900626fef212e7c5969e9f9d1677a557ed819a0f91c93c0a414fb61cf89b17826cbcdbe742b63119045474a7a249005f0ac612c6c68630b0706189990cc2f7bcf8c79bb8beaf8bb4d487b0c326822152f473cd14d954ec18e3c7b331ee7c1f9be386f4c1b9e0bc2f1cb92f8c1832e86d69770e3f469b63e83dc3bb2d3a157e9a3ef9e479130150e478749c3ba0a114221005fb7f264e239ee485b5c1384e1785e19925f18172e400002663c7c8946e83abf892347018465d693094e094a61308612390445780b15843022ee9870818040c2924440884e491a440d31ebf11602b2787680484eedc817b7eba020180203051507200ae16612103b671040c0418aa8e7269204abe2f))) (bKA 0x363a0b3c370741020934b9e1e5e6178b0b4ba25ce29404f090049104d275354687024b9616464118b0b4ba25e72809e12009210047e7a235b9ca08126c8fe38bc617a8a6a46a70926ad866c90822efa9aa40ce13f1710b739d2759cf50128db7bd0b62611f5c109bc5610f985d3d4a82a4a4b0b648cbbf4fbd717d96c82ce7c50423e8a231046a29a91acd26ad866c90400838f44a8c3f18b885d8ce9395800b5820894703c1717d0350180e23))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩,⟨⟨r38,⟨r39,r40⟩⟩,⟨r41,⟨r42,r43⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r44,r45⟩,⟨r46,⟨r47,r48⟩⟩⟩,⟨⟨r49,⟨r50,r51⟩⟩,⟨r52,⟨r53,r54⟩⟩⟩⟩,⟨⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩⟩,⟨⟨⟨⟨r66,r67⟩,⟨r68,⟨r69,r70⟩⟩⟩,⟨⟨r71,⟨r72,r73⟩⟩,⟨r74,⟨r75,r76⟩⟩⟩⟩,⟨⟨⟨r77,⟨r78,r79⟩⟩,⟨r80,⟨r81,r82⟩⟩⟩,⟨⟨r83,⟨r84,r85⟩⟩,⟨r86,⟨r87,r88⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo].getD i JW) (fun i=>[(uD),(uKe),((fun t=>jU (t%268435456) (t >>> 28))),(uAA),(uL5),(uAC),(uKw),(uNm),(uB7),(uYK),(uFz),(uUj),(uAU),(uR),(uCt),(uEu),(uBw),(uA),(uGj),(uEA),(uBP),(uQV),(s 3 9 27),(uEt),(uSQ),(uAd),(uCG),(uCB),(uWd),(uQe),(uBk),(uDb),(uGW),(uCT),(uHe),(uKo),(uDm),(uNn),(uZE),(uMj),(uBh),(uCQ),(uR5),(uKh),(s 5 6 4),(uDX),(uUp),(uBV),(uBq),(uFl),(uIf),(uSK),(uCz),(uAV),(s 4 5 4),(uOB),(uAo),(uFg),(uHl),(uBW),(uEY),(uA9),(uAB),(uA4),(uMO),(uPj),(uMH),(uPl),(uU),(uSU),(uZe),(uMK),(uSD),(uJa),(uJW),(uBo),(uF4),(uYn),(uN6),(uAf),(uIi),(uDo),(uBm),(uF2),(uBi),(uAG),(uDC),(uBv),(uCy),(uDl)].getD i (uD)) (uD) 7 5 7
theorem uClH {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0≤x21)
 (r1:bZIh x21 x20 x29)
 (r2:bZAg x21 x20 x29)
 (r3:bZBg x20 x10)
 (r4:bZAz x20 x10)
 (r5:0≤x22)
 (r6:bZGJ x22 x29 x10 x8)
 (r7:bZx x22 x29 x10 x8)
 (r8:bZBg x22 x13)
 (r9:bZDS x16 x23)
 (r10:bZDW x17 x24)
 (r11:bZGJ x25 x29 x10 x18)
 (r12:bZx x25 x29 x10 x18)
 (r13:bZBg x25 x14)
 (r14:bZAt x26 x16)
 (r15:bZAt x26 x17)
 (r16:bZAE x26 x16 x17)
 (r17:bZFC x3 x4 x15)
 (r18:bZAf x17 x11)
 (r19:bZAf x8 x12)
 (r20:0≤x8)
 (r21:0≤x18)
 (r22:bZE2 x8 x18 x27 x30)
 (r23:bZCB x8 x18 x27 x30)
 (r24:bZAy x29 x27 x16)
 (r25:bZBM x29 x27 x16)
 (r26:0≤x20)
 (r27:bZAz x20 x29)
 (r28:bZAt x19 x21)
 (r29:bZDk x30)
 (r30:0≤1+(-1)*x0)
 (r31:bZCa x27 x9 x0)
 (r32:bZEv x27 x9 x0)
 (r33:bZAy x2 x9 x17)
 (r34:bZBM x2 x9 x17)
 (r35:bZBO x29 x20 x10 x8 x3)
 (r36:bZCr x27 x16 x8 x3 x13 x2)
 (r37:0≤x17)
 (r38:bZBf x30 x23)
 (r39:bZAt x30 x23)
 (r40:bZBf x0 x24)
 (r41:bZAt x0 x24)
 (r42:bZGb x16 x20 x8 x2)
 (r43:0≤x31)
 (r44:bZCR x6 x27 x16 x19 x8 x3)
 (r45:bZBb x6 x27 x16 x19 x8 x3)
 (r46:bZBn x5 x27 x16 x4 x8 x3)
 (r47:bZB3 x5 x27 x16 x4 x8 x3)
 (r48:bZB9 x7 x27 x16 x31 x8 x3)
 (r49:bZAE x5 x7 x6)
 (r50:bZAE x6 x5 x7)
 (r51:bZPb x16 x3 x14 x1)
 (r52:bZIX x9 x26 x1)
 (r53:bZHW x3 x4 x15)
 (r54:bZE8 x11 x28)
 (r55:bZLV x19 x9 x12 x1 x28)
 (r56:bZV x11)
 (r57:bZAN x2)
 (r58:bZV x12)
 (r59:bZBC x17 x11)
 (r60:bZV x1)
 (r61:bZV x16)
 (r62:bZa x9)
 (r63:bZa x0)
 (r64:bZDy x26)
 (r65:bZCi x2)
 (r66:bZa x15)
 (r67:bZa x28)
 (r68:bZa x12)
 (r69:bZFc x1)
 (r70:bZa x14)
 (r71:bZBK x9)
 (r72:bZa x3)
 (r73:bZHX x16)
 (r74:bZBC x8 x12)
 (r75:bZa x20)
 (r76:bZa x29)
 (r77:(0≤-1+x0+x9+x16+x20+(-1)*x21+(-1)*x29∨0≤(-1)*x0+(-1)*x9+(-1)*x16+(-1)*x20+x21+x29))
 (r78:bZa x13)
 (r79:bZDg x2)
 (r80:bZDA x10)
 (r81:bZC2 x20 x10)
 (r82:bZAN x15)
 (r83:bZV x9)
 (r84:bZa x11)
 (r85:bZAN x14)
 (r86:bZAN x16)
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 43 (b 21 (b 10 (b 5 jVuN (b 7 (b 6 jVCH (l (q jVuO))) (b 8 (l jVjm) (b 9 jVcZ (l jVcg))))) (b 15 (b 12 (b 11 (l jVch) (l jVuP)) (b 13 (l (o jVCX jVuQ)) (b 14 jVQZ (l (q (a jVs jVc)))))) (b 18 (b 16 (l (q (a jVs jVT))) (b 17 (l jVuR) (l jVjf))) (b 19 (l jVjg) (b 20 jVKu jVBJ))))) (b 32 (b 26 (b 23 (b 22 jVBo (l jVuS)) (b 24 (l jVuT) (b 25 (l (q (a jVTU jVAn))) (l (q (a jVZO jVAj)))))) (b 29 (b 27 jVB1 (b 28 (l jVjn) jVNV)) (b 30 jVLQ (b 31 jVBh jVJV)))) (b 37 (b 34 (b 33 jVZP jVRy) (b 35 jVRz (b 36 (l jVuU) (l jVuV)))) (b 40 (b 38 jVB2 (b 39 (l (q jVRQ)) (l (q (a jVy jVU))))) (b 41 jVVs (b 42 jVci (l jVcj))))))) (b 65 (b 54 (b 48 (b 45 (b 44 jVCl (l (q (a jVuW jVBA)))) (b 46 (l (q (a jVuX jVBC))) (b 47 (l jVuY) (l jVuZ)))) (b 51 (b 49 (l (q (a jVua (v 3)))) (b 50 jVHW jVHX)) (b 52 (l (q jVjh)) (b 53 (l jVub) (l jVji))))) (b 59 (b 56 (b 55 (l jVjo) (l (q (a jVjk jVJi)))) (b 57 jVCb (b 58 (l jVVr) jVDM))) (b 62 (b 60 jVjl (b 61 jVL5 jVFa)) (b 63 jVGX (b 64 jVEs (l jVuc)))))) (b 76 (b 70 (b 67 (b 66 jVPT jVEf) (b 68 (l jVcG) (b 69 jVCd (l jVck)))) (b 73 (b 71 jVEh (b 72 (l jVVq) jVHG)) (b 74 (l jVud) (b 75 (l jVVp) jVJg)))) (b 81 (b 78 (b 77 (l (o jVDX jVM6)) (l (o (q (a (a (a (a (a jVJw (v 9)) jVc) jVS) jVx) jVw)) (q (a (a (a (a (a jVj jVC) jVr) jVl) jVW) jVd))))) (b 79 jVCn (b 80 (l (o (q jVTa) (q jVTb))) (l jVue)))) (b 84 (b 82 (l jVuf) (b 83 jVGi jVDy)) (b 85 jVES (b 86 jVGb jVH4)))))))
  (d 56 (uD 0x149932) (d 16 (d 10 (d 57 JW (d 58 JX (d 2 (bKB 0xecf07d7c5d3cbe7aecc01e4c406f7e7c0e0fef5008749904842010122200a0eec4f8fd010306838040c2ae7244090df05093524838040c2a7064301111b440c0ce261951d153e6400246edc81213e2097d80ad3e6400246edc81409e2904851908824d14a63c88140be3063af9b015a7cc8843e26f447c481917c6c74940c620e01030ab95c69102817ca320c65f9b885d8ce939f800b3820894703c0bcd1b26fa1112c010228268067970d6f903c2b89961e1cd80ad3e64a46edd49054279828f3602b4f99291bb7204c4f9a10163e4b01b42034471320c8637203f485b9ce9391c52a4231b5af861007ec5df9fc97102cc670fc2679d4202d18f861106f010101232482844040b20a05e31899f3f6f09500091e860a225160e02e89cd80ad3e1e0012376e40a84f013882844040b20703ec830e712cc6b8aeb29804679aa642d5c2606024281282ecc148ac2d62400b726035604024240e82e31ce2598c638aeb29804679aa642d5c26060242a1302ecc14888c2d62400b726035604024260f02ea502b4f9900091b9753e40a81e39) (bKB 0x4d4b4c2309320c2e8f3e3ba9e77af0fe3faff7cbfa3776262000e97d0141007bdfaf8f8fbc9d07c77be3be2e9e5f3e3ebf1ebe8d76601e7a2037933c3d9828494a8620bce0742311d35effbfe9c05ef9b02b82b81faa4576ecd9932280a53468310bc0fc0fdf70e8c8a108e71ddefbe9b5848e884d47a04694a2a2e974db733bef8fc7ba0c0df331831fef5065c17bedd0799d3a5d17c80d5405eaf9e4fc3f909f974191ae361188a88f9efa812420683412846d61005c200c04909f84e67959be7f12c0051184e0338496783463b20c0a1de1670ba78797ac5e8eb20889795e61928a04c5f891dc54cb9c75e35d1aa081343764cc385382009490540bc23147460c07327076118242c2108882e902c244f279393ed90119008304c86592094893907a5ba1de7ff95611d2f8c9a17c8ca046f1e3a8f5e86b0470c2fc8621be042217507a578d7a0ee178fa7ee2f585fb5c5c5d7e015d3a6f79fa2a47a0a4a74068428240c1206e606065402166c1473034420989f9c0e3a64ad937e1cd08c85454062651f2cd90363f91184117efc32e416c3cc7c594349c74f44f090610a130a417a6fbe19602a1c8f0c83135c190508a10080174c3d216e86bb395636b5e5d65e2a07097806f5b0188f202f041101829381901430660c158f42080871239)))) (bKB 0xe808251830fde9c20b757a0be3d45c035065732787b809e5413a9e3591af3dbcc2ee319d2725c65c0464b420079eb96fa82853e111a71883b1bdf7d78b23578343818e4d10a114e3cd9e4da63032f5ce6121904d818048643f05cc91f3df5024840d0682508d44620b8401809211315852a3b12514f91f3f7fa602ed04703706e09d646eb274d2d62f8e0085c138175dab0e93f431df7d0e3211118423900f1183918751e5c3c8a0a314281682ef8c83058fb31c508eb166d29b7e0547a9f50a7c889100c424241682f47d318823514d48d7e4a5e824e0800ea6ee48ced381c273f3842dcae13401307a924d2e5e5e2b174541325e6630627ef7a7085bab89a00987a927ad065f2c5b178a82749c6c23125236df7e598c408844b09a01ca946823a29f1fa412a3f381c71cf0c2ef5749b043347b10a71bebd24140b412a1e64a5f047041672bc88008c68429a13ec3f482245d0a30731fc3178c2ef5749b0551ec429c6faf490502d04c87bd1d1e5828efc1a01cb0aef024281845088400b9120418083154ce1a066410b88adc903c83a18d0e020c553866410b88ac1312068ff10e020c552846408105115392064f70a3b)) (d 58 JX (d 10 (bKB 0x239320c13e53a9e77be1fc7f5fe3f5fe3a754a860e8bd629a31ef57df07e1fbfe5d078d7be469e5ec3636b71ab71c69c048acc4deae9e1a1b390570b8c42312a234109464a534e54550e172b7d11bc323c1e110d97a8a021a175fa8a809a35059038710e49c79fdd173c61e512f541ee9810010d0470799aa385e5d27a237864783c22272f51404345ebf51501346a0b6075b40a7533b1e03eff7e28e2e5e9e5e8e7f62a364cc1e8a4c4cae1e3ebd25e8387fe20bd6505009484d4107de727a803a8a90fefa3f4b8bc8f5c27ae5d192b3d9178aea9526f7a618a3c71e89c27989c93783f7bdfe1406e44dcf5ddc05e3c7c3cfc1c94c8ec44453c882c85f3838880000fc3c79c4324cfe3ebbe17a7e736fb749200e4c1697afe410f8213e83077ccaf1ba33ebcfdc2f4fc76e92401c4c12202bd7f71c7cfbd05cebc40fefc253fc5fa30ee8c8d04d07a97c33a7272876d28495f83075d1d4a26e28707ee7a64dc5da5ff59c5cbd3cbd1cdcd9c6c8484003c79c00815c3c7dbbd06ee3d33ec7a73dfd7623abe32684fd31694d2242c6a4ad956218e18bf4893e87507adfce072aff4f7ffafd711f2fa72743313d0b611d2929da9a41598f0e7a02120282924ed03948ce8900b992b19c3202b6e250cbcbf0ce77560cd9b4a495b7165cb821a3cc1142e6c17c204f81d41ab5e61f8a7c1f719ce9234f160bae2d700707cc0f90a09845c1734ef83ff3423630225736393640bb3e2627785e9f9d9be1ba490072608282f5fdecf41332fcc31d4032ce7fbe9f12e93c77af07f0fe27c4f8f3f29f8d2ea4a4201d5ca094441778f1f5f1f3ef27423b1e7fbf31713091d0f030f0f1ef075772600145202800333b3307073e32141d30f18351a118952703a7a804b5f97bec5d49234ae045508749bbb37f1a0e8265fe4b1df1bde32d507f02d041381346db7cc39938265dd0a3947bfefee9b053a8894be5f47988bae2e1d9188c6b471b29c7c467cb05a14d68435bcc95e618ea0196710f7cfc9600b440e0e488eac402e2054705092940a017c77efcc2e416c3cc7c55c90b030071e31fd0610a130a8171c3b0b4f0ca1d9808990ad78f005971a0815f0226c0569f300131007b9773e40c2ae51) (d 2 (d 60 Ji (jU 4231694 0x3a76e42f3a3a09310279fa)) (d 60 Ji (d 75 (uPl 0x17b3a76e42f3a3a080f10279fa) (d 76 (uA 0x806f5b) (d 83 (uU 0x94a21044520900928a) (d 35 (bKB 0xa8c831edc9db90ba26863e1b20787c03e240ec8ff6cb4f6f30bc84a828fe3720bc00fa641047f08c558345f1931ca11a5d3d1b60b9302879008312f5e4d414c6f5ad9696c6411660be80f90760ba640ec5e4fcf21814baa44891f22811710569230c3d01932c3c48375c8b81641bb5e30f877e9e533d8243a2309c065250c7530fc0128a4740a1352e1882e2f0e7e9726cd3034291184e0328f4316a5f004a1c8b40c1352c1982e35b2d2d8c822bd00be80f90760ba640f45e0f) (bKB 0x25061920c2312a094641442f1cd3f17cfc6c14970ba47f5d2115e9f1c9089b3d0554fce5455630bb59a16e9e3eb5d369865f213e1503f67870b0f5cb3f7efd85e3e342858ca3f5a079e9802804249d05b6399aa404f22292061493785262130818220271122092bf5b40a74429bfc4fdfffa705efad3a99f370a4379b0e4c58ba2f341fc001f83c83a2be3f254ef82fd8c366331a44f8074127c14e8e3f11e1908145f05f91823e341a47011318e2849adc3a4c57e7764075a1924a079b40faf47844c243f5384147d306a0ba7f0e3efff25808a92a09f7c435d53e83dd74282a092571f9cb011525413d7c432e80c5c283dcba126a096af13c60fbf5d956f7098ee3e1f1389c6794fb805520913d8fe39f64a0daa772c8f6306c207314947ceffe2678816b982e17079a317312808c2c909381f3100c0387071099e0f017628ad1d8fce7f7e1da700bd78780de06f0279711bf58285a6228608105e04f96164a0a6a612434382602e265b7dfa6631022112c268072a51a08eef1fa41323ec83105e8c42312a093b54462e54747f77446f0d1e1e110daf514044bafd45409a350594f9e6cf5efb179f1a3d58cbe03a47bd3429261d04b4bdce9f7df54115194a838f140f5f42009711a428261d0574795199f7edc73d588e984e99342687a2b0ad7d4e9020f30ea44a42687507343887cfceec80eb4324940f3681f5e8f088f21fa9c20a3e98350633f873efce5808a92a09ebe2197544d483dcba141504aa7b51f86fcf9f6f9c2f8f87c4e2719e53b701f482440987f1c7d92480d2777318361189504a72783908f36f7c2e406cf112161a43c97226e55070c91c8299bcc8b89a6fe7e080b28238e488902c188798b861a87f905533a543667e7bb100e9a0c489203d901fb4010620fca787f520b65f0e1ffa4b011525413ef886baa4c483dd74282a092576a333c3df9fc97102ec60783cca47b705c20168e1349f2e3bef86580a8723c0e446dd2a0a114201082e59)))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨r45,⟨r46,r47⟩⟩⟩,⟨⟨r48,⟨r49,r50⟩⟩,⟨r51,⟨r52,r53⟩⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨r56,⟨r57,r58⟩⟩⟩,⟨⟨r59,⟨r60,r61⟩⟩,⟨r62,⟨r63,r64⟩⟩⟩⟩⟩,⟨⟨⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩,⟨⟨r70,⟨r71,r72⟩⟩,⟨r73,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,⟨r79,r80⟩⟩⟩,⟨⟨r81,⟨r82,r83⟩⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKC:=tree85 d (fun i=>[Jp,Jq,Jr,Js,Jt,Ju,Jv,Jy,Jz,Jx,J0,Jw,J1,J2,J3,J4,J5,J6,J7,J8].getD i Jp) (fun i=>[(uD),((fun t=>jU (t%268435456) (t >>> 28))),(uKe),(uAA),(uZR),(uMI),(uJa),(uW),(uMJ),(uR),(uCt),(uGj),(uEu),(uYL),(uIU),(uAC),(uB7),(uDr),(uQV),(s 3 9 27),(uVz),(uMQ),(uHt),(uBP),(uaE),(uHl),(uKs),(uBc),(uGt),(s 5 6 4),(uIv),(uJW),(uDX),(uUp),(uBV),(s 4 5 4),(uAf),(uDm),(uDC),(uDY),(uA9),(uY2),(uEJ),(uGx),(uBq),(uGp),(uCD),(uKr),(uAI),(uG),(uPz),(uHk),(uDo),(uJc),(uKq),(uBr),(uNi),(uGw),(uAV),(uU),(uBk),(uP),(uAB),(uY5),(uIY),(uAG),(uOs),(uER),(uVY),(uDh),(uKi),(uDn),(uDk),(uAw),(uC9),(uDK),(uHe),(uDG),(uBj),(uC6),(uZF)].getD i (uD)) (uD) 7 5 7
theorem uClI {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:0≤x21)
 (r1:bZIh x21 x20 x29)
 (r2:bZAg x21 x20 x29)
 (r3:bZBg x20 x10)
 (r4:bZAz x20 x10)
 (r5:0≤x22)
 (r6:bZGJ x22 x29 x10 x8)
 (r7:bZx x22 x29 x10 x8)
 (r8:bZBg x22 x13)
 (r9:bZAz x22 x13)
 (r10:bZDS x16 x23)
 (r11:bZDW x17 x24)
 (r12:0≤x25)
 (r13:bZGJ x25 x29 x10 x18)
 (r14:bZx x25 x29 x10 x18)
 (r15:bZBg x25 x14)
 (r16:bZAt x26 x16)
 (r17:bZAt x26 x17)
 (r18:bZAE x26 x16 x17)
 (r19:bZFC x3 x4 x15)
 (r20:bZAf x17 x11)
 (r21:bZDj x8 x12)
 (r22:bZAf x8 x12)
 (r23:0≤x8)
 (r24:0≤x18)
 (r25:bZE2 x8 x18 x27 x30)
 (r26:bZCB x8 x18 x27 x30)
 (r27:bZAy x29 x27 x16)
 (r28:bZBM x29 x27 x16)
 (r29:0≤x20)
 (r30:bZAz x20 x29)
 (r31:bZAt x19 x21)
 (r32:bZDk x30)
 (r33:0≤1+(-1)*x0)
 (r34:bZCa x27 x9 x0)
 (r35:bZEv x27 x9 x0)
 (r36:bZAy x2 x9 x17)
 (r37:bZBM x2 x9 x17)
 (r38:bZBO x29 x20 x10 x8 x3)
 (r39:bZCr x27 x16 x8 x3 x13 x2)
 (r40:0≤x17)
 (r41:bZBf x30 x23)
 (r42:bZBf x0 x24)
 (r43:bZAt x0 x24)
 (r44:bZGb x16 x20 x8 x2)
 (r45:0≤x31)
 (r46:bZCR x6 x27 x16 x19 x8 x3)
 (r47:bZBb x6 x27 x16 x19 x8 x3)
 (r48:bZBn x5 x27 x16 x4 x8 x3)
 (r49:bZB3 x5 x27 x16 x4 x8 x3)
 (r50:bZB9 x7 x27 x16 x31 x8 x3)
 (r51:bZAE x5 x7 x6)
 (r52:bZAE x6 x5 x7)
 (r53:bZPb x16 x3 x14 x1)
 (r54:bZIX x9 x26 x1)
 (r55:bZHW x3 x4 x15)
 (r56:bZE8 x11 x28)
 (r57:bZLV x19 x9 x12 x1 x28)
 (r58:bZV x11)
 (r59:bZAN x2)
 (r60:bZa x14)
 (r61:bZV x12)
 (r62:bZV x1)
 (r63:bZa x4)
 (r64:bZBC x17 x11)
 (r65:bZV x16)
 (r66:bZa x9)
 (r67:bZDy x26)
 (r68:bZCi x2)
 (r69:bZa x15)
 (r70:bZFc x1)
 (r71:bZBK x9)
 (r72:bZHX x16)
 (r73:bZGS x9 x16 x20)
 (r74:bZa x13)
 (r75:bZDg x2)
 (r76:bZDA x10)
 (r77:bZBK x14)
 (r78:bZAN x15)
 (r79:bZDg x7)
 (r80:bZV x9)
 (r81:bZC2 x20 x10)
 (r82:bZDg x10)
 (r83:bZa x0)
 (r84:bZCi x16)
 (r85:bZa x11)
 : False := by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (b 43 (b 21 (b 10 (b 5 jVuN (b 7 (b 6 jVCH (l (q jVuO))) (b 8 (l jVjm) (b 9 jVcZ (l (q (a jVb jVAT))))))) (b 15 (b 12 (b 11 (l jVcg) (l jVch)) (b 13 jVBv (b 14 (l jVuP) (l (o jVCX jVuQ))))) (b 18 (b 16 jVQZ (b 17 (l (q (a jVs jVc))) (l (q (a jVs jVT))))) (b 19 (l jVuR) (b 20 (l jVjf) (l jVjg)))))) (b 32 (b 26 (b 23 (b 22 jVLr jVKu) (b 24 jVBJ (b 25 jVBo (l jVuS)))) (b 29 (b 27 (l jVuT) (b 28 (l (q (a jVTU jVAn))) (l (q (a jVZO jVAj))))) (b 30 jVB1 (b 31 (l jVjn) jVNV)))) (b 37 (b 34 (b 33 jVLQ jVBh) (b 35 jVJV (b 36 jVZP jVRy))) (b 40 (b 38 jVRz (b 39 (l jVuU) (l jVuV))) (b 41 jVB2 (b 42 (l (q jVRQ)) jVVs)))))) (b 64 (b 53 (b 48 (b 45 (b 44 jVci (l jVcj)) (b 46 jVCl (b 47 (l (q (a jVuW jVBA))) (l (q (a jVuX jVBC)))))) (b 50 (b 49 (l jVuY) (l jVuZ)) (b 51 (l (q (a jVua (v 3)))) (b 52 jVHW jVHX)))) (b 58 (b 55 (b 54 (l (q jVjh)) (l jVub)) (b 56 (l jVji) (b 57 (l jVjo) (l (q (a jVjk jVJi)))))) (b 61 (b 59 jVCb (b 60 (l jVVr) jVEh)) (b 62 jVDM (b 63 jVL5 (l jVi9)))))) (b 75 (b 69 (b 66 (b 65 jVjl jVFa) (b 67 jVGX (b 68 (l jVuc) jVPT))) (b 72 (b 70 jVEf (b 71 (l jVck) (l jVVq))) (b 73 (l jVud) (b 74 (l (o (q (a (a jVDq jVr) jVS)) (q (a jVcl jVl)))) jVCn)))) (b 80 (b 77 (b 76 (l (o (q jVTa) (q jVTb))) (l jVue)) (b 78 jVM7 (b 79 jVGi (l (o (q (a (k 4) jVF)) (q (a jVBU (v 7)))))))) (b 83 (b 81 jVDy (b 82 (l jVuf) (l (o (q jVcm) (q jVcn))))) (b 84 jVEs (b 85 (l jVaK) jVES)))))))
  (d 58 (uD 0x1459b4) (d 11 (d 2 (bKC 0x1d85249e9f0f8faba797cb5d9803c98815f1cf81c19c906c5a1601030ab10c547910283f8512f038f4f9c38750ba78c6209cee42561e8640d8ee483487815a5cc8843e1eabd14a6c481a1bc2917a7c7c7d5d3cbe5aecc9e0047ef4e39f3e07867681e3c5a72f3c7af8ebdf5a143102097ef38eb05012120ac0f66241afcceae216e70fc25f9d420b4ef960d0bf0105048749104842010126240a0af090d0108858040c2ac78440909f111518fab98bbe3cf2f96ba949e0008fdee7e7c1088f25168640c2ac4310c30cd0440b07e26305c7e172793e6878bcce7e5d4a4780023ebe38f8270de3a4112f979892c0149ab9cc8140be4a1ef979892c0149ab8dac8150bc4e30fcbeb13ce8e95000b982a13e6f7106850049e35eb820854503207c04ea0a110102e01c0fda1e0ad2e640024ee6d51902c0bf8f169cbcf1e3c7c75efad0a188104bf79c7582809098580785023b) (d 61 Jq (d 18 (bKC 0xed250b4190182962008150c183320840d9bed098f039deb8a88a591a28888a8c428be8a3a3a1481e99f1a5c989ce4a141a1ae472f5e2f11a5c8f2f11a8e22a33682361850c4d934a3c7482e33cac13e0e4533260a3c0fff233eb08e97c64d0a708517a5eea4fa02aac51c314e23ace33be17337507a4b9ffebe2fd711f2fa727434e2b6ae6e76245be894a8f0e23c8fa26262ba0ed07a63c7074a3732ec7f1ec2ef774214a28b48a792ebf3a62742d0525fa1944a86d7e3cd07c8545406260f91967c81b19caa9f7c273e407698f1e0730730535c8e73d9b0c052963c190760a6096076b874e645049090e09407c3bf7076302a0462c6c2cec153e04c4c8464d4c8e282a7920605bbc118a664c3a549e7d0a049081a0d04a11a9c2005c2014049091c272bd0efdc1d85840a8118b1b0b3b0527c0989920c8fc8e9c2c29c9d899dc905088527481213e1131e0722839990760648c1216108444164816122793c9c9f6c809480418264334904a449c83d27ccb31ffe443d611d2f8c9a16c8ca046f1e3a8f5e86b1470c2fc8621de04221750784b997dfa1b631044218208f202f8612a8fe5fae3a764a0a48f2314cc74c8c3ef9fa29462044a68a1f422f86267b9830c94805007959b07d83090dc030870241) (bKC 0x3b340e13ed3a9e77be1fc7f5fe3f5fdfa754a860e8bd629a32ef57df07e1fcfe5d078ebb5a4b31ae2b7da617080556b08637818090a04807bc0a0e452c3326444a4b545055074e3527c365fb3f9cfbe0bc302e1833604b103376932000d8af440981e1ca0d20edcf4be7dbcee0b478e2140f65200df21328641038ec5ee32978fc65786168e6262904e0980a404058b2a0104656223f2323e05d85883f6fe6118dc7e2f9f46cc970ba493d74843cde4f8e1e86e0e82b6de7a82717ee04740b759d271740d2f87a26916607b74e8266be8a929980a2bf3c7d482c4e11e80bc812d0a524969c21f170882c69e12a07d7f3f1533c0b8c30c33c12989c01406144b91e9053c1482f67ddf99f8f478c88230845980650881b65e02a2a8410884a4d9900c63e4084f0c1500a61c403caf95d0c408a1065d0f081853e0d1f7a6df0bd3e8f491705c93e5c90410dc39a523c82b5fcba15bf31b63c8a5a65a27c8c5d8f23caa18ede968295dcc031f9f89b34059cb1c915501b735858c07ffc8275bd897e77f9b3691e7172f4f05f1e8e0bedfc6c8484303d3cb0b088dc3c7dfbd078b3cc4e0fcf6f9af15588f2f4c9a1368c5a234891d494fe1f1c31fc389a242875074af8fb0d67c14c2e13c11e403f4514820a5c7c1eba7045e905aab94647e3f0c438c18f4840821030a7cd12dfbfbd1cd758c2b6cda52cf022133d83054e4400e54775cb18f1d8767817e2a7084a3aa7eff3956d829d643a6f37a5cfc8353021d188c731e410d364a72f19a0c063c32e09cd08e9fa9cfe704be0bf730582c7e3f19914fe303663a391c20191e9840ac5f25f99833e140a9c22ca125373c4822a75c0f48422902218eb1a805d220852f2fbfc104d60b9411451f424e4d7090f63cba4da18689b2420c127231a43402a3f14b0cc99281c292d3025b9bc962ea491a53022a843a4fdd9cf8d07412a2f258f9b83196a83d8168209c09a56dce61cc9c12a1e84bbfefee254d829d444a5f2fa3cc44d7170ec8c4635a38f94e3e234e582d0a6b42120fffa8b011525437886baa4c3d07bae7a85054121fe956a91fe7fc78b2e05f78f03f07e79723f3f64488417428110bcf4f0c8f7e6192b018ef3f7d861922865863d829d9305c1002a79e4eaf098e70255)))) (bKC 0x7aa004781c68152e82631046a29a91a8683d91b0c9c904008e878a586624144ca89a12dfbfbd1cd758c2b6cda52ce41044267b03d4e4400e54775cb18f1d8774002fc54e1127f88aa949c6bd8e64cdf8726e01d140870a74110500549236ac983279124184ee4191698e34060a1ac0703102082508452211c2201084220885041a4de585e53f044e091d3409c023401061b97bfc4124cef6e8eace5d5946d04c2e941cf293276eddb233c13cbf8fb8fc7f430b4731314822002d4c05201ec534d05232b111f313400d2e92c41f4af291614b08b0081853604d8a04e20484444882093ddb015a701790f20f90f7a2825c481c91e4f573f7e23de0bf7c7c19c33932f267166ee4c83ca48684c4be4c7bc3d39ca4a4080b3b3120726189b710b74ef25840130f524f4aef922690051504f1fcd4c22edc42dd3bc961004c3d493d683df2c5d200a2a0a2379b25111008046201c0cc108bc5f7d098d1904543a51e88747a368fd1e7151ac321902b89c8b40d2f19b885d8ce939d800b9820894703c07c5332c264a0742121fca4d789eb11d309d326848134e2b15afa91a74a3861d3c89487506d0fc1149024a301846091304422208920c8704898ce4543d4804e622814852720ee174af4922b94ca4240e2b37dfaa31045a89281bd35cc175d80554c0f22f577e8a4da0c5571facb011525413d3c432e80c5c483dcfa126a0960f940e8295e8f9befc49600b4cd109d07cfc7cf8dcd0410392272cba3208a5a740977407c8275cd83699044ffb9195bf3f8c97102ec60783cca47b305c2003f4f098377cf906580a8390f01c3c240a1170508a910880f7c514042c020783c22041f724314eb6ad2025ef116020c552746408105319412065e79221d044520900968b049df0a57)))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨r30,r31⟩⟩⟩⟩,⟨⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩,⟨⟨r37,⟨r38,r39⟩⟩,⟨r40,⟨r41,r42⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨r45,⟨r46,r47⟩⟩⟩,⟨⟨r48,r49⟩,⟨r50,⟨r51,r52⟩⟩⟩⟩,⟨⟨⟨r53,r54⟩,⟨r55,⟨r56,r57⟩⟩⟩,⟨⟨r58,⟨r59,r60⟩⟩,⟨r61,⟨r62,r63⟩⟩⟩⟩⟩,⟨⟨⟨⟨r64,r65⟩,⟨r66,⟨r67,r68⟩⟩⟩,⟨⟨r69,⟨r70,r71⟩⟩,⟨r72,⟨r73,r74⟩⟩⟩⟩,⟨⟨⟨r75,r76⟩,⟨r77,⟨r78,r79⟩⟩⟩,⟨⟨r80,⟨r81,r82⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[J9,JAC,JAD,JAE,JAB,JAF,JAG,JAH,JAI,JAJ,JAK,JAA,JAL,JAM].getD i J9) (fun i=>[(uD),((fun t=>jU (t%268435456) (t >>> 28))),(uCt),(uAA),(s 3 8 18),(uAF),(uYW),(uR),(uPi),(s 4 8 9),(uZO),(uZF),(uSO),(uIl),(uI),(uHe),(uHU),(uNo),(uYf),(uN6),(uGu),(uEJ),(uC1),(uFy),(uGj),(uC7),(uA),(uIa),(uCq),(uaz),(uMO),(uBc),(uYX),(uW),(uMJ),(uIU),(uNm),(uVh),(uIV),(s 4 7 20),(uGW),(uSD),(uP),(uWm),(uP6),(uIj),(uCk),(uZe),(uK9),(uNn),(uZG),(uKj)].getD i (uD)) (uD) 7 4 6
theorem uClJ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:0≤x20)
 (r1:bZAg x20 x19 x25)
 (r2:bZBg x19 x10)
 (r3:bZAz x19 x10)
 (r4:0≤x21)
 (r5:bZGJ x21 x25 x10 x8)
 (r6:bZx x21 x25 x10 x8)
 (r7:bZBg x21 x13)
 (r8:bZAt x22 x15)
 (r9:bZAE x22 x15 x16)
 (r10:bZFC x3 x4 x14)
 (r11:bZAf x16 x11)
 (r12:bZDj x8 x12)
 (r13:bZAf x8 x12)
 (r14:0≤x8)
 (r15:0≤1+x17)
 (r16:bZCB x8 x17 x23 x26)
 (r17:bZAy x25 x23 x15)
 (r18:bZBM x25 x23 x15)
 (r19:0≤x19)
 (r20:bZAz x19 x25)
 (r21:bZIx x18 x20)
 (r22:bZDk x26)
 (r23:0≤1+(-1)*x0)
 (r24:bZEv x23 x9 x0)
 (r25:bZAy x2 x9 x16)
 (r26:bZBM x2 x9 x16)
 (r27:bZCJ x25 x19 x10 x8 x3)
 (r28:bZCr x23 x15 x8 x3 x13 x2)
 (r29:0≤x16)
 (r30:bZEn x15 x19 x8 x2)
 (r31:0≤x27)
 (r32:bZCR x6 x23 x15 x18 x8 x3)
 (r33:bZBb x6 x23 x15 x18 x8 x3)
 (r34:bZBn x5 x23 x15 x4 x8 x3)
 (r35:bZB3 x5 x23 x15 x4 x8 x3)
 (r36:bZB9 x7 x23 x15 x27 x8 x3)
 (r37:bZFU x7 x23 x15 x27 x8 x3)
 (r38:bZAE x5 x7 x6)
 (r39:bZAE x6 x5 x7)
 (r40:bZIX x9 x22 x1)
 (r41:bZHW x3 x4 x14)
 (r42:bZE8 x11 x24)
 (r43:0≤-4+x18+(-2)*x9+(-2)*x12+(-2)*x1+(-3)*x24)
 (r44:bZV x11)
 (r45:bZV x12)
 (r46:bZFc x13)
 (r47:bZa x14)
 (r48:bZLM x7)
 (r49:bZV x1)
 (r50:(0≤-16+(-1)*x5∨0≤15+x5))
 (r51:bZV x15)
 (r52:bZa x2)
 (r53:bZa x9)
 (r54:bZEq x3)
 (r55:bZQC x6)
 (r56:bZDy x22)
 (r57:bZAN x14)
 (r58:bZFc x1)
 (r59:bZFc x15)
 (r60:bZEq x2)
 (r61:bZBK x9)
 (r62:bZMj x22)
 (r63:bZBC x16 x11)
 (r64:bZNw x9 x15)
 (r65:bZa x0)
 (r66:bZa x10)
 (r67:bZC2 x19 x10)
 (r68:bZFc x3)
 (r69:bZV x23)
 (r70:bZV x9)
 (r71:bZBK x2)
 (r72:bZAN x8)
 (r73:bZHX x4)
 (r74:bZV x14)
 (r75:bZAN x10)
 (r76:bZCi x2)
 (r77:bZAN x16)
 (r78:bZa x13)
 (r79:bZa x12)
 (r80:bZAN x15)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (efAT jVB1 (l jVug) jVR0 jVVt jVCU (l (q jVuh)) (l (o jVDB (q jVui))) (l jVjp) (l (q (a jVb jVM))) (l jVuj) jVRr (l (q (a jVHU jVAH))) jVLr jVKu jVBJ jVNX (l jVuk) (l jVul) (l jVum) jVBe (l (q (a jVi jVCG))) jVcp jVL6 jVBh (l jVjq) jVcq jVcr (l (o jVun (q jVuo))) (l (q (a jVup (v 2)))) jVCP (l jVcu) jVCR (l jVuq) (l jVur) (l jVus) (l jVut) (l jVuu) (l (q (a (a (a (a (a jVF jVU) jVM) jVX) jVA) jVP))) jVHW jVHX (l jVuv) jVRs jVVu (l (q jVuw)) jVCb jVDM (l (o (q (a jVAa jVk)) (q (a (k 2) jVL)))) jVEh (l (o (q (a jVCN jVF)) (q (a (k 6) (v 7))))) jVL5 (l (o (q (a jVFR jVE)) (q (a jVDv (v 5))))) jVEY jVIL jVGX jVjr (l (o (q (a jVF7 jVQ)) (q (a (k 17) (v 6))))) (l jVb3) jVGb (l jVck) (l jVjs) (l jVux) (l jVVq) (l (o (q (a jVBc jVb)) (q (a (k 7) jVO)))) (l jVuy) (l (o (q (a (v 9) jVM)) (q (a jVDq jVo)))) jVEs jVE6 (l (o (q (a jVF5 jVAG)) (q (a jVh jVAA)))) (l jVib) jVNY jVDy (l jVcb) (l jVcv) (l (o (q (a jVBE jVY)) (q jVNS))) jVCw jVLm jVPT jVH4 jVCn jVCd jVGi)
  (d 9 (d 44 (uD 0x1398ab) (d 39 (d 45 J9 (d 46 (bKD 0x28044d9a3d04b0bbcbe8429411621449a2baf9f64222f9abc98c02b11e1b78fc5802b3279407bc9a2224909624a07fc82848cc0540f7e14938e75d16b9cb90700a1830408a8d0701ec9998fdb8f98f9a88a009f83e60c15d9905213c80884040a2241227b43536371112751602b1f4336040146f38324770828740c020615233210487ee4e9d3ab3972171e260024673f20b8ddda01228f20108402024424140bbc0af4f8fc28b83debc7c442802472608215140c83d01912010440202481017978c04cb044244c08a22a26483e982885090460f202423c020614324263031202828542387210904f033480844040a40707e012b0340100842010148140b8fcd05821a3c799f6a2009000f9bc183084ca04a0ff91e2164c528251a38861105ca3c67f8305109960a01e31) (bKD 0x140226cbcf018994bfef97017be2c0ae8ae07ea915eb366448a0200a9a141105e07e07ea854444849008e88a0f4c94ffad27172f0b02ba2b9f2522bcb2b29090a0103252a0a20371f1f25054c243d77c2260652792d9bf1d50cc4b90fd009882849070360f0cd9d7fa13ece03bd09f3f03be8ef82bebe477efcf671188f00e973e0f03883bc15f04fd7c3e8f2390b3121d1581e3677faf27172f0f03fa3f82fa723fcf2b2909102f010005702f9f2707361db9d50c2e1bee3082c461134026944c0186f27a048021099bf0508fd0d192125390cf0e2e917e7bcc5c3e513445c041a22f9e01828c5478520f867a4d019aecc46020c7c2fc3c2e416ccc4e26406911e9830854884e0f8e6a62578abf0e416405382734c2459c8ec813105091960a01e99292c2b46949fbf6e05e2c3c2d2c152c6c642444384de389793f2a0a8221b33e61c16365ad5bd3975edd6a44a710a4ddd99732741404a442b07cd16aef942dcff194471b5af2e14834c7134f2f71b7391859390a0a03797c204976580879383c210501a960d41f8be732fba6a3a29241ec0231fa18a0a0210afef92882893a7605c50e152824a35004123189727ca048042e5b926852d5d4ec2ef145352355349810a29b2bafa82260858af74e38eb800d332c11535ee6c445d1ba6193141004a4c2a07af2eae1df7960b947144e84274d34514004a3450f2e9f504260866a7881439f86f87c5e61753944d1170106889f3c030618a910b01f1518d52c2b7bfb860b8c70c4d8226cb34524625c9b3c9f4821e8121727fe84973e710593afc6908d2272f202441f4bc73b2125292c2ce0b7ee1059c34c123e1942b89bf440fa3f08886289e0080c1491004c43839041d43bf18669fa8f89720b6664e24e5c5c41a38f1a26830850a85c0f6708215b54e82ce5f59910c5711597982444223fc036202b81077bc29a787be7c5c17850f0545024b1b3b04091e1b0b35e5f95054410d8deb03ff7d0e205880e2902468088b267901021199d58c77d2cac247484c89c04e651870f572723b3a0131d05092970c81e68a57))) (bKD 0x5a80440a1270308ebfd4fcb85ef8b5694dab36644820295a408725ebf578be32241884a683b07c3151910a687a72f8bc61778aaa4693804a237cf820a325221483e58544ece72169caa1a998902a927275e6c042283cf20d9513c01018292200aa0a6120836ff38b1f52a1faa6e17be152a22aacd89a093c27657afcfa106212950d41f00d880ae041dca468936e5a65103aa65552355343e8219a68a1ebb39f242e7bab68217))) (bKD 0x1008ac272d4e061e455e3b885b8d693ace5087811343dea14078439f7e0294d75c60baf1f961778eba6784796d000ca0670c2efac3443c2bcb9edf4bc5c42dc6b49c5dce37058f44deac5d0784d8f84cdf4b45c42dc6b49d670f85e1103de9c1044a48270782b404fd387818bc986c9fedfd234bc8f57deba654e629da2840dc7b08223ac79c5fa4e13c269ba1de1fa3f13c60bbc9ca619a284189a080133e5c96425bfc7e085020b5031535112135102324b44040e10cc0e0e547e220ae840500a0841408e8880f13efbfbe932d901d282652742274d38610154c106269de3a6490ceef0994d6881401357845e3c4c3629fb7ec9b11d5e9a3421f4c5a534810b1a10a56c59631c317cfe90d6df68e59990452d3aa19c61109a1175cb86210d9c7deebf41278bcbe1f04ba4b9593c92e165f3b90c061c1314381c271bc563f1f140a044af994d68814013575d1fef8e3602a49304c38604b92cf0f10508a1509c1e760f1e360159f80003c0002672f220ed3cf0d98a3270311cb6d268506172cf227278502222841ea3c31cb6d2a830b9230106320808a120451e74211cfcccbb0bc7e585de4f83db571730602230c2ef9f641464a4c2f07882ee75c0aae786c740003c0043eef883f37486b3e03551a7b1c4c2f40002101e8081180f8e5c4c10b25e6c1830b8f942dc9de2cc2313407237a850521049c82cf814c9ee144014006837202041c8fa6231cb608a5a75ca5d003208d72e9883f173c7ec58895c6b9c1f4c41100bde7040920c0681f24818040c293010e570e420b43c11398ab0180e49))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,r36⟩,⟨r37,⟨r38,r39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨r42,⟨r43,r44⟩⟩⟩,⟨⟨r45,r46⟩,⟨r47,⟨r48,r49⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨r53,r54⟩⟩⟩,⟨⟨r55,r56⟩,⟨r57,⟨r58,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨r60,r61⟩,⟨r62,⟨r63,r64⟩⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨r72,⟨r73,r74⟩⟩⟩,⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨r79,r80⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKE:=tree85 d (fun i=>[JAN,JAO,JAP,JAQ,JAR,JAS,JAT].getD i JAN) (fun i=>[(uD),(uAG),(uCD),(uCt),(uAB),((fun t=>jU (t%268435456) (t >>> 28))),(uKB),(uAC),(uIC),(s 4 8 9),(uAj),(uFx),(uOx),(uSr),(uBW),(uBH),(uDh),(uI),(uHm),(uSV),(uI4),(uJg),(uAm),(uDn),(uKq),(uL8),(uDa),(uZE),(uHR),(uBm),(uGt),(uIf),(uEL),(uAV),(uP),(uC8),(uDQ),(uBg),(uQe),(uMK)].getD i (uD)) (uD) 7 3 6
theorem uClK {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ}
 (r0:0≤x20)
 (r1:bZIh x20 x19 x25)
 (r2:bZAg x20 x19 x25)
 (r3:bZBg x19 x10)
 (r4:bZAz x19 x10)
 (r5:0≤x21)
 (r6:bZGJ x21 x25 x10 x8)
 (r7:bZx x21 x25 x10 x8)
 (r8:bZBg x21 x13)
 (r9:bZAz x21 x13)
 (r10:bZAt x22 x15)
 (r11:bZAt x22 x16)
 (r12:bZAE x22 x15 x16)
 (r13:bZFC x3 x4 x14)
 (r14:bZAf x16 x11)
 (r15:bZAf x8 x12)
 (r16:0≤x8)
 (r17:0≤1+x17)
 (r18:bZE2 x8 x17 x23 x26)
 (r19:bZCB x8 x17 x23 x26)
 (r20:bZAy x25 x23 x15)
 (r21:bZBM x25 x23 x15)
 (r22:0≤x19)
 (r23:bZAz x19 x25)
 (r24:bZIx x18 x20)
 (r25:bZDk x26)
 (r26:0≤1+(-1)*x0)
 (r27:bZEv x23 x9 x0)
 (r28:bZAy x2 x9 x16)
 (r29:bZBM x2 x9 x16)
 (r30:bZCJ x25 x19 x10 x8 x3)
 (r31:bZCr x23 x15 x8 x3 x13 x2)
 (r32:0≤x16)
 (r33:bZEn x15 x19 x8 x2)
 (r34:0≤x27)
 (r35:bZCR x6 x23 x15 x18 x8 x3)
 (r36:bZBb x6 x23 x15 x18 x8 x3)
 (r37:bZBn x5 x23 x15 x4 x8 x3)
 (r38:bZB3 x5 x23 x15 x4 x8 x3)
 (r39:bZB9 x7 x23 x15 x27 x8 x3)
 (r40:bZAE x5 x7 x6)
 (r41:bZAE x6 x5 x7)
 (r42:bZIX x9 x22 x1)
 (r43:bZHW x3 x4 x14)
 (r44:bZE8 x11 x24)
 (r45:0≤-4+x18+(-2)*x9+(-2)*x12+(-2)*x1+(-3)*x24)
 (r46:bZV x11)
 (r47:bZV x12)
 (r48:bZBC x16 x11)
 (r49:bZa x13)
 (r50:bZa x14)
 (r51:bZV x1)
 (r52:bZV x15)
 (r53:bZa x2)
 (r54:bZDy x22)
 (r55:bZAN x9)
 (r56:bZFc x15)
 (r57:bZHX x1)
 (r58:bZHX x22)
 (r59:bZCi x2)
 (r60:(0≤-1+(-1)*x9+x15+x19+(-1)*x20+x23+(-1)*x25∨0≤x9+(-1)*x15+(-1)*x19+x20+(-1)*x23+x25))
 (r61:bZa x0)
 (r62:bZa x10)
 (r63:bZBC x8 x12)
 (r64:bZV x23)
 (r65:bZAN x2)
 (r66:bZV x9)
 (r67:bZa x25)
 (r68:bZa x12)
 (r69:bZDy x3)
 : False := by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
  (efAI jVB1 (l (q (a jVcw jVv))) (l jVug) jVR0 jVVt jVCU (l (q jVuh)) (l (o jVDB (q jVui))) (l jVjp) (l (q (a jVx jVAT))) (l (q (a jVb jVM))) (l (q (a jVb jVc))) (l jVuj) jVRr (l (q (a jVHU jVAH))) jVKu jVBJ jVNX (l (q (a (a jVcx jVA2) jVs))) (l jVuk) (l jVul) (l jVum) jVBe (l (q (a jVi jVCG))) jVcp jVL6 jVBh (l jVjq) jVcq jVcr (l (o jVun (q jVuo))) (l (q (a jVup (v 2)))) jVCP (l jVcu) jVCR (l jVuq) (l jVur) (l jVus) (l jVut) (l jVuu) jVHW jVHX (l jVuv) jVRs jVVu (l (q jVuw)) jVCb jVDM (l jVuy) jVCn jVEh jVL5 jVEY jVIL (l jVb3) (l (o (q jVEj) (q jVIK))) (l jVjs) (l jVuz) (l (o (q jVcy) (q jVcz))) jVPT (l (o (q (a (a (a (a (a jVDq jVM) jVh) jVl) jVU) jV9)) (q (a (a (a (a (a (v 9) jVo) jVi) jVS) jVR) jVv)))) jVEs jVE6 (l jVVp) jVNY (l jVVr) jVDy jVOP jVCd (l jViZ))
  (d 12 (d 46 (uD 0x1358ae) (d 41 (bKE 0x5e6078043c620e26e3085bab401308a929a5cbcf58ba2a0816ed64501f88d93623abd326847a328237871d0857abb08e18bf3ea0bd5eff8b2d27172f0b02b82b9f2522bcb2b29090a0103252a2a20171f1f4e141da9de9f1fa020a121a20b8ef8aac247442621e804d294445c1eae5d199d3e82a4fb0561df287b05ca38a1f4213a69821009365e82e9f4e105a9784a653430211f02c880b40423c4017a062240100e810439017d54a8588167f18abdf8d70c1718e18f6093659a292312edf27e340a0acef5235be24b2b091d10988f404d2946c1eaeba333cfa0a41f149411e0f038ebe3c5f6e23d5fad1c884772326e3862e3bf3e222907e81ca484c3517b5f1c53623abeb464046e0c3612b157857cf8104fd0546f8e61824030489b980c11812994402803a67620e762c056ee24424e3dcf8a1205cbed64503cfcca05808a73a49a909888f1a52812078aecdc5739d2e1907009173a30a061151e0e8bda101213880884040a2301227b536301898080a03030c60a81428028141514941048476e70808740c02061512b89220507ee438e89d745c320e014b0a081151a0d8bdd10274e40888105130101bbb3c24acd9bc7c442802473208215140c0be02690108808122301013c024e06802010840202a8281f1bd409011270c30fc6c820004c1002c3048c20942e3e23384162308f404d2984410816ba8f9c41183c249) (bKE 0x3c2f023e4331070b9dd3b0b4e4d0d4c942a4b4d2ad994d1b49048cf6bf4042440ca86a7cc2e9e25415252585b02d44ba32fa7904c9f638a8743d85de29a91aa9a482402552f42ebe9c20a18f02c880b40423c80beaa542c40b3fa4f9be9108ab33a4eb39c60004bd089ede71048bf84a653430211f5484a17))) (bKE 0x17179e18148118a29a99e637105b8ce938de310bc61079ecc209f873fcfd95f6e23d5f26669266a9da74a0a381a94de1e0018f6fc7b78df6cb50793768888980562686a64025e64d6d58352fc9e023e32282142310757efc4ea9b11d5e9934254c229a7a3c49c08e18be7c894875063276adfbf94eb4dc47abe9c9d0c7d38b6539f41b09296d0d0c0478717f3ed0731f22fffab958476e464682688214d4b12c906822089192470617e76a0da3e4331a215404c5d08391fe114105d41952a44c2752063325b1020e21cc1cce6a3e442bf081501a1420a2474441794f3e998b2e1478f1248f832a747a801e014a93162478f2044c90690f424402011880662d0410e1d5efdc61388166318fc24f394221e98c01e5dca13e14c1cf98e8d80a92784c71815c749e63983c142265826178bde5e9c6338452d0e021e443040f4e972e5d27030c94905c2fc822138e278c177a3298668a1064d1400f3ef92d046ff5e58a71411b68cd3ab16102a1285020f2f7ccaa07212130b85f90442663c0e3abf1f2fabe35e7df586083e41e4927ebe9d34227e0a9eea4275f717b4535234534c6904310328b2cf4bbd049c40a32332188bd89a4acbd8bab8e2b217400461314a7579f4103be7afde2fb68d1ca23a60c08f083c489f4bdf23e82737b468e3471c17c2dc62214c6271e7d03089078482f3c0e2ef744d24754e39c346c346d324299e39cf3436195606012130c85e37c4442b1d902842a20a4232b95679049a40802428150bd0b6020480c14440382e5200c6110738d082273a1333f5e53c5f5d1eba4100735020c67d03adf5c6b8c1f4c411089df3040920c0685e988301062a20472302449a40bb5ca11358ae0180e45))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r35,r36⟩,⟨r37,r38⟩⟩,⟨⟨r39,r40⟩,⟨r41,r42⟩⟩⟩,⟨⟨⟨r43,r44⟩,⟨r45,r46⟩⟩,⟨⟨r47,r48⟩,⟨r49,⟨r50,r51⟩⟩⟩⟩⟩,⟨⟨⟨⟨r52,r53⟩,⟨r54,r55⟩⟩,⟨⟨r56,r57⟩,⟨r58,⟨r59,r60⟩⟩⟩⟩,⟨⟨⟨r61,r62⟩,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨r67,⟨r68,r69⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uBcS {zF zH zP zQ zR zT zU zY zZz za zb zd ze zg zg1 zh zi zl zm zo zsec zth zy zyy:ℤ} (st:uev ze zi zb zH)
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm≥0))
 (r10:bZP0 zm zth)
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
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r49:bZBh zU zZz zY)
 (r58:bZGv zg zi zR zth zm zh zP)
 (r59:bZOf zd zg zg1 zP)
 (r62:(((zR-zT)%8)=0))
 (r65:((zg1-(zg1%2))≤zsec))
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(3*zi))+(2*zP))+(3*zsec)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx6:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClG (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq7) (x15:=zdq9) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=zmx0) (x22:=zmx2) (x23:=zmx6) (x24:=zmx8) (x25:=zo) (x26:=zsec) (x27:=zth) (x28:=zy) (x29:=zyy)
   om41
   om43
   om22
   om30
   om5
   om33
   om28
   om15
   om16
   om151
   om144
   om131
   om132
   om201
   om123
   om142
   om113
   om39
   om2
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
   (om49 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r29
   (om190 r41)
   r42
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om46 r49)
   (om29 r49)
   (om133 r58)
   (om120 r59)
   (om48 r62)
   (om155 r65)
   (by clear * - no;omega)
   om6
   om8
   om6
   om18
   om8
   om69
   om339
   om69
   om130
   om259
   (by clear * -;omega)
   om109
   om18
   om8
   om119
   om98
   om134
   om248
   om261
   om119
   (by clear * -;omega)
   (by clear * -;omega)
   om8
   om18
   om248
   om98
   om117
   om18
   om18
   om387
   (by clear * -;omega)
   om174
   om479
   om18
   om479
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zmx5:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx6:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClH (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq7) (x15:=zdq9) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=zmx0) (x22:=zmx2) (x23:=zmx4) (x24:=zmx5) (x25:=zmx6) (x26:=zmx8) (x27:=zo) (x28:=zsec) (x29:=zth) (x30:=zy) (x31:=zyy)
   om41
   om43
   om22
   om30
   om5
   om33
   om28
   om15
   om16
   om45
   om42
   om144
   om131
   om132
   om123
   om142
   om113
   om39
   om0
   om0
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om49 r12)
   (om3 r14)
   (om14 r16)
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r29
   (om118 r30)
   (om104 r30)
   (om77 r30)
   (om102 r30)
   (om145 r41)
   r42
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om46 r49)
   (om29 r49)
   (om133 r58)
   (om120 r59)
   (om48 r62)
   (om155 r65)
   (by clear * - no;omega)
   om6
   om98
   om6
   om69
   om8
   om8
   om18
   om18
   om583
   om134
   om109
   om18
   om74
   om261
   om339
   om119
   om18
   om402
   om69
   om18
   om18
   (by clear * -;omega)
   om130
   om174
   om403
   om128
   om173
   om8
   om74
   (by clear * -;omega)
   om98
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zmx5:ℤ:=(if 0<zg1 then 1 else 0)
  let zmx6:ℤ:=(max (0) (zth-zdq1-zh-0))
  let zdq7:ℤ:=((1+zmx6)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClI (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq7) (x15:=zdq9) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zl) (x20:=zm) (x21:=zmx0) (x22:=zmx2) (x23:=zmx4) (x24:=zmx5) (x25:=zmx6) (x26:=zmx8) (x27:=zo) (x28:=zsec) (x29:=zth) (x30:=zy) (x31:=zyy)
   om41
   om43
   om22
   om30
   om5
   om33
   om28
   om15
   om16
   om81
   om45
   om42
   om151
   om144
   om131
   om132
   om123
   om142
   om113
   om39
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
   (om49 r12)
   (om3 r14)
   (om14 r16)
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om17 r22)
   r29
   (om118 r30)
   (om77 r30)
   (om102 r30)
   (om145 r41)
   r42
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om46 r49)
   (om29 r49)
   (om133 r58)
   (om120 r59)
   (om48 r62)
   (om155 r65)
   (by clear * - no;omega)
   om6
   om98
   om339
   om6
   om8
   om18
   om69
   om8
   om18
   om583
   om134
   om109
   om261
   om119
   om402
   om715
   om130
   om174
   om403
   (by clear * -;omega)
   om173
   om174
   om8
   om128
   om251
   om18
   om134
   om74
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClJ (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq9) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zl) (x19:=zm) (x20:=zmx0) (x21:=zmx2) (x22:=zmx8) (x23:=zo) (x24:=zsec) (x25:=zth) (x26:=zy) (x27:=zyy)
   om41
   om22
   om30
   om5
   om33
   om28
   om15
   om16
   om123
   om113
   om39
   om0
   om2
   om0
   r5
   (om50 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om90 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om101 r20)
   (om17 r22)
   r29
   (om129 r41)
   r42
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om46 r49)
   (om29 r49)
   (om120 r59)
   (om48 r62)
   (om155 r65)
   (by clear * - no;omega)
   om6
   om6
   (by clear * -;omega)
   om109
   om379
   om8
   (by clear * -;omega)
   om8
   om18
   om18
   om175
   (by clear * -;omega)
   om583
   om173
   om261
   om261
   om175
   om119
   (by clear * -;omega)
   om69
   (by clear * -;omega)
   om18
   om117
   om128
   om261
   om8
   om8
   om119
   om98
   om402
   om210
   om259
   om134
   om98
   om130
   om74
   om98
 ·let zmx0:ℤ:=(max (0) (2*zm-zth))
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (zth-zdq1-za))
  let zdq3:ℤ:=((1+zmx2)/2)
  let zmx8:ℤ:=(min (zg) (zg1))
  let zdq9:ℤ:=((zR-zT)/8)
  let zdq10:ℤ:=((zg1)/2)
  let zdq11:ℤ:=((za)/2)
  exact uClK (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq3) (x14:=zdq9) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zl) (x19:=zm) (x20:=zmx0) (x21:=zmx2) (x22:=zmx8) (x23:=zo) (x24:=zsec) (x25:=zth) (x26:=zy) (x27:=zyy)
   om41
   om43
   om22
   om30
   om5
   om33
   om28
   om15
   om16
   om81
   om123
   om142
   om113
   om39
   om0
   om0
   r5
   (om50 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (om10 r10)
   (om90 r12)
   (om3 r14)
   (om14 r16)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om101 r20)
   (om17 r22)
   r29
   (om129 r41)
   r42
   (om25 r45)
   (om26 r45)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om46 r49)
   (om29 r49)
   (om120 r59)
   (om48 r62)
   (om155 r65)
   (by clear * - no;omega)
   om6
   om6
   om69
   om130
   om109
   om8
   om8
   om18
   om583
   om98
   om261
   om402
   (by clear * -;omega)
   om134
   (by clear * -;omega)
   om18
   om117
   om69
   om8
   om98
   om8
   om18
   om74
   om248

end ProximityPrize.SubmissionBinaryLower.uhf
