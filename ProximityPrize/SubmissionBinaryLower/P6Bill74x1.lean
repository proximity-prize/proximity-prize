import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l{α:Type} := @RArray.leaf α
private abbrev b{α:Type} := @RArray.branch α
private abbrev q:=Formula.le (.num 0)
private abbrev o:=Formula.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev bk := @Gap74RePair.bkE
private abbrev _T{c:Context}{f:Formula}(h:Gap74RePair.tautAlt32 f=true:=by rfl):ubP.seen c f:=Gap74RePair.tautAlt32_sound h
open Gap74RePair.L
private abbrev _P{α:Type} := @Gap74RePair.b2 α
private abbrev _Q{α:Type} := @Gap74RePair.b4 α
private abbrev _B{α:Type} := @Gap74RePair.b8 α
private abbrev _W{α:Type} := @Gap74RePair.b16 α
private abbrev _d:=Gap74RePair.RTree.d
private abbrev _c:=Gap74RePair.RTree.c
private noncomputable def _gR:Nat:=0x620610ac1b00682690672670760e92d70c80f61af0ac2d808719d2ce0d820208c08b14f0e008e2cb2ca27e0650762d727f0660f705d19712e20420308006b07605b06903508e03408200e2b72d91c01430ca28d01d1be1000ac06a0720fc07a06c13d0aa28206c0fa28013905a0f306313028309406406d0f606d2450e70820c008d18400f0bc08d17b0060822101630580812052cc10d0d21050770602c71ce2c70c10f00ee0ed1990942d418f07d07c1b00ed10f05e19a0591b22d605c27f28b0f606c1390330c30010920700920320901852d105f08d07408d07f0730581152cd2cc0311100af07728b06505c00d2db2da2841ba27e0f62d506c0c60892d31960e80752d218f0731221751741602cf07c06e09e0740b817427f0c80f907a0300971bc06c0700b92c92c82d22d90b709f06d0ed0ad09a11f2d00f82830e90c11060cd
private noncomputable def _gT:Nat:=0x14c1506f0983003e13a0c0d7070468b0248521be3409f1a06f8bc368161082e0d70f86406055c828a4420cd2686904c3185a1882f4501e0648104040a28803143008aa8dc554682240c0d20e9288905741c8a0221520c85006852450124300df18a06820374182b8200de10a060982741a1a2361d5118488d8224461001e0c70d108814d4046116350851292105c2705c12029150020410904305421a2e1571e88f0c8278641c20b0c90984101c350381263e0821f8448885501a42605217138828588300c2a8182421b8698ad0344a89a070e11a84a0d027c1a1182b0cc1586181c35c2c138020c40d901058230761303809a008708cc55c40124281551a8860d8554701203740d048460e83086e23c260cf1606d0145306c11e2c30d1d86e0d4944461340408b012260204380619c290990106e83435c2a220390cb1b8a90383406e18030089158440e42703e120270c1008438b83640c11405097000608943243e13c4115e1d06c8104144e4160f148130698c45380e116510851f0600cc36c382063f1121406f8c82845e1b2031501c0ae85c220402985010d278701003846e1aa4710a0c108838304442a61f0912406e884520701340a0952204c8142544c1b40814f060ae0d054078136420df0a0410f4430a01124c090258428b03600213a0209c1a8438d430c2a21ada0c20986d82422c10132030cd5d04793858088182290a31b8510fc4503889c480a0248440203607a1a44a0df14049128314281ae2d2130986f12421c6889a15085190428cc3808213405098100ae86c2787a10e3010b22845374324761a07d0c3090481f42587c1b01c09d02066168540201340e0c22786582c344aa1185a0c20884895432cce2842a0822784599c440841b61a7d51d0490cc540741340c0ca6e8640002249c1ba2409e210438bc7547810a2d14b228a9068324cc22a4210b0086119855c081162408c22041048240864842809c1b8aa8ec280601b82b0930e842064218381c02d09707061864370061be02155098858382640028a150c31186a0d83405a1a4290871d08800c330761263c14d1704185c21c36284170a20ca270982144812a1c0dd088428e4220161301f2121906b07c454704c032083038458103042e21e0509e1aa060905400c19a2a0d2048468a856c181983a0d6198660a0310341182808e1484007026c24100001d12806e82822482224150c00e8870182200a1184f0d21806f0fc35c421383909c2406103833c8c11c450c31486a89021c5a1842a0ce228428ac3043c4a23d0e01b041838440821ba2009b0a8ad850554728a03a09c060880343045619e4e145161261190348e12a370941c84d82043c12102260831706b8a83186418834088090618bc90858296030c80a04b808284621403908d2684910424c64126310c21386b890d407a136200c81d8610b04483210a2e0de1da2689c268041b60d0c40e08e0b832c6a12c2015e110648b0320121821424c120498b82200412e150a1080698f03080a1ba180d81b8eb88875c421a4280800e84e848208461900a09b068608591344a13a0e0e0170648b457842422070881a8aa88025888104103501d86d9082201418c2b0c41684087d130201b6160861604d8743202412a380c9130a10a0535b4108350880d8aa0744084e1be2715e1e06d03423c941c21e0e01c06611030c561383b0d2130420c02743412e230dd1184c01056c3021e030d01486a02856c162280c0860d8510d0580421922f0841d0ae82c2405a18c390c9150600789082a1122a0941a84f8c842c1e204140c20c84986c2042612c221031206e850260021a0270a01b8a108423c8c126300c2110508d825c401262f0970b849094340961a42325322a0705830c541ac1944c0906493833c94102220dd0c86f10040846284240d61b84d86425838190150830289009c548081300f0850d06b028210302a6130de122280842582089a400c81c86a91020c501c21b40d08844034354301bc390980106e8742643c1c0470861984b8503408610c2e0880c04404052c0481c0810312862818200222ae01146198ea8884481a284150960f06e8542742c1924c0960c86a04c38c441c43e0dc2106a86c350624a6230c20a06f83052424186180c20b06a83c324561b6110c3120490c4200642922411c1b84c0882183418e190d4058ea8845482c1ac3540c1f88e0d44787a1003a0880a0440303502c13e1d102100710c0280622381f149100a58002200c13e1a1490e8668b028442294000e0128400d04242211004
private noncomputable def _zL:RArray Nat:=(b 16 (_W 0 0xd1252874aca1ab214aea420aac25e94463638a06949a37b44e8950cffb6c94ba4b53a5656c559324598a5adfd615484a1f6a42144360b2670ac 0x2837b8e2e74d63647131b4112d14992d6c2b7eac2a8dee5c5c814016808 0x18062e821b2d0a576c4b2a25299925e9406527949652393ff7cf8f80f48a 0x6172862e820e214c5a521b622898e1e6497aac9ae47c13b21c40e 0x3c480aee5c8ae79ce8a2b78ad62b39ea6eca2de8abfca4d156c46631e8aafc9083c58a 0xf115dcb915cdc59574915bc56b159db5c64f91e8e35376519152d1e7c53ff8d90b51e422754e 0x3c480ac65ce73a29ea6eca2de8abfca4d156c46631e8aafc9083c48a 0x5c5079430b286a371dd36c8a575512f7edfa5d13c2233ca 0x3c45631e6cb995749964553c96516d7193e6359152d1e5c53fb64642b0d8f21362748e 0x474663196c5694f13e595d0a693c7dad6270d5bd8a238f971b1a2640e 0x1f0963582380a7012d55158441e47e1bf22e2ce 0x6f7284c03086 0x28364b5262d91261d8dea426206 0x9a3267c03086 0x2c6c6532c5cb132c3c02146 0x2551e4c0d086) (_Q 16 0x5ff232c06086 0x617234c0b086 0x65325bc02086 0x68319fc32086))
private abbrev _e0:=(v 8)
private abbrev _e1:=(m (-1) (v 8))
private abbrev _e2:=(v 29)
private abbrev _e3:=(m (-1) (v 29))
private abbrev _e4:=(v 9)
private abbrev _e6:=(m (-1) (v 2))
private abbrev _e7:=(m (-1) (v 27))
private abbrev _e8:=(m (-1) (v 9))
private abbrev _e9:=(m (-1) (v 23))
private abbrev _e11:=(m (-1) (v 20))
private abbrev _e13:=(m (-1) (v 18))
private abbrev _e14:=(m (-1) (v 28))
private abbrev _e17:=(m (-2) (v 8))
private abbrev _e21:=(m (-1) (v 22))
private abbrev _e24:=(m (-1) (v 30))
private abbrev _e25:=(m (-1) (v 11))
private abbrev _e26:=(m (-1) (v 31))
private abbrev _e27:=(m (-1) (v 12))
private abbrev _e29:=(m (-1) (v 24))
private abbrev _e30:=(m (-1) (v 3))
private abbrev _e31:=(m (-1) (v 0))
private abbrev _e32:=(m 2 (v 21))
private abbrev _e33:=(m (-1) (v 26))
private abbrev _e34:=(m (-1) (v 19))
private abbrev _e39:=(m (-1) (v 32))
private abbrev _e41:=(m (-1) (v 4))
private abbrev _e42:=(m (-2) (v 2))
private abbrev _e46:=(m (-2) (v 21))
private abbrev _e47:=(m (-1) (v 5))
private abbrev _e49:=(m (-1) (v 13))
private abbrev _f3:=(o (q (a (v 4) (m (-1) (v 7)))) (q (a (v 4) (m (-1) (v 6)))))
private abbrev _f4:=(o (q _e29) (q (a (a _e29 (m 2 (v 23))) _e3)))
private abbrev _f5:=(q (a (a (k 1) (v 26)) (m (-2) (v 15))))
private abbrev _f6:=(q (a (a (k 1) _e1) (m 2 (v 16))))
private abbrev _f7:=(q (a (a (v 2) _e30) (m (-4) (v 17))))
private abbrev _f8:=(q (a (a (a (k 7) _e6) (v 3)) (m 8 (v 12))))
private abbrev _f9:=(q (a (a (v 18) _e39) (m (-8) (v 13))))
private abbrev _f10:=(q (a (a (a _e1 _e11) (m 2 (v 27))) (v 31)))
private abbrev _f11:=(q (a (a _e2 _e7) (m (-2) (v 18))))
private abbrev _f12:=(q (a (a _e3 (v 27)) (m 2 (v 18))))
private abbrev _f14:=(q (a (a (v 27) (m (-2) (v 9))) _e31))
private abbrev _f15:=(q (a (a _e7 (m 2 (v 9))) (v 0)))
private abbrev _f16:=(q (a (a (m (-1) (v 1)) _e4) (m 2 (v 19))))
private abbrev _f17:=(q (a (a (a (a (a _e7 _e13) _e0) (v 2)) (v 15)) (v 1)))
private abbrev _f18:=(q (a (a (a (a (a _e41 (v 27)) (m 2 (v 18))) (v 3)) _e1) _e42))
private abbrev _f19:=(q (a (a (a (a (a (v 7) _e7) _e13) _e39) _e0) (v 2)))
private abbrev _f23:=(q (a (a _e21 (m 2 (v 28))) _e7))
private abbrev _f24:=(q (a (a (a (a _e32 _e14) _e0) _e4) (v 30)))
private abbrev _f25:=(q (a (a (a (m 3 (v 21)) _e17) (m 8 (v 16))) (m 2 (v 30))))
private abbrev _f26:=(q (a (a _e6 (v 3)) (m 4 (v 17))))
private abbrev _f27:=(q (a (a (m (-2) (v 3)) (m (-8) (v 12))) (v 30)))
private abbrev _f28:=(q (a (a _e13 (v 32)) (m 8 (v 13))))
private abbrev _f29:=(o (q (a (k (-1)) (m (-1) (v 16)))) (q (v 16)))
private abbrev _f30:=(o (q _e8) (q (a (k (-1)) _e4)))
private abbrev _f33:=(o (q _e13) (q _e39))
private abbrev _f34:=(q (a (a (a (a (a (m 2 (v 6)) _e7) (m (-2) (v 18))) (v 22)) (m 2 (v 8))) (m 4 (v 2))))
private abbrev _f35:=(o (q (a (a (a (a (a (k 1) _e1) _e8) _e46) (v 28)) _e24)) (q (a (a (a (a (a (k (-2)) _e0) _e4) _e32) _e14) (v 30))))
private abbrev _f36:=(o (q _e47) (q (m (-1) (v 6))))
private abbrev _f37:=(q (a (a (k 1) _e31) (m 2 (v 2))))
private abbrev _f38:=(q (a (a (a (a (a (k 6) (m 2 (v 3))) _e41) (v 0)) (v 1)) (v 5)))
private abbrev _f39:=(q (a (a (a (a (a (a (a (k (-19)) (m (-4) (v 3))) _e0) (m 4 (v 0))) (m 2 (v 1))) _e49) (m (-2) (v 5))) (m (-12) (v 2))))
private abbrev _f40:=(q (a (a (m 2 (v 4)) _e1) _e49))
private abbrev _f41:=(q (a (a (v 13) (m (-2) (v 1))) _e8))
private noncomputable abbrev _sE:=Gap74RePair.stepEnc
private abbrev _pE:=Gap74RePair.presentEnc
private abbrev _eP := @Gap74RePair.encTree32_present
private abbrev _R := @Gap74RePair.rtreeFalse _gR _gT 108 _zL
private abbrev _uR:=Gap74RePair.uciRePair _gR _gT 108 _zL
private def u0z:RArray Formula:=(b 111 (efAx (l jVqM) jVhd jVTR (l (q (a jVTS jVd))) (l jVqN) jVBv (l (q (a (a jVZK jVG) (v 8)))) (l (o jVCX (q (a (a jVZL jVJ) jVA)))) jVQZ jVZM jVCT (l (q (a (a (a jVV jVw) jVG) (v 8)))) (l (o jVCv (q (a (a (a jVs jVd) jVJ) jVA)))) jVTT (l (q (a jVs jVAX))) (l (q (a (v 8) jVAn))) (l (q (a jVEe jVAj))) (l jVhe) (l jVqO) (l jVqP) (l jVqQ) jVBJ jVB1 (l (q (a (a (a (v 8) jVS) jVB3) jV1))) (l jVqR) (l (q (a jVTU jVAq))) (l (q (a jVZO jVA0))) jVQa jVQb jVKv jVCZ jVJV jVZP (l (q jVZQ)) jVZR (l (o (q (a jVLx jVJ)) jVqS)) (l (o (q (a jVLx jVJ)) jVqT)) (l jVqV) jVBo (l jVqW) (l (q jVhf)) (l (q jVhg)) (l (q (a jVqX jV7))) (l (q (a jVqY jV8))) (l (q (a jVqZ (v 2)))) jVDI jVDl jVDe jVCu jVhh jVZV jVZW (l jVhi) jVZX (l jVqa) (l (o jVC5 jVqb)) (l jVhj) jVZY (l jVqc) (l (q (a jVqd jVa))) (l (q jVqe)) (l (q (a (a (a (a (a jVGG jVb) jVAJ) jVC) jVTV) jVa))) (l (q (a jVqf jVBf))) (l jVhk) (l jVqg) (l jVqh) (l jVqi) jVFa jVDM (l (o (q (a jVH1 jVAH)) (q (a jVU jVAD)))) jVEh (l (o (q jVZa) (q jVZb))) (l jVZd) jVKw jVEf (l jVqj) (l jVZe) jVCn jVDy (l jVhl) (l jVqk) (l (o (q (a (k 38) jVp)) (q (a (k (-39)) jVf)))) (l (o (q (a (k 29) jVx)) (q (a jVIe jVW)))) (l (o (q (a jVC3 jVJ)) (q (a jVD2 jVG)))) (l jVTX) (l jVZf) (l (o (q (a jVLz jVP)) (q (a (k 31) (v 3))))) (l jVql) (l (o (q (a jVOb jVy)) (q (a (k 43) jVa)))) (l (o (q (a (k 16) jVJ)) (q (a jVFn jVG)))) jVKx (l (o (q (a jVEF jVJ)) (q (a jVE8 jVG)))) (l (o (q (a jVZg jVFZ)) (q (a (a (a jVBE (v 2)) jVP) jVGf)))) (l (o (q (a jVM2 jVy)) (q (a (k 49) jVa)))) (l (o (q (a (k 37) jVR)) (q (a jVL0 jVU)))) jVEI jVG5 (l jVTY) (l (o (q (a (k 67) jVE)) (q (a (k (-68)) (v 5))))) (l (o (q (a (k 51) jVz)) (q (a (k (-52)) jVu)))) (l jVqm) jVhO (l (o (q (a (a (a (a (a (a (a jVZh (v 8)) jVC) jVG) jVr) jVZ) jVX) jVw)) (q (a (a (a (a (a (a (a jVQd jVA) (v 9)) jVJ) jVc) jVn) jVm) jVd)))) (l (o (q (a (k 13) jVJ)) (q (a jVFm jVG)))) (l (o (q (a jVHP jVD)) (q (a (k 26) jVB)))) (l jVqn) (l jVTZ) (l (o (q (a (k 32) jVe)) (q (a jVH3 (v 1))))) (l jVQe) (l (o (q (a jVFS jVH)) (q (a jVEV (v 2))))) (l (o (q (a (k 49) jVe)) (q (a jVM2 (v 1)))))) (b 166 (b 138 (b 124 (b 117 (b 114 (b 112 (l (o (q (a (k 131) jVp)) (q (a (k (-132)) jVf)))) (b 113 (l (o (q (a (k 86) jVE)) (q (a (k (-87)) (v 5))))) (l (o (q (a jVEW jVn)) (q (a jVF8 jVZ)))))) (b 115 (l jVhm) (b 116 (l (o (q (a (a jVTa (v 3)) jVFZ)) (q (a (a jVTb jVP) jVGf)))) (l (o (q (a (a jVTc (v 3)) jVFZ)) (q (a (a jVTd jVP) jVGf))))))) (b 120 (b 118 (l (o (q (a (k 96) jVx)) (q (a (k (-97)) jVW)))) (b 119 (l (o (q (a (k (-48)) jVD)) (q (a (k 47) jVB)))) (l (o (q (a (k (-47)) jVD)) (q (a (k 46) jVB)))))) (b 122 (b 121 (l jVpw) jVGX) (b 123 (l jVqo) (l (o (q (a (k 48) jVJ)) (q (a (k (-49)) jVG)))))))) (b 131 (b 127 (b 125 (l (o (q (a (k (-128)) jVy)) (q (a (k 127) jVa)))) (b 126 jVH4 (l (o (q (a (k 49) jVJ)) (q (a jVM2 jVG)))))) (b 129 (b 128 (l (o (q (a (k 72) jVz)) (q (a (k (-73)) jVu)))) jVJX) (b 130 (l (o (q (a (k (-137)) jVy)) (q (a (k 136) jVa)))) (l (o (q (a (k 102) jVx)) (q (a (k (-103)) jVW))))))) (b 134 (b 132 (l jVQf) (b 133 (l (o (q (a (k 53) jVF)) (q (a (k (-54)) (v 7))))) (l jVpx))) (b 136 (b 135 (l (o (q (a (k 101) jVR)) (q (a (k (-102)) jVU)))) (l (o (q (a (k 25) jVn)) (q (a jVHu jVZ))))) (b 137 (l (o (q (a (k 26) jVn)) (q (a jVHP jVZ)))) (l (o (q (a jVM2 jVD)) (q (a (k 49) jVB))))))))) (b 152 (b 145 (b 141 (b 139 (l (o (q (a (k (-52)) jVD)) (q (a (k 51) jVB)))) (b 140 (l (o (q (a (k 101) jVE)) (q (a (k (-102)) (v 5))))) (l (o (q (a (k (-104)) jVP)) (q (a (k 103) (v 3))))))) (b 143 (b 142 (l (o (q (a (k (-51)) jVD)) (q (a (k 50) jVB)))) (l (o (q (a (k (-136)) jVy)) (q (a (k 135) jVa))))) (b 144 (l (o (q (a (k 105) jVx)) (q (a (k (-106)) jVW)))) (l (o (q (a jVTe jVFZ)) (q (a jVTf jVGf))))))) (b 148 (b 146 (l (o (q (a (k 78) jVz)) (q (a (k (-79)) jVu)))) (b 147 (l (o (q (a (k 52) jVJ)) (q (a (k (-53)) jVG)))) (l (o (q (a (k 53) jVJ)) (q (a (k (-54)) jVG)))))) (b 150 (b 149 (l jVZl) (l (o (q (a (k 128) jVE)) (q (a (k (-129)) (v 5)))))) (b 151 (l (o (q (a (k (-61)) jVD)) (q (a (k 60) jVB)))) (l jVZm))))) (b 159 (b 155 (b 153 (l (o (q (a (k 130) jVx)) (q (a (k (-131)) jVW)))) (b 154 (l (o (q (a (k (-168)) jVy)) (q (a (k 167) jVa)))) (l (o (q (a (k 23) jVg)) (q (a jVGY jVT)))))) (b 157 (b 156 (l (o (q (a (k (-138)) jVP)) (q (a (k 137) (v 3))))) (l (o (q (a (k 35) jVn)) (q (a jVKy jVZ))))) (b 158 (l (o (q (a (k (-174)) jVy)) (q (a (k 173) jVa)))) (l (o (q (a (k 97) jVz)) (q (a (k (-98)) jVu))))))) (b 162 (b 160 (l (o (q (a (k 4) jVk)) (q (a jVBU jVL)))) (b 161 (l (o (q (a (k (-80)) jVD)) (q (a (k 79) jVB)))) (l (o (q (a (k 240) jVb)) (q (a (k (-241)) jVO)))))) (b 164 (b 163 (l (o (q (a (k 120) jVz)) (q (a (k (-121)) jVu)))) (l (o (q (a (k 240) jVp)) (q (a (k (-241)) jVf))))) (b 165 (l (o (q (a (k 161) jVR)) (q (a (k (-162)) jVU)))) (l (o (q (a (k 40) jVi)) (q (a jVOc jVh)))))))))) (b 194 (b 180 (b 173 (b 169 (b 167 (l jVqp) (b 168 (l (o (q (a (k (-217)) jVy)) (q (a (k 216) jVa)))) (l (o (q (a (k 87) jVw)) (q (a (k (-88)) jVd)))))) (b 171 (b 170 (l (o (q (a (k 84) jVJ)) (q (a (k (-85)) jVG)))) (l jVZn)) (b 172 (l jVqq) (l (o (q (a (k 35) jVg)) (q (a jVKy jVT))))))) (b 176 (b 174 (l jVZo) (b 175 (l (o (q (a (k 224) jVE)) (q (a (k (-225)) (v 5))))) (l (o (q (a (k 225) jVx)) (q (a (k (-226)) jVW)))))) (b 178 (b 177 (l jVqr) (l (o (q (a (k 226) jVx)) (q (a (k (-227)) jVW))))) (b 179 (l (o (q (a (k 41) jVg)) (q (a jVJY jVT)))) (l (o (q (a (k (-57)) jVH)) (q (a (k 56) (v 2))))))))) (b 187 (b 183 (b 181 (l (o (q (a (k 42) jVg)) (q (a jVOd jVT)))) (b 182 (l (o (q (a (k 229) jVx)) (q (a (k (-230)) jVW)))) (l jVqs))) (b 185 (b 184 (l (o (q (a (k 57) jVi)) (q (a (k (-58)) jVh)))) (l (o (q (a (a (k (-51)) jVk) jVZ)) (q (a (a (k 50) jVL) jVn))))) (b 186 (l (o (q (a (k 348) jVp)) (q (a (k (-349)) jVf)))) (l (o (q (a (k 116) jVJ)) (q (a (k (-117)) jVG))))))) (b 190 (b 188 (l (o (q (a (k 175) jVz)) (q (a (k (-176)) jVu)))) (b 189 (l (o (q (a (k (-235)) jVP)) (q (a (k 234) (v 3))))) (l (o (q (a (k 351) jVp)) (q (a (k (-352)) jVf)))))) (b 192 (b 191 (l (o (q (a (k 176) jVz)) (q (a (k (-177)) jVu)))) (l (o (q (a (a (a jVHN jVP) jVAP) jVGh)) (q (a (a jVE5 jVAL) jVFb))))) (b 193 (l (o (q (a (k 58) jVi)) (q (a (k (-59)) jVh)))) (l (o (q (a (a (a (k 5) jVH) (v 3)) jVFZ)) (q (a (a (a jVBm (v 2)) jVP) jVGf))))))))) (b 208 (b 201 (b 197 (b 195 (l jVZp) (b 196 (l jVhn) (l (o (q (a (a (a (a (a (a (a jVj jVH) jVC) jVD) jVK) jVn) jVR) jVd)) (q (a (a (a (a (a (a (a jVJw (v 2)) (v 9)) jVB) jVq) jVZ) jVU) jVw)))))) (b 199 (b 198 (l jVqt) (l jVqu)) (b 200 (l jVho) (l jVTg)))) (b 204 (b 202 (l jVTh) (b 203 (l (o (q (a jVE8 jVD)) (q (a jVEF jVB)))) (l (o (q (a jVMw jVD)) (q (a (k 27) jVB)))))) (b 206 (b 205 (l (o (q (a (k 13) jVg)) (q (a jVFm jVT)))) (l (o (q (a (k 115) jVE)) (q (a (k (-116)) (v 5)))))) (b 207 (l jVYs) (l (o (q (a (k 25) jVg)) (q (a jVHu jVT)))))))) (b 215 (b 211 (b 209 jVGi (b 210 (l (o (q (a jVG6 jVAg)) (q (a jVv jVAi)))) (l (o (q (a (k 65) jVJ)) (q (a (k (-66)) jVG)))))) (b 213 (b 212 (l (o (q (a (k 29) jVg)) (q (a jVIe jVT)))) (l (o (q (a (k 147) jVE)) (q (a (k (-148)) (v 5)))))) (b 214 (l jVZr) (l (o (q (a (k 31) jVg)) (q (a jVLz jVT))))))) (b 218 (b 216 (l jVqv) (b 217 (l (o (q (a (k 179) jVE)) (q (a (k (-180)) (v 5))))) (l (o (q (a (k 16) jVN)) (q (a jVFn jVI)))))) (b 220 (b 219 (l (o (q (a (k 37) jVg)) (q (a jVL0 jVT)))) (l (o (q (a (k 97) jVJ)) (q (a (k (-98)) jVG))))) (b 221 jVhp (l (o (q (a (a jVZs jVr) jVU)) (q (a (a jVZt jVc) jVR))))))))))))
private noncomputable def u0z_e:RArray Gap74RePair.EncF:=Gap74RePair.encTree32 u0z
private theorem uCoh{c:Context}(h:_pE c (_sE false 55 u0z_e)):False :=
 _R (_c 0x8c7162a5c9ba39fecf0d9083a1ca) h (by decide+kernel)
private theorem uCoi{c:Context}(h:_pE c (_sE false 4 (_sE true 55 u0z_e))):False :=
 _R (_c 0x208c4f5e096ecd9721123d1ca) h (by decide+kernel)
private theorem uCoj{c:Context}(h:_pE c (_sE false 35 (_sE true 4 (_sE true 55 u0z_e)))):False :=
 _R (_c 0x104627af0118e80dd19b21123d20a) h (by decide+kernel)
private theorem uCok{c:Context}(h:_pE c (_sE false 46 (_sE false 48 (_sE true 35 (_sE true 4 (_sE true 55 u0z_e)))))):False :=
 _R (_c 0x1e22a1973189ebc040e878e80dd19b21123d2ca) h (by decide+kernel)
private theorem uCol{c:Context}(h:_pE c (_sE false 67 (_sE true 46 (_sE false 48 (_sE true 35 (_sE true 4 (_sE true 55 u0z_e))))))):False :=
 _R (_c 0x7476e415086) h (by decide+kernel)
private theorem uCom{c:Context}(h:_pE c (_sE false 68 (_sE true 67 (_sE true 46 (_sE false 48 (_sE true 35 (_sE true 4 (_sE true 55 u0z_e)))))))):False :=
 _R (_c 0x62cb5c1ca4b91d3c74b7992e42012dd9890811e922a34e) h (by decide+kernel)
private theorem uCon{c:Context}(h:_pE c (_sE false 69 (_sE true 68 (_sE true 67 (_sE true 46 (_sE false 48 (_sE true 35 (_sE true 4 (_sE true 55 u0z_e))))))))):False :=
 _R (_c 0x1dbc76b9047678f47630f861900ebedc9ba2a38eb6118c31983c72d2e5c53d639375bd1d5e351d4d69205922e0b90911e1a7090) h (by decide+kernel)
private theorem uCoo{c:Context}(h:_pE c (_sE true 69 (_sE true 68 (_sE true 67 (_sE true 46 (_sE false 48 (_sE true 35 (_sE true 4 (_sE true 55 u0z_e))))))))):False :=
 _R (_c 0xffe3fd9fa3fb88420c4255d247f34020f990400fdf248a8e6eada1d86e08ace3b41217a591fadb515fd69d356d1f9c7e31f7e39907359741201a3744a00549a0042310fa007a0c341217a591f6db515fc7d75a63990792da00373867c433dd147d31e47cf2e5b9c564d1f2d69c873597649006eada2286ea143e38f863df82418cf9c1ca6f0f763dbad22bd972dcf01ece5d9256dc740323f0dd129f10bc3d78f562bdad25cb738ac9b9acbb24803756d0dd51222519c2a84f0b400224d00191884a0286837a5972446331cc6a968a9e3d387858c00a804231003d0600088032310941340a0da8f1e3c582018cdd1038a3c38aa67ab7a39d88438c4e1038a7a881e0c01ba968efe2a7923d44780c1470907ce0e523bd9739eb8b9cbc152f90eef98c7bb1b21523d38a17989c11dccb91001e48bbb11f21023d0e91141290b4) h (by decide+kernel)
private theorem uCop{c:Context}(h:_pE c (_sE true 48 (_sE true 35 (_sE true 4 (_sE true 55 u0z_e))))):False :=
 _R (_c 0x3ecb5c1200cb9cf5e0a9792e42012dd9890811e9a562150cb91001e48bbb11f21023d0e91141090b8) h (by decide+kernel)
private theorem om275{a0 a1:ℤ}:bZAN (((a0-a1)/4)):=by omega
private theorem om380{a0 a1:ℤ}:bZDg (((a0-a1)/4)):=by omega
private theorem om450{a0 a1:ℤ}:bZBK (((a0-a1)/8)):=by omega
private theorem om552{a0 a1:ℤ}:bZDA (((a0-a1)/4)):=by omega
private theorem om553{a0 a1:ℤ}:bZDA (((a0-a1)/8)):=by omega
private theorem om554{a0 a1:ℤ}:bZEq (((a0-a1)/8)):=by omega
private theorem om650{a0:ℤ}:bZGD (((a0)/4)):=by omega
private theorem om653{a0 a1 a2 a3 a4:ℤ}(h:(((((((2*a0)-a1)+a2)+a3)+(6*0))+a4)>=0)):0<=2*a0+(-1)*a1+a2+a3+a4:=by omega
private theorem om654{a0 a1 a2:ℤ}(h:((((((3*a0)+(2*a1))-(4*(a1%2)))+(12*0))+(2*a2))>=0)):0<=3*a0+(-2)*a1+8*(((a1)/2))+2*a2:=by omega
private theorem om655{a0 a1 a2 a3:ℤ}(h:(((((((4*a0)-(1*a1))+(2*a2))-(1*(a2%2)))+(13*0))+(2*a3))>=0)):0<=4*a0+(-1)*a1+a2+2*(((a2)/2))+2*a3:=by omega
private theorem om656{a0 a1 a2:ℤ}(h:(((a0+a1)-((a0-a1)%8))<=a2)):0<=(-2)*a1+(-8)*(((a0-a1)/8))+a2:=by omega
private theorem om658{a0:ℤ}:bZO4 a0:=by omega
private theorem om660{a0:ℤ}:bZG7 (((1+a0)/2)):=by omega
private theorem om662{a0:ℤ}:bZP8 a0:=by omega
private theorem om663{a0:ℤ}:bZO5 a0:=by omega
private theorem om664{a0:ℤ}:bZQA a0:=by omega
private theorem om665{a0 a1:ℤ}:bZMz a0 a1 (((a0-a1)/8)):=by omega
private theorem om667{a0 a1:ℤ}:bZGs (((a0-a1)/4)):=by omega
private theorem om668{a0:ℤ}:bZQJ a0:=by omega
private theorem om669{a0:ℤ}:(0<=72+(-1)*a0\/0<=-73+a0):=by omega
private theorem om670{a0:ℤ}:bZPk a0:=by omega
private theorem om671{a0 a1:ℤ}:bZFf (((a0-a1)/8)):=by omega
private theorem om672{a0 a1:ℤ}:bZOo a0 a1 (((a0-a1)/8)):=by omega
private theorem om673{a0 a1:ℤ}:bZFQ (((a0-a1)/8)):=by omega
private theorem om674{a0:ℤ}:(0<=229+(-1)*a0\/0<=-230+a0):=by omega
private theorem om675{a0:ℤ}:bZQK a0:=by omega
private theorem om676{a0 a1:ℤ}:bZGd (((a0-a1)/4)):=by omega
private theorem om677{a0 a1:ℤ}:bZFb (((a0-a1)/8)):=by omega
private theorem om679{a0:ℤ}:bZQM a0:=by omega
private theorem om680{a0:ℤ}:(0<=99+(-1)*a0\/0<=-100+a0):=by omega
theorem uBcK{zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zs zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r14:(zy<=1))
 (r17:(zzd>=0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r22:bZDU zo zg za zR zth zm zQ)
 (r28:(zg>=0))
 (r37:bZMG zT zk zi)
 (r40:bZFe zo zg za zR zth zm ze zi zQ)
 (r44:bZGH zX zk zH za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r50:(((ze=1)/\(zi=0)/\(za=1)/\((zh%4)=0)/\(zh<(2*zm)))->(zm<=1)))
 (r54:bZE9 zg1 zzd)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (r59:((zs>0)->(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r65:(((((((2*zk)-zs)+za)+zd)+(6*zi))+zv)>=0))
 (r66:((((((3*zk)+(2*za))-(4*(za%2)))+(12*zi))+(2*zv))>=0))
 (r68:(((((((((3*zk)-(1*zl))+(1*za))-(1*zd))-(3*(za%2)))+(12*zi))+(1*zH))+(1*zv))>=0))
 (r69:(((((((4*zk)-(1*zl))+(2*za))-(1*(za%2)))+(13*zi))+(2*zv))>=0))
 (r74:(((zR-zT)%4)=0))
 (r75:((zX%4)=0))
 (r79:(((zR+zT)-((zR-zT)%8))<=zv))
 (r80:(((zg-zyy)%8)=0))
 :0<=(((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((za+0-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-0+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  have _pr:present (jYR zF zQ zR zT zU zX zY zZz za zd zdq0 zdq1 zdq11 zdq12 zdq4 zdq6 zdq8 zdq9 zg zg1 zh zk zl zm zmx2 zmx3 zmx5 zo zs zth zv zy zyy zzd) u0z:=(_6 (_8 om548 (_2 om30 om5) om43 (_2 om22 om33) om28 (_2 om15 om16) (_2 om81 om549) (_2 om550 om335)) (_8 om336 (_2 (show bZAz zmx5 zdq6 by clear*-;omega) om2) (_2 om0 om66) (_2 om165 om39) (om551 r4) (_2 r5 (om27 r6)) (_2 (om32 r7) (om7 r7)) (_2 (om4 r8) (om1 r8))) (_8 (om34 r11) (_2 (om49 r12) (om3 r14)) (_2 r17 (om9 r18)) (_2 (om20 r18) (om4 r19)) (om1 r19) (_2 (om58 r20) (om277 r20)) (_2 (om17 r22) r28) (_2 (om378 r40) (_L3 r44))) (_8 (_L5 r44) (_2 (om21 r46) (om23 r46)) (_2 (om19 r47) (om55 r48)) (_2 (om47 r48) (om46 r49)) (om29 r49) (_2 (om38 r54) (om11 r55)) (_2 (om13 r55) (om11 r56)) (_2 (om13 r56) (om92 r57))) (_8 (om149 r59) (_2 (om11 r60) (om13 r60)) (_2 (om150 r61) (om653 r65)) (_2 (om654 r66) (show 0<=3*zk+(-1)*zl+(-2)*za+(-1)*zd+6*zdq8+zv by clear*-r68;omega)) (om655 r69) (_2 (om84 r74) (om656 r79)) (_2 (om48 r80) (show 0<=-1+(-2)*zk+zs+(-1)*zd+(-2)*zdq8+(-1)*zv by clear*-no;omega)) (_2 om6 om210)) (_8 om128 (_2 om130 om251) (_2 _T om275) (_2 _T _T) om233 (_2 om109 om8) (_2 om379 om306) (_2 _T om657)) (_8 _T (_2 om134 om552) (_2 _T om658) (_2 _T om659) om450 (_2 om660 om661) (_2 _T _T) (_2 om74 om173)) (_8 om553 (_2 _T om662) (_2 om451 om452) (_2 _T _T) _T (_2 _T om174) (_2 om453 om450) (_2 _T om663)) (_8 _T (_2 om664 om306) om554 (_2 om665 _T) om666 (_2 _T _T) (_2 om667 om18) (_2 om668 _T)) (_8 _T (_2 om148 _T) (_2 om669 om252) (_2 _T om670) om671 (_2 _T _T) (_2 _T om454) (_2 om455 _T)) (_8 _T (_2 _T _T) (_2 _T _T) (_2 _T om672) _T (_2 _T _T) (_2 _T _T) (_2 _T om673)) (_8 _T (_2 _T _T) (_2 _T om555) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T om556)) (_8 _T (_2 _T _T) (_2 _T om553) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T _T)) (_8 _T (_2 om674 om674) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 om675 _T)) (_8 _T (_2 om554 _T) (_2 _T om557) (_2 om380 _T) _T (_2 _T _T) (_2 om676 _T) (_2 om677 _T)) (_8 _T (_2 om678 _T) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T _T)))
  exact(bk 55 uCoh (bk 4 uCoi (bk 35 uCoj (bk 48 (bk 46 uCok (bk 67 uCol (bk 68 uCom (bk 69 uCon uCoo)))) uCop)))) (_eP _pr)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq7:ℤ:=((zh)/4)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq10:ℤ:=((zX)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact _uR (jYQ zF zQ zR zT zU zX zY zZz za zd zdq0 zdq1 zdq10 zdq11 zdq12 zdq4 zdq6 zdq7 zdq8 zdq9 zg zg1 zh zk zl zm zmx2 zmx3 zmx5 zo zs zth zv zy zyy zzd) (b 109 (efAv (l (q (a (a jVJZ jV9) jVAA))) (l (q (a (a jVA jVv) jVAG))) (l (q (a jVGe jVAD))) (l (q (a jV9 jVAH))) (l (q (a (a jVV jVB8) jVt))) (l (o jVCv (q (a (a jVs jVCG) jV1)))) jVCR (l (q (a jVhq (v 8)))) (l (o jVDN (q (a (a jVY0 jVJ) jVA)))) (l (q (a jVEw jVAe))) jVC4 (l (q (a (a (a jVHQ jV1) jVG) (v 8)))) (l (o jVC5 (q (a (a (a jVHL jVt) jVJ) jVA)))) (l (q (a jVHQ jVAn))) (l (q (a jVz jVAj))) (l (q (a jVO jVCa))) (l (q (a jVM3 jVCm))) (l (q (a (v 8) jVAq))) (l (q (a jVEe jVA0))) (l (q (a jVEQ jVGH))) (l (q (a (v 5) jVEq))) (l (q (a (a (a (k 7) jVH) (v 3)) jVEk))) (l (q (a (a jVS jVAR) jVKz))) (l (o jVCX (o (q (a jVJZ jV9)) (q (a (a jVCp jVv) jVAG))))) jVBJ jVCH (l (q (a (a (a (v 8) jVO) jVCI) jV4))) (l (q (a (a (a jVA jVb) jVBu) jV0))) (l (q (a (a jVt jVw) jVA7))) (l (q (a (a jV1 jVd) jVBO))) (l (q (a jV9 jVCL))) jVM4 (l (q (a jVp jVV))) jVOf jVD7 jVZu (l jVqw) (l (q (a jVHJ jVA6))) (l (q (a jVGT jVBX))) (l (o jVqx (q (a (a (a jVt jV9) jVA) jV8)))) (l (o jVqx (q (a (a (a jV1 jVv) (v 8)) jV7)))) (l (q (a (a jVqy jVM) (v 1)))) (l (q (a (v 3) jVU))) (l (q (a (a jVqy jVc) (v 1)))) (l (q (a (a (a jVA8 jVR) jVAE) jVBB))) (l (q (a (a (a jVAv jVU) jVAJ) jVBi))) (l (q (a (a (a (a jVZG jVA7) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY jVd) jVBO) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jVw) jVl) jVAR) (v 8)) (v 2)))) (l (q (a (a (a (a (a jVF jVd) jVS) jVAC) jVA) jVH))) jVDI jVDl jVDe jVCu (l (o (q jVA) (o (q jVIn) (o (q (a jVDx jVCm)) (o (q (a jVGV jVCa)) (o (q (a jVO jVB8)) (q jVQg))))))) (l (o jVDB jVFD)) (l (q (a jVS jVx))) (l (q (a jVl jVW))) jVZH jVTP (l (q (a (a jVp jVBf) jVw))) (l (o jVEz (q (a (a jVf jVCE) jVd)))) jVTQ (l jVhr) (l (q (a (a (a (a (a (m 15 jVU) (m (-20) jVa)) jVAE) jVDt) jVBu) jVA0))) (l (q (a (a (a (a jVBD jVy) (v 8)) (v 9)) jV3))) (l (q (a (a (a jVIo jVAJ) jVH5) jVDg))) (l (q (a (a (a (a (a jVIo jVp) jVAJ) jVC) (m 6 jVZ)) jV3))) (l (q (a (a (a (a jVGI jVp) (v 8)) jVA0) jVDg))) (l (q (a jVE5 jVGj))) (l (q (a jVE jVDu))) (l (q (a (a jVAV jVIm) jV3))) (l (q (a (a jVl jVAC) jVIp))) (l (q (a (a (a (a (a jV2 jVA2) jVa) jVC) jVAq) jV5))) jVHp (l (o (q (a jVG6 jVAH)) (q (a jVv jVAD)))) (l (o (q jVZa) (q jVZb))) jVKx jVEf jVCn jVEh (l (o (q (a jVZv jVAX)) (q (a (a jVBc jVX) jVAe)))) (l (o jVDX jVM6)) jVJJ jVJ5 (l (o (q (a jVEV jVE)) (q (a jVFS (v 5))))) (l jVTh) (l (o (q (a (k 5) jVi)) (q (a jVBm jVh)))) (l (o (q (a (k 31) jV9)) (q (a jVLz jVv)))) jVGb (l jVQe) jVHz (l (o (q (a jVH6 jVCm)) (q (a jVJ6 jVCa)))) (l (o (q (a (k 33) jV1)) (q (a jVOg jVt)))) (l (o (q (a (k 29) jVJ)) (q (a jVIe jVG)))) (l jVqz) (l jVqp) (l (o (q (a (k 86) jVp)) (q (a (k (-87)) jVf)))) (l (o (q (a (k (-62)) jVP)) (q (a (k 61) (v 3))))) (l jVZw) (l jVZn) (l (o (q (a (k 35) jVJ)) (q (a jVKy jVG)))) (l (o (q (a (k 34) jVe)) (q (a jVJW (v 1))))) (l jVqm) (l jVq0) (l (o (q (a (a (a (k 6) jVH) (v 3)) jVEk)) (q (a (a (a jVCN (v 2)) jVP) jVIm)))) (l jVq1) (l (o (q (a (k (-75)) jVP)) (q (a (k 74) (v 3))))) (l (o (q (a (k 109) jVs)) (q (a (k (-110)) jVV))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 (l (o (q (a jVKy jVD)) (q (a (k 35) jVB)))) (b 111 (l (o (q (a jVEF jVx)) (q (a jVE8 jVW)))) jVM7)) (b 113 (l (o (q (a jVEV jVN)) (q (a jVFS jVI)))) (b 114 (l (o (q (a jVGY jVH)) (q (a (k 23) (v 2))))) (l jVTX)))) (b 118 (b 116 jVGX (b 117 (l (o (q (a (k 92) jVE)) (q (a (k (-93)) (v 5))))) (l (o (q (a (k 95) jVR)) (q (a (k (-96)) jVU)))))) (b 120 (b 119 (l jVq2) (l (o (q (a (a jVJ1 jVG) jVn)) (q (a (a jVGa jVJ) jVZ))))) (b 121 (l jVq3) jVG5)))) (b 129 (b 125 (b 123 jVhs (b 124 (l jVZr) (l jVhn))) (b 127 (b 126 (l (o (q (a (k 46) jVJ)) (q (a (k (-47)) jVG)))) (l jVq4)) (b 128 jVOh (l (o (q (a (k 32) jVN)) (q (a jVH3 jVI))))))) (b 132 (b 130 (l (o (q (a jVD3 jVk)) (q (a jVD4 jVL)))) (b 131 (l (o (q (a (k 23) jVi)) (q (a jVGY jVh)))) (l jVq5))) (b 134 (b 133 (l (o (q (a (k 28) jVi)) (q (a jVLg jVh)))) (l jVq6)) (b 135 (l (o (q (a (k 150) jVE)) (q (a (k (-151)) (v 5))))) (l (o (q (a (a jVC3 jVm) jVAX)) (q (a (a jVD2 jVX) jVAe))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (k (-77)) jVD)) (q (a (k 76) jVB)))) (b 138 (l (o (q (a (k 29) jVi)) (q (a jVIe jVh)))) jVht)) (b 141 (b 140 (l jVqv) (l (o (q (a (k 40) jVl)) (q (a jVOc jVS))))) (b 142 (l (o (q (a jVBm jVo)) (q (a (k 5) jVM)))) (l (o (q (a jVOc jVH)) (q (a (k 40) (v 2)))))))) (b 146 (b 144 jVOi (b 145 (l (o (q (a (a jVTa (v 3)) jVEk)) (q (a (a jVTb jVP) jVIm)))) (l (o (q (a (k 46) jVN)) (q (a (k (-47)) jVI)))))) (b 148 (b 147 (l (o (q (a (k 97) jVe)) (q (a (k (-98)) (v 1))))) (l (o (q (a (a jVTc (v 3)) jVEk)) (q (a (a jVTd jVP) jVIm))))) (b 149 (l (o (q (a jVTe jVEk)) (q (a jVTf jVIm)))) (l (o (q (a (a (a jVHV jVAf) jVh) jVR)) (q (a (a (a (v 3) jVAT) jVi) jVU)))))))) (b 157 (b 153 (b 151 (l (o (q (a (k 194) jVR)) (q (a (k (-195)) jVU)))) (b 152 (l (o (q (a (k (-195)) jVP)) (q (a (k 194) (v 3))))) (l (o (q (a (k 96) jVF)) (q (a (k (-97)) (v 7))))))) (b 155 (b 154 (l (o (q (a (k 48) jVx)) (q (a (k (-49)) jVW)))) (l jVq7)) (b 156 (l (o (q (a (k (-198)) jVP)) (q (a (k 197) (v 3))))) (l (o (q (a jVM2 jVH)) (q (a (k 49) (v 2)))))))) (b 160 (b 158 (l (o (q (a (k 99) jV1)) (q (a (k (-100)) jVt)))) (b 159 (l (o (q (a (k 49) jVx)) (q (a jVM2 jVW)))) jVhu)) (b 162 (b 161 (l jVq8) (l (o (q (a (k 20) jVk)) (q (a jVG2 jVL))))) (b 163 (l jVqs) (l jVq9))))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a (a (a (a (a (a jVHN (v 8)) jVI) jVAg) jVh) jVl) jVw)) (q (a (a (a (a (a (a jVH jVA) jVN) jVAi) jVi) jVS) jVd)))) (b 166 jVKw (l (o (q (a (k 30) jVN)) (q (a jVJ7 jVI)))))) (b 168 (l (o (q (a (k 64) jVJ)) (q (a (k (-65)) jVG)))) (b 169 (l jVrA) (l (o (q (a (k 93) jVJ)) (q (a (k (-94)) jVG))))))) (b 173 (b 171 (l (o (q (a (k 45) jVN)) (q (a (k (-46)) jVI)))) (b 172 (l jVrB) (l (o (q (a (k 35) jVi)) (q (a jVKy jVh)))))) (b 175 (b 174 (l jVrC) (l jVrD)) (b 176 (l (o (q (a (k 8) jVq)) (q (a jVCS jVK)))) (l (o (q (a (k 26) jVk)) (q (a jVHP jVL)))))))) (b 184 (b 180 (b 178 (l (o (q (a (k 75) jVN)) (q (a (k (-76)) jVI)))) (b 179 (l (o (q (a (k (-146)) jVD)) (q (a (k 145) jVB)))) (l (o (q (a (k 73) jVl)) (q (a (k (-74)) jVS)))))) (b 182 (b 181 (l (o (q (a (k 9) jVq)) (q (a jVDK jVK)))) (l (o (q (a (k 81) jVN)) (q (a (k (-82)) jVI))))) (b 183 (l (o (q (a (k 161) jVF)) (q (a (k (-162)) (v 7))))) (l (o (q (a (k 60) jVi)) (q (a (k (-61)) jVh))))))) (b 187 (b 185 (l (o (q (a (a (a (k 5) jVH) (v 3)) jVEk)) (q (a (a (a jVBm (v 2)) jVP) jVIm)))) (b 186 (l (o (q (a (k 166) jVJ)) (q (a (k (-167)) jVG)))) (l (o (q (a (a jVFo (m (-5) jVK)) jVS)) (q (a (a jVL (m 5 jVK)) jVl)))))) (b 189 (b 188 (l jVrE) (l (o (q (a jVMv jVCm)) (q (a jVKn jVCa))))) (b 190 (l (o (q (a (k 62) jVN)) (q (a (k (-63)) jVI)))) jVEI))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (a (k 47) jVi)) (q (a (k (-48)) jVh)))) (b 193 (l (o (q (a (k 69) jVN)) (q (a (k (-70)) jVI)))) (l (o (q (a (k 77) jVN)) (q (a (k (-78)) jVI)))))) (b 196 (b 195 (l (o (q (a (k 158) jVJ)) (q (a (k (-159)) jVG)))) (l (o (q (a jVD3 jVq)) (q (a jVD4 jVK))))) (b 197 (l (o (q (a (k 65) jVi)) (q (a (k (-66)) jVh)))) (l (o (q (a (k 32) jVk)) (q (a jVH3 jVL))))))) (b 201 (b 199 (l (o (q (a (k (-178)) jVD)) (q (a (k 177) jVB)))) (b 200 (l (o (q (a (k 91) jVl)) (q (a (k (-92)) jVS)))) jVhv)) (b 203 (b 202 (l (o (q (a (k 71) jVi)) (q (a (k (-72)) jVh)))) (l (o (q (a jVKy jVL)) (q (a (k 35) jVk))))) (b 204 (l (o (q (a (k (-499)) jV5)) (q (a (k 498) jV3)))) (l (o (q (a (k 388) jVE)) (q (a (k (-389)) (v 5))))))))) (b 212 (b 208 (b 206 (l (o (q (a (k 99) jVx)) (q (a (k (-100)) jVW)))) (b 207 (l (o (q (a (a (k (-88)) jVq) jVS)) (q (a (a (k 87) jVK) jVl)))) (l (o (q (a (k 592) jVp)) (q (a (k (-593)) jVf)))))) (b 210 (b 209 (l (o (q (a (k 204) jV1)) (q (a (k (-205)) jVt)))) (l (o (q (a (a (a (k (-192)) jVj) jVq) jVt)) (q (a (a (a (k 191) (v 0)) jVK) jV1))))) (b 211 (l (o (q (a (k (-402)) jVP)) (q (a (k 401) (v 3))))) (l (o (q (a (k 300) jVy)) (q (a (k (-301)) jVa))))))) (b 215 (b 213 (l (o (q (a (k 204) jVe)) (q (a (k (-205)) (v 1))))) (b 214 (l (o (q (a (a (a (a (k (-193)) (v 1)) jVq) jVS) jVx)) (q (a (a (a (a (k 192) jVe) jVK) jVl) jVW)))) (l (o (q (a (k 603) jVs)) (q (a (k (-604)) jVV)))))) (b 217 (b 216 (l (o (q (a (k (-102)) jVH)) (q (a (k 101) (v 2))))) (l (o (q (a (a (a (a (a jVHu jVH) jVi) jVU) jV9) jVX)) (q (a (a (a (a (a (k 25) (v 2)) jVh) jVR) jVv) jVm))))) (b 218 (l (o (q (a (a (a (a (a (a jVE7 jVG) jVL) jVK0) jVU) jV9) jVX)) (q (a (a (a (a (a (a jVEU jVJ) jVk) jVJ8) jVR) jVv) jVm)))) (l (o (q (a (a (k 1) jVAT) jVi)) (q (a (a jVAc jVAf) jVh)))))))))))) (_c 0x13098abab9a445a02b8eba98eb2eac2414887166fa4b3e49048f490f918209110643f82a10cbaae3e114ca4098b9e2e5901faacdbb2ba334bb22e3ee3b6a0bf9b5d52491113385cf172d755c7c0b8643d90ee439c29a5d9171f71db50521be657451248889940c05c316ac09086040baae3e086b4532c2219e6d16dc5bf16ee69764863dc76d41679f5d32a499724a47138315cdd8485f40485bf08861da45bf16ec8574c459f4166d214c84f16de79f6d4f3ebab97522872e83145b316bd01169dd94c45a3757b0b06425eab0365c92490c9149c718a2cb8b262d98b5e808b562d3bb2eaa622d1ed22c5cdbb2ba2423c0c9724a243045299c0806e18ae6ec2809087308b0641f8c3aca6282ebbaa8b3e2cd902f21b249243448489c28083b163c180862513098aba8b2e2c9ae2808b1e42906f349e2eac220ce6520bf6574482be5481e922f50e520da2613157573761209d015c75d4c75975610b16411a0ae8c0be7c93c90e65c6091c3406a18ae6903e2ea2161f51edd2336492486494320c5206c5d442c3ea3dba466c92490c8286618a2ea2d47b748cd9249218c509c184c51750581b2e4924862940508931480b40531201e0786c92200e50f4) (_6 (_8 om278 (_2 om381 om30) om5 (_2 om43 om22) om33 (_2 om28 om15) (_2 om16 om172) (_2 om209 om162)) (_8 om163 (_2 om334 om31) (_2 om111 om2) (_2 om0 om66) om31 (_2 om165 om39) (_2 (om382 r4) r5) (_2 (om27 r6) (om32 r7))) (_8 (om7 r7) (_2 (om4 r8) (om1 r8)) (om10 r10) (_2 (om34 r11) (om49 r12)) (om3 r14) (_2 r17 (om9 r18)) (_2 (om20 r18) (om4 r19)) (_2 (om1 r19) (om58 r20))) (_8 (om277 r20) (_2 (om17 r22) (om61 r37)) (_2 (om164 r40) (_L3 r44)) (_2 (_L5 r44) (om21 r46)) (om23 r46) (_2 (om19 r47) (om68 r47)) (_2 (om55 r48) (om47 r48)) (_2 (om46 r49) (om29 r49))) (_8 (show (0<=(-1)*za\/(0<=-2+za\/(0<=-1+(-1)*zh+4*zdq7\/(0<=-1+zh+(-4)*zdq7\/(0<=zh+(-2)*zm\/0<=1+(-1)*zm))))) by clear*-r50;omega) (_2 (om38 r54) (om11 r55)) (om13 r55) (_2 (om11 r56) (om13 r56)) (om92 r57) (_2 (om149 r59) (om11 r60)) (_2 (om13 r60) (om150 r61)) (_2 (om653 r65) (om654 r66))) (_8 (show 0<=3*zk+(-1)*zl+(-2)*za+(-1)*zd+6*zdq8+zv by clear*-r68;omega) (_2 (om655 r69) (om84 r74)) (_2 (om37 r75) (om656 r79)) (_2 (om48 r80) (show 0<=-1+(-2)*zk+zs+(-1)*zd+(-2)*zdq8+(-1)*zv by clear*-no;omega)) om6 (_2 om128 om251) (_2 om234 om130) (_2 om109 om109)) (_8 _T (_2 om18 om74) (_2 om108 om337) (_2 _T om552) om456 (_2 om173 om450) (_2 om146 _T) (_2 om558 _T)) (_8 _T (_2 om650 om664) (_2 _T _T) (_2 om553 _T) om451 (_2 om451 om452) (_2 _T om676) (_2 _T _T)) (_8 _T (_2 om279 om450) _T (_2 _T om134) om18 (_2 om679 _T) (_2 om671 _T) (_2 om380 om173)) (_8 _T (_2 _T om554) (_2 _T om667) (_2 _T _T) om677 (_2 _T _T) (_2 _T _T) (_2 _T _T)) (_8 _T (_2 _T _T) (_2 _T om556) (_2 _T _T) om553 (_2 om665 _T) (_2 _T _T) (_2 om672 _T)) (_8 _T (_2 _T om666) (_2 om668 _T) (_2 _T _T) om680 (_2 om663 om681) (_2 _T _T) (_2 om674 om554)) (_8 _T (_2 om208 _T) _T (_2 om673 _T) _T (_2 _T _T) (_2 _T _T) (_2 om671 _T)) (_8 _T (_2 _T _T) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T om253) (_2 _T om682)) (_8 _T (_2 _T _T) (_2 _T om677) (_2 _T _T) _T (_2 _T om673) (_2 _T _T) (_2 _T _T)) (_8 om680 (_2 _T _T) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T _T))) (by decide+kernel)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq10:ℤ:=((zX)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact _uR (jYR zF zQ zR zT zU zX zY zZz za zd zdq1 zdq10 zdq11 zdq12 zdq4 zdq6 zdq8 zdq9 zg zg1 zh zk zl zm zmx2 zmx3 zmx5 zo zs zth zv zy zyy zzd) (efAV (l jVhw) jVB5 (l jVqN) jVBv (l (q (a (a jVZK jVB) (v 8)))) (l (o jVCX (q (a (a jVZL jVD) jVA)))) jVQZ jVZM jVCT (l (q (a (a (a jVFr jVw) jVB) (v 8)))) (l (o jVCv (q (a (a (a jVEg jVd) jVD) jVA)))) jVTT (l (q (a jVs jVAX))) (l (q (a jVEe jVAj))) (l jVhe) (l (q (a (v 5) jVDm))) (l jVqO) (l jVqP) jVBJ jVB1 (l jVqR) (l (q (a jVTU jVAq))) (l (q (a jVZO jVA0))) (l (q (a jVR jVBu))) (l (q (a jVAA jVW))) jVQb jVKv jVCZ jVJV jVZP (l (q jVZQ)) jVZR (l (o (q (a jVLx jVD)) jVqS)) (l (o (q (a jVLx jVD)) jVqT)) (l jVqV) jVBo (l (q (a (v 3) jVW))) (l jVqW) (l (q (a (a (a jVMz jVx) jVAE) jVBB))) (l (q (a (a (a jVTI jVW) jVAJ) jVBi))) (l (q (a jVqX jV7))) (l (q (a jVqY jV8))) (l (q (a jVqZ (v 2)))) jVDI jVDl jVDe jVCu jVhh jVZV jVZW (l jVhi) jVZX (l jVqa) (l (o jVC5 jVqb)) (l jVhj) jVZY (l jVqc) (l (q (a jVqd jVa))) (l (q jVqe)) (l (q (a (a (a (a (a (a (k 1) jVGG) jVb) jVAJ) jVC) jVTV) jVa))) (l (q (a jVqf jVBf))) (l jVhk) (l (q (a jVE jVDT))) (l jVqg) (l jVqh) (l jVqi) jVOO (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVFp jVAE) jV1) jVR) jVO) jVC) jVe) jVh) jVA0) (m (-6) jVW)) jVBd) (m (-10) jVc)) jVGk) jVGh)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVM jVAJ) jVt) jVU) jVb) (v 9)) (v 1)) jVi) jVAq) (m 6 jVW)) jVBn) (m 10 jVc)) jVOj) jVFb)))) (l (o (q (a (a (a (a (a (a jVR jVn) (m 7 jVL)) jVd) jVx) jVO) jV0)) (q (a (a (a (a (a (a jVGA jVZ) jVZx) jVw) jVW) jVb) jV4)))) (l jVQh) jVIg (l (o (q (a (a (a (a (a (a (a (a (a (a jV2 jVC6) jVAV) jVN) (v 8)) jVw) jVn) jVU) jVC) jVi) jVx)) (q (a (a (a (a (a (a (a (a (a jVDp jVAr) jVI) jVA) jVd) jVZ) jVR) (v 9)) jVh) jVW)))) (l (o (q (a (a (a (a (a jV1 jVw) jVAF) jVi) jVu) jVg)) (q (a (a (a (a (a jVJ9 jVd) jV6) jVh) jVz) jVT)))) (l (o (q (a (a (a (a (a (a (a (a (a jV8 (v 3)) jVFb) jVB) jVx) jVC) jVAs) jVY) jVu) jVAn)) (q (a (a (a (a (a (a (a (a (a jVL1 jVP) jVGh) jVD) jVW) (v 9)) jVAt) (v 4)) jVz) jVAj)))) (l (o (q (a (a (a (a (a (a jVBE jVN) jVZ) jVA6) jVu) jVy) jVAn)) (q (a (a (a (a (a (a (k 3) jVI) jVn) jVBX) jVz) jVa) jVAj)))) jVFa jVDy (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVZy jVM) (v 8)) jVX) jV1) jVL2) jVAF) jVZ) jVCE) jVCs) jVO) jVw)) (q (a (a (a (a (a (a (a (a (a (a (a jVZz jVo) jVA) jVm) jVt) jVOk) jV6) jVn) jVBf) jVCM) jVb) jVd)))) jVCn (l (o (q (a jVFU jVAT)) (q (a jVI jVAf)))) (l (o (q (a (a jVTf jVAP) jVGh)) (q (a (a jVTe jVAL) jVFb)))) (l (o (q (a (a (a (a (a (a (a (a (a jVv jVq) jVw) jVX) jVZ) jVB) jVe) jVh) jVH) jVJ)) (q (a (a (a (a (a (a (a (a (a jVG6 jVK) jVd) jVm) jVn) jVD) (v 1)) jVi) (v 2)) jVG)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVU (v 2)) (v 3)) jVFb) jVFX) jVw) jVX) jVA6) jVO) jVz) jVC) jVy) jVI)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVH1 jVH) jVP) jVGh) jVFE) jVd) jVm) jVBX) jVb) jVu) (v 9)) jVa) jVN))))) (_c 0x7e9c77d25afe44180d85a17d24c48208ecb2809184d817a78918be01a3585189fd27ba6a1a327f252a97209e50122ff92cf4aceaf492c64af8ca6515256e91255c054f495343464ff9729078995ba9a2f8a6b4ef3266ca30464b775155f4057e53d3886c3d392a4f564148a0c04ca9d5e930464b194ca2afad2202bf24a7a1a323c05393fd3647747889c04ceaf4f23c6982ee929631dafb4c8bd6305928e4a1e9a86a2b4880a323f13f9b295cb94639f28052b25f830c0ff25183ca8bb68a99a76bebc2c0288bf272ce9c959bab20ea938a91385a1a2f8efa2fda6b4eb03bc924f7a124fc5e3190c93b807a5136d1f255a47c22720a470ac8c49b99a3218c6ef28bef46926649784c50c5108e7e0c4958bde30bb024939fa49ed627a5134633248fa1b49b64f907e5c5081c4f034a605797c69d249ef2a768c7e48f923700f4a26fa4db483a8f0144122684a0045050460041028450d17c6714d69d80581de589305117e5fd174ef9f20f22138a10868922ff090c7b781335097f79de4888904b2888122631d9a323996153182ee8c6ebe9da84921ef0db2320d86c7509b111e71a340802609216f2a7a30d920e4818c562e991fe8aa6188d1123ec8f7f9722533e41b97112677e0df07d7b4633e86250a88bf273e5c83c8a0c289e1e0d408c5e9ad2a609fac4a6a6460f17cc61f445221b0fab254e5392719f21c0ab320a291a21a42f2669fbb4f0a3158c4e4798c4688f3b61b2578b9043a38e25068f23c6d020091de9915a35f523ac61f445e1e7625c93c9043a3ce2487a71004352a7eb0b3e8c334ed239c8e34248df7d45d7179c430f52289046e64cda54911b6eea2abea7b48f12848c3646bbc286f247fcd90e94af20fc231d22908434640c272b814d3efa307953b526cb90491d922230e01141411834791e3681005794c7ed1a307f0a305b0b42a2273e5c8f32e4124760ba0911c3c1860790f6d127eb0a668c0742fa233ce6d3e4184d8ece285a11001048a1a3be8bf723819f4619a849da4639cf4d90611d9850ac0282f08c322fcf064d624fa30ed4245f79e5f517cd25e6c86290725c761c1e910c7c45ef60493da2ef8c22eced7848b717ad0de4a40904d28a41167baaf245783420c4208ab229c100862811a75228f795e4fd175c411c626044fbd20904312c17044d912ebec6304893794ed335097845e70e82630a1607a714d490bc6305df8826dc3e410e0928403babcafb1a22129251f20823b0e0738046ea785db4d4cd223d2786c821c0e50d4) (_6 (_4 om5 om41 om22 (_2 om33 om28)) (_4 om15 om16 om81 (_2 om172 om209)) (_4 om162 om163 om334 (_2 om0 om66)) (_4 om31 om165 om39 (_2 r5 (om27 r6))) (_4 (om7 r7) (om4 r8) (om1 r8) (_2 (om10 r10) (om34 r11))) (_4 (om49 r12) (om3 r14) r17 (_2 (om9 r18) (om20 r18))) (_4 (om4 r19) (om1 r19) (om58 r20) (_2 (om277 r20) (om17 r22))) (_4 r28 (_2 (om61 r37) (om164 r40)) (_L76 r44) (_2 (_L122 r44) (om21 r46))) (_4 (om23 r46) (om19 r47) (om55 r48) (_2 (om47 r48) (om46 r49))) (_4 (om29 r49) (om38 r54) (om11 r55) (_2 (om13 r55) (om11 r56))) (_4 (om13 r56) (om92 r57) (om149 r59) (_2 (om11 r60) (om13 r60))) (_4 (om150 r61) (_2 (om653 r65) (om654 r66)) (show 0<=1+3*zk+(-1)*zl+(-2)*za+(-1)*zd+6*zdq8+zv by clear*-r68;omega) (_2 (om655 r69) (om84 r74))) (_4 (om37 r75) (om656 r79) (om48 r80) (_2 (show 0<=-1+(-2)*zk+zs+(-1)*zd+(-2)*zdq8+(-1)*zv by clear*-no;omega) om8)) (_4 _T _T om93 (_2 om249 _T)) (_4 _T _T _T (_2 om6 om8)) (_4 _T (_2 om109 _T) om383 (_2 _T _T))) (by decide+kernel)
 ·let zdq8:ℤ:=((za)/2)
  exact _uR (ebG za zd zdq8 zk zs zv) jVrF (_c 0x49) ⟨om0,⟨(show 0<=6+2*zk+(-1)*zs+za+zd+zv by clear*-r65;omega),(show 0<=-8+(-2)*zk+zs+(-1)*zd+(-2)*zdq8+(-1)*zv by clear*-no;omega)⟩⟩ (by decide+kernel)
 ·let zdq8:ℤ:=((za)/2)
  exact _uR (ebG za zd zdq8 zk zs zv) jVrF (_c 0x49) ⟨om0,⟨(show 0<=6+2*zk+(-1)*zs+za+zd+zv by clear*-r65;omega),(show 0<=-8+(-2)*zk+zs+(-1)*zd+(-2)*zdq8+(-1)*zv by clear*-no;omega)⟩⟩ (by decide+kernel)
private def tri77x1(a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
theorem uBcKN77v{zpi zexc zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zs zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)
 (dji:0<=zd+zi)
 (n75yy:0<=zyy)
 (posY:0<=zy)
 (posF:0<=zF)
 (rot76:zg=0\/zyy=0)
 (tr75a:tri77x1 ze (zy-4*zyy) (4*(zg-zyy)))
 (y75:2*zY=zo+2*zg-zl-2*za-4*zR)
 (n75g:0<=zg)
 (zs76:0<zs->zl=2*zs-zo)
 (nodeZ:ze=1->zy=(if 0<zg then 1 else 0)/\zF=(if 0<zg1 then 1 else 0))
 (tX75:tri77x1 zX zY 0)
 (tU75:tri77x1 zU zZz zY)
 (zo76:zl<=2*zs-zo)
 (eqO:zo=2*zd+zF)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r14:(zy<=1))
 (r17:(zzd>=0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r22:bZDU zo zg za zR zth zm zQ)
 (r28:(zg>=0))
 (r37:bZMG zT zk zi)
 (r40:bZFe zo zg za zR zth zm ze zi zQ)
 (r44:bZGH zX zk zH za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r50:(((ze=1)/\(zi=0)/\(za=1)/\((zh%4)=0)/\(zh<(2*zm)))->(zm<=1)))
 (r54:bZE9 zg1 zzd)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (r59:((zs>0)->(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r65:(((((((2*zk)-zs)+za)+zd)+(6*zi))+zv)>=0))
 (r66:((((((3*zk)+(2*za))-(4*(za%2)))+(12*zi))+(2*zv))>=0))
 (r68:(((((((((3*zk)-(1*zl))+(1*za))-(1*zd))-(3*(za%2)))+(12*zi))+(1*zH))+(1*zv))>=0))
 (r69:(((((((4*zk)-(1*zl))+(2*za))-(1*(za%2)))+(13*zi))+(2*zv))>=0))
 (r74:(((zR-zT)%4)=0))
 (r75:((zX%4)=0))
 (r79:(((zR+zT)-((zR-zT)%8))<=zv))
 (r80:(((zg-zyy)%8)=0))
 :0<=(((((((((0+(4*zk))+((-1)*zl))+(2*za))+((-2)*zd))+(1*zo))+((-6)*(za%2)))+(18*zi))+(2*zH))+(2*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((za+0-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-0+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact _uR (b 32 (b 16 (_W 0 zF zQ zR zT zU zX zY zZz za zd zdq0 zdq1 zdq11 zdq12 zdq4 zdq6) (_W 16 zdq8 zdq9 zg zg1 zh zk zl zm zmx2 zmx3 zmx5 zo zs zth zv zy)) (_B 32 zyy zzd zexc ((zk)/2) (zl/2) ((za+(0:ℤ)-(0:ℤ)-zm)/2) ((zm+1)/2) zpi)) (b 32 (b 16 (_W 0 (q (a _e9 (m 2 (v 11)))) _f4 (o (q (m (-1) (v 25))) (q (a (a (a (m (-1) (v 25)) _e2) _e25) _e1))) (q (a (a (k 1) (v 25)) (m (-2) (v 14)))) (o (q _e33) (q (a (a (a _e33 _e2) _e25) _e1))) _f5 _f6 _f7 _f8 _f9 (q _e0) (q (v 20)) _f10 _f11 _f12 (q (a (m (-2) (v 11)) (v 21)))) (_W 16 (q (a _e21 (v 24))) _f14 _f15 _f16 (o (q (a (a _e2 _e9) _e25)) (q (a (a (a _e2 _e9) _e1) _e42))) (o (q (a (a _e2 _e9) _e25)) (q (a (a (a _e3 (v 23)) _e0) (m 2 (v 2))))) (q (a (a (a (a (a _e7 _e13) _e0) (v 2)) (v 14)) (v 1))) _f17 _f18 _f19 _f3 (q (a (v 18) _e34)) (q (a (v 31) _e31)) (q (a _e26 (v 0))) _f23 (o (q _e14) (q (a (a (v 22) (m (-2) (v 28))) (v 27)))))) (b 48 (_W 32 _f24 _f25 (q (a (a (a (a (a (m 3 (v 21)) _e21) _e17) _e8) (m 6 (v 16))) (v 30))) _f26 _f27 _f28 (q (a (a (a (a (a (a (a (k (-1)) (m (-4) (v 21))) (v 22)) (m 4 (v 8))) (m 2 (v 9))) _e7) (m (-2) (v 30))) (m (-12) (v 16)))) _f29 (o (q (a (k (-1)) _e27)) (q (v 12))) (o (q (m (-1) (v 14))) (q (a (k (-1)) (v 14)))) (o (q _e49) (q (a (k (-1)) (v 13)))) _f30 (o (q (a (k 1) (m (-1) (v 15)))) (q (a (k (-2)) (v 15)))) (q _e4) (q (v 32)) (q (v 31))) (b 56 (_B 48 (q (v 0)) _f33 (o (q (a _e26 (m 4 (v 32)))) (q (a (m (-4) (v 18)) (m 4 (v 32))))) _f34 (o (q _e26) (q (a (k (-1)) (v 31)))) (o (q (a (a (a (a (a (k 2) _e1) _e8) _e46) (v 28)) _e24)) (q (a (a (a (a (a (k (-3)) _e0) _e4) _e32) _e14) (v 30)))) (o (q (a (a (a (a (k 1) _e6) (v 3)) (m 2 (v 12))) (m 3 (v 17)))) (q (a (a (a (a (k (-2)) (v 2)) _e30) (m (-2) (v 12))) (m (-3) (v 17))))) (o (q (a (a (a (a (a (a (a _e6 _e1) _e4) _e25) (v 16)) _e13) _e7) _e2)) (q (a (a (a (a (a (a (a (a (k (-1)) (v 2)) _e0) _e8) (v 11)) (m (-1) (v 16))) (v 18)) (v 27)) _e3)))) (_Q 56 _f35 (o (q (a _e1 (m 2 (v 16)))) (q (a (a (k (-1)) _e0) (m (-2) (v 16))))) (o (q (a (m (-3) (v 13)) (v 12))) (q (a (a (k (-1)) (m 3 (v 13))) _e27))) (o (q (a (m 6 (v 13)) (m (-1) (v 17)))) (q (a (a (k (-1)) (m (-6) (v 13))) (v 17)))))))) (_c 0x506a96ac693de130a37aa4f581010d90d52d58d279c26146013550cf672cf35ce406450aa8cba264444c858a38035b8728d5fa26782d0c0a6ad82ced2665113321634af451db8728d5fa06776954d48690d56353c1331b136a6c4532e1d38e0d00128a0148020541cb6486810c32152735ce406450aa8cba264444c858838035b828ccf04d5535c904ced26645131637a28edc1446a319dda553521a43558d4f04cc6c4da9b114cb874d391db828cc3e46875346a3486923358a2263061901a0025140290040c41c00188dcee661b354d0357b5244c08887282877330d962681c3d6c12289811110505404ab211a5aa3288989110c5004517bd3549df276fcdb149d7724113a756f63c8d8d1804d544e7939672d9232d8d36a4b43a869f271e0d6555585525846e1984c89c4e19cab0d5b1605686c11a7c9bf9e7cd554697846154946738349bb646e28cc1fa436a24a8e5583498d36a4b43a995554697844e1f159dcc4db8d1e345b23b9e7c7569b1bdcb86d348760b05472d9232d9366349934e4d7a92d0ea65555f2611387c567730d1e345fcb8ea25c6f486c10baa9010191e88d0e8e8d07dcf7a33f9b2a4d4be6ab302b4ac8a43989ab834513121d4ca0d1508cf672cf35cac7f419556b5154e146625c6a888990b1a70a8a8539ae563fa0caab5a8aa70a3312e354444c858b3862006a02065f514e5356c5815a1b0595f2611f159dcc339c1ac8dc26643681c3358cbea28a2333d5afea9a3379c2ccf82e4d4a48d4262430081c90c419ad45ef542826a8ccf5eaa24cd932e6ca9306d62131e3068198c655832ba3a7c9326cae853498f527b5ac4e1ab7b1e46cc8d5128500a41d00188dc51542826cd5340e1eb609144c08889282828aa14136589a070f5b048a26044449415145260d41046aa3228981110c5004476a125fd60cae7cb1bd484c40c2b068282d497b637a9098518720d8474977a8463f3e4b563519046a689891110707c1a84b99aa0504309c) (_6 (_4 _Z3 _Z23 _Z16 _Z19) (_4 _Z102 _Z109 _Z2 _Z51) (_4 _Z92 _Z33 r5 (_L19 r6)) (_4 (_L1 r7) (_L8 r8) (_L0 r8) (_L23 r11)) (_4 (_L72 r12) (_L6 r18) (_L20 r18) (_L0 r19)) (_4 (_L93 r20) (show bZI6 zth zm zdq1 za zR by clear*-r20;omega) (_L14 r22) (show bZCr zo zg za zR zdq6 zQ by clear*-r40;omega)) (_4 (_L24 r46) (_L7 r47) (_L55 r49) (_L11 r55)) (_4 (_L11 r56) (_L16 r56) (_L63 r57) (_L207 r59)) (_4 (show 0<=2*zk+(-1)*zs+za+zd+zv by clear*-r65;omega) (show 0<=3*zk+(-2)*za+8*zdq8+2*zv by clear*-r66;omega) (show 0<=3*zk+(-1)*zl+(-2)*za+(-1)*zd+6*zdq8+zv by clear*-r68;omega) (_L103 r74)) (_4 (show 0<=(-2)*zT+(-8)*zdq11+zv by clear*-r79;omega) (_L46 r80) (show 0<=-1+(-4)*zk+zl+4*za+2*zd+(-1)*zo+(-2)*zv+(-12)*zdq8 by clear*-no;omega) _T) (_4 _T _T _T _T) (_4 _T (_L28 dji) n75yy posY) (_4 posF (_L4 rot76) (show (0<=(-1)*zy+4*zyy\/0<=(-4)*zg+4*zyy) by unfold tri77x1 at tr75a;clear*-tr75a;omega) (_L22 y75)) (_4 _T _T _T _T) (_2 _T _T) (_2 _T _T)) (by decide+kernel)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq7:ℤ:=((zh)/4)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq10:ℤ:=((zX)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact _uR (b 32 (b 16 (_W 0 zF zQ zR zT zU zX zY zZz za zd zdq0 zdq1 zdq10 zdq11 zdq12 zdq4) (_W 16 zdq6 zdq7 zdq8 zdq9 zg zg1 zh zk zl zm zmx2 zmx3 zmx5 zo zs zth)) (b 40 (_B 32 zv zy zyy zzd zexc ((zk)/2) (zl/2) ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (_P 40 ((zm+1)/2) zpi))) (b 32 (b 16 (_W 0 (q (a (m (-1) (v 25)) (m 2 (v 11)))) (o (q _e33) (q (a (a _e33 (m 2 (v 25))) _e26))) (o (q _e14) (q (a (a (a (a (k (-1)) _e14) (v 31)) _e25) _e1))) (q (a (a (k 1) (v 28)) (m (-2) (v 16)))) (q (a (a (k 1) _e1) (m 2 (v 18)))) (q (a (a (v 2) _e30) (m (-4) (v 19)))) (q (a (v 5) (m (-4) (v 12)))) (q (a (a (a (k 7) _e6) (v 3)) (m 8 (v 13)))) (q (a (a (v 20) (m (-1) (v 34))) (m (-8) (v 14)))) (q _e0) (q (v 22)) (q (a (a (a _e1 _e21) (m 2 (v 29))) (v 33))) (q (a (a (v 31) _e3) (m (-2) (v 20)))) (q (a (a _e26 _e2) (m 2 (v 20)))) (q (a (m (-2) (v 11)) (v 23))) (q (a _e29 (v 26)))) (_W 16 (q (a (k 1) (m (-1) (v 33)))) (q (a (a _e2 (m (-2) (v 9))) _e31)) (q (a (a _e3 (m 2 (v 9))) (v 0))) (q (a (a (m (-1) (v 1)) _e4) _e32)) (q (a (a (a (a (a _e3 _e11) _e0) (v 2)) (v 16)) (v 1))) (q (a (a (a (m 2 (v 5)) _e9) (m 2 (v 8))) (m 4 (v 2)))) (q (a (a (a (m (-2) (v 5)) (v 23)) _e17) (m (-4) (v 2)))) (q (a (a (a (a (a (v 4) _e3) (m (-2) (v 20))) _e30) _e0) (m 2 (v 2)))) (q (a (a (a (a (a _e41 _e2) (m 2 (v 20))) (v 3)) _e1) _e42)) (q (a (a (a (a (a (v 7) _e3) _e11) (m (-1) (v 34))) _e0) (v 2))) _f36 _f3 (q (a (v 20) (m (-1) (v 21)))) (q (a (v 33) _e31)) (q (a (m (-1) (v 33)) (v 0))) (q (a (a _e29 (m 2 (v 30))) _e3)))) (b 48 (_W 32 (q (a (a (a (a (m 2 (v 23)) _e24) _e0) _e4) (v 32))) (q (a (a (a (m 3 (v 23)) _e17) (m 8 (v 18))) (m 2 (v 32)))) (q (a (a (a (a (a (m 3 (v 23)) _e29) _e17) _e8) (m 6 (v 18))) (v 32))) (q (a (a _e6 (v 3)) (m 4 (v 19)))) (q (a _e47 (m 4 (v 12)))) (q (a (a (m (-2) (v 3)) (m (-8) (v 13))) (v 32))) (q (a (a _e11 (v 34)) (m 8 (v 14)))) (q (a (a (a (a (a (a (a (k (-1)) (m (-4) (v 23))) (v 24)) (m 4 (v 8))) (m 2 (v 9))) _e3) (m (-2) (v 32))) (m (-12) (v 18)))) (o (q (a (k (-1)) _e13)) (q (v 18))) (o (q _e13) (q (a (k (-1)) (v 18)))) _f30 (o (q (a (a (a (a (a (a (a (k (-1)) (v 2)) _e0) (v 12)) (m 2 (v 14))) (v 19)) _e11) _e3)) (q (a (a (a (a (a (a _e6 _e1) _e27) (m (-2) (v 14))) _e34) (v 20)) _e2))) (o (q (a (a (a (k (-1)) _e49) (m (-5) (v 14))) (v 20))) (q (a (a (v 13) (m 5 (v 14))) _e11))) (o (q (m (-1) (v 16))) (q (a (k (-1)) (v 16)))) (o (q (a (a (k 1) (m 2 (v 13))) _e34)) (q (a (a (k (-2)) (m (-2) (v 13))) (v 19)))) (q _e4)) (_W 48 (q (v 34)) (q (v 20)) (o (q _e24) (q (a (a (m (-2) (v 30)) _e2) (v 24)))) (q (v 33)) (o (q _e11) (q (m (-1) (v 34)))) (o (q _e11) (q (a (v 33) (k (-1))))) (o (q (a (v 20) (k (-1)))) (q (m (-1) (v 33)))) (q (a (a (a (a (a (m 2 (v 6)) _e3) (m (-2) (v 20))) (v 24)) (m 2 (v 8))) (m 4 (v 2)))) (q (a (a (a (a (a (m (-2) (v 6)) _e2) (m 2 (v 20))) _e29) _e17) (m (-4) (v 2)))) (o (q (a _e47 (v 6))) (q (v 6))) (o (q (a _e41 (v 6))) (q (a (v 6) (m (-1) (v 7))))) (o (q _e27) (q (a (k (-1)) (v 12)))) (o (q _e34) (q (a (k (-1)) (v 19)))) (o (q (a (a (a (a (a (k 1) _e1) _e8) (m (-2) (v 23))) (v 30)) _e39)) (q (a (a (a (a (a (k (-2)) _e0) _e4) (m 2 (v 23))) _e24) (v 32)))) (o (q (a (a (a (a (a (a (v 2) _e0) (v 12)) (m 2 (v 14))) (v 19)) _e11) _e3)) (q (a (a (a (a (a (a (a (k (-1)) _e6) _e1) _e27) (m (-2) (v 14))) _e34) (v 20)) _e2))) (o (q (a _e27 _e6)) (q (a (a (k (-1)) (v 12)) (v 2))))))) (_c 0x541fea03843145e1b023562c4b51acca7f09c5180290014a5ca38b9d35821b23898da089654441346ff9b161a50de662b047008e0324a7b57470354561143cbd8971eca37e456139e90de660a776413f971fa822de8a2638788a20ea6c7b00f8de4f562ce457768c3872c32001d1e0d2193a42382c4298b49129cc5131b0ca6f694410dfe5c59c8ad10f52183d61580205a000b0e9430c8206a5358a07f88a2f529746f62e27042861c2d03424ac2dd7561a4435a94ceae88b72e3f046e59428bc4bfea4beeda3ec9d361a073109611629325ad586f363e546e9140048f8150016dba61d04b01cc4380c92c55d544bd0dc2734a145e25ff525f76d1f64c580e6212c229925318dfe5e823709d12800d1f02a05a00887450f6074b2297c5031c2c707bd4d14b635f87264b5ab0f23ee1713a250012016801a2d0040f80d02907e0621eb62ace032459141c6eb8955d48415bd4913822538a00b40018661d2874acad89924fddd206d7a0a97bf2a52c89c153ca0d0c2e50c43d6c5592c9082a6497bf28e163839a144e78c2905a0080d8b8e91bec6ef096bd03421144e088882802949469be6c60310da142cb18a5adf5437306496d1be6ed7058e036850b28fc7031b6c50f2f511fc22b09d9119c9433f096378df2e029ba7016946cb8a4a3b1bfe15bf4a37446f1e8c5d1e8c5952e1e4521582a07e2e1beeed1b5c250346d328cc6cf1b2c21e458e89d11116706c1d10ede37c87aacda142c592c6f56b7d5244e0a9850681603d2f10f559164b1bd46bbb5438144e414392f1746aa0a270444214010a2b0d8118680d8074a27c1709b2685071bae25577e50470e89d111167005a61959a1a84fe42dfc4517bf6fd2289d10a185003a3c00010d8b965a246ef1b9da9b66dd1afc6b7894e9af6d143650b97a9484e90cd1959a36184fe46df0b7f1145efdbf48a274428694b965a26d9bb46e76a46e31b7c252d4a0b1b6cbd4a438144f59b119e70f05cb2dda36b84a068da6367ac36821645ce89d11116706c1d02c01db84a071b1ea2536a870689c7287630b76e51d6cd2d70842289c1111050a416802069355051382220ca0090e83b70d44a6d50e0d138c5068076a25235ddaa1c1a2714a1c90cfc368d13eefb235b8d664fb84e48c2a2cd0d81186c0d427ccb1024218500b8) (_6 (_4 _Z3 _Z23 _Z57 _Z64) (_4 _Z2 _Z51 _Z39 _Z92) (_4 _Z33 r5 (_L19 r6) (_L1 r7)) (_4 (_L8 r8) (_L0 r8) (_L23 r11) (_L72 r12)) (_4 (_L2 r14) (_L6 r18) (_L20 r18) (_L0 r19)) (_4 (_L116 r40) (_L3 r44) (_L5 r44) (_L30 r46)) (_4 (_L24 r46) (_L7 r47) (_L56 r48) (_L55 r49)) (_4 (_L11 r55) (_L11 r56) (_L16 r56) (_L63 r57)) (_4 (show 0<=2*zk+(-1)*zs+za+zd+zv by clear*-r65;omega) (show 0<=3*zk+(-2)*za+8*zdq8+2*zv by clear*-r66;omega) (show 0<=3*zk+(-1)*zl+(-2)*za+(-1)*zd+6*zdq8+zv by clear*-r68;omega) (_L103 r74)) (_4 (_L73 r75) (show 0<=(-2)*zT+(-8)*zdq11+zv by clear*-r79;omega) (_L46 r80) (show 0<=-1+(-4)*zk+zl+4*za+2*zd+(-1)*zo+(-2)*zv+(-12)*zdq8 by clear*-no;omega)) (_4 _T _T _T _T) (_4 _T _T _T (_L28 dji)) (_4 n75yy n75g (_L109 zs76) posY) (_4 (_L4 rot76) (_L37 nodeZ) (_L13 nodeZ) (_L22 y75)) (_4 (_L45 y75) (show (0<=(-1)*zX+zY\/0<=zY) by unfold tri77x1 at tX75;clear*-tX75;omega) (show (0<=(-1)*zU+zY\/0<=zY+(-1)*zZz) by unfold tri77x1 at tU75;clear*-tU75;omega) _T) (_4 _T _T _T _T)) (by decide+kernel)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq10:ℤ:=((zX)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact _uR (b 32 (b 16 (_W 0 zF zQ zR zT zU zX zY zZz za zd zdq1 zdq10 zdq11 zdq12 zdq4 zdq6) (_W 16 zdq8 zdq9 zg zg1 zh zk zl zm zmx2 zmx3 zmx5 zo zs zth zv zy)) (_B 32 zyy zzd zexc ((zk)/2) (zl/2) ((za+(1:ℤ)-(0:ℤ)-zm)/2) ((zm+1)/2) zpi)) (b 32 (b 16 (_W 0 (q (a _e9 (m 2 (v 10)))) _f4 (o (q _e33) (q (a (a (a (a (k (-1)) _e33) _e2) (m (-1) (v 10))) _e1))) _f5 _f6 _f7 (q (a (v 5) (m (-4) (v 11)))) _f8 _f9 (q _e0) (q (v 20)) _f10 _f11 _f12 (q (a _e9 (m 2 (v 29)))) (q (a (m (-2) (v 10)) (v 21)))) (_W 16 (q (a _e21 (v 24))) _f14 _f15 _f16 (o (q (a (a _e2 _e9) (m (-1) (v 10)))) (q (a (a (a _e2 _e9) _e1) _e42))) (o (q (a (a _e2 _e9) (m (-1) (v 10)))) (q (a (a (a _e3 (v 23)) _e0) (m 2 (v 2))))) _f17 (q (a (a (a (a (k (-4)) (m 2 (v 5))) (m (-1) (v 21))) (m 2 (v 8))) (m 4 (v 2)))) (q (a (a (a (a (k 4) (m (-2) (v 5))) (v 21)) _e17) (m (-4) (v 2)))) _f18 _f19 _f36 _f3 (q (a (v 18) _e34)) (q (a (v 31) _e31)) (q (a _e26 (v 0))))) (b 48 (_W 32 _f23 _f24 _f25 (q (a (a (a (a (a (a (k 1) (m 3 (v 21))) _e21) _e17) _e8) (m 6 (v 16))) (v 30))) _f26 (q (a _e47 (m 4 (v 11)))) _f27 _f28 (q (a (a (a (a (a (a (a (k (-3)) (m (-4) (v 21))) (v 22)) (m 4 (v 8))) (m 2 (v 9))) _e7) (m (-2) (v 30))) (m (-12) (v 16)))) _f29 (o (q (a (a (a (a (k (-2)) (v 2)) _e30) (m (-2) (v 12))) (m (-3) (v 17)))) (q (a (a (a (a (k 1) _e6) (v 3)) (m 2 (v 12))) (m 3 (v 17))))) (o (q (a (a (a (a (a (a (a (a (a (a (a (a (v 23) (v 2)) (v 3)) (m 3 (v 17))) (m 3 (v 13))) _e3) (v 27)) _e46) (v 22)) _e14) _e8) _e24) (v 12))) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-1)) _e9) _e6) _e30) (m (-3) (v 17))) (m (-3) (v 13))) _e2) _e7) _e32) _e21) (v 28)) _e4) (v 30)) _e27))) (q _e4) (q (v 32)) (o (q _e14) (q (a (a (m (-2) (v 28)) (v 27)) (v 22)))) (q (v 31))) (_B 48 _f33 (o (q _e13) (q (a (v 31) (k (-1))))) (o (q (a (v 18) (k (-1)))) (q _e26)) _f34 (o (q (a (a (a (a _e1 _e8) _e46) (v 28)) _e24)) (q (a (a (a (a (a (k (-1)) _e0) _e4) _e32) _e14) (v 30)))) (o (q (a (k 1) _e25)) (q (a (k (-2)) (v 11)))) (o (q (m (-1) (v 17))) (q (a (k (-1)) (v 17)))) _f35))) (_c 0x38b12d45232c2c28146124b12d45232c1c281462b7c32046c34737126702141f116462d6c58196be4c223958e4e29d8e671a8c6912e3386462e145179b0ea4b0a6f888e6e24ce045a8a575a95fe29db22ce8a5e38d95f6da13634f9715a21644e0106095ef52a9302b2316b62bcc52f2bbcaeb14ecae71cce91a422e3ca0e057186408c300640d0146c723125419c56d95ae08ad3b04acf8b4acbe45668c2b30d2c47272397e1382958e28c1a94537c475332e8a1111b2163ce14df111c9c8e5e56185ad853314e4821cac7272afc5198a28442c79c022fd4e45276a4abb0b5e56c2998e3e08ab714ad91be233f45069c362fd1c8d39b24ab3149da914cc71f55591794aaf14bc71b2aadb0cde5538a57c8ded142850704e4320461903106e0a4ed483610c1b30d2c47154654fe138296b38a9baa410a3ec8a09119a50d4c34b12a5f091d8296a291b3228a01119250b82a4cb1024218520e145ca8fc27052d673120851f6450488ca282a0a363941306a9a0588a3e48a01119050502a2ca8701c218540a3639410458b3228a01118c5004) (_6 (_4 _Z3 _Z23 _Z57 _Z64) (_4 _Z2 _Z51 _Z39 _Z92) (_4 _Z33 r5 (_L19 r6) (_L1 r7)) (_4 (_L8 r8) (_L0 r8) (_L9 r10) (_L23 r11)) (_4 (_L72 r12) (_L6 r18) (_L20 r18) (_L0 r19)) (_4 (_L93 r20) (show bZI6 zth zm zdq1 za zR by clear*-r20;omega) (_L116 r40) (_L76 r44)) (_4 (_L122 r44) (_L24 r46) (_L7 r47) (_L56 r48)) (_4 (_L55 r49) (_L11 r55) (_L11 r56) (_L16 r56)) (_4 (_L63 r57) (show 0<=2*zk+(-1)*zs+za+zd+zv by clear*-r65;omega) (show 0<=3*zk+(-2)*za+8*zdq8+2*zv by clear*-r66;omega) (show 0<=1+3*zk+(-1)*zl+(-2)*za+(-1)*zd+6*zdq8+zv by clear*-r68;omega)) (_4 (_L103 r74) (_L73 r75) (show 0<=(-2)*zT+(-8)*zdq11+zv by clear*-r79;omega) (_L46 r80)) (_4 (show 0<=-3+(-4)*zk+zl+4*za+2*zd+(-1)*zo+(-2)*zv+(-12)*zdq8 by clear*-no;omega) _T _T _T) (_4 (_L28 dji) n75yy (_L109 zs76) posY) (_2 (_L4 rot76) (_L37 nodeZ)) (_2 (_L13 nodeZ) (_L22 y75)) (_2 _T _T) (_2 _T _T)) (by decide+kernel)
 ·let zdq8:ℤ:=((za)/2)
  exact _uR (b 16 (_W 0 za zd zdq8 zk zs zv zexc ((zk)/2) zl zF (zl/2) zth zR zo zyy zg) (b 24 (_B 16 zzd zm ((za+(1:ℤ)-(1:ℤ)-zm)/2) ((zm+1)/2) zT zy zh zQ) (b 28 (_Q 24 zg1 zpi zX zY) (_P 28 zU zZz)))) (b 4 (_Q 0 _f37 _f38 _f39 _f40) (_P 4 (q _e4) _f41)) (_c 0x39) (_4 (_2 _Z2 (show 0<=6+2*zk+(-1)*zs+za+zd+zv by clear*-r65;omega)) (_2 (show 0<=-19+(-4)*zk+zl+4*za+2*zd+(-1)*zo+(-2)*zv+(-12)*zdq8 by clear*-no;omega) (_L166 zo76)) posF (_L170 eqO)) (by decide+kernel)
 ·let zdq8:ℤ:=((za)/2)
  exact _uR (b 16 (_W 0 za zd zdq8 zk zs zv zexc ((zk)/2) zl zF (zl/2) zth zR zo zyy zg) (b 24 (_B 16 zzd zm ((za+(1:ℤ)-(1:ℤ)-zm)/2) ((zm+1)/2) zT zy zh zQ) (b 28 (_Q 24 zg1 zpi zX zY) (_P 28 zU zZz)))) (b 4 (_Q 0 _f37 _f38 _f39 _f40) (_P 4 (q _e4) _f41)) (_c 0x39) (_4 (_2 _Z2 (show 0<=6+2*zk+(-1)*zs+za+zd+zv by clear*-r65;omega)) (_2 (show 0<=-19+(-4)*zk+zl+4*za+2*zd+(-1)*zo+(-2)*zv+(-12)*zdq8 by clear*-no;omega) (_L166 zo76)) posF (_L170 eqO)) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uhf
