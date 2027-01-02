import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a b c d e f g h j k l m n o p q:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h)(r:j)(s:k)(t:l)(u:m)(v:n)(w:o)(x:p)(y:q):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 r s t u v w x y)
open ProximityPrize.SubmissionBinaryLower.afJ
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open CV
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l{α:Type}:= @RArray.leaf α
private abbrev b{α:Type}:= @RArray.branch α
namespace fLK
abbrev q:=jE.le (.num 0)
abbrev o:=jE.alt
abbrev k:=Expr.num
abbrev a:=Expr.add
abbrev m:=Expr.mulL
abbrev v:=Expr.var
abbrev s:=aFb.Tree.s
abbrev d:=aFb.Tree.d
abbrev bk:= @Eg.bkE
end fLK
open fLK
private abbrev _T{c:Context}{f:jE}(h:Eg.aCH f=true:=by rfl):CV.seen c f:=Eg.aDG h
open Eg.L
private abbrev _P{α:Type}:= @Eg.b2 α
private abbrev _Q{α:Type}:= @Eg.b4 α
private abbrev _B{α:Type}:= @Eg.b8 α
private abbrev _W{α:Type}:= @Eg.b16 α
private abbrev _d:=Eg.ah8.d
private abbrev _c:=Eg.ah8.c
private noncomputable def _gR:Nat:=0x620610ac1b00682690672670760e92d70c80f61af0ac2d808719d2ce0d820208c08b14f0e008e2cb2ca27e0650762d727f0660f705d19712e20420308006b07605b06903508e03408200e2b72d91c01430ca28d01d1be1000ac06a0720fc07a06c13d0aa28206c0fa28013905a0f306313028309406406d0f606d2450e70820c008d18400f0bc08d17b0060822101630580812052cc10d0d21050770602c71ce2c70c10f00ee0ed1990942d418f07d07c1b00ed10f05e19a0591b22d605c27f28b0f606c1390330c30010920700920320901852d105f08d07408d07f0730581152cd2cc0311100af07728b06505c00d2db2da2841ba27e0f62d506c0c60892d31960e80752d218f0731221751741602cf07c06e09e0740b817427f0c80f907a0300971bc06c0700b92c92c82d22d90b709f06d0ed0ad09a11f2d00f82830e90c11060cd
private noncomputable def _gT:Nat:=0x14c1506f0983003e13a0c0d7070468b0248521be3409f1a06f8bc368161082e0d70f86406055c828a4420cd2686904c3185a1882f4501e0648104040a28803143008aa8dc554682240c0d20e9288905741c8a0221520c85006852450124300df18a06820374182b8200de10a060982741a1a2361d5118488d8224461001e0c70d108814d4046116350851292105c2705c12029150020410904305421a2e1571e88f0c8278641c20b0c90984101c350381263e0821f8448885501a42605217138828588300c2a8182421b8698ad0344a89a070e11a84a0d027c1a1182b0cc1586181c35c2c138020c40d901058230761303809a008708cc55c40124281551a8860d8554701203740d048460e83086e23c260cf1606d0145306c11e2c30d1d86e0d4944461340408b012260204380619c290990106e83435c2a220390cb1b8a90383406e18030089158440e42703e120270c1008438b83640c11405097000608943243e13c4115e1d06c8104144e4160f148130698c45380e116510851f0600cc36c382063f1121406f8c82845e1b2031501c0ae85c220402985010d278701003846e1aa4710a0c108838304442a61f0912406e884520701340a0952204c8142544c1b40814f060ae0d054078136420df0a0410f4430a01124c090258428b03600213a0209c1a8438d430c2a21ada0c20986d82422c10132030cd5d04793858088182290a31b8510fc4503889c480a0248440203607a1a44a0df14049128314281ae2d2130986f12421c6889a15085190428cc3808213405098100ae86c2787a10e3010b22845374324761a07d0c3090481f42587c1b01c09d02066168540201340e0c22786582c344aa1185a0c20884895432cce2842a0822784599c440841b61a7d51d0490cc540741340c0ca6e8640002249c1ba2409e210438bc7547810a2d14b228a9068324cc22a4210b0086119855c081162408c22041048240864842809c1b8aa8ec280601b82b0930e842064218381c02d09707061864370061be02155098858382640028a150c31186a0d83405a1a4290871d08800c330761263c14d1704185c21c36284170a20ca270982144812a1c0dd088428e4220161301f2121906b07c454704c032083038458103042e21e0509e1aa060905400c19a2a0d2048468a856c181983a0d6198660a0310341182808e1484007026c24100001d12806e82822482224150c00e8870182200a1184f0d21806f0fc35c421383909c2406103833c8c11c450c31486a89021c5a1842a0ce228428ac3043c4a23d0e01b041838440821ba2009b0a8ad850554728a03a09c060880343045619e4e145161261190348e12a370941c84d82043c12102260831706b8a83186418834088090618bc90858296030c80a04b808284621403908d2684910424c64126310c21386b890d407a136200c81d8610b04483210a2e0de1da2689c268041b60d0c40e08e0b832c6a12c2015e110648b0320121821424c120498b82200412e150a1080698f03080a1ba180d81b8eb88875c421a4280800e84e848208461900a09b068608591344a13a0e0e0170648b457842422070881a8aa88025888104103501d86d9082201418c2b0c41684087d130201b6160861604d8743202412a380c9130a10a0535b4108350880d8aa0744084e1be2715e1e06d03423c941c21e0e01c06611030c561383b0d2130420c02743412e230dd1184c01056c3021e030d01486a02856c162280c0860d8510d0580421922f0841d0ae82c2405a18c390c9150600789082a1122a0941a84f8c842c1e204140c20c84986c2042612c221031206e850260021a0270a01b8a108423c8c126300c2110508d825c401262f0970b849094340961a42325322a0705830c541ac1944c0906493833c94102220dd0c86f10040846284240d61b84d86425838190150830289009c548081300f0850d06b028210302a6130de122280842582089a400c81c86a91020c501c21b40d08844034354301bc390980106e8742643c1c0470861984b8503408610c2e0880c04404052c0481c0810312862818200222ae01146198ea8884481a284150960f06e8542742c1924c0960c86a04c38c441c43e0dc2106a86c350624a6230c20a06f83052424186180c20b06a83c324561b6110c3120490c4200642922411c1b84c0882183418e190d4058ea8845482c1ac3540c1f88e0d44787a1003a0880a0440303502c13e1d102100710c0280622381f149100a58002200c13e1a1490e8668b028442294000e0128400d04242211004
private noncomputable def _zL:RArray Nat:=(b 16 (_W 0 0xd1252874aca1ab214aea420aac25e94463638a06949a37b44e8950cffb6c94ba4b53a5656c559324598a5adfd615484a1f6a42144360b2670ac 0x2837b8e2e74d63647131b4112d14992d6c2b7eac2a8dee5c5c814016808 0x18062e821b2d0a576c4b2a25299925e9406527949652393ff7cf8f80f48a 0x6172862e820e214c5a521b622898e1e6497aac9ae47c13b21c40e 0x3c480aee5c8ae79ce8a2b78ad62b39ea6eca2de8abfca4d156c46631e8aafc9083c58a 0xf115dcb915cdc59574915bc56b159db5c64f91e8e35376519152d1e7c53ff8d90b51e422754e 0x3c480ac65ce73a29ea6eca2de8abfca4d156c46631e8aafc9083c48a 0x5c5079430b286a371dd36c8a575512f7edfa5d13c2233ca 0x3c45631e6cb995749964553c96516d7193e6359152d1e5c53fb64642b0d8f21362748e 0x474663196c5694f13e595d0a693c7dad6270d5bd8a238f971b1a2640e 0x1f0963582380a7012d55158441e47e1bf22e2ce 0x6f7284c03086 0x28364b5262d91261d8dea426206 0x9a3267c03086 0x2c6c6532c5cb132c3c02146 0x2551e4c0d086) (_Q 16 0x5ff232c06086 0x617234c0b086 0x65325bc02086 0x68319fc32086))
namespace fLL
abbrev Wa:=(v 8)
abbrev Wb:=(m (-1) (v 8))
abbrev Wc:=(v 29)
abbrev Wd:=(m (-1) (v 29))
abbrev We:=(v 9)
abbrev Wf:=(m (-1) (v 2))
abbrev Wg:=(m (-1) (v 27))
abbrev Wh:=(m (-1) (v 9))
abbrev Wi:=(m (-1) (v 23))
abbrev Wj:=(m (-1) (v 20))
abbrev Wk:=(m (-1) (v 18))
abbrev Wl:=(m (-1) (v 28))
abbrev Wm:=(m (-2) (v 8))
abbrev Wn:=(m (-1) (v 22))
abbrev Wo:=(m (-1) (v 30))
abbrev Wp:=(m (-1) (v 11))
abbrev Wq:=(m (-1) (v 31))
abbrev Wr:=(m (-1) (v 12))
abbrev Ws:=(m (-1) (v 24))
abbrev Wt:=(m (-1) (v 3))
abbrev Wu:=(m (-1) (v 0))
abbrev Wv:=(m 2 (v 21))
abbrev Ww:=(m (-1) (v 26))
abbrev Wx:=(m (-1) (v 19))
abbrev Wy:=(m (-1) (v 32))
abbrev Wz:=(m (-1) (v 4))
abbrev WA:=(m (-2) (v 2))
abbrev WB:=(m (-2) (v 21))
abbrev WC:=(m (-1) (v 5))
abbrev WD:=(m (-1) (v 13))
abbrev WE:=(o (q (a (v 4) (m (-1) (v 7)))) (q (a (v 4) (m (-1) (v 6)))))
abbrev W3:=(o (q Ws) (q (a (a Ws (m 2 (v 23))) Wd)))
abbrev W6:=(q (a (a (k 1) (v 26)) (m (-2) (v 15))))
abbrev W7:=(q (a (a (k 1) Wb) (m 2 (v 16))))
abbrev W8:=(q (a (a (v 2) Wt) (m (-4) (v 17))))
abbrev W9:=(q (a (a (a (k 7) Wf) (v 3)) (m 8 (v 12))))
abbrev _f9:=(q (a (a (v 18) Wy) (m (-8) (v 13))))
abbrev WF:=(q (a (a (a Wb Wj) (m 2 (v 27))) (v 31)))
abbrev WG:=(q (a (a Wc Wg) (m (-2) (v 18))))
abbrev WH:=(q (a (a Wd (v 27)) (m 2 (v 18))))
abbrev WI:=(q (a (a (v 27) (m (-2) (v 9))) Wu))
abbrev WJ:=(q (a (a Wg (m 2 (v 9))) (v 0)))
abbrev WK:=(q (a (a (m (-1) (v 1)) We) (m 2 (v 19))))
abbrev WL:=(q (a (a (a (a (a Wg Wk) Wa) (v 2)) (v 15)) (v 1)))
abbrev WM:=(q (a (a (a (a (a Wz (v 27)) (m 2 (v 18))) (v 3)) Wb) WA))
abbrev WN:=(q (a (a (a (a (a (v 7) Wg) Wk) Wy) Wa) (v 2)))
abbrev WO:=(q (a (a Wn (m 2 (v 28))) Wg))
abbrev WP:=(q (a (a (a (a Wv Wl) Wa) We) (v 30)))
abbrev WQ:=(q (a (a (a (m 3 (v 21)) Wm) (m 8 (v 16))) (m 2 (v 30))))
abbrev WR:=(q (a (a Wf (v 3)) (m 4 (v 17))))
abbrev WS:=(q (a (a (m (-2) (v 3)) (m (-8) (v 12))) (v 30)))
abbrev WT:=(q (a (a Wk (v 32)) (m 8 (v 13))))
abbrev WU:=(o (q (a (k (-1)) (m (-1) (v 16)))) (q (v 16)))
abbrev WV:=(o (q Wh) (q (a (k (-1)) We)))
abbrev WW:=(o (q Wk) (q Wy))
abbrev WX:=(q (a (a (a (a (a (m 2 (v 6)) Wg) (m (-2) (v 18))) (v 22)) (m 2 (v 8))) (m 4 (v 2))))
abbrev WY:=(o (q (a (a (a (a (a (k 1) Wb) Wh) WB) (v 28)) Wo)) (q (a (a (a (a (a (k (-2)) Wa) We) Wv) Wl) (v 30))))
abbrev WZ:=(o (q WC) (q (m (-1) (v 6))))
abbrev W0:=(q (a (a (k 1) Wu) (m 2 (v 2))))
abbrev W1:=(q (a (a (a (a (a (k 6) (m 2 (v 3))) Wz) (v 0)) (v 1)) (v 5)))
abbrev W2:=(q (a (a (a (a (a (a (a (k (-19)) (m (-4) (v 3))) Wa) (m 4 (v 0))) (m 2 (v 1))) WD) (m (-2) (v 5))) (m (-12) (v 2))))
abbrev W4:=(q (a (a (m 2 (v 4)) Wb) WD))
abbrev W5:=(q (a (a (v 13) (m (-2) (v 1))) Wh))
end fLL
open fLL
private noncomputable abbrev sO:=Eg.aIG
private abbrev _pE:=Eg.abX
private abbrev _eP:= @Eg.aZc
private abbrev _R:= @Eg.a5l _gR _gT 108 _zL
private abbrev Qo:=Eg.auP _gR _gT 108 _zL
private def u0z:RArray jE:=(b 111 (kkj (l hjB) fa1 daK (l (q (a daL Me))) (l hjC) ape (l (q (a (a d2q Gq) (v 8)))) (l (o awd (q (a (a d2r GR) tX)))) cHZ d2s avB (l (q (a (a (a KU OI) Gq) (v 8)))) (l (o aAC (q (a (a (a Oa Me) GR) tX)))) daM (l (q (a Oa ab5))) (l (q (a (v 8) adP))) (l (q (a aSc adr))) (l fa2) (l hjD) (l hjE) (l hjF) ai7 aqo (l (q (a (a (a (v 8) Kw) aqA) Ri))) (l hjG) (l (q (a daN aeA))) (l (q (a d2u afQ))) cH0 cH2 bMw awJ bxc d2v (l (q d2w)) d2x (l (o (q (a bVt GR)) hjH)) (l (o (q (a bVt GR)) hjI)) (l hjL) an7 (l hjM) (l (q fa3)) (l (q fa4)) (l (q (a hjN TY))) (l (q (a hjO UR))) (l (q (a hjP (v 2)))) aEz aH6 aGY aAB fa5 d2B d2C (l fa6) d2D (l hjQ) (l (o aCj hjR)) (l fa7) d2E (l hjS) (l (q (a hjT LQ))) (l (q hjU)) (l (q (a (a (a (a (a a4t LY) aaG) Dp) daO) LQ))) (l (q (a hjV am6))) (l fa8) (l hjW) (l hjX) (l hjY) aYC aED (l (o (q (a bkA aah)) (q (a KL Xa)))) aSf (l (o (q d2G) (q d2H))) (l d2J) bMx aSd (l hjZ) (l d2K) ayR aJx (l fa9) (l hj0) (l (o (q (a (k 38) Nn)) (q (a (k (-39)) Mr)))) (l (o (q (a (k 29) OK)) (q (a bqI La)))) (l (o (q (a aCh GR)) (q (a aKP Gq)))) (l daQ) (l d2L) (l (o (q (a bVv IK)) (q (a (k 31) (v 3))))) (l hj3) (l (o (q (a cmT O3)) (q (a (k 43) LQ)))) (l (o (q (a (k 16) GR)) (q (a a1k Gq)))) bMy (l (o (q (a aMA GR)) (q (a aV3 Gq)))) (l (o (q (a d2M aYB)) (q (a (a (a ahM (v 2)) IK) a7L)))) (l (o (q (a b8c O3)) (q (a (k 49) LQ)))) (l (o (q (a (k 37) Kp)) (q (a bUV KL)))) aMD bbC (l daR) (l (o (q (a (k 67) Et)) (q (a (k (-68)) (v 5))))) (l (o (q (a (k 51) PZ)) (q (a (k (-52)) OG)))) (l jVqm) faM (l (o (q (a (a (a (a (a (a (a d2N (v 8)) Dp) Gq) NW) LH) Lr) OI)) (q (a (a (a (a (a (a (a cH4 tX) (v 9)) GR) Mb) Nj) Ni) Me)))) (l (o (q (a (k 13) GR)) (q (a a1j Gq)))) (l (o (q (a bgb DM)) (q (a (k 26) Dj)))) (l jVqn) (l daS) (l (o (q (a (k 32) Mo)) (q (a bkC (v 1))))) (l cH5) (l (o (q (a aYu Gu)) (q (a aQA (v 2))))) (l (o (q (a (k 49) Mo)) (q (a b8c (v 1)))))) (b 166 (b 138 (b 124 (b 117 (b 114 (b 112 (l (o (q (a (k 131) Nn)) (q (a (k (-132)) Mr)))) (b 113 (l (o (q (a (k 86) Et)) (q (a (k (-87)) (v 5))))) (l (o (q (a aQB Nj)) (q (a a4l LH)))))) (b 115 (l fba) (b 116 (l (o (q (a (a daT (v 3)) aYB)) (q (a (a daU IK) a7L)))) (l (o (q (a (a daV (v 3)) aYB)) (q (a (a daW IK) a7L))))))) (b 120 (b 118 (l (o (q (a (k 96) OK)) (q (a (k (-97)) La)))) (b 119 (l (o (q (a (k (-48)) DM)) (q (a (k 47) Dj)))) (l (o (q (a (k (-47)) DM)) (q (a (k 46) Dj)))))) (b 122 (b 121 (l hiZ) a7D) (b 123 (l jVqo) (l (o (q (a (k 48) GR)) (q (a (k (-49)) Gq)))))))) (b 131 (b 127 (b 125 (l (o (q (a (k (-128)) O3)) (q (a (k 127) LQ)))) (b 126 bkD (l (o (q (a (k 49) GR)) (q (a b8c Gq)))))) (b 129 (b 128 (l (o (q (a (k 72) PZ)) (q (a (k (-73)) OG)))) bxe) (b 130 (l (o (q (a (k (-137)) O3)) (q (a (k 136) LQ)))) (l (o (q (a (k 102) OK)) (q (a (k (-103)) La))))))) (b 134 (b 132 (l cH6) (b 133 (l (o (q (a (k 53) Fd)) (q (a (k (-54)) (v 7))))) (l hi5))) (b 136 (b 135 (l (o (q (a (k 101) Kp)) (q (a (k (-102)) KL)))) (l (o (q (a (k 25) Nj)) (q (a bkR LH))))) (b 137 (l (o (q (a (k 26) Nj)) (q (a bgb LH)))) (l (o (q (a b8c DM)) (q (a (k 49) Dj))))))))) (b 152 (b 145 (b 141 (b 139 (l (o (q (a (k (-52)) DM)) (q (a (k 51) Dj)))) (b 140 (l (o (q (a (k 101) Et)) (q (a (k (-102)) (v 5))))) (l (o (q (a (k (-104)) IK)) (q (a (k 103) (v 3))))))) (b 143 (b 142 (l (o (q (a (k (-51)) DM)) (q (a (k 50) Dj)))) (l (o (q (a (k (-136)) O3)) (q (a (k 135) LQ))))) (b 144 (l (o (q (a (k 105) OK)) (q (a (k (-106)) La)))) (l (o (q (a daX aYB)) (q (a daY a7L))))))) (b 148 (b 146 (l (o (q (a (k 78) PZ)) (q (a (k (-79)) OG)))) (b 147 (l (o (q (a (k 52) GR)) (q (a (k (-53)) Gq)))) (l (o (q (a (k 53) GR)) (q (a (k (-54)) Gq)))))) (b 150 (b 149 (l d2R) (l (o (q (a (k 128) Et)) (q (a (k (-129)) (v 5)))))) (b 151 (l (o (q (a (k (-61)) DM)) (q (a (k 60) Dj)))) (l d2S))))) (b 159 (b 155 (b 153 (l (o (q (a (k 130) OK)) (q (a (k (-131)) La)))) (b 154 (l (o (q (a (k (-168)) O3)) (q (a (k 167) LQ)))) (l (o (q (a (k 23) Mw)) (q (a a7E KG)))))) (b 157 (b 156 (l (o (q (a (k (-138)) IK)) (q (a (k 137) (v 3))))) (l (o (q (a (k 35) Nj)) (q (a bMz LH))))) (b 158 (l (o (q (a (k (-174)) O3)) (q (a (k 173) LQ)))) (l (o (q (a (k 97) PZ)) (q (a (k (-98)) OG))))))) (b 162 (b 160 (l (o (q (a (k 4) MT)) (q (a aka Ib)))) (b 161 (l (o (q (a (k (-80)) DM)) (q (a (k 79) Dj)))) (l (o (q (a (k 240) LY)) (q (a (k (-241)) Im)))))) (b 164 (b 163 (l (o (q (a (k 120) PZ)) (q (a (k (-121)) OG)))) (l (o (q (a (k 240) Nn)) (q (a (k (-241)) Mr))))) (b 165 (l (o (q (a (k 161) Kp)) (q (a (k (-162)) KL)))) (l (o (q (a (k 40) MI)) (q (a cmU MB)))))))))) (b 194 (b 180 (b 173 (b 169 (b 167 (l hj7) (b 168 (l (o (q (a (k (-217)) O3)) (q (a (k 216) LQ)))) (l (o (q (a (k 87) OI)) (q (a (k (-88)) Me)))))) (b 171 (b 170 (l (o (q (a (k 84) GR)) (q (a (k (-85)) Gq)))) (l d2T)) (b 172 (l hj8) (l (o (q (a (k 35) Mw)) (q (a bMz KG))))))) (b 176 (b 174 (l d2U) (b 175 (l (o (q (a (k 224) Et)) (q (a (k (-225)) (v 5))))) (l (o (q (a (k 225) OK)) (q (a (k (-226)) La)))))) (b 178 (b 177 (l jVqr) (l (o (q (a (k 226) OK)) (q (a (k (-227)) La))))) (b 179 (l (o (q (a (k 41) Mw)) (q (a bxf KG)))) (l (o (q (a (k (-57)) Gu)) (q (a (k 56) (v 2))))))))) (b 187 (b 183 (b 181 (l (o (q (a (k 42) Mw)) (q (a cmV KG)))) (b 182 (l (o (q (a (k 229) OK)) (q (a (k (-230)) La)))) (l hkc))) (b 185 (b 184 (l (o (q (a (k 57) MI)) (q (a (k (-58)) MB)))) (l (o (q (a (a (k (-51)) MT) LH)) (q (a (a (k 50) Ib) Nj))))) (b 186 (l (o (q (a (k 348) Nn)) (q (a (k (-349)) Mr)))) (l (o (q (a (k 116) GR)) (q (a (k (-117)) Gq))))))) (b 190 (b 188 (l (o (q (a (k 175) PZ)) (q (a (k (-176)) OG)))) (b 189 (l (o (q (a (k (-235)) IK)) (q (a (k 234) (v 3))))) (l (o (q (a (k 351) Nn)) (q (a (k (-352)) Mr)))))) (b 192 (b 191 (l (o (q (a (k 176) PZ)) (q (a (k (-177)) OG)))) (l (o (q (a (a (a bf9 IK) aa7) a7N)) (q (a (a aV0 aaT) aYD))))) (b 193 (l (o (q (a (k 58) MI)) (q (a (k (-59)) MB)))) (l (o (q (a (a (a (k 5) Gu) (v 3)) aYB)) (q (a (a (a an5 (v 2)) IK) a7L))))))))) (b 208 (b 201 (b 197 (b 195 (l d2V) (b 196 (l fbb) (l (o (q (a (a (a (a (a (a (a MQ Gu) Dp) DM) Hk) Nj) Kp) Me)) (q (a (a (a (a (a (a (a bD0 (v 2)) (v 9)) Dj) Nw) LH) KL) OI)))))) (b 199 (b 198 (l hkd) (l hke)) (b 200 (l fbc) (l daZ)))) (b 204 (b 202 (l da7) (b 203 (l (o (q (a aV3 DM)) (q (a aMA Dj)))) (l (o (q (a b8q DM)) (q (a (k 27) Dj)))))) (b 206 (b 205 (l (o (q (a (k 13) Mw)) (q (a a1j KG)))) (l (o (q (a (k 115) Et)) (q (a (k (-116)) (v 5)))))) (b 207 (l d1Q) (l (o (q (a (k 25) Mw)) (q (a bkR KG)))))))) (b 215 (b 211 (b 209 a7O (b 210 (l (o (q (a bbD ac2)) (q (a OH adb)))) (l (o (q (a (k 65) GR)) (q (a (k (-66)) Gq)))))) (b 213 (b 212 (l (o (q (a (k 29) Mw)) (q (a bqI KG)))) (l (o (q (a (k 147) Et)) (q (a (k (-148)) (v 5)))))) (b 214 (l d2X) (l (o (q (a (k 31) Mw)) (q (a bVv KG))))))) (b 218 (b 216 (l hkf) (b 217 (l (o (q (a (k 179) Et)) (q (a (k (-180)) (v 5))))) (l (o (q (a (k 16) Il)) (q (a a1k GE)))))) (b 220 (b 219 (l (o (q (a (k 37) Mw)) (q (a bUV KG)))) (l (o (q (a (k 97) GR)) (q (a (k (-98)) Gq))))) (b 221 fbd (l (o (q (a (a d2Y NW) KL)) (q (a (a d2Z Mb) Kp))))))))))))
private noncomputable def bSR:RArray Eg.Ck:=Eg.aHg u0z
private lemma mb3{c:Context}(h:_pE c (sO false 55 bSR)):False:=
 _R (_c 0x8c7162a5c9ba39fecf0d9083a1ca) h (by decide+kernel)
private lemma mb4{c:Context}(h:_pE c (sO false 4 (sO true 55 bSR))):False:=
 _R (_c 0x208c4f5e096ecd9721123d1ca) h (by decide+kernel)
private lemma mb5{c:Context}(h:_pE c (sO false 35 (sO true 4 (sO true 55 bSR)))):False:=
 _R (_c 0x104627af0118e80dd19b21123d20a) h (by decide+kernel)
private lemma mb6{c:Context}(h:_pE c (sO false 46 (sO false 48 (sO true 35 (sO true 4 (sO true 55 bSR)))))):False:=
 _R (_c 0x1e22a1973189ebc040e878e80dd19b21123d2ca) h (by decide+kernel)
private lemma mb7{c:Context}(h:_pE c (sO false 67 (sO true 46 (sO false 48 (sO true 35 (sO true 4 (sO true 55 bSR))))))):False:=
 _R (_c 0x7476e415086) h (by decide+kernel)
private lemma mb8{c:Context}(h:_pE c (sO false 68 (sO true 67 (sO true 46 (sO false 48 (sO true 35 (sO true 4 (sO true 55 bSR)))))))):False:=
 _R (_c 0x62cb5c1ca4b91d3c74b7992e42012dd9890811e922a34e) h (by decide+kernel)
private lemma mb9{c:Context}(h:_pE c (sO false 69 (sO true 68 (sO true 67 (sO true 46 (sO false 48 (sO true 35 (sO true 4 (sO true 55 bSR))))))))):False:=
 _R (_c 0x1dbc76b9047678f47630f861900ebedc9ba2a38eb6118c31983c72d2e5c53d639375bd1d5e351d4d69205922e0b90911e1a7090) h (by decide+kernel)
private lemma mca{c:Context}(h:_pE c (sO true 69 (sO true 68 (sO true 67 (sO true 46 (sO false 48 (sO true 35 (sO true 4 (sO true 55 bSR))))))))):False:=
 _R (_c 0xffe3fd9fa3fb88420c4255d247f34020f990400fdf248a8e6eada1d86e08ace3b41217a591fadb515fd69d356d1f9c7e31f7e39907359741201a3744a00549a0042310fa007a0c341217a591f6db515fc7d75a63990792da00373867c433dd147d31e47cf2e5b9c564d1f2d69c873597649006eada2286ea143e38f863df82418cf9c1ca6f0f763dbad22bd972dcf01ece5d9256dc740323f0dd129f10bc3d78f562bdad25cb738ac9b9acbb24803756d0dd51222519c2a84f0b400224d00191884a0286837a5972446331cc6a968a9e3d387858c00a804231003d0600088032310941340a0da8f1e3c582018cdd1038a3c38aa67ab7a39d88438c4e1038a7a881e0c01ba968efe2a7923d44780c1470907ce0e523bd9739eb8b9cbc152f90eef98c7bb1b21523d38a17989c11dccb91001e48bbb11f21023d0e91141290b4) h (by decide+kernel)
private lemma mcb{c:Context}(h:_pE c (sO true 48 (sO true 35 (sO true 4 (sO true 55 bSR))))):False:=
 _R (_c 0x3ecb5c1200cb9cf5e0a9792e42012dd9890811e9a562150cb91001e48bbb11f21023d0e91141090b8) h (by decide+kernel)
private lemma eLE{a b:ℤ}:auV (((a-b)/4)):=by omega
private lemma dL6{a b:ℤ}:bfr (((a-b)/4)):=by omega
private lemma cBD{a b:ℤ}:aOe (((a-b)/8)):=by omega
private lemma gyM{a b:ℤ}:baW (((a-b)/4)):=by omega
private lemma dMb{a b:ℤ}:baW (((a-b)/8)):=by omega
private lemma dMc{a b:ℤ}:b6I (((a-b)/8)):=by omega
private lemma dNB{a:ℤ}:c4Z (((a)/4)):=by omega
private lemma eLK{a b c d e:ℤ}(h:(((((((2*a)-b)+c)+d)+(6*0))+e)>=0)):0<=2*a+-1*b+c+d+e:=by omega
private lemma eLL{b a c:ℤ}(h:((((((3*b)+(2*a))-(4*(a%2)))+(12*0))+(2*c))>=0)):0<=3*b+-2*a+8*(((a)/2))+2*c:=by omega
private lemma eLM{b c a d:ℤ}(h:(((((((4*b)-(1*c))+(2*a))-(1*(a%2)))+(13*0))+(2*d))>=0)):0<=4*b+-1*c+a+2*(((a)/2))+2*d:=by omega
private lemma eLN{b a c:ℤ}(h:(((b+a)-((b-a)%8))<=c)):0<=(-2)*a+-8*(((b-a)/8))+c:=by omega
private lemma jRO{a:ℤ}:gMG a:=by omega
private lemma eLQ{a:ℤ}:cDJ (((1+a)/2)):=by omega
private lemma jRP{a:ℤ}:gMM a:=by omega
private lemma gyN{a:ℤ}:gMH a:=by omega
private lemma gyO{a:ℤ}:gMY a:=by omega
private lemma dND{a b:ℤ}:gMw a b (((a-b)/8)):=by omega
private lemma gyP{a b:ℤ}:c41 (((a-b)/4)):=by omega
private lemma gyQ{a:ℤ}:gMZ a:=by omega
private lemma jRQ{a:ℤ}:(0<=72+-1*a\/0<=-73+a):=by omega
private lemma jRR{a:ℤ}:gMU a:=by omega
private lemma eLT{a b:ℤ}:bLj (((a-b)/8)):=by omega
private lemma dNE{a b:ℤ}:gML a b (((a-b)/8)):=by omega
private lemma eLU{a b:ℤ}:b6J (((a-b)/8)):=by omega
private lemma eLV{a:ℤ}:(0<=229+-1*a\/0<=-230+a):=by omega
private lemma jRS{a:ℤ}:gM0 a:=by omega
private lemma gyR{a b:ℤ}:c40 (((a-b)/4)):=by omega
private lemma eLW{a b:ℤ}:b6K (((a-b)/8)):=by omega
private lemma jRT{a:ℤ}:gM1 a:=by omega
private lemma gyS{a:ℤ}:(0<=99+-1*a\/0<=-100+a):=by omega
lemma lon{zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zs zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:amR za zh zo zy)
 (r8:adJ zth zo zg)
 (wa:am4 zm zth)
 (J:anX zm zi zk)
 (K:aqz zl zm zth zi)
 (L:(zy<=1))
 (M:(zzd>=0))
 (t:amS zo zd zF)
 (u:adJ zQ zd zg1)
 (w:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (N:ao6 zo zg za zR zth zm zQ)
 (wb:(zg>=0))
 (wc:av7 zT zk zi)
 (O:aCb zo zg za zR zth zm ze zi zQ)
 (x:aro zX zk zH za zR)
 (y:ao8 zU zo zg zT za zR)
 (I:aqY zZz zo zg zyy za zR)
 (z:apO zX zY)
 (A:apY zU zZz zY)
 (we:(((ze=1)/\(zi=0)/\(za=1)/\((zh%4)=0)/\(zh<(2*zm)))->(zm<=1)))
 (P:anV zg1 zzd)
 (B:(zg=zg1))
 (C:(zy=zF))
 (Q:(zl<=((2*zs)-zo)))
 (R:((zs>0)->(zl=((2*zs)-zo))))
 (D:(zyy=zzd))
 (S:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (E:(((((((2*zk)-zs)+za)+zd)+(6*zi))+zv)>=0))
 (T:((((((3*zk)+(2*za))-(4*(za%2)))+(12*zi))+(2*zv))>=0))
 (U:(((((((((3*zk)-(1*zl))+(1*za))-(1*zd))-(3*(za%2)))+(12*zi))+(1*zH))+(1*zv))>=0))
 (V:(((((((4*zk)-(1*zl))+(2*za))-(1*(za%2)))+(13*zi))+(2*zv))>=0))
 (W:(((zR-zT)%4)=0))
 (wd:((zX%4)=0))
 (i:(((zR+zT)-((zR-zT)%8))<=zv))
 (F:(((zg-zyy)%8)=0))
 :0<=(((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let G:ℤ:=((za+0-0-zm)/2)
  let d:ℤ:=((1+zm)/2)
  let r:ℤ:=(max (0) (2*zm-zth))
  let f:ℤ:=(max (0) (zth-d-za))
  let n:ℤ:=((1+f)/2)
  let e:ℤ:=(max (0) (zth-d-za-0+0))
  let j:ℤ:=((1+e)/2)
  let c:ℤ:=((za)/2)
  let p:ℤ:=((zR-zT)/4)
  let g:ℤ:=((zR-zT)/8)
  let h:ℤ:=((zg-zyy)/8)
  have _pr:present (jYR zF zQ zR zT zU zX zY zZz za zd G d g h n j c p zg zg1 zh zk zl zm r f e zo zs zth zv zy zyy zzd) u0z:=(_6 (_8 dL7 (_2 aiL om5) alH (_2 af9 aja) air (_2 aeB aeC) (_2 awf dL8) (_2 dL9 chl)) (_8 chm (_2 (show aaJ e j by clear*-;omega) Vu) (_2 Qh asp) (_2 a0f akr) (dMa r4) (_2 r5 (aii r6)) (_2 (aiY r7) (om7 r7)) (_2 (om4 r8) (Qp r8))) (_8 (ajl J) (_2 (ano K) (om3 L)) (_2 M (om9 t)) (_2 (afi t) (om4 u)) (Qp u) (_2 (aqC w) (bR4 w)) (_2 (aeD N) wb) (_2 (cAu O) (_L3 x))) (_8 (_L5 x) (_2 (afj y) (aga y)) (_2 (aeY I) (apS z)) (_2 (amU z) (amu A)) (aiD A) (_2 (akq P) (adQ B)) (_2 (aet B) (adQ C)) (_2 (aet C) (azO Q))) (_8 (aXu R) (_2 (adQ D) (aet D)) (_2 (aXv S) (eLK E)) (_2 (eLL T) (show 0<=3*zk+-1*zl+-2*za+-1*zd+6*c+zv by clear*-U;omega)) (eLM V) (_2 (awM W) (eLN i)) (_2 (amV F) (show 0<=-1+-2*zk+zs+-1*zd+-2*c+-1*zv by clear*-no;omega)) (_2 om6 bod)) (_8 aKc (_2 aLY bJa) (_2 _T eLE) (_2 _T _T) bBC (_2 aCY om8) (_2 cAv b4r) (_2 _T eLO)) (_8 _T (_2 aNO gyM) (_2 _T jRO) (_2 _T eLP) cBD (_2 eLQ eLR) (_2 _T _T) (_2 at9 a2T)) (_8 dMb (_2 _T jRP) (_2 cY9 cZa) (_2 _T _T) _T (_2 _T a2V) (_2 cZb cBD) (_2 _T gyN)) (_8 _T (_2 gyO b4r) dMc (_2 dND _T) eLS (_2 _T _T) (_2 gyP aeI) (_2 gyQ _T)) (_8 _T (_2 aVu _T) (_2 jRQ bJb) (_2 _T jRR) eLT (_2 _T _T) (_2 _T cZc) (_2 cZd _T)) (_8 _T (_2 _T _T) (_2 _T _T) (_2 _T dNE) _T (_2 _T _T) (_2 _T _T) (_2 _T eLU)) (_8 _T (_2 _T _T) (_2 _T dMd) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T dMe)) (_8 _T (_2 _T _T) (_2 _T dMb) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T _T)) (_8 _T (_2 eLV eLV) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 jRS _T)) (_8 _T (_2 dMc _T) (_2 _T dMf) (_2 dL6 _T) _T (_2 _T _T) (_2 gyR _T) (_2 eLW _T)) (_8 _T (_2 eLX _T) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T _T)))
  exact(bk 55 mb3 (bk 4 mb4 (bk 35 mb5 (bk 48 (bk 46 mb6 (bk 67 mb7 (bk 68 mb8 (bk 69 mb9 mca)))) mcb)))) (_eP _pr)
 ·let G:ℤ:=((za+1-0-zm)/2)
  let d:ℤ:=((1+zm)/2)
  let r:ℤ:=(max (0) (2*zm-zth))
  let f:ℤ:=(max (0) (zth-d-za))
  let n:ℤ:=((1+f)/2)
  let e:ℤ:=(max (0) (zth-d-za-1+0))
  let j:ℤ:=((1+e)/2)
  let H:ℤ:=((zh)/4)
  let c:ℤ:=((za)/2)
  let p:ℤ:=((zR-zT)/4)
  let s:ℤ:=((zX)/4)
  let g:ℤ:=((zR-zT)/8)
  let h:ℤ:=((zg-zyy)/8)
  exact Qo (jYQ zF zQ zR zT zU zX zY zZz za zd G d s g h n j H c p zg zg1 zh zk zl zm r f e zo zs zth zv zy zyy zzd) (b 109 (gOg (l (q (a (a bxg US) Vk))) (l (q (a (a tX OH) aag))) (l (q (a a7K Xa))) (l (q (a US aah))) (l (q (a (a KU arS) Oe))) (l (o aAC (q (a (a Oa atd) Ri)))) avz (l (q (a fbe (v 8)))) (l (o aEE (q (a (a d1i GR) tX)))) (l (q (a aUd acS))) aCi (l (q (a (a (a bgc Ri) Gq) (v 8)))) (l (o aCj (q (a (a (a bf7 Oe) GR) tX)))) (l (q (a bgc adP))) (l (q (a PZ adr))) (l (q (a Im axg))) (l (q (a b8d ayQ))) (l (q (a (v 8) aeA))) (l (q (a aSc afQ))) (l (q (a aQv a4u))) (l (q (a (v 5) aT7))) (l (q (a (a (a (k 7) Gu) (v 3)) aSi))) (l (q (a (a Kw abD) bMA))) (l (o awd (o (q (a bxg US)) (q (a (a ayT OH) aag))))) ai7 ate (l (q (a (a (a (v 8) Im) atR) SG))) (l (q (a (a (a tX LY) aoU) Rc))) (l (q (a (a Oe OI) agC))) (l (q (a (a Ri Me) ajI))) (l (q (a US auE))) b8e (l (q (a Nn KU))) cmX aKU d21 (l hkg) (l (q (a bf0 agr))) (l (q (a a7z alG))) (l (o hkk (q (a (a (a Oe US) tX) UR)))) (l (o hkk (q (a (a (a Ri OH) (v 8)) TY)))) (l (q (a (a jVqy Ii) (v 1)))) (l (q (a (v 3) KL))) (l (q (a (a jVqy Mb) (v 1)))) (l (q (a (a (a agD Kp) Xy) ahj))) (l (q (a (a (a afg KL) aaG) anC))) (l (q (a (a (a (a d2m agC) IK) (v 8)) TY))) (l (q (a (a (a (a (a Ly Me) ajI) (v 3)) tX) UR))) (l (q (a (a (a (a (a (v 7) OI) MU) abD) (v 8)) (v 2)))) (l (q (a (a (a (a (a Fd Me) Kw) VZ) tX) Gu))) aEz aH6 aGY aAB (l (o (q tX) (o (q bqR) (o (q (a aJw ayQ)) (o (q (a a7B axg)) (o (q (a Im arS)) (q cH7))))))) (l (o aDp aV8)) (l (q (a Kw OK))) (l (q (a MU La))) d2n daI (l (q (a (a Nn am6) OI))) (l (o aUg (q (a (a Mr asn) Me)))) daJ (l fbf) (l (q (a (a (a (a (a (m 15 KL) (m (-20) LQ)) Xy) aJs) aoU) afQ))) (l (q (a (a (a (a ahL O3) (v 8)) (v 9)) Sj))) (l (q (a (a (a bqS aaG) bkF) aG0))) (l (q (a (a (a (a (a bqS Nn) aaG) Dp) (m 6 LH)) Sj))) (l (q (a (a (a (a a4v Nn) (v 8)) afQ) aG0))) (l (q (a aV0 a7P))) (l (q (a Et aJt))) (l (q (a (a abS bqQ) Sj))) (l (q (a (a MU VZ) bqT))) (l (q (a (a (a (a (a Rm af4) LQ) Dp) aeA) Tx))) bkM (l (o (q (a bbD aah)) (q (a OH Xa)))) (l (o (q d2G) (q d2H))) bMy aSd ayR aSf (l (o (q (a d22 ab5)) (q (a (a amf Lr) acS)))) (l (o aFQ b8g)) bw0 bDU (l (o (q (a aQA Et)) (q (a aYu (v 5))))) (l da7) (l (o (q (a (k 5) MI)) (q (a an5 MB)))) (l (o (q (a (k 31) US)) (q (a bVv OH)))) a7H (l cH5) bkW (l (o (q (a bkG ayQ)) (q (a bDV axg)))) (l (o (q (a (k 33) Ri)) (q (a cmY Oe)))) (l (o (q (a (k 29) GR)) (q (a bqI Gq)))) (l hko) (l hj7) (l (o (q (a (k 86) Nn)) (q (a (k (-87)) Mr)))) (l (o (q (a (k (-62)) IK)) (q (a (k 61) (v 3))))) (l d23) (l d2T) (l (o (q (a (k 35) GR)) (q (a bMz Gq)))) (l (o (q (a (k 34) Mo)) (q (a bxd (v 1))))) (l jVqm) (l hjc) (l (o (q (a (a (a (k 6) Gu) (v 3)) aSi)) (q (a (a (a au6 (v 2)) IK) bqQ)))) (l hjd) (l (o (q (a (k (-75)) IK)) (q (a (k 74) (v 3))))) (l (o (q (a (k 109) Oa)) (q (a (k (-110)) KU))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 (l (o (q (a bMz DM)) (q (a (k 35) Dj)))) (b 111 (l (o (q (a aMA OK)) (q (a aV3 La)))) b8h)) (b 113 (l (o (q (a aQA Il)) (q (a aYu GE)))) (b 114 (l (o (q (a a7E Gu)) (q (a (k 23) (v 2))))) (l daQ)))) (b 118 (b 116 a7D (b 117 (l (o (q (a (k 92) Et)) (q (a (k (-93)) (v 5))))) (l (o (q (a (k 95) Kp)) (q (a (k (-96)) KL)))))) (b 120 (b 119 (l hje) (l (o (q (a (a bDQ Gq) Nj)) (q (a (a a7G GR) LH))))) (b 121 (l hjf) bbC)))) (b 129 (b 125 (b 123 fbg (b 124 (l d2X) (l fbb))) (b 127 (b 126 (l (o (q (a (k 46) GR)) (q (a (k (-47)) Gq)))) (l hjg)) (b 128 cmZ (l (o (q (a (k 32) Il)) (q (a bkC GE))))))) (b 132 (b 130 (l (o (q (a aKQ MT)) (q (a aKR Ib)))) (b 131 (l (o (q (a (k 23) MI)) (q (a a7E MB)))) (l hjh))) (b 134 (b 133 (l (o (q (a (k 28) MI)) (q (a bVc MB)))) (l hji)) (b 135 (l (o (q (a (k 150) Et)) (q (a (k (-151)) (v 5))))) (l (o (q (a (a aCh Ni) ab5)) (q (a (a aKP Lr) acS))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (k (-77)) DM)) (q (a (k 76) Dj)))) (b 138 (l (o (q (a (k 29) MI)) (q (a bqI MB)))) fbh)) (b 141 (b 140 (l hkf) (l (o (q (a (k 40) MU)) (q (a cmU Kw))))) (b 142 (l (o (q (a an5 Nm)) (q (a (k 5) Ii)))) (l (o (q (a cmU Gu)) (q (a (k 40) (v 2)))))))) (b 146 (b 144 cm5 (b 145 (l (o (q (a (a daT (v 3)) aSi)) (q (a (a daU IK) bqQ)))) (l (o (q (a (k 46) Il)) (q (a (k (-47)) GE)))))) (b 148 (b 147 (l (o (q (a (k 97) Mo)) (q (a (k (-98)) (v 1))))) (l (o (q (a (a daV (v 3)) aSi)) (q (a (a daW IK) bqQ))))) (b 149 (l (o (q (a daX aSi)) (q (a daY bqQ)))) (l (o (q (a (a (a bgh acT) MB) Kp)) (q (a (a (a (v 3) abO) MI) KL)))))))) (b 157 (b 153 (b 151 (l (o (q (a (k 194) Kp)) (q (a (k (-195)) KL)))) (b 152 (l (o (q (a (k (-195)) IK)) (q (a (k 194) (v 3))))) (l (o (q (a (k 96) Fd)) (q (a (k (-97)) (v 7))))))) (b 155 (b 154 (l (o (q (a (k 48) OK)) (q (a (k (-49)) La)))) (l hjm)) (b 156 (l (o (q (a (k (-198)) IK)) (q (a (k 197) (v 3))))) (l (o (q (a b8c Gu)) (q (a (k 49) (v 2)))))))) (b 160 (b 158 (l (o (q (a (k 99) Ri)) (q (a (k (-100)) Oe)))) (b 159 (l (o (q (a (k 49) OK)) (q (a b8c La)))) fbi)) (b 162 (b 161 (l hjn) (l (o (q (a (k 20) MT)) (q (a bbz Ib))))) (b 163 (l hkc) (l hjo))))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a (a (a (a (a (a bf9 (v 8)) GE) ac2) MB) MU) OI)) (q (a (a (a (a (a (a Gu tX) Il) adb) MI) Kw) Me)))) (b 166 bMx (l (o (q (a (k 30) Il)) (q (a bDW GE)))))) (b 168 (l (o (q (a (k 64) GR)) (q (a (k (-65)) Gq)))) (b 169 (l hkC) (l (o (q (a (k 93) GR)) (q (a (k (-94)) Gq))))))) (b 173 (b 171 (l (o (q (a (k 45) Il)) (q (a (k (-46)) GE)))) (b 172 (l hkD) (l (o (q (a (k 35) MI)) (q (a bMz MB)))))) (b 175 (b 174 (l hkE) (l hkF)) (b 176 (l (o (q (a (k 8) Nw)) (q (a avA Hk)))) (l (o (q (a (k 26) MT)) (q (a bgb Ib)))))))) (b 184 (b 180 (b 178 (l (o (q (a (k 75) Il)) (q (a (k (-76)) GE)))) (b 179 (l (o (q (a (k (-146)) DM)) (q (a (k 145) Dj)))) (l (o (q (a (k 73) MU)) (q (a (k (-74)) Kw)))))) (b 182 (b 181 (l (o (q (a (k 9) Nw)) (q (a aEB Hk)))) (l (o (q (a (k 81) Il)) (q (a (k (-82)) GE))))) (b 183 (l (o (q (a (k 161) Fd)) (q (a (k (-162)) (v 7))))) (l (o (q (a (k 60) MI)) (q (a (k (-61)) MB))))))) (b 187 (b 185 (l (o (q (a (a (a (k 5) Gu) (v 3)) aSi)) (q (a (a (a an5 (v 2)) IK) bqQ)))) (b 186 (l (o (q (a (k 166) GR)) (q (a (k (-167)) Gq)))) (l (o (q (a (a a1l (m (-5) Hk)) Kw)) (q (a (a Ib (m 5 Hk)) MU)))))) (b 189 (b 188 (l hkG) (l (o (q (a b8p ayQ)) (q (a bMo axg))))) (b 190 (l (o (q (a (k 62) Il)) (q (a (k (-63)) GE)))) aMD))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (a (k 47) MI)) (q (a (k (-48)) MB)))) (b 193 (l (o (q (a (k 69) Il)) (q (a (k (-70)) GE)))) (l (o (q (a (k 77) Il)) (q (a (k (-78)) GE)))))) (b 196 (b 195 (l (o (q (a (k 158) GR)) (q (a (k (-159)) Gq)))) (l (o (q (a aKQ Nw)) (q (a aKR Hk))))) (b 197 (l (o (q (a (k 65) MI)) (q (a (k (-66)) MB)))) (l (o (q (a (k 32) MT)) (q (a bkC Ib))))))) (b 201 (b 199 (l (o (q (a (k (-178)) DM)) (q (a (k 177) Dj)))) (b 200 (l (o (q (a (k 91) MU)) (q (a (k (-92)) Kw)))) fbj)) (b 203 (b 202 (l (o (q (a (k 71) MI)) (q (a (k (-72)) MB)))) (l (o (q (a bMz Ib)) (q (a (k 35) MT))))) (b 204 (l (o (q (a (k (-499)) Tx)) (q (a (k 498) Sj)))) (l (o (q (a (k 388) Et)) (q (a (k (-389)) (v 5))))))))) (b 212 (b 208 (b 206 (l (o (q (a (k 99) OK)) (q (a (k (-100)) La)))) (b 207 (l (o (q (a (a (k (-88)) Nw) Kw)) (q (a (a (k 87) Hk) MU)))) (l (o (q (a (k 592) Nn)) (q (a (k (-593)) Mr)))))) (b 210 (b 209 (l (o (q (a (k 204) Ri)) (q (a (k (-205)) Oe)))) (l (o (q (a (a (a (k (-192)) MQ) Nw) Oe)) (q (a (a (a (k 191) (v 0)) Hk) Ri))))) (b 211 (l (o (q (a (k (-402)) IK)) (q (a (k 401) (v 3))))) (l (o (q (a (k 300) O3)) (q (a (k (-301)) LQ))))))) (b 215 (b 213 (l (o (q (a (k 204) Mo)) (q (a (k (-205)) (v 1))))) (b 214 (l (o (q (a (a (a (a (k (-193)) (v 1)) Nw) Kw) OK)) (q (a (a (a (a (k 192) Mo) Hk) MU) La)))) (l (o (q (a (k 603) Oa)) (q (a (k (-604)) KU)))))) (b 217 (b 216 (l (o (q (a (k (-102)) Gu)) (q (a (k 101) (v 2))))) (l (o (q (a (a (a (a (a bkR Gu) MI) KL) US) Lr)) (q (a (a (a (a (a (k 25) (v 2)) MB) Kp) OH) Ni))))) (b 218 (l (o (q (a (a (a (a (a (a aV2 Gq) Ib) bMa) KL) US) Lr)) (q (a (a (a (a (a (a aQz GR) MT) bDX) Kp) OH) Ni)))) (l (o (q (a (a (k 1) abO) MI)) (q (a (a acs acT) MB)))))))))))) (_c 0x13098abab9a445a02b8eba98eb2eac2414887166fa4b3e49048f490f918209110643f82a10cbaae3e114ca4098b9e2e5901faacdbb2ba334bb22e3ee3b6a0bf9b5d52491113385cf172d755c7c0b8643d90ee439c29a5d9171f71db50521be657451248889940c05c316ac09086040baae3e086b4532c2219e6d16dc5bf16ee69764863dc76d41679f5d32a499724a47138315cdd8485f40485bf08861da45bf16ec8574c459f4166d214c84f16de79f6d4f3ebab97522872e83145b316bd01169dd94c45a3757b0b06425eab0365c92490c9149c718a2cb8b262d98b5e808b562d3bb2eaa622d1ed22c5cdbb2ba2423c0c9724a243045299c0806e18ae6ec2809087308b0641f8c3aca6282ebbaa8b3e2cd902f21b249243448489c28083b163c180862513098aba8b2e2c9ae2808b1e42906f349e2eac220ce6520bf6574482be5481e922f50e520da2613157573761209d015c75d4c75975610b16411a0ae8c0be7c93c90e65c6091c3406a18ae6903e2ea2161f51edd2336492486494320c5206c5d442c3ea3dba466c92490c8286618a2ea2d47b748cd9249218c509c184c51750581b2e4924862940508931480b40531201e0786c92200e50f4) (_6 (_8 bR5 (_2 cAw aiL) om5 (_2 alH af9) aja (_2 air aeB) (_2 aeC a2S) (_2 boc a0c)) (_8 a0d (_2 chj aiX) (_2 aD3 Vu) (_2 Qh asp) aiX (_2 a0f akr) (_2 (cAx r4) r5) (_2 (aii r6) (aiY r7))) (_8 (om7 r7) (_2 (om4 r8) (Qp r8)) (adl wa) (_2 (ajl J) (ano K)) (om3 L) (_2 M (om9 t)) (_2 (afi t) (om4 u)) (_2 (Qp u) (aqC w))) (_8 (bR4 w) (_2 (aeD N) (aru wc)) (_2 (a0e O) (_L3 x)) (_2 (_L5 x) (afj y)) (aga y) (_2 (aeY I) (ath I)) (_2 (apS z) (amU z)) (_2 (amu A) (aiD A))) (_8 (show (0<=(-1)*za\/(0<=-2+za\/(0<=-1+-1*zh+4*H\/(0<=-1+zh+-4*H\/(0<=zh+-2*zm\/0<=1+-1*zm))))) by clear*-we;omega) (_2 (akq P) (adQ B)) (aet B) (_2 (adQ C) (aet C)) (azO Q) (_2 (aXu R) (adQ D)) (_2 (aet D) (aXv S)) (_2 (eLK E) (eLL T))) (_8 (show 0<=3*zk+-1*zl+-2*za+-1*zd+6*c+zv by clear*-U;omega) (_2 (eLM V) (awM W)) (_2 (ajW wd) (eLN i)) (_2 (amV F) (show 0<=-1+-2*zk+zs+-1*zd+-2*c+-1*zv by clear*-no;omega)) om6 (_2 aKc bJa) (_2 bBD aLY) (_2 aCY aCY)) (_8 _T (_2 aeI at9) (_2 aCX chn) (_2 _T gyM) cZe (_2 a2T cBD) (_2 aTo _T) (_2 dMg _T)) (_8 _T (_2 dNB gyO) (_2 _T _T) (_2 dMb _T) cY9 (_2 cY9 cZa) (_2 _T gyR) (_2 _T _T)) (_8 _T (_2 bR6 cBD) _T (_2 _T aNO) aeI (_2 jRT _T) (_2 eLT _T) (_2 dL6 a2T)) (_8 _T (_2 _T dMc) (_2 _T gyP) (_2 _T _T) eLW (_2 _T _T) (_2 _T _T) (_2 _T _T)) (_8 _T (_2 _T _T) (_2 _T dMe) (_2 _T _T) dMb (_2 dND _T) (_2 _T _T) (_2 dNE _T)) (_8 _T (_2 _T eLS) (_2 gyQ _T) (_2 _T _T) gyS (_2 gyN eLY) (_2 _T _T) (_2 eLV dMc)) (_8 _T (_2 bob _T) _T (_2 eLU _T) _T (_2 _T _T) (_2 _T _T) (_2 eLT _T)) (_8 _T (_2 _T _T) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T bJc) (_2 _T eLZ)) (_8 _T (_2 _T _T) (_2 _T eLW) (_2 _T _T) _T (_2 _T eLU) (_2 _T _T) (_2 _T _T)) (_8 gyS (_2 _T _T) (_2 _T _T) (_2 _T _T) _T (_2 _T _T) (_2 _T _T) (_2 _T _T))) (by decide+kernel)
 ·let d:ℤ:=((1+zm)/2)
  let r:ℤ:=(max (0) (2*zm-zth))
  let f:ℤ:=(max (0) (zth-d-za))
  let n:ℤ:=((1+f)/2)
  let e:ℤ:=(max (0) (zth-d-za-1+0))
  let j:ℤ:=((1+e)/2)
  let c:ℤ:=((za)/2)
  let p:ℤ:=((zR-zT)/4)
  let s:ℤ:=((zX)/4)
  let g:ℤ:=((zR-zT)/8)
  let h:ℤ:=((zg-zyy)/8)
  exact Qo (jYR zF zQ zR zT zU zX zY zZz za zd d s g h n j c p zg zg1 zh zk zl zm r f e zo zs zth zv zy zyy zzd) (gOa (l fbk) aq2 (l hjC) ape (l (q (a (a d2q Dj) (v 8)))) (l (o awd (q (a (a d2r DM) tX)))) cHZ d2s avB (l (q (a (a (a a1o OI) Dj) (v 8)))) (l (o aAC (q (a (a (a aSe Me) DM) tX)))) daM (l (q (a Oa ab5))) (l (q (a aSc adr))) (l fa2) (l (q (a (v 5) aH7))) (l hjD) (l hjE) ai7 aqo (l hjG) (l (q (a daN aeA))) (l (q (a d2u afQ))) (l (q (a Kp aoU))) (l (q (a Vk La))) cH2 bMw awJ bxc d2v (l (q d2w)) d2x (l (o (q (a bVt DM)) hjH)) (l (o (q (a bVt DM)) hjI)) (l hjL) an7 (l (q (a (v 3) La))) (l hjM) (l (q (a (a (a b8t OK) Xy) ahj))) (l (q (a (a (a daB La) aaG) anC))) (l (q (a hjN TY))) (l (q (a hjO UR))) (l (q (a hjP (v 2)))) aEz aH6 aGY aAB fa5 d2B d2C (l fa6) d2D (l hjQ) (l (o aCj hjR)) (l fa7) d2E (l hjS) (l (q (a hjT LQ))) (l (q hjU)) (l (q (a (a (a (a (a (a (k 1) a4t) LY) aaG) Dp) daO) LQ))) (l (q (a hjV am6))) (l fa8) (l (q (a Et aFM))) (l hjW) (l hjX) (l hjY) cmG (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a a1m Xy) Ri) Kp) Im) Dp) Mo) MB) afQ) (m (-6) La)) ams) (m (-10) Mb)) a7Q) a7N)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a Ii aaG) Oe) KL) LY) (v 9)) (v 1)) MI) aeA) (m 6 La)) an6) (m 10 Mb)) cm6) aYD)))) (l (o (q (a (a (a (a (a (a Kp Nj) (m 7 Ib)) Me) OK) Im) Rc)) (q (a (a (a (a (a (a jVGA LH) d24) OI) La) LY) SG)))) (l cH8) bqK (l (o (q (a (a (a (a (a (a (a (a (a (a Rm aCk) abS) Il) (v 8)) OI) Nj) KL) Dp) MI) OK)) (q (a (a (a (a (a (a (a (a (a aIa aeU) GE) tX) Me) LH) Kp) (v 9)) MB) La)))) (l (o (q (a (a (a (a (a Ri OI) aac) MI) OG) Mw)) (q (a (a (a (a (a bDY Me) TO) MB) PZ) KG)))) (l (o (q (a (a (a (a (a (a (a (a (a UR (v 3)) aYD) Dj) OK) Dp) aeW) Ly) OG) adP)) (q (a (a (a (a (a (a (a (a (a bUW IK) a7N) DM) La) (v 9)) aeX) (v 4)) PZ) adr)))) (l (o (q (a (a (a (a (a (a ahM Il) LH) agr) OG) O3) adP)) (q (a (a (a (a (a (a (k 3) GE) Nj) alG) PZ) LQ) adr)))) aYC aJx (l (o (q (a (a (a (a (a (a (a (a (a (a (a d25 Ii) (v 8)) Lr) Ri) bUX) aac) LH) asn) azL) Im) OI)) (q (a (a (a (a (a (a (a (a (a (a (a d26 Nm) tX) Ni) Oe) cm7) TO) Nj) am6) au5) LY) Me)))) ayR (l (o (q (a aYw abO)) (q (a GE acT)))) (l (o (q (a (a daY aa7) a7N)) (q (a (a daX aaT) aYD)))) (l (o (q (a (a (a (a (a (a (a (a (a OH Nw) OI) Lr) LH) Dj) Mo) MB) Gu) GR)) (q (a (a (a (a (a (a (a (a (a bbD Hk) Me) Ni) Nj) DM) (v 1)) MI) (v 2)) Gq)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a KL (v 2)) (v 3)) aYD) aYz) OI) Lr) agr) Im) PZ) Dp) O3) GE)) (q (a (a (a (a (a (a (a (a (a (a (a (a bkA Gu) IK) a7N) aV9) Me) Ni) alG) LY) OG) (v 9)) LQ) Il))))) (_c 0x7e9c77d25afe44180d85a17d24c48208ecb2809184d817a78918be01a3585189fd27ba6a1a327f252a97209e50122ff92cf4aceaf492c64af8ca6515256e91255c054f495343464ff9729078995ba9a2f8a6b4ef3266ca30464b775155f4057e53d3886c3d392a4f564148a0c04ca9d5e930464b194ca2afad2202bf24a7a1a323c05393fd3647747889c04ceaf4f23c6982ee929631dafb4c8bd6305928e4a1e9a86a2b4880a323f13f9b295cb94639f28052b25f830c0ff25183ca8bb68a99a76bebc2c0288bf272ce9c959bab20ea938a91385a1a2f8efa2fda6b4eb03bc924f7a124fc5e3190c93b807a5136d1f255a47c22720a470ac8c49b99a3218c6ef28bef46926649784c50c5108e7e0c4958bde30bb024939fa49ed627a5134633248fa1b49b64f907e5c5081c4f034a605797c69d249ef2a768c7e48f923700f4a26fa4db483a8f0144122684a0045050460041028450d17c6714d69d80581de589305117e5fd174ef9f20f22138a10868922ff090c7b781335097f79de4888904b2888122631d9a323996153182ee8c6ebe9da84921ef0db2320d86c7509b111e71a340802609216f2a7a30d920e4818c562e991fe8aa6188d1123ec8f7f9722533e41b97112677e0df07d7b4633e86250a88bf273e5c83c8a0c289e1e0d408c5e9ad2a609fac4a6a6460f17cc61f445221b0fab254e5392719f21c0ab320a291a21a42f2669fbb4f0a3158c4e4798c4688f3b61b2578b9043a38e25068f23c6d020091de9915a35f523ac61f445e1e7625c93c9043a3ce2487a71004352a7eb0b3e8c334ed239c8e34248df7d45d7179c430f52289046e64cda54911b6eea2abea7b48f12848c3646bbc286f247fcd90e94af20fc231d22908434640c272b814d3efa307953b526cb90491d922230e01141411834791e3681005794c7ed1a307f0a305b0b42a2273e5c8f32e4124760ba0911c3c1860790f6d127eb0a668c0742fa233ce6d3e4184d8ece285a11001048a1a3be8bf723819f4619a849da4639cf4d90611d9850ac0282f08c322fcf064d624fa30ed4245f79e5f517cd25e6c86290725c761c1e910c7c45ef60493da2ef8c22eced7848b717ad0de4a40904d28a41167baaf245783420c4208ab229c100862811a75228f795e4fd175c411c626044fbd20904312c17044d912ebec6304893794ed335097845e70e82630a1607a714d490bc6305df8826dc3e410e0928403babcafb1a22129251f20823b0e0738046ea785db4d4cd223d2786c821c0e50d4) (_6 (_4 om5 akP af9 (_2 aja air)) (_4 aeB aeC awf (_2 a2S boc)) (_4 a0c a0d chj (_2 Qh asp)) (_4 aiX a0f akr (_2 r5 (aii r6))) (_4 (om7 r7) (om4 r8) (Qp r8) (_2 (adl wa) (ajl J))) (_4 (ano K) (om3 L) M (_2 (om9 t) (afi t))) (_4 (om4 u) (Qp u) (aqC w) (_2 (bR4 w) (aeD N))) (_4 wb (_2 (aru wc) (a0e O)) (aKk x) (_2 (aZ8 x) (afj y))) (_4 (aga y) (aeY I) (apS z) (_2 (amU z) (amu A))) (_4 (aiD A) (akq P) (adQ B) (_2 (aet B) (adQ C))) (_4 (aet C) (azO Q) (aXu R) (_2 (adQ D) (aet D))) (_4 (aXv S) (_2 (eLK E) (eLL T)) (show 0<=1+3*zk+-1*zl+-2*za+-1*zd+6*c+zv by clear*-U;omega) (_2 (eLM V) (awM W))) (_4 (ajW wd) (eLN i) (amV F) (_2 (show 0<=-1+-2*zk+zs+-1*zd+-2*c+-1*zv by clear*-no;omega) om8)) (_4 _T _T azP (_2 bI8 _T)) (_4 _T _T _T (_2 om6 om8)) (_4 _T (_2 aCY _T) cAy (_2 _T _T))) (by decide+kernel)
 ·let c:ℤ:=((za)/2)
  exact Qo (ebG za zd c zk zs zv) hkH (_c 0x49) ⟨Qh,⟨(show 0<=6+2*zk+-1*zs+za+zd+zv by clear*-E;omega),(show 0<=-8+-2*zk+zs+-1*zd+-2*c+-1*zv by clear*-no;omega)⟩⟩ (by decide+kernel)
 ·let c:ℤ:=((za)/2)
  exact Qo (ebG za zd c zk zs zv) hkH (_c 0x49) ⟨Qh,⟨(show 0<=6+2*zk+-1*zs+za+zd+zv by clear*-E;omega),(show 0<=-8+-2*zk+zs+-1*zd+-2*c+-1*zv by clear*-no;omega)⟩⟩ (by decide+kernel)
private def cvY(a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
lemma iPH{zpi zexc zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zs zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)
 (M:0<=zd+zi)
 (s:0<=zyy)
 (z:0<=zy)
 (y:0<=zF)
 (t:zg=0\/zyy=0)
 (B:cvY ze (zy-4*zyy) (4*(zg-zyy)))
 (H:2*zY=zo+2*zg-zl-2*za-4*zR)
 (wc:0<=zg)
 (L:0<zs->zl=2*zs-zo)
 (l:ze=1->zy=(if 0<zg then 1 else 0)/\zF=(if 0<zg1 then 1 else 0))
 (J:cvY zX zY 0)
 (I:cvY zU zZz zY)
 (K:zl<=2*zs-zo)
 (wb:zo=2*zd+zF)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:amR za zh zo zy)
 (r8:adJ zth zo zg)
 (wg:am4 zm zth)
 (N:anX zm zi zk)
 (O:aqz zl zm zth zi)
 (wh:(zy<=1))
 (wk:(zzd>=0))
 (w:amS zo zd zF)
 (P:adJ zQ zd zg1)
 (D:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (wi:ao6 zo zg za zR zth zm zQ)
 (wl:(zg>=0))
 (wm:av7 zT zk zi)
 (Q:aCb zo zg za zR zth zm ze zi zQ)
 (E:aro zX zk zH za zR)
 (G:ao8 zU zo zg zT za zR)
 (R:aqY zZz zo zg zyy za zR)
 (wd:apO zX zY)
 (S:apY zU zZz zY)
 (wn:(((ze=1)/\(zi=0)/\(za=1)/\((zh%4)=0)/\(zh<(2*zm)))->(zm<=1)))
 (wo:anV zg1 zzd)
 (T:(zg=zg1))
 (x:(zy=zF))
 (U:(zl<=((2*zs)-zo)))
 (wj:((zs>0)->(zl=((2*zs)-zo))))
 (wp:(zyy=zzd))
 (wq:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (A:(((((((2*zk)-zs)+za)+zd)+(6*zi))+zv)>=0))
 (V:((((((3*zk)+(2*za))-(4*(za%2)))+(12*zi))+(2*zv))>=0))
 (W:(((((((((3*zk)-(1*zl))+(1*za))-(1*zd))-(3*(za%2)))+(12*zi))+(1*zH))+(1*zv))>=0))
 (wr:(((((((4*zk)-(1*zl))+(2*za))-(1*(za%2)))+(13*zi))+(2*zv))>=0))
 (i:(((zR-zT)%4)=0))
 (we:((zX%4)=0))
 (F:(((zR+zT)-((zR-zT)%8))<=zv))
 (wa:(((zg-zyy)%8)=0))
 :0<=(((((((((0+(4*zk))+((-1)*zl))+(2*za))+((-2)*zd))+(1*zo))+((-6)*(za%2)))+(18*zi))+(2*zH))+(2*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let C:ℤ:=((za+0-0-zm)/2)
  let d:ℤ:=((1+zm)/2)
  let r:ℤ:=(max (0) (2*zm-zth))
  let f:ℤ:=(max (0) (zth-d-za))
  let n:ℤ:=((1+f)/2)
  let g:ℤ:=(max (0) (zth-d-za-0+0))
  let j:ℤ:=((1+g)/2)
  let c:ℤ:=((za)/2)
  let p:ℤ:=((zR-zT)/4)
  let e:ℤ:=((zR-zT)/8)
  let h:ℤ:=((zg-zyy)/8)
  exact Qo (b 32 (b 16 (_W 0 zF zQ zR zT zU zX zY zZz za zd C d e h n j) (_W 16 c p zg zg1 zh zk zl zm r f g zo zs zth zv zy)) (_B 32 zyy zzd zexc ((zk)/2) (zl/2) ((za+(0:ℤ)-(0:ℤ)-zm)/2) ((zm+1)/2) zpi)) (b 32 (b 16 (_W 0 (q (a Wi (m 2 (v 11)))) W3 (o (q (m (-1) (v 25))) (q (a (a (a (m (-1) (v 25)) Wc) Wp) Wb))) (q (a (a (k 1) (v 25)) (m (-2) (v 14)))) (o (q Ww) (q (a (a (a Ww Wc) Wp) Wb))) W6 W7 W8 W9 _f9 (q Wa) (q (v 20)) WF WG WH (q (a (m (-2) (v 11)) (v 21)))) (_W 16 (q (a Wn (v 24))) WI WJ WK (o (q (a (a Wc Wi) Wp)) (q (a (a (a Wc Wi) Wb) WA))) (o (q (a (a Wc Wi) Wp)) (q (a (a (a Wd (v 23)) Wa) (m 2 (v 2))))) (q (a (a (a (a (a Wg Wk) Wa) (v 2)) (v 14)) (v 1))) WL WM WN WE (q (a (v 18) Wx)) (q (a (v 31) Wu)) (q (a Wq (v 0))) WO (o (q Wl) (q (a (a (v 22) (m (-2) (v 28))) (v 27)))))) (b 48 (_W 32 WP WQ (q (a (a (a (a (a (m 3 (v 21)) Wn) Wm) Wh) (m 6 (v 16))) (v 30))) WR WS WT (q (a (a (a (a (a (a (a (k (-1)) (m (-4) (v 21))) (v 22)) (m 4 (v 8))) (m 2 (v 9))) Wg) (m (-2) (v 30))) (m (-12) (v 16)))) WU (o (q (a (k (-1)) Wr)) (q (v 12))) (o (q (m (-1) (v 14))) (q (a (k (-1)) (v 14)))) (o (q WD) (q (a (k (-1)) (v 13)))) WV (o (q (a (k 1) (m (-1) (v 15)))) (q (a (k (-2)) (v 15)))) (q We) (q (v 32)) (q (v 31))) (b 56 (_B 48 (q (v 0)) WW (o (q (a Wq (m 4 (v 32)))) (q (a (m (-4) (v 18)) (m 4 (v 32))))) WX (o (q Wq) (q (a (k (-1)) (v 31)))) (o (q (a (a (a (a (a (k 2) Wb) Wh) WB) (v 28)) Wo)) (q (a (a (a (a (a (k (-3)) Wa) We) Wv) Wl) (v 30)))) (o (q (a (a (a (a (k 1) Wf) (v 3)) (m 2 (v 12))) (m 3 (v 17)))) (q (a (a (a (a (k (-2)) (v 2)) Wt) (m (-2) (v 12))) (m (-3) (v 17))))) (o (q (a (a (a (a (a (a (a Wf Wb) We) Wp) (v 16)) Wk) Wg) Wc)) (q (a (a (a (a (a (a (a (a (k (-1)) (v 2)) Wa) Wh) (v 11)) (m (-1) (v 16))) (v 18)) (v 27)) Wd)))) (_Q 56 WY (o (q (a Wb (m 2 (v 16)))) (q (a (a (k (-1)) Wa) (m (-2) (v 16))))) (o (q (a (m (-3) (v 13)) (v 12))) (q (a (a (k (-1)) (m 3 (v 13))) Wr))) (o (q (a (m 6 (v 13)) (m (-1) (v 17)))) (q (a (a (k (-1)) (m (-6) (v 13))) (v 17)))))))) (_c 0x506a96ac693de130a37aa4f581010d90d52d58d279c26146013550cf672cf35ce406450aa8cba264444c858a38035b8728d5fa26782d0c0a6ad82ced2665113321634af451db8728d5fa06776954d48690d56353c1331b136a6c4532e1d38e0d00128a0148020541cb6486810c32152735ce406450aa8cba264444c858838035b828ccf04d5535c904ced26645131637a28edc1446a319dda553521a43558d4f04cc6c4da9b114cb874d391db828cc3e46875346a3486923358a2263061901a0025140290040c41c00188dcee661b354d0357b5244c08887282877330d962681c3d6c12289811110505404ab211a5aa3288989110c5004517bd3549df276fcdb149d7724113a756f63c8d8d1804d544e7939672d9232d8d36a4b43a869f271e0d6555585525846e1984c89c4e19cab0d5b1605686c11a7c9bf9e7cd554697846154946738349bb646e28cc1fa436a24a8e5583498d36a4b43a995554697844e1f159dcc4db8d1e345b23b9e7c7569b1bdcb86d348760b05472d9232d9366349934e4d7a92d0ea65555f2611387c567730d1e345fcb8ea25c6f486c10baa9010191e88d0e8e8d07dcf7a33f9b2a4d4be6ab302b4ac8a43989ab834513121d4ca0d1508cf672cf35cac7f419556b5154e146625c6a888990b1a70a8a8539ae563fa0caab5a8aa70a3312e354444c858b3862006a02065f514e5356c5815a1b0595f2611f159dcc339c1ac8dc26643681c3358cbea28a2333d5afea9a3379c2ccf82e4d4a48d4262430081c90c419ad45ef542826a8ccf5eaa24cd932e6ca9306d62131e3068198c655832ba3a7c9326cae853498f527b5ac4e1ab7b1e46cc8d5128500a41d00188dc51542826cd5340e1eb609144c08889282828aa14136589a070f5b048a26044449415145260d41046aa3228981110c5004476a125fd60cae7cb1bd484c40c2b068282d497b637a9098518720d8474977a8463f3e4b563519046a689891110707c1a84b99aa0504309c) (_6 (_4 _Z3 axJ aAw aAx) (_4 dKQ dKT _Z2 baQ) (_4 b6w aHM r5 (aox r6)) (_4 (_L1 r7) (_L8 r8) (_L0 r8) (av4 N)) (_4 (aMb O) (_L6 w) (ark w) (_L0 P)) (_4 (bvA D) (show c45 zth zm d za zR by clear*-D;omega) (aAv wi) (show aoQ zo zg za zR j zQ by clear*-Q;omega)) (_4 (aHK G) (_L7 R) (aTF S) (amM T)) (_4 (amM x) (aof x) (aN9 U) (eJS wj)) (_4 (show 0<=2*zk+-1*zs+za+zd+zv by clear*-A;omega) (show 0<=3*zk+-2*za+8*c+2*zv by clear*-V;omega) (show 0<=3*zk+-1*zl+-2*za+-1*zd+6*c+zv by clear*-W;omega) (a9Z i)) (_4 (show 0<=(-2)*zT+-8*e+zv by clear*-F;omega) (aHL wa) (show 0<=-1+-4*zk+zl+4*za+2*zd+-1*zo+-2*zv+-12*c by clear*-no;omega) _T) (_4 _T _T _T _T) (_4 _T (ayA M) s z) (_4 y (_L4 t) (show (0<=(-1)*zy+4*zyy\/0<=(-4)*zg+4*zyy) by unfold cvY at B;clear*-B;omega) (aXV H)) (_4 _T _T _T _T) (_2 _T _T) (_2 _T _T)) (by decide+kernel)
 ·let C:ℤ:=((za+1-0-zm)/2)
  let d:ℤ:=((1+zm)/2)
  let r:ℤ:=(max (0) (2*zm-zth))
  let f:ℤ:=(max (0) (zth-d-za))
  let n:ℤ:=((1+f)/2)
  let g:ℤ:=(max (0) (zth-d-za-1+0))
  let j:ℤ:=((1+g)/2)
  let wf:ℤ:=((zh)/4)
  let c:ℤ:=((za)/2)
  let p:ℤ:=((zR-zT)/4)
  let u:ℤ:=((zX)/4)
  let e:ℤ:=((zR-zT)/8)
  let h:ℤ:=((zg-zyy)/8)
  exact Qo (b 32 (b 16 (_W 0 zF zQ zR zT zU zX zY zZz za zd C d u e h n) (_W 16 j wf c p zg zg1 zh zk zl zm r f g zo zs zth)) (b 40 (_B 32 zv zy zyy zzd zexc ((zk)/2) (zl/2) ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (_P 40 ((zm+1)/2) zpi))) (b 32 (b 16 (_W 0 (q (a (m (-1) (v 25)) (m 2 (v 11)))) (o (q Ww) (q (a (a Ww (m 2 (v 25))) Wq))) (o (q Wl) (q (a (a (a (a (k (-1)) Wl) (v 31)) Wp) Wb))) (q (a (a (k 1) (v 28)) (m (-2) (v 16)))) (q (a (a (k 1) Wb) (m 2 (v 18)))) (q (a (a (v 2) Wt) (m (-4) (v 19)))) (q (a (v 5) (m (-4) (v 12)))) (q (a (a (a (k 7) Wf) (v 3)) (m 8 (v 13)))) (q (a (a (v 20) (m (-1) (v 34))) (m (-8) (v 14)))) (q Wa) (q (v 22)) (q (a (a (a Wb Wn) (m 2 (v 29))) (v 33))) (q (a (a (v 31) Wd) (m (-2) (v 20)))) (q (a (a Wq Wc) (m 2 (v 20)))) (q (a (m (-2) (v 11)) (v 23))) (q (a Ws (v 26)))) (_W 16 (q (a (k 1) (m (-1) (v 33)))) (q (a (a Wc (m (-2) (v 9))) Wu)) (q (a (a Wd (m 2 (v 9))) (v 0))) (q (a (a (m (-1) (v 1)) We) Wv)) (q (a (a (a (a (a Wd Wj) Wa) (v 2)) (v 16)) (v 1))) (q (a (a (a (m 2 (v 5)) Wi) (m 2 (v 8))) (m 4 (v 2)))) (q (a (a (a (m (-2) (v 5)) (v 23)) Wm) (m (-4) (v 2)))) (q (a (a (a (a (a (v 4) Wd) (m (-2) (v 20))) Wt) Wa) (m 2 (v 2)))) (q (a (a (a (a (a Wz Wc) (m 2 (v 20))) (v 3)) Wb) WA)) (q (a (a (a (a (a (v 7) Wd) Wj) (m (-1) (v 34))) Wa) (v 2))) WZ WE (q (a (v 20) (m (-1) (v 21)))) (q (a (v 33) Wu)) (q (a (m (-1) (v 33)) (v 0))) (q (a (a Ws (m 2 (v 30))) Wd)))) (b 48 (_W 32 (q (a (a (a (a (m 2 (v 23)) Wo) Wa) We) (v 32))) (q (a (a (a (m 3 (v 23)) Wm) (m 8 (v 18))) (m 2 (v 32)))) (q (a (a (a (a (a (m 3 (v 23)) Ws) Wm) Wh) (m 6 (v 18))) (v 32))) (q (a (a Wf (v 3)) (m 4 (v 19)))) (q (a WC (m 4 (v 12)))) (q (a (a (m (-2) (v 3)) (m (-8) (v 13))) (v 32))) (q (a (a Wj (v 34)) (m 8 (v 14)))) (q (a (a (a (a (a (a (a (k (-1)) (m (-4) (v 23))) (v 24)) (m 4 (v 8))) (m 2 (v 9))) Wd) (m (-2) (v 32))) (m (-12) (v 18)))) (o (q (a (k (-1)) Wk)) (q (v 18))) (o (q Wk) (q (a (k (-1)) (v 18)))) WV (o (q (a (a (a (a (a (a (a (k (-1)) (v 2)) Wa) (v 12)) (m 2 (v 14))) (v 19)) Wj) Wd)) (q (a (a (a (a (a (a Wf Wb) Wr) (m (-2) (v 14))) Wx) (v 20)) Wc))) (o (q (a (a (a (k (-1)) WD) (m (-5) (v 14))) (v 20))) (q (a (a (v 13) (m 5 (v 14))) Wj))) (o (q (m (-1) (v 16))) (q (a (k (-1)) (v 16)))) (o (q (a (a (k 1) (m 2 (v 13))) Wx)) (q (a (a (k (-2)) (m (-2) (v 13))) (v 19)))) (q We)) (_W 48 (q (v 34)) (q (v 20)) (o (q Wo) (q (a (a (m (-2) (v 30)) Wc) (v 24)))) (q (v 33)) (o (q Wj) (q (m (-1) (v 34)))) (o (q Wj) (q (a (v 33) (k (-1))))) (o (q (a (v 20) (k (-1)))) (q (m (-1) (v 33)))) (q (a (a (a (a (a (m 2 (v 6)) Wd) (m (-2) (v 20))) (v 24)) (m 2 (v 8))) (m 4 (v 2)))) (q (a (a (a (a (a (m (-2) (v 6)) Wc) (m 2 (v 20))) Ws) Wm) (m (-4) (v 2)))) (o (q (a WC (v 6))) (q (v 6))) (o (q (a Wz (v 6))) (q (a (v 6) (m (-1) (v 7))))) (o (q Wr) (q (a (k (-1)) (v 12)))) (o (q Wx) (q (a (k (-1)) (v 19)))) (o (q (a (a (a (a (a (k 1) Wb) Wh) (m (-2) (v 23))) (v 30)) Wy)) (q (a (a (a (a (a (k (-2)) Wa) We) (m 2 (v 23))) Wo) (v 32)))) (o (q (a (a (a (a (a (a (v 2) Wa) (v 12)) (m 2 (v 14))) (v 19)) Wj) Wd)) (q (a (a (a (a (a (a (a (k (-1)) Wf) Wb) Wr) (m (-2) (v 14))) Wx) (v 20)) Wc))) (o (q (a Wr Wf)) (q (a (a (k (-1)) (v 12)) (v 2))))))) (_c 0x541fea03843145e1b023562c4b51acca7f09c5180290014a5ca38b9d35821b23898da089654441346ff9b161a50de662b047008e0324a7b57470354561143cbd8971eca37e456139e90de660a776413f971fa822de8a2638788a20ea6c7b00f8de4f562ce457768c3872c32001d1e0d2193a42382c4298b49129cc5131b0ca6f694410dfe5c59c8ad10f52183d61580205a000b0e9430c8206a5358a07f88a2f529746f62e27042861c2d03424ac2dd7561a4435a94ceae88b72e3f046e59428bc4bfea4beeda3ec9d361a073109611629325ad586f363e546e9140048f8150016dba61d04b01cc4380c92c55d544bd0dc2734a145e25ff525f76d1f64c580e6212c229925318dfe5e823709d12800d1f02a05a00887450f6074b2297c5031c2c707bd4d14b635f87264b5ab0f23ee1713a250012016801a2d0040f80d02907e0621eb62ace032459141c6eb8955d48415bd4913822538a00b40018661d2874acad89924fddd206d7a0a97bf2a52c89c153ca0d0c2e50c43d6c5592c9082a6497bf28e163839a144e78c2905a0080d8b8e91bec6ef096bd03421144e088882802949469be6c60310da142cb18a5adf5437306496d1be6ed7058e036850b28fc7031b6c50f2f511fc22b09d9119c9433f096378df2e029ba7016946cb8a4a3b1bfe15bf4a37446f1e8c5d1e8c5952e1e4521582a07e2e1beeed1b5c250346d328cc6cf1b2c21e458e89d11116706c1d10ede37c87aacda142c592c6f56b7d5244e0a9850681603d2f10f559164b1bd46bbb5438144e414392f1746aa0a270444214010a2b0d8118680d8074a27c1709b2685071bae25577e50470e89d111167005a61959a1a84fe42dfc4517bf6fd2289d10a185003a3c00010d8b965a246ef1b9da9b66dd1afc6b7894e9af6d143650b97a9484e90cd1959a36184fe46df0b7f1145efdbf48a274428694b965a26d9bb46e76a46e31b7c252d4a0b1b6cbd4a438144f59b119e70f05cb2dda36b84a068da6367ac36821645ce89d11116706c1d02c01db84a071b1ea2536a870689c7287630b76e51d6cd2d70842289c1111050a416802069355051382220ca0090e83b70d44a6d50e0d138c5068076a25235ddaa1c1a2714a1c90cfc368d13eefb235b8d664fb84e48c2a2cd0d81186c0d427ccb1024218500b8) (_6 (_4 _Z3 axJ bK0 bK2) (_4 _Z2 baQ aTH b6w) (_4 aHM r5 (aox r6) (_L1 r7)) (_4 (_L8 r8) (_L0 r8) (av4 N) (aMb O)) (_4 (_L2 wh) (_L6 w) (ark w) (_L0 P)) (_4 (bIH Q) (_L3 E) (_L5 E) (aBi G)) (_4 (aHK G) (_L7 R) (aEk wd) (aTF S)) (_4 (amM T) (amM x) (aof x) (aN9 U)) (_4 (show 0<=2*zk+-1*zs+za+zd+zv by clear*-A;omega) (show 0<=3*zk+-2*za+8*c+2*zv by clear*-V;omega) (show 0<=3*zk+-1*zl+-2*za+-1*zd+6*c+zv by clear*-W;omega) (a9Z i)) (_4 (aTG we) (show 0<=(-2)*zT+-8*e+zv by clear*-F;omega) (aHL wa) (show 0<=-1+-4*zk+zl+4*za+2*zd+-1*zo+-2*zv+-12*c by clear*-no;omega)) (_4 _T _T _T _T) (_4 _T _T _T (ayA M)) (_4 s wc (bIG L) z) (_4 (_L4 t) (aXW l) (aKj l) (aXV H)) (_4 (a0w H) (show (0<=(-1)*zX+zY\/0<=zY) by unfold cvY at J;clear*-J;omega) (show (0<=(-1)*zU+zY\/0<=zY+-1*zZz) by unfold cvY at I;clear*-I;omega) _T) (_4 _T _T _T _T)) (by decide+kernel)
 ·let d:ℤ:=((1+zm)/2)
  let r:ℤ:=(max (0) (2*zm-zth))
  let f:ℤ:=(max (0) (zth-d-za))
  let n:ℤ:=((1+f)/2)
  let g:ℤ:=(max (0) (zth-d-za-1+0))
  let j:ℤ:=((1+g)/2)
  let c:ℤ:=((za)/2)
  let p:ℤ:=((zR-zT)/4)
  let u:ℤ:=((zX)/4)
  let e:ℤ:=((zR-zT)/8)
  let h:ℤ:=((zg-zyy)/8)
  exact Qo (b 32 (b 16 (_W 0 zF zQ zR zT zU zX zY zZz za zd d u e h n j) (_W 16 c p zg zg1 zh zk zl zm r f g zo zs zth zv zy)) (_B 32 zyy zzd zexc ((zk)/2) (zl/2) ((za+(1:ℤ)-(0:ℤ)-zm)/2) ((zm+1)/2) zpi)) (b 32 (b 16 (_W 0 (q (a Wi (m 2 (v 10)))) W3 (o (q Ww) (q (a (a (a (a (k (-1)) Ww) Wc) (m (-1) (v 10))) Wb))) W6 W7 W8 (q (a (v 5) (m (-4) (v 11)))) W9 _f9 (q Wa) (q (v 20)) WF WG WH (q (a Wi (m 2 (v 29)))) (q (a (m (-2) (v 10)) (v 21)))) (_W 16 (q (a Wn (v 24))) WI WJ WK (o (q (a (a Wc Wi) (m (-1) (v 10)))) (q (a (a (a Wc Wi) Wb) WA))) (o (q (a (a Wc Wi) (m (-1) (v 10)))) (q (a (a (a Wd (v 23)) Wa) (m 2 (v 2))))) WL (q (a (a (a (a (k (-4)) (m 2 (v 5))) (m (-1) (v 21))) (m 2 (v 8))) (m 4 (v 2)))) (q (a (a (a (a (k 4) (m (-2) (v 5))) (v 21)) Wm) (m (-4) (v 2)))) WM WN WZ WE (q (a (v 18) Wx)) (q (a (v 31) Wu)) (q (a Wq (v 0))))) (b 48 (_W 32 WO WP WQ (q (a (a (a (a (a (a (k 1) (m 3 (v 21))) Wn) Wm) Wh) (m 6 (v 16))) (v 30))) WR (q (a WC (m 4 (v 11)))) WS WT (q (a (a (a (a (a (a (a (k (-3)) (m (-4) (v 21))) (v 22)) (m 4 (v 8))) (m 2 (v 9))) Wg) (m (-2) (v 30))) (m (-12) (v 16)))) WU (o (q (a (a (a (a (k (-2)) (v 2)) Wt) (m (-2) (v 12))) (m (-3) (v 17)))) (q (a (a (a (a (k 1) Wf) (v 3)) (m 2 (v 12))) (m 3 (v 17))))) (o (q (a (a (a (a (a (a (a (a (a (a (a (a (v 23) (v 2)) (v 3)) (m 3 (v 17))) (m 3 (v 13))) Wd) (v 27)) WB) (v 22)) Wl) Wh) Wo) (v 12))) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-1)) Wi) Wf) Wt) (m (-3) (v 17))) (m (-3) (v 13))) Wc) Wg) Wv) Wn) (v 28)) We) (v 30)) Wr))) (q We) (q (v 32)) (o (q Wl) (q (a (a (m (-2) (v 28)) (v 27)) (v 22)))) (q (v 31))) (_B 48 WW (o (q Wk) (q (a (v 31) (k (-1))))) (o (q (a (v 18) (k (-1)))) (q Wq)) WX (o (q (a (a (a (a Wb Wh) WB) (v 28)) Wo)) (q (a (a (a (a (a (k (-1)) Wa) We) Wv) Wl) (v 30)))) (o (q (a (k 1) Wp)) (q (a (k (-2)) (v 11)))) (o (q (m (-1) (v 17))) (q (a (k (-1)) (v 17)))) WY))) (_c 0x38b12d45232c2c28146124b12d45232c1c281462b7c32046c34737126702141f116462d6c58196be4c223958e4e29d8e671a8c6912e3386462e145179b0ea4b0a6f888e6e24ce045a8a575a95fe29db22ce8a5e38d95f6da13634f9715a21644e0106095ef52a9302b2316b62bcc52f2bbcaeb14ecae71cce91a422e3ca0e057186408c300640d0146c723125419c56d95ae08ad3b04acf8b4acbe45668c2b30d2c47272397e1382958e28c1a94537c475332e8a1111b2163ce14df111c9c8e5e56185ad853314e4821cac7272afc5198a28442c79c022fd4e45276a4abb0b5e56c2998e3e08ab714ad91be233f45069c362fd1c8d39b24ab3149da914cc71f55591794aaf14bc71b2aadb0cde5538a57c8ded142850704e4320461903106e0a4ed483610c1b30d2c47154654fe138296b38a9baa410a3ec8a09119a50d4c34b12a5f091d8296a291b3228a01119250b82a4cb1024218520e145ca8fc27052d673120851f6450488ca282a0a363941306a9a0588a3e48a01119050502a2ca8701c218540a3639410458b3228a01118c5004) (_6 (_4 _Z3 axJ bK0 bK2) (_4 _Z2 baQ aTH b6w) (_4 aHM r5 (aox r6) (_L1 r7)) (_4 (_L8 r8) (_L0 r8) (_L9 wg) (av4 N)) (_4 (aMb O) (_L6 w) (ark w) (_L0 P)) (_4 (bvA D) (show c45 zth zm d za zR by clear*-D;omega) (bIH Q) (aKk E)) (_4 (aZ8 E) (aHK G) (_L7 R) (aEk wd)) (_4 (aTF S) (amM T) (amM x) (aof x)) (_4 (aN9 U) (show 0<=2*zk+-1*zs+za+zd+zv by clear*-A;omega) (show 0<=3*zk+-2*za+8*c+2*zv by clear*-V;omega) (show 0<=1+3*zk+-1*zl+-2*za+-1*zd+6*c+zv by clear*-W;omega)) (_4 (a9Z i) (aTG we) (show 0<=(-2)*zT+-8*e+zv by clear*-F;omega) (aHL wa)) (_4 (show 0<=-3+-4*zk+zl+4*za+2*zd+-1*zo+-2*zv+-12*c by clear*-no;omega) _T _T _T) (_4 (ayA M) s (bIG L) z) (_2 (_L4 t) (aXW l)) (_2 (aKj l) (aXV H)) (_2 _T _T) (_2 _T _T)) (by decide+kernel)
 ·let c:ℤ:=((za)/2)
  exact Qo (b 16 (_W 0 za zd c zk zs zv zexc ((zk)/2) zl zF (zl/2) zth zR zo zyy zg) (b 24 (_B 16 zzd zm ((za+(1:ℤ)-(1:ℤ)-zm)/2) ((zm+1)/2) zT zy zh zQ) (b 28 (_Q 24 zg1 zpi zX zY) (_P 28 zU zZz)))) (b 4 (_Q 0 W0 W1 W2 W4) (_P 4 (q We) W5)) (_c 0x39) (_4 (_2 _Z2 (show 0<=6+2*zk+-1*zs+za+zd+zv by clear*-A;omega)) (_2 (show 0<=-19+-4*zk+zl+4*za+2*zd+-1*zo+-2*zv+-12*c by clear*-no;omega) (bIN K)) y (b3K wb)) (by decide+kernel)
 ·let c:ℤ:=((za)/2)
  exact Qo (b 16 (_W 0 za zd c zk zs zv zexc ((zk)/2) zl zF (zl/2) zth zR zo zyy zg) (b 24 (_B 16 zzd zm ((za+(1:ℤ)-(1:ℤ)-zm)/2) ((zm+1)/2) zT zy zh zQ) (b 28 (_Q 24 zg1 zpi zX zY) (_P 28 zU zZz)))) (b 4 (_Q 0 W0 W1 W2 W4) (_P 4 (q We) W5)) (_c 0x39) (_4 (_2 _Z2 (show 0<=6+2*zk+-1*zs+za+zd+zv by clear*-A;omega)) (_2 (show 0<=-19+-4*zk+zl+4*za+2*zd+-1*zo+-2*zv+-12*c by clear*-no;omega) (bIN K)) y (b3K wb)) (by decide+kernel)
