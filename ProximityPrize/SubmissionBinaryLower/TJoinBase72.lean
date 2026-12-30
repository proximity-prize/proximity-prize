import ProximityPrize.SubmissionBinaryLower.P8Pay74x0
import ProximityPrize.SubmissionBinaryLower.P8Small74
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.ExtraLong74
import ProximityPrize.SubmissionBinaryLower.TOneMove73
import ProximityPrize.SubmissionBinaryLower.F3PayNo73
import ProximityPrize.SubmissionBinaryLower.F3PayYes73
import ProximityPrize.SubmissionBinaryLower.TLocalF2Nosingle73
import ProximityPrize.SubmissionBinaryLower.PureAt72
import ProximityPrize.SubmissionBinaryLower.MarkAt71
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TU3lo70
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.TLongWide69
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZHLast70
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TZ5Log67
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.TU3hi70
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72E
set_option Elab.async false
set_option linter.all false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x2044508140f8c1e18346058409080f10141020a0310030804
private def _h1:=0x804420426040203e103a683618349030402e4022401c101a100cc0021800
private def _h2:=0x1411a0221042207820e9c19202e4058808900e081a50208022c033802
private def _h3:=0x2090a1188213040207c20e8c1948301048808040f081a102820330014000
private def _h4:=0x80950121820103e1074a0db4194830405ca0a1011201c103420330014000
private def _h5:=0x208480f041d0834206420c0416202010344040c045002
private def _h6:=0x9044283e08382832302c2814480e380c
private def _h7:=0x40522028681298080083c141a120c0405c282a1012080781038681a30080e028c0044000
private def _h8:=0x81490252040107820c841808284044207040d10122020a02a8012000
private def _h9:=0x1842c10083620c902c205180e2022806
private def _ha:=0x1600e1b2036d900d0008321f80c03f02e25c0b02902a702098290221ac078d900c2d600887800
private def _hb:=0xb0038d900680040c87a81807e02e2170581480a9b98130520222b403c00e048d9004167802
private def _hc:=0x30c0e858038d900d0008320fc0b82902a3120982902212e0783f012186030778081da00848800
private def _hd:=0x58038d900d0008320fc0b8c302c0a40a84a0260a4088ad01e0fc048d90081ea01876802
private def _he:=0xdd8139b804c00a120500424ec100d9034c0e0b1bb026334089bb02087a071bb0169fc04939806432009d5800
private def _hf:=0x5204e5804c00848d48423f040a20380b034c48302902e5982c290242901e6c81c3f012768023d800
private def _hg:=0x8e4058ae80560050482760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d400255a000
private def _hh:=0xcec0580050484630422760401b803657403247903002d82a1b802819a02243d01c33b0183430123d400255a000
private def _hi:=0xb305e5805c008483f0461004284032c782c290226c81cad012f38060880242800
private def _hj:=0x520b8dc05a008241f811a0a084438367281852e0a887050520226c80e29c049880049f800
private def _hk:=0x5705e2c02e0021207e08cee04220c194820c085054290223640e0a00491b004c7800
private def _hl:=0xa920585df05e2d805c004848237046df2842020036fc483009882a0200281710223d081c2a481a66180288b800
private def _hm:=0x2b41694e0a108062004241d0118580843f040e041f10e0b058050290223640e2100416b0055d800
private def _hn:=0x358178a40a852058d90310021219208c3f0401601b0a40b858050290241480f1b207029034aa0126c80839e0181700409800
private def _ho:=0x34305e9aa0582d806200284821e04613b0408c283e0dc03604082a0dc0280cd02221e81c26a81a16c01038b80244e800
private def _hp:=0x7541797d8642901533b062058128010480521187e04010e0d85202e1600a052024148078d901c5a20499d81088401802802
private def _hq:=0x55056008482c0463f040598361a8304382c2c028290226c81c538122a8105800862002b5000
private def _hr:=0x5705e5805c008483f046ee03e41832328304282a290226c81c280128d802c7800
private def _hs:=0x5b050200625b84a008483f0402c036a00328b82c2c028290226c81c81012100104380634802
private def _ht:=0x8106029c14137062a4a128008480fc1002c0360520c88b8300b00a0290221b20709b8104d4020b5802
private def _hu:=0x15d0c1d884a00c242f41010806d7483235c1826e0a9080507b022a2c0e3ea049d801126002
private def _hv:=0x360056ff60583f40600670500018480bd04008403607802a08402807b02214581c3fd81a0c70121b000e225808159802
private def _hw:=0x2091050443f0213760d855068e50306e0161600a0a4044d901c2c00a29c049880050d800
private def _hx:=0x574178018482f4113a603c2100d9748321ae0c09b82a2100a07b0225160704c01275200b06800
private def _hy:=0xcec0bc0080481f80224a980f058006c6240320b7018026e0a858005029002236400e07f40492b6004fbb000
private def _hz:=0x105e10b90160828083410544068408080a
private def _hA:=0x1660c05805e840280021207e08c4382c148111b20715a024840103a0053ce0181100442800
private def _hB:=0x3430601b805e58a05804004a00284813b0467d88400ad0388c28300cd02221e81c16281a02000e38b8024ad800
private def _hC:=0x2d82a148162c00a05b84c004240fc0f8580682c02a148111b20702903481012580082800288700c34802
private def _hD:=0x9050284008382832302c480e380c28082806
private def _hE:=0x204188a7054148161600500021227e0460fc0f82c0342800c02c02a0a40886c81c052068b0010482020b5802
private def _hF:=0x306820d883240b0814603980c2022806
private def _hG:=0x7d4151c302c0220640030902f410ade02002903816c06c2100d04201507b02228b03838606934c04220802
private def _hH:=0xd901b20406e224130aa04a0021203f03e0b60d82c0340b00a829022204068538121540404500a10e01862002
private def _hI:=0x1e8401b1458037001204803fa08c20e410046e01f021e838080d06c08240c831801505c402214580342ef80486e40010b0b000
private def _hJ:=0x51601b80240901fd04641c82023700f843d07040683610481918c00a8b88044f4201c28b00c2ef8049b90004b0b000
private def _hK:=0x55383cd1b231a004ad87a18f6f6c4743fd53791677519b4243c792d87e2520d85af8791d6d06c051677521b8103a4480cd8
private def _hL:=0x47bf88a5df42dc95c9ef8581422c6cfbf88a5b734365f51b46cb56bad9f7f114b6ce0cb30436c4a3b6859f2504a70070d8d0d97da6c129c01c36d5383ce9b1588f692d8
private def _hM:=0x560508b1b094e00e2d916e4ae4f7c3fd0d97d46d1b2d5aeb6d1677589b0f7f114adad0d97e96c94e86cbed3715383ce9b1588f692d8
private def _hN:=0x12868490241c9114115c38b1a000
private def _hO:=0xaa7079d36269fb221b0c733770d81e863db6c0c68012b6090f1df5b5e863dabb222ceea4367d0c7b5715fd0c7b5751d0ff64dcf431ed5c9b2d5ac3644878ef9b23a44808d8
private def _hP:=0x22627cd38f87fcf33d6c3e0805eb6cff9e679b6d4dea3380d873673546c0ae0a9363e4ff9e679b15cff9e679b334fd8f8dcc1966086c2627cd2b7337f983db02bf53450f8
private def _hQ:=0x3ec23044db7fcf32d6c3f25380386c15890f1f536243c790db05ae2962d93fe79966c3f3fe79966d1ff3ccb36626d09e1b04a70070db2dc95c96cffcf333b6921e3c9db13fbf66cd8
private def _hR:=0x31677522da31a004b6c3f0b21615ce6cb9c029fb637b212095361a628c5764e2f2e0d81e863db6c9ff3ccf3691677531b0ffc4aacd8
private def _hS:=0xc2c2b9db71cd9cd51b01890f1de6da42c2b9d6f09028fdb610b0ae75b4858573ad854e0f426c460f0b6b606340095b231a004ad8365ab586c0f431edb7090f1df5b0bd01f0ed8
private def _hT:=0x89028fdb61fc7c4e5b225386c3afc7d978fb6c366399baeb6a5386c39b0fe5386c39b529c361cd81d9acb817c09d207cd3e1f65e3edb6989f34ad920af4ab47c48147eae58e66ee1b1ea89fa2d8
private def _hU:=0x6b946399b099def1ad931a004b6c8a2cbefb668b2fbd76191677522d9a2cbef5c57a2cbef5caa707a13628242ce1b66cb56b0d81e863db6d133bde33652ad0d11b109f169cd8
private def _hV:=0x154e0f3a6c63dee743610b0ad75b831a004ad972dcda86f0fd0c7bd70fc6eac825b68b3ba90d8f431ed5d7a18f6ae485856b9b23a44808d8
private def _hW:=0x3b2d5ac6d8af782396ca2ceea6b686340095b11677522de21615b36c00d96ad61b27eeccb0d994c88d56c921e3ca36090f1e51b28b3ba90def431ed5dabde08e364cdfe609b0a143b0ed8
private def _hX:=0x13d0c7bf6d7a18e8ae86340095b3e86398be0fa18f7ae1902355727a18f70d8ae8b3ba90d8f431ed5c890f1e036c85856b9b07d07366d8
private def _hY:=0x8f431feb6240a3f57631a004ad81e863df6f63400f2e0c5b63a0b82db1d05cfa18f7ae0b7257c9b07a18f70db365ab586c7a18f6af44878ef9b05e80f86d8
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_le (_a (_s (_m 4 _v11) (_m 3 _v4)) _v0) (_s (_m 2 _v5) _v2))
private abbrev _q1:=(_le (_s _v3 _v1) (_m 2 _v14))
private abbrev _q2:=(_le (_m 2 _v14) (_s _v3 _v1))
private abbrev _q3:=(_le _v6 (_a (_m 2 _v13) (_n 1)))
private abbrev _q4:=(_le _v7 (_a (_m 8 _v12) (_n 4)))
private abbrev _q5:=(_al (_le (_s (_a _v6 (_m 2 _v7)) (_m 2 _v2)) _v5) (_le (_s _v3 (_m 2 _v2)) (_m 2 _v5)))
private abbrev _q6:=(_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 _v4)) (_m 30548997 _v0)) (_m (-149454771) _v11)) (_m 72998221 _v5)) (_m 54000008 _v3)) (_m 18998218 _v1)) (_m (-16003566) _v2)) (_m (-72998215) _v7)) (_m 13008915 (_m 2 _v13))) (_m 72998217 _v10)) (_m 16003566 (_m 8 _v12))) (_m 45016047 _v1)) (_n 0))
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
namespace FP2x940
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.branch 4 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 10)))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 10))))) (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.branch 10 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 11))) (.num (4))))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.var 9) (.num (1))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 12))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))))) (.branch 15 (.leaf (.le (.num 0) (.var 7))) (.branch 16 (.leaf (.le (.num 0) (.mulL (-1) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))))))) (.branch 20 (.branch 18 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2)))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 9))) (.mulL (-8) (.var 11))) (.mulL (-2) (.var 12))) (.num (-1))))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11)))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (-1)))) (.le (.num 0) (.var 12)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 10))) (.le (.num 0) (.add (.var 10) (.num (-1)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 20 (.sum 15 3 0x100a040e0814) (.step 21 (.sum 13 3 0x40a9030812) (.step 18 (.step 17 (.sum 15 11 0x40aa014082640492089410201e2018201b0011800) (.sum 16 12 0x302ac028182610245822601e5016281018063804f802a800)) (.step 13 (.step 22 (.sum 18 13 0x802c200aa002810099002414070a81a2a04890100e03840089c008a800) (.sum 17 14 0x1e058502aa0140a099003c101a500b040489020780a5003120133004f800)) (.step 17 (.sum 16 12 0x302ac028182660243822601e381a2810200c1806f8027000) (.sum 16 12 0x302ac028182660242022601e381a281018063804f802a800))))))
  h (by decide +kernel)
end FP2x940
namespace FP2x941
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 12)))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 12))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 14)))))) (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 14))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 13))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10)))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 11) (.num (1)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 15))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 15))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 16)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 16))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6))))))) (.branch 23 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.branch 24 (.leaf (.le (.num 0) (.mulL (-1) (.var 9)))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-1) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7))))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-4) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 11))) (.mulL (-8) (.var 13))) (.mulL (-2) (.var 16))) (.num (-1))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (2)))) (.le (.num 0) (.add (.var 12) (.num (-3))))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (-1)))) (.le (.num 0) (.var 16)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 15))) (.le (.num 0) (.add (.var 15) (.num (-1))))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (1)))) (.le (.num 0) (.add (.var 14) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 13))) (.le (.num 0) (.add (.var 13) (.num (-1))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 21 (.step 26 (.step 30 (.step 31 (.step 32 (.step 33 (.sum 13 3 0x4109050812) (.step 34 (.sum 15 13 _h0) (.step 27 (.sum 16 15 _h1) (.step 35 (.sum 15 15 _h2) (.step 36 (.sum 15 16 _h3) (.step 37 (.sum 15 16 _h4) (.sum 17 15 0x1012820902846101d1a0c90060082e041602088f040081c100d0a042b004b000))))))) (.step 38 (.sum 13 5 0x104c41920b101880a) (.step 39 (.sum 15 15 0x81390262840107420d041808284040206840c08122020403a8012000) (.sum 14 6 0x813903e20c8816203080a)))) (.step 39 (.sum 17 15 0x58139e07c283a2418040a85050a020140d16060702448103c07340233004b000) (.step 40 (.sum 15 4 0x80a0813840d0816) (.sum 15 12 0x80a020e841a1032106020a10100812202060228012000)))) (.step 33 (.sum 13 3 0x4109050812) (.sum 15 12 _h5))) (.sum 17 13 0x283a3c1a120c13058102a1414280805034381224081602330043800)) (.step 26 (.step 30 (.step 33 (.sum 13 3 0x4109050812) (.step 31 (.step 32 (.step 34 (.sum 15 13 _h0) (.step 28 (.sum 16 15 (_x0 _h1 145 0x2001203f003e00000007)) (.step 27 (.sum 16 15 (_x0 _h1 178 0x1000901f801f)) (.step 35 (.sum 15 15 _h2) (.step 36 (.sum 15 16 (_x0 _h3 167 0x200240fc01f)) (.step 37 (.sum 15 16 _h4) (.sum 15 13 0x204a107420e0819083010582099010081a202060228012000))))))) (.step 38 (.sum 13 5 0x104c41920b101880a) (.sum 15 13 0x104c4080410841d0834106420c1010081a2020203a8012000))) (.step 39 (.sum 15 14 0x1027203e208420e841a08304040206840c1010201ca0228012000) (.sum 15 13 0x204e208420e841a10321060808040d0816202060228012000)))) (.step 33 (.sum 13 3 0x4109050812) (.sum 15 12 _h5))) (.sum 16 13 0x183a50343830582c082a18286020181a181228102808f8022000)))
  h (by decide +kernel)
end FP2x941
namespace FP2x942
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 2))))) (.branch 4 (.leaf (.le (.num 0) (.var 5))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 10)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.branch 8 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 12))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 12))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 11))) (.num (4))))) (.leaf (.le (.num 0) (.add (.var 9) (.num (1))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1))))) (.branch 14 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 7))) (.var 9))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-4) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 9))) (.mulL (-8) (.var 11))) (.mulL (-2) (.var 13))) (.num (-1))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (1)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2))))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 19 (.sum 13 3 0x409903080e) (.step 20 (.sum 16 13 0x10283026182460221020381c181a1814280c08082006f8021000) (.step 21 (.step 22 (.step 23 (.sum 17 13 0xf82e5015280a0204c082410111608010340814300614028e00d3804) (.step 24 (.sum 15 13 0x2830505c80b081308242044207900e10161028204b0013000) (.sum 16 12 0x28303026182458221020601c101a08161814280cf8021800))) (.sum 16 13 0x402c3026182458221020381c081618141010280c2806f8021800)) (.sum 16 12 0x182a3026182458221020381c101a08161814280c2806f802))))
  h (by decide +kernel)
end FP2x942
namespace FP2x943
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 12))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 14))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 14))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 13))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))) (.branch 18 (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 15)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 15))) (.num (1))))) (.branch 21 (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 16))) (.num (1))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.mulL (-1) (.var 9))))) (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8)))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (5) (.var 0)) (.mulL (4) (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL (4) (.var 7))) (.num (2))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.branch 31 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-4) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 11))) (.mulL (-8) (.var 13))) (.mulL (-2) (.var 16))) (.num (-1))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1))))))))) (.branch 35 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 12))) (.le (.num 0) (.add (.var 12) (.num (-1)))))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (-1)))) (.le (.num 0) (.var 16))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (1)))) (.le (.num 0) (.add (.var 14) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (2)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))))))) (.branch 45 (.branch 42 (.branch 40 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 15))) (.le (.num 0) (.add (.var 15) (.num (-1)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 13))) (.le (.num 0) (.add (.var 13) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (2)))) (.le (.num 0) (.add (.var 14) (.num (-3))))))))) (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (7)))) (.le (.num 0) (.add (.var 15) (.num (-8)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (4)))) (.le (.num 0) (.add (.var 12) (.num (-5)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (3)))) (.le (.num 0) (.add (.var 14) (.num (-4)))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (4)))) (.le (.num 0) (.add (.var 14) (.num (-5))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (6)))) (.le (.num 0) (.add (.var 12) (.num (-7)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (5)))) (.le (.num 0) (.add (.var 14) (.num (-6))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 31 (.step 32 (.step 33 (.sum 14 9 0x1842c10083e20d883240b0814603a006) (.step 34 (.sum 16 8 _h6) (.step 35 (.sum 14 11 0x1046410183e20c902c2050812203880c8018804) (.step 36 (.sum 13 3 0x4121054814) (.step 29 (.step 37 (.sum 18 14 0x98128504828118b04442108283c5a0e8083828088281c260685810780091800) (.sum 16 9 (_x2 _h6 114 0x30128001 50 0xd))) (.sum 16 8 0x9040283e283a08382832302c480e380c)))))) (.step 36 (.sum 13 3 0x4121054814) (.step 38 (.step 39 (.step 33 (.sum 15 14 0x1421204ea09860f8c19302c204c408080b18141024a0390030804) (.sum 17 17 0x98421027101206080203c1c19040b0204c8022081008070202c381424090604270047000)) (.step 37 (.step 35 (.sum 17 17 0xd0464027081216080503e081e060c8805c4024200f04070302868122c082602a200c5802) (.step 29 (.step 40 (.sum 15 17 0x2050608c8128824083c507420c901810264044408040e081a202c20530014000) (.step 41 (.sum 17 17 _h7) (.sum 15 15 _h8))) (.step 42 (.step 40 (.sum 15 17 0x405090a9011a0261048107860e8c19182c404c8089010081c402c803b0014000) (.step 41 (.sum 17 17 _h7) (.sum 15 15 _h8))) (.sum 15 15 0xa1510251048408020f041d08326060808840e081a202440428012000)))) (.sum 16 9 (_x2 _h6 115 0x18094001 50 0xd)))) (.step 37 (.sum 15 15 (_x0 _h8 76 0x60003300800000000000280a507c0018007)) (.step 43 (.sum 15 4 0x80ac812840e0818) (.step 44 (.sum 15 15 (_x0 _h8 76 0x1802b00e000c30e80038001001800006018007)) (.step 45 (.step 46 (.step 33 (.sum 16 15 0x2842505c205ac058183e1832102610203018101618140812280e20060804) (.sum 17 17 0xa042202d38160a090283c2c190809940442020140e0e060402c581430090601b00048000)) (.step 47 (.sum 15 15 (_x0 _h8 76 0x3000b300800000000000280a507c0018007)) (.sum 17 17 0xe05e202d14120507858321013280884040281c1c0c08058b028601250050601b00048000))) (.step 47 (.step 46 (.sum 15 16 0x60b9817a02d10481078a0d90172024403c2070c0d180e1015601b0011800) (.sum 17 18 0x200b9e05e202d060f0306858301017060a840484022100f06070f034201240082202a00048000)) (.step 48 (.sum 15 4 0x80c0817840e0818) (.step 49 (.sum 16 14 0x4062c0603048183c103628326022101a28143012600a2806f0025000) (.step 50 (.sum 18 14 0x58192006210120203c060e00836280c880220807080182805040122c0394002) (.step 51 (.sum 15 15 (_x0 _h8 76 0xd0017300800000000000280a507c0018007)) (.sum 16 14 0x20663048183c103628326022181c081828143012600a2806f0025000))))))))))))) (.step 32 (.step 33 (.sum 14 9 _h9) (.sum 16 13 0x6042503e183c10362832082c182a6022181c401430122806f002)) (.step 36 (.sum 13 3 0x4121054814) (.step 37 (.sum 15 15 0x81288242040407c20f041908304044207040d0814202440414055002) (.step 43 (.sum 15 4 0x80ac812840e0818) (.sum 16 13 0x40563048503e183c103628326022101c28143012600a2806f002))))))
  h (by decide +kernel)
end FP2x943
theorem payF2x94 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a) (sp:2*w<=r+2*i\/w+e<=r+g+i):
 0<=(20)*i+(-12)*b+(-9)*v+(4)*k+(3)*r+(1)*e+(-1)*w+(-4)*g+(4)*D+(1)*(g-g%8)+(3)*(if 0<g then e else 0)+(1)*(a-a%2):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .have mt:=mth g0
  have mz:¬(r=1/\w=1):=fun p=>msm g0 p.1 p.2
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f4:0<=(-1)*i + (-1)*v + (1):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=i + k:=by clear * - ki;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f22:0<=D + (1):=by clear * - lo;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f28:(0<=k + (2)*w + (-2)*g + (-1)*a\/0<=(2)*k + (-1)*r + (2)*w):=by clear * - sh;omega
  have f31:0<=g:=by clear * - g0;omega
  have f32:0<=(-1)*g:=by clear * - g0;omega
  have f33:0<=i + r + (-1)*w:=by clear * - wi;omega
  have f35:(0<=(-1)*v\/0<=r + (-2)):=by clear * - z3 vn ii iv;omega
  have f38:(0<=k + (-1)*r + w + D\/0<=(-1)*k + r + (-1)*w + D):=by clear * - zl;omega
  have f42:0<=(-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-1)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1):=by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f43:(0<=(-1)*(g/8) + (-1)\/0<=(g/8)):=by clear * - ii;omega
  have f44:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  have f45:(0<=(-1)*((r-e)/2)\/0<=((r-e)/2) + (-1)):=by clear * - ii;omega
  exact FP2x940.cert (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf D) (.leaf ((r-e)/2))) (.branch 12 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f4,⟨f5,f7⟩⟩⟩,⟨⟨f8,⟨f9,f10⟩⟩,⟨f11,⟨f12,f17⟩⟩⟩⟩,⟨⟨⟨f22,⟨f27,f28⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f35,⟨f38,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f2:0<=b:=by clear * - bn;omega
  have f3:0<=v:=by clear * - vn;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=(-1)*e + (1):=by clear * - eu;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=z:=by clear * - zn;omega
  have f14:0<=g + (-4)*(g/4):=by clear * - gd;omega
  have f15:0<=(-1)*g + (4)*(g/4):=by clear * - gd;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f20:0<=k + (-1)*r + w + z + (-1)*u:=by clear * - ord;omega
  have f21:0<=(-1)*k + r + (-1)*w + (-1)*z + u:=by clear * - ord;omega
  have f22:0<=D + (1):=by clear * - lo;omega
  have f23:0<=u + D + (-2)*(u/2):=by clear * - lo;omega
  have f25:0<=(-1)*u + (2)*(u/2) + (1):=by clear * - ii;omega
  have f26:0<=a + (-2)*(a/2):=by clear * - an;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f28:(0<=k + (2)*w + (-2)*g + (-1)*a\/0<=(2)*k + (-1)*r + (2)*w):=by clear * - sh;omega
  have f31:0<=g + (-4):=by clear * - ge;omega
  have f33:0<=(-1)*z:=by clear * - zz;omega
  have f34:0<=(-1)*v + e:=by clear * - ve iv ii en;omega
  have f35:0<=r + (-1)*g:=by clear * - far;omega
  have f36:(0<=r + w + (-2)*g\/0<=i + r + (-2)*g):=by clear * - far;omega
  have f38:(0<=i + r + (-1)*w\/0<=(-1)*r + (-1)*w + (2)*g + a):=by clear * - far;omega
  have f39:(0<=i + r + (-1)*w\/0<=r + w + (-2)*g + (-1)*a):=by clear * - far;omega
  have f41:0<=(-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1):=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f42:(0<=(-1)*i\/0<=i + (-1)):=by clear * - ii;omega
  have f43:(0<=(-1)*((r-e)/2) + (2)\/0<=((r-e)/2) + (-3)):=by clear * - ii;omega
  have f44:(0<=(-1)*e\/0<=e + (-1)):=by clear * - ii;omega
  have f45:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  have f46:(0<=(-1)*(u/2)\/0<=(u/2) + (-1)):=by clear * - ii;omega
  have f47:(0<=(-1)*k + (2)\/0<=k + (-3)):=by clear * - ii;omega
  have f48:(0<=(-1)*(u/2) + (1)\/0<=(u/2) + (-2)):=by clear * - ii;omega
  have f49:(0<=(-1)*(a/2)\/0<=(a/2) + (-1)):=by clear * - ii;omega
  have f50:(0<=(-1)*((r-e)/2) + (1)\/0<=((r-e)/2) + (-2)):=by clear * - ii;omega
  have f51:(0<=(-1)*(g/4) + (1)\/0<=(g/4) + (-2)):=by clear * - ii;omega
  have f52:(0<=(-1)*(g/8)\/0<=(g/8) + (-1)):=by clear * - ii;omega
  exact FP2x941.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf D))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 15 (.leaf (g/4)) (.branch 16 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f5⟩⟩⟩,⟨⟨f6,f7⟩,⟨f8,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,f14⟩,⟨f15,⟨f17,f20⟩⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,f28⟩,⟨f31,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f38,⟨f39,f41⟩⟩⟩⟩,⟨⟨⟨f42,f43⟩,⟨f44,⟨f45,f46⟩⟩⟩,⟨⟨f47,⟨f48,f49⟩⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f5:0<=e:=by clear * - en;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f14:0<=g + (-4)*(g/4):=by clear * - gd;omega
  have f15:0<=(-1)*g + (4)*(g/4):=by clear * - gd;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f22:0<=D + (1):=by clear * - lo;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f31:0<=g + (-4):=by clear * - ge;omega
  have f34:0<=(-1)*v + e:=by clear * - ve iv ii en;omega
  have f35:0<=(-1)*k + r + (-1)*w:=by clear * - near;omega
  have f36:0<=k + (-1)*r + w:=by clear * - near;omega
  have f37:0<=i + r + (-1)*g + D:=by clear * - near;omega
  have f43:0<=(-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1):=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f44:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  have f45:(0<=(-1)*((r-e)/2) + (1)\/0<=((r-e)/2) + (-2)):=by clear * - ii;omega
  have f46:(0<=(-1)*i\/0<=i + (-1)):=by clear * - ii;omega
  have f47:(0<=(-1)*(g/4) + (1)\/0<=(g/4) + (-2)):=by clear * - ii;omega
  have f48:(0<=(-1)*k + (1)\/0<=k + (-2)):=by clear * - ii;omega
  have f49:(0<=(-1)*v\/0<=v + (-1)):=by clear * - ii;omega
  exact FP2x942.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 13 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,⟨f1,f3⟩⟩,⟨f5,⟨f7,f8⟩⟩⟩,⟨⟨f11,⟨f12,f14⟩⟩,⟨f15,⟨f17,f22⟩⟩⟩⟩,⟨⟨⟨f27,⟨f31,f34⟩⟩,⟨f35,⟨f36,f37⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f2:0<=b:=by clear * - bn;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=(-1)*i + (-1)*v + (1):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=(-1)*e + (1):=by clear * - eu;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=z:=by clear * - zn;omega
  have f14:0<=g + (-4)*(g/4):=by clear * - gd;omega
  have f15:0<=(-1)*g + (4)*(g/4):=by clear * - gd;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f20:0<=k + (-1)*r + w + z + (-1)*u:=by clear * - ord;omega
  have f21:0<=(-1)*k + r + (-1)*w + (-1)*z + u:=by clear * - ord;omega
  have f22:0<=D + (1):=by clear * - lo;omega
  have f23:0<=u + D + (-2)*(u/2):=by clear * - lo;omega
  have f25:0<=(-1)*u + (2)*(u/2) + (1):=by clear * - ii;omega
  have f26:0<=a + (-2)*(a/2):=by clear * - an;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f31:0<=g + (-4):=by clear * - ge;omega
  have f33:0<=(-1)*z:=by clear * - zz;omega
  have f34:0<=(-1)*v + e:=by clear * - ve iv ii en;omega
  have f35:0<=r + w + (-2)*g + (-1)*a:=by clear * - high;omega
  have f36:0<=(-1)*r + (-1)*w + (2)*g + a:=by clear * - high;omega
  have f37:0<=i + (-4)*v + (2)*r + (-1)*w:=by clear * - high;omega
  have f38:0<=(5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2):=by clear * - high;omega
  have f39:(0<=(-1)*v\/0<=a + (-1)):=by clear * - high ii iv;omega
  have f41:0<=(-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1):=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f42:(0<=(-1)*i\/0<=i + (-1)):=by clear * - ii;omega
  have f43:(0<=(-1)*((r-e)/2) + (1)\/0<=((r-e)/2) + (-2)):=by clear * - ii;omega
  have f44:(0<=(-1)*e\/0<=e + (-1)):=by clear * - ii;omega
  have f45:(0<=(-1)*((r-e)/2)\/0<=((r-e)/2) + (-1)):=by clear * - ii;omega
  have f46:(0<=(-1)*k + (2)\/0<=k + (-3)):=by clear * - ii;omega
  have f47:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  have f48:(0<=(-1)*(g/4) + (1)\/0<=(g/4) + (-2)):=by clear * - ii;omega
  have f49:(0<=(-1)*((r-e)/2) + (2)\/0<=((r-e)/2) + (-3)):=by clear * - ii;omega
  have f50:(0<=(-1)*(u/2)\/0<=(u/2) + (-1)):=by clear * - ii;omega
  have f51:(0<=(-1)*(u/2) + (1)\/0<=(u/2) + (-2)):=by clear * - ii;omega
  have f52:(0<=(-1)*(a/2)\/0<=(a/2) + (-1)):=by clear * - ii;omega
  have f53:(0<=(-1)*v\/0<=v + (-1)):=by clear * - ii;omega
  have f54:(0<=(-1)*(g/8)\/0<=(g/8) + (-1)):=by clear * - ii;omega
  have f55:(0<=(-1)*(g/4) + (2)\/0<=(g/4) + (-3)):=by clear * - ii;omega
  have f56:(0<=(-1)*(u/2) + (7)\/0<=(u/2) + (-8)):=by clear * - ii;omega
  have f57:(0<=(-1)*((r-e)/2) + (4)\/0<=((r-e)/2) + (-5)):=by clear * - ii;omega
  have f58:(0<=(-1)*(g/4) + (3)\/0<=(g/4) + (-4)):=by clear * - ii;omega
  have f59:(0<=(-1)*(g/8) + (1)\/0<=(g/8) + (-2)):=by clear * - ii;omega
  have f60:(0<=(-1)*(g/4) + (4)\/0<=(g/4) + (-5)):=by clear * - ii;omega
  have f61:(0<=(-1)*((r-e)/2) + (6)\/0<=((r-e)/2) + (-7)):=by clear * - ii;omega
  have f62:(0<=(-1)*(g/4) + (5)\/0<=(g/4) + (-6)):=by clear * - ii;omega
  exact FP2x943.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf D))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 15 (.leaf (g/4)) (.branch 16 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f17,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f25,⟨f26,f27⟩⟩,⟨⟨f31,f33⟩,⟨f34,f35⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩,⟨⟨⟨f50,⟨f51,f52⟩⟩,⟨f53,⟨f54,f55⟩⟩⟩,⟨⟨f56,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,f62⟩⟩⟩⟩⟩⟩
namespace FP2x930
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 2))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1)))))) (.branch 6 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4))))) (.leaf (.le (.num 0) (.add (.var 9) (.num (1)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.add (.mulL (2) (.var 0)) (.var 4)) (.mulL (-2) (.var 6)))) (.le (.num 0) (.add (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 5))) (.mulL (-1) (.var 6))) (.var 7))))) (.branch 17 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.mulL (-1) (.var 7)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2))))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.mulL (-1) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.var 9)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 4))) (.alt (.le (.num 0) (.add (.var 4) (.num (-2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 6))) (.le (.num 0) (.add (.var 6) (.num (-2)))))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 10))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 3) (.num (-1)))) (.alt (.le (.num 0) (.mulL (-1) (.var 4))) (.alt (.le (.num 0) (.add (.var 4) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 6) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (434) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 9))) (.mulL (-126) (.var 10))) (.mulL (-1736) (.var 12))) (.mulL (-176) (.var 13))) (.num (-1))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (-1)))) (.le (.num 0) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 11))) (.le (.num 0) (.add (.var 11) (.num (-1)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 26 (.sum 15 3 0x100d04100816) (.step 27 (.sum 13 4 0x81b2039014808) (.step 28 (.sum 13 3 0x40e1034814) (.step 21 (.step 15 (.step 19 (.step 24 (.sum 23 14 0x5801c273036d900680040c8ed01807e02e0a40541480881040f16b0122730181e20202e003287004) (.step 24 (.step 22 (.sum 22 14 _ha) (.step 22 (.sum 22 13 (_x0 (_x0 (_x0 _ha 265 0xb0070f5007) 166 0xd5) 46 0x1)) (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _ha 279 0x1d) 166 0x41) 13 0x18c0247a802000000ed)) (.sum 23 13 _hb)))) (.step 24 (.sum 22 14 (_x0 _ha 12 0x26000000002f8018ed80c7a60106283c1500300000030c000cf)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 _hc)) (.step 24 (.step 22 (.sum 23 14 0x5801c364036d900680040c84881807e02e26f0581480a8c48130520221bf03c1f8048d90060ed002) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 _hc)) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 _hd)))) (.step 24 (.sum 22 14 (_x2 _ha 279 0x1d 15 0x540000000005f0033d3018f4c020ae064630091ea008000000b)) (.step 24 (.step 22 (.sum 22 14 (_x0 _ha 1 0x6d000000001c100000000208000000000410007300f0d901c78801)) (.step 22 (.sum 22 13 (_x0 _hd 23 0x3bc0f1f8004244030c601876c021080783a4061cc03451c07)) (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _ha 279 0x1d) 209 0x143) 1 0x208000000000a80183a00013301478801)) (.sum 22 13 _hd)))) (.sum 22 14 (_x0 (_x0 (_x0 _hc 265 0x1360044d807) 199 0xf) 12 0xcf))))))))) (.step 29 (.sum 13 4 0x81d2099014808) (.step 20 (.sum 22 14 (_x0 _hc 155 0x7)) (.sum 22 14 (_x2 _hc 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9))))) (.step 19 (.step 14 (.step 24 (.sum 22 14 (_x2 _ha 276 0xab 2 0x93000000000be006182021e00382720c0e78123d40109b80471001)) (.step 24 (.sum 22 13 (_x0 _hd 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (.step 24 (.sum 25 14 0x3700710f403400141903700c027605c0cd02a26f413100808887a03c08401c04200a03e40485250040a4800) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 (_x2 _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 24 (.step 22 (.sum 22 13 (_x0 _hd 24 0x1de078fc00206e0186300c3b6010ab83a4f40c00001611605)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 (_x2 _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 (_x2 _hd 122 0x3540000000023a000ff 1 0x7a80001800822001))))) (.step 24 (.sum 22 15 0x580385680db640340020c9d20300fc0b82902a702098d30201f80707e0142b40302c0082d60095d800) (.step 24 (.sum 22 14 (_x2 _ha 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (.sum 25 14 0x3700710f403400141904ec0c019a05442e8261eb0110d8407805803802c01409280903700204cd004263800)))))))) (.step 24 (.sum 22 14 0x1600e0c1036d900d0008325140c03f02e0a40a8a18221e20782c01c2d60486080c2180199b804) (.step 24 (.sum 22 13 (_x0 _hd 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (.step 24 (.sum 22 14 (_x2 _ha 277 0x9b 12 0x148000000002f8018ed80c402010be03c1500309b00030c000cf)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 (_x2 _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 24 (.step 22 (.sum 22 13 (_x0 _hd 24 0x1de078fc00206e0186300c3b6010ab83a4f40c00001611605)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 (_x2 _hc 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 (_x2 _hd 122 0x3540000000023a000ff 1 0x7a80001800822001))))) (.step 24 (.sum 22 14 (_x0 _ha 13 0x2540000000017c00cf4c063d30080b01f0f002000000000000ed)) (.step 24 (.sum 22 14 (_x2 _ha 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (.sum 22 13 (_x0 _hd 1 0x3c750031b301855802122078530010160007c0001f600805001)))))))))) (.step 29 (.sum 13 4 0x81d2099014808) (.step 20 (.sum 22 14 (_x2 _hc 298 0xef 55 0x71d20006e4000000003bc000b7)) (.sum 22 14 (_x2 _hc 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9)))))) (.step 14 (.step 24 (.sum 23 15 0x2c00e10801b6c80340020646420c03f0170410220110381480600440a16b0122100182a80200d803246004) (.step 24 (.step 19 (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _ha 166 0xae00000000195) 68 0xad0061080f) 13 0x2f)) (.step 22 (.step 15 (.sum 22 13 (_x0 _hd 1 0x1de03c7e00106000c318063d30084201e0fa0180000019e00857801)) (.sum 22 13 (_x0 _hd 1 0x8203c7e001000000ab40015a0007b00002c000538001ec00863001))) (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _ha 278 0x41) 166 0xae00000000013) 13 0x6002453802000000ed)) (.step 15 (.sum 23 13 (_x2 _hb 221 0x29 14 0x720000000000f60000a400000000069)) (.sum 22 13 (_x0 _hd 1 0x7e0000000003540015a0007b0000ae0005380006e00822001)))))) (.step 15 (.step 20 (.sum 22 13 (_x0 _hd 1 0x1de03c7e001000000c54070600084201e0fa0180000019e00857801)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))) (.step 20 (.sum 22 13 (_x0 _hd 1 0x8203c7e001000000ab40715a0007b00002c000538001ec00863001)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))))) (.step 24 (.step 19 (.sum 22 14 (_x0 _ha 13 0x1c80000000017c00c04c063b900400000006018000001f00007b)) (.sum 12 2 0x830826)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))) (.step 20 (.sum 22 14 (_x2 _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))))) (.step 24 (.step 22 (.sum 22 14 (_x0 _ha 1 0x1d800000000376000000002dd004000000060180000012a00865001)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 12 2 0x830828)) (.step 20 (.sum 22 14 (_x2 _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 12 2 0x830828)))) (.step 22 (.sum 12 2 0x83082c) (.step 15 (.sum 22 13 (_x0 _hd 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.step 20 (.sum 22 13 (_x0 _hd 1 0x7e0000000003540715a0007b0000ae0005380006e00822001)) (.sum 12 2 0x82c828)))))) (.step 24 (.step 19 (.sum 22 15 0x580382d80db640340020ca240300fc0b82902a70209977020340070d001416c0307e0082d60095d800) (.sum 22 14 (_xL _hd 22 13 0xe200f1f8004568062de00c4701f10800c4c003000000dd0001860018f))) (.step 24 (.step 22 (.sum 22 14 (_x0 _ha 1 0x1d80000000001a000000003b9004000000060180000012a00865001)) (.step 22 (.sum 22 13 (_x0 _hd 12 0x2b4078fc0020580186300c0d40188403c15c000000001680003b)) (.step 22 (.sum 22 15 0x580384200db640340020cb1e0300fc0b9fb02c494080a701c0a4060a701421003055008702018b5802) (.step 15 (.sum 22 13 (_x0 _hd 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.sum 22 13 (_x0 _hd 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (.step 22 (.sum 22 14 (_x0 _ha 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (.step 22 (.sum 22 13 (_x0 _hd 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (.step 22 (.step 19 (.sum 22 14 (_x2 _ha 278 0x41 12 0x104000230022f80180980c7a6010410300c0048a70043e00004b)) (.sum 22 13 (_x0 _hd 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (.sum 22 13 (_x0 _hd 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))) (.step 24 (.sum 23 14 0x5801c1cf036d900680040c8cc81807e02e0a405414808818c0e16b0121cf01832a0200d803246004) (.step 24 (.step 19 (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _ha 166 0xae00000000195) 68 0xad0061080f) 13 0x2f)) (.step 22 (.step 15 (.sum 22 13 (_x0 _hd 1 0x1de03c7e00106000c318063d30084201e0fa0180000019e00857801)) (.sum 22 13 (_x0 _hd 1 0x8203c7e001000000ab40015a0007b00002c000538001ec00863001))) (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _ha 278 0x41) 166 0xae00000000013) 13 0x6002453802000000ed)) (.step 15 (.sum 23 13 (_x2 _hb 221 0x29 14 0x720000000000f60000a400000000069)) (.sum 22 13 (_x0 _hd 1 0x7e0000000003540015a0007b0000ae0005380006e00822001)))))) (.step 15 (.step 20 (.sum 22 13 (_x0 _hd 1 0x1de03c7e001000000c54070600084201e0fa0180000019e00857801)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))) (.step 20 (.sum 22 13 (_x0 _hd 1 0x8203c7e001000000ab40715a0007b00002c000538001ec00863001)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))))) (.step 24 (.step 19 (.sum 22 14 (_x0 _ha 13 0x1c80000000017c00c04c063b900400000006018000001f00007b)) (.sum 12 2 0x830826)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))) (.step 20 (.sum 22 14 (_x2 _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 22 14 (_x2 _hc 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))))) (.step 24 (.step 22 (.sum 22 14 (_x0 _ha 1 0x1d800000000376000000002dd004000000060180000012a00865001)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _hc 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 12 2 0x830828)) (.step 20 (.sum 22 14 (_x2 _hc 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 12 2 0x830828)))) (.step 22 (.sum 12 2 0x83082c) (.step 15 (.sum 22 13 (_x0 _hd 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.step 20 (.sum 22 13 (_x0 _hd 1 0x7e0000000003540715a0007b0000ae0005380006e00822001)) (.sum 12 2 0x82c828)))))) (.step 24 (.step 19 (.sum 22 14 (_x2 _ha 278 0xd 13 0x2540000000017c00cf4c063d30082081f15002467802000000ed)) (.sum 22 13 (_x0 _hd 1 0x2d603c7e00100000044800000000628011cc0348cc0719e009b4401))) (.step 24 (.step 15 (.step 22 (.sum 22 14 (_x0 _ha 1 0x1d800000000036000000003d30081381e0060180000012a00865001)) (.step 22 (.sum 22 13 (_x0 _hd 12 0x2b4078fc0021900186300c000000a300015c000000001680003b)) (.step 22 (.sum 22 14 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) (.sum 22 13 (_x0 _hd 12 0x59000000000630041c80f0c500c398068f180e1ca0083b))))) (.step 22 (.sum 22 14 (_x2 _ha 279 0x19 1 0x1d8000000001d20000000030b0081a81e0060183200012a00865001)) (.step 22 (.sum 22 13 (_x0 _hd 12 0x2b4078fc0020580186300c1b0000b100015c000640001680003b)) (.step 22 (.sum 22 14 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) (.sum 22 13 (_x0 _hd 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (.step 22 (.sum 22 14 (_x0 _ha 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (.step 22 (.sum 22 13 (_x0 _hd 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (.step 22 (.step 19 (.sum 22 14 (_x2 _ha 278 0xd 12 0x1040016b0022f8019e980c7a60104103e2a0048cf0040000011b)) (.sum 22 13 (_x0 _hd 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (.sum 22 13 (_x0 _hd 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))))))))
  h (by decide +kernel)
end FP2x930
namespace FP2x931
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 13))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 15))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 15))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 14))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))) (.branch 18 (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 16)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 16))) (.num (1))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 17))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 0)) (.var 4)) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 6))) (.mulL (2) (.var 7)))) (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (10) (.var 0)) (.mulL (8) (.var 4))) (.mulL (-4) (.var 5))) (.mulL (-10) (.var 6))) (.mulL (8) (.var 7))) (.num (4))))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.mulL (-1) (.var 9))))) (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-1) (.var 7)))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))))) (.branch 30 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1))))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.add (.var 0) (.var 12)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))))))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.var 5) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))) (.alt (.le (.num 0) (.add (.var 8) (.num (-3)))) (.le (.num 0) (.add (.var 12) (.num (-2))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (32) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 11))) (.mulL (-126) (.var 12))) (.mulL (-1736) (.var 14))) (.mulL (-176) (.var 17))) (.num (-1)))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (-1)))) (.le (.num 0) (.var 17)))))))) (.branch 45 (.branch 42 (.branch 40 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (4)))) (.le (.num 0) (.add (.var 6) (.num (-5)))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (1)))) (.le (.num 0) (.add (.var 16) (.num (-2)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (2)))) (.le (.num 0) (.add (.var 13) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2))))))))) (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (5)))) (.le (.num 0) (.add (.var 6) (.num (-6)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 17))) (.le (.num 0) (.add (.var 17) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (3)))) (.le (.num 0) (.add (.var 3) (.num (-4)))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (7)))) (.le (.num 0) (.add (.var 6) (.num (-8)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 26 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 12 3 0x84283282c) (.step 33 (.step 37 (.step 38 (.sum 13 3 0x4131050814) (.step 39 (.sum 22 16 _he) (.step 28 (.sum 20 16 _hf) (.step 27 (.sum 20 16 (_x0 _hf 201 0x7)) (.step 40 (.sum 21 16 0x97028148138b00986f04a004240401087e080ad032148173c20b0520482901e3640e35804b2f00c20804) (.step 41 (.sum 21 13 0xad0525382816013001091d08421f8202100cb81060c782c148111b20716b0055d800) (.step 42 (.sum 22 17 0x2970540d414a998500a413001048e841087e04010e0db8103010e0a14b8261480894b8203640714b8165ac00abb000) (.step 35 (.sum 12 2 0x846842) (.step 35 (.sum 12 2 0x84a846) (.step 35 (.sum 21 17 0x520543f0280021215408dd08421f8203580db06065c08301481706a0b058050290241480f1b20716b0055d800) (.step 35 (.step 43 (.step 21 (.sum 14 8 0x815884a211904220e102c20a900e) (.step 21 (.sum 14 8 0xc15904a411904240e102c20a980e) (.sum 17 8 0x902b14128a08c7042281c180b01054900e))) (.step 44 (.step 21 (.sum 21 18 0x2cc0aca405400824052119ec0847e04021c1b6240c0a405cea82a2c014148090a403cd901c3f0092cc041da004d4800) (.step 21 (.sum 22 16 0x840162650560041207e0401600d8e50300b60a858028148088d901c210068a70124ca0405b00a31000912000) (.sum 24 16 _hg))) (.step 21 (.sum 22 15 0x370058004120828464141087e0400aa0e0e50303760a858028148088d901c370060a70123100088f800) (.step 21 (.sum 22 15 0x2ba058004120d78421f8100580364ca0c8e50300b60a858028148088d901c2ba060a701231000912000) (.sum 24 15 _hh))))) (.step 45 (.sum 21 17 0xaa05a2902a1f8140010903f046e84210b00d9b2065c0830148173120b058050290241480f1b20716b0059c800) (.step 46 (.sum 21 17 0x18905c2cc2d148150010903f0466a4213c20db3b064c4830148173c20a0520482901e3640e0fc048ed0051e800) (.step 47 (.sum 20 13 _hi) (.step 21 (.sum 21 14 _hj) (.step 21 (.sum 21 13 _hk) (.step 44 (.sum 24 15 _hl) (.sum 24 15 (_x2 _hh 265 0x30a80230a801 13 0x145))))))))))))))))))) (.step 27 (.sum 20 14 0x5d04a00848828423f040598362a832728306e02c2c028290226c81c2c0145381262002) (.step 40 (.sum 20 14 0x5b0505b84a00848100423f0402c036b00329b82c2c028290226c81c810124380634802) (.step 48 (.sum 21 14 0x1020c0a7050aec25002123a10843f0401601b2c00cb810609b82c160140a4088d9038b5802) (.step 21 (.sum 20 14 0x6e0601b04a00848828423f0402c03614832728309b82a2c028290226c81c5381262002) (.step 21 (.sum 21 14 0x15d0c0ec84a00c243b01097a08084036ba41955e0c137054840283d811516071f502526002) (.step 44 (.step 43 (.sum 17 9 0x8056802c141804084082a200d10038a0105006) (.sum 24 16 (_x0 (_xL _hh 24 242 0x181003a3840404e40209cc020f381d933001) 1 0x810010000003500092258051ea001))) (.sum 24 15 0xcec05855a04a0050484630422760401b803657403247903002d82a1b802819a02243d01c33b0183430123d4002)))))))) (.step 33 (.step 37 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 35 (.step 27 (.step 31 (.sum 19 15 0x15418804241a84658084fc103941f5983687058b00a148116c81ca7024aa04310015d000) (.sum 12 2 0x84283e)) (.step 44 (.step 40 (.sum 21 15 0x2cc142100c4008483a0230b01087e0804382c160140a4088d9038ad012420083ce0181100403800) (.step 31 (.step 45 (.sum 21 15 _hm) (.step 42 (.sum 23 18 0x2c002a27c85a3b60a0520160010240fc04016006c2c00a1600130a40225800406c80702900d2c00163810241000308ac011f5000) (.step 47 (.sum 21 19 _hn) (.step 21 (.sum 22 17 0xfc05e2901503505a004120148421f81038103e10e0d85202e6760a8580281480905201e3640702000c5ac0091d800) (.step 21 (.sum 22 16 0x29c17a5605837c188008482801183f0407020f82c0361020a82c0280a40886c81c2560686f8102d6008dc800) (.sum 24 16 _ho)))))) (.sum 12 2 0x84283e))) (.step 21 (.sum 22 15 0x370058004120580421f81002a8343760a858028148088d901c370060a7012080030e500831000974800) (.step 21 (.sum 22 15 0x2ba0580041207e0401600d9328320360c02d82a1600a052022364070ae81829c048d7808310009e9800) (.sum 24 15 (_x0 _hh 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))) (.step 35 (.sum 12 2 0x84a846) (.step 35 (.sum 12 2 0x846842) (.step 35 (.step 28 (.step 31 (.sum 20 15 0x4006201048580467e040e503ecd8381a834bc02c5802852022d901ca701220010c40029f800) (.sum 12 2 0x84683e)) (.step 21 (.step 31 (.sum 20 14 0x1048828467e040e503e2a838dc02cdd82a5802852022d901ca70122000cc40028f800) (.sum 12 2 0x84683e)) (.step 21 (.step 43 (.step 42 (.sum 22 17 (_x0 (_xL _he 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (.step 31 (.sum 21 18 0xa40a9140562a4250021219208c3f0406241f2740e05205c4982c4d0150b00a0520482901e3640e0fc0491401c76802) (.sum 12 2 0x84683e))) (.step 31 (.sum 20 15 0xd905601048840467e0402903e2c038bc0306f82a5802852022d901ca70126c810c40028e000) (.sum 12 2 0x84683e))) (.step 43 (.step 42 (.sum 22 17 (_x0 (_xL _he 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (.step 50 (.sum 17 8 0x383248158a0945046281c180b01054900e) (.step 27 (.sum 14 8 0x815884a211883820d902c403900c) (.step 44 (.step 47 (.sum 22 18 _hp) (.step 31 (.sum 24 16 (_x0 _ho 265 0x6300316d41510e407)) (.sum 12 2 0x84683e))) (.sum 14 6 0x816105620c8818203880c))))) (.step 27 (.sum 20 15 _hq) (.step 44 (.sum 24 16 _hg) (.sum 24 15 (_x0 _hh 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))))) (.step 46 (.sum 13 3 0x4171084828) (.step 27 (.sum 20 14 (_x2 _hq 142 0x15415962051e4090fe0219a1c10c018c4071be01 12 0x40000029)) (.step 47 (.sum 20 14 (_x0 _hi 61 0x5982f758013c01f00000000003203819c0f7740722c1f60c075e801)) (.step 31 (.step 21 (.sum 21 14 0x14e0bc2f05c004240fc11b8107c148360d4162620a829050290223640e0400316b00504000) (.step 21 (.sum 20 13 _hr) (.step 44 (.sum 24 15 (_x0 _hl 179 0xf8000001c2d)) (.sum 24 15 (_x0 (_x0 (_x0 _hh 265 0x30a80230a83f) 204 0x46f) 13 0x145))))) (.sum 12 2 0x84283e)))))))))) (.step 28 (.sum 20 14 (_x0 (_xR _hq 20 151 0x1350380000000008000000001c600045b) 31 0x7503855)) (.step 27 (.sum 21 14 0x2e909401048414211f810055070dd8366e0161600a0a4044d901c53809080031ca010c4002) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 40 (.sum 20 15 _hs) (.step 48 (.sum 22 15 _ht) (.step 21 (.sum 21 14 0x1b80c10684a00824052108fc08043836a5c151600a0a4044d901c53809080031ca010c4002) (.step 21 (.sum 21 14 _hu) (.step 44 (.step 43 (.sum 24 16 _hv) (.sum 24 16 0xae80568e405855a04a0050482760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (.sum 24 15 (_x0 (_x0 (_x0 _hh 289 0x4dc001233005) 204 0x46f) 1 0x3db805347001))))))))))) (.step 33 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 27 (.sum 20 15 0x2006200848cf8423f040598361a8325e02c2c028290226c81c2c01453812100107280862002) (.step 40 (.sum 20 15 (_x0 _hs 221 0x2d8012d805)) (.step 48 (.sum 22 15 (_x0 _ht 221 0x52400549005)) (.step 21 (.sum 20 14 0x6e060008488d8423f0402c036148329b82a2c028290226c81c538121000c7280862002) (.step 21 (.sum 21 14 (_x0 _hu 232 0x1d9002ec805)) (.step 44 (.step 43 (.sum 24 16 _hv) (.sum 24 16 0xae80568e405800504855a0422760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (.sum 24 15 (_x0 (_x0 (_x0 _hh 301 0x6ef) 204 0x46f) 1 0x3db805347001))))))))) (.step 34 (.sum 12 2 0x84482c) (.step 34 (.sum 12 3 0x84483282c) (.step 34 (.step 27 (.sum 21 14 _hw) (.step 40 (.sum 20 14 0x5b05000848100443f0422c036b00329b82c2c028290226c81c8101243806348029a800) (.step 45 (.sum 21 14 0x1020b4a7050004247421107e0842c036580197020c1370582c028148111b20716b0059c800) (.step 46 (.sum 21 14 0x26e0b86e05a0042420a1107e084c7836a5c191ca0c18f050290223640e14e048c4004f5800) (.step 47 (.sum 20 13 (_x0 _hi 172 0x2f0022f)) (.step 21 (.sum 21 14 (_x0 _hj 201 0x2f60057b)) (.step 21 (.sum 21 13 (_x0 _hk 180 0x1a2004d1)) (.step 44 (.sum 24 15 (_x0 _hl 227 0x1f8b005f8b)) (.sum 24 15 (_x2 _hh 265 0x3000001 13 0x145)))))))))) (.step 34 (.step 28 (.step 49 (.sum 13 5 0x106241920b101c80c) (.sum 20 15 (_x2 _hq 201 0x1a00000000010000100007 12 0x41))) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 27 (.sum 20 15 (_x2 _hq 195 0x6800000000040000400000d 12 0x40000029)) (.step 40 (.sum 21 15 0x394140400c400848228220fc108320705b032684160b00a0520446c81c63009040042af00c10804) (.step 51 (.step 45 (.sum 21 15 0x20416b810cca7050100310021207e0842c0365001922e0b058050290223640e0400416b0059c800) (.step 46 (.sum 21 15 0x45c170bc0b472866100310021207e084b783695c192de0a0520446c81c29c09040040c4004f5800) (.step 47 (.sum 20 14 (_x0 _hi 61 0x5982f758013c01f00000000023203819c0f7740722c1f60c075e801)) (.step 21 (.sum 21 14 (_x0 _hj 43 0xe402e3f8075ec00000001ae81a840010460291607c7e00e4380f)) (.step 21 (.sum 20 13 (_x0 _hr 162 0x3ba0b8fe03b441f)) (.step 44 (.sum 24 15 (_x0 _hl 179 0x1bec05c46701df8b000000001c2d)) (.sum 24 15 (_x0 (_x0 (_x0 _hh 265 0x233017233005000001) 204 0x46f) 13 0x145)))))))) (.step 44 (.step 31 (.sum 12 2 0x86683e) (.sum 21 16 0xdf02c16c19b760c4008481f8210b60f8b306ccd830160140a4088d90386f81a29c09376040c4004f5800)) (.step 21 (.sum 22 15 0x370058004120828441f81082a8383760a858028148088d901c370060a7012080030e5008310009f2800) (.step 21 (.sum 22 15 0x2ba0580041207e0421600d9328320360c02d82a1600a052022364070ae81829c048d780831000a67800) (.sum 24 15 0xcec0580050482760421b803657403201603002d82a1b802819a02243d01c33b0183430124630083d4002c33000))))))))) (.step 34 (.step 27 (.sum 21 14 0x10910e8441f8211660d8550646e02c160140a4088d90382c01429c09040030e501062002) (.sum 21 14 0x10913a8441f8210b60e85806c55032204160b00a0520446c81c29c09040030e501062002)) (.step 27 (.step 30 (.sum 21 14 (_x0 _hw 43 0x2f60009b07e0000000000072038840040500522c0f902010ff0064380f)) (.sum 21 14 (_x2 _hw 232 0x17b0001303f 43 0xff006d100f))) (.step 30 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 47 (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (.step 21 (.sum 21 15 0x29c178400c4008481f8227020f03906c0a82c484150b00a0520446c81c07c0a0400416b0050c000) (.step 21 (.sum 22 14 _hx) (.sum 25 14 _hy))))) (.step 51 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 47 (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (.step 21 (.sum 21 15 0x29c178400c5c0866004240fc1101f0781c836054162420a858050290223640e0400416b0050c000) (.step 21 (.sum 22 14 (_x0 _hx 223 0x74f05c5e4066360f)) (.sum 25 14 (_x0 _hy 253 0x9570170fe00322ac0f)))))) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 31 (.sum 12 2 0x86683e) (.sum 21 15 0x370188010903f04416c1f1660d8df0645e030160140a4088d90385381237008052020c40050a000)))))))))))))))) (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 5 0x84241a40b1010806) (.step 33 (.step 27 (.sum 20 14 0x848828423f040598362a834728309882c2c028290226c81c2c014538126200232800) (.sum 20 14 0x848828423f0402d83a2c03655034728309582c2c028290226c81c538126200234000)) (.step 33 (.step 27 (.sum 20 14 0x8482c0423f040598362a8349882c2c028290226c81c538121000c7280862002a5000) (.step 21 (.sum 20 14 0x8483f0402c0368283472830f082c2d82a2c028290226c81c538128280c6200206800) (.step 21 (.sum 21 14 (_x2 _hw 148 0x17b0041303a7bc0084e0090401c78c03 11 0xff0063840d00000375)) (.sum 24 14 0x50482760401b80365740340160308af02c02d82a1b802819a02243d01c3430124630083d4002449000)))) (.step 33 (.step 27 (.sum 20 14 0x848a50423f040598362a8349882c2c028290226c81c2c014538121000c7280862002) (.sum 20 14 0x848a68423f0402d83a2c036550349582c2c028290226c81c538121000c7280862002)) (.step 27 (.sum 20 14 0x8483f042598362a834728309882c2c028290226c81c2c014538128280c6200271800) (.sum 20 14 0x8483f0422d83a2c03655034728309582c2c028290226c81c538128280c6200273000))))))))
  h (by decide +kernel)
end FP2x931
namespace FP2x932
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 7 (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 7))) (.var 9)))) (.leaf (.le (.num 0) (.add (.var 0) (.var 10))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (32) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 9))) (.mulL (-126) (.var 10))) (.mulL (-1736) (.var 12))) (.mulL (-176) (.var 13))) (.num (-1))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 16 (.sum 13 4 0x810202900c804) (.step 17 (.sum 13 3 0x4089028810) (.sum 21 14 0x2c0044800200100f3f007148034f3818d900b6c804b8101c0e80c1c4051000222b00542800)))
  h (by decide +kernel)
end FP2x932
namespace FP2x933
open ugQ
private def tbl:Lean.RArray ugQ.Formula:=(.branch 29 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1)))))) (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1)))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 13))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9)))) (.branch 13 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 15))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 15))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 14))) (.num (4))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 16)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 16))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 17)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 17))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 7) (.num (-4)))))) (.branch 24 (.leaf (.le (.num 0) (.mulL (-1) (.var 9)))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (5) (.var 0)) (.mulL (4) (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL (4) (.var 7))) (.num (2)))))))))) (.branch 43 (.branch 36 (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 12)))))) (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 8))) (.le (.num 0) (.add (.var 12) (.num (-2))))))))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))))))) (.leaf (.alt (.le (.num 0) (.add (.var 5) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))) (.alt (.le (.num 0) (.add (.var 8) (.num (-3)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))))))))) (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (32) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 11))) (.mulL (-126) (.var 12))) (.mulL (-1736) (.var 14))) (.mulL (-176) (.var 17))) (.num (-1))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (2)))) (.le (.num 0) (.add (.var 13) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))))) (.branch 41 (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (-1)))) (.le (.num 0) (.var 17)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2))))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))))))) (.branch 50 (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (4)))) (.le (.num 0) (.add (.var 6) (.num (-5)))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (1)))) (.le (.num 0) (.add (.var 16) (.num (-2)))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (5)))) (.le (.num 0) (.add (.var 6) (.num (-6)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 17))) (.le (.num 0) (.add (.var 17) (.num (-1))))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (3)))) (.le (.num 0) (.add (.var 3) (.num (-4)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (7)))) (.le (.num 0) (.add (.var 6) (.num (-8))))))))) (.branch 54 (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 1))) (.le (.num 0) (.add (.var 1) (.num (-1))))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 13))) (.le (.num 0) (.add (.var 13) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2)))))))) (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 14))) (.le (.num 0) (.add (.var 14) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (2)))) (.le (.num 0) (.add (.var 15) (.num (-3))))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (4)))) (.le (.num 0) (.add (.var 13) (.num (-5)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (7)))) (.le (.num 0) (.add (.var 16) (.num (-8))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl):False :=
 ugQ.sumFalse c tbl
  (.step 37 (.step 32 (.sum 12 2 0x84082c) (.step 32 (.sum 14 7 0x184020d883240b08142022806) (.step 32 (.step 38 (.step 39 (.sum 13 3 0x4139054814) (.step 40 (.sum 14 9 0x3050213184020d883240b0814603a006) (.step 41 (.sum 22 18 0xb68148b004eeac128010487d61007e03e5c20cb6802c5b4098520225b4080d901c5b405970814576049d580e7d40180d802) (.step 42 (.sum 21 17 0x12e05429029568140b009c6f04c004240fc0f85205c4382c148120a4078d9038d60125680827402b2f00c20804) (.step 43 (.sum 21 14 (_x0 _hm 107 0x5682d02801b5e06d08818160040b202ae7001ff800c180e1be01)) (.step 44 (.step 45 (.sum 13 9 0x105a42b2152094840413208102c80e) (.step 35 (.sum 12 2 0x846840) (.step 35 (.sum 12 2 0x84c846) (.step 35 (.sum 23 19 0x14816ad102c07e05460c0a00021205502304d84007e07c3580d0e041802902e0580540a40901480f06c81c2d103460c0405ac0115d800) (.step 35 (.sum 16 8 0x284c904a2846384008382832302c480e) (.step 46 (.sum 22 18 0x5a2170a405a3f01533b0500a4138010481f811a0384010e0d3810301480b84382a1480905201e3640719d8105ac00b39000) (.step 47 (.sum 15 9 _hz) (.step 48 (.sum 21 14 _hA) (.sum 24 15 _hB))))))))) (.sum 15 10 0x202c084c6094610041b083220302050c072006))))))) (.step 40 (.sum 14 9 (_x0 _h9 109 0x14095)) (.step 44 (.step 42 (.sum 21 16 _hC) (.step 49 (.sum 21 16 0x4083129c150a40b160050aec26002122410803f03e1601a7020c058054290223640e05206960020b5802) (.sum 16 9 0x28628058404a10400838201a200e28082806))) (.sum 15 10 0x202c304a308020d84191018102860384042806)))) (.step 32 (.step 40 (.sum 16 9 _hD) (.step 35 (.step 44 (.step 42 (.sum 22 15 0x16d054824140010483921185b8401f80f8038322380b05802a148088d901c576049048107d40180d802) (.step 30 (.step 46 (.sum 21 15 (_x2 _hm 253 0xc0000400019 106 0x10001f8000040000000001)) (.step 45 (.sum 13 9 0x105a42e2152094826410205901c80c) (.step 48 (.sum 21 19 (_x2 _hn 316 0xf80001c0000000019 190 0x1f8000040000000001)) (.sum 24 16 (_x2 _ho 313 0x1f000000000019 145 0x3f00000102e80704e40f000001))))) (.sum 12 2 0x84083c))) (.sum 16 10 (_x2 _hD 129 0x602c000d 66 0xd))) (.step 35 (.step 44 (.step 42 (.sum 22 15 0xdf054a5c14001048238118148401f80f8438341600a8520223640711681252e0412b80a36401854802) (.step 49 (.sum 22 16 _hE) (.sum 24 16 (_x0 _hv 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (.sum 16 10 (_x2 _hD 129 0x602c000d 66 0xd))) (.step 35 (.sum 12 2 0x846840) (.step 35 (.step 38 (.step 45 (.sum 22 17 (_x0 (_xL _he 22 221 0xa375008dbc072d60f8f10397b5031efc03) 11 0xb4c0506a0086c8013ab)) (.step 50 (.sum 16 8 0x3864284c904a284608382832302c480e) (.step 44 (.step 48 (.sum 22 18 (_x2 _hp 287 0x1f0000000000765a05d9680d 155 0xfc0000100000000001)) (.step 30 (.sum 24 16 (_x0 _ho 145 0x1f00000006300316d40c10e40700003f00000102e80704e40f000001)) (.sum 12 2 0x84683c))) (.sum 16 9 0xc058284c904a2846083828323018480e380c)))) (.step 51 (.step 44 (.sum 23 16 0x8e40b07a819a4b8265740500050904ec0f816c1c0dc0344790603700a86681121e81c2390346860495d00808880a) (.sum 23 16 0xb540b0188199e98250008482bb08c0fc0f82781c1318320580540a40883640e16a8180a70247a6038adc06072808)) (.step 50 (.step 42 (.sum 23 14 0xdd82a0100640f70cc0021205802303f03e10806452e0b0160150290220d90384c4048c0004483806) (.step 44 (.step 49 (.sum 22 15 0x11686253815255864aec13297050004120148461f80f843834e040c05802a148088d901c52e0416b002) (.sum 16 9 0x286280581064404a0838201a200e28082806)) (.sum 16 10 0xc0583864904a2846083828323018480e28082806))) (.step 44 (.sum 23 16 0x8e40b0b1419274c265740500050904ec0f816c1c0dc0341b80543340890f40e11c81a343024ae80411e4041ea002) (.sum 16 10 (_x0 _hD 66 0x30160006800180000000000d)))))) (.step 50 (.step 38 (.step 47 (.sum 13 3 0x417908082a) (.step 48 (.sum 21 14 _hA) (.step 44 (.sum 24 15 (_x0 _hB 193 0x36481c17d81f2190033cc41702140109cc07371c03)) (.sum 16 9 0xc058284c3864904a2840083828323018480e)))) (.sum 24 15 0xc8804c87a05000a0484ec0463180401258380ea83605803454803037002a33402287a01c68601243d0107a8002)) (.step 44 (.step 30 (.sum 23 16 0x8e40b0b14192ba02800284827608c8f20f016c1c0dc0341b80543340890f40e11c81a343024ae8040f50013e8000) (.sum 12 2 0x84083c)) (.sum 24 16 0xce00587f604a0020480fc0463200400ad8380728362700320b002a0a40221b201c33801814e0123fb00e2e000c188002)))))))) (.step 32 (.step 40 (.step 50 (.sum 14 9 (_x0 _h9 102 0x9801)) (.step 52 (.sum 14 9 _hF) (.step 39 (.sum 13 3 0x4139054814) (.step 51 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 4 0x8342191084810) (.step 33 (.sum 12 2 0x864842) (.step 33 (.sum 16 9 (_x0 _hD 113 0x1)) (.step 33 (.step 44 (.sum 21 16 0xdf02c188198b009dbb06866c32002120b30858b0401f81f1660d0520446c81c37c0d14e049bb02072808) (.sum 15 10 0x202c3050106c20c880c0814301c60304042806)) (.sum 24 15 0x4980662a804e5160682a40640060482f4042ca404006c8381578360bc0340bc02a1ec02251601c3ea01228b010)))))) (.step 53 (.sum 14 11 0x106a219905020c902c2050812203880c6023806) (.step 45 (.sum 14 11 0x105a21aa05020c902c20988202058814403900c) (.step 44 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 4 0x8342191084810) (.step 33 (.sum 12 2 0x864842) (.step 33 (.sum 16 9 (_x0 _hD 113 0x1)) (.step 33 (.sum 23 19 0x16881602902d07e06a0b009cc181a0b98320008481ac084c781001f81f0d603405205c0a40901480f06c81c2d103460c040e04040b5802) (.step 42 (.sum 22 15 0xdf0540a413a970684ae190010481f81090c04010e0d04382a148088d901c45a0494b81036401854802) (.sum 23 15 _hG))))))) (.sum 15 10 0x202c3050106c20c880c0814301c60304042806)))))))) (.step 44 (.step 42 (.sum 21 16 (_x0 _hC 234 0x16c010b601)) (.step 49 (.sum 22 16 (_x0 _hE 221 0x3)) (.sum 24 16 (_x0 _hv 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 15 0x36406c364128008481221003f03e1b80d8148320b00a829022102050538121b20387c80c51601862002)))) (.step 40 (.step 34 (.sum 12 2 0x84482c) (.step 34 (.sum 14 7 0x184420d883240b08142022806) (.step 34 (.sum 14 9 (_x0 _h9 100 0x2812a01)) (.step 34 (.step 38 (.sum 16 8 0x284c9050284408382832302c480e380c) (.step 50 (.sum 14 9 0x1864c14084420d883240b180e2022806) (.step 52 (.sum 16 9 (_x0 _hD 114 0xe0001)) (.step 44 (.step 42 (.sum 22 15 0xdf054a5c1a12b864430130010480521107e04010e0d05802a148088d901c45a0494b81036401854802) (.sum 23 15 (_x0 _hG 219 0x16f60105e405501))) (.sum 16 10 (_x0 _hD 66 0x30160000000100000000000d)))))) (.step 34 (.step 50 (.sum 14 9 (_x0 _h9 102 0x9801)) (.step 52 (.sum 14 9 _hF) (.step 44 (.step 42 (.sum 21 16 (_x0 _hC 43 0xe1f70500000052c3d04c1d00003c0500822c1f1e00192b010310020800d)) (.sum 23 15 (_x0 _hG 219 0x280803501))) (.sum 15 10 0x202c3050106c20c880c0814301c60304042806)))) (.step 38 (.step 42 (.sum 14 11 0x1054613105020c902c2050812203880c8018804) (.step 39 (.sum 13 3 0x4139054814) (.step 50 (.sum 14 9 0x1864213305020d883240b0814603a006) (.step 52 (.sum 16 8 (_x0 _h6 97 0x160039)) (.step 29 (.step 46 (.sum 21 14 0x15a0b9080683a0321601394e0a8008481f8227020e887058290223640e2100416b0059c800) (.step 44 (.sum 16 8 0x8058285c284c40500838201a200e100c) (.sum 16 9 0xc058284c90500838283230182814480e380c))) (.sum 16 8 0x284c9050283a08382832302c480e380c)))))) (.step 50 (.sum 14 9 (_x0 _h9 102 0x9801)) (.step 52 (.sum 14 9 _hF) (.sum 21 15 0x3641a0990c97b84c008241f8110df06c438342c015148089b203814814538091b2041b200cc4002))))))))) (.step 44 (.step 42 (.sum 22 15 0xdf054a5c140010481f8100438341600a8520223640701481445a0494b8104ae028d90061520090c000) (.step 46 (.sum 23 16 0x1c70b816c150a402c5800500040903f01005801a280030160054290088d900e05201a241024b00040dac01431000) (.step 47 (.sum 15 9 _hz) (.step 48 (.sum 21 14 (_x0 _hA 190 0x3)) (.step 30 (.sum 23 15 0xd0c180dc02f58a05808009400a1209d8207d883c15a0703a80c06681121e81c2c5034080039c5c014ad800) (.sum 13 3 0x4179078828)))))) (.sum 23 16 0xbdc0b10181280042403f0401eb06c2700c8160150290220d90385ee0606400a05381240601c84c031b1c03062002)))))))) (.step 44 (.sum 23 16 0x8e40b15d01280142413b03e05b0703700d11e4180dc02a19a04487a0708e40d1a1812574020222028f50012ad000) (.step 32 (.sum 12 2 0x84082c) (.step 32 (.sum 13 4 0x825210102080a) (.step 32 (.step 38 (.step 54 (.sum 15 4 0x80d8816040e0818) (.step 55 (.sum 22 16 0x8101bb6406c2a8128008480fc0f82d8360b00d02c02a0a40888101a14e048550101140284380618800889000) (.step 39 (.sum 13 3 0x4139054814) (.step 56 (.step 57 (.sum 23 19 0x6201c90c83805804eee40dc0361300042411c84007e07c3320c8620130290221880401b2070ee40c0c40161990282d604886407115806) (.sum 21 18 0xa40e5020702c0274381b801090910401f81f25c0d85205c290241480f1b2070870303f0124080765e018ed00448800)) (.sum 24 15 0x87a07063004e00a0484ec03e1258380ea83605803454803005802a33402287a01c68601243d0107a800279c000))))) (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 16 _hH)) (.sum 22 15 0x1b206e518130018480c0100bd03e3760d82f0342100a87b0225160706c818154050fa81287a01926002))) (.step 32 (.step 35 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 27 15 _hI)) (.sum 25 15 _hJ)) (.step 35 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 27 15 (_x2 _hI 310 0x57b 1 0x30d4020361801))) (.sum 25 15 (_x2 _hJ 313 0x57b 1 0xc35008361801))) (.step 35 (.sum 12 2 0x846840) (.step 35 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 26 14 0x87a01b000f0481cbc11876203e07ba0e02db836081c0c81fd03014a00a84ce02221e80709c90122df00088df000)) (.step 30 (.sum 23 15 0x145816002424237046574080b6e0f06ec1c12e0322560606300a8b88113d081c28b030bbe049b900144e000) (.sum 12 2 0x84083c)))))) (.step 32 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 16 (_x0 _hH 245 0x4600c5540111301))) (.sum 22 15 0x1b206e006121460402f40f8dd8360bc0d08402a1ec0894581c1b2060550143ea0483000c87a01926002)) (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 24 15 0xa2c06c36406e0018480bd04001803809583600103208402a07b0220d901a0850140fa8120fe8061260021d3000)) (.sum 21 15 0x6c81b803090bd0400c01c2560d8020648402a3d811516070d9030850147d4093fa01a4c005d3000)))))))))
  h (by decide +kernel)
end FP2x933
section
open Int.Internal.Linear
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
private def cutAE3x78x0F:List Formula:=[(_p _v12),(_p (_a (_m (-1) _v9) _v12)),(_p _v9),(_p _v18),(_p (_a (_a (_m (-1) _v12) (_m (-1) _v18)) (_n 1))),(_p _v10),(_p (_a (_m (-1) _v10) (_n 1))),(_p (_a (_a _v15 (_m (-1) _v10)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v15) _v10) (_m 2 _v2))),(_p _v15),(_p (_a _v13 _v12)),(_p (_a (_a (_a (_a (_m (-4) _v18) (_m 3 _v12)) (_m (-1) _v9)) (_m 2 _v13)) (_m (-1) _v19))),(_p _v8),(_p _v20),(_p (_a _v11 (_m (-4) _v4))),(_p (_a (_m (-1) _v11) (_m 4 _v4))),(_p (_a _v20 (_m (-4) _v6))),(_p (_a (_m (-1) _v20) (_m 4 _v6))),(_p (_a (_a (_a (_a _v17 (_m (-1) _v20)) (_m (-1) _v13)) _v15) (_m (-1) _v19))),(_p (_a (_a (_a (_a (_m (-1) _v17) _v20) _v13) (_m (-1) _v15)) _v19)),(_p _v11),(_p (_m (-1) _v11)),(_p (_a (_a (_m (-1) _v19) _v15) _v12)),(_al (_p _v19) (_p (_a _v19 _v13))),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v15 (_n (-2)))) (_bo (_p (_m (-1) _v19)) (_al (_p _v19) (_p (_a (_a (_n (-1)) _v19) _v13)))))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-42) _v12)) (_m 27 _v9)) (_m 14 _v18)) (_m (-4) _v13)) (_m (-6) _v15)) (_m 6 _v10)) (_m 5 _v19)) (_m 2 _v11)) (_m (-2) _v3)) (_m (-24) _v5)) (_m (-2) _v7)) (_m (-2) _v16))),(_al (_al (_p (_a (_n (-1)) _v11)) (_p (_a (_n (-1)) (_m (-1) _v11)))) (_al (_al (_p (_a (_n (-2)) _v15)) (_p (_m (-1) _v15))) (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))))),(_p (_a _v7 _v12)),(_al (_al (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-2)) _v15)) (_p (_m (-1) _v15))) (_al (_al (_p (_a (_n (-1)) _v11)) (_p (_a (_n (-1)) (_m (-1) _v11)))) (_al (_al (_p (_a (_n (-1)) _v19)) (_p (_a (_n (-1)) (_m (-1) _v19)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))))))) (_p (_a _v7 (_n (-2))))),(_p (_a _v16 (_n 2))),(_p (_a (_a (_a _v10 (_m (-1) _v17)) (_m (-4) _v1)) _v16)),(_p (_a _v8 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v8) (_m 2 _v3)) (_n 1))),(_p (_a _v11 (_m (-8) _v5))),(_p (_a (_a (_m (-1) _v11) (_m 8 _v5)) (_n 7))),(_p (_a (_a _v10 (_m (-1) _v17)) (_m (-4) _v1))),(_p (_a (_a (_a (_m (-1) _v10) _v17) (_m 4 _v1)) (_n 3))),(_p (_a (_a _v10 _v14) (_m (-4) _v0))),(_p (_a (_a (_a (_m (-1) _v10) (_m (-1) _v14)) (_m 4 _v0)) (_n 3))),(_p (_a (_a (_m (-1) _v11) (_m 8 _v5)) (_n 4)))]
private def cutAE3x78x0U:UProof:=(_C 5 (-1) (_W 7651029159) (_C 3 (-1) (_W 568127516775) (_C 2 (-1) (_W 1115914278) (_C 16 (-1) (_J 24 (_J 24 (_W 4357216) (_C 17 0 (_J 28 (_J 28 (_J 28 (_W 0x2d21010742b847404804905363681b118070) (_W 0x10a010742b8474048c227b41545c4991)) (_J 28 (_J 28 (_E (_a _v1 _v6) (-1) (_W 0x5200fc25c607e5) (_W 0x72c20e84f09480900505048616661d0a8)) (_C 1 (-1) (_W 176101924581) (_W 0x2544a0c8041d09ed204024024829b1aba81aa3048))) (_J 28 (_J 28 (_W 155823) (_W 17035431)) (_J 28 (_J 28 (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_J 26 (_E (_a _v1 _v6) (-1) (_W 0x5200fc25c607e5) (_W 0x72c20e84f0a084800505048616661d0a8)) (_W 0x1222741226857482e0904402d288a1110e614ce8bf1)) (_J 26 (_W 0x62820e8570908881854644b6454499028) (_W 135383)))) (_W 0x850083a15c21a024024822ba546a30e8)) (_J 28 (_W 0x4272020e85708a80900505060495a4061d1) (_W 138208)))))) (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_J 26 (_W 0x42820e85708094800505060496461d0e8) (_W 0x21214020e85708090800505060495c69d0e8)) (_J 26 (_W 0x62820e8570809881854644b6454499068) (_W 0x850083a15c2024a0114113c2e34f8030))))) (_E (_a _v1 _v6) (-1) (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_J 26 (_W 0x234c20e9a70484000247a0252522b8623048) (_W 0x23492020e9a70484000247a0252522786a3048)) (_J 26 (_W 0x11a61074d38242000122040252522b8623028) (_W 0x23492020e9a7048400024720252522786a3068)))) (_J 28 (_J 28 (_J 28 (_W 0x4a89404041d09ed3d012012414d2d11c005118070) (_W 0x10a010742b8474048c227b41545c4991)) (_J 28 (_J 28 (_W 0x72c20e84f09480900505048616661d0a8) (_W 0x2544a0c8041d09ed204024024829a5b7a81aa3048)) (_J 28 (_J 28 (_W 155823) (_W 17035431)) (_J 28 (_J 28 (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_J 26 (_W 0x72c20e84f0a084800505048616661d0a8) (_W 0x7e8890ca09134279112e090d402d28889140e6a4ce8bf1)) (_J 26 (_W 0x13a292107427c504440c2a2631b0294499028) (_W 135383)))) (_W 0x850083a15c21a024024822ba546a30e8)) (_J 28 (_W 0x72b2020e84f09a80900505048615a4261d1) (_W 138208)))))) (_W 0x72b2020e84f090a00505048615a4261d0e8))))) (_C 10 0 (_W 0x1892a083a15c2424114113c3a28f80b0) (_C 2 0 (_W 142501608486) (_W 0x8522a083a15c24246113c2e2a28f80b0)))) (_J 24 (_J 24 (_W 4357216) (_J 28 (_J 28 (_J 28 (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_J 26 (_W 0x21210743384140224a022786461f088) (_W 0x84050083a17d2021a00245a0237c6a30c8)) (_J 26 (_W 0x212107433841402262022786461f028) (_W 0x42028041d0be9010d0012411be3518070)))) (_W 0x1080a010742ff4048c227b41545c4991)) (_J 28 (_J 28 (_W 0x21210742f94048224a022786461f088) (_W 0x1080a010742f94048224a022785c69f088)) (_J 28 (_J 28 (_W 155823) (_W 17035431)) (_J 28 (_J 28 (_J 26 (_J 26 (_W 147631) (_W 151719)) (_J 26 (_J 26 (_W 0x21210743384140224a022786461f088) (_W 0x1080a010742fc404740227a022785c69f1)) (_J 26 (_W 0x212107433841402262022786461f028) (_W 135383)))) (_W 0x84050083a17da024024822ba546a30e8)) (_J 28 (_W 0x2111010742fc4048224a02278594161f1) (_W 138208)))))) (_W 0x2111010742f850224a02278594161f0c8))) (_W 0x12809083a19c24114113c322628f80b0))))))
private theorem cutAE3x78x0 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutAE3x78x0F):False:=
 _goL 32 7 ctx cutAE3x78x0F cutAE3x78x0U 40 h (by decide +kernel)
private def cutAE3x78x1F:List Formula:=[(_p _v12),(_p (_a (_m (-1) _v9) _v12)),(_p _v9),(_p _v18),(_p (_a (_a (_m (-1) _v12) (_m (-1) _v18)) (_n 1))),(_p _v10),(_p (_a (_m (-1) _v10) (_n 1))),(_p (_a (_a _v15 (_m (-1) _v10)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v15) _v10) (_m 2 _v2))),(_p _v15),(_p (_a _v13 _v12)),(_p (_a (_a (_a (_a (_m (-4) _v18) (_m 3 _v12)) (_m (-1) _v9)) (_m 2 _v13)) (_m (-1) _v19))),(_p _v8),(_p _v20),(_p (_a _v11 (_m (-4) _v4))),(_p (_a (_m (-1) _v11) (_m 4 _v4))),(_p (_a _v20 (_m (-4) _v6))),(_p (_a (_m (-1) _v20) (_m 4 _v6))),(_p (_a (_a (_a (_a _v17 (_m (-1) _v20)) (_m (-1) _v13)) _v15) (_m (-1) _v19))),(_p (_a (_a (_a (_a (_m (-1) _v17) _v20) _v13) (_m (-1) _v15)) _v19)),(_p (_a _v11 (_n (-4)))),(_p _v20),(_p (_m (-1) _v20)),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_p (_a (_m (-1) _v11) _v15)),(_al (_p (_a (_a (_m (-2) _v11) _v19) _v15)) (_p (_a (_a (_m (-2) _v11) _v12) _v15))),(_al (_p (_a (_m (-5) _v11) (_m 4 _v15))) (_p (_a (_a (_m (-2) _v11) _v19) _v15))),(_al (_p (_a (_a (_m (-1) _v19) _v15) _v12)) (_bo (_p (_a (_a (_a _v19 (_m (-2) _v11)) (_m (-1) _v8)) _v15)) (_p (_a (_a (_a (_m (-1) _v19) (_m 2 _v11)) _v8) (_m (-1) _v15))))),(_p (_a (_a (_m (-1) _v19) (_m 2 _v15)) _v12)),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-42) _v12)) (_m 27 _v9)) (_m 14 _v18)) (_m (-4) _v13)) (_m (-6) _v15)) (_m 3 _v10)) (_m 5 _v19)) (_m 2 _v11)) (_m (-2) _v3)) (_m (-24) _v5)) (_m (-2) _v7)) (_m (-2) _v16))),(_al (_p (_a (_a (_m (-1) _v19) _v15) _v12)) (_al (_p (_a (_a (_a (_a (_m (-2) _v19) (_m (-1) _v10)) _v15) (_m 2 _v11)) (_m 2 _v12))) (_p (_a (_a (_a (_a (_a (_m (-10) _v19) (_m (-4) _v10)) (_m 8 _v15)) (_m 8 _v11)) (_m 10 _v12)) (_n 4))))),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v8 (_n (-1)))) (_p (_a (_m (-1) _v8) (_n 1))))),(_p (_a _v7 _v12)),(_al (_al (_p (_m (-1) _v11)) (_al (_p (_a (_n 2) (_m (-1) _v15))) (_al (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))) (_al (_p (_a (_n (-2)) _v8)) (_bo (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_p (_a (_n (-2)) _v8)) (_p (_m (-1) _v8)))))))) (_p (_a _v7 (_n (-2))))),(_al (_al (_p (_m (-1) _v11)) (_al (_p (_a (_n 2) (_m (-1) _v15))) (_al (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))) (_al (_al (_p (_a (_n (-1)) _v8)) (_p (_a (_n (-1)) (_m (-1) _v8)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))))))) (_p (_a _v7 (_n (-3))))),(_al (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_p (_a (_n (-3)) _v8)) (_p (_a (_n 1) (_m (-1) _v8)))))) (_p (_a _v7 (_n (-2))))),(_p (_a _v16 (_n 2))),(_p (_a (_a (_a _v10 (_m (-1) _v17)) (_m (-4) _v1)) _v16)),(_al (_al (_al (_p (_a (_n (-1)) _v17)) (_p (_a (_n (-1)) (_m (-1) _v17)))) (_p (_m (-1) _v14))) (_p (_a (_a (_m (-4) _v0) _v10) _v16))),(_p (_a _v8 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v8) (_m 2 _v3)) (_n 1))),(_p (_a _v11 (_m (-8) _v5))),(_p (_a (_a (_m (-1) _v11) (_m 8 _v5)) (_n 7))),(_p (_a (_a _v10 (_m (-1) _v17)) (_m (-4) _v1))),(_p (_a (_a (_a (_m (-1) _v10) _v17) (_m 4 _v1)) (_n 3))),(_p (_a (_a _v10 _v14) (_m (-4) _v0))),(_p (_a (_a (_a (_m (-1) _v10) (_m (-1) _v14)) (_m 4 _v0)) (_n 3))),(_p (_a (_a (_m (-1) _v11) (_m 8 _v5)) (_n 4)))]
private def cutAE3x78x1U:UProof:=(_J 34 (_J 34 (_W 17232039) (_J 34 (_W 547238055) (_J 34 (_J 34 (_W 138214) (_C 3 (-1) (_W 567993561191) (_J 27 (_J 23 (_J 23 (_W 4349024) (_W 0x210515c24a4282545114911c2279f088)) (_W 17133759)) (_C 17 2 (_W 0xc4a4445749894a092a2b063191051513e58050) (_C 1 (-2) (_J 35 (_J 35 (_J 35 (_W 131351) (_W 138725)) (_J 35 (_J 35 (_J 30 (_W 0x234820a921f8411209e820524212378049231) (_J 30 (_W 0x212e18407009090122ca2387451f1) (_W 0x16916cd60437803102206c4662423816524f839))) (_W 140000)) (_J 35 (_J 30 (_W 0xcd30a414d2f22ab25782496051020141f874d2691c6b0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x274ce945e58d05e434328270c93e91510fc3a833ca1c150)) (_W 17330463)) (_C 15 4 (_C 12 0 (_W 0x4081110e050405828774d) (_W 0x1de6d22d9ac0883102206c4662423816524f839)) (_C 5 0 (_C 2 2 (_W 18213061324871) (_J 31 (_J 31 (_W 4414560) (_W 0x36419c76d2959ac098105200691e04d188d37c1c330)) (_W 17428767))) (_W 0x16f1db499ac0883102206c4619c0b2927c1c6f0))))) (_J 23 (_J 23 (_W 4349024) (_W 0x2347a4a92c6119414426024124212378d18070)) (_W 17133759))))) (_C 3 0 (_J 23 (_J 23 (_W 4349024) (_W 0x8d01a3d25497d6101a426024124212378d180b0)) (_W 17133759)) (_C 17 5 (_W 0x6200a443f2a48488c092a2b0631913513e580d0) (_C 16 (-2) (_C 7 2 (_J 31 (_J 31 (_W 4414560) (_C 8 2 (_W 0xf5240574945708082a12242629210923d180b0) (_J 30 (_W 0x116426445748488a4a04c02499291923ec8030) (_J 30 (_W 0x27ca206a1d0ae34069e504e1927d22a21f8756bca1c350) (_C 1 (-3) (_W 0x4683f098a4b0b484b2a000c0229490fc342ea80d0) (_C 13 3 (_W 0x1322d699115d21223025aaac9847160fd68bb1) (_W 0x9308a01a94c889e0c52079251093248340617ec8290))))))) (_W 4702236991)) (_J 31 (_J 31 (_W 4414560) (_J 30 (_W 0x149c88c887e2498a4a04c02499291923ec8030) (_J 30 (_W 0x2121018515c30081411a42821f827a10a8) (_W 0x2548aa290ae5448965028028d4cc8472a13fe4709e38)))) (_W 4702236991))) (_J 30 (_W 0x148c88c887e3488b260124c948c8ee94ac83b0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x2101018517c2c081411a42821f827a10a8)) (_W 4568019263)) (_J 31 (_J 31 (_W 4414560) (_W 0x2544aa290be5408965028028d4cc8472a13fe4709e38)) (_W 4568019263)))))))) (_J 31 (_J 31 (_W 4414560) (_W 0x72820a2785348404912da43024a279d0a8)) (_W 0x4e9244586a50514829092a2b0631913513e58050))))))) (_J 34 (_J 34 (_J 33 (_J 33 (_W 17199271) (_J 33 (_W 546189479) (_J 33 (_J 33 (_W 137958) (_J 27 (_J 23 (_J 23 (_W 4349024) (_W 0x12e18480a0282545114911c2279f088)) (_W 17100991)) (_C 13 2 (_W 0x2446382d25a2212824abac78470e0fce8bf1) (_C 1 (-2) (_J 35 (_J 35 (_J 35 (_W 135439) (_W 138725)) (_J 35 (_J 35 (_J 30 (_W 0x10a012a2b184130084e4102521051dc49231) (_J 30 (_W 0x1480170c20d88024208d27c49231) (_W 0x14a19075b2c68568e4280d128cc5a19c399c75aa39))) (_W 140000)) (_J 35 (_J 30 (_W 0xcd20a414d2f22ab25782496051020141f874d2691c6b0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x2748e945e58d05e434328270c93e91510fc3a833ca1c150)) (_W 17297695)) (_C 15 4 (_C 12 0 (_W 0x408110fe050405828774d) (_W 0x1ad1d250c83ad96348280d128cc5a19c399c75aa39)) (_C 5 0 (_C 2 2 (_W 18213061292103) (_J 31 (_J 31 (_W 4414560) (_W 0x36419c76d0959ac098105200691e04d188d37c1c330)) (_W 17395999))) (_W 0x16f1db419ac0903002206c4619c0b2927c1c6f0))))) (_J 23 (_J 23 (_W 4349024) (_W 0x2347a0a92c6119414426024124212378d18070)) (_W 17100991))))) (_C 3 0 (_J 23 (_J 23 (_W 4349024) (_W 0x8d01a3d05497d6101a426024124212378d180b0)) (_W 17100991)) (_C 17 5 (_W 0x62009c43f2a48498b092a2b0631913513e580d0) (_C 16 (-2) (_C 7 2 (_J 31 (_J 31 (_W 4414560) (_C 8 2 (_W 0xf5240574145708092912242629210923d180b0) (_J 30 (_W 0x116425c4574849894a04c02499291923ec8030) (_J 30 (_W 0x27ca20699d0ae34069e504e1927d22a21f8756bca1c350) (_C 13 3 (_W 0x1320d697115d21262c25aaac9847160fd68bb1) (_W 0x5283fc83ad9634068851671c14662d0ce113f5470aa38)))))) (_W 4702204223)) (_J 30 (_W 0x149c88b887e24a8a260124c948c8ee94ac83b0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x2121016515c30081411a42821f827a10a8)) (_W 4702204223)) (_J 31 (_J 31 (_W 4414560) (_W 0x2548a9a90ae54888e5028028d4cc8472a13fe4709e38)) (_W 4702204223))))) (_J 30 (_W 0x148c88b887e3498a260124c948c8ee94ac83b0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x2101016517c2c081411a42821f827a10a8)) (_W 4567986495)) (_J 31 (_J 31 (_W 4414560) (_W 0x2544a9a90be54488e5028028d4cc8472a13fe4709e38)) (_W 4567986495)))))))) (_W 0x4e945850525340504a092a2b0631913513e58050))))) (_J 33 (_J 26 (_J 27 (_J 31 (_J 31 (_W 4414560) (_W 0x42b25e524641d1490a05a4c23e6054631c1d0)) (_W 17264911)) (_C 1 (-2) (_C 10 0 (_C 2 2 (_W 0x72125f95a2fa447) (_J 30 (_W 0x1824d02d9ac09811020d40ee04cb8c42927c1c6f0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x16a4d02d9ac09810520d0d451dc09911cb7c1c330)) (_W 17395983)) (_J 31 (_J 31 (_W 4414560) (_W 0x34a3a3e0943e3e744e884a8e1a0f9070ef44d487294c9c0b15c38)) (_W 17395983))))) (_J 30 (_W 0x291b44290d34bca48c96a09431a3d0343bdd26b1c7d0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x1571c08f960985f2fa64cdc9b901012c7f0264bcfe97d07e113c7f8b0c038)) (_W 17363215)) (_C 3 1 (_J 31 (_J 31 (_W 4414560) (_W 0x1da091b41a80521a6d4f2f22e8a51331a28c0688f6b1c550)) (_W 17395983)) (_J 31 (_J 31 (_W 4414560) (_C 0 0 (_C 13 3 (_W 0xa98e468cd13a4141f8d31a5942cc28a90e0283faa81497c734639) (_C 8 4 (_W 0x4a80d1ca2a0142be5e45d14a06a4c378546b1c550) (_W 0x5e83519a7f42bcd39a1ae380e0745e87f5285509a4b0f238))) (_C 13 3 (_W 0xa98e468cd13a4141f8d31a5942cc28a90e0283faa81497c734639) (_C 8 4 (_W 0x4a80d1ca2a0142be5e45d14a06a4c378546b1c550) (_W 0x5e83519a7f42bcd39a1ae380e0745e87f5285509a4b0f238))))) (_W 4299551039)))))) (_J 31 (_J 31 (_W 4414560) (_W 0x1da0141ab0521a196741e88521ebfc46a0d15a955048cb0b638)) (_W 17330447)))) (_C 3 0 (_W 4437467407) (_C 2 1 (_W 4562207472678) (_J 27 (_J 31 (_J 31 (_W 4414560) (_W 0xc40414570b088909702385969f088)) (_W 17330447)) (_J 35 (_J 35 (_J 35 (_C 1 (-2) (_C 5 0 (_J 30 (_W 0xad2488ac87e9012049260124c948c8ee94ac8330) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x17f1c2d13209064b21fa4192484a1d01d95917c1ad90c8)) (_W 17428751)) (_C 3 1 (_J 31 (_J 31 (_W 4414560) (_W 0x11a10e381a1d0e44a925f5841520812264a48be4d518070)) (_W 17461519)) (_C 16 (-2) (_J 31 (_J 31 (_W 4414560) (_C 0 0 (_C 13 3 (_W 0x4b9248515231450fd202925071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08fa2d0644285708ca0812215e0d518070) (_W 0x4a87d26a1de3c531c576a6d43ec700c0889514e050794b0f638))) (_C 13 3 (_W 0x4b9248515231450fd202925071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08fa2d0644285708ca0812215e0d518070) (_W 0x4a87d26a1de3c531c576a6d43ec700c0889514e050794b0f638))))) (_W 4433834303)) (_J 31 (_J 31 (_W 4414560) (_W 0x4a81501ef2c4f8e6e8ad8e9e847491d1508b1c740167a4f42fa5510d2c3d0)) (_W 4433834303)))))) (_J 30 (_W 0xed34e0c4a2849e80928fe991214a88170) (_J 30 (_W 0x9d104f18584809119c302628f8070) (_W 0x16f1cb519ac09811036230ce05018a927c1c6f0)))) (_J 31 (_J 31 (_W 4414560) (_W 0x1c9c808289e18101208e10c092b4821d0a8)) (_W 17395983))) (_W 138725)) (_J 35 (_J 35 (_J 30 (_W 0x31010515c202904940238238595451f1) (_J 30 (_W 0xc4244457483a492501916111d2ca829511) (_W 0x1683222d9ac086f202206c1a6511c09832524f839))) (_W 140000)) (_J 35 (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x14888ae905490143a024bb223a646510e8)) (_W 17297695)) (_J 30 (_C 2 2 (_C 1 (-2) (_J 31 (_J 31 (_W 4414560) (_W 0x19a1c48a82920a0fca85922a0a638a60046ca0511a0141f8925edfe39)) (_W 17363231)) (_W 0x13a91614149354920096e0231913580d258010)) (_J 31 (_J 31 (_W 4414560) (_W 0x18a4888ae909490141a02523fa59485d10c8)) (_W 17330463))) (_C 2 2 (_C 10 0 (_C 12 0 (_W 0x810120d43f81410160a17c8847) (_W 0x1de4d06445b3581302206c1a6511c09832524f839)) (_C 1 (-2) (_C 5 0 (_C 3 1 (_J 31 (_J 31 (_W 4414560) (_W 0x11a10e381a0547a1c89524beb0b0812264a48be4d518070)) (_W 17461535)) (_C 16 (-2) (_J 31 (_J 31 (_W 4414560) (_C 0 0 (_C 13 3 (_W 0x4b9248500a4a4628a1fa5a5071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08fa392d064428570b0812215e0d518070) (_W 0x29e387a454fdc76a42b9532a116380e00453c7dc42fbd8e5947821a59))) (_C 13 3 (_W 0x4b9248500a4a4628a1fa5a5071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08fa392d064428570b0812215e0d518070) (_W 0x29e387a454fdc76a42b9532a116380e00453c7dc42fbd8e5947821a59))))) (_W 17494303)) (_J 31 (_J 31 (_W 4414560) (_W 0x4a81501ef2c4f8e124757456c74f42f9508b1c740167a4f42fa5510d2c3d0)) (_W 17494303)))) (_W 0x394113c21c1fc26)) (_W 0x274e262c282925a92824bb263226aca3b258050))) (_J 31 (_J 31 (_W 4414560) (_C 5 0 (_W 0x2ce38b20d4959ac098105200691e04d188d37c1c330) (_W 0x16f1cb519ac0981052006c4619c0a0347c1c330))) (_W 17330463))))) (_W 135439)))) (_C 17 5 (_J 31 (_J 31 (_W 4414560) (_W 0x109880828ae1016124184860495969d0e8)) (_W 17395983)) (_C 16 (-2) (_C 7 2 (_J 31 (_J 31 (_W 4414560) (_C 8 2 (_W 0x1ea48e8480828ae101624483c52922f8411180b0) (_J 30 (_W 0x1165244457484b4a04c02499291919e32c8030) (_J 30 (_W 0x27ca28681d0ae34069e504e1927d22a21f8756bca1c350) (_C 13 3 (_W 0x2641b028244457484d096a18708e2ce2d68bb1) (_C 10 0 (_W 0x8504a99475b2c680d3671c14662d0ce113f5470aa38) (_C 5 0 (_W 0x1a71c0502a8d0e45ab35810027e4021a57935861c5b0) (_W 0x16f1f3519ac0801352006c4619c0a0347c1c470)))))))) (_W 17461519)) (_J 30 (_W 0x425242020a2b86f419240917c01224918150) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x2121410515c30081411a42821f827a10a8)) (_W 17461519)) (_J 31 (_J 31 (_W 4414560) (_W 0x4a9b502a0a42b954ca05005089a4472a6457e4709e38)) (_W 17461519))))) (_J 30 (_W 0x421242020a2f867419240917c01224918150) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x2101410517c2c081411a42821f827a10a8)) (_W 17428751)) (_J 31 (_J 31 (_W 4414560) (_W 0x4a93502a0a42f953ca05005089a4472a6457e4709e38)) (_W 17428751))))))))))) (_J 48 (_J 33 (_J 27 (_W 0x10170c28280504a8ad2238614c51f1) (_C 2 1 (_W 4563281214502) (_J 30 (_W 0x1890170c282804940238238595451f1) (_J 30 (_W 0x52025c30a0e01202258238585451f1) (_W 0x1320d22d9ac096f002206c1a6511c09832524f839))))) (_W 139488)) (_W 17232151)))))) (_J 27 (_J 26 (_C 1 (-2) (_W 0xed00a434d2f25232d25a80c68f40d0de91749ac709e38) (_W 0x720b841400b116243024b1a428e8030)) (_C 18 0 (_W 0x10a11c1692109613d05b911d323288070) (_C 19 3 (_W 0xf4970c2401628d0e11c30a628f80f0) (_C 2 1 (_W 4563281214502) (_J 23 (_J 23 (_W 4349024) (_W 17592511)) (_C 1 (-2) (_W 0x11a214549630900587ac21240917c424918150) (_W 0x72728b841400b0470860495a40428e8030))))))) (_C 16 (-2) (_C 2 1 (_W 4563281214502) (_C 3 0 (_J 23 (_J 23 (_W 4349024) (_W 0xa444941715850592222811c2cb4f8030)) (_C 18 0 (_W 0xc4a464941715850591a017c2d34f8030) (_C 5 0 (_W 0x17a490444a338ac282cb117c2faa28f80f0) (_W 0x569251700ac282c9d19c30a628f80f0)))) (_C 17 5 (_J 31 (_J 31 (_W 4414560) (_W 0x108088a28ae1412124184860495969d0e8)) (_W 4433768767)) (_C 7 2 (_J 31 (_J 31 (_W 4414560) (_C 8 2 (_W 0x1e9480849e828ae141224483c52922f8411180b0) (_J 30 (_W 0x10e425c4574a494a04c02499291919e32c8030) (_J 30 (_W 0x27c620699d0ae34868e504e1927d22a21f8756bca1c350) (_C 13 3 (_W 0x2641a9202944574a4b096a18708e2ce2d68bb1) (_C 10 0 (_W 0x8504ad9075b2c690d1671c14662d0ce113f5470aa38) (_C 5 0 (_W 0x1a71c0502a8e45a1ab35812023e4021a57935861c5b0) (_W 0xb78e23b419ac0901152006c4619c0a0347c1c470)))))))) (_W 4567986495)) (_J 30 (_W 0x421202028a2b86f419240917c01224918150) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x2101016515c30081411a42821f827a10a8)) (_W 4567986495)) (_J 31 (_J 31 (_W 4414560) (_W 0x4a89506a4a42b954ca05005089a4472a6457e4709e38)) (_W 4567986495)))))))) (_C 8 1 (_C 18 0 (_W 0xc404041417182c9d6911c30b0f8030) (_C 2 1 (_W 4565428698150) (_J 23 (_J 23 (_W 4349024) (_W 17690815)) (_C 5 0 (_W 0x2f448884041467182cb117c2faa28f80f0) (_W 0xad308082e0182c9d19c30a628f80f0))))) (_C 16 (-1) (_C 3 0 (_W 4446286151) (_C 2 1 (_W 4566502439974) (_J 30 (_W 0x310141251bc28a011c11c2caa28f8090) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x424a024a3784c41404b811c2279f068)) (_W 143767)) (_J 31 (_J 31 (_W 4414560) (_W 0x5a81522a2a437951ca05005089a4472a6457e4709e38)) (_W 143767)))))) (_J 30 (_W 0x1486a8e0e4ae8092ec88e991214a881f0) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x1084a2e304c41404b811c2279f068)) (_W 135575)) (_J 31 (_J 31 (_W 4414560) (_W 0x1024d02d9b808a900362331211c0a0347c1c470)) (_W 135575))))))))) (_W 17494119)) (_J 34 (_J 27 (_W 0x12e1848510a09515a43f00614c51f1) (_C 2 1 (_W 4562207472678) (_J 30 (_W 0x31002e18487109082058238595451f1) (_J 30 (_W 0x52005c3090e21202258238585451f1) (_W 0x1320d02d9ac08ef102206c1a6511c09832524f839))))) (_W 139744)))))) (_J 27 (_J 31 (_J 31 (_W 4414560) (_W 0x25c3090a8909515a43f006161f0c8)) (_J 26 (_W 0x42b25e4e524a48502d2611f30289d2631c5d0) (_C 18 0 (_W 0x10a31c1692941213d05b911d323288070) (_C 2 1 (_W 4563281214502) (_W 0x3145c3090a084b811c2caa28f8090))))) (_C 8 1 (_C 18 0 (_W 0xc40414170c24309d6911c30b0f8030) (_J 31 (_J 31 (_W 4414560) (_W 17395967)) (_C 16 0 (_C 2 1 (_W 4566502439974) (_J 23 (_J 23 (_W 4349024) (_W 17658047)) (_C 5 0 (_W 0x2f44898414670c2430b117c2faa28f80f0) (_W 0xad5082e00c24309d19c30a628f80f0)))) (_W 0x8504141714309d6911c30a628f80f0)))) (_C 3 0 (_W 4429476167) (_C 2 1 (_W 4564354956326) (_J 30 (_W 0x31014515c242ca011c11c2caa28f8090) (_J 30 (_J 31 (_J 31 (_W 4414560) (_W 0x420a4a2b8485441404b811c2279f068)) (_W 139663)) (_J 31 (_J 31 (_W 4414560) (_W 0x5a81525215ca8952ca05005089a4472a6457e4709e38)) (_W 139663)))))))))
private theorem cutAE3x78x1 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutAE3x78x1F):False:=
 _goL 32 7 ctx cutAE3x78x1F cutAE3x78x1U 48 h (by decide +kernel)
private def cutAE3x78x2F:List Formula:=[(_p _v13),(_p (_a (_m (-1) _v10) _v13)),(_p _v10),(_p _v19),(_p (_a (_a (_m (-1) _v13) (_m (-1) _v19)) (_n 1))),(_p _v11),(_p (_a (_m (-1) _v11) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v11)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v16) _v11) (_m 2 _v2))),(_p _v16),(_p (_a _v14 _v13)),(_p (_a (_a (_a (_a (_m (-4) _v19) (_m 3 _v13)) (_m (-1) _v10)) (_m 2 _v14)) (_m (-1) _v20))),(_p _v9),(_p _v21),(_p (_a _v12 (_m (-4) _v4))),(_p (_a (_m (-1) _v12) (_m 4 _v4))),(_p (_a _v21 (_m (-4) _v6))),(_p (_a (_m (-1) _v21) (_m 4 _v6))),(_p (_a (_a (_a (_a _v18 (_m (-1) _v21)) (_m (-1) _v14)) _v16) (_m (-1) _v20))),(_p (_a (_a (_a (_a (_m (-1) _v18) _v21) _v14) (_m (-1) _v16)) _v20)),(_p (_a _v12 (_n (-4)))),(_p _v21),(_p (_m (-1) _v21)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v11 (_n (-1)))) (_p (_a (_m (-1) _v11) (_n 1))))),(_p (_a (_a _v14 (_m (-1) _v16)) _v20)),(_p (_a (_a (_m (-1) _v14) _v16) (_m (-1) _v20))),(_p (_a (_a (_a (_m (-1) _v12) _v7) _v16) _v13)),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_p (_a _v16 (_n (-2))))),(_p _v18),(_p (_m (-1) _v18)),(_p (_a (_n (-1)) _v15)),(_al (_p (_a (_a (_a (_a (_m (-1) _v9) (_m (-2) _v12)) _v20) _v16) _v15)) (_p (_a (_a (_a (_m (-2) _v12) _v16) _v13) (_m 2 _v15)))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-42) _v13)) (_m 27 _v10)) (_m 14 _v19)) (_m (-4) _v14)) (_m (-6) _v16)) (_m 3 _v11)) (_m 5 _v20)) (_m 2 _v12)) (_m (-2) _v3)) (_m (-24) _v5)) (_m (-2) _v8)) (_m (-2) _v17))),(_al (_p (_a (_a (_m (-1) _v20) _v16) _v13)) (_al (_p (_a (_a (_a (_a (_m (-2) _v20) (_m (-1) _v11)) _v16) (_m 2 _v12)) (_m 2 _v13))) (_p (_a (_a (_a (_a (_a (_m (-10) _v20) (_m (-4) _v11)) (_m 8 _v16)) (_m 8 _v12)) (_m 10 _v13)) (_n 4))))),(_al (_al (_p (_a (_n (-2)) _v19)) (_p (_m (-1) _v19))) (_bo (_p (_a _v9 (_n (-1)))) (_p (_a (_m (-1) _v9) (_n 1))))),(_p (_a _v8 _v13)),(_al (_al (_p (_m (-1) _v12)) (_al (_p (_a (_n 2) (_m (-1) _v16))) (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_p (_a (_n (-2)) _v9)) (_bo (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))) (_al (_p (_a (_n (-2)) _v9)) (_p (_m (-1) _v9)))))))) (_p (_a _v8 (_n (-2))))),(_al (_al (_p (_m (-1) _v12)) (_al (_p (_a (_n 2) (_m (-1) _v16))) (_al (_al (_p (_a (_n (-2)) _v11)) (_p (_m (-1) _v11))) (_al (_al (_p (_a (_n (-1)) _v9)) (_p (_a (_n (-1)) (_m (-1) _v9)))) (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))))))) (_p (_a _v8 (_n (-3))))),(_al (_al (_al (_p (_a (_n (-1)) _v11)) (_p (_a (_n (-1)) (_m (-1) _v11)))) (_al (_al (_p (_a (_n (-1)) _v13)) (_p (_a (_n (-1)) (_m (-1) _v13)))) (_al (_p (_a (_n (-3)) _v9)) (_p (_a (_n 1) (_m (-1) _v9)))))) (_p (_a _v8 (_n (-2))))),(_p (_a _v17 (_n 2))),(_p (_a (_a (_a _v11 (_m (-1) _v18)) (_m (-4) _v1)) _v17)),(_al (_al (_al (_p (_a (_n (-1)) _v18)) (_p (_a (_n (-1)) (_m (-1) _v18)))) (_p (_m (-1) _v15))) (_p (_a (_a (_m (-4) _v0) _v11) _v17))),(_p (_a _v9 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v9) (_m 2 _v3)) (_n 1))),(_p (_a _v12 (_m (-8) _v5))),(_p (_a (_a (_m (-1) _v12) (_m 8 _v5)) (_n 7))),(_p (_a (_a _v11 (_m (-1) _v18)) (_m (-4) _v1))),(_p (_a (_a (_a (_m (-1) _v11) _v18) (_m 4 _v1)) (_n 3))),(_p (_a (_a _v11 _v15) (_m (-4) _v0))),(_p (_a (_a (_a (_m (-1) _v11) (_m (-1) _v15)) (_m 4 _v0)) (_n 3))),(_p (_a (_a (_m (-1) _v12) (_m 8 _v5)) (_n 4)))]
private def cutAE3x78x2U:UProof:=(_J 31 (_J 41 (_J 41 (_J 41 (_W 17166575) (_W 17199335)) (_W 17133815)) (_C 3 (-1) (_W 567993659495) (_C 2 (-1) (_W 1118535718) (_W 0x29111d110fe3628a2340a0b07f100cc22a827c80f0)))) (_C 3 (-1) (_W 567993659495) (_C 2 (-1) (_W 1118535718) (_J 41 (_J 41 (_J 41 (_W 17166575) (_W 17199335)) (_W 17133815)) (_C 13 0 (_C 20 (-1) (_J 27 (_J 27 (_W 4381792) (_W 0x3d310105010fc34280312496515e24b518050)) (_W 0x3d4105010fc342803ea4b28de5224918210)) (_C 16 0 (_C 5 0 (_C 17 3 (_C 3 2 (_C 0 0 (_W 0x1cb08c24782b84770d) (_W 0x29211045710f03f)) (_W 0xa5041485188487e9a94101b19111eae3658010)) (_W 0xa5148504888ee941d18111eae3658050)) (_W 0x668041485049487e9a94101b11beae3658010)) (_C 17 0 (_C 11 0 (_J 23 (_J 23 (_W 4349024) (_W 0x25118105190ff342809a1215d11ca279d028)) (_W 17887423)) (_C 2 0 (_W 0x1090a1843f089e0ae117c26) (_J 36 (_J 36 (_W 17297575) (_J 36 (_W 18144744599615) (_J 36 (_J 36 (_W 138726) (_W 17461543)) (_J 36 (_J 34 (_J 34 (_W 4439136) (_W 0x310fca0342180080901430a2395969d088)) (_W 17527079)) (_J 59 (_J 36 (_W 17330471) (_W 140256)) (_J 37 (_J 37 (_W 17330343) (_J 37 (_W 18144610414655) (_J 37 (_J 37 (_W 138982) (_W 17428783)) (_J 37 (_J 37 (_W 17494319) (_W 17592423)) (_J 37 (_W 17297711) (_W 140512)))))) (_W 0x63820a021f858600a18511caca828e8010))))))) (_W 0x63820a021f860580a18511caca828e8010)))) (_C 2 0 (_C 1 (-1) (_W 0x1480903f08f0a7047) (_C 0 0 (_W 0xe4a4846123c15c22f8447) (_C 14 0 (_W 0xfd0cb4a2fc420a23868501f993047468d4ba3b) (_J 27 (_J 27 (_W 0x14a29af5211bc41212522) (_W 0x7a32c610511c34288245b01bdb118070)) (_W 142736514086))))) (_W 0x850492a4888ee941d18111eae3658050))))) (_W 0xe4440414043f0d0a01430a239595051d1))))))
private theorem cutAE3x78x2 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutAE3x78x2F):False:=
 _goL 32 7 ctx cutAE3x78x2F cutAE3x78x2U 51 h (by decide +kernel)
private def cutAE3x78x3F:List Formula:=[(_p _v12),(_p (_a (_m (-1) _v9) _v12)),(_p _v9),(_p _v18),(_p (_a (_a (_m (-1) _v12) (_m (-1) _v18)) (_n 1))),(_p _v10),(_p (_a (_m (-1) _v10) (_n 1))),(_p (_a (_a _v15 (_m (-1) _v10)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v15) _v10) (_m 2 _v2))),(_p _v15),(_p (_a _v13 _v12)),(_p (_a (_a (_a (_a (_m (-4) _v18) (_m 3 _v12)) (_m (-1) _v9)) (_m 2 _v13)) (_m (-1) _v19))),(_p _v8),(_p _v20),(_p (_a _v11 (_m (-4) _v4))),(_p (_a (_m (-1) _v11) (_m 4 _v4))),(_p (_a _v20 (_m (-4) _v6))),(_p (_a (_m (-1) _v20) (_m 4 _v6))),(_p (_a (_a (_a (_a _v17 (_m (-1) _v20)) (_m (-1) _v13)) _v15) (_m (-1) _v19))),(_p (_a (_a (_a (_a (_m (-1) _v17) _v20) _v13) (_m (-1) _v15)) _v19)),(_p (_a _v11 (_n (-4)))),(_p _v20),(_p (_m (-1) _v20)),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_p (_a (_a (_a _v19 (_m (-2) _v11)) (_m (-1) _v8)) _v15)),(_p (_a (_a (_a (_m (-1) _v19) (_m 2 _v11)) _v8) (_m (-1) _v15))),(_p (_a (_a (_a (_m (-1) _v19) (_m 2 _v15)) _v12) (_m (-4) _v18))),(_p (_a (_a (_a (_a (_a (_m (-5) _v19) (_m 4 _v11)) (_m 4 _v15)) (_m (-2) _v10)) (_m 5 _v12)) (_n 2))),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v8 (_n (-1)))) (_p (_a (_m (-1) _v8) (_n 1))))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-42) _v12)) (_m 27 _v9)) (_m 14 _v18)) (_m (-4) _v13)) (_m (-6) _v15)) (_m 3 _v10)) (_m 5 _v19)) (_m 2 _v11)) (_m (-2) _v3)) (_m (-24) _v5)) (_m (-2) _v7)) (_m (-2) _v16))),(_al (_p (_a (_a (_m (-1) _v19) _v15) _v12)) (_al (_p (_a (_a (_a (_a (_m (-2) _v19) (_m (-1) _v10)) _v15) (_m 2 _v11)) (_m 2 _v12))) (_p (_a (_a (_a (_a (_a (_m (-10) _v19) (_m (-4) _v10)) (_m 8 _v15)) (_m 8 _v11)) (_m 10 _v12)) (_n 4))))),(_al (_al (_p (_a (_n (-2)) _v18)) (_p (_m (-1) _v18))) (_bo (_p (_a _v8 (_n (-1)))) (_p (_a (_m (-1) _v8) (_n 1))))),(_p (_a _v7 _v12)),(_al (_al (_p (_m (-1) _v11)) (_al (_p (_a (_n 2) (_m (-1) _v15))) (_al (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))) (_al (_p (_a (_n (-2)) _v8)) (_bo (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_p (_a (_n (-2)) _v8)) (_p (_m (-1) _v8)))))))) (_p (_a _v7 (_n (-2))))),(_al (_al (_p (_m (-1) _v11)) (_al (_p (_a (_n 2) (_m (-1) _v15))) (_al (_al (_p (_a (_n (-2)) _v10)) (_p (_m (-1) _v10))) (_al (_al (_p (_a (_n (-1)) _v8)) (_p (_a (_n (-1)) (_m (-1) _v8)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))))))) (_p (_a _v7 (_n (-3))))),(_al (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))) (_al (_p (_a (_n (-3)) _v8)) (_p (_a (_n 1) (_m (-1) _v8)))))) (_p (_a _v7 (_n (-2))))),(_p (_a _v16 (_n 2))),(_p (_a (_a (_a _v10 (_m (-1) _v17)) (_m (-4) _v1)) _v16)),(_al (_al (_al (_p (_a (_n (-1)) _v17)) (_p (_a (_n (-1)) (_m (-1) _v17)))) (_p (_m (-1) _v14))) (_p (_a (_a (_m (-4) _v0) _v10) _v16))),(_p (_a _v8 (_m (-2) _v3))),(_p (_a (_a (_m (-1) _v8) (_m 2 _v3)) (_n 1))),(_p (_a _v11 (_m (-8) _v5))),(_p (_a (_a (_m (-1) _v11) (_m 8 _v5)) (_n 7))),(_p (_a (_a _v10 (_m (-1) _v17)) (_m (-4) _v1))),(_p (_a (_a (_a (_m (-1) _v10) _v17) (_m 4 _v1)) (_n 3))),(_p (_a (_a _v10 _v14) (_m (-4) _v0))),(_p (_a (_a (_a (_m (-1) _v10) (_m (-1) _v14)) (_m 4 _v0)) (_n 3))),(_p (_a (_a (_m (-1) _v11) (_m 8 _v5)) (_n 4)))]
private def cutAE3x78x3U:UProof:=(_C 3 (-1) (_W 567993561191) (_C 1 (-2) (_C 16 3 (_C 2 1 (_J 34 (_J 34 (_W 17232039) (_J 34 (_W 0x250fc23087e07e06b) (_J 34 (_J 34 (_W 138214) (_W 0x3121ca1f84610fc65606b)) (_J 34 (_J 34 (_J 33 (_J 33 (_W 17199271) (_J 33 (_W 0x80b82308fe06b) (_J 33 (_J 33 (_W 137958) (_W 0x624380b82308be5606b)) (_J 33 (_W 0x4888f6d135c45fe9a9686b) (_J 52 (_W 0x5a088bf135c45fe9a9686b) (_W 17363223)))))) (_C 12 0 (_W 0x5a088876e135c45fe9ae) (_C 10 0 (_W 0x253121c0fc2308be5606b) (_C 5 0 (_C 16 (-2) (_C 9 0 (_W 0x344f69a4445749084b090148584474c4e) (_C 13 2 (_W 0x12602d8cb16d34cb01408909a161f851701c05389c24e0391342d09a161fd08f882cb087e5b) (_W 0x27493c72923c4ad1614829c4809844971a3954239))) (_W 0x2d409bcb1541e47423e58c8831d7d312cd4c888f0d6024be97d11e3ca59)) (_W 0x63c72b41a9050be144680538968e91a19c291114292a39))))) (_W 17494119)) (_J 34 (_C 10 0 (_W 0x4a226384610fc65606b) (_C 15 2 (_W 0x2535c23087e07e06b) (_C 5 0 (_J 33 (_J 33 (_W 17199271) (_J 33 (_W 17428751) (_J 33 (_J 33 (_W 137958) (_W 17395983)) (_J 33 (_W 0x4888f6d135c45fe9a9686b) (_J 55 (_W 0x5ac88bf135c45fe9a9686b) (_W 0xf4438e098086804152487e128c4287d49491dc49231)))))) (_W 0x449cb06c0b9278e6a91536b022d038026d392d4548a877f250c39)) (_W 0xb38e9a9070140b0a174c45f880a2225c9489f1)))) (_W 139744)))))) (_C 10 0 (_W 0x146134820a2b84860818e58f07f9014751c89f1) (_C 15 2 (_W 0x2535c23087e07e06b) (_C 5 0 (_J 31 (_J 31 (_W 0x624fb604610fc652524) (_C 8 0 (_W 0xf4438e098086804152487e12142447d494923d180b0) (_C 12 0 (_W 0x5a1ac88bf135c45fe9ae) (_W 0x31c59c708d52b35811024a45a425a37814068f839)))) (_C 12 0 (_W 0x5b0889f6b135c45fe9ae) (_W 0x478043d0edce184860ca378614c51f1))) (_W 0x4bbcb5f63a2adb50a89540224c058a78e2fa78e0a93e8e5d479f239))))) (_C 5 0 (_J 35 (_J 35 (_J 35 (_J 31 (_J 31 (_W 4414560) (_C 3 1 (_W 0x11a10e38722344a925f584152081223ea4a48be4d518070) (_C 16 (-2) (_C 0 0 (_C 13 3 (_W 0x4b924a910a31450fd202925071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08fa064c285708ca081223691e0d518070) (_W 0x1020d48883b8f20857226441f473d20c8088f6cf21c690))) (_C 13 3 (_W 0x4b924a910a31450fd202925071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08fa064c285708ca081223691e0d518070) (_W 0x1020d48883b8f20857226441f473d20c8088f6cf21c690)))) (_W 0x2040087b8e128a78e6491508edc80879169ec2a4542f895861c150)))) (_W 0x7221c70e44689524b1841520a1f525245f26424918230)) (_W 138725)) (_J 35 (_J 35 (_W 0x1671c5934acd604379012690968de04d188d0524f839) (_W 140000)) (_J 35 (_C 10 0 (_C 13 3 (_C 12 0 (_W 0xbf0c28b44ab2c6102c82882472538643f46ad2ba3b) (_W 0x1de4ce38b26959ac09812690968de04d188d0524f839)) (_J 31 (_J 31 (_W 4414560) (_C 16 (-1) (_C 1 (-3) (_W 0x18f1d89b97389353eb2206c8883e8e7a4990916a4d437cb3f21c190) (_C 16 (-2) (_W 0xd44512603d638281895242510c1a48340617ec8210) (_C 17 6 (_W 0x20c1289846c70615242510c1a48340617ec8210) (_W 0xb5022826e5ce2dd86c8883e8e7a4990916a4d437833f21c190)))) (_W 0x48835068771e416ec264441f473d20c808b7f21c690))) (_W 17428767))) (_J 31 (_J 31 (_W 4414560) (_C 3 1 (_W 0x11a05421c70e44689524beb0b081223ea4a48be4d518070) (_C 16 (-2) (_C 0 0 (_C 13 3 (_W 0x4b92405152214628a1fa5a5071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08c8fa064c28570b081223691e0d518070) (_W 0x1020d4888bb8f20857226441f473d20c8088f6cf21c690))) (_C 13 3 (_W 0x4b92405152214628a1fa5a5071484143f0e62cce8bf1) (_C 8 4 (_W 0x1684a08c8fa064c28570b081223691e0d518070) (_W 0x1020d4888bb8f20857226441f473d20c8088f6cf21c690)))) (_W 0x204008370f71c2514f1cc922a17c0879169ec2a4542f895861c150)))) (_W 17395999))) (_J 23 (_J 23 (_W 4349024) (_W 0x61c70e44689524b18465050fa44825245f26254d18070)) (_W 0x61c70e44689524b18465050fa4a825245f26424918230))))) (_C 3 0 (_J 23 (_J 23 (_W 4349024) (_W 0x11a10e38722344a925f584068fa44825245f26254d180b0)) (_W 0x11a10e38722344a925f584068fa4a825245f26424918270)) (_C 17 5 (_W 0x1e80231214628b0a9213430af263226acb6580d0) (_J 31 (_J 31 (_W 4414560) (_C 16 (-2) (_C 7 2 (_C 8 2 (_W 0x3d490110e38726542b84058911f525245f26234d180b0) (_C 13 3 (_W 0x2641ad2449c457484d0c6b0a11c59d48568bb1) (_W 0x52835890771c0136a15c48093611cd4e534876dbc1c6f0))) (_W 0x2048085d06a6642b814522d251fc09911eb7c1c3d0)) (_W 0x2044085d06a6642f813522d251fc09911eb7c1c3d0))) (_W 4433834303))))) (_J 34 (_J 34 (_W 17232039) (_J 34 (_W 142300372005) (_J 34 (_J 34 (_W 138214) (_C 2 3 (_W 0x620e9845f09890a12482f8028b0089f068) (_C 1 (-5) (_C 8 0 (_C 5 1 (_W 0x1671c644d588324141fc5c515130ca0a4143794b11501c150) (_W 0x1c87e10115c24a428451dc21fc49f088)) (_C 19 16 (_W 0x2bc0082f8e63c7614ce83f0a614a2420b88113a47437813a11c4b0) (_C 5 1 (_J 35 (_J 35 (_J 35 (_W 131351) (_W 138725)) (_J 35 (_J 35 (_W 0x4eae41d28b4b1a13c0888d2ca4e0951510fc383fba39439) (_W 140000)) (_J 35 (_W 0x11a89c16909092941202908ce913e88010) (_W 0xfb8e0a88d6624963081641420e03492923785c8a31)))) (_W 0x14f1c74471ac1690901812105011bd227d10e8)) (_W 0x8d10e4848ae9292941202908ce913e88010)))) (_W 0x2340082d348089e94d2941412a624022db668070)))) (_J 34 (_J 34 (_J 33 (_J 33 (_W 17199271) (_J 33 (_W 142333918245) (_J 33 (_J 33 (_W 137958) (_C 4 2 (_W 0x4684d348be9210909412029088e96913e88010) (_C 16 (-1) (_C 13 8 (_C 12 0 (_W 0x1e822355020a2b84c4140512227872060fd488d1) (_W 0x6293020a2b85140508a2f8821fc49f1)) (_C 15 8 (_W 0xb90c9571e244457491a29412500c4684f3215c68d91) (_J 23 (_J 23 (_W 4349024) (_C 5 1 (_W 0x34e38260541fb566b02550049a525a7c8af861c470) (_W 0x468474848ae921090941202908ce913e88010))) (_W 17100991)))) (_W 0x148cc4888ce10909412029089e14913e88010)))) (_J 33 (_J 31 (_J 31 (_W 4414560) (_C 3 0 (_W 4442710287) (_C 1 (-5) (_W 0x1fa1357e91107f34a484d0b31c9d14e5244891107eed52c980b0b038) (_W 0x1fa074047cb1dc88452103a0d4428d52152284457a3d41222c5b0)))) (_W 17428751)) (_J 53 (_J 33 (_W 0x251981c30a020141104670c0c51f1) (_W 139488)) (_W 17395991)))))) (_C 18 0 (_C 1 (-5) (_W 0x4e85553a51796344c80d3c9e8091231510fc384fca1c4b0) (_W 0x7e835011f2d9d0ae44225081d30a3548548a1115e8f50488b09c38)) (_W 0x6232c2022b850588a3b86161f0c8))) (_W 17494119)) (_J 34 (_C 1 (-5) (_W 0x2750681d2887e346388d2c9083671510fc3a0925a39439) (_W 0x13a0be3bc8af10126c7292aa5363221201a1121a2c039)) (_W 139744)))))) (_C 2 3 (_W 0x5a8478ec285f0a215225a3a4685f1a014888a14951c2d0) (_W 0x48a0502215c288548908e905f0053e86c951c4b0))))) (_J 34 (_J 34 (_W 17232039) (_J 34 (_W 0x290741222a227bb14a0a3a3d3125423ba00ffe8d71) (_J 34 (_J 34 (_W 138214) (_W 0x42420a33948508b411c21fc49f088)) (_J 34 (_J 34 (_J 33 (_J 33 (_W 17199271) (_J 33 (_W 0x1494888ce14088250494148531211d227d11) (_J 33 (_J 33 (_W 137958) (_W 0x1494888ce109094120290b088e913e88010)) (_J 33 (_W 0x52a383921282405216111d313288010) (_J 51 (_W 0x290951c10fd282405216111d313288010) (_W 17330455)))))) (_W 0x29291119c212c2405216111d313288090)) (_W 17494119)) (_J 34 (_W 0x2340e80d03a5113e388d2c9083671510fc3a0925a39439) (_W 139744)))))) (_W 0x6687d09a1f48884f9a8744484711a24488b0d0768850980b14c38))) (_J 34 (_J 34 (_W 17232039) (_J 34 (_W 0x250fc23087e07e06b) (_J 34 (_J 34 (_W 138214) (_C 16 (-2) (_W 0x723e80101613c892f1024d814d38914220140983f89731c230) (_C 15 3 (_W 0xa31fa0911625528e8a5061738a2450881700e0fce8bf1) (_J 31 (_J 31 (_W 4414560) (_W 0x5272020a2785348404823843024a279d0a8)) (_W 0x949d0488b0d4a0a290521857931913513e58050))))) (_J 34 (_J 34 (_J 33 (_J 33 (_W 17199271) (_J 33 (_W 0x80b82308fe06b) (_J 33 (_J 33 (_W 137958) (_W 0xfd00202cf34090505e0049b029a71228444983f89731c230)) (_J 33 (_C 3 0 (_W 4439564559) (_C 15 4 (_C 12 0 (_C 2 1 (_W 0x48834976d135c45fe9ae) (_W 0xcd1a6091f462c4aa59704a0c2e71448a1110e674ce8bf1)) (_W 0x1462043e88b3cd02614009360534e2450889345e512e639)) (_J 31 (_J 31 (_W 4414560) (_W 0xa40464944f0c08090470860496361d0a8)) (_W 17395983)))) (_J 50 (_J 33 (_W 0x23c3e88b3ca6a0268c009360534e2450889345e512e639) (_W 139488)) (_W 17297687)))))) (_C 16 (-2) (_W 0xe47d00202c279120a004db029a712284449a2f289731c370) (_C 2 1 (_W 0xa48e55c70911645529182586233ba2650c88b26e3bc968bb1) (_W 0x3c402268641762a0a624eacb02150289535e444aa070a438)))) (_W 17494119)) (_J 34 (_C 13 1 (_W 0x4888414570b0a2458707f100d0a7a1d88d1) (_C 16 (-1) (_W 0x1a826114122227832b2294183490680c0a3c529591) (_C 15 2 (_W 0x2533c23087e07e06b) (_J 33 (_J 33 (_W 17199271) (_J 33 (_W 17395983) (_J 33 (_J 33 (_W 137958) (_W 0xa56404144f0ae8680a0470860497051d1)) (_J 33 (_W 0x3f4459e5350124603c009360534e2450889345e512e639) (_J 53 (_W 0x23cfe88b3ca6a0248c409360534e2450889345e512e639) (_C 5 0 (_W 0x3f41a018042484050ce8c4286d25ca449231) (_W 0x79c79f400a648930248c40936055228440281345e512e639))))))) (_W 0x53804bd08822c5404be80538b2e0280447a2511a52039))))) (_W 139744)))))) (_C 15 3 (_C 16 1 (_C 13 2 (_W 0x2444034122227a52606759514c48e816804968bb1) (_J 31 (_J 31 (_W 0x2525db023087e07e4) (_W 0x499450488bad4a4a4a2183490680c0a3d2c8290)) (_W 0x42109a0be618490c6))) (_W 0x408fd00202cc8847028d814d389142201409a2f289731c370)) (_J 31 (_J 31 (_W 4414560) (_W 0xa46404144f0a0a090470860496361d0e8)) (_W 0x5a06824444f4a4a08504692989318052680f0))))))
private theorem cutAE3x78x3 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutAE3x78x3F):False:=
 _goL 32 7 ctx cutAE3x78x3F cutAE3x78x3U 48 h (by decide +kernel)
theorem rateAE3x78 {M tw:ℤ}
 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (tl:-2<=tw)
 (tc:-((e-u)%4)<=tw)
 (tn:u=0->0<n->4*((e+n)/4)-e<=tw)
 (va:v=1->a=1)
 (mm:Mid72 i k r e w g a M) :
 0<=42*i-27*b-14*v+4*k+6*r-6*e-5*w-2*g+(a-a%2)+3*(g-g%8)+2*M+3*(if 0<g then e else 0)+2*tw:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·simp only[g0,lt_self_iff_false,if_false] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-4)*(g/4)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(4)*(g/4)):=by clear * - gd;omega
  have c16:(0<=z+(-4)*(z/4)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(4)*(z/4)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g):=by clear * - g0;omega
  have c21:(0<=(-1)*g):=by clear * - g0;omega
  have c22:(0<=(-1)*w+r+i):=by clear * - wi;omega
  have c23:((0<=w)\/(0<=w+k)):=by clear * - zero;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=r+-2)/\((0<=(-1)*w)/\((0<=w)\/(0<=-1+w+k))))):=by clear * - z3;omega
  have c25:(0<=-1+(-42)*i+(27)*b+(14)*v+(-4)*k+(-6)*r+(6)*e+(5)*w+(2)*g+(-2)*(a/2)+(-24)*(g/8)+(-2)*M+(-2)*tw):=by clear * - bad g0;omega
  have c26:(((0<=-1+g)\/(0<=-1+(-1)*g))\/(((0<=-2+r)\/(0<=(-1)*r))\/((0<=-2+w)\/(0<=(-1)*w)))):=by clear * - msm;by_contra! hh;have h0:=msm (by omega) (by omega) (by omega);omega
  have c27:(0<=M+i):=by clear * - mr;omega
  have c28:((((0<=-1+k)\/(0<=-1+(-1)*k))\/(((0<=-2+r)\/(0<=(-1)*r))\/(((0<=-1+g)\/(0<=-1+(-1)*g))\/(((0<=-1+w)\/(0<=-1+(-1)*w))\/((0<=-1+i)\/(0<=-1+(-1)*i))))))\/(0<=M+-2)):=by clear * - mz;by_contra! hh;have h0:=mz (by omega) (by omega) (by omega) (by omega) (by omega);omega
  have c29:(0<=tw+2):=by clear * - tl;omega
  have c30:(0<=e+(-1)*u+(-4)*((e-u)/4)+tw):=by clear * - tc;omega
  have c31:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c32:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c33:(0<=g+(-8)*(g/8)):=by clear * - ;omega
  have c34:(0<=(-1)*g+(8)*(g/8)+7):=by clear * - ;omega
  have c35:(0<=e+(-1)*u+(-4)*((e-u)/4)):=by clear * - ;omega
  have c36:(0<=(-1)*e+u+(4)*((e-u)/4)+3):=by clear * - ;omega
  have c37:(0<=e+n+(-4)*((e+n)/4)):=by clear * - ;omega
  have c38:(0<=(-1)*e+(-1)*n+(4)*((e+n)/4)+3):=by clear * - ;omega
  have c39:(0<=(-1)*g+(8)*(g/8)+4):=by clear * - gd;omega
  exact cutAE3x78x0 [((e+n)/4),((e-u)/4),((r-e)/2),(a/2),(g/4),(g/8),(z/4),M,a,b,e,g,i,k,n,r,tw,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-4)*(g/4)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(4)*(g/4)):=by clear * - gd;omega
  have c16:(0<=z+(-4)*(z/4)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(4)*(z/4)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=(-1)*g+r):=by clear * - far;omega
  have c25:((0<=(-2)*g+w+r)\/(0<=(-2)*g+i+r)):=by clear * - far;omega
  have c26:((0<=(-5)*g+(4)*r)\/(0<=(-2)*g+w+r)):=by clear * - far;omega
  have c27:((0<=(-1)*w+r+i)\/((0<=w+(-2)*g+(-1)*a+r)/\(0<=(-1)*w+(2)*g+a+(-1)*r))):=by clear * - far;omega
  have c28:(0<=(-1)*w+(2)*r+i):=by clear * - far;omega
  have c29:(0<=-1+(-42)*i+(27)*b+(14)*v+(-4)*k+(-6)*r+(3)*e+(5)*w+(2)*g+(-2)*(a/2)+(-24)*(g/8)+(-2)*M+(-2)*tw):=by clear * - bad;omega
  have c30:((0<=(-1)*w+r+i)\/((0<=(-2)*w+(-1)*e+r+(2)*g+(2)*i)\/(0<=(-10)*w+(-4)*e+(8)*r+(8)*g+(10)*i+4))):=by clear * - ml;omega
  have c31:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - va;omega
  have c32:(0<=M+i):=by clear * - mr;omega
  have c33:(((0<=(-1)*g)\/((0<=2+(-1)*r)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=-2+a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))/\((0<=-2+a)\/(0<=(-1)*a)))))))\/(0<=M+-2)):=by clear * - mo;by_contra! hh;have h0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega
  have c34:(((0<=(-1)*g)\/((0<=2+(-1)*r)\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-1+a)\/(0<=-1+(-1)*a))\/((0<=-1+i)\/(0<=-1+(-1)*i))))))\/(0<=M+-3)):=by clear * - mt;by_contra! hh;have h0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega
  have c35:((((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-3+a)\/(0<=1+(-1)*a))))\/(0<=M+-2)):=by clear * - me;by_contra! hh;have h0:=me (by omega) (by omega) (by omega);omega
  have c36:(0<=tw+2):=by clear * - tl;omega
  have c37:(0<=e+(-1)*u+(-4)*((e-u)/4)+tw):=by clear * - tc;omega
  have c38:((((0<=-1+u)\/(0<=-1+(-1)*u))\/(0<=(-1)*n))\/(0<=(-4)*((e+n)/4)+e+tw)):=by clear * - tn;by_contra! hh;have h0:=tn (by omega) (by omega);omega
  have c39:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c40:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c41:(0<=g+(-8)*(g/8)):=by clear * - ;omega
  have c42:(0<=(-1)*g+(8)*(g/8)+7):=by clear * - ;omega
  have c43:(0<=e+(-1)*u+(-4)*((e-u)/4)):=by clear * - ;omega
  have c44:(0<=(-1)*e+u+(4)*((e-u)/4)+3):=by clear * - ;omega
  have c45:(0<=e+n+(-4)*((e+n)/4)):=by clear * - ;omega
  have c46:(0<=(-1)*e+(-1)*n+(4)*((e+n)/4)+3):=by clear * - ;omega
  have c47:(0<=(-1)*g+(8)*(g/8)+4):=by clear * - gd;omega
  exact cutAE3x78x1 [((e+n)/4),((e-u)/4),((r-e)/2),(a/2),(g/4),(g/8),(z/4),M,a,b,e,g,i,k,n,r,tw,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-4)*(g/4)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(4)*(g/4)):=by clear * - gd;omega
  have c16:(0<=z+(-4)*(z/4)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(4)*(z/4)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=k+(-1)*r+w):=by clear * - near;omega
  have c25:(0<=(-1)*k+r+(-1)*w):=by clear * - near;omega
  have c26:(0<=(-1)*g+D+r+i):=by clear * - near;omega
  have c27:(((0<=-2+v)\/(0<=(-1)*v))\/(0<=r+-2)):=by clear * - near;omega
  have c28:(0<=u):=by clear * - near;omega
  have c29:(0<=(-1)*u):=by clear * - near;omega
  have c30:(0<=-1+n):=by clear * - near;omega
  have c31:((0<=(-1)*a+(-2)*g+w+r+n)\/(0<=(-2)*g+r+i+(2)*n)):=by clear * - near;omega
  have c32:(0<=-1+(-42)*i+(27)*b+(14)*v+(-4)*k+(-6)*r+(3)*e+(5)*w+(2)*g+(-2)*(a/2)+(-24)*(g/8)+(-2)*M+(-2)*tw):=by clear * - bad;omega
  have c33:((0<=(-1)*w+r+i)\/((0<=(-2)*w+(-1)*e+r+(2)*g+(2)*i)\/(0<=(-10)*w+(-4)*e+(8)*r+(8)*g+(10)*i+4))):=by clear * - ml;omega
  have c34:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - va;omega
  have c35:(0<=M+i):=by clear * - mr;omega
  have c36:(((0<=(-1)*g)\/((0<=2+(-1)*r)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=-2+a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))/\((0<=-2+a)\/(0<=(-1)*a)))))))\/(0<=M+-2)):=by clear * - mo;by_contra! hh;have h0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega
  have c37:(((0<=(-1)*g)\/((0<=2+(-1)*r)\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-1+a)\/(0<=-1+(-1)*a))\/((0<=-1+i)\/(0<=-1+(-1)*i))))))\/(0<=M+-3)):=by clear * - mt;by_contra! hh;have h0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega
  have c38:((((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-3+a)\/(0<=1+(-1)*a))))\/(0<=M+-2)):=by clear * - me;by_contra! hh;have h0:=me (by omega) (by omega) (by omega);omega
  have c39:(0<=tw+2):=by clear * - tl;omega
  have c40:(0<=e+(-1)*u+(-4)*((e-u)/4)+tw):=by clear * - tc;omega
  have c41:((((0<=-1+u)\/(0<=-1+(-1)*u))\/(0<=(-1)*n))\/(0<=(-4)*((e+n)/4)+e+tw)):=by clear * - tn;by_contra! hh;have h0:=tn (by omega) (by omega);omega
  have c42:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c43:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c44:(0<=g+(-8)*(g/8)):=by clear * - ;omega
  have c45:(0<=(-1)*g+(8)*(g/8)+7):=by clear * - ;omega
  have c46:(0<=e+(-1)*u+(-4)*((e-u)/4)):=by clear * - ;omega
  have c47:(0<=(-1)*e+u+(4)*((e-u)/4)+3):=by clear * - ;omega
  have c48:(0<=e+n+(-4)*((e+n)/4)):=by clear * - ;omega
  have c49:(0<=(-1)*e+(-1)*n+(4)*((e+n)/4)+3):=by clear * - ;omega
  have c50:(0<=(-1)*g+(8)*(g/8)+4):=by clear * - gd;omega
  exact cutAE3x78x2 [((e+n)/4),((e-u)/4),((r-e)/2),(a/2),(g/4),(g/8),(z/4),D,M,a,b,e,g,i,k,n,r,tw,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50⟩
 ·simp only [if_pos (show 0<g by omega)] at bad
  have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-4)*(g/4)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(4)*(g/4)):=by clear * - gd;omega
  have c16:(0<=z+(-4)*(z/4)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(4)*(z/4)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=g+-4):=by clear * - ge;omega
  have c21:(0<=z):=by clear * - zz;omega
  have c22:(0<=(-1)*z):=by clear * - zz;omega
  have c23:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c24:(0<=w+(-2)*g+(-1)*a+r):=by clear * - high;omega
  have c25:(0<=(-1)*w+(2)*g+a+(-1)*r):=by clear * - high;omega
  have c26:(0<=(-1)*w+(2)*r+i+(-4)*v):=by clear * - high;omega
  have c27:(0<=(-5)*w+(4)*g+(4)*r+(-2)*e+(5)*i+2):=by clear * - high;omega
  have c28:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - high;omega
  have c29:(0<=-1+(-42)*i+(27)*b+(14)*v+(-4)*k+(-6)*r+(3)*e+(5)*w+(2)*g+(-2)*(a/2)+(-24)*(g/8)+(-2)*M+(-2)*tw):=by clear * - bad;omega
  have c30:((0<=(-1)*w+r+i)\/((0<=(-2)*w+(-1)*e+r+(2)*g+(2)*i)\/(0<=(-10)*w+(-4)*e+(8)*r+(8)*g+(10)*i+4))):=by clear * - ml;omega
  have c31:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - va;omega
  have c32:(0<=M+i):=by clear * - mr;omega
  have c33:(((0<=(-1)*g)\/((0<=2+(-1)*r)\/(((0<=-2+e)\/(0<=(-1)*e))\/((0<=-2+a)\/(((0<=-1+i)\/(0<=-1+(-1)*i))/\((0<=-2+a)\/(0<=(-1)*a)))))))\/(0<=M+-2)):=by clear * - mo;by_contra! hh;have h0:=mo (by omega) (by omega) (by omega) (by omega) (by omega);omega
  have c34:(((0<=(-1)*g)\/((0<=2+(-1)*r)\/(((0<=-2+e)\/(0<=(-1)*e))\/(((0<=-1+a)\/(0<=-1+(-1)*a))\/((0<=-1+i)\/(0<=-1+(-1)*i))))))\/(0<=M+-3)):=by clear * - mt;by_contra! hh;have h0:=mt (by omega) (by omega) (by omega) (by omega) (by omega);omega
  have c35:((((0<=-1+e)\/(0<=-1+(-1)*e))\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/((0<=-3+a)\/(0<=1+(-1)*a))))\/(0<=M+-2)):=by clear * - me;by_contra! hh;have h0:=me (by omega) (by omega) (by omega);omega
  have c36:(0<=tw+2):=by clear * - tl;omega
  have c37:(0<=e+(-1)*u+(-4)*((e-u)/4)+tw):=by clear * - tc;omega
  have c38:((((0<=-1+u)\/(0<=-1+(-1)*u))\/(0<=(-1)*n))\/(0<=(-4)*((e+n)/4)+e+tw)):=by clear * - tn;by_contra! hh;have h0:=tn (by omega) (by omega);omega
  have c39:(0<=a+(-2)*(a/2)):=by clear * - ;omega
  have c40:(0<=(-1)*a+(2)*(a/2)+1):=by clear * - ;omega
  have c41:(0<=g+(-8)*(g/8)):=by clear * - ;omega
  have c42:(0<=(-1)*g+(8)*(g/8)+7):=by clear * - ;omega
  have c43:(0<=e+(-1)*u+(-4)*((e-u)/4)):=by clear * - ;omega
  have c44:(0<=(-1)*e+u+(4)*((e-u)/4)+3):=by clear * - ;omega
  have c45:(0<=e+n+(-4)*((e+n)/4)):=by clear * - ;omega
  have c46:(0<=(-1)*e+(-1)*n+(4)*((e+n)/4)+3):=by clear * - ;omega
  have c47:(0<=(-1)*g+(8)*(g/8)+4):=by clear * - gd;omega
  exact cutAE3x78x3 [((e+n)/4),((e-u)/4),((r-e)/2),(a/2),(g/4),(g/8),(z/4),M,a,b,e,g,i,k,n,r,tw,u,v,w,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47⟩
end
theorem payF2x93 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a) (sp:2*w<=r+2*i\/w+e<=r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1->a=1):
 0<=(1188)*i+(-363)*b+(-897)*v+(334)*k+(264)*r+(-434)*e+(-346)*w+(-82)*g+(82)*D+(217)*(g-g%8)+(402)*(if 0<g then e else 0)+(126)*y+(88)*(a-a%2):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .have mt:=mth g0
  have mz:¬(r=1/\w=1):=fun p=>msm g0 p.1 p.2
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=(-1)*i + (-1)*v + (1):=by clear * - iv;omega
  have f6:0<=(-1)*e + (1):=by clear * - eu;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=i + k:=by clear * - ki;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f22:0<=D + (1):=by clear * - lo;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f28:(0<=k + (2)*w + (-2)*g + (-1)*a\/0<=(2)*k + (-1)*r + (2)*w):=by clear * - sh;omega
  have f30:(0<=(2)*i + r + (-2)*w\/0<=i + r + (-1)*e + (-1)*w + g):=by clear * - sp;omega
  have f31:0<=g:=by clear * - g0;omega
  have f32:0<=(-1)*g:=by clear * - g0;omega
  have f33:0<=i + r + (-1)*w:=by clear * - wi;omega
  have f35:(0<=(-1)*v\/0<=r + (-2)):=by clear * - z3 vn ii iv;omega
  have f36:(0<=(-1)*v\/0<=(-1)*w):=by clear * - z3 vn ii iv;omega
  have f38:(0<=k + (-1)*r + w + D\/0<=(-1)*k + r + (-1)*w + D):=by clear * - zl;omega
  have f39:(0<=(-1)*r\/(0<=r + (-2)\/(0<=(-1)*w\/0<=w + (-2)))):=by clear * - mz;omega
  have f44:0<=i + y:=by clear * - mi0;omega
  have f49:(0<=(-1)*k + (-1)\/(0<=k + (-1)\/(0<=(-1)*r\/(0<=r + (-2)\/(0<=w + (-1)\/(0<=(-1)*w + (-1)\/(0<=i + (-1)\/0<=y + (-2)))))))):=by clear * - mi4 g0 ii;omega
  have f50:0<=(-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (434)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1):=by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f51:(0<=(-1)*(g/8) + (-1)\/0<=(g/8)):=by clear * - ii;omega
  have f52:(0<=(-1)*((r-e)/2) + (-1)\/0<=((r-e)/2)):=by clear * - ii;omega
  have f53:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  have f54:(0<=(-1)*((r-e)/2)\/0<=((r-e)/2) + (-1)):=by clear * - ii;omega
  exact FP2x930.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf y) (.leaf ((r-e)/2))) (.branch 13 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,⟨f1,f3⟩⟩,⟨⟨f4,f6⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f17,f22⟩,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f35⟩,⟨f36,f38⟩⟩⟩,⟨⟨⟨f39,f44⟩,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f2:0<=b:=by clear * - bn;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=(-1)*i + (-1)*v + (1):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=(-1)*e + (1):=by clear * - eu;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=z:=by clear * - zn;omega
  have f14:0<=g + (-4)*(g/4):=by clear * - gd;omega
  have f15:0<=(-1)*g + (4)*(g/4):=by clear * - gd;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f20:0<=k + (-1)*r + w + z + (-1)*u:=by clear * - ord;omega
  have f21:0<=(-1)*k + r + (-1)*w + (-1)*z + u:=by clear * - ord;omega
  have f22:0<=D + (1):=by clear * - lo;omega
  have f23:0<=u + D + (-2)*(u/2):=by clear * - lo;omega
  have f25:0<=(-1)*u + (2)*(u/2) + (1):=by clear * - ii;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f29:(0<=i + r + (-1)*w\/(0<=(2)*i + r + (-1)*e + (-2)*w + (2)*g\/0<=(10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))):=by clear * - ml;omega
  have f31:0<=g + (-4):=by clear * - ge;omega
  have f33:0<=(-1)*z:=by clear * - zz;omega
  have f34:0<=(-1)*v + e:=by clear * - ve iv ii en;omega
  have f35:0<=r + (-1)*g:=by clear * - far;omega
  have f36:(0<=r + w + (-2)*g\/0<=i + r + (-2)*g):=by clear * - far;omega
  have f38:(0<=i + r + (-1)*w\/0<=(-1)*r + (-1)*w + (2)*g + a):=by clear * - far;omega
  have f39:(0<=i + r + (-1)*w\/0<=r + w + (-2)*g + (-1)*a):=by clear * - far;omega
  have f40:0<=i + (2)*r + (-1)*w:=by clear * - far;omega
  have f41:(0<=(-1)*v\/0<=a + (-1)):=by clear * - vm ii iv;omega
  have f42:(0<=(-1)*v\/0<=(-1)*a + (1)):=by clear * - vm ii iv;omega
  have f43:0<=i + y:=by clear * - mi0;omega
  have f44:(0<=(-1)*g\/(0<=(-1)*r + (2)\/(0<=(-1)*e\/(0<=a + (-2)\/(0<=i + (-1)\/0<=y + (-2)))))):=by clear * - mi1 ii eu;omega
  have f46:(0<=(-1)*g\/(0<=(-1)*r + (2)\/(0<=(-1)*e\/(0<=a + (-1)\/(0<=i + (-1)\/0<=y + (-3)))))):=by clear * - mi2 eu an ii;omega
  have f47:(0<=e + (-1)\/(0<=i + (-1)\/(0<=(-1)*a + (1)\/(0<=a + (-3)\/0<=y + (-2))))):=by clear * - mi3 en ii;omega
  have f48:0<=(-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1):=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f49:(0<=(-1)*i\/0<=i + (-1)):=by clear * - ii;omega
  have f50:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  have f51:(0<=(-1)*(u/2)\/0<=(u/2) + (-1)):=by clear * - ii;omega
  have f52:(0<=(-1)*k + (2)\/0<=k + (-3)):=by clear * - ii;omega
  have f53:(0<=(-1)*w + (4)\/0<=w + (-5)):=by clear * - ii;omega
  have f54:(0<=(-1)*(u/2) + (1)\/0<=(u/2) + (-2)):=by clear * - ii;omega
  have f55:(0<=(-1)*((r-e)/2) + (2)\/0<=((r-e)/2) + (-3)):=by clear * - ii;omega
  have f56:(0<=(-1)*(g/4) + (1)\/0<=(g/4) + (-2)):=by clear * - ii;omega
  have f57:(0<=(-1)*w + (5)\/0<=w + (-6)):=by clear * - ii;omega
  have f58:(0<=(-1)*(a/2)\/0<=(a/2) + (-1)):=by clear * - ii;omega
  have f59:(0<=(-1)*k + (3)\/0<=k + (-4)):=by clear * - ii;omega
  have f60:(0<=(-1)*w + (7)\/0<=w + (-8)):=by clear * - ii;omega
  have f62:(0<=(-1)*((r-e)/2) + (1)\/0<=((r-e)/2) + (-2)):=by clear * - ii;omega
  have f63:(0<=(-1)*e\/0<=e + (-1)):=by clear * - ii;omega
  have f64:(0<=(-1)*v\/0<=v + (-1)):=by clear * - ii;omega
  exact FP2x931.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f17,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f25,⟨f27,f29⟩⟩,⟨⟨f31,f33⟩,⟨f34,f35⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩⟩,⟨⟨⟨f51,⟨f52,f53⟩⟩,⟨f54,⟨f55,f56⟩⟩⟩,⟨⟨f57,⟨f58,f59⟩⟩,⟨⟨f60,f62⟩,⟨f63,f64⟩⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f6:0<=(-1)*e + (1):=by clear * - eu;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f9:0<=r:=by clear * - rn;omega
  have f10:0<=i + k:=by clear * - ki;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f31:0<=g + (-4):=by clear * - ge;omega
  have f35:0<=(-1)*k + r + (-1)*w:=by clear * - near;omega
  have f37:0<=i + r + (-1)*g + D:=by clear * - near;omega
  have f45:0<=i + y:=by clear * - mi0;omega
  have f50:0<=(-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1):=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f51:(0<=(-1)*((r-e)/2) + (-1)\/0<=((r-e)/2)):=by clear * - ii;omega
  have f52:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  exact FP2x932.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf y) (.leaf ((r-e)/2))) (.branch 13 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f6,f7⟩⟩,⟨⟨f8,f9⟩,⟨f10,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f17,f27⟩,⟨f31,f35⟩⟩,⟨⟨f37,f45⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩
 .have gpos:0<g:=by omega
  have f0:0<=i:=by clear * - ii;omega
  have f1:0<=i + (-1)*b:=by clear * - bi;omega
  have f2:0<=b:=by clear * - bn;omega
  have f3:0<=v:=by clear * - vn;omega
  have f4:0<=(-1)*i + (-1)*v + (1):=by clear * - iv;omega
  have f5:0<=e:=by clear * - en;omega
  have f6:0<=(-1)*e + (1):=by clear * - eu;omega
  have f7:0<=(-1)*r + e + (2)*((r-e)/2):=by clear * - er;omega
  have f8:0<=r + (-1)*e + (-2)*((r-e)/2):=by clear * - er;omega
  have f11:0<=(3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w:=by clear * - so;omega
  have f12:0<=a:=by clear * - an;omega
  have f13:0<=z:=by clear * - zn;omega
  have f14:0<=g + (-4)*(g/4):=by clear * - gd;omega
  have f15:0<=(-1)*g + (4)*(g/4):=by clear * - gd;omega
  have f17:0<=(-1)*g + (8)*(g/8) + (4):=by clear * - gd;omega
  have f20:0<=k + (-1)*r + w + z + (-1)*u:=by clear * - ord;omega
  have f21:0<=(-1)*k + r + (-1)*w + (-1)*z + u:=by clear * - ord;omega
  have f22:0<=D + (1):=by clear * - lo;omega
  have f23:0<=u + D + (-2)*(u/2):=by clear * - lo;omega
  have f25:0<=(-1)*u + (2)*(u/2) + (1):=by clear * - ii;omega
  have f26:0<=a + (-2)*(a/2):=by clear * - an;omega
  have f27:0<=(-1)*a + (2)*(a/2) + (1):=by clear * - an;omega
  have f31:0<=g + (-4):=by clear * - ge;omega
  have f33:0<=(-1)*z:=by clear * - zz;omega
  have f34:0<=(-1)*v + e:=by clear * - ve iv ii en;omega
  have f35:0<=r + w + (-2)*g + (-1)*a:=by clear * - high;omega
  have f36:0<=(-1)*r + (-1)*w + (2)*g + a:=by clear * - high;omega
  have f37:0<=i + (-4)*v + (2)*r + (-1)*w:=by clear * - high;omega
  have f38:0<=(5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2):=by clear * - high;omega
  have f39:(0<=(-1)*v\/0<=a + (-1)):=by clear * - high ii iv;omega
  have f40:(0<=(-1)*v\/0<=(-1)*a + (1)):=by clear * - high ii iv;omega
  have f43:0<=i + y:=by clear * - mi0;omega
  have f44:(0<=(-1)*g\/(0<=(-1)*r + (2)\/(0<=(-1)*e\/(0<=a + (-2)\/(0<=i + (-1)\/0<=y + (-2)))))):=by clear * - mi1 ii eu;omega
  have f45:(0<=(-1)*g\/(0<=(-1)*r + (2)\/(0<=(-1)*e\/(0<=a + (-2)\/(0<=(-1)*a\/0<=y + (-2)))))):=by clear * - mi1 eu;omega
  have f46:(0<=(-1)*g\/(0<=(-1)*r + (2)\/(0<=(-1)*e\/(0<=a + (-1)\/(0<=i + (-1)\/0<=y + (-3)))))):=by clear * - mi2 eu an ii;omega
  have f47:(0<=e + (-1)\/(0<=i + (-1)\/(0<=(-1)*a + (1)\/(0<=a + (-3)\/0<=y + (-2))))):=by clear * - mi3 en ii;omega
  have f48:0<=(-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1):=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f49:(0<=(-1)*((r-e)/2) + (2)\/0<=((r-e)/2) + (-3)):=by clear * - ii;omega
  have f50:(0<=(-1)*i\/0<=i + (-1)):=by clear * - ii;omega
  have f51:(0<=(-1)*(a/2) + (-1)\/0<=(a/2)):=by clear * - ii;omega
  have f52:(0<=(-1)*((r-e)/2) + (1)\/0<=((r-e)/2) + (-2)):=by clear * - ii;omega
  have f53:(0<=(-1)*(u/2)\/0<=(u/2) + (-1)):=by clear * - ii;omega
  have f54:(0<=(-1)*k + (2)\/0<=k + (-3)):=by clear * - ii;omega
  have f55:(0<=(-1)*w + (4)\/0<=w + (-5)):=by clear * - ii;omega
  have f56:(0<=(-1)*(g/4) + (1)\/0<=(g/4) + (-2)):=by clear * - ii;omega
  have f57:(0<=(-1)*(u/2) + (1)\/0<=(u/2) + (-2)):=by clear * - ii;omega
  have f58:(0<=(-1)*w + (5)\/0<=w + (-6)):=by clear * - ii;omega
  have f59:(0<=(-1)*(a/2)\/0<=(a/2) + (-1)):=by clear * - ii;omega
  have f60:(0<=(-1)*k + (3)\/0<=k + (-4)):=by clear * - ii;omega
  have f61:(0<=(-1)*w + (7)\/0<=w + (-8)):=by clear * - ii;omega
  have f62:(0<=(-1)*e\/0<=e + (-1)):=by clear * - ii;omega
  have f63:(0<=(-1)*b\/0<=b + (-1)):=by clear * - ii;omega
  have f64:(0<=(-1)*((r-e)/2)\/0<=((r-e)/2) + (-1)):=by clear * - ii;omega
  have f65:(0<=(-1)*k + (1)\/0<=k + (-2)):=by clear * - ii;omega
  have f66:(0<=(-1)*(g/8)\/0<=(g/8) + (-1)):=by clear * - ii;omega
  have f67:(0<=(-1)*(g/4) + (2)\/0<=(g/4) + (-3)):=by clear * - ii;omega
  have f68:(0<=(-1)*((r-e)/2) + (4)\/0<=((r-e)/2) + (-5)):=by clear * - ii;omega
  have f69:(0<=(-1)*(u/2) + (7)\/0<=(u/2) + (-8)):=by clear * - ii;omega
  exact FP2x933.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨f17,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f25,f26⟩⟩⟩,⟨⟨⟨f27,f31⟩,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩⟩,⟨⟨⟨⟨f39,⟨f40,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩,⟨⟨⟨f55,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f60,f61⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,f69⟩⟩⟩⟩⟩⟩
theorem R75x77 (ft:Frame 2 0 i b v k r e w g a z u n D) (mid:Middle69 i v k r e w g a):
 0<=(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(a-a%2)+(72998217)*D+(16003566)*(g-g%8)+(45016047)*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .have mt:=mth g0
  have mz:¬(r=1/\w=1):=fun p=>msm g0 p.1 p.2
  have U:0<=i:=by clear * - ii;omega
  have A:0<=b:=by clear * - bn;omega
  have y:i+v<=1:=by clear * - iv;omega
  have W:0<=e:=by clear * - en;omega
  have Uf:e<=1:=by clear * - eu;omega
  have Un:0<=r:=by clear * - rn;omega
  have Uo:0<=k+i:=by clear * - ki;omega
  have B:4*v-3*i+b<=2*k-w:=by clear * - so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear * - er;omega
  have P:0<=a:=by clear * - an;omega
  have V:1*(u-z)<=k-r+w/\k-r+w<=1*(u-z):=by clear * - ord zd;omega
  have d:-1<=D:=by clear * - lo;omega
  have Ua:2*((u-z)/2)-(u-z)<=D:=by clear * - lo zd;omega
  have t:2*((u-z)/2)<=(u-z)/\(u-z)<=2*((u-z)/2)+1:=by clear * - ii zd;omega
  have Ug:a+2*g-2*w<=k\/r-2*w<=2*k:=by clear * - sh;omega
  have f:0<=g/\g<=0:=by clear * - g0;omega
  have m:w<=r+i:=by clear * - wi;omega
  have S:v<=0\/2<=r/\w<=0:=by clear * - z3 vn ii iv;omega
  have L:r-k-w<=1*D\/k-r+w<=1*D:=by clear * - zl;omega
  have q:r<=0\/2<=r\/w<=0\/2<=w:=by clear * - mz;omega
  have s:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear * - gd;omega
  have H:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear * - an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*0<=0:=by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact _goL 36 6 [b,e,w,r,i,k,a,g,u,z,D,v,(g/8),(a/2),((r-e)/2),(0:ℤ),(0:ℤ),((u-z)/2)] [(_p _v0),_q0,_q1,_q2,(_le (_m 2 _v13) _v6),_q3,(_al (_le (_s (_s _v3 _v5) _v2) (_m 1 _v10)) (_le (_a (_s _v5 _v3) _v2) (_m 1 _v10))),(_p _v6),(_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 _v4)) (_m 30548997 _v0)) (_m (-149454771) _v11)) (_m 72998221 _v5)) (_m 54000008 _v3)) (_m 18998218 _v1)) (_m (-16003566) _v2)) (_m (-72998215) _v7)) (_m 13008915 (_m 2 _v13))) (_m 72998217 _v10)) (_m 16003566 (_m 8 _v12))) (_m 45016047 (_n 0))) (_n 0)),(_al (_le _v11 (_n 0)) (_bo (_le (_n 2) _v3) (_le _v2 (_n 0)))),(_p _v4),(_le (_s (_m 2 _v17) (_s _v8 _v9)) _v10),(_le _v1 (_n 1)),_q5,(_p _v3),(_p (_a _v5 _v4)),(_le (_m 1 (_s _v8 _v9)) (_a (_s _v5 _v3) _v2)),(_le (_a (_s _v5 _v3) _v2) (_m 1 (_s _v8 _v9))),(_p _v1),(_le (_n (-1)) _v10),(_p _v7),(_le _v7 (_n 0)),(_le _v2 (_a _v3 _v4)),(_al (_le _v3 (_n 0)) (_al (_le (_n 2) _v3) (_al (_le _v2 (_n 0)) (_le (_n 2) _v2)))),(_le (_m 8 _v12) _v7),_q4,(_le (_m 2 _v17) (_s _v8 _v9)),(_le (_s _v8 _v9) (_a (_m 2 _v17) (_n 1))),(_le (_a _v4 _v11) (_n 1))] (_J 13 (_J 6 (_C 12 (-1) (_W 0x39640a7) (_C 13 (-1) (_W 0x212dc25) (_C 11 0 (_W 0xc743fd93606340095b0f431edede54e0f3e6c22cee9f3684878f25b64878f22d84a459dd496c81211677521ba3a44808d8) (_J 9 (_Z 31 9) (_W _hK))))) (_C 12 (-1) (_W 0x39640a7) (_C 17 (-1) (_C 14 0 (_C 13 (-1) (_W 0x2131c25) (_W 0xe340097b604878f27df11e383d0c7b7f7cfd6a2f704d6d7d1b7ca8e86c8b3f96a13eb13ef4b1b3902cfe5a84f822ceea477dc878f27b604743fd95f040c43f1af8)) (_W 0x2405f7e9ef92627cd2f7c2f5662f37843797e01f22b82a4d8f815c152997e138bcb836864ea95cdf2d0ca3f39ed93e0805e6c880befd3be669fb21db025854140f8)) (_C 14 0 (_J 23 (_C 17 0 (_C 13 (-1) (_W 0x2133c25) (_W 0x38d0025eda90f1e076c1e863dbfbe2389028feb6643c793db290f1e06d86f519c06c88fbcf0d3e521e3c0db021ae98a8f9c811f79e1a7c0f23ada1bf04743fd95f040c43f1af8)) (_W _hL)) (_J 23 (_W 0x1087e0ae09e2) (_J 23 (_C 13 (-1) (_W 0x2131c25) (_W 0x38d0025ed990f1e076c1e863dbfbe2389028feb6643c793db290f1e06d86f519c06c88fbcf0d3e521e3c0db021ae98a8f9c811f79e1a7c0f23ada1bf04743fd95f040c43f1af8)) (_W 0xda972c4b64989f34bdf0a2f6fccdc1ad90a6c7c8ae0a9313ea390be4a0d0bf9a0f820179b02b82a4d8f83e0805e6d2d4b962362772c695b025eecb7cf8)))) (_W (_x2 _hL 498 0x230659822e918133dc11 75 0x7272869f03139435900d3688fe00b18133dc01d318ba90a400644cb227c1c763c3001ebc2fc401e4ae63001)))))) (_J 6 (_C 12 (-1) (_W 0x39640a7) (_C 13 (-1) (_W 0x212dc25) (_C 11 0 (_W 0xc743fd53606340095b0f431edede54e0f346c22ceea33684878f25b64878f36db459dd4d6c851677521b8103a4480cd8) (_J 9 (_Z 31 9) (_W _hK))))) (_C 12 (-1) (_W 0x39640a7) (_C 17 (-1) (_W (_x0 (_x0 (_x0 _hL 498 0xf99571c01) 382 0x2f99571c01) 234 0x5f32ae3804000000001)) (_C 13 (-1) (_W 0x212fc25) (_C 11 0 (_W _hM) (_J 9 (_Z 32 9) (_W (_x0 _hM 84 0x294e00e2d8f7f114b696b22dc3cb75805ea68ab451cb5f19cb572202a6c4e9085c73e855cd2b2a62a56622114f1e10080421cc77))))))))) 29 ⟨A,B,C.1,C.2,H.1,H.2,L,P,Q,S,U,Ua,Uf,Ug,Un,Uo,V.1,V.2,W,d,f.1,f.2,m,q,s.1,s.2,t.1,t.2,y⟩ (by decide +kernel)
 .have gpos:0<g:=by omega
  have U:0<=i:=by clear * - ii;omega
  have A:0<=b:=by clear * - bn;omega
  have Uq:b<=i:=by clear * - bi;omega
  have j:0<=v:=by clear * - vn;omega
  have y:i+v<=1:=by clear * - iv;omega
  have W:0<=e:=by clear * - en;omega
  have Uf:e<=1:=by clear * - eu;omega
  have Un:0<=r:=by clear * - rn;omega
  have Uo:0<=k+i:=by clear * - ki;omega
  have B:4*v-3*i+b<=2*k-w:=by clear * - so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear * - er;omega
  have P:0<=a:=by clear * - an;omega
  have Ub:0<=z:=by clear * - zn;omega
  have Ur:z<=4*(z/4)/\4*(z/4)<=z:=by clear * - zd;omega
  have V:1*u<=z+k-r+w/\z+k-r+w<=1*u:=by clear * - ord;omega
  have d:-1<=D:=by clear * - lo;omega
  have Ua:2*(u/2)-u<=D:=by clear * - lo;omega
  have t:2*(u/2)<=u/\u<=2*(u/2)+1:=by clear * - ii;omega
  have Ug:a+2*g-2*w<=k\/r-2*w<=2*k:=by clear * - sh;omega
  have f:4<=g:=by clear * - ge gd;omega
  have m:4*(g/4)<=g/\g<=4*(g/4):=by clear * - gd;omega
  have Uc:0<=z/\z<=0:=by clear * - zz;omega
  have S:v<=e:=by clear * - ve ii iv en;omega
  have E:g<=r:=by clear * - far;omega
  have L:2*g<=w+r\/2*g-i<=r:=by clear * - far;omega
  have q:w<=r+i\/w<=2*g+a-r/\2*g+a-r<=w:=by clear * - far;omega
  have s:w<=2*r+i:=by clear * - far;omega
  have H:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear * - gd;omega
  have Q:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear * - an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e<=0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goL 35 6 [b,e,w,r,i,k,a,g,u,z,D,v,(g/8),(a/2),((r-e)/2),(u/2),(g/4),(0:ℤ),(z/4)] [(_p _v0),_q0,_q1,_q2,(_le _v7 _v3),(_le (_m 8 _v12) _v7),_q4,(_al (_le (_m 2 _v7) (_a _v2 _v3)) (_le (_s (_m 2 _v7) _v4) _v3)),(_p _v6),(_le (_m 2 _v13) _v6),_q3,(_le _v11 _v1),(_p _v4),(_le (_s (_m 2 _v15) _v8) _v10),(_p _v9),(_p _v9),(_le _v9 (_n 0)),(_le _v1 (_n 1)),_q5,(_p _v3),(_p (_a _v5 _v4)),(_le _v0 _v4),(_le _v9 (_m 4 _v18)),(_le (_m 4 _v18) _v9),(_le (_m 1 _v8) (_a (_s (_a _v9 _v5) _v3) _v2)),(_le (_a (_s (_a _v9 _v5) _v3) _v2) (_m 1 _v8)),(_p _v1),(_le (_n (-1)) _v10),(_le (_n 4) _v7),(_p _v11),(_le (_m 4 _v16) _v7),(_le _v7 (_m 4 _v16)),_q6,(_al (_le _v2 (_a _v3 _v4)) (_bo (_le _v2 (_s (_a (_m 2 _v7) _v6) _v3)) (_le (_s (_a (_m 2 _v7) _v6) _v3) _v2))),(_le _v2 (_a (_m 2 _v3) _v4)),(_le (_m 2 _v15) _v8),(_le _v8 (_a (_m 2 _v15) (_n 1))),(_le (_a _v4 _v11) (_n 1))] (_J 18 (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_W 0x109de1047) (_C 15 0 (_C 1 0 (_C 4 0 (_W _hN) (_C 5 0 (_W 0x5ba21f890089e09e60808) (_W _hO))) (_W _hP)) (_J 33 (_C 16 1 (_C 14 1 (_W 0x211dc15c19c22) (_C 11 0 (_W 0x2c73375cda8b3ba916c0c68012b6090f1de5baa9c1e68d803f459dd486c3f459dd486d22ceea43611677535b055dc7f6dcf431ed5c9b2d5ac3644878ef1b0103a4480cd8) (_W (_x0 _hL 75 0x89053d833e060cb3045f051076f47b3f0aa973d518c8b3a32474da67904e58821cc706dc9745f956b91ac064391bb17711de52f01b4752a5760f42c49fa2042602e4ae63001)))) (_W 0x294111c19c19c22)) (_C 10 (-1) (_C 5 2 (_C 4 0 (_W 0x25050108be90303f10238800) (_W _hQ)) (_C 14 1 (_W 0x2121c15c19c22) (_C 16 1 (_C 11 0 (_W (_x0 _hO 153 0xdde5208059d3c764037b49b9d001d5d2530001958ff803a01b35168d6ff071ef6c6b0e76a6156fa1ef9ca7baca62a469c4b)) (_W (_x0 _hL 75 0x89053d833e0a31020adf030eae733b0f0aa973d518c8b3a32474da67904e58821cc706dc9745f956b91ac064391bb17711de52f01b4752a5760f42c49fa2042602e4ae63001))) (_W 0x29c111c19c19c22)))) (_W _hR))))) (_C 16 1 (_W 0x260cb2ed6f8202fbf4f7f3460cb2ed36c570549b1f03a81f3caf87e4e2f2e0dd134fd9147c2f5662f360f820179b2ca3f39ed94c4f9a56d080befd3be669fb21db025854140f8) (_W (_x0 _hP 154 0x239b39aa6f97fcf33d6c167a3fbd53ba3e5020abf5ca242d6aebb8cc01c93e213d4d5fc2653362b3e4d5d3e808cd3646948e01ef9c000523b61101)))) (_J 33 (_W _hS) (_C 13 0 (_C 14 1 (_W 0x2119c15c19c22) (_W _hT)) (_W (_x2 _hR 299 0x17fcf32d0edd618e371b6c8ce8f47a754b5ebe01 149 0x2000000001))))) (_W 0xb58a0b2cba3e0570549b1f1a52347ad87e4e2f2e0dd337f96c6c2f5662f360f820179b2ca3f39ed81017dfa77c2627cd2b7269fb21db025854140f8)) (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_W 0x109de1047) (_J 33 (_C 15 0 (_C 1 0 (_C 4 0 (_W _hN) (_C 15 (-1) (_W (_x0 _hN 62 0x184092c9d007)) (_C 10 (-1) (_C 5 0 (_W 0x25000e287f50303f10238800) (_W (_x2 _hO 330 0x264664c900be8fc318001958ff80079d8eb00147a5cc501 153 0xa469c4b))) (_W (_x0 _hR 218 0xd5610584049f6c8ce8f47a4a5c21e201ad481bd38af))))) (_W _hP)) (_C 14 1 (_W 0x211bc15c19c22) (_C 11 0 (_W 0x1c73375d6c88b3ba91be0c68012db090f1de6dde01c9c26c043f8b3ba916c3f8b3ba916d459dd48b615383d09b0abb8feedb365ab586c0f431edb6c90f1de5b090748901ad8) (_W _hU)))) (_C 5 2 (_C 15 0 (_C 1 0 (_C 4 0 (_W (_x0 _hN 85 0x1)) (_C 5 0 (_W 0x849024a1fd404a720000) (_W (_x2 _hO 330 0x64664c900be8fc318081958ff80079d8eb00147a5cc501 153 0xa469c4b)))) (_W (_x0 _hP 468 0x1))) (_C 4 0 (_W 0x2c848236d88b3ba916c54e0f34b646340095b0fc589f7a50d842c2b776c9e863dc3651677521b0fd1677521b48b3ba90def431ed5cbc8eb683695383cd9b0e406676d8) (_W (_x0 _hQ 500 0x30000000007)))) (_C 16 1 (_C 14 1 (_W 0x211fc15c19c22) (_C 11 0 (_W (_x0 _hO 153 0xdde5208059d3c764017b49b9d001d5d2530001958ff803a01b35168d6ff071ef6c6b0e76a6156fa1ef9ca7baca62a469c4b)) (_W (_x2 _hR 190 0x366cfdbcd87fcf33d6c3155a4b3de4ae813f6bf3e2b240a4e2c3807585356324cca71953c983213 74 0x6000000003)))) (_W 0x296111c19c19c22))))) (_C 16 1 (_C 15 (-2) (_C 13 (-1) (_W 0x109fe1047) (_W (_x0 _hU 185 0x37a971c5b5cdaaef09a52b7799dd2f9d70c0c5502fc5e1b5000000000812dae6d495a4a4adf0bb312b4c3e8e08f407))) (_W (_x0 _hL 75 0x29c5e5c2d828c4082b7c0c196608bf0557d5439732eaa85ef28a2223e8be3ec9a80ed0995861fd0efe312beff4f832424ec13e1c4f4f8644cb227c4000000003fa2042602e4ae63001))) (_W (_x0 _hP 154 0x239b39aa6f97fcf33d6c167a3fbd53ba3e5020abf5ca242d6aebb8cc01c93e213d4d5fc2653362b3e4d5d3e808cd3646948e01ef9c000523b61101)))) (_J 33 (_W _hS) (_C 13 0 (_C 14 1 (_W 0x2119c15c19c22) (_W _hT)) (_W (_x2 _hR 299 0x17fcf32d0edd618e371b6c8ce8f47a754b5ebe01 149 0x2000000001))))) (_W 0xc58b905095be0686cbed5f17c453f6d87e4e2f2e0dd459dd326c581422cb6129c01c5b294e00e2d815c152a07c2dc95c9b72a7079d5b02b11ed26f8))) 38 ⟨A,B,C.1,C.2,E,H.1,H.2,L,P,Q.1,Q.2,S,U,Ua,Ub,Uc.1,Uc.2,Uf,Ug,Un,Uo,Uq,Ur.1,Ur.2,V.1,V.2,W,d,f,j,m.1,m.2,o,q,s,t.1,t.2,y⟩ (by decide +kernel)
 .have gpos:0<g:=by omega
  have U:0<=i:=by clear * - ii;omega
  have A:0<=b:=by clear * - bn;omega
  have j:0<=v:=by clear * - vn;omega
  have y:i+v<=1:=by clear * - iv;omega
  have W:0<=e:=by clear * - en;omega
  have B:4*v-3*i+b<=2*k-w:=by clear * - so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear * - er;omega
  have P:0<=a:=by clear * - an;omega
  have V:1*u<=z+k-r+w/\z+k-r+w<=1*u:=by clear * - ord;omega
  have Ua:2*(u/2)-u<=D:=by clear * - lo;omega
  have t:2*(u/2)<=u/\u<=2*(u/2)+1:=by clear * - ii;omega
  have f:4<=g:=by clear * - ge gd;omega
  have m:4*(g/4)<=g/\g<=4*(g/4):=by clear * - gd;omega
  have Uc:0<=z/\z<=0:=by clear * - zz;omega
  have S:v<=e:=by clear * - ve ii iv en;omega
  have E:k<=r-w/\r-w<=k:=by clear * - near;omega
  have L:g-1*D<=r+i:=by clear * - near;omega
  have q:u<=0/\0<=u/\1<=n:=by clear * - near;omega
  have s:a+2*g-w-r<=1*n\/2*g-r-i<=2*n:=by clear * - near;omega
  have H:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear * - gd;omega
  have Q:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear * - an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e<=0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goL 36 6 [b,e,w,r,i,k,a,g,u,z,D,v,(g/8),(a/2),((r-e)/2),(u/2),(g/4),(0:ℤ),(0:ℤ),n] [(_p _v0),_q0,_q1,_q2,(_le _v5 (_s _v3 _v2)),(_le (_s _v3 _v2) _v5),(_le (_m 8 _v12) _v7),_q4,(_le (_s _v7 (_m 1 _v10)) (_a _v3 _v4)),(_p _v6),(_le (_m 2 _v13) _v6),_q3,(_le _v11 _v1),(_p _v4),(_le (_s (_m 2 _v15) _v8) _v10),(_p _v9),(_le _v9 (_n 0)),(_le (_m 1 _v8) (_a (_s (_a _v9 _v5) _v3) _v2)),(_le (_a (_s (_a _v9 _v5) _v3) _v2) (_m 1 _v8)),(_p _v1),(_le (_n 4) _v7),(_p _v11),(_le (_m 4 _v16) _v7),(_le _v7 (_m 4 _v16)),_q6,(_le _v8 (_n 0)),(_p _v8),(_le (_n 1) _v19),(_al (_le (_s (_s (_a _v6 (_m 2 _v7)) _v2) _v3) (_m 1 _v19)) (_le (_s (_s (_m 2 _v7) _v3) _v4) (_m 2 _v19))),(_le (_m 2 _v15) _v8),(_le _v8 (_a (_m 2 _v15) (_n 1))),(_le (_a _v4 _v11) (_n 1))] (_J 28 (_C 15 (-1) (_W 0x21230d7) (_C 13 (-1) (_W 0x1095e104f) (_C 14 0 (_W (_x0 _hM 76 0x26b097cdc3433e07f41d645672dab353f73e641da5eaf9a4a7b20836ec466cf4ad863fd4b0fefb923fcd30599)) (_C 19 5 (_C 5 1 (_C 5 0 (_C 14 1 (_C 4 0 (_W 0x949504674906f08400) (_C 5 (-1) (_W 0x9685144fa906f08400) (_W _hV))) (_W 0x8416944fa906f08400)) (_C 14 1 (_C 11 0 (_W (_x0 _hV 214 0x98f0a48010afef6a001622467038000000007f38e6660143eadf122e7)) (_W 0x1ca290a292e608400)) (_C 16 1 (_W _hW) (_W _hX)))) (_C 14 1 (_W 0xb409ec1b613f38cadb4f82017ad88ed6989f35ede4fce3446c7e9a3ed36c570549b1f0989f34ad9268d4026d1a04f60b61cb736a1b020910382f8) (_C 16 1 (_W 0x50fc58bcdf0389b5986f8120a7b067d3e0805eb60ae0a9365fc2b82a4d8f86810fc58bc7c4715c1526c7c13e5e6c63e084eaf3f9f8989f34ada1f109456c7136b30b64b4fc17db17dd48f0d8) (_W (_x0 _hM 74 0x17a18ff76e2538038b607a0d6999f2ea1f13811a8c386fd4127858a81625dc03babed91bfdc5c2040501c8e1b2823d2df297e1ef9dd5407))))) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_W 0x951484674906f08400) (_C 5 (-1) (_W 0x9685144fa906f08400) (_W (_x0 _hV 259 0x1564932418f2b7c435e709657fb5bf5e62ba4eaa35bbe3c99)))) (_W 0x1c9290a292e608400)) (_W 0x8416144fa906f08400)) (_C 11 0 (_C 5 1 (_C 14 1 (_W (_x0 _hV 214 0x588919c036ac2280001622467030000000007f38e6660143eadf122e7)) (_C 16 1 (_W (_x0 _hW 483 0x1000000003)) (_W (_x0 _hX 367 0x300000003)))) (_W _hY)) (_W (_x0 _hM 74 0xaf88a7eb6d29c01c5b03d0d2c79a523a18347c26cb188facfa5171c98225dc03babed91bfd2af3546501c8e1b2823d2df297e18e1a08807)))))))) (_C 15 (-1) (_W 0x21230d7) (_C 13 (-1) (_W 0x1095e104f) (_C 14 0 (_W (_x0 _hM 76 0x26b097cdc3433e07f41d645672dab353f73e641da5eaf9a4a7b20836ec466cf4ad863fd4b0fefb923fcd30599)) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_W 0x951404674906f08400) (_C 19 2 (_W (_x0 _hM 76 0x114fc4ab17d0b72572abec499097403db24a7003b106fbc9a56daea8f370d444ed8ee9c69343d6d947aa8614809fe6901cf9b3fe07801)) (_C 5 (-1) (_W 0x9685144fa906f08400) (_W (_x0 _hV 259 0x156493241872b7c435e709657fb5bf5e62ba4faa35bbe3c99))))) (_W 0x1c9280a292e608400)) (_W 0x8415944fa906f08400)) (_C 11 0 (_C 5 1 (_C 14 1 (_W (_x0 _hV 214 0x588919c036ac2280001622467028000000007f38e6660143eadf122e7)) (_C 16 1 (_W (_x0 _hW 482 0x2000000001)) (_W (_x0 _hX 366 0x600000001)))) (_W (_x0 _hY 429 0x1))) (_W (_x0 _hM 74 0xaf88a7eb6929c01c5b03d0d2c79a523a18347c26cb188facfa5171c98225dc03babed91bfd2af3546501c8e1b2823d2df297e18e1a08807)))))))) 32 ⟨A,B,C.1,C.2,E.1,E.2,H.1,H.2,L,P,Q.1,Q.2,S,U,Ua,Uc.1,Uc.2,V.1,V.2,W,f,j,m.1,m.2,o,q.1,q.2.1,q.2.2,s,t.1,t.2,y⟩ (by decide +kernel)
 .have gpos:0<g:=by omega
  have U:0<=i:=by clear * - ii;omega
  have A:0<=b:=by clear * - bn;omega
  have j:0<=v:=by clear * - vn;omega
  have y:i+v<=1:=by clear * - iv;omega
  have W:0<=e:=by clear * - en;omega
  have Uf:e<=1:=by clear * - eu;omega
  have B:4*v-3*i+b<=2*k-w:=by clear * - so;omega
  have C:r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by clear * - er;omega
  have P:0<=a:=by clear * - an;omega
  have Ub:0<=z:=by clear * - zn;omega
  have V:1*u<=z+k-r+w/\z+k-r+w<=1*u:=by clear * - ord;omega
  have d:-1<=D:=by clear * - lo;omega
  have Ua:2*(u/2)-u<=D:=by clear * - lo;omega
  have t:2*(u/2)<=u/\u<=2*(u/2)+1:=by clear * - ii;omega
  have f:4<=g:=by clear * - ge gd;omega
  have m:4*(g/4)<=g/\g<=4*(g/4):=by clear * - gd;omega
  have Uc:0<=z/\z<=0:=by clear * - zz;omega
  have S:v<=e:=by clear * - ve ii iv en;omega
  have E:w<=2*g+a-r/\2*g+a-r<=w:=by clear * - high;omega
  have L:w<=2*r+i-4*v:=by clear * - high;omega
  have Up:5*w<=4*g+4*r-2*e+5*i+2:=by clear * - high;omega
  have q:v<=0\/a<=1/\1<=a:=by clear * - high ii iv;omega
  have s:8*(g/8)<=g/\g<=8*(g/8)+4:=by clear * - gd;omega
  have H:2*(a/2)<=a/\a<=2*(a/2)+1:=by clear * - an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e<=0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  obtain Uj|Uj:=lt_or_ge ((r-e)/2) 2
  .obtain Ud|Ud:=lt_or_ge (u/2) 3
   .obtain F|F:=lt_or_ge (a/2) 0
    .linarith only[F,P,H]
    .obtain O|O:=lt_or_ge e 1
     .linarith only[Uj,O,C,P,f,E,L,j,y]
     .obtain G|G:=lt_or_ge ((r-e)/2) 1
      .linarith only[G,C,P,f,E,L,j,y,Uf]
      .obtain K|K:=lt_or_ge k 3
       .obtain M|M:=lt_or_ge (u/2) 2
        .linarith only[Uj,F,O,M,A,C,P,Ub,V,d,t,f,E,s,j,Q,B]
        .obtain N|N:=lt_or_ge (g/4) 2
         .linarith only[F,O,G,K,M,N,A,C,V,d,Ua,m,Uc,s,j,Q,B]
         .linarith only[Uj,Ud,N,A,C,P,Ub,V,t,m,E,j,y,Uf,B]
       .obtain q|q:=q
        .linarith only[Uj,Ud,F,O,K,U,A,C,P,Ub,V,d,t,E,q,s,Q]
        .linarith only[Uj,Ud,K,C,Ub,V,t,f,E,q,Uf]
   .linarith only[Uj,Ud,A,C,P,V,Ua,Uc,E,L,Up,s,H,j,Q,Uf,B]
  .obtain Ud|Ud:=lt_or_ge (u/2) 2
   .obtain F|F:=lt_or_ge (a/2) 0
    .linarith only[F,P,H]
    .obtain O|O:=lt_or_ge k 3
     .obtain G|G:=lt_or_ge (u/2) 1
      .obtain K|K:=lt_or_ge ((r-e)/2) 3
       .obtain M|M:=lt_or_ge e 1
        .obtain N|N:=lt_or_ge i 1
         .linarith only[G,K,M,N,A,C,P,Ub,V,t,f,E,j,B]
         .obtain T|T:=lt_or_ge k 1
          .linarith only[T,K,M,A,C,P,f,E,j,y,B]
          .linarith only[T,F,G,K,M,N,A,C,P,Ub,V,d,t,S,E,s,Q]
        .linarith only[Uj,F,G,M,U,A,C,P,Ub,V,d,t,E,s,j,Q,B]
       .obtain M|M:=lt_or_ge (g/4) 2
        .linarith only[F,K,M,U,A,C,P,d,m,S,E,s,Q,W,B]
        .linarith only[F,O,G,M,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      .obtain K|K:=lt_or_ge (g/4) 2
       .obtain M|M:=lt_or_ge i 1
        .linarith only[Uj,F,O,G,M,A,C,P,V,Ua,Uc,E,s,j,Q,W,B]
        .linarith only[Uj,G,K,M,A,C,V,d,Ua,m,Uc,S,E,s,H,Q,W,B]
       .linarith only[F,O,K,A,P,d,m,E,s,j,Q,y,W,B]
     .obtain q|q:=q
      .obtain K|K:=lt_or_ge (g/4) 2
       .linarith only[Ud,F,O,K,U,A,P,Ub,V,d,t,m,S,E,q,s,Q]
       .linarith only[Ud,F,K,U,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      .obtain K|K:=lt_or_ge ((r-e)/2) 3
       .linarith only[Ud,F,O,K,U,A,C,Ub,V,d,t,f,E,q,s,Q,B]
       .obtain M|M:=lt_or_ge (g/4) 2
        .linarith only[F,O,K,M,U,A,C,d,m,S,E,s,H,Q,B]
        .linarith only[Ud,F,M,U,A,Ub,V,d,t,m,E,q,s,j,Q,W,B]
   .obtain F|F:=lt_or_ge (a/2) 1
    .obtain O|O:=lt_or_ge (g/4) 2
     .linarith only[Uj,Ud,F,O,U,A,C,V,Ua,m,Uc,S,E,s,H,Q,W,B]
     .obtain G|G:=lt_or_ge (g/8) 1
      .linarith only[O,G,m,s]
      .obtain K|K:=lt_or_ge ((r-e)/2) 4
       .obtain M|M:=lt_or_ge (u/2) 4
        .linarith only[O,G,K,M,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
        .obtain N|N:=lt_or_ge ((r-e)/2) 3
         .linarith only[O,G,N,A,C,P,d,m,E,L,Up,H,j,Q,B]
         .obtain T|T:=lt_or_ge (g/4) 3
          .obtain l|l:=lt_or_ge (a/2) 0
           .linarith only[l,P,H]
           .linarith only[T,l,G,N,U,A,C,P,d,m,S,E,Q,W,B]
          .linarith only[T,G,K,A,C,P,d,m,E,L,H,j,Q,Uf,B]
       .obtain M|M:=lt_or_ge (g/4) 3
        .linarith only[G,K,M,U,A,C,P,d,m,S,E,H,Q,W,B]
        .obtain N|N:=lt_or_ge ((r-e)/2) 6
         .obtain T|T:=lt_or_ge (u/2) 5
          .linarith only[T,G,M,N,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
          .obtain l|l:=lt_or_ge (a/2) 0
           .linarith only[l,P,H]
           .obtain Ue|Ue:=lt_or_ge ((r-e)/2) 5
            .obtain Uh|Uh:=lt_or_ge (u/2) 7
             .linarith only[l,Ue,Uh,G,M,A,C,P,Ub,V,d,t,m,E,j,Q,y,B]
             .obtain Um|Um:=lt_or_ge i 1
              .obtain Ui|Ui:=lt_or_ge (g/8) 2
               .obtain Uk|Uk:=lt_or_ge e 1
                .obtain Ul|Ul:=lt_or_ge (u/2) 8
                 .linarith only[Ue,Um,Uk,Ul,M,A,C,P,Ub,V,t,m,E,j,B]
                 .linarith only[l,Ue,Uk,Ul,U,A,C,P,V,Ua,Uc,E,L,s,j,Q,B]
                .linarith only[l,Ui,Uk,K,U,A,C,P,d,E,L,s,Q,B]
               .linarith only[l,Ue,Um,Ui,A,C,P,d,E,L,Up,s,Q,B]
              .obtain Ui|Ui:=lt_or_ge e 1
               .obtain Uk|Uk:=lt_or_ge (g/8) 2
                .obtain Ul|Ul:=lt_or_ge k 7
                 .linarith only[l,Uh,Ul,G,K,A,C,P,V,Ua,Uc,E,j,Q,y,W,B]
                 .linarith only[l,Um,Uk,Ul,K,A,C,d,S,L,s,Q,W]
                .linarith only[l,Ue,Ui,Uk,A,C,P,d,E,L,s,j,Q,B]
               .linarith only[l,Um,Ui,K,A,C,P,d,E,L,s,j,Q,B]
            .obtain Uh|Uh:=lt_or_ge (g/4) 4
             .linarith only[l,Ue,Uh,U,A,C,P,d,m,S,E,s,Q,W,B]
             .linarith only[l,Uh,N,U,A,C,P,d,m,E,L,s,j,Q,B]
         .obtain T|T:=lt_or_ge (g/4) 4
          .linarith only[T,N,U,A,C,P,d,m,S,E,s,H,Q,W,B]
          .obtain l|l:=lt_or_ge (g/8) 2
           .linarith only[T,l,m,s]
           .obtain Ue|Ue:=lt_or_ge (g/4) 5
            .linarith only[l,Ue,N,U,A,C,P,d,m,S,E,H,Q,W,B]
            .obtain Uh|Uh:=lt_or_ge ((r-e)/2) 8
             .obtain Um|Um:=lt_or_ge (u/2) 12
              .linarith only[l,Ue,Uh,Um,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
              .obtain Ui|Ui:=lt_or_ge (a/2) 0
               .linarith only[Ui,P,H]
               .obtain Uk|Uk:=lt_or_ge ((r-e)/2) 7
                .linarith only[l,Ue,Ui,Uk,A,C,P,d,m,E,L,Up,j,Q,B]
                .obtain Ul|Ul:=lt_or_ge (g/4) 6
                 .linarith only[Ui,Uk,Ul,U,A,C,P,d,m,S,E,s,Q,W,B]
                 .linarith only[Uh,Ui,Ul,A,C,P,d,m,E,L,Up,s,j,Q,B]
             .linarith only[Uh,U,A,C,P,d,E,L,s,H,j,Q,W,B]
    .obtain O|O:=lt_or_ge (g/4) 2
     .linarith only[Uj,F,O,U,A,C,d,m,S,E,s,H,Q,W,B]
     .linarith only[F,O,U,A,d,m,S,E,Up,s,H,Q,W,B]
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma pd80 (st:Site i b v k r e w) (an:0<=a) (cn:0<=c) (td8:(k-r+w)%8=0) (wi:w<=r+i) :
  0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 first | omega | grind -ring
lemma pd81 (st:Site i b v k r e w) (an:0<=a) (g8:8<=g) (dv8:g%8=0) (cd8:c=g-g%16)
  (td8:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2) :
  0<=3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:8<=g:=by omega
 have ex2:g%16<=8:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w)/8<=1
 .by_cases bc1:(r-e)/2<=2<;>omega
 have bc1:(g)/16<=0:=by omega
 have bc2:3<=(r-e)/2:=by omega
 by_cases bc3:v<=0
 .by_cases bc4:k<=10<;>omega
 by_cases bc4:r<=8<;>omega
end
section
end
section
end
section
lemma psp0 (st:Site i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (wi:w<=r+i) :
  0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e<=r:=by omega
 have ia:i<=1:=by omega
 have az:0<=a-a%2:=by omega
 have cn:0<=c:=by omega
 grind -ring
lemma psp1 (st:Site i b v k r e w) (an:0<=a) (gn:0<=g) (c4:c=g-g%8) (dv4:g%4=0)
  (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w<=2*r+i) (wp:5*w<=4*g+4*r-2*e+5*i+2) :
  0<=43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e<=r:=by omega
 have ia:i<=1:=by omega
 have ex0:0<=a-a%2:=by omega
 have ex1:0<=c:=by omega
 have ex2:g%8<=4:=by omega
 by_contra! bad
 by_cases bc0:(r-e)/2<=0
 .have bc1:(g)/4<=0:=by omega
  by_cases bc2:e<=0<;>omega
 by_cases bc1:r<=2
 .by_cases bc2:(g)/4<=0<;>omega
 by_cases bc2:(g)/8<=0
 .by_cases bc3:(k-r+w)/2<=2
  .have bc4:1<=(g)/4:=by omega
   by_cases bc5:i<=0
   .have bc6:2<=(r-e)/2:=by omega
    have bc7:3<=k:=by omega
    by_cases bc8:v<=0<;>omega
   have bc6:k<=1:=by omega
   by_cases bc7:(k-r+w)/2<=1<;>omega
  by_cases bc4:w<=5
  .have bc5:1<=v:=by omega
   have bc6:5<=k:=by omega
   have bc7:(k-r+w)/2<=3:=by omega
   by_cases bc8:(r-e)/2<=1<;>omega
  by_cases bc5:i<=0
  .have bc6:2<=(r-e)/2:=by omega
   have bc7:2<=3*r-2*g-a:=by omega
   by_cases bc8:r<=4
   .have bc9:1<=(a)/2:=by omega
    have bc10:(k-r+w)/2<=3:=by omega
    by_cases bc11:v<=0<;>omega
   have bc9:2<=(a)/2:=by omega
   have bc10:3<=3*r-2*g-a:=by omega
   have bc11:(r-e)/2<=2:=by omega
   have bc12:k<=5:=by omega
   by_cases bc13:v<=0<;>omega
  have bc6:1<=(a)/2:=by omega
  by_cases bc7:(r-e)/2<=1
  .by_cases bc8:w<=6<;>omega
  have bc8:3<=k:=by omega
  by_cases bc9:(k-r+w)/2<=3<;>omega
 have bc3:4<=(r-e)/2:=by omega
 have bc4:9<=r:=by omega
 by_cases bc5:(g)/8<=1<;>omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private def smOne74:TerminalSiteKind -> ℤ
 | .one=>1
 | _=>0
private def smExc74:TerminalSiteKind -> ℤ
 | .exception=>1
 | _=>0
private theorem smCredits74 {kind:TerminalSiteKind} {x:L} (atSite:TerminalSiteAt D x kind) :
 uem D x=smOne74 kind/\u5m (terminalExceptional D) x=smExc74 kind:=by
 have rep:uem D x=u5m (fun i=>D.k i=1) x:=by
  have e:x∈ui8 D <-> x∈uwH (fun i=>D.k i=1):=by
   unfold ui8 uwH
   simp only[Finset.mem_map,Finset.mem_filter]
   constructor
   .rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
   .rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
  simp only[uem,u5m,e]
 rw [rep]
 cases atSite with
 | exterior away=>rw[uDh8 _ _ away,uDh8 _ _ away];exact ⟨rfl,rfl⟩
 | high i h two reg=>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [two,reg,smOne74,smExc74]
 | exception i h exc=>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [exc.1,exc,smOne74,smExc74]
 | one i h val=>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
 | zero i h val=>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
 | three i h val=>rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
theorem small_at (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (x:L) :
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.terminalK)
  let r₀:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let e₀:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=uf0 j J x
  let mid:=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  (j=0->0<=613*r₀-512*e₀-700*w+44*(a-a%2)+788*c+1000*i+184*b-1000*v+300*mid) /\
  (j=1->0<=154*k+491*r₀-237*e₀-418*w+54*(a-a%2)+191*c+1000*i-154*b-783*v+21*a) /\
  (j=2->(∃ f:EL,rho data=f^2)->0<=43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 have st:=u6G data input atSite pr
 have hoG:=uk9 j J Jn x
 dsimp only at hoG
 rw[<-gPow] at hoG
 let c:=uf0 j J x
 let g:=n.secondNumerator
 let H:=((2^j:ℕ):ℤ)
 have dg:g%H=0:=hoG.2.1
 have cg:c=H*(g/H-g/H%2):=hoG.2.2.1
 dsimp only
 rw[ai,av]
 let i:=kind.lowAllowance
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 have hr:=(uod pr).1
 have loss:n.shiftedLoss=2*w-r:=by
  have:=pr.loss
  have ph:=pr.phi_eq
  dsimp only[r,w];clear * - hr this ph;omega
 have cases:w<=r+i\/(w=2*n.secondNumerator+n.leading-r/\w<=2*r+i /\
   5*w<=4*n.secondNumerator+4*r-2*n.finalSource+5*i+2):=by
  by_cases hw:w<=r+i
  .exact Or.inl hw
  right
  have gp:0< n.secondNumerator:=by
   by_contra! h
   have hh:=pr.second_numerator_nonneg
   have:=(ul6 pr (by clear * - h hh;omega)).2.2.2.1
   dsimp only[r,w,i] at hw;clear * - this hw;omega
  have cl:n.crossPolynomial< n.secondNumerator:=by
   by_contra! h
   have aux:=(unb pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw;clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=ukb pr gp cl
  have sh:n.shiftedRoot=r-w:=by
   have:=pr.w_eq;have hh:=pr.phi_eq
   dsimp only[r,w];clear * - this hh gc hr;omega
  have equ:w=2*n.secondNumerator+n.leading-r:=by
   have hp:=pr.polar_eq
   have hh:=pr.polar_triangle
   have hq:=pr.shift_triangle
   have hk:-i<=n.determinantRoot:=st.k
   dsimp only[i,w,r] at hw sh ⊢;clear * - hp hh hq hk hw sh;omega
  have qi:0<=i/\i<=1:=by have:=st.ii;have hv:=st.vn;have hi:=st.iv;unfold i;omega
  have bound:w-i<=n.effectivePole:=by
   have hp:=pr.shift_cap
   dsimp only[r,w,i] at hw loss qi ⊢;clear * - hp qc hw qi loss rg;omega
  have lim:w<=2*r+i:=by
   have:=pr.effective_pole_cap
   unfold r at *;clear * - this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay:=pr.middle_plane
  have hcf:=pr.umD
  have hD:=pr.D_eq
  have hsf:=pr.second_factor
  have hml:=pr.middle_lower
  have hcap:=pr.effective_pole_cap
  have h4pb:4*n.middlePayment i<=2*r-n.effectivePole+2:=by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only[i,r] at hml ⊢
   clear * - hcap hml qc;omega
  dsimp only[w,r,i] at pay h4pb bound ⊢
  clear * - pay hcf hD hsf h4pb bound gc;omega
 have an:=pr.leading_nonneg
 have gn:=pr.second_numerator_nonneg
 have smAux:
   (j=0->0<=613*r-512*n.finalSource-700*w+44*(n.leading-n.leading%2)+788*c+1000*i+184*uem D x-1000*kind.threeCredit+300*n.middle) /\
   (j=1->0<=154*n.determinantRoot+491*r-237*n.finalSource-418*w+54*(n.leading-n.leading%2)+191*c+1000*i-154*uem D x-783*kind.threeCredit+21*n.leading):=by
  have sr:=st.so
  have rn:=st.rn
  have kn:=st.k
  obtain ⟨ob,ex⟩:=smCredits74 atSite
  rw [ob] at sr
  rw [ob]
  dsimp only [r,w,i,g] at cases dg cg
  constructor
  .intro hj
   subst j
   have keep:n.secondNumerator%1=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%2:=by clear * - cg dg;omega
   rw [eq]
   cases kind
   .exact Sm740exterior.row n pr keep sr rn kn cases
   .exact Sm740high.row n pr keep sr rn kn cases
   .exact Sm740exception.row n pr keep sr rn kn cases
   .exact Sm740three.row n pr keep sr rn kn cases
   .exact Sm740one.row n pr keep sr rn kn cases
   .exact Sm740zero.row n pr keep sr rn kn cases
  .intro hj
   subst j
   have keep:n.secondNumerator%2=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%4:=by clear * - cg dg;omega
   rw [eq]
   cases kind
   .have aux:=Sm741exterior.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   .have aux:=Sm741high.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   .have aux:=Sm741exception.row n pr keep sr rn kn cases;have aa:=pr.exception_leading rfl;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   .have aux:=Sm741three.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   .have aux:=Sm741one.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   .have aux:=Sm741zero.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
 refine ⟨smAux.1,smAux.2,?_⟩
 .intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear * - dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  .exact psp0 st an gn lg h
  have ord:=rho_order data x m pr
  have fn:f≠0:=by intro z;apply rho_ne data;rw[hf,z,zero_pow (by decide)]
  rw[hf,ord_pow x fn] at ord
  have hoD:=uk9 2 e en x
  dsimp only at hoD
  rw[<-dPow] at hoD
  have dz:n.secondDenominator%4=0:=hoD.2.1
  change (↑(2:ℕ):ℤ)*ubQ.ord x f=n.secondDenominator+n.determinantRoot-r+w at ord
  have ev:(n.determinantRoot-r+w)%2=0:=by clear * - dz ord;omega
  exact psp1 st an gn lg dg ev wm wc wp
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
noncomputable def basicSites (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):Finset L :=
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 (((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset)
theorem account (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (sites:Finset L) (hs:basicSites A B ⊆ sites) :
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 Account (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (∑ x∈sites,ucY D x) (∑ x∈sites,uem D x)
  (∑ x∈sites,udQ D x) (∑ x∈sites,ord x k) (∑ x∈sites,ord x d)
  (∑ x∈sites,ord x y) (∑ x∈sites,ord x rv) (∑ x∈sites,ord x g)
  (∑ x∈sites,ord x lead) (∑ x∈sites,ord x lead%2) (∑ x∈sites,uf0 j J x):=by
 intro g rv k d y lead
 have us:(((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset) ⊆ sites:=hs
 have sg:terminalSupport g ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sv:uil D ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;apply us;simp[hx]
 have av:=umP D sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 have osum:(∑ x∈sites,ord x lead%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ sites:=by
   intro x hx;apply us;simp[hx]
  have he:=unq (algebraMap K L) (D.gj 2) D.ucc sites cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[lead]
  rw[ucj]
  omega
 have asum:(∑ x∈sites,ord x lead)=((D.gj 2).natDegree:ℤ):=by
  have cover:terminalSupport lead⊆sites:=by intro x hx;apply us;simp[hx]
  have nz:planeMap (D.gj 2)≠0:=fun he =>
   D.ucc ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  rw[ucW lead sites cover]
  dsimp only[lead]
  rw[uec _ _ nz,spatialDegree_algebraMap]
 have ch:=u09 A B j J e Jn en df₂ gPow dPow sites
 have den:=uqq (A:=A) (B:=B) (r:=r)
 have yo:=umx (A:=A) (B:=B) (r:=r)
 have uo:=u5t (A:=A) (B:=B) (r:=r)
 rw[uo9 D input.cap sites sv,urE D sites sb,asum,osum,
  ucW k sites sk,ucW d sites sd,ucW y sites sy,
  ucW rv sites sr,ucW g sites sg,hg,hy,hr]
 constructor
 .have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [terminalCoordinates,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 .simp[terminalCoordinates]
 .simp[terminalCoordinates]
 .have hk':=congrArg (fun a:ℤ => (a:ℚ)) hk
  push_cast at hk'
  exact hk'
 .have hd':=congrArg (fun a:ℤ => (a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 .push_cast;exact yo
 .rfl
 .unfold qDegree
  push_cast
  rw[den]
 .rfl
 .simp
 .have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
section
theorem small_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (sm:j<=1\/(j=2/\∃ f:EL,rho data=f^2)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(basicSites A B ∪ uwH (terminalExceptional D)) ∪
    (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input j J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have hp:=small_at data input j J e Jn en gPow dPow
 rcases sm with lo|⟨hj,sq⟩
 .have j01:j=0\/j=1:=by omega
  rcases j01 with hj|hj
  .have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=terminalCoordinates A B r 9:=by
    rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
      ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
    have nddeg:=ucP.udu
    have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
    have nz:planeMap (D.gj 1)≠0:=fun he =>
     input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    have nn':planeMap Ndom≠0:=fun he =>
     nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    unfold middle nd
    rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
    exact le_rfl
   apply ac.sm0 fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _=>(hp x).1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   simp only [Finset.sum_sub_distrib]
   exact pay
  .apply ac.sm1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _=>(hp x).2.1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
 .apply ac.sp
  have pay:=Finset.sum_le_sum (s:=S) (fun x _=>(hp x).2.2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  exact pay
theorem log_sum (f:EL) (fn:f≠0) (df:rationalDerivative f≠0)
  (S:Finset L) (cover:terminalSupport (rationalDerivative f/f) ⊆ S) :
  (∑x∈S,ord x (rationalDerivative f/f))<=0:=by
 rw[ucW _ S cover]
 exact (utG fn df).trans (by decide)
theorem charge_at (j:ℕ) (jj:j=2\/j=3) (J:K[X]) (Jn:J≠0)
   (gPow:A.secondG B=J^(2^j)) (x:L) :
  let g:=ord x (ext (planeMap (A.secondG B)))
  uf0 j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=uk9 j J Jn x
 dsimp only at hp
 rw[<-gPow] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:uf0 j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear * - dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
local notation "jK" => algebraMap K L
theorem uAP1 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 udQ D x=1->ord x (ext (planeMap (D.gj 2)))=1:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.2]
 intro hv
 have hk:kind=.three:=by
  clear * - hv
  cases kind <;>simp [TerminalSiteKind.threeCredit] at *
 exact pr.three_leading hk
theorem inverse74 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (f:EL) (df:rationalDerivative f≠0) (S:Finset L)
  (sub:(mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset⊆S) :
 (∀x:L,(ord x (ext (A.terminalY B))-ord x f)%4<=1) \/
 ∃ tw:L->ℤ,(∑x∈S,tw x)<=0 /\ ∀x:L,-2<=tw x/\-((ord x (ext (A.terminalY B))-ord x f)%4)<=tw x /\
  (ord x f=0->0<ord x (f+1)->4*((ord x (ext (A.terminalY B))+ord x (f+1))/4)-ord x (ext (A.terminalY B))<=tw x):=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f⁻¹
 have fn:=Z5.nz df
 have fi:=inv_ne_zero fn
 have yn:y≠0 :=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ) :=
  ucj _ _
 have oi (x:L):ord x f⁻¹= -ord x f:=by
  have m:=ord_mul x fi fn
  rw[inv_mul_cancel₀ fn,ord_one] at m
  omega
 have op:f⁻¹+1=(f+1)/f:=by rw[add_div,div_self fn,one_div,add_comm]
 have pn:f⁻¹+1≠0:=by rw[op];exact div_ne_zero (add_one df) fn
 by_cases zp:twist a P=0
 .left
  intro x
  have q:=(tw_local yn fi x a).1 zp
  rw[oi x] at q
  rw[ey,sub_eq_add_neg];exact q
 right
 refine ⟨twcost a P,tw_sum a P S sub,?_⟩
 intro x
 obtain ⟨lb,rb⟩:=(tw_local yn fi x a).2 zp
 rw[oi x] at rb
 refine ⟨lb,?_,?_⟩
 .rw[ey,sub_eq_add_neg];exact rb
 intro hu _
 have v:=tw_near yn fi pn x a (by rw[oi,hu,neg_zero]) ty zp
 rw[op,ord_div x (add_one df) fn,hu,sub_zero] at v
 rw[ey]
 unfold P
 clear * - v;omega
theorem denSum74 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (S:Finset L) (hs:terminalSupport (ext (planeMap B.den)) ⊆ S) :
  ((∑x∈S,ord x (ext (planeMap B.den)):ℤ):ℚ)<=(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
 rw[<-uqq,ucW _ S hs,uec _ _ (plane_ne B.den_ne),spatialDegree_algebraMap,Int.cast_natCast]
set_option maxHeartbeats 4800000 in
theorem sum_f2 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^2)) (dPow:B.den=e^(2^2))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(((((basicSites A B ∪ terminalSupport m) ∪ terminalSupport f) ∪ (mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ terminalSupport (ext (planeMap B.den))) ∪ terminalSupport (rationalDerivative f/f)) ∪
    (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input 2 J e Jn en gPow dPow df₂ S
   (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input 2 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 2 J x=g-g%8:=charge_at 2 (by decide) J Jn gPow x
 have num:2^2*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have cuts:=ucG.uCRO A B J e Jn en gPow dPow num S
 simp only[ucG.uAYe] at cuts
 obtain ⟨ht,paths⟩:=cuts
 have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)<=terminalCoordinates A B r 9:=by
  rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
    ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:planeMap (D.gj 1)≠0:=fun he =>
   input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  have nn':planeMap Ndom≠0:=fun he =>
   nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  unfold middle nd
  rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  exact le_rfl
 have more74: ((0<=12*((terminalCoordinates A B r) 10/2)+3*uDegree (terminalCoordinates A B r)-yDegree (terminalCoordinates A B r)-6*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-3*qDegree (terminalCoordinates A B r)+25*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-18*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4))\/(0<=8*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+24*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16))\/(0<=6*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-2*qDegree (terminalCoordinates A B r)+21*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*0+(terminalCoordinates A B r) 9)) /\
  ((240:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)->((0<=8*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-2*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+19*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-20*(terminalCoordinates A B r) 6+2*(terminalCoordinates A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+8*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240))\/(0<=41*((terminalCoordinates A B r) 10/2)+41*uDegree (terminalCoordinates A B r)-82*yDegree (terminalCoordinates A B r)-11*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-41*qDegree (terminalCoordinates A B r)+100*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+3*(terminalCoordinates A B r) 5-100*(terminalCoordinates A B r) 6+41*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+85*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+97*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240))\/(0<=19*((terminalCoordinates A B r) 10/2)+21*uDegree (terminalCoordinates A B r)-7*yDegree (terminalCoordinates A B r)-17*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-9*qDegree (terminalCoordinates A B r)+66*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-14*(terminalCoordinates A B r) 5-52*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+0+8*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+3*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)+6*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)+6*0+(terminalCoordinates A B r) 9/\0<=42*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-27*(terminalCoordinates A B r) 5-14*(terminalCoordinates A B r) 6+4*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-6*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-2*qDegree (terminalCoordinates A B r)+((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(terminalCoordinates A B r) 9+3*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)+2*0))):=by
  have gm (x:L):ord x (ext (planeMap (A.secondG B)))=4*((J.map jK).rootMultiplicity x:ℤ):=by
   rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
  have em (x:L):ord x (ext (planeMap B.den))=4*((e.map jK).rootMultiplicity x:ℤ):=by
   rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
  have aux (x:L):=hpass x (J.map jK) (e.map jK)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df (2*ord x (ext (planeMap (A.secondG B)))) (2*ord x (ext (planeMap B.den))) (by have:=gm x;clear * - this;omega) (by have:=em x;clear * - this;omega)
  have dz:=denSum74 A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  by_cases mz:m=0
  .have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
       (div:ord x f%4=0):2<=ord x (rationalDerivative f/f):=by
    obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
    obtain ⟨wn,wo⟩:=lr df
    have gj:(J.map jK).rootMultiplicity x=1:=by have:=gm x;clear * - this gh;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have:=em x;clear * - this eh;omega
    rw[wo,ofr]
    rw[ofr] at div
    exact ufC.uCEE x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
     (zero:ord x f=0):2<=ord x (rationalDerivative f/f)/\(4<=ord x (f+1)->6<=ord x (rationalDerivative f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) (by rw[eh];norm_num) (by rw[gh];norm_num)).2 nn
    clear * - a0;omega
   constructor
   .left
    apply ac.pf2wa dn
    have pt (x:L):=xf2wa74 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   .intro jfee
    left
    apply ac.pf2fa dn jfee
    have pt (x:L):=xf2fa74 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
  have cp:=uAGf A B 2 J e Jn gPow dPow f fn mz S
   (((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
   ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have ym:(16:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) <=
     4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr cp
   rw[Finset.sum_sub_distrib] at h
   push_cast at h ⊢
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linarith only[h]
  have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
      -1<=ord x m-|ord x f|:=by
   obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
   have gj:(J.map jK).rootMultiplicity x=0:=by have:=gm x;clear * - this gz;omega
   rw[ofr] at hu ⊢
   exact ufC.uCNX x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
  rcases inverse74 A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·
   constructor
   .right;left
    apply ac.pf2wb ym
    have pt (x:L):=xf2wb74 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
   .intro jfee
    right;left
    apply ac.pf2fb dn dz jfee
    have pt (x:L):=xf2fb74 (hp x) (uqy data input x (hp x)) (uBOC data input x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    exact pay
  ·
   constructor
   .right;right
    apply ac.pf2wc0 tcap fee
    have pt (x:L):=xf2wc074 (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2 (uAP1 data input x) (uA8z data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
    simp only[<-eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
    simp only [Finset.sum_sub_distrib]
    exact pay
   .intro jfee
    right;right
    constructor
    .apply ac.pf2fc0 dn ym jfee tcap fee
     have pt (x:L):=xf2fc074 (hp x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (uAP1 data input x) (uA8z data input x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
     simp only[<-eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
     simp only [Finset.sum_sub_distrib]
     exact pay
    .apply ac.pf2fc078 dn ym jfee tcap fee
     have pt (x:L):=rateAE3x78 (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2 (uAP1 data input x) (uA8z data input x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
     simp only[<-eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,one_mul] at pay
     simp only [Finset.sum_sub_distrib]
     exact pay
 by_cases e0:120000<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 .have pt (x:L):=uCGq (uA8z data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE6 more74.1 dn qht qe0 fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
 have e0:((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=120000:=by omega
 have more73:
     (59*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=4194400+52*(B.den.natDegree:ℤ) /\
       239*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=16777216+196*(B.den.natDegree:ℤ) /\
       48*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+8*B.den.natDegree+17*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) /\
       (63*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=4194304+268*(B.den.natDegree:ℤ) \/
        128*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=
        4194304+65*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*(B.den.natDegree:ℤ)) /\
       (301*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)<=20971520+236*(B.den.natDegree:ℤ) \/
        2560*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=
        20971520+1923*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+52*(B.den.natDegree:ℤ))) \/
     (∀x:L,ord x (ext (planeMap (A.secondG B)))=4-> ord x (ext (A.terminalY B))=1) \/
     240*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+130*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*B.den.natDegree:=by
  by_cases lo:110000<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  .exact .inr (ucG.uCRP A B J e Jn en gPow dPow num S lo e0)
  rcases paths with h|⟨h,w⟩|h|h
  .omega
  .omega
  .exact .inl h
  exact .inr (.inr h.2)
 rcases more73 with ⟨e0,short76,jj,axis,step⟩|ng|jj
 .have pt (x:L):=R75x77 (hp x) (uqy data input x (hp x))
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  have h76:=Int.cast_le (R:=ℚ).mpr short76
  push_cast at h76
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at h76
  have qa:F2Axis76 (terminalCoordinates A B r)
      (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
   rcases axis with ha | ha
   .left
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   .right
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  have qs:F2Step76 (terminalCoordinates A B r)
      (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
   rcases step with hs | hs
   .left
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   .right
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  apply ac.uAE4 more74.1 h76 dn qht qe0 qjj qa qs
  .have po (x:L):=uCGo (hp x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _=>po x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
  .have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
  have more9 (x:L):=payF2x94 (hp x) (uqy data input x (hp x)) (uBOC data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _=>more9 x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  simpa only [sub_eq_add_neg,neg_mul] using! pay
 .have pt (x:L):=uCGp (ng x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE5 more74.1 dn qht qe0
  .have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
  .have pay:=Finset.sum_le_sum (s:=S) (fun x _=>rateAE5x78 (ng x) (hp x))
   simp only[<-eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
   exact pay
 .have pt (x:L):=payF2x93 (hp x) (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.uAE3 (more74.2 qjj) dn qht qe0 qjj fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _=>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  simpa only [sub_eq_add_neg,neg_mul] using! pay
set_option maxHeartbeats 12000000 in
theorem sum_f3 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let χ:=rationalDerivative (ux6 A B)
 let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have hp:=at_frame data input 3 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
     spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 by_cases dlog:rationalDerivative v₀=0
 case neg =>
  apply Bill.f3log73
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)<=0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0<=52*i-17*uem D x-34*v+11*k+16*t-7*y-6*w-11*g+(g-g%16)+11*d+(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAcm data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=uAsG data input x e dPow hf pr dlog N.middle le_rfl
   have md:=uqy data input x (hp x)
   have sg:=uBOC data input x
   have va:=uAP1 data input x
   dsimp only at sg
   rw[ai,av] at md
   rw[ai] at sg
   rw[av] at va
   have res:=f3Rate78 ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp fee.1 fee.2 md sg va
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _=>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 case neg =>
  apply Bill.f3flat73
  have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)<=terminalCoordinates A B r 16-
     (terminalCoordinates A B r 17-terminalCoordinates A B r 19)/2-1:=by
    rw[ucW χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    have bound:=ujh _ bc
    have nd:=plane_ne A.layer.den_ne
    have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
    have deg:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=
     (utx data input.bn input.qn input.q2 input.width).2.2.2.2
    rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne nc] at deg
    conv_rhs at bound =>
     rw[ux6,uec _ _ (div_ne_zero nd nc),ufz nd nc,spatialDegree_algebraMap]
    have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
    have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
    push_cast at d₁ d₂
    change (spatialDegree (rationalDerivative (ux6 A B)):ℚ)<=(A.layer.den.natDegree:ℤ)-
     ((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2-1
    push_cast
    linarith only[d₁,d₂]
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0<=1485036*(i)-1406020*(v)+374585*(k)+846610*(t)-353635*(y)-334454*(w)-374585*(g)+374585*(d)+55774*(g-g%16)-59195*(ord x l)+4766*(ord x χ):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAcm data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J e gPow dPow df hf pr dlog).2 bc
   have res:=uBRf ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _=>pt x)
  simp only[<-eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hχ]
 apply Bill.f3zero73
 have pt (x:L) :
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   0<=92000*(i)-108053*(v)+30000*(k)+59300*(t)-29300*(y)-3400*(w)-55225*(g)+30000*(d)+2000*(g-g%16):=by
  obtain ⟨kind,atx⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
  obtain ⟨_,ai,av⟩:=atx.site_values
  let N:=data.pointNumbers x m
  have ft:=hp x
  rw[ai,av] at ft
  have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
   have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   omega
  have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
  have me:ord x l=N.middle:=u38 data input x m
  have sp:=uAcm data input x atx pr
  dsimp only
  rw[ai,av]
  have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
   have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
   obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
   have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
   have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
    unfold v₀
    rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
   rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
   omega
  have fee:=(uAFB data x J e gPow dPow df hf pr dlog).1 bc
  have res:=uBRd ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
  exact res
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _=>pt x)
 simp only[<-eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at pay
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd]
private def u4n:ueU :=⟨13,20,-33,0,-20,50,-36,20,0⟩
private theorem uAh8 {j l:ℕ} (lj:l+3<=j) (mid:4<=l) :
  u4n.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have pr:=uCG7 node sharp ft (by omega) (by omega) lj (by omega) mid pos floor
 simp only[ueU.value,u4n,zero_mul,add_zero]
 linarith only[pr]
private theorem uCX6 {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:64*d<=-64) (high:yDegree x=1024) (fee:(jm:ℚ)<=1)
  (pay:169*(db:ℤ)+106*dp<=53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
  {cash:ℕ} {spent:ℤ} (le:spent<=(cash:ℤ))
  (better:166*(db:ℤ)+104*dp<=52*k+52*(2*t+y)-104*y-10*(g-w)-52*g+92*i-208*v+52*(64*d)+320*jm+spent)
  (cap73:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*(64*d)+2*spent)
  (ext0:14*(db:ℤ)+13*dp<=(3)*k+(10)*(2*t+y)+(2)*(g-w)+(-10)*g+(14)*i+(10)*(64*d)+(1)*spent)
  (addL372:12149*(db:ℤ)+12146*dp<=(2135)*k+(10011)*(2*t+y)+(-9997)*y+(2132)*(g-w)+(-9997)*g+(10005)*i+(2)*v+(9999)*(64*d)+(10000)*jm+(1136)*spent):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 left
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL372
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  have l75:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv dn75 l75
  linarith only[cv,dn75,l75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 .have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  have l74:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv74 dn74 l74
  linear_combination cv74 + (3/2) * ik + (10) * ir - (8) * ig - (2) * iw + (14) * ii + (10) * dn74 + l74
 refine ⟨⟨high,?_,?_⟩,?_⟩ <;> (have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee,l]
 .have h:=Int.cast_le (R:=ℚ).mpr cap73
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,l]
private theorem uABF {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
theorem uCYn (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (hj:9<=j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
  (gap:yDegree (terminalCoordinates A B r)=1024):uoJ A B r:=by
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℤ):ℚ)<=1:=by
  rcases uAsr (B:=B) input j hj J e Jn en gPow dPow S with ⟨_,hm⟩|⟨low,_⟩|up
  .exact hm
  .linarith only[gap,low]
  .linarith only[gap,up]
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (rationalDerivative f/f))<=-1:=by
  rw[ucW _ S Finset.subset_union_right]
  exact utG fn df
 have bound:64*(∑ x∈S,ord x (rationalDerivative f/f))<=-64:=by clear * - dn;omega
 have cs:=uABF cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have pay:=Finset.sum_le_sum (s:=S)
   (fun x _=>uCYk data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay
 have better:=Finset.sum_le_sum (s:=S)
   (fun x _=>uCYl data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole S
 have gd73:=uAh8 (j:=j) (l:=6) hj (by decide)
 have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 u4n 2 gd73 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay73
 have gd740:=uCVQ (l:=6) hj rfl
 have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 uAUr 1 gd740 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,uAUr,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
 have gdL372:=T75gL372 (l:=6) hj (by omega)
 have payL372:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 T75L372 1136 gdL372 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,T75L372,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL372
 exact uCX6 ac bound gap mass pay le better pay73 pay740 payL372
private def uAU9:ueU :=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem uCVm {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3) :
  uAU9.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU9,zero_mul,add_zero]
 have le:(if 0<g then e else 0)<=e:=by split <;> first | exact le_rfl | exact ft.st.en
 linarith only[p,le]
private def uAVA:ueU :=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem uCVn {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3) :
  uAVA.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG4 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVA,zero_mul,add_zero]
 linarith only[p]
private def uAVC:ueU :=⟨30,30,-13,-6,-30,62,-73,30,0⟩
private theorem uCVp {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=2) :
  uAVC.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG5 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVC,zero_mul,add_zero]
 linarith only[p]
private def uAVD:ueU :=⟨135,150,-75,-21,-150,276,-350,150,0⟩
private theorem uCVq {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=3) :
  uAVD.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG6 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVD,zero_mul,add_zero]
 linarith only[p]
private def uAVB:ueU :=⟨384,368,-224,-80,-367,800,-1024,368,0⟩
private theorem uCVo {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l<=3) :
   uAVB.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 have gd:(32:ℤ)∣g:=(show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)).trans ft.gd
 have gn:0<=g:=by
  rcases ft.cases with t|t
  .have:=t.1;omega
  .have:=t.1;omega
 have bound:32*(if 0<g then e else 0)<=g:=by
  have eu:=ft.st.eu
  clear * - gn gd eu
  split <;> omega
 simp only[ueU.value,uAVB,zero_mul,add_zero]
 linarith only[p,bound]
private theorem uA8U {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<=-4) (lo:64<=yDegree x)
  (pay:76*(db:ℤ)+47*dp<=(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
  (extra:99*(db:ℤ)+62*dp<=31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d)
  (limit:1216*(db:ℤ)+752*dp<=384*k+368*(2*t+y)+(-224)*y+(-80)*(g-w)+(-367)*g+800*i+(-1024)*v+368*d)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:(11601*(db:ℤ)+7816*dp<=(3404)*k+(4412)*(2*t+y)+(-2458)*y+(-381)*(g-w)+(-4397)*g+(10005)*i+(-9382)*v+(4400)*d+1000*(fund+2*dp)/\192*(db:ℤ)+120*dp<=(60)*k+(60)*(2*t+y)+(-29)*y+(-12)*(g-w)+(-58)*g+(72)*i+(-240)*v+(60)*d/\10881*(db:ℤ)+6802*dp<=(3399)*k+(3403)*(2*t+y)+(-2230)*y+(-680)*(g-w)+(-3397)*g+(8746)*i+(-9999)*v+(3398)*d/\16*(db:ℤ)+10*dp<=(5)*k+(5)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-5)*g+(14)*i+(-2)*v+(5)*d+(1)*fund/\96*(db:ℤ)+60*dp<=30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d/\1272*(db:ℤ)+883*dp<=(363)*k+(520)*(2*t+y)+(-263)*y+(-26)*(g-w)+(-514)*g+(1002)*i+(-999)*v+(515)*d+(22)*(fund+2*dp))\/d<=-8/\69*(db:ℤ)+45*dp<=(21)*k+(24)*(2*t+y)+(-14)*y+(-3)*(g-w)+(-24)*g+(24)*i+(-49)*v+(24)*d+(1)*(fund+2*dp)/\8007*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(1)*y+(-500)*(g-w)+(-2499)*g+(3002)*i+(-9999)*v+(2500)*d/\7976*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-2654)*y+(-469)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d/\196044*(db:ℤ)+196041*dp<=(35516)*k+(160525)*(2*t+y)+(2700)*y+(35513)*(g-w)+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*d+(33334)*fund/\441*(db:ℤ)+285*dp<=135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*fund/\116577*(db:ℤ)+77514*dp<=(34946)*k+(42568)*(2*t+y)+(-23215)*y+(-4117)*(g-w)+(-42562)*g+(100002)*i+(-25000)*b+(-95795)*v+(42563)*d+(521)*(fund+2*dp))
  (ext0:41*(db:ℤ)+26*dp<=(13)*k+(13)*(2*t+y)+(15)*y+(-2)*(g-w)+(-13)*g+(28)*i+(-50)*v+(13)*d)
  (ext1:45*(db:ℤ)+28*dp<=(14)*k+(14)*(2*t+y)+(-15)*y+(-3)*(g-w)+(-13)*g+(17)*i+(-56)*v+(14)*d):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;left;refine ⟨?_,?_,?_⟩
 .have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (13/2) * ik + (13) * ir + (15) * ie - (15) * ig + (2) * iw + (28) * ii - (50) * iv + (13) * dn74
 .have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7) * ik + (14) * ir - (15) * ie - (16) * ig + (3) * iw + (17) * ii - (56) * iv + (14) * dn74
 refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr limit
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .rcases added with ⟨addL411,newL9x196,addL83,sa,added,l76⟩|⟨dn8,newL9x598,addL118,addL121,addL449,added,m76⟩
  .left
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr addL411
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr newL9x196
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr addL83
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have cv74:=Int.cast_le (R:=ℚ).mpr sa
    have dn74:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv74 dn74
    linear_combination cv74 + (5/2) * ik + (5) * ir - (6) * ie - (6) * ig + iw + (14) * ii - (2) * iv + (5) * dn74 + refund
   refine ⟨?_,?_⟩
   .have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr l76
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
  .right
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr newL9x598
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr addL118
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr addL121
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   .have cv:=Int.cast_le (R:=ℚ).mpr addL449
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   .have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr m76
   have dn:=Int.cast_le (R:=ℚ).mpr dn8
   push_cast at h dn
   linarith only[refund,ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
private def uAUx:ueU :=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem uCVX {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  uAUx.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGr node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUx,zero_mul,add_zero]
 linarith only[p]
private def uAUy:ueU :=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem uCVY {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  uAUy.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGs node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUy,zero_mul,add_zero]
 linarith only[p]
private def uAUz:ueU :=⟨19,21,-40,-3,-21,38,-49,21,46⟩
private theorem uCVZ {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=4) :
  uAUz.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGt node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAUz,zero_mul,add_zero]
 linarith only[p]
private theorem uCVW {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<=-16) (lo:256<=yDegree x) (fee:2*(jm:ℚ)<=yDegree x+44)
  (pay:83*(db:ℤ)+52*dp<=(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
  (extra:182*(db:ℤ)+114*dp<=57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:62*(db:ℤ)+40*dp<=19*k+21*(2*t+y)+(-40)*y+(-3)*(g-w)+(-21)*g+38*i+(-49)*v+21*d+46*jm+1*fund)
  (ext0:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(58)*i+(13)*d+(2)*fund)
  (newL9x638:61*(db:ℤ)+44*dp<=(17)*k+(27)*(2*t+y)+(-8)*y+(-27)*g+(75)*i+(-9)*v+(27)*d+(14)*jm+(2)*fund)
  (addL485:5441*(db:ℤ)+5438*dp<=(955)*k+(4483)*(2*t+y)+(-4574)*y+(952)*(g-w)+(-4469)*g+(10005)*i+(-6748)*v+(4471)*d+(10000)*jm+(909)*fund)
  (n78:1180*(db:ℤ)+835*dp<=(335)*k+(500)*(2*t+y)+(-828)*y+(-10)*(g-w)+(-500)*g+(654)*i+(-1668)*v+(500)*d+(1252)*jm+(32)*(fund+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr n78
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr newL9x638
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL485
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 .have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (3/2) * ik + (13) * ir - (10) * ig - (3) * iw + (58) * ii + (13) * dn74 + (2) * refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def uAU6:ueU :=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem uCVj {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  uAU6.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG0 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU6,zero_mul,add_zero]
 linarith only[p]
private def uAU7:ueU :=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem uCVk {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  uAU7.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG1 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU7,zero_mul,add_zero]
 linarith only[p]
private def uAU8:ueU :=⟨7,32,-29,7,-32,52,-52,32,52⟩
private theorem uCVl {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=5) :
  uAU8.Good72 5 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG2 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU8,zero_mul,add_zero]
 linarith only[p]
private theorem uCVi {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<=-32) (lo:512<=yDegree x) (fee:3*(jm:ℚ)<=yDegree x)
  (pay:67*(db:ℤ)+42*dp<=(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
  (extra:265*(db:ℤ)+166*dp<=83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:39*(db:ℤ)+39*dp<=7*k+32*(2*t+y)+(-29)*y+7*(g-w)+(-32)*g+52*i+(-52)*v+32*d+52*jm+5*fund)
  (addL183:7988*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6332)*i+(-9999)*v+(2500)*d+(7019)*jm)
  (addL192:7988*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7019)*jm):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL183
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL192
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def uAU3:ueU :=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem uCVf {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  uAU3.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGx node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU3,zero_mul,add_zero]
 linarith only[p]
private def uAU4:ueU :=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem uCVg {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  uAU4.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGy node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU4,zero_mul,add_zero]
 linarith only[p]
private def uAU5:ueU :=⟨23,30,-53,-2,-30,64,-43,30,77⟩
private theorem uCVh {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=6) :
  uAU5.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGz node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU5,zero_mul,add_zero]
 linarith only[p]
private theorem uCVe {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<=-64) (lo:2048<=yDegree x) (fee:4*(jm:ℚ)<=yDegree x)
  (pay:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
  (extra:1470*(db:ℤ)+922*dp<=461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (added:78*(db:ℤ)+53*dp<=23*k+30*(2*t+y)+(-53)*y+(-2)*(g-w)+(-30)*g+64*i+(-43)*v+30*d+77*jm+1*fund)
  (ext0:16*(db:ℤ)+16*dp<=(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(13)*i+(-14)*v+(13)*d+(5)*jm+(4)*fund)
  (addL228:7978*(db:ℤ)+5005*dp<=(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-472)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7029)*jm)
  (newL9x349:38*(db:ℤ)+24*dp<=(12)*k+(12)*(2*t+y)+(-24)*y+(-2)*(g-w)+(-12)*g+(14)*i+(-40)*v+(12)*d+(33)*jm)
  (addL556:12138*(db:ℤ)+12137*dp<=(2133)*k+(10004)*(2*t+y)+(-9999)*y+(2132)*(g-w)+(-9999)*g+(10002)*i+(-9999)*v+(10000)*d+(10001)*jm+(1135)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL228
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr newL9x349
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL556
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 .have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (3/2) * ik + (13) * ir - (10) * ig - (3) * iw + (13) * ii - (14) * iv + (13) * dn74 + (5/4) * fee + (4) * refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
private def uAVE:ueU :=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem uCVs {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7) :
  uAVE.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG8 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVE,zero_mul,add_zero]
 linarith only[p]
private def uAVF:ueU :=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem uCVt {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7) :
  uAVF.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG9 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVF,zero_mul,add_zero]
 linarith only[p]
private def uAVG:ueU :=⟨7000,7000,-14000,-1322,-7000,12008,-17061,7000,19678⟩
private theorem uCVu {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:l=7) :
  uAVG.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCHA node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVG,zero_mul,add_zero]
 linarith only[p]
private theorem uCVr {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<=-128) (lo:2048<=yDegree x) (fee:(jm:ℚ)<=1)
  (pay:51*(db:ℤ)+32*dp<=(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
  (extra:41*(db:ℤ)+26*dp<=13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm)
  (added:22322*(db:ℤ)+14000*dp<=7000*k+7000*(2*t+y)+(-14000)*y+(-1322)*(g-w)+(-7000)*g+12008*i+(-17061)*v+7000*d+19678*jm)
  {spent:ℤ} (le:(spent:ℚ)<=cash) (cap73:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
  (q76:126*(db:ℤ)+125*dp<=(21)*k+(104)*(2*t+y)+(-99)*y+(20)*(g-w)+(-99)*g+(102)*i+(-99)*v+(100)*d+(100)*jm+(11)*(spent+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr q76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le,fee]
 .have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private def uAU0:ueU :=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem uCVb {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  uAU0.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGu node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU0,zero_mul,add_zero]
 linarith only[p]
private def uAU1:ueU :=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem uCVc {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  uAU1.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGv node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU1,zero_mul,add_zero]
 linarith only[p]
private def uAU2:ueU :=⟨152,152,-304,-28,-152,390,-368,152,0⟩
private theorem uCVd {j l:ℕ} (lj:l+3<=j) (h:2<=l) (mid:4<=l) :
  uAU2.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGw node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU2,zero_mul,add_zero]
 linarith only[p]
private theorem uCVa {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<=-16) (lo:4096<=yDegree x)
  (pay:35*(db:ℤ)+22*dp<=(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
  (extra:35*(db:ℤ)+22*dp<=11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d)
  (added:484*(db:ℤ)+304*dp<=152*k+152*(2*t+y)+(-304)*y+(-28)*(g-w)+(-152)*g+390*i+(-368)*v+152*d)
  {spent:ℤ} (le:(spent:ℚ)<=cash) (cap73:46*(db:ℤ)+33*dp<=13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
  (ext0:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-7)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (ext1:22*(db:ℤ)+14*dp<=(7)*k+(7)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (newL9x807:76*(db:ℤ)+53*dp<=(22)*k+(31)*(2*t+y)+(-45)*y+(-1)*(g-w)+(-31)*g+(65)*i+(-60)*v+(31)*d+(2)*spent)
  (addL299:7948*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2499)*g+(2943)*i+(-9999)*v+(2500)*d)
  (addL302:7948*(db:ℤ)+5006*dp<=(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2500)*g+(6551)*i+(-9999)*v+(2500)*d)
  (r76:4232*(db:ℤ)+4231*dp<=(762)*k+(3469)*(2*t+y)+(-4224)*y+(761)*(g-w)+(-3464)*g+(10002)*i+(-3459)*v+(3464)*d+(652)*(spent+2*dp))
  (r78:1733*(db:ℤ)+1423*dp<=(423)*k+(1000)*(2*t+y)+(-1392)*y+(113)*(g-w)+(-1000)*g+(3151)*i+(-2846)*v+(1000)*d+(97)*(spent+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr newL9x807
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,le]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL299
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL302
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_,?_⟩
 .have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7/2) * ik + (7) * ir - (7) * ie - (8) * ig + iw + (8) * ii - (28) * iv + (7) * dn74
 .have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7/2) * ik + (7) * ir - (6) * ie - (8) * ig + iw + (8) * ii - (28) * iv + (7) * dn74
 refine ⟨⟨lo,?_,?_,?_,?_,?_⟩,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr r76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
 .have h:=Int.cast_le (R:=ℚ).mpr r78
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
 .have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
private theorem uCcV {cash:ℚ} {x:ℕ->ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d<=-2) (lo:32<=yDegree x)
  {fund:ℤ} (refund:(fund:ℚ)<=cash)
  (newL9x463:144*(db:ℤ)+90*dp<=(45)*k+(45)*(2*t+y)+(-36)*y+(-9)*(g-w)+(-45)*g+(119)*i+(-125)*v+(45)*d)
  (newL9x845:27*(db:ℤ)+18*dp<=(8)*k+(10)*(2*t+y)+(-5)*y+(-1)*(g-w)+(-10)*g+(18)*i+(-14)*v+(10)*d+(1)*(fund+2*dp))
  (addL664:15061*(db:ℤ)+10686*dp<=(4245)*k+(6441)*(2*t+y)+(-3179)*y+(-130)*(g-w)+(-6426)*g+(10005)*i+(2)*v+(6429)*d+1094*(fund+2*dp))
  (plain:0<=7*k+8*(2*t+y)-4*y-2*(g-w)-7*g+20*i-1*b-19*v+7*d)
  (pay:64*(db:ℤ)+40*dp<=20*k+20*(2*t+y)+(-9)*y+(-4)*(g-w)+(-20)*g+41*i+(-63)*v+20*d)
  (variation:0<=39*k+39*(2*t+y)-77*y-7*(g-w)-36*g+100*i-100*v+39*d+65*b):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;right
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr newL9x463
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr newL9x845
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨?_,?_⟩
 .have cv:=Int.cast_le (R:=ℚ).mpr addL664
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨lo,?_,?_,?_⟩
 .have h:=Int.cast_le (R:=ℚ).mpr plain
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr variation
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
theorem sum_ll (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1<=l) (lj:l+3<=j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r:=by
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 by_cases h:l=1
 .right
  intro cut pole T₀ tn cn pn moved
  left
  let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
           terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
  have ac:=account data input j J e Jn en gPow dPow df₂ S (by
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=uABF cn S (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
  have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
  have small:32<=yDegree (terminalCoordinates A B r):=by
   have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
   have pw:(2:ℚ)^4<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw]
  have bound:(2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))<=-2:=by
   have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))<=-1:=by
    rw[ucW _ S Finset.subset_union_right]
    exact utG fn df
   rw[h,pow_one]
   omega
  have plain:=Finset.sum_le_sum (s:=S) (fun x _=>uCG3 (hp x) (by omega) hl lj h)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at plain
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVw (uCcW lj h) hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gL9x463:=longRate77x9x463good (l:=l) lj (by omega)
  have pL9x463:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l longRate77x9x463 0 gL9x463 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x463,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pL9x463
  have gL9x845:=longRate77x9x845good (l:=l) lj (by omega)
  have pL9x845:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l longRate77x9x845 1 gL9x845 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x845,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pL9x845
  have gdL664:=T75gL664 (l:=l) lj (by omega)
  have payL664:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75L664 1094 gdL664 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L664,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL664
  have refund75:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have variation:=Finset.sum_le_sum (s:=S) (fun x _ =>
   h2VariationRow (hp x) lj h (u26 data input x) (uAB1 data input x))
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum] at variation
  exact uCcV ac bound small refund75 pL9x463 pL9x845 payL664 plain paid variation
 right
 by_cases special:l=6/\yDegree (terminalCoordinates A B r)=1024
 .obtain ⟨rfl,gap⟩:=special
  exact uCYn data input j J e Jn en gPow dPow df₂ lj f df hf gap
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have cs:=uABF cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have bound (w:ℤ) (hw:w<=(2:ℤ)^l) :
   (2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))<=-w:=by
  have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))<=-1:=by
   rw[ucW _ S Finset.subset_union_right]
   exact utG fn df
  have u:=mul_le_mul_of_nonneg_left logdeg (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have two:2<=l:=by omega
 have h2:(2:ℤ)^2<=2^l:=pow_le_pow_right₀ (by decide) two
 have small:64<=yDegree (terminalCoordinates A B r):=by
  have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
  have pw:(2:ℚ)^5<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l<=3
 .have gd:=uCVm lj two hs
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU9 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVn lj two hs
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVA gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
  have gd73:=uCVo lj two hs
  have limit73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVB gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVB,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at limit73
  have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  rcases (show l=2\/l=3 by omega) with atS|atS
  .have gd72:=uCVp lj two atS
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAVC 0 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAVC,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gd740:=uA8S (l:=l) lj (by omega)
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAA9 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
   have gd741:=uA8T (l:=l) lj (by omega)
   have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uABA 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay741
   have gd742:=uCVR (l:=l) lj atS
   have pay742:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUs 1 gd742 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUs,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay742
   have gL9x196:=longRate77x9x196good (l:=l) lj (by omega)
   have pL9x196:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate77x9x196 0 gL9x196 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate77x9x196,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pL9x196
   have gdL83:=T75gL83 (l:=l) lj (by omega)
   have payL83:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L83 0 gdL83 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L83,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL83
   have gdL411:=T75gL411 (l:=l) lj (by omega)
   have payL411:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc75 data input cut pole T₀ (moved data) j l T75L411 1000 gdL411 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L411,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL411
   have goodL:=T75gL76 (l:=l) lj atS
   have payL:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc75 data input cut pole T₀ (moved data) j l T75L76 22 goodL hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L76,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL
   exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inl ⟨payL411,pL9x196,payL83,pay742,extra72,payL⟩) pay740 pay741
  have gd72:=uCVq lj two atS
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAVD 4 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVD,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
  have gd740:=uA8S (l:=l) lj (by omega)
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAA9 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
  have gd741:=uA8T (l:=l) lj (by omega)
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uABA 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay741
  have gdL118:=T75gL118 (l:=l) lj (by omega)
  have payL118:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L118 0 gdL118 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L118,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL118
  have gdL121:=T75gL121 (l:=l) lj (by omega)
  have payL121:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L121 0 gdL121 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L121,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL121
  have gdL449:=T75gL449 (l:=l) lj (by omega)
  have payL449:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L449 33334 gdL449 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L449,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL449
  have gL9x598:=longRate77x9x598good (l:=l) lj atS
  have pL9x598:=Finset.sum_le_sum (s:=S) (fun x _ =>
    lowSum9 data input cut pole T₀ (moved data) j l longRate77x9x598 1 gL9x598 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x598,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pL9x598
  have goodM:=T75gM76B (l:=l) lj atS
  have payM:=Finset.sum_le_sum (s:=S) (fun x _ =>
    lowSum9B data input cut pole T₀ (moved data) j l T75M76 (-25000) 521 goodM hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75M76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payM
  exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inr ⟨bound 8 (by rw[atS];decide),pL9x598,payL118,payL121,payL449,extra72,by linarith only [payM]⟩) pay740 pay741
 have late:4<=l:=by omega
 have h4:(2:ℤ)^4<=2^l:=pow_le_pow_right₀ (by decide) late
 have wide (h:4096<=yDegree (terminalCoordinates A B r)):uwU (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole):=by
  have gd:=uCVb lj two late
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU0 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVc lj two late
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU1 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU1,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVd lj two late
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU2 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU2,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj late
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay73
  have gd740:=uCVU (l:=l) lj late
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUv 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUv,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
  have gd741:=uCVV (l:=l) lj late
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUw 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay741
  have gL9x807:=longRate77x9x807good (l:=l) lj (by omega)
  have pL9x807:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l longRate77x9x807 2 gL9x807 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x807,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pL9x807
  have gdL299:=T75gL299 (l:=l) lj (by omega)
  have payL299:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L299 0 gdL299 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L299,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL299
  have gdL302:=T75gL302 (l:=l) lj (by omega)
  have payL302:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L302 0 gdL302 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L302,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL302
  have goodR:=T75gR76 (l:=l) lj late
  have payR:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75R76 652 goodR hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75R76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payR
  have goodR78:=T78gR (l:=l) lj late
  have payR78:=Finset.sum_le_sum (s:=S) (fun x _ =>
    lowSum9 data input cut pole T₀ (moved data) j l T78R 97 goodR78 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T78R,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payR78
  exact uCVa ac (bound 16 h4) h paid uju extra72 refund73 pay73 pay740 pay741 pL9x807 payL299 payL302 payR payR78
 by_cases at4:l=4
 .rcases uBj7 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  .have gd:=uCVX lj two at4
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUx gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUx,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVY lj two at4
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUy gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUy,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVZ lj two at4
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUz 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUz,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVS lj at4
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUt 2 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUt,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
   have gL9x638:=longRate77x9x638good (l:=l) lj (by omega)
   have pL9x638:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate77x9x638 2 gL9x638 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate77x9x638,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pL9x638
   have gdL485:=T75gL485 (l:=l) lj (by omega)
   have payL485:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L485 909 gdL485 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L485,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL485
   have goodN78:=T78gN (l:=l) lj at4
   have payN78:=Finset.sum_le_sum (s:=S) (fun x _ =>
     lowSum9 data input cut pole T₀ (moved data) j l T78N 32 goodN78 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T78N,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payN78
   exact uCVW ac (bound 16 h4) lo mass paid uju refund72 extra72 pay740 pL9x638 payL485 payN78
  exact wide up
 have h5:(2:ℤ)^5<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 .rcases uBj8 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  .have gd:=uCVj lj two at5
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU6 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU6,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVk lj two at5
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU7 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU7,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVl lj two at5
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU8 5 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU8,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gdL183:=T75gL183 (l:=l) lj (by omega)
   have payL183:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L183 0 gdL183 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L183,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL183
   have gdL192:=T75gL192 (l:=l) lj (by omega)
   have payL192:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L192 0 gdL192 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L192,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL192
   exact uCVi ac (bound 32 h5) lo mass paid uju refund72 extra72 payL183 payL192
  exact wide up
 have h6:(2:ℤ)^6<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 .rcases uAsr (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨gap,hm⟩|⟨lo,hi,mass⟩|up
  .exact (special ⟨at6,gap⟩).elim
  .have gd:=uCVf lj two at6
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU3 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU3,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVg lj two at6
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU4 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU4,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVh lj two at6
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU5 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU5,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVT lj at6
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUu 4 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUu,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay740
   have gdL228:=T75gL228 (l:=l) lj (by omega)
   have payL228:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L228 0 gdL228 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L228,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL228
   have gL9x349:=longRate77x9x349good (l:=l) lj (by omega)
   have pL9x349:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate77x9x349 0 gL9x349 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate77x9x349,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pL9x349
   have gdL556:=T75gL556 (l:=l) lj (by omega)
   have payL556:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L556 1135 gdL556 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L556,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payL556
   exact uCVe ac (bound 64 h6) lo mass paid uju refund72 extra72 pay740 payL228 pL9x349 payL556
  exact wide up
 have h7:(2:ℤ)^7<=2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases uBj4 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,mass⟩|up
 .have at7:l=7:=by
   have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
   by_contra h
   have pw:(2:ℚ)^11<=2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=uCVs lj two at7
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVE gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVE,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVt lj two at7
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVF gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVF,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVu lj two at7
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVG gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVG,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)<=(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj (by omega)
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at pay73
  have goodQ:=T75gQ76 (l:=l) lj at7
  have payQ:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75Q76 11 goodQ hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75Q76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,cs,ps] at payQ
  exact uCVr ac (bound 128 h7) lo.ge mass paid uju extra72 refund73 pay73 payQ
 exact wide up
end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
