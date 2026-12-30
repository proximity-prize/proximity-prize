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
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0xa0d103240b0826407180e2033006200b000
private def _h1:=0x60ea03840d103260b8820203880c8018804
private def _h2:=0x181d0c0ca0060202c0414080704028180e0c061202050048800
private def _h3:=0x300f8381e0583422065200c010160382806040080701c0c090140301c22030140109000
private def _h4:=0x203e1c1d0c0ca0060202c040f060704028180e0c061402050049000
private def _h5:=0x40f103240b082a4070816603880ca023006200b000
private def _h6:=0xc0b902c2098824208901c603b008c018802
private def _h7:=0x183a40e183420c882a205080e8018804
private def _h8:=0x90343032082c2028102630202010480eb00618028800
private def _h9:=0x9040283c082e282830262810480a3808
private def _ha:=0x50841040501f0a0f2006c403404170a0904030080c
private def _hb:=0x3c084380e3001b0a0320105c1e0b050100c0180e01490020a00132000
private def _hc:=0x4805062094140c81817118280a040480488c080780e3101486020780302802
private def _hd:=0x24050301507052441385834080c8382a0c09020200e070901406038880c0a0089000
private def _he:=0x8040103e803a083808346030402e102c202810220812080a18022000
private def _hf:=0x4040103e103c803a0838303608346030102e102c10240810200c18025000
private def _hg:=0x10080303ec01d060e030685830181608090204440163406080201004c000
private def _hh:=0x4040103e803a083838360834102c102418201816280c
private def _hi:=0x40483046103c103ae036082cc02410222020481e081a201830028800
private def _hj:=0x40483046183c183ae8365026e0243020281e301810103802c800
private def _hk:=0xc090203c101d580d840548026a01210080103c201c200c04040a0053000
private def _hl:=0x81e2836206900c8c16382a6044808080e2018402080288014800
private def _hm:=0xe0133404a140f1203a140d14032140a8a02002078501c28060e01628041a00e1400a3000
private def _hn:=0x8121046812883c20e982660890204062010403a0062012000
private def _ho:=0x2048208c412841e083ac064408100f1018101c2028c014800
private def _hp:=0x481314090504610250a0f05075e0321c1314080203c5018240b04038f0056800
private def _hq:=0x3004c140f0503a500c8502a68098a02002078501c28060c01428040800a1400a8000
private def _hr:=0x41e5036106840a8c1318222040207080c0812202040290040802
private def _hs:=0x804c08501046704a083c0836102a28241020101c101820161010380e08024800
private def _ht:=0x1825083c107020c081508242040207080c1010301c60204015000
private def _hu:=0x304a103c10384030102a402610222020081e101c20182010180e10028000
private def _hv:=0x1004a140f05038500c0502a48098402228080081e14070a01828040800e1400a8000
private def _hw:=0x9044283a0832282c3028480e380c28082806
private def _hx:=0x20263044106020b080b0814301c60304042806
private def _hy:=0xe02668121208c2842141e780e81064282e28100a078a034701828093404140102802
private def _hz:=0xc04c285090440832282c30162814480e380c
private def _hA:=0x485040a441298220842107c80c0810101a301ca0310031802
private def _hB:=0x802608149208808420c200a0e81070202e301504080103c101a200c1204030046000
private def _hC:=0x2018300bc304a0c210c0e83070383004160c0804030081418092001830048800
private def _hD:=0x3019280c0304a0c21180e83070103014160c08860345016140a12048800c8000
private def _hE:=0x301809084d040241c480d87064882c4810120792034301648090803090052800
private def _hF:=0x680d9301802825028422307c0a0e82019028302305814080280d130160a02468038b80602802
private def _hG:=0x182404110607a6034e018380b060506024d8100407060301014300838035c010e0055000
private def _hH:=0x4805009098121280c220282e12058680a02411090205103c12070240a230122d02058028b40125000
private def _hI:=0x815284440d9828c0918122041806e010802
private def _hJ:=0x902a04052020980412970220903435058380a0a012010220203804068080a0e012010201802a800200802
private def _hK:=0x300ac084c04251611080600828041104080903c081c040d0c0601028181214080c02850046800
private def _hL:=0x3817b005602130084a06110102a10098082204080481e02070081a1806008140a040700e0a0086800
private def _hM:=0x200ac904e0c2606128b05870280c110c081b03c181c0c0d080583028a0123c0828010f004e000
private def _hN:=0xc0bca170c22082e20504049806200a
private def _hO:=0x2000ac2a05c1b02a030148060980304a0d81a0080b837058030220180e00c068400300301400c080380284000801802
private def _hP:=0x40a9417881b182860486048408280c50146019c020802
private def _hQ:=0x2200ac3e05e0142600a1283208834030008170140a82404c028220281005a078050380281a1100c00a0503e01c41000
private def _hR:=0x2c0a8205814260a129606d803098144809050445020b40f0a0705034281490083c02a40050000
private def _hS:=0x240321a0620609c4014008260104a01090020a85013010220404024078480c01812090203403824010e000
private def _hT:=0x680cc14052980320781380a0980504a014240680d849050050221680f0140684c02c2481211c08008010470041f000
private def _hU:=0xe00682e066100521804e0404c0404a02048170342482c040220d01e0401a1c018068103c0040680236000
private def _hV:=0x100686029481386098304a0c24340b170503022d80f0c068402cb8126c0858011b005d000
private def _hW:=0x1c06a1c13b2060c0140304c0c128184804110c8280c08860206c07928126e041900e68011b802
private def _hX:=0x2d06a9001902484e1e4180500500141300504a00a1208c03000c0b80a02a0140880a0200b4078480180f20387a800
private def _hY:=0x18064900500904c0904a048483f8300582e1682c2d82809022120205101e03018288102b00a288024c000
private def _hZ:=0x306c8064082c082810160812180c180a08062804
private def _h00:=0xc00dc241304825048480b05c5a0b16c14090222404144078180d3f81251020ac02944014c000
private def _h01:=0x40056020980412804240d04414060020a80811020201203c04068400c01812090201802824010e000
private def _h02:=0x906c142e60190105c2828180b0a0489018380a
private def _h03:=0x1d05c80320c1306094184868162e0a060446020d80f0c068402d18126c084802ac008d802
private def _h04:=0x906cc0320a1705060082e14140c0589018380a
private def _h05:=0x606cf02c0c13060941848c418100ba5050302230106c0786034d81018071c029b0056000
private def _h06:=0x4c05c600ac241304825048487f060160b8b4162d8281204448082880f0901a0c02ca2041580528802
private def _h07:=0xa0b48151c2c1036306060a181208105018a028c030802
private def _h08:=0x9816900540c130304a061208036420c0a82804098302218081b01e0c06918104c038d0064600ab000
private def _h09:=0x2c00ac460542602c01013008094020481181a0ba0b0100540402204010004078080342c01800408060028010043e000
private def _h0a:=0x8014160580c130304a061211830340b0b8280c08860206c078101a36041200a36009d000
private def _h0b:=0x3072b00ac241c0e82f0104c02094021209c190202a1104c0408810100901e020342c06074071b800
private def _h0c:=0x49072cc01580b0700101300404a0081203903203a0b80802a014098040220200802401e010068660180320400c802
private def _h0d:=0x1a06a10050880561905c0104c0104a008480c82801022020200901e110160e812118100600a2a00411802
private def _h0e:=0x7c27241aa60c500500826041281090902c2014040884040901e30092603100092800
private def _h0f:=0x481984052881d1704e04130104a021209034460b0382804088101a0e049100ca8010a000
private def _h0g:=0x80141d05c0c130304a06120d02c2e0a0302218081b01e04069181236041200a58010d802
private def _h0h:=0x44396416240bc104c082502121208858301c140c09820442020480f04069201db800
private def _h0i:=0x2044508140f8c1e18346058409080f10141020a0310030804
private def _h0j:=0x804420426040203e103a683618349030402e4022401c101a100cc0021800
private def _h0k:=0x1411a0221042207820e9c19202e4058808900e081a50208022c033802
private def _h0l:=0x2090a1188213040207c20e8c1948301048808040f081a102820330014000
private def _h0m:=0x80950121820103e1074a0db4194830405ca0a1011201c103420330014000
private def _h0n:=0x208480f041d0834206420c0416202010344040c045002
private def _h0o:=0x9044283e08382832302c2814480e380c
private def _h0p:=0x40522028681298080083c141a120c0405c282a1012080781038681a30080e028c0044000
private def _h0q:=0x81490252040107820c841808284044207040d10122020a02a8012000
private def _h0r:=0x1600e1b2036d900d0008321f80c03f02e25c0b02902a702098290221ac078d900c2d600887800
private def _h0s:=0xb0038d900680040c87a81807e02e2170581480a9b98130520222b403c00e048d9004167802
private def _h0t:=0x30c0e858038d900d0008320fc0b82902a3120982902212e0783f012186030778081da00848800
private def _h0u:=0x58038d900d0008320fc0b8c302c0a40a84a0260a4088ad01e0fc048d90081ea01876802
private def _h0v:=0xdd8139b804c00a120500424ec100d9034c0e0b1bb026334089bb02087a071bb0169fc04939806432009d5800
private def _h0w:=0x5204e5804c00848d48423f040a20380b034c48302902e5982c290242901e6c81c3f012768023d800
private def _h0x:=0x8e4058ae80560050482760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d400255a000
private def _h0y:=0xcec0580050484630422760401b803657403247903002d82a1b802819a02243d01c33b0183430123d400255a000
private def _h0z:=0xb305e5805c008483f0461004284032c782c290226c81cad012f38060880242800
private def _h0A:=0x520b8dc05a008241f811a0a084438367281852e0a887050520226c80e29c049880049f800
private def _h0B:=0x5705e2c02e0021207e08cee04220c194820c085054290223640e0a00491b004c7800
private def _h0C:=0xa920585df05e2d805c004848237046df2842020036fc483009882a0200281710223d081c2a481a66180288b800
private def _h0D:=0x2b41694e0a108062004241d0118580843f040e041f10e0b058050290223640e2100416b0055d800
private def _h0E:=0x358178a40a852058d90310021219208c3f0401601b0a40b858050290241480f1b207029034aa0126c80839e0181700409800
private def _h0F:=0x34305e9aa0582d806200284821e04613b0408c283e0dc03604082a0dc0280cd02221e81c26a81a16c01038b80244e800
private def _h0G:=0x7541797d8642901533b062058128010480521187e04010e0d85202e1600a052024148078d901c5a20499d81088401802802
private def _h0H:=0x55056008482c0463f040598361a8304382c2c028290226c81c538122a8105800862002b5000
private def _h0I:=0x5705e5805c008483f046ee03e41832328304282a290226c81c280128d802c7800
private def _h0J:=0x5b050200625b84a008483f0402c036a00328b82c2c028290226c81c81012100104380634802
private def _h0K:=0x8106029c14137062a4a128008480fc1002c0360520c88b8300b00a0290221b20709b8104d4020b5802
private def _h0L:=0x15d0c1d884a00c242f41010806d7483235c1826e0a9080507b022a2c0e3ea049d801126002
private def _h0M:=0x360056ff60583f40600670500018480bd04008403607802a08402807b02214581c3fd81a0c70121b000e225808159802
private def _h0N:=0x2091050443f0213760d855068e50306e0161600a0a4044d901c2c00a29c049880050d800
private def _h0O:=0x574178018482f4113a603c2100d9748321ae0c09b82a2100a07b0225160704c01275200b06800
private def _h0P:=0xcec0bc0080481f80224a980f058006c6240320b7018026e0a858005029002236400e07f40492b6004fbb000
private def _h0Q:=0x105e10b90160828083410544068408080a
private def _h0R:=0x1660c05805e840280021207e08c4382c148111b20715a024840103a0053ce0181100442800
private def _h0S:=0x3430601b805e58a05804004a00284813b0467d88400ad0388c28300cd02221e81c16281a02000e38b8024ad800
private def _h0T:=0x2d82a148162c00a05b84c004240fc0f8580682c02a148111b20702903481012580082800288700c34802
private def _h0U:=0x204188a7054148161600500021227e0460fc0f82c0342800c02c02a0a40886c81c052068b0010482020b5802
private def _h0V:=0x7d4151c302c0220640030902f410ade02002903816c06c2100d04201507b02228b03838606934c04220802
private def _h0W:=0xd901b20406e224130aa04a0021203f03e0b60d82c0340b00a829022204068538121540404500a10e01862002
private def _h0X:=0x1e8401b1458037001204803fa08c20e410046e01f021e838080d06c08240c831801505c402214580342ef80486e40010b0b000
private def _h0Y:=0x51601b80240901fd04641c82023700f843d07040683610481918c00a8b88044f4201c28b00c2ef8049b90004b0b000
private def _h0Z:=0x54e0f3b12043065982448e0365ab5e1248160508b449c030802538039121434365f6c4860d0d97d512543dfc453049a0f7f114c1240094e00e44870ac47b4a12004a3b685c48a1efe229812805b92b94049d
private def _h10:=0x101041d0307061c02240219020e05020100032b052a04290a27
private def _h11:=0x483d0c7b83860365ab59121023a1fecc48bf431ee0e901167752449bf431ee0e67d0c7b838e0121e3bf12080748901448009a7ec8912ac18e66ee44aa01e863dc12a4063400984a80243c77e129c15383cec4ac
private def _h12:=0xcdfe610120414801bd4670449d04c4f9a61218306598244870736735512700ff9e67c4a415c1526d126c0ff9e67c49903fe799f123857ea68a448009a7ec7d12304c4f9a744aa07fcf33e12a41f0402f84a8
private def _h13:=0x54e0f3b12040c800b725728486178bbd34122c09c5e5c44900a31020b127c09c5e5c448d0a9c1e6a126c09c5e5c44980c196609120c2b11ed284800d0d97ea1230a31020b04aa04e2f2e212a4129c01c84a8120a7b0712b060cb30484ab
private def _h14:=0x121e3ca048102d714b212680c80094e00e448a02dc95ca1218094e00e44a10ff9e6681210226d09e448b03fe7997124004878fac49c03fe79971234243c791049b03fe7997126027f7ecdc48007fcf32e12a43d84608c4ad
private def _h15:=0x11677534481073805401268088007a18f7048602717971121c0ff9e67c484698a320e2c0858573c49c07fe25571200190904ac48c08b3ba9212ac0c6801304a8
private def _h16:=0x90f1df8481012051fc124408800634009848a01e863dc12181cd9cd544a10365ab59121c230785b848b042c2b9e124010b0ae7848d04878ef4126c10b0ae78498018d0026122017a03e20480054e0f43123021615cf04a6
private def _h17:=0x6399bb9120414801f65e3f048a04c4f9a612181f65e3f04a120af4ab512104e903e6c48b094e1b0f124025386c3c48d0c73375e126c25386c3c4989028fe0e0c3d513f484801d9acb821230048147f04a907f1f13a12a04a70d8784a6
private def _h18:=0x18e66ee44a50120f431ee0e180d96ad6448402aee3fa122fd0c7b83a40459dd49126fd0c7b8399f431ee0e3804878efc48201d22405120007a18f704a9018d002612a0090f1df84a7054e0f3b12b83f8621084ab
private def _h19:=0x15383cec48104fce32c124c0c600b7257284870d0d97db122009c5e5c44850581422d12300b725740494f431d20e082b11ed284800f0d01e863a41288129c01c84a1
private def _h1a:=0x10101130415010501030100032502220327
private def _h1b:=0x1010113031f071501050103010002220328
private def _h1c:=0x118f431ee0e1c11677524488f431ee0e1006eac82848cf431f00e50085856bc48201d22405120015383d0048d042c2b5e129815383cec4a5018d002612841cb736a44a7
private def _h1d:=0x101031f0105010c01030100032402220827
private def _h1e:=0x337f983120425322358493011803f766591257d0c7b8387021615b41264090f1e544900365ab59125c1167752448e0243c795124415ef0474483050a1d8812002bde08e84a60459dd4e1290063400984a108b3ba921280365ab5904a7
private def _h1f:=0x21615af12040f431ee4493f431cd0e7c0461902358395f431ee0e1c116775244880121e3c11217d0c7c039603e839b41203d0c7483a4018d002612840f431f004a7
private def _h1g:=0x121e3bf12040463d0c7b8387c6801f0e640d96ad6448803d0c7b91230b6c744390f431f00e38b6c74439102f407c412000b7257cc48d01e863fe129a40a3f83a5018d0026128407a18f804a0
private def _h1h:=0x54e0f3b12040c600b7257284870c196609122005f51e7c4850b72572b1233d0c74839001e863fe1253d0c74838ef431d20e442b11ed28480f431e10e3417c453f84a504a70072128407a18e904a0
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqe47_0:_F:=(_le (_a (_s (_m 4 _v11) (_m 3 _v4)) _v0) (_s (_m 2 _v5) _v2))
private abbrev _cqe47_1:_F:=(_le (_s _v3 _v1) (_m 2 _v14))
private abbrev _cqe47_2:_F:=(_le (_m 2 _v14) (_s _v3 _v1))
private abbrev _cqe47_3:_F:=(_le _v6 (_a (_m 2 _v13) (_n 1)))
private abbrev _cqe47_4:_F:=(_le _v7 (_a (_m 8 _v12) (_n 4)))
private abbrev _cqe47_5:_F:=(_al (_le (_s (_a _v6 (_m 2 _v7)) (_m 2 _v2)) _v5) (_le (_s _v3 (_m 2 _v2)) (_m 2 _v5)))
private abbrev _cqe47_6:_F:=(_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 _v4)) (_m 30548997 _v0)) (_m (-149454771) _v11)) (_m 72998221 _v5)) (_m 54000008 _v3)) (_m 18998218 _v1)) (_m (-16003566) _v2)) (_m (-72998215) _v7)) (_m 13008915 (_m 2 _v13))) (_m 72998217 _v10)) (_m 16003566 (_m 8 _v12))) (_m 45016047 _v1)) (_n 0))
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
namespace FP2tw78x40
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 5))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3))))) (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8)))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))) (.leaf (.le (.num 0) (.add (.var 9) (.num (2)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.var 5)) (.mulL (-1) (.var 6))) (.var 9)) (.mulL (-4) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.mulL (4) (.var 10))) (.num (3))))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.mulL (-1) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-8) (.var 0)) (.mulL (2) (.var 1))) (.mulL (3) (.var 2))) (.mulL (-3) (.var 3))) (.mulL (-1) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.var 7)) (.mulL (-1) (.var 9))) (.num (-1))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (-1)))) (.le (.num 0) (.var 10))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 14 (.sum 16 11 0xc01c201a3818201630142010180a1806500428025800) (.step 7 (.sum 17 10 0x20038401a080b10048301c180c180522020a0049800) (.sum 17 10 0x20038401a200b10048301c300a380406018a004b000)))
  h (by decide +kernel)
end FP2tw78x40
namespace FP2tw78x41
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 10)))))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-8) (.var 11)))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 11))) (.num (4))))) (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 12))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 12))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6))))))) (.branch 15 (.leaf (.le (.num 0) (.add (.var 9) (.num (2))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.var 5)) (.mulL (-1) (.var 6))) (.var 9)) (.mulL (-4) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.mulL (4) (.var 13))) (.num (3)))))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-1) (.var 7)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-8) (.var 0)) (.mulL (2) (.var 1))) (.mulL (3) (.var 2))) (.mulL (-3) (.var 3))) (.mulL (-1) (.var 4))) (.mulL (3) (.var 5))) (.var 6)) (.var 7)) (.mulL (-1) (.var 9))) (.num (-1)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 11))) (.le (.num 0) (.add (.var 11) (.num (-1))))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (1)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1))))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))))) (.branch 31 (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2))))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-2)))) (.le (.num 0) (.add (.var 13) (.num (1)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (3)))) (.le (.num 0) (.add (.var 10) (.num (-4)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (2)))) (.le (.num 0) (.add (.var 10) (.num (-3))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 13 (.step 19 (.step 23 (.step 24 (.step 25 (.sum 13 5 0x10324122089014808) (.step 26 (.sum 14 10 _h0) (.step 27 (.sum 15 8 0x506cc0b8811081a1020403a0031004) (.step 28 (.step 29 (.sum 14 10 _h1) (.step 20 (.sum 17 12 _h2) (.step 21 (.sum 17 12 (_x0 _h2 120 0x1)) (.step 30 (.step 31 (.sum 19 15 _h3) (.sum 17 13 _h4)) (.sum 14 12 _h5))))) (.sum 17 12 0x801c220d90060402c200f0606820281810180740020a0052000))))) (.step 32 (.sum 15 6 0x8204030104820484050808) (.sum 14 10 (_x0 _h5 85 0x207881900d8c033074c05)))) (.sum 14 10 _h6)) (.sum 15 11 0xa0b1413382250382068408380ef011a018c015800)) (.step 19 (.step 23 (.step 24 (.step 25 (.sum 13 5 0x10324122089014808) (.step 26 (.sum 14 10 _h0) (.step 33 (.step 27 (.sum 14 10 0x40d904260b8826408880e20288088018804) (.step 28 (.step 29 (.sum 14 10 _h1) (.step 20 (.sum 17 12 _h2) (.step 30 (.step 31 (.sum 19 15 _h3) (.sum 17 13 _h4)) (.step 21 (.sum 17 12 (_x0 _h2 120 0x1)) (.sum 14 12 _h5))))) (.sum 16 12 0x803850363042202c18261022201e180e180a980828029000))) (.sum 17 12 0x3821600c06058301c040d0c050801c380c2c041c0184004a000)))) (.step 32 (.sum 15 6 0x8204030104820484050808) (.sum 14 10 (_x0 _h5 85 0x207881900d8c033074c05)))) (.sum 14 10 _h6)) (.sum 16 10 0x302c38264022301c081a400e9008700620026800)))
  h (by decide +kernel)
end FP2tw78x41
namespace FP2tw78x42
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1)))))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-8) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 9)) (.var 10)) (.num (3))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 5)) (.var 7)) (.mulL (-1) (.var 9))) (.num (-1)))) (.le (.num 0) (.add (.add (.var 5) (.mulL (-1) (.var 7))) (.var 10))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 5)) (.var 7)) (.mulL (-1) (.var 9))) (.num (-5)))) (.le (.num 0) (.add (.add (.add (.var 5) (.mulL (-1) (.var 7))) (.var 10)) (.num (4)))))) (.leaf (.le (.num 0) (.add (.var 5) (.var 10))))) (.branch 19 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8))) (.var 9))) (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7))) (.mulL (2) (.var 9)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2))))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-8) (.var 0)) (.mulL (2) (.var 1))) (.mulL (3) (.var 2))) (.mulL (-3) (.var 3))) (.mulL (-1) (.var 4))) (.mulL (3) (.var 5))) (.var 6)) (.var 7)) (.mulL (-1) (.var 10))) (.num (-1))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1))))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 12))) (.le (.num 0) (.add (.var 12) (.num (-1)))))))) (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (1)))) (.le (.num 0) (.add (.var 11) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2))))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 11))) (.le (.num 0) (.add (.var 11) (.num (-1)))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 3))) (.le (.num 0) (.add (.var 3) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 22 (.step 25 (.sum 16 12 0x80322830202c082818240822201c20164014880610027000) (.step 26 (.step 27 (.step 15 (.step 28 (.sum 15 12 0xa07060d0c16102830486078c0b0814501840290030804) (.step 29 (.sum 14 9 _h7) (.sum 17 12 0x1c1d0c0e2006c2030041408088403418140c071a02850049000))) (.step 30 (.step 31 (.step 32 (.sum 13 4 0x820204101880a) (.sum 14 9 (_x0 _h7 99 0x10f4403))) (.sum 16 13 0x583e503c2030202c28282024201c20161814280c880a28029000)) (.sum 15 10 0x201e18301054607900a200e8014e0188015000))) (.sum 16 13 0xc0362830202c08280822201c181820164014800a880610027000)) (.sum 16 12 0x70342830202c082818240822201c20164014800a88061002))) (.step 15 (.step 26 (.step 31 (.sum 14 9 0x183e80d082c20a901e20510088018804) (.step 16 (.sum 14 10 0x60c202c20aa8206072014802b806400b000) (.step 25 (.sum 14 8 0xe0ca03e20c08286098820400b000) (.step 28 (.sum 13 6 0x207083241a20b203c80c) (.step 29 (.sum 14 9 (_x0 _h7 71 0x200c803)) (.sum 16 10 0x383a30382030082820201814180e680a28029000)))))) (.sum 14 10 0xc0d183080b082aa07981c805200ae019002)) (.step 26 (.step 25 (.sum 16 9 0x803220300828201e18143812181028025800) (.step 32 (.sum 13 4 0x820204101880a) (.step 31 (.sum 14 9 (_x0 _h7 71 0x803c200c803)) (.step 23 (.sum 14 8 0x80f883060b8828207a00a400b000) (.sum 16 9 0x383e2030182e0828201e1814800a28029000))))) (.sum 15 9 0x5034306020a8c0f201440218029c031002))))
  h (by decide +kernel)
end FP2tw78x42
namespace FP2tw78x43
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1)))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 10)))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.branch 9 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 12))))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 12))))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-8) (.var 11)))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 11))) (.num (4))))) (.branch 14 (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1)))))))) (.branch 18 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.var 9) (.num (2))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.var 5)) (.mulL (-1) (.var 6))) (.var 9)) (.mulL (-4) (.var 14))))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.mulL (4) (.var 14))) (.num (3))))) (.branch 20 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))))))) (.branch 32 (.branch 26 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6)))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (5) (.var 0)) (.mulL (4) (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL (4) (.var 7))) (.num (2))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-8) (.var 0)) (.mulL (2) (.var 1))) (.mulL (3) (.var 2))) (.mulL (-3) (.var 3))) (.mulL (-1) (.var 4))) (.mulL (3) (.var 5))) (.var 6)) (.var 7)) (.mulL (-1) (.var 9))) (.num (-1)))))))) (.branch 29 (.branch 27 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 11))) (.le (.num 0) (.add (.var 11) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (1)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-2)))) (.le (.num 0) (.add (.var 14) (.num (1)))))))))) (.branch 37 (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 10))) (.le (.num 0) (.add (.var 10) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (3)))) (.le (.num 0) (.add (.var 3) (.num (-4))))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2)))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-1)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2))))))))) (.branch 40 (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (3)))) (.le (.num 0) (.add (.var 10) (.num (-4)))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (4)))) (.le (.num 0) (.add (.var 3) (.num (-5)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (2)))) (.le (.num 0) (.add (.var 10) (.num (-3)))))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (2)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 13))) (.le (.num 0) (.add (.var 13) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-3)))) (.le (.num 0) (.add (.var 14) (.num (2))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 15 (.step 26 (.sum 16 11 _h8) (.step 27 (.step 28 (.step 29 (.step 30 (.sum 14 11 0x183c40e903820a1026204080e20288088018804) (.sum 16 11 (_x2 _h8 163 0x301 1 0x100754024801))) (.step 30 (.step 31 (.step 32 (.sum 16 8 _h9) (.step 33 (.sum 17 10 _ha) (.sum 19 12 _hb))) (.sum 16 13 0x803e503a303820321828102620221810180e180a980828029000)) (.sum 19 11 0xba0f0b81d6003614064020b820160a020180300e038e80410802))) (.step 34 (.sum 16 13 0x60448038c0361832282a1820281e1818400e400c0808b8061004) (.step 35 (.step 29 (.sum 16 13 0x603aa0468038c03620341832282418201818400e400cb8061004) (.step 36 (.step 31 (.sum 19 15 (_x0 _h3 78 0xe852032c8024d8040003c0000800020003c000080003)) (.sum 17 13 (_x0 _h4 87 0x500018003c003c001e0003))) (.sum 14 12 (_x0 _h5 86 0x74002801e000803c003)))) (.sum 17 12 0x802322111006c403220110607820301810180740020a0052000)))) (.step 37 (.step 38 (.sum 17 13 0x384c1025700d8306428280c100e0585020400e080516021700c1004) (.step 39 (.sum 18 13 0x1004e061324036020c8302c0a0a008201205828102002898082a0181002) (.step 24 (.step 40 (.step 41 (.step 42 (.sum 17 15 0x1815080a520504027100d0106418301015060901040201c240a1003020043000) (.sum 14 10 0x8152050813083260c08222052008400b000)) (.sum 14 12 (_x0 _h5 86 0x6e01f001e000803c003))) (.sum 19 13 _hc)) (.step 41 (.step 42 (.step 40 (.sum 18 15 _hd) (.sum 19 13 (_x0 _hc 96 0x940f12806290105c0c81c01))) (.sum 16 13 0x6054484c104a20321030102818220820180e080a800828029000)) (.sum 14 12 (_x0 _h5 86 0x6e01f001e000803c003)))))) (.sum 14 11 (_x0 _h5 85 0x207803c003c0010078003))))) (.step 26 (.sum 16 11 _h8) (.step 27 (.step 30 (.step 39 (.step 34 (.sum 14 11 0x1044413983c20a1026204080e20288088018804) (.step 35 (.step 28 (.step 29 (.sum 14 11 0x103a40e183c20a1026204080e20288088018804) (.step 31 (.step 32 (.sum 16 8 _h9) (.step 33 (.sum 17 10 _ha) (.sum 19 12 _hb))) (.sum 16 13 0x803e503a303820321828102620221810180e180a980828029000))) (.step 29 (.sum 14 10 (_x0 _h1 58 0xc003072203881a001)) (.step 36 (.step 31 (.sum 19 15 (_x0 _h3 78 0xe852032c8024d8040003c0000800020003c000080003)) (.sum 17 13 (_x0 _h4 87 0x500018003c003c001e0003))) (.sum 14 12 (_x0 _h5 86 0x74002801e000803c003))))) (.sum 16 13 0x80465044304e20321828102620221810180e180a980828029000))) (.sum 17 12 0x3827600d860643020040f0c060801c380c2c041c0184004a000)) (.sum 16 11 (_x2 _h8 163 0x301 1 0x100754024801))) (.step 37 (.step 30 (.step 38 (.sum 16 12 0x104c183c104a8036082810160810080e080a080820060804) (.step 39 (.sum 17 9 0x904e141e600d8105c2828180b0a04090143808) (.step 40 (.step 41 (.step 42 (.sum 18 15 (_x0 _hd 217 0x140021600d1801)) (.sum 17 13 0xa054202822130806418281411060802028181018073a020a0052000)) (.sum 14 12 (_x0 _h5 86 0x6e01f001e000803c003))) (.sum 16 9 0xc050283c904a082e282830122810480a3808)))) (.sum 16 12 0x883c80363032082c2028302010162010480e9008b0061802)) (.sum 14 11 (_x0 _h5 85 0x207803c003c0010078003))))))
  h (by decide +kernel)
end FP2tw78x43

theorem twistF2x784 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (tl:-2≤tw) (tc:-((e-u)%4)≤tw) (tn:u=0 → 0<n → 4*((e+n)/4)-e≤tw)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i):
 0 ≤ (8)*i+(-2)*b+(-3)*v+(3)*k+(1)*r+(1)*e+(-1)*w+(-1)*g+(-4)*(if 0<g then e else 0)+(1)*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 have teq:(e-u)%4=(e-(k-r+w))%4:=by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show e-u-(e-(k-r+w)) = -z by omega]
  exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr zd)
 rw [teq] at tc
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f31 : 0 ≤ tw + (2) := by clear * - tl;omega
  have f32 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc zd ord;omega
  have f34 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f36 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f37 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f46 : 0 ≤ (-8)*i + (2)*b + (3)*v + (-3)*k + (-1)*r + (-1)*e + w + g + (-1)*tw + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f47 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-1) ∨ 0 ≤ ((e-(k-r+w))/4)) := by clear * - ii;omega
  exact FP2tw78x40.cert (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 8 (.branch 6 (.leaf e) (.branch 7 (.leaf w) (.leaf g))) (.branch 9 (.leaf a) (.branch 10 (.leaf tw) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨f0,⟨f1,f5⟩⟩,⟨⟨f9,f10⟩,⟨f11,f12⟩⟩⟩,⟨⟨⟨f28,f31⟩,⟨f32,f34⟩⟩,⟨⟨f36,f37⟩,⟨f46,f47⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f16 : 0 ≤ g + (-8)*(g/8) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f31 : 0 ≤ tw + (2) := by clear * - tl;omega
  have f32 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc zd ord;omega
  have f34 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f35 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f39 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f40 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f42 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
  have f43 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
  have f45 : 0 ≤ (-8)*i + (2)*b + (3)*v + (-3)*k + (-1)*r + (3)*e + w + g + (-1)*tw + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f46 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f47 : (0 ≤ (-1)*(g/8) ∨ 0 ≤ (g/8) + (-1)) := by clear * - ii;omega
  have f48 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f49 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f50 : (0 ≤ (-1)*k + (1) ∨ 0 ≤ k + (-2)) := by clear * - ii;omega
  have f51 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-1) ∨ 0 ≤ ((e-(k-r+w))/4)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f53 : (0 ≤ (-1)*(a/2) + (1) ∨ 0 ≤ (a/2) + (-2)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-2) ∨ 0 ≤ ((e-(k-r+w))/4) + (1)) := by clear * - ii;omega
  have f55 : (0 ≤ (-1)*((r-e)/2) + (3) ∨ 0 ≤ ((r-e)/2) + (-4)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  exact FP2tw78x41.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf tw))) (.branch 12 (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 13 (.leaf (a/2)) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f6,f7⟩,⟨f8,f11⟩⟩⟩,⟨⟨⟨f12,f16⟩,⟨f17,f26⟩⟩,⟨⟨f27,f28⟩,⟨f31,⟨f32,f34⟩⟩⟩⟩⟩,⟨⟨⟨⟨f35,f39⟩,⟨f40,f42⟩⟩,⟨⟨f43,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨⟨f48,f49⟩,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,⟨f55,f56⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f16 : 0 ≤ g + (-8)*(g/8) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f35 : 0 ≤ (-1)*n + tw + (3) := by clear * - tn near;omega
  have f36 : (0 ≤ (-1)*e + g + (-1)*n + (-1) ∨ 0 ≤ e + (-1)*g + tw) := by clear * - tn near gd;omega
  have f37 : (0 ≤ (-1)*e + g + (-1)*n + (-5) ∨ 0 ≤ e + (-1)*g + tw + (4)) := by clear * - tn near gd;omega
  have f43 : 0 ≤ e + tw := by clear * - tn near en;omega
  have f47 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f50 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f51 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f52 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f57 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
  have f58 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
  have f59 : 0 ≤ (-8)*i + (2)*b + (3)*v + (-3)*k + (-1)*r + (3)*e + w + g + (-1)*tw + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f60 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f61 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*(g/8) ∨ 0 ≤ (g/8) + (-1)) := by clear * - ii;omega
  have f63 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f64 : (0 ≤ (-1)*k + (1) ∨ 0 ≤ k + (-2)) := by clear * - ii;omega
  have f65 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  have f66 : (0 ≤ (-1)*k ∨ 0 ≤ k + (-1)) := by clear * - ii;omega
  have f67 : (0 ≤ (-1)*((r-e)/2) + (-1) ∨ 0 ≤ ((r-e)/2)) := by clear * - ii;omega
  exact FP2tw78x42.cert (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf n) (.leaf tw)) (.branch 12 (.leaf ((r-e)/2)) (.leaf (g/8)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f5,f6⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f16,f17⟩,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨⟨f37,f43⟩,⟨f47,f50⟩⟩,⟨⟨f51,f52⟩,⟨f57,f58⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f61,f62⟩⟩,⟨⟨f63,f64⟩,⟨f65,⟨f66,f67⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f16 : 0 ≤ g + (-8)*(g/8) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f31 : 0 ≤ tw + (2) := by clear * - tl;omega
  have f32 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc zd ord;omega
  have f34 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f35 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f39 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f40 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f41 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f42 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f43 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f45 : 0 ≤ (-8)*i + (2)*b + (3)*v + (-3)*k + (-1)*r + (3)*e + w + g + (-1)*tw + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f46 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f47 : (0 ≤ (-1)*(g/8) ∨ 0 ≤ (g/8) + (-1)) := by clear * - ii;omega
  have f48 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f49 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f50 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f51 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-2) ∨ 0 ≤ ((e-(k-r+w))/4) + (1)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  have f53 : (0 ≤ (-1)*k + (3) ∨ 0 ≤ k + (-4)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*k + (1) ∨ 0 ≤ k + (-2)) := by clear * - ii;omega
  have f55 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-1) ∨ 0 ≤ ((e-(k-r+w))/4)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*(a/2) + (1) ∨ 0 ≤ (a/2) + (-2)) := by clear * - ii;omega
  have f57 : (0 ≤ (-1)*((r-e)/2) + (3) ∨ 0 ≤ ((r-e)/2) + (-4)) := by clear * - ii;omega
  have f58 : (0 ≤ (-1)*k + (4) ∨ 0 ≤ k + (-5)) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f60 : (0 ≤ (-1)*(g/4) + (2) ∨ 0 ≤ (g/4) + (-3)) := by clear * - ii;omega
  have f61 : (0 ≤ (-1)*(a/2) ∨ 0 ≤ (a/2) + (-1)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-3) ∨ 0 ≤ ((e-(k-r+w))/4) + (2)) := by clear * - ii;omega
  exact FP2tw78x43.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf tw) (.leaf ((r-e)/2)))) (.branch 13 (.branch 12 (.leaf (g/8)) (.leaf (g/4))) (.branch 14 (.leaf (a/2)) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f6⟩⟩⟩,⟨⟨f7,f8⟩,⟨f11,⟨f12,f14⟩⟩⟩⟩,⟨⟨⟨f15,f16⟩,⟨f17,⟨f26,f27⟩⟩⟩,⟨⟨f28,⟨f31,f32⟩⟩,⟨f34,⟨f35,f39⟩⟩⟩⟩⟩,⟨⟨⟨⟨f40,f41⟩,⟨f42,⟨f43,f45⟩⟩⟩,⟨⟨f46,⟨f47,f48⟩⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩,⟨⟨⟨f52,f53⟩,⟨f54,⟨f55,f56⟩⟩⟩,⟨⟨f57,⟨f58,f59⟩⟩,⟨f60,⟨f61,f62⟩⟩⟩⟩⟩⟩

namespace FP2tw78x30
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.add (.mulL (2) (.var 0)) (.var 4)) (.mulL (-2) (.var 6)))) (.le (.num 0) (.add (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 5))) (.mulL (-1) (.var 6))) (.var 7))))) (.leaf (.le (.num 0) (.add (.var 10) (.num (2)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.var 5)) (.mulL (-1) (.var 6))) (.var 10)) (.mulL (-4) (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.var 5)) (.mulL (-1) (.var 6))) (.mulL (-4) (.var 14))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.mulL (4) (.var 14))) (.num (3))))) (.leaf (.le (.num 0) (.var 7)))) (.branch 23 (.leaf (.le (.num 0) (.mulL (-1) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.mulL (-1) (.var 6)))))) (.branch 27 (.leaf (.le (.num 0) (.add (.var 0) (.var 9)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 3) (.num (-1)))) (.alt (.le (.num 0) (.mulL (-1) (.var 4))) (.alt (.le (.num 0) (.add (.var 4) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 6) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 9) (.num (-2)))))))))))))) (.branch 30 (.branch 29 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-16) (.var 0)) (.mulL (3) (.var 1))) (.mulL (12) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-5) (.var 4))) (.mulL (3) (.var 5))) (.mulL (4) (.var 6))) (.mulL (2) (.var 7))) (.mulL (-1) (.var 9))) (.mulL (-2) (.var 10))) (.mulL (-16) (.var 12))) (.mulL (-2) (.var 13))) (.num (-1))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (-1)))) (.le (.num 0) (.var 12))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11)))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-1)))) (.le (.num 0) (.var 14))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 29 (.sum 15 3 0x100e8415081a) (.step 30 (.sum 13 4 0x81e204901c80c) (.step 31 (.sum 13 3 0x40f9038818) (.step 32 (.step 24 (.sum 16 14 _he) (.step 16 (.step 25 (.sum 16 14 (_x2 _he 113 0x1340f 49 0x1419)) (.sum 16 14 (_x2 _he 113 0x1001040f 13 0xc340100007))) (.step 25 (.sum 18 14 0x10100503ea00e828380a0d0c0321c0c0b82c040a050221a08048160c008e800) (.sum 16 14 (_x2 _he 113 0x1001040f 13 0xc340100007))))) (.step 15 (.step 27 (.sum 16 13 0x2040103e403c803a083838360834102c08240822181630142010) (.step 27 (.step 24 (.sum 16 15 _hf) (.sum 17 14 _hg)) (.step 27 (.sum 16 14 0x6040103e603c803a08382036083408261024081e0818181630103000) (.step 27 (.sum 17 14 (_x0 _hg 138 0x20011001)) (.step 27 (.step 16 (.sum 16 11 _hh) (.sum 16 12 (_x0 (_xL _hh 16 91 0x300000007) 11 0x70003))) (.step 27 (.sum 16 16 0x4040103e303c803a083870360834502a1024301e30181810100c60081802c000) (.step 27 (.sum 17 15 0x20100607cb03cc01d060e1806c1834181608090204440162c080403040100802) (.sum 18 16 0x50100503e3c0f2803a0a0e028360c0b050240407810181c0587810140302008020094800)))))))) (.step 27 (.sum 17 15 0x20100407c903c801d040e0e06c1034101608090303c5016240802031000c2004) (.step 27 (.step 24 (.sum 16 15 _hf) (.sum 17 14 _hg)) (.step 27 (.step 24 (.sum 17 15 0x30100607cf03cc01d060e0506c183410180c0b06048081e200b1e0401004a000) (.sum 12 2 0x836830)) (.step 27 (.sum 17 14 (_x0 _hg 138 0x20011001)) (.step 27 (.step 16 (.sum 16 11 _hh) (.sum 16 12 (_x0 (_xL _hh 16 91 0x300000007) 11 0x70003))) (.step 27 (.step 24 (.sum 16 15 (_x2 _hf 156 0x4000000000007 12 0x20008083a0002081c00003)) (.sum 16 13 0x103e803a0838403608343830102c1022101e180c60081802c000)) (.step 27 (.sum 17 15 0x30100607ca03cc01d060e1806c183418160c090103c401628080a03040100802) (.step 24 (.sum 17 15 0x30100607ca03cc01d060e0306c203018160c090103c401628080a0301004b800) (.sum 17 14 (_x2 _hg 154 0x1 11 0x3)))))))))))))))
  h (by decide +kernel)
end FP2tw78x30
namespace FP2tw78x31
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1)))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11)))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 13))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 13)))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4))))) (.branch 14 (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 14))) (.num (1)))))))) (.branch 18 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 0)) (.var 4)) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 6))) (.mulL (2) (.var 7)))) (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (10) (.var 0)) (.mulL (8) (.var 4))) (.mulL (-4) (.var 5))) (.mulL (-10) (.var 6))) (.mulL (8) (.var 7))) (.num (4))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.var 10) (.num (2))))) (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))))) (.branch 19 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.branch 20 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-1) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7))))))))))) (.branch 31 (.branch 26 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8))))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1))))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.var 0) (.var 9)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 9) (.num (-2))))))))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 9) (.num (-3)))))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.var 5) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))) (.alt (.le (.num 0) (.add (.var 8) (.num (-3)))) (.le (.num 0) (.add (.var 9) (.num (-2))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-16) (.var 0)) (.mulL (3) (.var 1))) (.mulL (12) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-5) (.var 4))) (.mulL (2) (.var 5))) (.mulL (4) (.var 6))) (.mulL (2) (.var 7))) (.mulL (-1) (.var 9))) (.mulL (-2) (.var 10))) (.mulL (-16) (.var 12))) (.mulL (-2) (.var 14))) (.num (-1))))))))) (.branch 36 (.branch 33 (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-1)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3))))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (2)))) (.le (.num 0) (.add (.var 11) (.num (-3)))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 14))) (.le (.num 0) (.add (.var 14) (.num (-1))))))))) (.branch 39 (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (3)))) (.le (.num 0) (.add (.var 3) (.num (-4)))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (1)))) (.le (.num 0) (.add (.var 11) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2)))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (4)))) (.le (.num 0) (.add (.var 3) (.num (-5))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 20 (.step 27 (.sum 12 2 0x836822) (.step 27 (.sum 12 3 0x836826822) (.step 27 (.step 31 (.sum 13 3 0x40f9038812) (.step 22 (.sum 15 13 0x203e207980d881a382c305100918112020403080408014800) (.step 32 (.sum 14 13 0x204040f883c40d8834a09a822408101880420062011800) (.step 21 (.sum 16 13 0x4040203e103ce0361034482a0828c02410222020201830027800) (.step 29 (.sum 12 2 0x83a836) (.step 29 (.sum 14 14 0x20f383ac0d883420b882a809a024408902020710184040802) (.step 29 (.sum 15 14 0x1020083c3075c0d841a202a904d8090411102010384060c016000) (.step 29 (.step 33 (.step 15 (.sum 16 15 0x9042083c383a78360834302c202460221020401e081c10181010480c0802) (.step 15 (.sum 15 15 0x1410841e383a706c20d181620244044408100f081c203040414060802) (.step 34 (.sum 17 8 0x282248108a0747036281618088103c900c) (.sum 18 14 0x8c110503c700d85034140a9a02650090c02228080081e14070a018280405002)))) (.step 15 (.sum 14 14 0xc10883c20e983620d2024408101e2071018404180e200b000) (.step 15 (.sum 14 15 0x104220f183a60d883440b2024408101e2071018404080e200a000) (.sum 18 15 0x18042140f10036140d0502a38099402428080081e14070a01828040c00e1400a3000)))) (.step 35 (.sum 15 14 0x18232040107820eb81b202a904d8090411102040384060c016800) (.step 36 (.sum 14 13 0x2048411883c20e9036a09a822408101880420062012000) (.step 15 (.sum 16 14 _hi) (.step 15 (.sum 16 13 _hj) (.sum 17 14 _hk))))))))))))) (.step 27 (.step 37 (.sum 13 5 0x104a413208901880a) (.step 22 (.step 25 (.sum 15 15 0x1012881e1036206900c941608282044808080e2018402080388015800) (.sum 12 2 0x836832)) (.step 29 (.step 21 (.step 25 (.sum 15 14 _hl) (.sum 12 2 0x836832)) (.step 25 (.step 38 (.step 15 (.sum 15 15 0x1012881e1836206900c841610224040a07880e2018402080388015800) (.step 15 (.sum 16 16 0xc04cb04a103c403a10344032102a2020081e101c201830162010580e10027000) (.sum 18 16 _hm))) (.sum 15 15 0x1013041e0834406420b841520262040207080c1014202040284013800)) (.sum 12 2 0x836832))) (.step 29 (.step 15 (.sum 16 15 0x404a103c983a18361034082c10222020281e101c20182010200e40081002) (.step 15 (.sum 15 15 0x812841e483a106c20d081308242040207840e101820204038c040802) (.sum 17 15 0x241285079783a141b0a0d0804c18242810020785038501828081203910102802))) (.step 29 (.sum 12 2 0x83a836) (.step 29 (.step 34 (.step 15 (.sum 16 14 0x103c283a1034182c30222020381e101c20182010200a400810028800) (.step 15 (.step 25 (.sum 15 14 0xc1e583a306960ca01608242044c081c0f181c6030c040c015000) (.sum 12 2 0x83a832)) (.step 39 (.step 33 (.sum 17 8 0x90211c138a088503a281618088103c900c) (.sum 16 15 0x9042884e283c283a28344026a0245020081e281c50185010480e2802f000)) (.step 25 (.step 21 (.sum 15 14 (_x0 _hl 182 0x3)) (.step 38 (.sum 18 16 (_x0 _hm 217 0x13002620ecb803)) (.sum 18 15 (_x2 _hm 164 0xe0130400600001700e4401910187c03 38 0x800800004801)))) (.sum 12 2 0x83a832))))) (.step 21 (.sum 16 15 0x9844404a103c183a1034082c282a10222020101c20182010200e40081002) (.sum 15 14 0x2c22204a107820d0417082a204c408040e1018202040390040802))) (.step 35 (.sum 13 3 0x411906c81c) (.step 21 (.sum 16 14 0x2046103c103a1836182c382a3022202020182010200a400810029800) (.step 36 (.sum 14 14 _hn) (.step 25 (.step 15 (.sum 15 13 _ho) (.step 15 (.sum 16 13 (_x0 _hj 33 0x402000068020c1f0c0310040c0d)) (.step 38 (.sum 17 15 _hp) (.sum 18 15 _hq)))) (.sum 12 2 0x836832))))))))))) (.step 27 (.step 21 (.sum 15 14 _hr) (.sum 15 14 (_x0 _hr 61 0x400000030084031c02000230786010c05))) (.step 28 (.sum 12 2 0x838822) (.step 28 (.sum 12 3 0x838826822) (.step 28 (.step 21 (.sum 15 14 (_x2 _hl 121 0x24070002f0300013c07 12 0x600400680001)) (.step 35 (.sum 15 14 0x823083c607020d8815382640486088810101c203040404014800) (.step 22 (.sum 15 13 0x2046207980e081b382c305100918112020403080408015800) (.step 36 (.sum 14 13 0x2048411883c40e0836a09a822408101880420062012000) (.step 15 (.sum 16 14 (_x0 _hi 156 0xf002f)) (.step 15 (.sum 16 13 (_x0 _hj 140 0xf002f)) (.sum 17 14 (_x0 _hk 184 0xa0015)))))))) (.step 28 (.step 37 (.sum 13 5 0x104a413208901880a) (.step 21 (.step 41 (.sum 17 14 0x60a5204a141e0a0e0506c382a2012140805038501834082403820050000) (.sum 16 14 0x2052104a083c08380836202a1020081c1018080e080a60081802a800)) (.step 35 (.step 40 (.sum 15 15 0x8140823204a107820d881528261044408080e1018202040384014800) (.step 38 (.sum 16 16 _hs) (.sum 15 15 0x18130823083c106c40a9c13102020384060c0a1010201480204016800))) (.step 36 (.sum 14 14 (_x0 _hn 128 0x3)) (.step 25 (.step 15 (.sum 15 13 (_x0 _ho 122 0x3)) (.step 15 (.sum 16 13 (_x0 _hj 33 0x60402000068020c1f0c0310040c0d)) (.step 38 (.sum 17 15 (_x0 _hp 155 0x3)) (.sum 18 15 (_x0 _hq 218 0x3))))) (.sum 13 3 0x411906481a)))))) (.step 28 (.step 21 (.sum 15 14 (_x0 _hr 166 0x2038001)) (.sum 15 14 0x41e6038106c20b841520262044408040e1018202040290040802)) (.step 21 (.step 24 (.sum 15 14 0x81e10388060e0a8c1430224040407100c1012402080288015800) (.step 37 (.sum 13 5 0x104a413208901880a) (.sum 15 14 _ht))) (.step 24 (.step 37 (.sum 13 5 0x104a413208901880a) (.step 15 (.sum 15 15 0x1012881e1038806020a08112020503c407100c1012402080388016800) (.step 15 (.sum 16 15 _hu) (.sum 18 15 _hv)))) (.step 37 (.sum 13 5 0x104a413208901880a) (.step 15 (.sum 15 14 (_x0 _ht 106 0x301c601001f)) (.step 15 (.step 25 (.sum 16 15 (_x0 _hu 177 0x1)) (.step 40 (.sum 15 15 0x8141025083c107020c881528261044408040e1018202040384014800) (.step 38 (.sum 16 16 (_x2 _hs 162 0x18031e1d80010001 107 0x3)) (.sum 15 15 0x1813041e0838106440a9c13102010384060c0a1010201480204016800)))) (.step 40 (.sum 18 15 (_x0 _hv 201 0x200d2a0ec00022201)) (.step 38 (.step 25 (.sum 12 2 0x850832) (.sum 16 16 (_x2 _hs 162 0x18031e1d80010001 107 0x3))) (.sum 18 15 (_x2 _hq 163 0x4880c3e0187001 50 0x5))))))))))))))))))) (.step 21 (.sum 14 14 0x20f083440a9828c08902020710182049010402a008200b800) (.sum 14 14 0x20f083420b882a80a2024c0890202071018404300a2009800)))
  h (by decide +kernel)
end FP2tw78x31
namespace FP2tw78x32
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1)))))) (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 12)))))) (.branch 10 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 13))) (.num (4)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 14))) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 9)) (.var 11)) (.num (3))))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 5)) (.var 7)) (.mulL (-1) (.var 9))) (.num (-1)))) (.le (.num 0) (.add (.add (.var 5) (.mulL (-1) (.var 7))) (.var 11))))) (.branch 17 (.leaf (.le (.num 0) (.add (.var 5) (.var 11)))) (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6)))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8))) (.var 9))) (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7))) (.mulL (2) (.var 9))))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1))))))) (.branch 25 (.leaf (.le (.num 0) (.add (.var 0) (.var 10)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-16) (.var 0)) (.mulL (3) (.var 1))) (.mulL (12) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-5) (.var 4))) (.mulL (2) (.var 5))) (.mulL (4) (.var 6))) (.mulL (2) (.var 7))) (.mulL (-1) (.var 10))) (.mulL (-2) (.var 11))) (.mulL (-16) (.var 13))) (.mulL (-2) (.var 14))) (.num (-1))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (-1)))) (.le (.num 0) (.var 12)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1))))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 3))) (.le (.num 0) (.add (.var 3) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-1)))) (.le (.num 0) (.var 14)))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 21 (.step 26 (.sum 13 4 0x81a204901c80c) (.sum 15 16 0x206860c8c18302a804d808980e181a6031205a80a0810501880184027800)) (.step 15 (.step 27 (.step 28 (.sum 14 9 0x183880d882a20a101e205100a8018804) (.step 23 (.sum 15 14 0x141c0832106100b881518262040807840d1018102c20508014000) (.sum 16 14 0x183818321830182e502a282640243020a01e181a3018381410026000))) (.sum 16 14 0x483618321830582a202620243020b01e181a301818164014300a0802)) (.step 26 (.sum 13 4 0x81a204901c80c) (.step 28 (.step 29 (.sum 13 3 0x40e9034816) (.sum 15 12 0x207420e201a083210602098811101e203060510083000)) (.step 22 (.sum 15 15 0x100e081a0832106180b10131022203c206880c081610206030c016000) (.sum 16 14 0x18321830582c20263022301e181a301818164014600c20080802c000))))))
  h (by decide +kernel)
end FP2tw78x32
namespace FP2tw78x33
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 27 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 13))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 13))))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4))))) (.branch 15 (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 14))) (.num (1))))))) (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.var 10) (.num (2))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.var 5)) (.mulL (-1) (.var 6))) (.var 10)) (.mulL (-4) (.var 15)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.var 5)) (.mulL (-1) (.var 6))) (.mulL (-4) (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.mulL (4) (.var 15))) (.num (3)))))))) (.branch 23 (.branch 21 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.branch 22 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8))))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6)))))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (5) (.var 0)) (.mulL (4) (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL (4) (.var 7))) (.num (2))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1))))))))))) (.branch 41 (.branch 34 (.branch 30 (.branch 28 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))))) (.branch 29 (.leaf (.le (.num 0) (.add (.var 0) (.var 9)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 9) (.num (-2)))))))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 8))) (.le (.num 0) (.add (.var 9) (.num (-2)))))))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 9) (.num (-3))))))))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.var 5) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))) (.alt (.le (.num 0) (.add (.var 8) (.num (-3)))) (.le (.num 0) (.add (.var 9) (.num (-2))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-16) (.var 0)) (.mulL (3) (.var 1))) (.mulL (12) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-5) (.var 4))) (.mulL (2) (.var 5))) (.mulL (4) (.var 6))) (.mulL (2) (.var 7))) (.mulL (-1) (.var 9))) (.mulL (-2) (.var 10))) (.mulL (-16) (.var 12))) (.mulL (-2) (.var 14))) (.num (-1)))))))) (.branch 37 (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (1)))) (.le (.num 0) (.add (.var 11) (.num (-2)))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 11))) (.le (.num 0) (.add (.var 11) (.num (-1)))))))) (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-1)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))))))) (.branch 48 (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (-2)))) (.le (.num 0) (.add (.var 15) (.num (1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (3)))) (.le (.num 0) (.add (.var 3) (.num (-4)))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (5)))) (.le (.num 0) (.add (.var 6) (.num (-6)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (2)))) (.le (.num 0) (.add (.var 11) (.num (-3))))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 14))) (.le (.num 0) (.add (.var 14) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 12))) (.le (.num 0) (.add (.var 12) (.num (-1))))))))) (.branch 51 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (2)))) (.le (.num 0) (.add (.var 13) (.num (-3)))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (4)))) (.le (.num 0) (.add (.var 11) (.num (-5)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (-5)))) (.le (.num 0) (.add (.var 15) (.num (4)))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (3)))) (.le (.num 0) (.add (.var 13) (.num (-4)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2))))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (3)))) (.le (.num 0) (.add (.var 11) (.num (-4))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 34 (.step 35 (.sum 14 9 0x1846c11083020b1028205180e2022806) (.step 36 (.sum 14 9 0x304820c082c40a0814603980c2022806) (.step 37 (.sum 13 3 0x412903c814) (.step 29 (.sum 12 2 0x83a828) (.step 29 (.sum 13 4 0x8242119074810) (.step 29 (.sum 12 2 0x84683a) (.step 29 (.sum 16 9 _hw) (.step 29 (.step 30 (.sum 12 2 0x83c828) (.step 30 (.sum 13 4 0x8242119078810) (.step 30 (.sum 12 2 0x84683c) (.step 30 (.sum 16 9 (_x0 _hw 113 0x3)) (.step 30 (.step 38 (.step 39 (.sum 15 13 0x204e20954120c230842307420e0810101a4024a0410030804) (.sum 17 16 0x102740130209490481c23021084078c03a041c080b82040101a200c12040c0101802)) (.sum 15 10 _hx)) (.step 38 (.sum 17 16 _hy) (.sum 15 10 _hx))))))) (.step 31 (.sum 12 2 0x83e828) (.step 31 (.sum 13 4 0x824211907c810) (.step 31 (.sum 12 2 0x84683e) (.step 31 (.step 40 (.sum 16 8 0x28509044283e0832282c3028480e380c) (.step 38 (.sum 17 16 (_x0 _hy 181 0x8031300e5c02001fb9)) (.sum 19 16 0xe80981412a9022028423707c0a0e834191b82c0a04014068e80b050125201c84030500402802))) (.step 31 (.step 38 (.sum 17 16 (_x0 _hy 181 0x7200b9)) (.sum 15 10 _hx)) (.step 41 (.step 40 (.sum 14 11 (_x0 _h1 57 0xc2810d183e303000d2074019)) (.sum 14 13 0x3050414904ac120846210883e20c102040698126042006)) (.step 42 (.step 43 (.step 40 (.step 38 (.sum 16 10 0x804c28502856a054104840460832282620180810) (.sum 16 9 _hz)) (.sum 15 13 _hA)) (.step 26 (.step 44 (.sum 15 13 0x205840ac412a8241846108420fb01a10202034a040c016800) (.step 40 (.step 38 (.sum 16 8 0x804c28502858404408322018200e100c) (.sum 16 9 _hz)) (.sum 15 13 (_x0 _hA 167 0x1)))) (.sum 17 15 0x8158209520440421020f8906810320c18120b0a0501020080d2403900181802))) (.step 26 (.sum 16 14 0x80544052104a10480842083e603410241022101a0810280c18026800) (.sum 14 9 0x2054214a04420d082c40a0824403980c))))))))))))))))) (.step 37 (.sum 13 3 0x412903c814) (.step 41 (.sum 15 13 0x2052209541104210838204040690092810301480184021800) (.step 38 (.step 32 (.step 29 (.sum 12 2 0x83a828) (.step 29 (.sum 13 4 0x8222101074810) (.step 29 (.sum 12 2 0x84083a) (.step 29 (.step 27 (.sum 17 16 (_x2 _hy 172 0x317008b80200025003 1 0x880a9801)) (.sum 12 2 0x83a836)) (.step 29 (.sum 17 16 (_x0 _hy 171 0x62e01170059006e401)) (.step 27 (.sum 17 16 (_x2 _hy 172 0x317008b80200035003 1 0x880ab401)) (.sum 16 16 0x804c704408420840083a0836102e202a1020081e101a20181012381008024800))))))) (.step 32 (.sum 17 16 (_x2 _hy 138 0xc5c02400080009e808100e2e01 29 0xb)) (.step 32 (.step 29 (.sum 12 2 0x83a828) (.step 29 (.sum 13 4 0x82220e902080a) (.step 29 (.sum 17 16 _hB) (.step 29 (.sum 12 2 0x84083a) (.step 29 (.sum 17 16 (_x2 _hB 130 0xa000000000000b 1 0x300a3c01)) (.sum 17 16 0xe0260414ac08818421020060e8705c802a1810060786034701814092c0404004e800)))))) (.step 32 (.step 45 (.step 35 (.step 40 (.sum 16 8 0x28503846905a28400832282c3028480e) (.sum 17 16 0x78281211a0099104414210a10050701032501514080503c501a200c1404910202802)) (.step 27 (.sum 17 16 0x48237013340882842141c280d81064282e28100a078a034701828093404050051800) (.sum 12 2 0x840836))) (.sum 18 16 0x7816a004c0c1083038020c808300c0b8a02a18080301e18068801818048f0100c0095000)) (.step 46 (.sum 17 16 0x202e7013020a560440c2106100705c802a18100e0786034701814092c0404004e800) (.step 43 (.sum 15 13 0x205620b941104210840204040690092810301480184022000) (.step 27 (.sum 18 15 0xa05614172004c2411028420a101a836080c8382a14080501a2006048101e0096800) (.sum 13 3 0x417106c81c)))))))) (.step 47 (.sum 15 4 0x80bc813040d0816) (.step 29 (.sum 12 2 0x83a828) (.step 29 (.sum 17 16 0x402f7013040a4104a102202109d07408383018100b020407016200a04042400c1802) (.step 29 (.step 48 (.sum 17 15 _hC) (.step 49 (.step 50 (.sum 16 14 0x80647062104a0842283a0838403020261020101a380ea00618022000) (.sum 17 15 _hD)) (.step 51 (.sum 17 16 0xe033681885084103a141c020c8505ca02a28100a078a034701828093404050051800) (.step 52 (.sum 15 4 0x80d0819840d0816) (.sum 16 14 0x8068304a1842303a18383830082c3020201a08143012800618028800))))) (.step 29 (.step 27 (.step 48 (.sum 19 15 0x60182402f048421a074120e0901b038321105824080240f060181202408030240112800) (.step 32 (.step 49 (.sum 18 16 0x9418b80600a109183a0a0e0a036100c8f02c14080281e14068e01614049280e3e0302802) (.sum 15 15 0xc188c210840707460e301b10324058c080c0f301a60246040c017000)) (.step 32 (.sum 17 15 0x3018090852840681d120e2406c3832441624080903c901a180b2404840184802) (.step 32 (.sum 12 2 0x84083a) (.step 32 (.sum 17 15 _hE) (.sum 17 15 (_x2 _hE 188 0x98004c01 11 0xb))))))) (.sum 12 2 0x83a836)) (.step 29 (.sum 16 14 0x805e304a1842883a18383830082c3020201a08143012300c80061802) (.step 31 (.sum 12 2 0x83e828) (.step 31 (.sum 17 15 0x2017b00982052082502109807c083a0419100c090581020300b12051400c1802) (.step 31 (.step 48 (.sum 17 15 (_x2 _hC 154 0x40001 11 0x5)) (.step 50 (.step 51 (.sum 18 15 0x38066c0190604a0c108303a0e0c86830280a8c02618080601a38060300a24008f000) (.sum 16 15 0x4066304a1842303e183a3830082c3020301a10160814301280061802a000)) (.sum 17 15 (_x2 _hD 154 0x40001 11 0x3)))) (.step 31 (.step 53 (.step 48 (.sum 19 15 0x6018090354805e1209412108441f0483a07064220b04810060181202408030240117000) (.step 49 (.step 35 (.sum 17 16 0x58235018b80c0104a04210e0f8107448301c16040802034701608092803a000c0802) (.step 54 (.sum 19 16 _hF) (.step 51 (.sum 17 16 0xe033681b1208ca06a14210a0e81064282e28100a078a034701828093404050054000) (.sum 19 16 (_x0 _hF 267 0x1e002bc001))))) (.sum 15 15 0x8189035204a208440f881d0832106040b1010201a402440408016000))) (.sum 16 14 0x806a805e304a1842083e183a3830082c3020201a3012300c1802a000)) (.step 31 (.sum 16 14 0x805e304a1842a03e183a3830082c3020201a08143012300c80061802) (.step 48 (.sum 19 15 0x60182402f0904a09084120f81019048300b05824080300c05814120241403024011a000) (.step 50 (.step 35 (.sum 16 13 0x30464064404a2042203e583010264020401a3812c0062802d800) (.step 51 (.sum 19 16 0xa80cc4411a40320404a09084120f820190d8300505c4809848100281e12034540606c0119000) (.sum 17 15 0x3019920944842241f080c89060582c481024068602c58144809140309005a000))) (.step 54 (.sum 18 16 0x4c1b0406480180104a02108083e0e0c0402c04088101a20058401406048980e2e030e006) (.sum 15 13 0x606c80c88128821103e10604088810201a5024c0404017800)))))))))))))))))))
  h (by decide +kernel)
end FP2tw78x33

theorem twistF2x783 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (tl:-2≤tw) (tc:-((e-u)%4)≤tw) (tn:u=0 → 0<n → 4*((e+n)/4)-e≤tw)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 → a=1):
 0 ≤ (16)*i+(-3)*b+(-12)*v+(4)*k+(5)*r+(-3)*e+(-4)*w+(-2)*g+(2)*(g-g%8)+(1)*y+(1)*(a-a%2)+(1)*(if 0<g then e else 0)+(2)*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 have teq:(e-u)%4=(e-(k-r+w))%4:=by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show e-u-(e-(k-r+w)) = -z by omega]
  exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr zd)
 rw [teq] at tc
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : (0 ≤ (2)*i + r + (-2)*w ∨ 0 ≤ i + r + (-1)*e + (-1)*w + g) := by clear * - sp;omega
  have f31 : 0 ≤ tw + (2) := by clear * - tl;omega
  have f32 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc zd ord;omega
  have f33 : 0 ≤ (-1)*k + r + e + (-1)*w + (-4)*((e-(k-r+w))/4) := by clear * - ii;omega
  have f34 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f35 : 0 ≤ g := by clear * - g0;omega
  have f36 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f37 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f39 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f48 : 0 ≤ i + y := by clear * - mi0;omega
  have f53 : (0 ≤ (-1)*k + (-1) ∨ (0 ≤ k + (-1) ∨ (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ w + (-1) ∨ (0 ≤ (-1)*w + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))))) := by clear * - mi4 g0 ii;omega
  have f54 : 0 ≤ (-16)*i + (3)*b + (12)*v + (-4)*k + (-5)*r + (3)*e + (4)*w + (2)*g + (-1)*y + (-2)*tw + (-16)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f55 : (0 ≤ (-1)*(g/8) + (-1) ∨ 0 ≤ (g/8)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*((r-e)/2) + (-1) ∨ 0 ≤ ((r-e)/2)) := by clear * - ii;omega
  have f57 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f58 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-1) ∨ 0 ≤ ((e-(k-r+w))/4)) := by clear * - ii;omega
  exact FP2tw78x30.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf y) (.leaf tw))) (.branch 13 (.branch 12 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 14 (.leaf (a/2)) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f17⟩,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨⟨f30,f31⟩,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f36,f37⟩⟩⟩,⟨⟨⟨f39,f40⟩,⟨f48,f53⟩⟩,⟨⟨f54,f55⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f29 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
  have f31 : 0 ≤ tw + (2) := by clear * - tl;omega
  have f35 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f38 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f39 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f40 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f42 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
  have f43 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
  have f44 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
  have f45 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - vm ii iv;omega
  have f46 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - vm ii iv;omega
  have f47 : 0 ≤ i + y := by clear * - mi0;omega
  have f48 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
  have f50 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
  have f51 : (0 ≤ e + (-1) ∨ (0 ≤ i + (-1) ∨ (0 ≤ (-1)*a + (1) ∨ (0 ≤ a + (-3) ∨ 0 ≤ y + (-2))))) := by clear * - mi3 en ii;omega
  have f52 : 0 ≤ (-16)*i + (3)*b + (12)*v + (-4)*k + (-5)*r + (2)*e + (4)*w + (2)*g + (-1)*y + (-2)*tw + (-16)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f53 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f55 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f57 : (0 ≤ (-1)*(a/2) ∨ 0 ≤ (a/2) + (-1)) := by clear * - ii;omega
  have f58 : (0 ≤ (-1)*k + (3) ∨ 0 ≤ k + (-4)) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f60 : (0 ≤ (-1)*(g/4) + (1) ∨ 0 ≤ (g/4) + (-2)) := by clear * - ii;omega
  have f61 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
  have f63 : (0 ≤ (-1)*k + (4) ∨ 0 ≤ k + (-5)) := by clear * - ii;omega
  exact FP2tw78x31.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf y) (.leaf tw))) (.branch 13 (.branch 12 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 14 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f6,f7⟩,⟨f8,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f14,f15⟩,⟨f17,⟨f26,f27⟩⟩⟩,⟨⟨f29,⟨f31,f35⟩⟩,⟨f38,⟨f39,f40⟩⟩⟩⟩⟩,⟨⟨⟨⟨f42,f43⟩,⟨f44,⟨f45,f46⟩⟩⟩,⟨⟨f47,f48⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩,⟨⟨⟨f53,f54⟩,⟨f55,⟨f56,f57⟩⟩⟩,⟨⟨f58,⟨f59,f60⟩⟩,⟨f61,⟨f62,f63⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f35 : 0 ≤ (-1)*n + tw + (3) := by clear * - tn near;omega
  have f36 : (0 ≤ (-1)*e + g + (-1)*n + (-1) ∨ 0 ≤ e + (-1)*g + tw) := by clear * - tn near gd;omega
  have f43 : 0 ≤ e + tw := by clear * - tn near en;omega
  have f47 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f50 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f51 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f52 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f57 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
  have f58 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
  have f59 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - vm ii iv;omega
  have f61 : 0 ≤ i + y := by clear * - mi0;omega
  have f66 : 0 ≤ (-16)*i + (3)*b + (12)*v + (-4)*k + (-5)*r + (2)*e + (4)*w + (2)*g + (-1)*y + (-2)*tw + (-16)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f67 : (0 ≤ (-1)*((r-e)/2) + (-1) ∨ 0 ≤ ((r-e)/2)) := by clear * - ii;omega
  have f68 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f69 : (0 ≤ (-1)*k ∨ 0 ≤ k + (-1)) := by clear * - ii;omega
  have f70 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  exact FP2tw78x32.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf n) (.leaf y))) (.branch 13 (.branch 12 (.leaf tw) (.leaf ((r-e)/2))) (.branch 14 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨⟨f7,f8⟩,⟨f9,f11⟩⟩,⟨⟨f12,f17⟩,⟨f27,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f43,f47⟩⟩,⟨⟨f50,f51⟩,⟨f52,f57⟩⟩⟩,⟨⟨⟨f58,f59⟩,⟨f61,f66⟩⟩,⟨⟨f67,f68⟩,⟨f69,f70⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f31 : 0 ≤ tw + (2) := by clear * - tl;omega
  have f32 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc zd ord;omega
  have f33 : 0 ≤ (-1)*k + r + e + (-1)*w + (-4)*((e-(k-r+w))/4) := by clear * - ii;omega
  have f34 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f35 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f38 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f39 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f40 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f41 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f42 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f43 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f44 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
  have f47 : 0 ≤ i + y := by clear * - mi0;omega
  have f48 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
  have f49 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ (-1)*a ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 eu;omega
  have f50 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
  have f51 : (0 ≤ e + (-1) ∨ (0 ≤ i + (-1) ∨ (0 ≤ (-1)*a + (1) ∨ (0 ≤ a + (-3) ∨ 0 ≤ y + (-2))))) := by clear * - mi3 en ii;omega
  have f52 : 0 ≤ (-16)*i + (3)*b + (12)*v + (-4)*k + (-5)*r + (2)*e + (4)*w + (2)*g + (-1)*y + (-2)*tw + (-16)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f53 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f55 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f57 : (0 ≤ (-1)*(g/4) + (1) ∨ 0 ≤ (g/4) + (-2)) := by clear * - ii;omega
  have f58 : (0 ≤ (-1)*k + (1) ∨ 0 ≤ k + (-2)) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f60 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f61 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-2) ∨ 0 ≤ ((e-(k-r+w))/4) + (1)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*k + (3) ∨ 0 ≤ k + (-4)) := by clear * - ii;omega
  have f63 : (0 ≤ (-1)*w + (5) ∨ 0 ≤ w + (-6)) := by clear * - ii;omega
  have f64 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f65 : (0 ≤ (-1)*(a/2) ∨ 0 ≤ (a/2) + (-1)) := by clear * - ii;omega
  have f66 : (0 ≤ (-1)*(g/8) ∨ 0 ≤ (g/8) + (-1)) := by clear * - ii;omega
  have f67 : (0 ≤ (-1)*(g/4) + (2) ∨ 0 ≤ (g/4) + (-3)) := by clear * - ii;omega
  have f68 : (0 ≤ (-1)*((r-e)/2) + (4) ∨ 0 ≤ ((r-e)/2) + (-5)) := by clear * - ii;omega
  have f69 : (0 ≤ (-1)*((e-(k-r+w))/4) + (-5) ∨ 0 ≤ ((e-(k-r+w))/4) + (4)) := by clear * - ii;omega
  have f70 : (0 ≤ (-1)*(g/4) + (3) ∨ 0 ≤ (g/4) + (-4)) := by clear * - ii;omega
  have f71 : (0 ≤ (-1)*(g/8) + (1) ∨ 0 ≤ (g/8) + (-2)) := by clear * - ii;omega
  have f72 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
  have f73 : (0 ≤ (-1)*((r-e)/2) + (3) ∨ 0 ≤ ((r-e)/2) + (-4)) := by clear * - ii;omega
  exact FP2tw78x33.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf y)) (.branch 11 (.leaf tw) (.leaf ((r-e)/2)))) (.branch 14 (.branch 13 (.leaf (g/8)) (.leaf (g/4))) (.branch 15 (.leaf (a/2)) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f11,f12⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨f17,⟨f26,f27⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f38,f39⟩⟩,⟨⟨f40,f41⟩,⟨f42,f43⟩⟩⟩⟩⟩,⟨⟨⟨⟨f44,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f51,f52⟩⟩⟩,⟨⟨f53,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,f59⟩⟩⟩⟩,⟨⟨⟨f60,⟨f61,f62⟩⟩,⟨⟨f63,f64⟩,⟨f65,f66⟩⟩⟩,⟨⟨f67,⟨f68,f69⟩⟩,⟨⟨f70,f71⟩,⟨f72,f73⟩⟩⟩⟩⟩⟩

namespace F3log78xL0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.branch 4 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 15)))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 15))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (16) (.var 16))) (.num (8))))) (.leaf (.le (.num 0) (.add (.var 9) (.num (1)))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 17))) (.num (1))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 10))))))) (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.var 7))) (.branch 17 (.leaf (.le (.num 0) (.mulL (-1) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 11))))))))) (.branch 31 (.branch 26 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-2) (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 20))) (.num (1)))))) (.branch 24 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 11))) (.mulL (-2) (.var 12))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 11)) (.mulL (2) (.var 12))))) (.leaf (.le (.num 0) (.var 13)))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.var 10)) (.mulL (-2) (.var 11))) (.mulL (-1) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.var 14)) (.num (1)))))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 6)) (.var 14)) (.mulL (-2) (.var 18))))) (.branch 30 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (-1) (.var 10))) (.mulL (2) (.var 18))) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 19))))))))) (.branch 36 (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 19))) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-29) (.var 0)) (.mulL (28) (.var 2))) (.mulL (-9) (.var 3))) (.mulL (-13) (.var 4))) (.mulL (6) (.var 5))) (.mulL (5) (.var 6))) (.mulL (9) (.var 7))) (.mulL (-9) (.var 9))) (.mulL (-1) (.var 14))) (.mulL (-16) (.var 16))) (.mulL (-4) (.var 17))) (.num (-1)))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (-1)))) (.le (.num 0) (.var 16)))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (-1)))) (.le (.num 0) (.var 15)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (-1)))) (.le (.num 0) (.var 17))))))) (.branch 39 (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 20)) (.num (-1)))) (.le (.num 0) (.var 20)))) (.branch 38 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 19))) (.le (.num 0) (.add (.var 19) (.num (-1)))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 18)) (.num (-1)))) (.le (.num 0) (.var 18)))) (.branch 41 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 12))) (.le (.num 0) (.add (.var 12) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 18))) (.le (.num 0) (.add (.var 18) (.num (-1))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 33 (.sum 16 3 0x8042081e0814) (.step 34 (.sum 13 4 0x8222031010806) (.step 35 (.sum 13 3 0x4119030812) (.step 36 (.step 13 (.step 37 (.sum 17 16 0x302568120808d00420820040d9a058601e080e1e069202c7812380802038e0046800) (.step 38 (.step 40 (.step 41 (.sum 17 21 0x705280280412aa09020464022201081080383a041b100d08064803054160e078803448161c081003880143802) (.sum 16 15 0x1052d0482046804208400838682c381e401a481640123810300638024000)) (.sum 13 5 0x105082620f905c828)) (.sum 18 16 0x98130104818119804206101303c060d8082c36080181c36058701024018e0041c0090000))) (.sum 19 15 0x13412030231804203080060d934160d820030384c0686c0b070101200c38010380123000)) (.step 39 (.step 18 (.sum 16 15 0x204e90482046604480420840103a0836482ae02480224820181c300a5000) (.step 19 (.sum 17 14 0x808d00420820040d9404cc824041124080203890162408180189004e000) (.sum 18 14 0xe0138904808118804202101c03a020d8482a8c098b02412081c81c0c018e004))) (.step 18 (.sum 16 14 0x104e904820466044804208400838482ae02468224820180c300a8000) (.sum 18 15 0x304e041206046601081840060e0082a50090d8203405868102401900041a00a8000)))))))
  h (by decide +kernel)
end F3log78xL0
namespace F3log78xL1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9)))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (16) (.var 14))) (.num (8))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 15))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 12))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 7) (.num (-8))))) (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-1) (.var 7)))))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 12)) (.var 13)) (.num (1)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 16))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 10))) (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 10)) (.mulL (-1) (.var 12))) (.var 13)) (.num (1)))) (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 7)) (.mulL (-1) (.var 12))) (.var 13)) (.var 16)) (.num (1)))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 4)) (.var 5)) (.var 8)) (.var 13)))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-29) (.var 0)) (.mulL (28) (.var 2))) (.mulL (-9) (.var 3))) (.mulL (-13) (.var 4))) (.mulL (6) (.var 5))) (.mulL (5) (.var 6))) (.mulL (9) (.var 7))) (.mulL (-9) (.var 11))) (.mulL (-1) (.var 13))) (.mulL (-16) (.var 14))) (.mulL (-4) (.var 15))) (.num (-1))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 17 (.sum 17 17 _hG) (.step 17 (.sum 17 15 0x40918044101e040e28062002c10141009240402018200824034001090042000) (.step 17 (.sum 17 17 (_x0 _hG 249 0x1)) (.step 17 (.sum 17 16 0x812040881040081c5c0d28060902c1014100924040201820082403400109004d800) (.sum 17 14 0x20481022040e3806940306016100924040201810082403440109004f000)))))
  h (by decide +kernel)
end F3log78xL1
namespace F3log78xL2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 12)))))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 12))))) (.leaf (.le (.num 0) (.var 4)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (16) (.var 13))) (.num (8))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 14))) (.num (1))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.var 0) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 7) (.num (-8)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 7))) (.var 9))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.var 11)) (.num (1))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 6)) (.var 11)) (.mulL (-2) (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (-1) (.var 10))) (.mulL (2) (.var 15))) (.num (1)))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-29) (.var 0)) (.mulL (28) (.var 2))) (.mulL (-9) (.var 3))) (.mulL (-13) (.var 4))) (.mulL (6) (.var 5))) (.mulL (5) (.var 6))) (.mulL (9) (.var 7))) (.mulL (-9) (.var 9))) (.mulL (-1) (.var 11))) (.mulL (-16) (.var 13))) (.mulL (-4) (.var 14))) (.num (-1))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (-1)))) (.le (.num 0) (.var 12))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (-1)))) (.le (.num 0) (.var 14)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (-1)))) (.le (.num 0) (.var 15))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))))) (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 12))) (.le (.num 0) (.add (.var 12) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1))))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 3))) (.le (.num 0) (.add (.var 3) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 23 (.sum 13 4 0x8172039014808) (.step 24 (.sum 13 3 0x40c102c812) (.step 25 (.step 26 (.step 28 (.sum 14 11 0x2038c0d303260a901e606081040290088010802) (.step 29 (.sum 16 15 0xe03ab0386030182c1826d822081e181a181818147010580c380870027800) (.step 30 (.sum 14 11 0x203c80eb034c0c982a4079818204100a4020802) (.sum 17 15 0x2c0f0c060182c0c1336088103c181a0c0c06050e020580c1c0438018e0055800)))) (.sum 17 15 0x560d0c060b02e0c1606099b044081e0c0d06060302870102c060e021c00c7002)) (.step 18 (.step 27 (.sum 17 14 0x1206c30323018060b0305100246c11020803034181434081a038d004a800) (.step 31 (.sum 17 15 0x2a0f8206c30323018500b8305818281012360888040181a0c0a280414018a002) (.sum 16 12 0x683e10322030082c0828e0244822201e081a08143008a000))) (.step 29 (.sum 17 14 0x2007430323018060b0305068246c110208030341814340824020d004a800) (.step 28 (.sum 13 4 0x81c2091014808) (.step 32 (.sum 15 9 0x1840207100e8410081c10202030c030802) (.sum 17 12 0x3420040c84060082c041412088403c081a040a0c021c00d8000))))))))
  h (by decide +kernel)
end F3log78xL2
namespace F3log78xL3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.var 2))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 6 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 17)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6)))))) (.branch 10 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-8) (.var 19))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 19)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (16) (.var 18))) (.num (8))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 20))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 12)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.var 7) (.num (-8))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (5) (.var 0)) (.mulL (4) (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL (4) (.var 7))) (.num (2)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 11)) (.mulL (-2) (.var 22))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 22))) (.num (1)))))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 13))) (.mulL (-2) (.var 14))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 13)) (.mulL (2) (.var 14)))))))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.var 15))) (.branch 32 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 8)) (.mulL (-1) (.var 12))) (.mulL (2) (.var 13))) (.var 15)))))) (.branch 35 (.branch 34 (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.var 12)) (.mulL (-2) (.var 13))) (.mulL (-1) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.var 7) (.num (-16)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (5)))) (.alt (.le (.num 0) (.add (.var 4) (.num (-7)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (9)))) (.alt (.le (.num 0) (.add (.var 6) (.num (-11)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (4)))) (.alt (.le (.num 0) (.add (.var 3) (.num (-6)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 8) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 5) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))))))))))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 12)) (.var 16)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 21)))))))) (.branch 41 (.branch 39 (.branch 38 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 10))) (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 10)) (.mulL (-1) (.var 12))) (.var 16)) (.num (1)))) (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 7)) (.mulL (-1) (.var 12))) (.var 16)) (.var 21)) (.num (1)))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 4)) (.var 5)) (.var 8)) (.var 16)))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-29) (.var 0)) (.mulL (28) (.var 2))) (.mulL (-9) (.var 3))) (.mulL (-13) (.var 4))) (.mulL (6) (.var 5))) (.mulL (5) (.var 6))) (.mulL (9) (.var 7))) (.mulL (-9) (.var 11))) (.mulL (-1) (.var 16))) (.mulL (-16) (.var 18))) (.mulL (-4) (.var 20))) (.num (-1)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 18))) (.le (.num 0) (.add (.var 18) (.num (-1)))))))) (.branch 43 (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 20)) (.num (-1)))) (.le (.num 0) (.var 20)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 22)) (.num (4)))) (.le (.num 0) (.add (.var 22) (.num (-5))))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 19)) (.num (1)))) (.le (.num 0) (.add (.var 19) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1)))))))))) (.branch 52 (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (3)))) (.le (.num 0) (.add (.var 17) (.num (-4)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (2)))) (.le (.num 0) (.add (.var 17) (.num (-3)))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (4)))) (.le (.num 0) (.add (.var 17) (.num (-5)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (5)))) (.le (.num 0) (.add (.var 17) (.num (-6))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 19)) (.num (2)))) (.le (.num 0) (.add (.var 19) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 22)) (.num (15)))) (.le (.num 0) (.add (.var 22) (.num (-16))))))))) (.branch 56 (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 19)) (.num (3)))) (.le (.num 0) (.add (.var 19) (.num (-4)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (10)))) (.le (.num 0) (.add (.var 3) (.num (-11))))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (7)))) (.le (.num 0) (.add (.var 17) (.num (-8)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 18)) (.num (1)))) (.le (.num 0) (.add (.var 18) (.num (-2)))))))) (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (5)))) (.le (.num 0) (.add (.var 3) (.num (-6)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (11)))) (.le (.num 0) (.add (.var 6) (.num (-12))))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (8)))) (.le (.num 0) (.add (.var 17) (.num (-9)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (2)))) (.le (.num 0) (.add (.var 14) (.num (-3))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 37 (.sum 17 17 0x284c6c250a11a60512024141114082d03cd81c140d360530025201078050801240050000) (.step 37 (.sum 17 15 0x4131b094104604154809020442020480f04068302448103005280189004b000) (.step 37 (.step 34 (.step 40 (.sum 16 3 0x80500844081a) (.sum 19 17 _hH)) (.step 34 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 14 10 _hI) (.sum 19 18 _hJ))) (.step 34 (.step 43 (.step 24 (.sum 17 18 _hK) (.step 44 (.sum 17 18 (_x0 _hK 69 0x1c00ec40d00018a01c1874080c000283004583e2001000187004380c0803)) (.step 45 (.step 42 (.sum 18 19 0x1a05480168e05806130184a340d98030540a1e02406088302036078181c06068181438041000c64028e002) (.sum 19 20 0x240a820168c02c400560209804128481a02030190580408810100101c0203420060080a00810080182802804010e000)) (.sum 17 19 (_x0 (_x0 (_x0 _hK 307 0x582d) 205 0x80e848182407) 45 0x18011c0785))))) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 19 18 (_x0 _hH 115 0x480508800c0000000000306a170044c010f4050d8024307cb00082805)))) (.step 34 (.step 24 (.sum 16 17 0x84c084a584440306028802408221020481e081c081a081470122810300a28026800) (.sum 16 17 0x84c084a5844703060284026802408221020481e081c081a08142810700a28026800)) (.step 34 (.step 39 (.step 46 (.step 43 (.step 47 (.sum 14 7 0x205e217104e211082c4032004) (.sum 18 18 _hL)) (.sum 17 18 _hM)) (.sum 15 17 0x485c609c21304250844405880a04111020903c207040d08146024a0420022802)) (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 16 18 0x80542052084c084a4844403620280822481e081c081a081420124810300a400448020800) (.step 46 (.step 24 (.step 47 (.sum 15 8 _hN) (.step 43 (.sum 18 20 (_x2 _hL 156 0xc0159005e3002b5018000000000021c0701a140300000000007 11 0x4001e00004001d)) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 19 18 (_x2 _hH 248 0x24028440062d03c000182807 88 0x2183e5800414028000039))))) (.step 44 (.step 47 (.sum 16 8 0x905e285c2830082e28283024480c380a) (.step 43 (.sum 18 20 (_x2 _hL 156 0xc0159005e2001b200216008000604038001e140300000000007 11 0x4001e00004001d)) (.sum 18 18 0xc015a405848148484c1212a0030160ba00281208a881e12070481a1805848145a041000a5a009f000))) (.step 43 (.sum 18 18 (_x2 _hL 200 0xf8023a00e0000000001200028061403 11 0x800800000b)) (.sum 17 18 (_x0 _hM 35 0x602c781e0003101980030400e2004300f1800400061c060e009700c00001807))))) (.step 43 (.sum 21 18 _hO) (.sum 17 18 (_x2 _hM 171 0xe024781e0003101985008680a1401 1 0x680000000601cd8064c01))))))) (.step 34 (.step 39 (.sum 17 17 0x604e082604128e088282c38141809020442020480f040702034101448092204200088802) (.step 46 (.sum 17 17 0xa05c042602129608860284012020882040481e040e020681028701240080c02a40088002) (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 15 12 _hP) (.sum 18 18 0x48150405204130104a401109034220b0402804088101c040681014100488810180286006b80108802))) (.sum 16 18 0x805e205c104e084c084a3044202808221020481e081c081a081430124010400e20044002)))) (.step 34 (.step 47 (.sum 19 17 0x4405e010980212828220e02c18050500900411010200903c02070040d008141a0248803128052a004) (.step 43 (.step 24 (.sum 21 18 _hQ) (.step 44 (.sum 21 18 (_x0 _hQ 254 0x920074b802079024000060dc070b41d)) (.step 42 (.sum 17 18 _hR) (.sum 21 19 (_x2 _hO 169 0x6c0a93800e950050d40601e030180780083d0ea0600c0081880e02801 1 0x380002180617c01))))) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 19 18 (_x0 _hH 115 0x480508800c0000000000306a170044c010f4050d8024307cb00082805))))) (.step 34 (.step 39 (.sum 16 17 0x904e184c184ae044582c7028202418223020d81e181c181a1814a0127810a0047802) (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 15 12 _hP) (.sum 18 19 0x120541014a005e04130104a281109034420b0402804088101c04068101410048081040031600aa00100802))) (.step 43 (.sum 17 19 (_x2 _hK 223 0xc02b4c0204004000628073a1d 1 0xd00868042001)) (.sum 17 18 (_x2 _hM 239 0x1100400067c07 1 0x601cd8064c01))))) (.step 34 (.step 47 (.sum 20 18 0x8605e0284c0284a3c0440a82e370283002402822050201681e0281c0281a028140c8104300c3d00a140060c802) (.step 43 (.step 44 (.sum 17 19 0x616300acb05e042602128308808281413020882040481e040e020686030081414081603850046800) (.step 42 (.sum 17 18 (_x0 _hR 205 0x130729803)) (.sum 21 19 (_x2 _hO 169 0x6c0a93800e950050d40601e030010080c03f0ea0600c0081880e02801 1 0x380002180617c01)))) (.sum 18 18 0xc0158484c1212a30440a0b8902c680a0482224082881e12070481a1805848145a041600a5a00a5000))) (.step 34 (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 15 12 _hP) (.sum 19 19 (_x0 (_xL _hJ 19 267 0xba024000197807) 1 0x28006c801d420180401)))) (.step 43 (.step 24 (.sum 17 19 (_x2 _hK 250 0x1805698040000000007 36 0x1a01)) (.step 44 (.sum 17 19 0x1016300acb05e042602128508818300414020882040481e040e020686030081414081603850046800) (.step 42 (.sum 17 18 _hR) (.sum 21 19 (_x2 _hO 169 0x6c0a93800e950050d40601e030180780083d0ea0600c0081880e02801 1 0x380002180617c01))))) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 19 18 (_x0 _hH 115 0x480508800c0000000000306a170044c010f4050d8024307cb00082805))))) (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.sum 17 18 0x40a5f05e0426021281088702c3c142c090903c081c040d02050f02428107c064a02b00082802)) (.step 43 (.step 24 (.sum 17 19 (_x2 _hK 189 0x300ad3008000000000a000580000000801 11 0x3402000003)) (.sum 16 19 0x8056505e084c084a08442830102c18281020481e081c081a101808142810280e080a28026000)) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 19 18 (_x0 (_x0 (_x0 _hH 259 0x480508800c00000000005) 115 0xd8024307cb00082805) 11 0x19))))))))))))))) (.step 37 (.step 34 (.step 40 (.sum 16 3 0x80500844081a) (.step 48 (.sum 14 9 0x3060411082c20a0812603180a201a804) (.step 39 (.step 49 (.sum 18 17 0x3a0628c139005004130104a021213044380b0d82804088202024078f81212041d00cb80104802) (.step 50 (.sum 19 18 _hS) (.step 41 (.sum 13 3 0x4149040812) (.step 51 (.sum 21 18 _hT) (.step 52 (.sum 20 17 _hU) (.sum 17 17 _hV)))))) (.step 50 (.step 24 (.step 53 (.sum 18 17 _hW) (.sum 22 17 _hX)) (.sum 20 17 _hY)) (.step 54 (.sum 16 10 _hZ) (.step 52 (.step 24 (.sum 19 18 (_x0 _hS 107 0x800c0001c10000880e00006030042a1e000000b004060042c0f8400201)) (.sum 17 18 0x300d0b06c082604128109040301416080a020442020480f04068603048102c07020289004b800)) (.step 55 (.sum 16 4 0x806e4068081a0816) (.sum 19 16 _h00)))))))) (.step 34 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 14 10 _hI) (.sum 19 15 (_xR _hJ 57 2 0x2e80c4c0e04e060ac021980c2a00c000f800000c806100314a05)))) (.step 34 (.step 24 (.step 43 (.sum 19 17 _h01) (.step 39 (.step 46 (.step 40 (.sum 16 4 0x80504056081a0816) (.step 49 (.sum 16 10 0x3062085c184e8056082c082810160812180c2004) (.step 50 (.sum 19 18 (_x0 _hS 183 0x4c078880e00006030040e1e000000d)) (.step 41 (.sum 13 3 0x4149040812) (.step 51 (.sum 21 18 _hT) (.step 52 (.sum 20 17 _hU) (.sum 17 17 _hV))))))) (.sum 17 17 (_x2 _hV 241 0x681a78070403 1 0x740fb0008100c4c027000b7029b8068401))) (.step 40 (.sum 16 4 0x80504056081a0816) (.step 48 (.sum 16 10 (_x0 _hZ 129 0x60019)) (.step 53 (.sum 18 18 (_x2 _hW 235 0xe0355c015b80f6a05dc003 93 0x1b0d87c050a004e81f3401)) (.step 50 (.sum 22 17 (_x0 _hX 265 0x1368074da01c2ec170520603a40f)) (.step 46 (.step 54 (.sum 17 9 _h02) (.step 52 (.sum 19 18 (_x2 _h01 230 0x800d1680e8300100006030043603 40 0x2c01)) (.step 55 (.sum 16 4 0x806e4068081a0816) (.sum 19 16 _h00)))) (.sum 17 17 _h03)))))))) (.step 44 (.step 43 (.sum 19 17 (_x0 _h01 77 0xb0140000c060086c0607074020340602018010b03e10008240084c05)) (.step 46 (.step 40 (.sum 16 4 0x80504056081a0816) (.step 50 (.sum 20 17 (_x2 _hY 172 0x53014000060d8023b0784b01e1b80211 12 0x370000000071)) (.step 54 (.sum 17 9 _h04) (.sum 17 17 _h05)))) (.sum 19 17 _h06))) (.step 42 (.step 45 (.sum 15 12 _h07) (.sum 18 18 _h08)) (.step 43 (.sum 21 18 _h09) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 18 16 _h0a)))))) (.step 34 (.step 24 (.sum 17 16 0x826041281090d0445018320a2404810221010240782034e8122408180289004e000) (.sum 17 16 0x826041281090d0447418320a1404d2024081108081203c101a2408400289004e000)) (.step 34 (.step 46 (.step 47 (.sum 15 8 _hN) (.step 56 (.sum 14 6 0x41c185c21108108010802) (.step 25 (.step 43 (.step 57 (.sum 19 17 _h0b) (.sum 22 17 _h0c)) (.step 40 (.sum 16 4 0x80504056081a0816) (.step 49 (.step 48 (.sum 17 9 (_x0 _h02 105 0x66a02b507)) (.step 53 (.sum 20 17 _h0d) (.step 39 (.sum 17 16 _h0e) (.step 50 (.sum 22 17 (_x2 _hX 310 0x9b403a6482a02609 177 0x1)) (.sum 17 9 (_x0 _h02 105 0x88042e0fb507)))))) (.step 50 (.sum 19 18 (_x0 _hS 183 0x4c078880e00006030040e1e800000d)) (.step 54 (.sum 17 9 (_x0 _h02 105 0x6a0e3507)) (.step 39 (.step 58 (.step 41 (.sum 13 3 0x4149040812) (.step 51 (.sum 21 18 (_x0 _hT 295 0x12e02a97015)) (.sum 18 16 _h0f))) (.step 52 (.sum 19 18 (_x0 (_x0 (_x0 _h01 305 0x1001a2d011) 192 0xe076150341e03) 40 0x2c01)) (.sum 17 17 (_x2 _h03 256 0xd0341015 1 0x801db8068401)))) (.step 52 (.sum 19 18 (_x2 _h01 210 0x800d11c060d8100000603004360300001 40 0x2c01)) (.step 55 (.sum 16 4 0x806e4068081a0816) (.sum 19 16 _h00))))))))) (.step 44 (.step 43 (.sum 20 17 0x8805610858090702305e0104c0104a00848030320502a0b82601022020200901e0101a110181180e1b800) (.step 40 (.sum 16 4 0x80504056081a0816) (.step 49 (.step 48 (.sum 17 9 (_x0 _h02 105 0x66a02b507)) (.step 53 (.sum 20 17 _h0d) (.step 39 (.sum 17 16 _h0e) (.step 50 (.sum 22 17 (_x0 _hX 179 0x4da01d32415013048000000000004480a00000c03c0111d0f)) (.sum 17 9 (_x0 _h02 105 0x88042e0fb507)))))) (.step 50 (.sum 19 18 (_x2 _hS 269 0x1301e2601 183 0xd)) (.step 54 (.sum 17 9 (_x0 _h02 105 0x6a0e3507)) (.step 39 (.step 58 (.step 41 (.sum 13 3 0x4149040812) (.step 51 (.sum 21 18 (_x0 _hT 295 0x12e02a97015)) (.sum 18 16 _h0f))) (.step 52 (.sum 19 18 (_x2 _h01 192 0x200345a02204028000180c010d80c150341e03 40 0x2c01)) (.sum 17 17 (_x2 _h03 256 0xd0341015 1 0x801db8068401)))) (.step 52 (.sum 19 18 (_x2 _h01 212 0x2003447018360402c0480c020c00e150f 40 0x2c01)) (.step 55 (.sum 16 4 0x806e4068081a0816) (.sum 19 16 _h00))))))))) (.step 43 (.sum 17 8 0x802b0816010b818440819020b020542018) (.step 24 (.sum 12 2 0x858830) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 18 16 _h0a)))))))) (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 14 10 (_x0 _hI 43 0x1034439103dc1a103cc0d)) (.sum 18 16 (_x2 _h0f 217 0x64000000054e809 2 0x3d00e8001)))) (.step 43 (.sum 19 18 (_x2 _h01 192 0x2002b5a00820020000180c010d80c150341e03 1 0x160081e0105401)) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 18 16 _h0g))))) (.step 34 (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 15 12 _hP) (.sum 18 17 0x1205410148104c041280848441109034240b0382804088101a0e0488810180287006c40108802))) (.sum 18 17 0x3205e0c130304a06121c044320a040240c08860206c078301a4a049b81064038700868011b802)) (.step 34 (.step 47 (.sum 20 16 0x8205e0104c0104a00848090441b82c168282602401022020200901e0101a188124100c4700a52004) (.step 24 (.step 43 (.step 57 (.sum 19 17 (_x0 _h0b 172 0x500b8e0090000603004260300001)) (.sum 22 17 (_x0 _h0c 221 0x781e00000c0300101201800001))) (.step 40 (.sum 16 4 0x80504056081a0816) (.step 49 (.step 46 (.step 48 (.sum 17 9 (_x0 _h02 103 0x1800000019)) (.step 53 (.sum 20 17 (_x0 _h0d 261 0x48064c00348805)) (.step 39 (.sum 17 16 _h0e) (.step 50 (.sum 22 17 (_x0 _hX 310 0x9b403a6482a02609)) (.sum 17 9 (_x0 _h02 103 0x2201000008803)))))) (.sum 17 17 0x985c0831401402098104a0424120b080501022101024078c024481004061a02900084802)) (.step 50 (.sum 19 18 (_x0 _hS 183 0x4c078880e00006030040e1e000000d)) (.step 46 (.step 58 (.step 39 (.step 41 (.sum 13 3 0x4149040812) (.step 51 (.sum 21 18 (_x0 _hT 295 0x12e02a97015)) (.sum 18 16 (_x0 _h0f 217 0x6a075a81d)))) (.step 54 (.sum 17 9 _h02) (.step 52 (.sum 19 18 (_x2 _h01 230 0x800d1680e8300100006030043603 40 0x2c01)) (.sum 17 9 (_x0 _h02 105 0x88022e0a3507))))) (.step 52 (.sum 19 18 (_x0 (_x0 (_x0 _h01 305 0x1001a2d011) 192 0xe074150341e03) 40 0x2c01)) (.step 55 (.sum 16 4 0x806e4068081a0816) (.sum 19 16 _h00)))) (.sum 17 17 _h03)))))) (.step 44 (.step 43 (.step 57 (.sum 17 16 _h0h) (.sum 22 17 (_x2 _h0c 311 0x6405 221 0x1903b))) (.step 46 (.step 40 (.sum 16 4 0x80504056081a0816) (.step 50 (.sum 20 17 (_x2 _hY 172 0x53014000060d8023b0784b01e1b80211 12 0x370000000071)) (.step 54 (.sum 17 9 _h04) (.sum 17 17 _h05)))) (.sum 19 17 _h06))) (.step 42 (.step 45 (.sum 15 12 _h07) (.sum 18 18 _h08)) (.step 43 (.sum 21 18 _h09) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 18 16 _h0a))))))) (.step 34 (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 15 12 _hP) (.sum 18 16 (_x2 _h0f 164 0xc80000000a960020001818022a03 2 0x3d00e8001)))) (.step 43 (.sum 19 18 (_x0 (_x0 (_x0 _h01 307 0x40056b401) 192 0x1c000150341e03) 1 0x160081e0105401)) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 18 16 (_x0 _h0g 200 0x1e0100001828027203))))) (.step 34 (.step 47 (.sum 16 9 0x905e2844082e28283024480c380a28062804) (.step 56 (.sum 18 17 0x1c070c8178304c0c12818484a110c82810090302218081b01e0c069b81064038700868011b802) (.step 44 (.step 43 (.step 57 (.sum 17 16 (_x0 _h0h 138 0xd8174c048000c18024c06001d)) (.sum 22 17 (_x0 _h0c 221 0x1901401e0780000300c0041d83d))) (.step 46 (.step 40 (.sum 16 4 0x80504056081a0816) (.step 50 (.sum 20 17 (_x2 _hY 172 0x53014000060d8023b0784b06a1b80211 12 0x370000000071)) (.step 54 (.sum 17 9 (_x0 _h04 87 0x1d)) (.sum 17 17 (_x0 _h05 189 0x1d))))) (.sum 19 17 (_x0 _h06 211 0x1d)))) (.step 42 (.step 45 (.sum 15 12 (_x0 _h07 106 0x21c8403)) (.sum 18 18 (_x0 _h08 199 0x310e4c403))) (.step 43 (.sum 21 18 _h09) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 18 16 (_x0 _h0a 182 0x1d)))))))) (.step 34 (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 15 12 _hP) (.sum 19 16 0x240a81014af02f0104c0209402120481a1b82c1b0505009008110101a1b024bc031a80552004))) (.step 24 (.step 43 (.sum 19 18 (_x0 (_x0 (_x0 _h01 307 0x40056b401) 241 0x5) 40 0x2c01)) (.step 40 (.sum 16 4 0x80504056081a0816) (.step 48 (.sum 16 10 (_x0 _hZ 129 0x60019)) (.step 53 (.sum 18 18 (_x0 _hW 93 0x380d570056e03dd01b6603800030500434061b0d87c050a004e81f3401)) (.step 50 (.sum 22 17 (_x0 _hX 200 0x26d00e9b40385d82e0a40c05501c0000180780209803)) (.step 46 (.step 54 (.sum 17 9 _h02) (.step 52 (.sum 19 18 (_x0 (_x0 (_x0 _h01 305 0x1001a2d01d) 241 0x5) 40 0x2c01)) (.step 55 (.sum 16 4 0x806e4068081a0816) (.sum 19 16 _h00)))) (.sum 17 17 _h03))))))) (.step 44 (.step 43 (.sum 19 18 (_x2 _hS 173 0x200c8801d1901022038000180c010780c020342a03 77 0x200084c05)) (.step 46 (.step 40 (.sum 16 4 0x80504056081a0816) (.step 50 (.sum 20 17 (_x2 _hY 172 0x53014000060d8023b0784b01e1b80211 12 0x370000000071)) (.step 54 (.sum 17 9 _h04) (.sum 17 17 _h05)))) (.sum 19 17 _h06))) (.step 42 (.step 45 (.sum 15 12 _h07) (.sum 18 18 _h08)) (.step 43 (.sum 21 18 _h09) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 18 16 _h0a))))))) (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 15 12 _hP) (.sum 19 16 0x240a81014b202f0104c0209402120082209034390583a0a0b0120101a1d024c8031c00556004))) (.step 41 (.sum 13 3 0x4149040812) (.step 59 (.step 43 (.step 56 (.sum 17 20 0x4038101d880a5605e08260412810901042081e080e87050901e080d0a0491020b00e28041801110043000) (.step 25 (.sum 22 17 0x2d0708601587905e0141300504a00a1200504419e0c80302e0280a8248260280802d01e014068430180f20387f800) (.step 44 (.sum 20 17 0x1085809070880562305e0104c0104a0084801044030320502a0b826020200901e0101a110181180e1c800) (.step 24 (.sum 12 2 0x858830) (.step 42 (.sum 16 20 0xc054205840764052104c104a08481042103c203a603678308828a024901e101a7810600a78026000) (.sum 19 19 0x48150b02c50056080ec0413008250084802084040f0101d0903401064320b00c15020200203428060300510000)))))) (.sum 18 20 0xc0158c07630148304c0c12818480c108303c180e8282e1e0b128286c078301a18058f81236040d00a360099000)) (.step 43 (.step 24 (.sum 19 21 0x400561c0ec10148602f0104c02094021202422038400707c1c0e050180082a1203c04068400c03012090201803824010f000) (.sum 19 20 0x800ac681d820290104c02094021203c22068400d07c340e030180082a1203c04068400c048100c01428018240119000)) (.step 46 (.step 40 (.sum 16 4 0x80504056081a0816) (.step 48 (.sum 17 9 (_x0 _h02 103 0x1800000019)) (.step 50 (.sum 18 18 0x80190b06040140405204130104a0212010440a0b0202824078401808048481016038080a12008c800) (.step 54 (.sum 17 9 (_x0 _h02 105 0x6a0e3507)) (.step 52 (.sum 17 18 0x300d0b06c2029041302094084808220a0b04050901e080d0c060402448102c07020289004c800) (.sum 19 17 0x30068480a42413048250484812088160b8b4162d828a203c24068300b2d81251020ac029440155000)))))) (.sum 18 17 (_x2 _h0g 253 0x1002e6000c8807 85 0x70340d00844053a07cc00206018d))))))))))))))))) (.step 47 (.step 41 (.sum 13 3 0x4149040812) (.step 42 (.sum 18 16 0x7c15060527c178184c06128f8365a0a2102436078181a54048e8103e031a00a40010e802) (.sum 18 14 0x241502052c4178084c0212848343a0b078282c090081a1c049880c7002ac004))) (.step 43 (.sum 19 16 0x900ac7c17808260104a010542209810100901e02034240600409048101f01c06018240111000) (.step 40 (.sum 16 4 0x80504056081a0816) (.sum 20 15 0x90050180560904c0904a0802e1682c3a028120205101e0301643012288102f00a288024d000))))))))
  h (by decide +kernel)
end F3log78xL3

theorem logF3x78 {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:g=8 → r=6 → w=10 → k=5 → i=0 → a=0 → e=0 → 3≤m)
 (floor:m-(m-w)%2≤H)
 (fee:0<u → r+i<2*g → min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)≤H) :
 0≤29*i-28*v+9*k+13*r-6*e-5*w-9*g+9*D+(g-g%16)+H+2*(a-a%2):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,large⟩:=mid
 norm_num at gd zd ord cs
 have cutF3 : u≤0 ∨ 2*g≤r+i ∨ m+u-1≤H ∨ m+g-(r+i)/2-1≤H ∨ 2*r-e-a≤H:=by
  clear * - fee
  by_cases hu:0<u
  · by_cases hr:r+i<2*g
    · have f:=fee hu hr
      simp only [min_le_iff] at f
      rcases f with (h|h)|h <;> omega
    · omega
  · omega
 have ed : u%2=(k-r+w)%2:=by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show u-(k-r+w)=z by omega]
  exact Int.emod_eq_zero_of_dvd (dvd_trans (by decide : (2:ℤ) ∣ 8) zd)
 have lo78:=lo
 rw [ed] at lo78
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f17 : 0 ≤ (-1)*g + (16)*(g/16) + (8) := by clear * - gd;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : 0 ≤ i + m := by clear * - ml;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f36 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f42 : 0 ≤ i + t := by clear * - tl;omega
  have f43 : 0 ≤ k + (-1)*r + w + D + (-2)*((k-r+w)/2) := by clear * - lo78;omega
  have f45 : 0 ≤ (-1)*k + r + (-1)*w + (2)*((k-r+w)/2) + (1) := by clear * - ii;omega
  have f46 : 0 ≤ r + (-1)*t + (-2)*xx0 := by clear * - rt;omega
  have f47 : 0 ≤ (-1)*r + t + (2)*xx0 := by clear * - rt;omega
  have f49 : 0 ≤ yn := by clear * - yn₀;omega
  have f52 : 0 ≤ a + m + (-2)*t + (-1)*yn := by clear * - factor;omega
  have f53 : 0 ≤ (-1)*m + H + (1) := by clear * - floor;omega
  have f54 : 0 ≤ (-1)*w + H + (-2)*((m-w)/2) := by clear * - floor;omega
  have f56 : 0 ≤ w + (-1)*m + (2)*((m-w)/2) + (1) := by clear * - ii;omega
  have f57 : 0 ≤ i + r + (-2)*((r+i)/2) := by clear * - ii;omega
  have f58 : 0 ≤ (-1)*i + (-1)*r + (2)*((r+i)/2) + (1) := by clear * - ii;omega
  have f60 : 0 ≤ (-29)*i + (28)*v + (-9)*k + (-13)*r + (6)*e + (5)*w + (9)*g + (-9)*D + (-1)*H + (-16)*(g/16) + (-4)*(a/2) + (-1) := by clear * - bad;omega
  have f61 : (0 ≤ (-1)*(g/16) + (-1) ∨ 0 ≤ (g/16)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*((r-e)/2) + (-1) ∨ 0 ≤ ((r-e)/2)) := by clear * - ii;omega
  have f63 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f64 : (0 ≤ (-1)*((k-r+w)/2) + (-1) ∨ 0 ≤ ((k-r+w)/2)) := by clear * - ii;omega
  have f66 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f67 : (0 ≤ (-1)*((r+i)/2) ∨ 0 ≤ ((r+i)/2) + (-1)) := by clear * - ii;omega
  have f68 : (0 ≤ (-1)*((m-w)/2) + (-1) ∨ 0 ≤ ((m-w)/2)) := by clear * - ii;omega
  have f69 : (0 ≤ (-1)*xx0 ∨ 0 ≤ xx0 + (-1)) := by clear * - ii;omega
  have f70 : (0 ≤ (-1)*((m-w)/2) ∨ 0 ≤ ((m-w)/2) + (-1)) := by clear * - ii;omega
  exact F3log78xL0.cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 7 (.branch 6 (.leaf e) (.leaf w)) (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))))) (.branch 15 (.branch 12 (.branch 11 (.leaf m) (.leaf t)) (.branch 13 (.leaf xx0) (.branch 14 (.leaf yn) (.leaf H)))) (.branch 18 (.branch 16 (.leaf ((r-e)/2)) (.branch 17 (.leaf (g/16)) (.leaf (a/2)))) (.branch 19 (.leaf ((m-w)/2)) (.branch 20 (.leaf ((r+i)/2)) (.leaf ((k-r+w)/2))))))) ⟨⟨⟨⟨⟨f0,f2⟩,⟨f4,⟨f6,f7⟩⟩⟩,⟨⟨f8,f9⟩,⟨f10,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f17,f22⟩,⟨f27,⟨f28,f30⟩⟩⟩,⟨⟨f31,⟨f32,f33⟩⟩,⟨f35,⟨f36,f42⟩⟩⟩⟩⟩,⟨⟨⟨⟨f43,f45⟩,⟨f46,⟨f47,f49⟩⟩⟩,⟨⟨f52,f53⟩,⟨f54,⟨f56,f57⟩⟩⟩⟩,⟨⟨⟨f58,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩,⟨⟨f64,⟨f66,f67⟩⟩,⟨f68,⟨f69,f70⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f17 : 0 ≤ (-1)*g + (16)*(g/16) + (8) := by clear * - gd;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f30 : 0 ≤ i + m := by clear * - ml;omega
  have f31 : 0 ≤ g + (-8) := by clear * - ge gd;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f40 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
  have f53 : 0 ≤ (-1)*m + H + (1) := by clear * - floor;omega
  have f57 : 0 ≤ i + r + (-2)*((r+i)/2) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*u ∨ (0 ≤ i + r + (-2)*g ∨ (0 ≤ (-1)*u + (-1)*m + H + (1) ∨ (0 ≤ (-1)*g + (-1)*m + H + ((r+i)/2) + (1) ∨ 0 ≤ (-2)*r + e + a + H)))) := by clear * - cutF3;omega
  have f60 : 0 ≤ (-29)*i + (28)*v + (-9)*k + (-13)*r + (6)*e + (5)*w + (9)*g + (-9)*D + (-1)*H + (-16)*(g/16) + (-4)*(a/2) + (-1) := by clear * - bad;omega
  exact F3log78xL1.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf D))) (.branch 14 (.branch 13 (.leaf m) (.leaf H)) (.branch 15 (.leaf (g/16)) (.branch 16 (.leaf (a/2)) (.leaf ((r+i)/2))))))) ⟨⟨⟨⟨f0,f2⟩,⟨f6,f11⟩⟩,⟨⟨f12,f13⟩,⟨f17,⟨f21,f22⟩⟩⟩⟩,⟨⟨⟨f27,f30⟩,⟨f31,⟨f34,f35⟩⟩⟩,⟨⟨f40,f53⟩,⟨f57,⟨f59,f60⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f17 : 0 ≤ (-1)*g + (16)*(g/16) + (8) := by clear * - gd;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f30 : 0 ≤ i + m := by clear * - ml;omega
  have f31 : 0 ≤ g + (-8) := by clear * - ge gd;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f37 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
  have f55 : 0 ≤ (-1)*m + H + (1) := by clear * - floor;omega
  have f56 : 0 ≤ (-1)*w + H + (-2)*((m-w)/2) := by clear * - floor;omega
  have f58 : 0 ≤ w + (-1)*m + (2)*((m-w)/2) + (1) := by clear * - ii;omega
  have f62 : 0 ≤ (-29)*i + (28)*v + (-9)*k + (-13)*r + (6)*e + (5)*w + (9)*g + (-9)*D + (-1)*H + (-16)*(g/16) + (-4)*(a/2) + (-1) := by clear * - bad;omega
  have f63 : (0 ≤ (-1)*((r-e)/2) + (-1) ∨ 0 ≤ ((r-e)/2)) := by clear * - ii;omega
  have f64 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f66 : (0 ≤ (-1)*((m-w)/2) + (-1) ∨ 0 ≤ ((m-w)/2)) := by clear * - ii;omega
  have f67 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f68 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f69 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  have f70 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
  have f71 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f72 : (0 ≤ (-1)*k ∨ 0 ≤ k + (-1)) := by clear * - ii;omega
  have f73 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  exact F3log78xL2.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf D)) (.branch 11 (.leaf m) (.leaf H))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/16))) (.branch 15 (.leaf (a/2)) (.leaf ((m-w)/2)))))) ⟨⟨⟨⟨⟨f0,f2⟩,⟨f3,f4⟩⟩,⟨⟨f6,f7⟩,⟨f8,f9⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f17,f27⟩⟩,⟨⟨f30,f31⟩,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨⟨f36,f37⟩,⟨f42,f55⟩⟩,⟨⟨f56,f58⟩,⟨f62,f63⟩⟩⟩,⟨⟨⟨f64,f66⟩,⟨f67,f68⟩⟩,⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f14 : 0 ≤ g + (-8)*(g/8) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (8)*(g/8) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (16)*(g/16) + (8) := by clear * - gd;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f30 : 0 ≤ i + m := by clear * - ml;omega
  have f31 : 0 ≤ g + (-8) := by clear * - ge gd;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
  have f42 : 0 ≤ k + (-1)*r + w + D + (-2)*((k-r+w)/2) := by clear * - lo78;omega
  have f44 : 0 ≤ (-1)*k + r + (-1)*w + (2)*((k-r+w)/2) + (1) := by clear * - ii;omega
  have f45 : 0 ≤ r + (-1)*t + (-2)*xx0 := by clear * - rt;omega
  have f46 : 0 ≤ (-1)*r + t + (2)*xx0 := by clear * - rt;omega
  have f48 : 0 ≤ yn := by clear * - yn₀;omega
  have f49 : 0 ≤ (-1)*yn + (1) := by clear * - yn₁;omega
  have f50 : 0 ≤ (-1)*a + (-1)*m + (2)*t + yn := by clear * - factor;omega
  have f51 : 0 ≤ a + m + (-2)*t + (-1)*yn := by clear * - factor;omega
  have f52 : (0 ≤ g + (-16) ∨ (0 ≤ (-1)*r + (5) ∨ (0 ≤ r + (-7) ∨ (0 ≤ (-1)*w + (9) ∨ (0 ≤ w + (-11) ∨ (0 ≤ (-1)*k + (4) ∨ (0 ≤ k + (-6) ∨ (0 ≤ i + (-1) ∨ (0 ≤ a + (-1) ∨ (0 ≤ e + (-1) ∨ 0 ≤ m + (-3))))))))))) := by clear * - special ge gd ii an en;omega
  have f53 : 0 ≤ (-1)*m + H + (1) := by clear * - floor;omega
  have f57 : 0 ≤ i + r + (-2)*((r+i)/2) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*u ∨ (0 ≤ i + r + (-2)*g ∨ (0 ≤ (-1)*u + (-1)*m + H + (1) ∨ (0 ≤ (-1)*g + (-1)*m + H + ((r+i)/2) + (1) ∨ 0 ≤ (-2)*r + e + a + H)))) := by clear * - cutF3;omega
  have f60 : 0 ≤ (-29)*i + (28)*v + (-9)*k + (-13)*r + (6)*e + (5)*w + (9)*g + (-9)*D + (-1)*H + (-16)*(g/16) + (-4)*(a/2) + (-1) := by clear * - bad;omega
  have f61 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*(g/16) ∨ 0 ≤ (g/16) + (-1)) := by clear * - ii;omega
  have f63 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f64 : (0 ≤ (-1)*((k-r+w)/2) + (4) ∨ 0 ≤ ((k-r+w)/2) + (-5)) := by clear * - ii;omega
  have f65 : (0 ≤ (-1)*(g/8) + (1) ∨ 0 ≤ (g/8) + (-2)) := by clear * - ii;omega
  have f66 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
  have f67 : (0 ≤ (-1)*((r-e)/2) + (3) ∨ 0 ≤ ((r-e)/2) + (-4)) := by clear * - ii;omega
  have f68 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f69 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f70 : (0 ≤ (-1)*((r-e)/2) + (4) ∨ 0 ≤ ((r-e)/2) + (-5)) := by clear * - ii;omega
  have f71 : (0 ≤ (-1)*((r-e)/2) + (5) ∨ 0 ≤ ((r-e)/2) + (-6)) := by clear * - ii;omega
  have f72 : (0 ≤ (-1)*(g/8) + (2) ∨ 0 ≤ (g/8) + (-3)) := by clear * - ii;omega
  have f73 : (0 ≤ (-1)*((k-r+w)/2) + (15) ∨ 0 ≤ ((k-r+w)/2) + (-16)) := by clear * - ii;omega
  have f74 : (0 ≤ (-1)*(g/8) + (3) ∨ 0 ≤ (g/8) + (-4)) := by clear * - ii;omega
  have f75 : (0 ≤ (-1)*k + (10) ∨ 0 ≤ k + (-11)) := by clear * - ii;omega
  have f76 : (0 ≤ (-1)*((r-e)/2) + (7) ∨ 0 ≤ ((r-e)/2) + (-8)) := by clear * - ii;omega
  have f77 : (0 ≤ (-1)*(g/16) + (1) ∨ 0 ≤ (g/16) + (-2)) := by clear * - ii;omega
  have f78 : (0 ≤ (-1)*k + (5) ∨ 0 ≤ k + (-6)) := by clear * - ii;omega
  have f79 : (0 ≤ (-1)*w + (11) ∨ 0 ≤ w + (-12)) := by clear * - ii;omega
  have f80 : (0 ≤ (-1)*((r-e)/2) + (8) ∨ 0 ≤ ((r-e)/2) + (-9)) := by clear * - ii;omega
  have f81 : (0 ≤ (-1)*xx0 + (2) ∨ 0 ≤ xx0 + (-3)) := by clear * - ii;omega
  exact F3log78xL3.cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf r)))) (.branch 8 (.branch 6 (.leaf e) (.branch 7 (.leaf w) (.leaf g))) (.branch 9 (.leaf a) (.branch 10 (.leaf z) (.leaf u))))) (.branch 17 (.branch 14 (.branch 12 (.leaf D) (.branch 13 (.leaf m) (.leaf t))) (.branch 15 (.leaf xx0) (.branch 16 (.leaf yn) (.leaf H)))) (.branch 20 (.branch 18 (.leaf ((r-e)/2)) (.branch 19 (.leaf (g/16)) (.leaf (g/8)))) (.branch 21 (.leaf (a/2)) (.branch 22 (.leaf ((r+i)/2)) (.leaf ((k-r+w)/2))))))) ⟨⟨⟨⟨⟨f0,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f11⟩,⟨f12,f13⟩⟩,⟨⟨f14,f15⟩,⟨f17,f21⟩⟩⟩⟩,⟨⟨⟨f22,⟨f27,f30⟩⟩,⟨⟨f31,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨f42,f44⟩,⟨f45,f46⟩⟩⟩⟩⟩,⟨⟨⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f57⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f61,f62⟩⟩,⟨⟨f63,f64⟩,⟨f65,f66⟩⟩⟩⟩,⟨⟨⟨f67,⟨f68,f69⟩⟩,⟨⟨f70,f71⟩,⟨f72,f73⟩⟩⟩,⟨⟨⟨f74,f75⟩,⟨f76,f77⟩⟩,⟨⟨f78,f79⟩,⟨f80,f81⟩⟩⟩⟩⟩⟩

namespace FP2x940
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.branch 4 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 10)))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 10))))) (.branch 7 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.branch 10 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 11))) (.num (4))))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.le (.num 0) (.add (.var 9) (.num (1))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 12))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))))) (.branch 15 (.leaf (.le (.num 0) (.var 7))) (.branch 16 (.leaf (.le (.num 0) (.mulL (-1) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))))))) (.branch 20 (.branch 18 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2)))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-1) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 9))) (.mulL (-8) (.var 11))) (.mulL (-2) (.var 12))) (.num (-1))))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11)))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (-1)))) (.le (.num 0) (.var 12)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 10))) (.le (.num 0) (.add (.var 10) (.num (-1)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 20 (.sum 15 3 0x100a040e0814) (.step 21 (.sum 13 3 0x40a9030812) (.step 18 (.step 17 (.sum 15 11 0x40aa014082640492089410201e2018201b0011800) (.sum 16 12 0x302ac028182610245822601e5016281018063804f802a800)) (.step 13 (.step 22 (.sum 18 13 0x802c200aa002810099002414070a81a2a04890100e03840089c008a800) (.sum 17 14 0x1e058502aa0140a099003c101a500b040489020780a5003120133004f800)) (.step 17 (.sum 16 12 0x302ac028182660243822601e381a2810200c1806f8027000) (.sum 16 12 0x302ac028182660242022601e381a281018063804f802a800))))))
  h (by decide +kernel)
end FP2x940
namespace FP2x941
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.var 1))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 12)))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 12))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 14)))))) (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 14))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 13))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10)))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))) (.leaf (.le (.num 0) (.add (.var 11) (.num (1)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 15))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 15))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 16)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 16))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6))))))) (.branch 23 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.branch 24 (.leaf (.le (.num 0) (.mulL (-1) (.var 9)))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-1) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7))))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-4) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 11))) (.mulL (-8) (.var 13))) (.mulL (-2) (.var 16))) (.num (-1))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (2)))) (.le (.num 0) (.add (.var 12) (.num (-3))))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (-1)))) (.le (.num 0) (.var 16)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 15))) (.le (.num 0) (.add (.var 15) (.num (-1))))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (1)))) (.le (.num 0) (.add (.var 14) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 13))) (.le (.num 0) (.add (.var 13) (.num (-1))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 21 (.step 26 (.step 30 (.step 31 (.step 32 (.step 33 (.sum 13 3 0x4109050812) (.step 34 (.sum 15 13 _h0i) (.step 27 (.sum 16 15 _h0j) (.step 35 (.sum 15 15 _h0k) (.step 36 (.sum 15 16 _h0l) (.step 37 (.sum 15 16 _h0m) (.sum 17 15 0x1012820902846101d1a0c90060082e041602088f040081c100d0a042b004b000))))))) (.step 38 (.sum 13 5 0x104c41920b101880a) (.step 39 (.sum 15 15 0x81390262840107420d041808284040206840c08122020403a8012000) (.sum 14 6 0x813903e20c8816203080a)))) (.step 39 (.sum 17 15 0x58139e07c283a2418040a85050a020140d16060702448103c07340233004b000) (.step 40 (.sum 15 4 0x80a0813840d0816) (.sum 15 12 0x80a020e841a1032106020a10100812202060228012000)))) (.step 33 (.sum 13 3 0x4109050812) (.sum 15 12 _h0n))) (.sum 17 13 0x283a3c1a120c13058102a1414280805034381224081602330043800)) (.step 26 (.step 30 (.step 33 (.sum 13 3 0x4109050812) (.step 31 (.step 32 (.step 34 (.sum 15 13 _h0i) (.step 28 (.sum 16 15 (_x0 _h0j 145 0x2001203f003e00000007)) (.step 27 (.sum 16 15 (_x0 _h0j 178 0x1000901f801f)) (.step 35 (.sum 15 15 _h0k) (.step 36 (.sum 15 16 (_x0 _h0l 167 0x200240fc01f)) (.step 37 (.sum 15 16 _h0m) (.sum 15 13 0x204a107420e0819083010582099010081a202060228012000))))))) (.step 38 (.sum 13 5 0x104c41920b101880a) (.sum 15 13 0x104c4080410841d0834106420c1010081a2020203a8012000))) (.step 39 (.sum 15 14 0x1027203e208420e841a08304040206840c1010201ca0228012000) (.sum 15 13 0x204e208420e841a10321060808040d0816202060228012000)))) (.step 33 (.sum 13 3 0x4109050812) (.sum 15 12 _h0n))) (.sum 16 13 0x183a50343830582c082a18286020181a181228102808f8022000)))
  h (by decide +kernel)
end FP2x941
namespace FP2x942
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 2))))) (.branch 4 (.leaf (.le (.num 0) (.var 5))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 10)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.branch 8 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 12))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 12))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 11))) (.num (4))))) (.leaf (.le (.num 0) (.add (.var 9) (.num (1))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1))))) (.branch 14 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 7))) (.var 9))))))) (.branch 21 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-4) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 9))) (.mulL (-8) (.var 11))) (.mulL (-2) (.var 13))) (.num (-1))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 10)) (.num (1)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2))))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 19 (.sum 13 3 0x409903080e) (.step 20 (.sum 16 13 0x10283026182460221020381c181a1814280c08082006f8021000) (.step 21 (.step 22 (.step 23 (.sum 17 13 0xf82e5015280a0204c082410111608010340814300614028e00d3804) (.step 24 (.sum 15 13 0x2830505c80b081308242044207900e10161028204b0013000) (.sum 16 12 0x28303026182458221020601c101a08161814280cf8021800))) (.sum 16 13 0x402c3026182458221020381c081618141010280c2806f8021800)) (.sum 16 12 0x182a3026182458221020381c101a08161814280c2806f802))))
  h (by decide +kernel)
end FP2x942
namespace FP2x943
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 12))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 14))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 14))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 13))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))) (.branch 18 (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 15)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 15))) (.num (1))))) (.branch 21 (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 16))) (.num (1))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.mulL (-1) (.var 9))))) (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8)))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (5) (.var 0)) (.mulL (4) (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL (4) (.var 7))) (.num (2))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.branch 31 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-20) (.var 0)) (.mulL (12) (.var 1))) (.mulL (9) (.var 2))) (.mulL (-4) (.var 3))) (.mulL (-3) (.var 4))) (.mulL (-4) (.var 5))) (.var 6)) (.mulL (4) (.var 7))) (.mulL (-4) (.var 11))) (.mulL (-8) (.var 13))) (.mulL (-2) (.var 16))) (.num (-1))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1))))))))) (.branch 35 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 12))) (.le (.num 0) (.add (.var 12) (.num (-1)))))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (-1)))) (.le (.num 0) (.var 16))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (1)))) (.le (.num 0) (.add (.var 14) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (2)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))))))) (.branch 45 (.branch 42 (.branch 40 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 15))) (.le (.num 0) (.add (.var 15) (.num (-1)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 13))) (.le (.num 0) (.add (.var 13) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (2)))) (.le (.num 0) (.add (.var 14) (.num (-3))))))))) (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (7)))) (.le (.num 0) (.add (.var 15) (.num (-8)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (4)))) (.le (.num 0) (.add (.var 12) (.num (-5)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (3)))) (.le (.num 0) (.add (.var 14) (.num (-4)))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (4)))) (.le (.num 0) (.add (.var 14) (.num (-5))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (6)))) (.le (.num 0) (.add (.var 12) (.num (-7)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 14)) (.num (5)))) (.le (.num 0) (.add (.var 14) (.num (-6))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 31 (.step 32 (.step 33 (.sum 14 9 0x1842c10083e20d883240b0814603a006) (.step 34 (.sum 16 8 _h0o) (.step 35 (.sum 14 11 (_x0 _h1 57 0x82310f5c03300c00f2074019)) (.step 36 (.sum 13 3 0x4121054814) (.step 29 (.step 37 (.sum 18 14 0x98128504828118b04442108283c5a0e8083828088281c260685810780091800) (.sum 16 9 (_x2 _h0o 114 0x30128001 50 0xd))) (.sum 16 8 0x9040283e283a08382832302c480e380c)))))) (.step 36 (.sum 13 3 0x4121054814) (.step 38 (.step 39 (.step 33 (.sum 15 14 0x1421204ea09860f8c19302c204c408080b18141024a0390030804) (.sum 17 17 0x98421027101206080203c1c19040b0204c8022081008070202c381424090604270047000)) (.step 37 (.step 35 (.sum 17 17 0xd0464027081216080503e081e060c8805c4024200f04070302868122c082602a200c5802) (.step 29 (.step 40 (.sum 15 17 0x2050608c8128824083c507420c901810264044408040e081a202c20530014000) (.step 41 (.sum 17 17 _h0p) (.sum 15 15 _h0q))) (.step 42 (.step 40 (.sum 15 17 0x405090a9011a0261048107860e8c19182c404c8089010081c402c803b0014000) (.step 41 (.sum 17 17 _h0p) (.sum 15 15 _h0q))) (.sum 15 15 0xa1510251048408020f041d08326060808840e081a202440428012000)))) (.sum 16 9 (_x2 _h0o 115 0x18094001 50 0xd)))) (.step 37 (.sum 15 15 (_x0 _h0q 76 0x60003300800000000000280a507c0018007)) (.step 43 (.sum 15 4 0x80ac812840e0818) (.step 44 (.sum 15 15 (_x0 _h0q 76 0x1802b00e000c30e80038001001800006018007)) (.step 45 (.step 46 (.step 33 (.sum 16 15 0x2842505c205ac058183e1832102610203018101618140812280e20060804) (.sum 17 17 0xa042202d38160a090283c2c190809940442020140e0e060402c581430090601b00048000)) (.step 47 (.sum 15 15 (_x0 _h0q 76 0x3000b300800000000000280a507c0018007)) (.sum 17 17 0xe05e202d14120507858321013280884040281c1c0c08058b028601250050601b00048000))) (.step 47 (.step 46 (.sum 15 16 0x60b9817a02d10481078a0d90172024403c2070c0d180e1015601b0011800) (.sum 17 18 0x200b9e05e202d060f0306858301017060a840484022100f06070f034201240082202a00048000)) (.step 48 (.sum 15 4 0x80c0817840e0818) (.step 49 (.sum 16 14 0x4062c0603048183c103628326022101a28143012600a2806f0025000) (.step 50 (.sum 18 14 0x58192006210120203c060e00836280c880220807080182805040122c0394002) (.step 51 (.sum 15 15 (_x0 _h0q 76 0xd0017300800000000000280a507c0018007)) (.sum 16 14 0x20663048183c103628326022181c081828143012600a2806f0025000))))))))))))) (.step 32 (.step 33 (.sum 14 9 0x1842c10083620c902c205180e2022806) (.sum 16 13 0x6042503e183c10362832082c182a6022181c401430122806f002)) (.step 36 (.sum 13 3 0x4121054814) (.step 37 (.sum 15 15 0x81288242040407c20f041908304044207040d0814202440414055002) (.step 43 (.sum 15 4 0x80ac812840e0818) (.sum 16 13 0x40563048503e183c103628326022101c28143012600a2806f002))))))
  h (by decide +kernel)
end FP2x943

theorem payF2x94 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i):
 0 ≤ (20)*i+(-12)*b+(-9)*v+(4)*k+(3)*r+(1)*e+(-1)*w+(-4)*g+(4)*D+(1)*(g-g%8)+(3)*(if 0<g then e else 0)+(1)*(a-a%2) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f38 : (0 ≤ k + (-1)*r + w + D ∨ 0 ≤ (-1)*k + r + (-1)*w + D) := by clear * - zl;omega
  have f42 : 0 ≤ (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-1)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f43 : (0 ≤ (-1)*(g/8) + (-1) ∨ 0 ≤ (g/8)) := by clear * - ii;omega
  have f44 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f45 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  exact FP2x940.cert (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf D) (.leaf ((r-e)/2))) (.branch 12 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f4,⟨f5,f7⟩⟩⟩,⟨⟨f8,⟨f9,f10⟩⟩,⟨f11,⟨f12,f17⟩⟩⟩⟩,⟨⟨⟨f22,⟨f27,f28⟩⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f35,⟨f38,f42⟩⟩,⟨f43,⟨f44,f45⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f23 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
  have f25 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f31 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f33 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f38 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
  have f39 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
  have f41 : 0 ≤ (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f42 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f43 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f44 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f45 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f46 : (0 ≤ (-1)*(u/2) ∨ 0 ≤ (u/2) + (-1)) := by clear * - ii;omega
  have f47 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f48 : (0 ≤ (-1)*(u/2) + (1) ∨ 0 ≤ (u/2) + (-2)) := by clear * - ii;omega
  have f49 : (0 ≤ (-1)*(a/2) ∨ 0 ≤ (a/2) + (-1)) := by clear * - ii;omega
  have f50 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f51 : (0 ≤ (-1)*(g/4) + (1) ∨ 0 ≤ (g/4) + (-2)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*(g/8) ∨ 0 ≤ (g/8) + (-1)) := by clear * - ii;omega
  exact FP2x941.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf D))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 15 (.leaf (g/4)) (.branch 16 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f5⟩⟩⟩,⟨⟨f6,f7⟩,⟨f8,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f13,f14⟩,⟨f15,⟨f17,f20⟩⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,f28⟩,⟨f31,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f38,⟨f39,f41⟩⟩⟩⟩,⟨⟨⟨f42,f43⟩,⟨f44,⟨f45,f46⟩⟩⟩,⟨⟨f47,⟨f48,f49⟩⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f31 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f37 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f43 : 0 ≤ (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f44 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f45 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f46 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f47 : (0 ≤ (-1)*(g/4) + (1) ∨ 0 ≤ (g/4) + (-2)) := by clear * - ii;omega
  have f48 : (0 ≤ (-1)*k + (1) ∨ 0 ≤ k + (-2)) := by clear * - ii;omega
  have f49 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
  exact FP2x942.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 13 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,⟨f1,f3⟩⟩,⟨f5,⟨f7,f8⟩⟩⟩,⟨⟨f11,⟨f12,f14⟩⟩,⟨f15,⟨f17,f22⟩⟩⟩⟩,⟨⟨⟨f27,⟨f31,f34⟩⟩,⟨f35,⟨f36,f37⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f23 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
  have f25 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f31 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f33 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f41 : 0 ≤ (-20)*i + (12)*b + (9)*v + (-4)*k + (-3)*r + (-4)*e + w + (4)*g + (-4)*D + (-8)*(g/8) + (-2)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f42 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f43 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f44 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f45 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  have f46 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f47 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f48 : (0 ≤ (-1)*(g/4) + (1) ∨ 0 ≤ (g/4) + (-2)) := by clear * - ii;omega
  have f49 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f50 : (0 ≤ (-1)*(u/2) ∨ 0 ≤ (u/2) + (-1)) := by clear * - ii;omega
  have f51 : (0 ≤ (-1)*(u/2) + (1) ∨ 0 ≤ (u/2) + (-2)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*(a/2) ∨ 0 ≤ (a/2) + (-1)) := by clear * - ii;omega
  have f53 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*(g/8) ∨ 0 ≤ (g/8) + (-1)) := by clear * - ii;omega
  have f55 : (0 ≤ (-1)*(g/4) + (2) ∨ 0 ≤ (g/4) + (-3)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*(u/2) + (7) ∨ 0 ≤ (u/2) + (-8)) := by clear * - ii;omega
  have f57 : (0 ≤ (-1)*((r-e)/2) + (4) ∨ 0 ≤ ((r-e)/2) + (-5)) := by clear * - ii;omega
  have f58 : (0 ≤ (-1)*(g/4) + (3) ∨ 0 ≤ (g/4) + (-4)) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*(g/8) + (1) ∨ 0 ≤ (g/8) + (-2)) := by clear * - ii;omega
  have f60 : (0 ≤ (-1)*(g/4) + (4) ∨ 0 ≤ (g/4) + (-5)) := by clear * - ii;omega
  have f61 : (0 ≤ (-1)*((r-e)/2) + (6) ∨ 0 ≤ ((r-e)/2) + (-7)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*(g/4) + (5) ∨ 0 ≤ (g/4) + (-6)) := by clear * - ii;omega
  exact FP2x943.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf D))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 15 (.leaf (g/4)) (.branch 16 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f17,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f25,⟨f26,f27⟩⟩,⟨⟨f31,f33⟩,⟨f34,f35⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f45⟩⟩,⟨⟨f46,f47⟩,⟨f48,f49⟩⟩⟩⟩,⟨⟨⟨f50,⟨f51,f52⟩⟩,⟨f53,⟨f54,f55⟩⟩⟩,⟨⟨f56,⟨f57,f58⟩⟩,⟨⟨f59,f60⟩,⟨f61,f62⟩⟩⟩⟩⟩⟩
namespace FP2x930
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 2))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1)))))) (.branch 6 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.var 0) (.var 3))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4))))) (.leaf (.le (.num 0) (.add (.var 9) (.num (1)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (2) (.var 6))) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.mulL (-1) (.var 4))) (.mulL (2) (.var 6)))))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.add (.mulL (2) (.var 0)) (.var 4)) (.mulL (-2) (.var 6)))) (.le (.num 0) (.add (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 5))) (.mulL (-1) (.var 6))) (.var 7))))) (.branch 17 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.mulL (-1) (.var 7)))))) (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 4) (.num (-2))))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.mulL (-1) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.var 9)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 4))) (.alt (.le (.num 0) (.add (.var 4) (.num (-2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 6))) (.le (.num 0) (.add (.var 6) (.num (-2)))))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 10))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 3) (.num (-1)))) (.alt (.le (.num 0) (.mulL (-1) (.var 4))) (.alt (.le (.num 0) (.add (.var 4) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 6) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (434) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 9))) (.mulL (-126) (.var 10))) (.mulL (-1736) (.var 12))) (.mulL (-176) (.var 13))) (.num (-1))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 12)) (.num (-1)))) (.le (.num 0) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 11))) (.le (.num 0) (.add (.var 11) (.num (-1)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 26 (.sum 15 3 0x100d04100816) (.step 27 (.sum 13 4 0x81b2039014808) (.step 28 (.sum 13 3 0x40e1034814) (.step 21 (.step 15 (.step 19 (.step 24 (.sum 23 14 0x5801c273036d900680040c8ed01807e02e0a40541480881040f16b0122730181e20202e003287004) (.step 24 (.step 22 (.sum 22 14 _h0r) (.step 22 (.sum 22 13 (_x0 (_x0 (_x0 _h0r 265 0xb0070f5007) 166 0xd5) 46 0x1)) (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _h0r 279 0x1d) 166 0x41) 13 0x18c0247a802000000ed)) (.sum 23 13 _h0s)))) (.step 24 (.sum 22 14 (_x0 _h0r 12 0x26000000002f8018ed80c7a60106283c1500300000030c000cf)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 _h0t)) (.step 24 (.step 22 (.sum 23 14 0x5801c364036d900680040c84881807e02e26f0581480a8c48130520221bf03c1f8048d90060ed002) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 _h0t)) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 _h0u)))) (.step 24 (.sum 22 14 (_x2 _h0r 279 0x1d 15 0x540000000005f0033d3018f4c020ae064630091ea008000000b)) (.step 24 (.step 22 (.sum 22 14 (_x0 _h0r 1 0x6d000000001c100000000208000000000410007300f0d901c78801)) (.step 22 (.sum 22 13 (_x0 _h0u 23 0x3bc0f1f8004244030c601876c021080783a4061cc03451c07)) (.step 22 (.sum 22 14 0x1600e15a036d900d00083237e0c03f02e25c0b02902a312098290220fc048ad00c0b002076802) (.sum 22 13 _h0u)))) (.sum 22 14 (_x0 (_x0 (_x0 _h0t 265 0x1360044d807) 199 0xf) 12 0xcf))))))))) (.step 29 (.sum 13 4 0x81d2099014808) (.step 20 (.sum 22 14 (_x0 _h0t 155 0x7)) (.sum 22 14 (_x2 _h0t 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9))))) (.step 19 (.step 14 (.step 24 (.sum 22 14 (_x2 _h0r 276 0xab 2 0x93000000000be006182021e00382720c0e78123d40109b80471001)) (.step 24 (.sum 22 13 (_x0 _h0u 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (.step 24 (.sum 25 14 0x3700710f403400141903700c027605c0cd02a26f413100808887a03c08401c04200a03e40485250040a4800) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 (_x2 _h0t 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 24 (.step 22 (.sum 22 13 (_x0 _h0u 24 0x1de078fc00206e0186300c3b6010ab83a4f40c00001611605)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 (_x2 _h0t 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 (_x2 _h0u 122 0x3540000000023a000ff 1 0x7a80001800822001))))) (.step 24 (.sum 22 15 0x580385680db640340020c9d20300fc0b82902a702098d30201f80707e0142b40302c0082d60095d800) (.step 24 (.sum 22 14 (_x2 _h0r 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (.sum 25 14 0x3700710f403400141904ec0c019a05442e8261eb0110d8407805803802c01409280903700204cd004263800)))))))) (.step 24 (.sum 22 14 0x1600e0c1036d900d0008325140c03f02e0a40a8a18221e20782c01c2d60486080c2180199b804) (.step 24 (.sum 22 13 (_x0 _h0u 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (.step 24 (.sum 22 14 (_x2 _h0r 277 0x9b 12 0x148000000002f8018ed80c402010be03c1500309b00030c000cf)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.sum 22 14 (_x2 _h0t 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 24 (.step 22 (.sum 22 13 (_x0 _h0u 24 0x1de078fc00206e0186300c3b6010ab83a4f40c00001611605)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.sum 22 14 (_x2 _h0t 298 0xef 55 0x1d20006e4000000003bc000b7))) (.step 22 (.sum 12 2 0x83082c) (.sum 22 13 (_x2 _h0u 122 0x3540000000023a000ff 1 0x7a80001800822001))))) (.step 24 (.sum 22 14 (_x0 _h0r 13 0x2540000000017c00cf4c063d30080b01f0f002000000000000ed)) (.step 24 (.sum 22 14 (_x2 _h0r 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (.sum 22 13 (_x0 _h0u 1 0x3c750031b301855802122078530010160007c0001f600805001)))))))))) (.step 29 (.sum 13 4 0x81d2099014808) (.step 20 (.sum 22 14 (_x2 _h0t 298 0xef 55 0x71d20006e4000000003bc000b7)) (.sum 22 14 (_x2 _h0t 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9)))))) (.step 14 (.step 24 (.sum 23 15 0x2c00e10801b6c80340020646420c03f0170410220110381480600440a16b0122100182a80200d803246004) (.step 24 (.step 19 (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _h0r 166 0xae00000000195) 68 0xad0061080f) 13 0x2f)) (.step 22 (.step 15 (.sum 22 13 (_x0 _h0u 1 0x1de03c7e00106000c318063d30084201e0fa0180000019e00857801)) (.sum 22 13 (_x0 _h0u 1 0x8203c7e001000000ab40015a0007b00002c000538001ec00863001))) (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _h0r 278 0x41) 166 0xae00000000013) 13 0x6002453802000000ed)) (.step 15 (.sum 23 13 (_x2 _h0s 221 0x29 14 0x720000000000f60000a400000000069)) (.sum 22 13 (_x0 _h0u 1 0x7e0000000003540015a0007b0000ae0005380006e00822001)))))) (.step 15 (.step 20 (.sum 22 13 (_x0 _h0u 1 0x1de03c7e001000000c54070600084201e0fa0180000019e00857801)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))) (.step 20 (.sum 22 13 (_x0 _h0u 1 0x8203c7e001000000ab40715a0007b00002c000538001ec00863001)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))))) (.step 24 (.step 19 (.sum 22 14 (_x0 _h0r 13 0x1c80000000017c00c04c063b900400000006018000001f00007b)) (.sum 12 2 0x830826)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _h0t 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))) (.step 20 (.sum 22 14 (_x2 _h0t 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))))) (.step 24 (.step 22 (.sum 22 14 (_x0 _h0r 1 0x1d800000000376000000002dd004000000060180000012a00865001)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _h0t 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 12 2 0x830828)) (.step 20 (.sum 22 14 (_x2 _h0t 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 12 2 0x830828)))) (.step 22 (.sum 12 2 0x83082c) (.step 15 (.sum 22 13 (_x0 _h0u 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.step 20 (.sum 22 13 (_x0 _h0u 1 0x7e0000000003540715a0007b0000ae0005380006e00822001)) (.sum 12 2 0x82c828)))))) (.step 24 (.step 19 (.sum 22 15 0x580382d80db640340020ca240300fc0b82902a70209977020340070d001416c0307e0082d60095d800) (.sum 22 14 (_xL _h0u 22 13 0xe200f1f8004568062de00c4701f10800c4c003000000dd0001860018f))) (.step 24 (.step 22 (.sum 22 14 (_x0 _h0r 1 0x1d80000000001a000000003b9004000000060180000012a00865001)) (.step 22 (.sum 22 13 (_x0 _h0u 12 0x2b4078fc0020580186300c0d40188403c15c000000001680003b)) (.step 22 (.sum 22 15 0x580384200db640340020cb1e0300fc0b9fb02c494080a701c0a4060a701421003055008702018b5802) (.step 15 (.sum 22 13 (_x0 _h0u 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.sum 22 13 (_x0 _h0u 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (.step 22 (.sum 22 14 (_x0 _h0r 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (.step 22 (.sum 22 13 (_x0 _h0u 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (.step 22 (.step 19 (.sum 22 14 (_x2 _h0r 278 0x41 12 0x104000230022f80180980c7a6010410300c0048a70043e00004b)) (.sum 22 13 (_x0 _h0u 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (.sum 22 13 (_x0 _h0u 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))) (.step 24 (.sum 23 14 0x5801c1cf036d900680040c8cc81807e02e0a405414808818c0e16b0121cf01832a0200d803246004) (.step 24 (.step 19 (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _h0r 166 0xae00000000195) 68 0xad0061080f) 13 0x2f)) (.step 22 (.step 15 (.sum 22 13 (_x0 _h0u 1 0x1de03c7e00106000c318063d30084201e0fa0180000019e00857801)) (.sum 22 13 (_x0 _h0u 1 0x8203c7e001000000ab40015a0007b00002c000538001ec00863001))) (.step 22 (.sum 22 14 (_x0 (_x0 (_x0 _h0r 278 0x41) 166 0xae00000000013) 13 0x6002453802000000ed)) (.step 15 (.sum 23 13 (_x2 _h0s 221 0x29 14 0x720000000000f60000a400000000069)) (.sum 22 13 (_x0 _h0u 1 0x7e0000000003540015a0007b0000ae0005380006e00822001)))))) (.step 15 (.step 20 (.sum 22 13 (_x0 _h0u 1 0x1de03c7e001000000c54070600084201e0fa0180000019e00857801)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))) (.step 20 (.sum 22 13 (_x0 _h0u 1 0x8203c7e001000000ab40715a0007b00002c000538001ec00863001)) (.step 29 (.sum 13 4 0x81d2099014808) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd)))))) (.step 24 (.step 19 (.sum 22 14 (_x0 _h0r 13 0x1c80000000017c00c04c063b900400000006018000001f00007b)) (.sum 12 2 0x830826)) (.step 24 (.step 29 (.sum 13 4 0x81d20c1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _h0t 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))) (.step 20 (.sum 22 14 (_x2 _h0t 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 22 14 (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))))) (.step 24 (.step 22 (.sum 22 14 (_x0 _h0r 1 0x1d800000000376000000002dd004000000060180000012a00865001)) (.step 22 (.step 29 (.sum 13 4 0x81d20b1014808) (.step 15 (.step 20 (.sum 22 14 (_x2 _h0t 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (.sum 12 2 0x830828)) (.step 20 (.sum 22 14 (_x2 _h0t 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (.sum 12 2 0x830828)))) (.step 22 (.sum 12 2 0x83082c) (.step 15 (.sum 22 13 (_x0 _h0u 12 0x59000000000630041c80f0c500c398068f180e1ca0083b)) (.step 20 (.sum 22 13 (_x0 _h0u 1 0x7e0000000003540715a0007b0000ae0005380006e00822001)) (.sum 12 2 0x82c828)))))) (.step 24 (.step 19 (.sum 22 14 (_x2 _h0r 278 0xd 13 0x2540000000017c00cf4c063d30082081f15002467802000000ed)) (.sum 22 13 (_x0 _h0u 1 0x2d603c7e00100000044800000000628011cc0348cc0719e009b4401))) (.step 24 (.step 15 (.step 22 (.sum 22 14 (_x0 _h0r 1 0x1d800000000036000000003d30081381e0060180000012a00865001)) (.step 22 (.sum 22 13 (_x0 _h0u 12 0x2b4078fc0021900186300c000000a300015c000000001680003b)) (.step 22 (.sum 22 14 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) (.sum 22 13 (_x0 _h0u 12 0x59000000000630041c80f0c500c398068f180e1ca0083b))))) (.step 22 (.sum 22 14 0x1600e17a036d900d0008322480c03f02e1f80b02902a1140881c01e1a0048bd00c0820184d802) (.step 22 (.sum 22 13 (_x0 _h0u 12 0x2b4078fc0020580186300c1b0000b100015c000640001680003b)) (.step 22 (.sum 22 14 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) (.sum 22 13 (_x0 _h0u 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (.step 22 (.sum 22 14 (_x0 _h0r 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (.step 22 (.sum 22 13 (_x0 _h0u 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (.step 22 (.step 19 (.sum 22 14 (_x2 _h0r 278 0xd 12 0x1040016b0022f8019e980c7a60104103e2a0048cf0040000011b)) (.sum 22 13 (_x0 _h0u 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (.sum 22 13 (_x0 _h0u 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))))))))
  h (by decide +kernel)
end FP2x930
namespace FP2x931
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.branch 5 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1))))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 13))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 12 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 15))))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 15))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 14))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10))))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))) (.branch 18 (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 16)))))))) (.branch 22 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 16))) (.num (1))))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 17))) (.num (1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 0)) (.var 4)) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 6))) (.mulL (2) (.var 7)))) (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (10) (.var 0)) (.mulL (8) (.var 4))) (.mulL (-4) (.var 5))) (.mulL (-10) (.var 6))) (.mulL (8) (.var 7))) (.num (4))))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.mulL (-1) (.var 9))))) (.branch 25 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))) (.leaf (.le (.num 0) (.add (.var 4) (.mulL (-1) (.var 7)))))))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7)))) (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-2) (.var 7)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 6)))) (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8)))))))) (.branch 30 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1))))))))) (.branch 35 (.branch 33 (.leaf (.le (.num 0) (.add (.var 0) (.var 12)))) (.branch 34 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))))))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.var 5) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))) (.alt (.le (.num 0) (.add (.var 8) (.num (-3)))) (.le (.num 0) (.add (.var 12) (.num (-2))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (32) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 11))) (.mulL (-126) (.var 12))) (.mulL (-1736) (.var 14))) (.mulL (-176) (.var 17))) (.num (-1)))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (-1)))) (.le (.num 0) (.var 17)))))))) (.branch 45 (.branch 42 (.branch 40 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (4)))) (.le (.num 0) (.add (.var 6) (.num (-5)))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (1)))) (.le (.num 0) (.add (.var 16) (.num (-2)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (2)))) (.le (.num 0) (.add (.var 13) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2))))))))) (.branch 48 (.branch 46 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (5)))) (.le (.num 0) (.add (.var 6) (.num (-6)))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 17))) (.le (.num 0) (.add (.var 17) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (3)))) (.le (.num 0) (.add (.var 3) (.num (-4)))))))) (.branch 50 (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (7)))) (.le (.num 0) (.add (.var 6) (.num (-8)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2))))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 2) (.num (-1))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 26 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 12 3 0x84283282c) (.step 33 (.step 37 (.step 38 (.sum 13 3 0x4131050814) (.step 39 (.sum 22 16 _h0v) (.step 28 (.sum 20 16 _h0w) (.step 27 (.sum 20 16 (_x0 _h0w 201 0x7)) (.step 40 (.sum 21 16 0x97028148138b00986f04a004240401087e080ad032148173c20b0520482901e3640e35804b2f00c20804) (.step 41 (.sum 21 13 0xad0525382816013001091d08421f8202100cb81060c782c148111b20716b0055d800) (.step 42 (.sum 22 17 0x2970540d414a998500a413001048e841087e04010e0db8103010e0a14b8261480894b8203640714b8165ac00abb000) (.step 35 (.sum 12 2 0x846842) (.step 35 (.sum 12 2 0x84a846) (.step 35 (.sum 21 17 0x520543f0280021215408dd08421f8203580db06065c08301481706a0b058050290241480f1b20716b0055d800) (.step 35 (.step 43 (.step 21 (.sum 14 8 0x815884a211904220e102c20a900e) (.step 21 (.sum 14 8 0xc15904a411904240e102c20a980e) (.sum 17 8 0x902b14128a08c7042281c180b01054900e))) (.step 44 (.step 21 (.sum 21 18 0x2cc0aca405400824052119ec0847e04021c1b6240c0a405cea82a2c014148090a403cd901c3f0092cc041da004d4800) (.step 21 (.sum 22 16 0x840162650560041207e0401600d8e50300b60a858028148088d901c210068a70124ca0405b00a31000912000) (.sum 24 16 _h0x))) (.step 21 (.sum 22 15 0x370058004120828464141087e0400aa0e0e50303760a858028148088d901c370060a70123100088f800) (.step 21 (.sum 22 15 0x2ba058004120d78421f8100580364ca0c8e50300b60a858028148088d901c2ba060a701231000912000) (.sum 24 15 _h0y))))) (.step 45 (.sum 21 17 0xaa05a2902a1f8140010903f046e84210b00d9b2065c0830148173120b058050290241480f1b20716b0059c800) (.step 46 (.sum 21 17 0x18905c2cc2d148150010903f0466a4213c20db3b064c4830148173c20a0520482901e3640e0fc048ed0051e800) (.step 47 (.sum 20 13 _h0z) (.step 21 (.sum 21 14 _h0A) (.step 21 (.sum 21 13 _h0B) (.step 44 (.sum 24 15 _h0C) (.sum 24 15 (_x2 _h0y 265 0x30a80230a801 13 0x145))))))))))))))))))) (.step 27 (.sum 20 14 0x5d04a00848828423f040598362a832728306e02c2c028290226c81c2c0145381262002) (.step 40 (.sum 20 14 0x5b0505b84a00848100423f0402c036b00329b82c2c028290226c81c810124380634802) (.step 48 (.sum 21 14 0x1020c0a7050aec25002123a10843f0401601b2c00cb810609b82c160140a4088d9038b5802) (.step 21 (.sum 20 14 0x6e0601b04a00848828423f0402c03614832728309b82a2c028290226c81c5381262002) (.step 21 (.sum 21 14 0x15d0c0ec84a00c243b01097a08084036ba41955e0c137054840283d811516071f502526002) (.step 44 (.step 43 (.sum 17 9 0x8056802c141804084082a200d10038a0105006) (.sum 24 16 (_x0 (_xL _h0y 24 242 0x181003a3840404e40209cc020f381d933001) 1 0x810010000003500092258051ea001))) (.sum 24 15 0xcec05855a04a0050484630422760401b803657403247903002d82a1b802819a02243d01c33b0183430123d4002)))))))) (.step 33 (.step 37 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 35 (.step 27 (.step 31 (.sum 19 15 0x15418804241a84658084fc103941f5983687058b00a148116c81ca7024aa04310015d000) (.sum 12 2 0x84283e)) (.step 44 (.step 40 (.sum 21 15 0x2cc142100c4008483a0230b01087e0804382c160140a4088d9038ad012420083ce0181100403800) (.step 31 (.step 45 (.sum 21 15 _h0D) (.step 42 (.sum 23 18 0x2c002a27c85a3b60a0520160010240fc04016006c2c00a1600130a40225800406c80702900d2c00163810241000308ac011f5000) (.step 47 (.sum 21 19 _h0E) (.step 21 (.sum 22 17 0xfc05e2901503505a004120148421f81038103e10e0d85202e6760a8580281480905201e3640702000c5ac0091d800) (.step 21 (.sum 22 16 0x29c17a5605837c188008482801183f0407020f82c0361020a82c0280a40886c81c2560686f8102d6008dc800) (.sum 24 16 _h0F)))))) (.sum 12 2 0x84283e))) (.step 21 (.sum 22 15 0x370058004120580421f81002a8343760a858028148088d901c370060a7012080030e500831000974800) (.step 21 (.sum 22 15 0x2ba0580041207e0401600d9328320360c02d82a1600a052022364070ae81829c048d7808310009e9800) (.sum 24 15 (_x0 _h0y 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))) (.step 35 (.sum 12 2 0x84a846) (.step 35 (.sum 12 2 0x846842) (.step 35 (.step 28 (.step 31 (.sum 20 15 0x4006201048580467e040e503ecd8381a834bc02c5802852022d901ca701220010c40029f800) (.sum 12 2 0x84683e)) (.step 21 (.step 31 (.sum 20 14 0x1048828467e040e503e2a838dc02cdd82a5802852022d901ca70122000cc40028f800) (.sum 12 2 0x84683e)) (.step 21 (.step 43 (.step 42 (.sum 22 17 (_x0 (_xL _h0v 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (.step 31 (.sum 21 18 0xa40a9140562a4250021219208c3f0406241f2740e05205c4982c4d0150b00a0520482901e3640e0fc0491401c76802) (.sum 12 2 0x84683e))) (.step 31 (.sum 20 15 0xd905601048840467e0402903e2c038bc0306f82a5802852022d901ca70126c810c40028e000) (.sum 12 2 0x84683e))) (.step 43 (.step 42 (.sum 22 17 (_x0 (_xL _h0v 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (.step 50 (.sum 17 8 0x383248158a0945046281c180b01054900e) (.step 27 (.sum 14 8 0x815884a211883820d902c403900c) (.step 44 (.step 47 (.sum 22 18 _h0G) (.step 31 (.sum 24 16 (_x0 _h0F 265 0x6300316d41510e407)) (.sum 12 2 0x84683e))) (.sum 14 6 0x816105620c8818203880c))))) (.step 27 (.sum 20 15 _h0H) (.step 44 (.sum 24 16 _h0x) (.sum 24 15 (_x0 _h0y 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))))) (.step 46 (.sum 13 3 0x4171084828) (.step 27 (.sum 20 14 (_x2 _h0H 142 0x15415962051e4090fe0219a1c10c018c4071be01 12 0x40000029)) (.step 47 (.sum 20 14 (_x0 _h0z 61 0x5982f758013c01f00000000003203819c0f7740722c1f60c075e801)) (.step 31 (.step 21 (.sum 21 14 0x14e0bc2f05c004240fc11b8107c148360d4162620a829050290223640e0400316b00504000) (.step 21 (.sum 20 13 _h0I) (.step 44 (.sum 24 15 (_x0 _h0C 179 0xf8000001c2d)) (.sum 24 15 (_x0 (_x0 (_x0 _h0y 265 0x30a80230a83f) 204 0x46f) 13 0x145))))) (.sum 12 2 0x84283e)))))))))) (.step 28 (.sum 20 14 0xcf84a008482c0423f040598382a8326e02c2c028290226c81c538121000c7280862002) (.step 27 (.sum 21 14 0x2e909401048414211f810055070dd8366e0161600a0a4044d901c53809080031ca010c4002) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 40 (.sum 20 15 _h0J) (.step 48 (.sum 22 15 _h0K) (.step 21 (.sum 21 14 0x1b80c10684a00824052108fc08043836a5c151600a0a4044d901c53809080031ca010c4002) (.step 21 (.sum 21 14 _h0L) (.step 44 (.step 43 (.sum 24 16 _h0M) (.sum 24 16 0xae80568e405855a04a0050482760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (.sum 24 15 (_x0 (_x0 (_x0 _h0y 289 0x4dc001233005) 204 0x46f) 1 0x3db805347001))))))))))) (.step 33 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 27 (.sum 20 15 0x2006200848cf8423f040598361a8325e02c2c028290226c81c2c01453812100107280862002) (.step 40 (.sum 20 15 (_x0 _h0J 221 0x2d8012d805)) (.step 48 (.sum 22 15 (_x0 _h0K 221 0x52400549005)) (.step 21 (.sum 20 14 0x6e060008488d8423f0402c036148329b82a2c028290226c81c538121000c7280862002) (.step 21 (.sum 21 14 (_x0 _h0L 232 0x1d9002ec805)) (.step 44 (.step 43 (.sum 24 16 _h0M) (.sum 24 16 0xae80568e405800504855a0422760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (.sum 24 15 (_x0 (_x0 (_x0 _h0y 301 0x6ef) 204 0x46f) 1 0x3db805347001))))))))) (.step 34 (.sum 12 2 0x84482c) (.step 34 (.sum 12 3 0x84483282c) (.step 34 (.step 27 (.sum 21 14 _h0N) (.step 40 (.sum 20 14 0x5b05000848100443f0422c036b00329b82c2c028290226c81c8101243806348029a800) (.step 45 (.sum 21 14 0x1020b4a7050004247421107e0842c036580197020c1370582c028148111b20716b0059c800) (.step 46 (.sum 21 14 0x26e0b86e05a0042420a1107e084c7836a5c191ca0c18f050290223640e14e048c4004f5800) (.step 47 (.sum 20 13 (_x0 _h0z 172 0x2f0022f)) (.step 21 (.sum 21 14 (_x0 _h0A 201 0x2f60057b)) (.step 21 (.sum 21 13 (_x0 _h0B 180 0x1a2004d1)) (.step 44 (.sum 24 15 (_x0 _h0C 227 0x1f8b005f8b)) (.sum 24 15 (_x2 _h0y 265 0x3000001 13 0x145)))))))))) (.step 34 (.step 28 (.step 49 (.sum 13 5 0x106241920b101c80c) (.sum 20 15 (_x2 _h0H 201 0x1a00000000010000100007 12 0x41))) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 27 (.sum 20 15 (_x2 _h0H 195 0x6800000000040000400000d 12 0x40000029)) (.step 40 (.sum 21 15 0x394140400c400848228220fc108320705b032684160b00a0520446c81c63009040042af00c10804) (.step 51 (.step 45 (.sum 21 15 0x20416b810cca7050100310021207e0842c0365001922e0b058050290223640e0400416b0059c800) (.step 46 (.sum 21 15 0x45c170bc0b472866100310021207e084b783695c192de0a0520446c81c29c09040040c4004f5800) (.step 47 (.sum 20 14 (_x0 _h0z 61 0x5982f758013c01f00000000023203819c0f7740722c1f60c075e801)) (.step 21 (.sum 21 14 (_x0 _h0A 43 0xe402e3f8075ec00000001ae81a840010460291607c7e00e4380f)) (.step 21 (.sum 20 13 (_x0 _h0I 162 0x3ba0b8fe03b441f)) (.step 44 (.sum 24 15 (_x0 _h0C 179 0x1bec05c46701df8b000000001c2d)) (.sum 24 15 (_x0 (_x0 (_x0 _h0y 265 0x233017233005000001) 204 0x46f) 13 0x145)))))))) (.step 44 (.step 31 (.sum 12 2 0x86683e) (.sum 21 16 0xdf02c16c19b760c4008481f8210b60f8b306ccd830160140a4088d90386f81a29c09376040c4004f5800)) (.step 21 (.sum 22 15 0x370058004120828441f81082a8383760a858028148088d901c370060a7012080030e5008310009f2800) (.step 21 (.sum 22 15 0x2ba0580041207e0421600d9328320360c02d82a1600a052022364070ae81829c048d780831000a67800) (.sum 24 15 0xcec0580050482760421b803657403201603002d82a1b802819a02243d01c33b0183430124630083d4002c33000))))))))) (.step 34 (.step 27 (.sum 21 14 0x10910e8441f8211660d8550646e02c160140a4088d90382c01429c09040030e501062002) (.sum 21 14 0x10913a8441f8210b60e85806c55032204160b00a0520446c81c29c09040030e501062002)) (.step 27 (.step 30 (.sum 21 14 0x20907e0447281e3760d855068dc02c2c014148089b20385801453809080031880050d800) (.sum 21 14 (_x2 _h0N 232 0x17b0001303f 43 0xff006d100f))) (.step 30 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 47 (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (.step 21 (.sum 21 15 0x29c178400c4008481f8227020f03906c0a82c484150b00a0520446c81c07c0a0400416b0050c000) (.step 21 (.sum 22 14 _h0O) (.sum 25 14 _h0P))))) (.step 51 (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 47 (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (.step 21 (.sum 21 15 0x29c178400c5c0866004240fc1101f0781c836054162420a858050290223640e0400416b0050c000) (.step 21 (.sum 22 14 (_x0 _h0O 223 0x74f05c5e4066360f)) (.sum 25 14 (_x0 _h0P 253 0x9570170fe00322ac0f)))))) (.step 49 (.sum 13 5 0x106241920b101c80c) (.step 31 (.sum 12 2 0x86683e) (.sum 21 15 0x370188010903f04416c1f1660d8df0645e030160140a4088d90385381237008052020c40050a000)))))))))))))))) (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 5 0x84241a40b1010806) (.step 33 (.step 27 (.sum 20 14 0x848828423f040598362a834728309882c2c028290226c81c2c014538126200232800) (.sum 20 14 0x848828423f0402d83a2c03655034728309582c2c028290226c81c538126200234000)) (.step 33 (.step 27 (.sum 20 14 0x8482c0423f040598362a8349882c2c028290226c81c538121000c7280862002a5000) (.step 21 (.sum 20 14 0x8483f0402c0368283472830f082c2d82a2c028290226c81c538128280c6200206800) (.step 21 (.sum 21 14 (_x2 _h0N 148 0x17b0041303a7bc0084e0090401c78c03 11 0xff0063840d00000375)) (.sum 24 14 0x50482760401b80365740340160308af02c02d82a1b802819a02243d01c3430124630083d4002449000)))) (.step 33 (.step 27 (.sum 20 14 0x848a50423f040598362a8349882c2c028290226c81c2c014538121000c7280862002) (.sum 20 14 0x848a68423f0402d83a2c036550349582c2c028290226c81c538121000c7280862002)) (.step 27 (.sum 20 14 0x8483f042598362a834728309882c2c028290226c81c2c014538128280c6200271800) (.sum 20 14 0x8483f0422d83a2c03655034728309582c2c028290226c81c538128280c6200273000))))))))
  h (by decide +kernel)
end FP2x931
namespace FP2x932
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 11))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 11))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 7 (.leaf (.le (.num 0) (.add (.var 0) (.var 3)))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.var 8))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 12))) (.num (4))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 13))) (.num (1)))))) (.branch 12 (.leaf (.le (.num 0) (.add (.var 7) (.num (-4))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.var 4)) (.mulL (-1) (.var 7))) (.var 9)))) (.leaf (.le (.num 0) (.add (.var 0) (.var 10))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (32) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 9))) (.mulL (-126) (.var 10))) (.mulL (-1736) (.var 12))) (.mulL (-176) (.var 13))) (.num (-1))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 11)) (.num (-1)))) (.le (.num 0) (.var 11)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (-1)))) (.le (.num 0) (.var 13)))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 16 (.sum 13 4 0x810202900c804) (.step 17 (.sum 13 3 0x4089028810) (.sum 21 14 0x2c0044800200100f3f007148034f3818d900b6c804b8101c0e80c1c4051000222b00542800)))
  h (by decide +kernel)
end FP2x932
namespace FP2x933
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (.branch 29 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-1) (.var 1))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 0)) (.mulL (-1) (.var 2))) (.num (1)))))) (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 5)) (.num (1)))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 4)) (.var 5)) (.mulL (2) (.var 13))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (-1) (.var 5))) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (3) (.var 0)) (.mulL (-1) (.var 1))) (.mulL (-4) (.var 2))) (.mulL (2) (.var 3))) (.mulL (-1) (.var 6))))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 9)))) (.branch 13 (.leaf (.le (.num 0) (.add (.var 7) (.mulL (-4) (.var 15))))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 7)) (.mulL (4) (.var 15))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 7)) (.mulL (8) (.var 14))) (.num (4))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 3) (.mulL (-1) (.var 4))) (.var 6)) (.var 9)) (.mulL (-1) (.var 10))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (-1) (.var 3)) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (-1) (.var 9))) (.var 10)))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.var 11) (.num (1))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 11)) (.mulL (-2) (.var 16)))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 10)) (.mulL (2) (.var 16))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 8) (.mulL (-2) (.var 17)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (-1) (.var 8)) (.mulL (2) (.var 17))) (.num (1))))) (.leaf (.le (.num 0) (.add (.var 7) (.num (-4)))))) (.branch 24 (.leaf (.le (.num 0) (.mulL (-1) (.var 9)))) (.leaf (.le (.num 0) (.add (.mulL (-1) (.var 2)) (.var 5)))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.var 4) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-1) (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (-1) (.var 4)) (.mulL (-1) (.var 6))) (.mulL (2) (.var 7))) (.var 8))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (-4) (.var 2))) (.mulL (2) (.var 4))) (.mulL (-1) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (5) (.var 0)) (.mulL (4) (.var 4))) (.mulL (-2) (.var 5))) (.mulL (-5) (.var 6))) (.mulL (4) (.var 7))) (.num (2)))))))))) (.branch 43 (.branch 36 (.branch 32 (.branch 30 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.var 8) (.num (-1)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 2))) (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 12)))))) (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 8))) (.le (.num 0) (.add (.var 12) (.num (-2))))))))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 7))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 4)) (.num (2)))) (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.alt (.le (.num 0) (.add (.var 8) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.le (.num 0) (.add (.var 12) (.num (-3)))))))))) (.leaf (.alt (.le (.num 0) (.add (.var 5) (.num (-1)))) (.alt (.le (.num 0) (.add (.var 0) (.num (-1)))) (.alt (.le (.num 0) (.add (.mulL (-1) (.var 8)) (.num (1)))) (.alt (.le (.num 0) (.add (.var 8) (.num (-3)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))))))))) (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mulL (-1188) (.var 0)) (.mulL (363) (.var 1))) (.mulL (897) (.var 2))) (.mulL (-334) (.var 3))) (.mulL (-264) (.var 4))) (.mulL (32) (.var 5))) (.mulL (346) (.var 6))) (.mulL (82) (.var 7))) (.mulL (-82) (.var 11))) (.mulL (-126) (.var 12))) (.mulL (-1736) (.var 14))) (.mulL (-176) (.var 17))) (.num (-1))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (2)))) (.le (.num 0) (.add (.var 13) (.num (-3)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 0))) (.le (.num 0) (.add (.var 0) (.num (-1)))))))) (.branch 41 (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 17)) (.num (-1)))) (.le (.num 0) (.var 17)))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (1)))) (.le (.num 0) (.add (.var 13) (.num (-2))))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 16))) (.le (.num 0) (.add (.var 16) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (2)))) (.le (.num 0) (.add (.var 3) (.num (-3)))))))))) (.branch 50 (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (4)))) (.le (.num 0) (.add (.var 6) (.num (-5)))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (1)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (1)))) (.le (.num 0) (.add (.var 16) (.num (-2)))))))) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (5)))) (.le (.num 0) (.add (.var 6) (.num (-6)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 17))) (.le (.num 0) (.add (.var 17) (.num (-1))))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (3)))) (.le (.num 0) (.add (.var 3) (.num (-4)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 6)) (.num (7)))) (.le (.num 0) (.add (.var 6) (.num (-8))))))))) (.branch 54 (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 5))) (.le (.num 0) (.add (.var 5) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 1))) (.le (.num 0) (.add (.var 1) (.num (-1))))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 13))) (.le (.num 0) (.add (.var 13) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 3)) (.num (1)))) (.le (.num 0) (.add (.var 3) (.num (-2)))))))) (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var 14))) (.le (.num 0) (.add (.var 14) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 15)) (.num (2)))) (.le (.num 0) (.add (.var 15) (.num (-3))))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 13)) (.num (4)))) (.le (.num 0) (.add (.var 13) (.num (-5)))))) (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var 16)) (.num (7)))) (.le (.num 0) (.add (.var 16) (.num (-8))))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 37 (.step 32 (.sum 12 2 0x84082c) (.step 32 (.sum 14 7 0x184020d883240b08142022806) (.step 32 (.step 38 (.step 39 (.sum 13 3 0x4139054814) (.step 40 (.sum 14 9 0x3050213184020d883240b0814603a006) (.step 41 (.sum 22 18 0xb68148b004eeac128010487d61007e03e5c20cb6802c5b4098520225b4080d901c5b405970814576049d580e7d40180d802) (.step 42 (.sum 21 17 0x12e05429029568140b009c6f04c004240fc0f85205c4382c148120a4078d9038d60125680827402b2f00c20804) (.step 43 (.sum 21 14 (_x0 _h0D 107 0x5682d02801b5e06d08818160040b202ae7001ff800c180e1be01)) (.step 44 (.step 45 (.sum 13 9 0x105a42b2152094840413208102c80e) (.step 35 (.sum 12 2 0x846840) (.step 35 (.sum 12 2 0x84c846) (.step 35 (.sum 23 19 0x14816ad102c07e05460c0a00021205502304d84007e07c3580d0e041802902e0580540a40901480f06c81c2d103460c0405ac0115d800) (.step 35 (.sum 16 8 0x284c904a2846384008382832302c480e) (.step 46 (.sum 22 18 0x5a2170a405a3f01533b0500a4138010481f811a0384010e0d3810301480b84382a1480905201e3640719d8105ac00b39000) (.step 47 (.sum 15 9 _h0Q) (.step 48 (.sum 21 14 _h0R) (.sum 24 15 _h0S))))))))) (.sum 15 10 0x202c084c6094610041b083220302050c072006))))))) (.step 40 (.sum 14 9 0x3050610083620c902c205180e2022806) (.step 44 (.step 42 (.sum 21 16 _h0T) (.step 49 (.sum 21 16 0x4083129c150a40b160050aec26002122410803f03e1601a7020c058054290223640e05206960020b5802) (.sum 16 9 0x28628058404a10400838201a200e28082806))) (.sum 15 10 0x202c304a308020d84191018102860384042806)))) (.step 32 (.step 40 (.sum 16 9 (_x0 _hw 66 0x5001e800280078001)) (.step 35 (.step 44 (.step 42 (.sum 22 15 0x16d054824140010483921185b8401f80f8038322380b05802a148088d901c576049048107d40180d802) (.step 30 (.step 46 (.sum 21 15 (_x2 _h0D 253 0xc0000400019 106 0x10001f8000040000000001)) (.step 45 (.sum 13 9 0x105a42e2152094826410205901c80c) (.step 48 (.sum 21 19 (_x2 _h0E 316 0xf80001c0000000019 190 0x1f8000040000000001)) (.sum 24 16 (_x2 _h0F 313 0x1f000000000019 145 0x3f00000102e80704e40f000001))))) (.sum 12 2 0x84083c))) (.sum 16 10 (_x0 _hw 68 0xc058000e007a000a001e003))) (.step 35 (.step 44 (.step 42 (.sum 22 15 0xdf054a5c14001048238118148401f80f8438341600a8520223640711681252e0412b80a36401854802) (.step 49 (.sum 22 16 _h0U) (.sum 24 16 (_x0 _h0M 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (.sum 16 10 (_x0 _hw 68 0xc058000e007a000a001e003))) (.step 35 (.sum 12 2 0x846840) (.step 35 (.step 38 (.step 45 (.sum 22 17 (_x0 (_xL _h0v 22 221 0xa375008dbc072d60f8f10397b5031efc03) 11 0xb4c0506a0086c8013ab)) (.step 50 (.sum 16 8 0x3864284c904a284608382832302c480e) (.step 44 (.step 48 (.sum 22 18 (_x2 _h0G 287 0x1f0000000000765a05d9680d 155 0xfc0000100000000001)) (.step 30 (.sum 24 16 (_x0 _h0F 145 0x1f00000006300316d40c10e40700003f00000102e80704e40f000001)) (.sum 12 2 0x84683c))) (.sum 16 9 0xc058284c904a2846083828323018480e380c)))) (.step 51 (.step 44 (.sum 23 16 0x8e40b07a819a4b8265740500050904ec0f816c1c0dc0344790603700a86681121e81c2390346860495d00808880a) (.sum 23 16 0xb540b0188199e98250008482bb08c0fc0f82781c1318320580540a40883640e16a8180a70247a6038adc06072808)) (.step 50 (.step 42 (.sum 23 14 0xdd82a0100640f70cc0021205802303f03e10806452e0b0160150290220d90384c4048c0004483806) (.step 44 (.step 49 (.sum 22 15 0x11686253815255864aec13297050004120148461f80f843834e040c05802a148088d901c52e0416b002) (.sum 16 9 0x286280581064404a0838201a200e28082806)) (.sum 16 10 0xc0583864904a2846083828323018480e28082806))) (.step 44 (.sum 23 16 0x8e40b0b1419274c265740500050904ec0f816c1c0dc0341b80543340890f40e11c81a343024ae80411e4041ea002) (.sum 16 10 (_x0 _hw 68 0xc058000e007c000a001e003)))))) (.step 50 (.step 38 (.step 47 (.sum 13 3 0x417908082a) (.step 48 (.sum 21 14 _h0R) (.step 44 (.sum 24 15 (_x0 _h0S 193 0x36481c17d81f2190033cc41702140109cc07371c03)) (.sum 16 9 0xc058284c3864904a2840083828323018480e)))) (.sum 24 15 0xc8804c87a05000a0484ec0463180401258380ea83605803454803037002a33402287a01c68601243d0107a8002)) (.step 44 (.step 30 (.sum 23 16 0x8e40b0b14192ba02800284827608c8f20f016c1c0dc0341b80543340890f40e11c81a343024ae8040f50013e8000) (.sum 12 2 0x84083c)) (.sum 24 16 0xce00587f604a0020480fc0463200400ad8380728362700320b002a0a40221b201c33801814e0123fb00e2e000c188002)))))))) (.step 32 (.step 40 (.step 50 (.sum 14 9 0x1864c14083620c902c205180e2022806) (.step 52 (.sum 14 9 0x306820d883240b0814603980c2022806) (.step 39 (.sum 13 3 0x4139054814) (.step 51 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 4 0x8342191084810) (.step 33 (.sum 12 2 0x864842) (.step 33 (.sum 16 9 (_x0 _hw 66 0x5001e000280078001)) (.step 33 (.step 44 (.sum 21 16 0xdf02c188198b009dbb06866c32002120b30858b0401f81f1660d0520446c81c37c0d14e049bb02072808) (.sum 15 10 (_x0 _hx 76 0xa0014000c0078007))) (.sum 24 15 0x4980662a804e5160682a40640060482f4042ca404006c8381578360bc0340bc02a1ec02251601c3ea01228b010)))))) (.step 53 (.sum 14 11 0x106a219905020c902c2050812203880c6023806) (.step 45 (.sum 14 11 0x105a21aa05020c902c20988202058814403900c) (.step 44 (.step 33 (.sum 12 2 0x84282c) (.step 33 (.sum 13 4 0x8342191084810) (.step 33 (.sum 12 2 0x864842) (.step 33 (.sum 16 9 (_x0 _hw 66 0x5001e000280078001)) (.step 33 (.sum 23 19 0x16881602902d07e06a0b009cc181a0b98320008481ac084c781001f81f0d603405205c0a40901480f06c81c2d103460c040e04040b5802) (.step 42 (.sum 22 15 0xdf0540a413a970684ae190010481f81090c04010e0d04382a148088d901c45a0494b81036401854802) (.sum 23 15 _h0V))))))) (.sum 15 10 (_x0 _hx 76 0xa0014000c0078007))))))))) (.step 44 (.step 42 (.sum 21 16 (_x0 _h0T 234 0x16c010b601)) (.step 49 (.sum 22 16 (_x0 _h0U 221 0x3)) (.sum 24 16 (_x0 _h0M 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 15 0x36406c364128008481221003f03e1b80d8148320b00a829022102050538121b20387c80c51601862002)))) (.step 40 (.step 34 (.sum 12 2 0x84482c) (.step 34 (.sum 14 7 0x184420d883240b08142022806) (.step 34 (.sum 14 9 0x3050611083620c902c205180e2022806) (.step 34 (.step 38 (.sum 16 8 0x284c9050284408382832302c480e380c) (.step 50 (.sum 14 9 0x1864c14084420d883240b180e2022806) (.step 52 (.sum 16 9 (_x0 _hw 66 0xb001f800280078001)) (.step 44 (.step 42 (.sum 22 15 0xdf054a5c1a12b864430130010480521107e04010e0d05802a148088d901c45a0494b81036401854802) (.sum 23 15 (_x0 _h0V 219 0x16f60105e405501))) (.sum 16 10 (_x0 _hw 68 0xc0580014007e000a001e003)))))) (.step 34 (.step 50 (.sum 14 9 0x1864c14083620c902c205180e2022806) (.step 52 (.sum 14 9 0x306820d883240b0814603980c2022806) (.step 44 (.step 42 (.sum 21 16 (_x0 _h0T 43 0xe1f70500000052c3d04c1d00003c0500822c1f1e00192b010310020800d)) (.sum 23 15 (_x0 _h0V 219 0x280803501))) (.sum 15 10 (_x0 _hx 76 0xa0014000c0078007))))) (.step 38 (.step 42 (.sum 14 11 0x1054613105020c902c2050812203880c8018804) (.step 39 (.sum 13 3 0x4139054814) (.step 50 (.sum 14 9 0x1864213305020d883240b0814603a006) (.step 52 (.sum 16 8 (_x0 _h0o 97 0x160039)) (.step 29 (.step 46 (.sum 21 14 0x15a0b9080683a0321601394e0a8008481f8227020e887058290223640e2100416b0059c800) (.step 44 (.sum 16 8 0x8058285c284c40500838201a200e100c) (.sum 16 9 0xc058284c90500838283230182814480e380c))) (.sum 16 8 0x284c9050283a08382832302c480e380c)))))) (.step 50 (.sum 14 9 0x1864c14083620c902c205180e2022806) (.step 52 (.sum 14 9 0x306820d883240b0814603980c2022806) (.sum 21 15 0x3641a0990c97b84c008241f8110df06c438342c015148089b203814814538091b2041b200cc4002))))))))) (.step 44 (.step 42 (.sum 22 15 0xdf054a5c140010481f8100438341600a8520223640701481445a0494b8104ae028d90061520090c000) (.step 46 (.sum 23 16 0x1c70b816c150a402c5800500040903f01005801a280030160054290088d900e05201a241024b00040dac01431000) (.step 47 (.sum 15 9 _h0Q) (.step 48 (.sum 21 14 (_x0 _h0R 190 0x3)) (.step 30 (.sum 23 15 0xd0c180dc02f58a05808009400a1209d8207d883c15a0703a80c06681121e81c2c5034080039c5c014ad800) (.sum 13 3 0x4179078828)))))) (.sum 23 16 0xbdc0b10181280042403f0401eb06c2700c8160150290220d90385ee0606400a05381240601c84c031b1c03062002)))))))) (.step 44 (.sum 23 16 0x8e40b15d01280142413b03e05b0703700d11e4180dc02a19a04487a0708e40d1a1812574020222028f50012ad000) (.step 32 (.sum 12 2 0x84082c) (.step 32 (.sum 13 4 0x825210102080a) (.step 32 (.step 38 (.step 54 (.sum 15 4 0x80d8816040e0818) (.step 55 (.sum 22 16 0x8101bb6406c2a8128008480fc0f82d8360b00d02c02a0a40888101a14e048550101140284380618800889000) (.step 39 (.sum 13 3 0x4139054814) (.step 56 (.step 57 (.sum 23 19 0x6201c90c83805804eee40dc0361300042411c84007e07c3320c8620130290221880401b2070ee40c0c40161990282d604886407115806) (.sum 21 18 0xa40e5020702c0274381b801090910401f81f25c0d85205c290241480f1b2070870303f0124080765e018ed00448800)) (.sum 24 15 0x87a07063004e00a0484ec03e1258380ea83605803454803005802a33402287a01c68601243d0107a800279c000))))) (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 16 _h0W)) (.sum 22 15 0x1b206e518130018480c0100bd03e3760d82f0342100a87b0225160706c818154050fa81287a01926002))) (.step 32 (.step 35 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 27 15 _h0X)) (.sum 25 15 _h0Y)) (.step 35 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 27 15 (_x2 _h0X 310 0x57b 1 0x30d4020361801))) (.sum 25 15 (_x2 _h0Y 313 0x57b 1 0xc35008361801))) (.step 35 (.sum 12 2 0x846840) (.step 35 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 26 14 0x87a01b000f0481cbc11876203e07ba0e02db836081c0c81fd03014a00a84ce02221e80709c90122df00088df000)) (.step 30 (.sum 23 15 0x145816002424237046574080b6e0f06ec1c12e0322560606300a8b88113d081c28b030bbe049b900144e000) (.sum 12 2 0x84083c)))))) (.step 32 (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 22 16 (_x0 _h0W 245 0x4600c5540111301))) (.sum 22 15 0x1b206e006121460402f40f8dd8360bc0d08402a1ec0894581c1b2060550143ea0483000c87a01926002)) (.step 55 (.step 54 (.sum 15 4 0x80d8816040e0818) (.sum 24 15 0xa2c06c36406e0018480bd04001803809583600103208402a07b0220d901a0850140fa8120fe8061260021d3000)) (.sum 21 15 0x6c81b803090bd0400c01c2560d8020648402a3d811516070d9030850147d4093fa01a4c005d3000)))))))))
  h (by decide +kernel)
end FP2x933

theorem payF2x93 (ft:Frame 2 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 → a=1):
 0 ≤ (1188)*i+(-363)*b+(-897)*v+(334)*k+(264)*r+(-434)*e+(-346)*w+(-82)*g+(82)*D+(217)*(g-g%8)+(402)*(if 0<g then e else 0)+(126)*y+(88)*(a-a%2) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : (0 ≤ (2)*i + r + (-2)*w ∨ 0 ≤ i + r + (-1)*e + (-1)*w + g) := by clear * - sp;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f36 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f38 : (0 ≤ k + (-1)*r + w + D ∨ 0 ≤ (-1)*k + r + (-1)*w + D) := by clear * - zl;omega
  have f39 : (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ (-1)*w ∨ 0 ≤ w + (-2)))) := by clear * - mz;omega
  have f44 : 0 ≤ i + y := by clear * - mi0;omega
  have f49 : (0 ≤ (-1)*k + (-1) ∨ (0 ≤ k + (-1) ∨ (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ w + (-1) ∨ (0 ≤ (-1)*w + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))))) := by clear * - mi4 g0 ii;omega
  have f50 : 0 ≤ (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (434)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f51 : (0 ≤ (-1)*(g/8) + (-1) ∨ 0 ≤ (g/8)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*((r-e)/2) + (-1) ∨ 0 ≤ ((r-e)/2)) := by clear * - ii;omega
  have f53 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  exact FP2x930.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf y) (.leaf ((r-e)/2))) (.branch 13 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,⟨f1,f3⟩⟩,⟨⟨f4,f6⟩,⟨f7,f8⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,f12⟩⟩,⟨⟨f17,f22⟩,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f35⟩,⟨f36,f38⟩⟩⟩,⟨⟨⟨f39,f44⟩,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f23 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
  have f25 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f29 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
  have f31 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f33 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f38 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
  have f39 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
  have f40 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
  have f41 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - vm ii iv;omega
  have f42 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - vm ii iv;omega
  have f43 : 0 ≤ i + y := by clear * - mi0;omega
  have f44 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
  have f46 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
  have f47 : (0 ≤ e + (-1) ∨ (0 ≤ i + (-1) ∨ (0 ≤ (-1)*a + (1) ∨ (0 ≤ a + (-3) ∨ 0 ≤ y + (-2))))) := by clear * - mi3 en ii;omega
  have f48 : 0 ≤ (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f49 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f50 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f51 : (0 ≤ (-1)*(u/2) ∨ 0 ≤ (u/2) + (-1)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f53 : (0 ≤ (-1)*w + (4) ∨ 0 ≤ w + (-5)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*(u/2) + (1) ∨ 0 ≤ (u/2) + (-2)) := by clear * - ii;omega
  have f55 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*(g/4) + (1) ∨ 0 ≤ (g/4) + (-2)) := by clear * - ii;omega
  have f57 : (0 ≤ (-1)*w + (5) ∨ 0 ≤ w + (-6)) := by clear * - ii;omega
  have f58 : (0 ≤ (-1)*(a/2) ∨ 0 ≤ (a/2) + (-1)) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*k + (3) ∨ 0 ≤ k + (-4)) := by clear * - ii;omega
  have f60 : (0 ≤ (-1)*w + (7) ∨ 0 ≤ w + (-8)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f63 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f64 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
  exact FP2x931.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨⟨f11,f12⟩,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,⟨f17,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f25,⟨f27,f29⟩⟩,⟨⟨f31,f33⟩,⟨f34,f35⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36,⟨f38,f39⟩⟩,⟨f40,⟨f41,f42⟩⟩⟩,⟨⟨f43,⟨f44,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,f50⟩⟩⟩⟩,⟨⟨⟨f51,⟨f52,f53⟩⟩,⟨f54,⟨f55,f56⟩⟩⟩,⟨⟨f57,⟨f58,f59⟩⟩,⟨⟨f60,f62⟩,⟨f63,f64⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f31 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f37 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f45 : 0 ≤ i + y := by clear * - mi0;omega
  have f50 : 0 ≤ (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f51 : (0 ≤ (-1)*((r-e)/2) + (-1) ∨ 0 ≤ ((r-e)/2)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  exact FP2x932.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf y) (.leaf ((r-e)/2))) (.branch 13 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨f0,f1⟩,⟨f6,f7⟩⟩,⟨⟨f8,f9⟩,⟨f10,⟨f11,f12⟩⟩⟩⟩,⟨⟨⟨f17,f27⟩,⟨f31,f35⟩⟩,⟨⟨f37,f45⟩,⟨f50,⟨f51,f52⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f14 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
  have f15 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
  have f17 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f23 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
  have f25 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f31 : 0 ≤ g + (-4) := by clear * - ge;omega
  have f33 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
  have f43 : 0 ≤ i + y := by clear * - mi0;omega
  have f44 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
  have f45 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ (-1)*a ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 eu;omega
  have f46 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
  have f47 : (0 ≤ e + (-1) ∨ (0 ≤ i + (-1) ∨ (0 ≤ (-1)*a + (1) ∨ (0 ≤ a + (-3) ∨ 0 ≤ y + (-2))))) := by clear * - mi3 en ii;omega
  have f48 : 0 ≤ (-1188)*i + (363)*b + (897)*v + (-334)*k + (-264)*r + (32)*e + (346)*w + (82)*g + (-82)*D + (-126)*y + (-1736)*(g/8) + (-176)*(a/2) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  have f49 : (0 ≤ (-1)*((r-e)/2) + (2) ∨ 0 ≤ ((r-e)/2) + (-3)) := by clear * - ii;omega
  have f50 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
  have f51 : (0 ≤ (-1)*(a/2) + (-1) ∨ 0 ≤ (a/2)) := by clear * - ii;omega
  have f52 : (0 ≤ (-1)*((r-e)/2) + (1) ∨ 0 ≤ ((r-e)/2) + (-2)) := by clear * - ii;omega
  have f53 : (0 ≤ (-1)*(u/2) ∨ 0 ≤ (u/2) + (-1)) := by clear * - ii;omega
  have f54 : (0 ≤ (-1)*k + (2) ∨ 0 ≤ k + (-3)) := by clear * - ii;omega
  have f55 : (0 ≤ (-1)*w + (4) ∨ 0 ≤ w + (-5)) := by clear * - ii;omega
  have f56 : (0 ≤ (-1)*(g/4) + (1) ∨ 0 ≤ (g/4) + (-2)) := by clear * - ii;omega
  have f57 : (0 ≤ (-1)*(u/2) + (1) ∨ 0 ≤ (u/2) + (-2)) := by clear * - ii;omega
  have f58 : (0 ≤ (-1)*w + (5) ∨ 0 ≤ w + (-6)) := by clear * - ii;omega
  have f59 : (0 ≤ (-1)*(a/2) ∨ 0 ≤ (a/2) + (-1)) := by clear * - ii;omega
  have f60 : (0 ≤ (-1)*k + (3) ∨ 0 ≤ k + (-4)) := by clear * - ii;omega
  have f61 : (0 ≤ (-1)*w + (7) ∨ 0 ≤ w + (-8)) := by clear * - ii;omega
  have f62 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
  have f63 : (0 ≤ (-1)*b ∨ 0 ≤ b + (-1)) := by clear * - ii;omega
  have f64 : (0 ≤ (-1)*((r-e)/2) ∨ 0 ≤ ((r-e)/2) + (-1)) := by clear * - ii;omega
  have f65 : (0 ≤ (-1)*k + (1) ∨ 0 ≤ k + (-2)) := by clear * - ii;omega
  have f66 : (0 ≤ (-1)*(g/8) ∨ 0 ≤ (g/8) + (-1)) := by clear * - ii;omega
  have f67 : (0 ≤ (-1)*(g/4) + (2) ∨ 0 ≤ (g/4) + (-3)) := by clear * - ii;omega
  have f68 : (0 ≤ (-1)*((r-e)/2) + (4) ∨ 0 ≤ ((r-e)/2) + (-5)) := by clear * - ii;omega
  have f69 : (0 ≤ (-1)*(u/2) + (7) ∨ 0 ≤ (u/2) + (-8)) := by clear * - ii;omega
  exact FP2x933.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨f17,⟨f20,f21⟩⟩,⟨⟨f22,f23⟩,⟨f25,f26⟩⟩⟩,⟨⟨⟨f27,f31⟩,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩⟩,⟨⟨⟨⟨f39,⟨f40,f43⟩⟩,⟨⟨f44,f45⟩,⟨f46,f47⟩⟩⟩,⟨⟨f48,⟨f49,f50⟩⟩,⟨⟨f51,f52⟩,⟨f53,f54⟩⟩⟩⟩,⟨⟨⟨f55,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f60,f61⟩⟩⟩,⟨⟨⟨f62,f63⟩,⟨f64,f65⟩⟩,⟨⟨f66,f67⟩,⟨f68,f69⟩⟩⟩⟩⟩⟩
theorem R75x77 (ft:Frame 2 0 i b v k r e w g a z u n D) (mid:Middle69 i v k r e w g a):
 0 ≤ (162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(a-a%2)+(72998217)*D+(16003566)*(g-g%8)+(45016047)*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have Uf:e ≤ 1:=by clear * - eu;omega
  have Un:0 ≤ r:=by clear * - rn;omega
  have Uo:0 ≤ k+i:=by clear * - ki;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have V:1*(u-z) ≤ k-r+w ∧ k-r+w ≤ 1*(u-z):=by clear * - ord zd;omega
  have d:-1 ≤ D:=by clear * - lo;omega
  have Ua:2*((u-z)/2)-(u-z) ≤ D:=by clear * - lo zd;omega
  have t:2*((u-z)/2) ≤ (u-z) ∧ (u-z) ≤ 2*((u-z)/2)+1:=by clear * - ii zd;omega
  have Ug:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k:=by clear * - sh;omega
  have f:0 ≤ g ∧ g ≤ 0:=by clear * - g0;omega
  have m:w ≤ r+i:=by clear * - wi;omega
  have S:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 vn ii iv;omega
  have L:r-k-w ≤ 1*D ∨ k-r+w ≤ 1*D:=by clear * - zl;omega
  have q:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w:=by clear * - mz;omega
  have s:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have H:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*0 ≤ 0:=by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact _go 36 (_B 9 (_B 4 (_B 2 (_B 1 (_L b) (_L e)) (_B 3 (_L w) (_L r))) (_B 6 (_B 5 (_L i) (_L k)) (_B 7 (_L a) (_B 8 (_L g) (_L u))))) (_B 13 (_B 11 (_B 10 (_L z) (_L D)) (_B 12 (_L v) (_L (g/8)))) (_B 15 (_B 14 (_L (a/2)) (_L ((r-e)/2))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (0:ℤ)) (_L ((u-z)/2))))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L _cqe47_0)) (_B 3 (_L _cqe47_1) (_L _cqe47_2))) (_B 6 (_B 5 (_L (_le (_m 2 _v13) _v6)) (_L _cqe47_3)) (_B 7 (_L (_al (_le (_s (_s _v3 _v5) _v2) (_m 1 _v10)) (_le (_a (_s _v5 _v3) _v2) (_m 1 _v10)))) (_L (_p _v6))))) (_B 12 (_B 10 (_B 9 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 _v4)) (_m 30548997 _v0)) (_m (-149454771) _v11)) (_m 72998221 _v5)) (_m 54000008 _v3)) (_m 18998218 _v1)) (_m (-16003566) _v2)) (_m (-72998215) _v7)) (_m 13008915 (_m 2 _v13))) (_m 72998217 _v10)) (_m 16003566 (_m 8 _v12))) (_m 45016047 (_n 0))) (_n 0))) (_L (_al (_le _v11 (_n 0)) (_bo (_le (_n 2) _v3) (_le _v2 (_n 0)))))) (_B 11 (_L (_p _v4)) (_L (_le (_s (_m 2 _v17) (_s _v8 _v9)) _v10)))) (_B 14 (_B 13 (_L (_le _v1 (_n 1))) (_L _cqe47_5)) (_B 15 (_L (_p _v3)) (_B 16 (_L (_p (_a _v5 _v4))) (_L (_le (_m 1 (_s _v8 _v9)) (_a (_s _v5 _v3) _v2)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_le (_a (_s _v5 _v3) _v2) (_m 1 (_s _v8 _v9)))) (_L (_p _v1))) (_B 20 (_L (_le (_n (-1)) _v10)) (_L (_p _v7)))) (_B 23 (_B 22 (_L (_le _v7 (_n 0))) (_L (_le _v2 (_a _v3 _v4)))) (_B 24 (_L (_al (_le _v3 (_n 0)) (_al (_le (_n 2) _v3) (_al (_le _v2 (_n 0)) (_le (_n 2) _v2))))) (_L (_le (_m 8 _v12) _v7))))) (_B 29 (_B 27 (_B 26 (_L _cqe47_4) (_L (_le (_m 2 _v17) (_s _v8 _v9)))) (_B 28 (_L (_le (_s _v8 _v9) (_a (_m 2 _v17) (_n 1)))) (_L (_le (_a _v4 _v11) (_n 1))))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 13 (_J 6 (_C 12 (-1) (_V 3 0x1190114081d) (_C 13 (-1) (_V 3 0x1050107021e) (_C 11 0 (_V 13 0x243c792123804878f2849201080459dd49121815383cfc4960459dd3f12541034101c074890144800459dd4a122823a1fecc49f018d002612781e863dc049d) (_J 9 (_Z 31 9) (_V 12 0x2010121e3ca124823a1feac49c01080459dd49121815383cd44a00791d6d112241167751c49501d2240712004a41b0b848a018d002612781e863dc049d))))) (_C 12 (-1) (_V 3 0x1190114081d) (_C 17 (-1) (_C 14 0 (_C 13 (-1) (_V 3 0x10501070220) (_V 16 0x11d0ff6612042df2a3a448f080822ceea48121828bdc138494167f2d431235206d204459fcb50c487090f1e50120881887e384800c4fbd2d122831a004c04a0121e3ca0127e4078f431ee0049d)) (_V 14 0x269fb22048115c1529a124817ab317c49c050803e0805f121443797e04495027179711234570549b44930651f9d0121c405f7ea048312c2a0a1120064ea95d048a202fbf50127c989f34c049d)) (_C 14 0 (_J 23 (_C 17 0 (_C 13 (-1) (_V 3 0x10501070221) (_V 15 0x11d0ff6612041bd4670448f090f1e5012482020791d6d10486012051fe125047de786c48d04878f04122c121e3c1049011f79e1b121c81887e3848010d74c55122831a004c04a1090f1e081278f431ee0049d)) (_V 15 _h0Z)) (_J 23 (_V 4 0x10c01170102021f) (_J 23 (_C 13 (-1) (_V 3 0x10501070220) (_V 15 0x11d0ff6612041bd4670448f090f1e5012482020791d6d10486012051fe125047de786c48d04878f04122c121e3c1049011f79e1b121c81887e3848010d74c55122831a004c04a0090f1e081278f431ee0049d)) (_V 14 0x9dcb1a612045f25068848f2d120517b7e7127014200f82017c4851ad90a6d125c570549b448615c1526312540f82017c48705a972c512084bdd96fc4800b52e58a127c989f34c049d)))) (_V 16 (_x0 (_xL _h0Z 46 232 0x366776e00701b93a5cc00e0689407e92491e341c763c300030000000e004c2ac87dcc01e08c099ea002834b245d40170e4ae630001) 0 0x1b33ba2803f199bbf1c000c5b92b94049d)))))) (_J 6 (_C 12 (-1) (_V 3 0x1190114081d) (_C 13 (-1) (_V 3 0x1050107021e) (_C 11 0 (_V 12 0x2010243c79c123804878f2849201080459dd49121815383cd44960459dd4712540748901c4800459dd4e122823a1feac49f018d002612781e863dc049d) (_J 9 (_Z 31 9) (_V 12 0x2010121e3ca124823a1feac49c01080459dd49121815383cd44a00791d6d112241167751c49501d2240712004a41b0b848a018d002612781e863dc049d))))) (_C 12 (-1) (_V 3 0x1190114081d) (_C 17 (-1) (_V 15 (_x2 _h0Z 230 0xf7ccd5700701b93a5cc00e0689407e92491e343d785f880030000000e004c0453c77001807ccab8a00041f32ae28001 47 0x1f32ae2801f)) (_C 13 (-1) (_V 3 0x1050107021f) (_C 11 0 (_V 12 0x15383cec4810459dd6312380d96ad7849203080d0d97db121834365f5449507bf88a612342b11ed284800d0d97ea1228160508b44a004a70072127c5b92b94049d) (_J 9 (_Z 32 9) (_V 14 (_x0 (_x0 (_x0 _h0Z 568 0x54e0f3b1204255da4c800f) 368 0x71d8f0c000c0453c74800f) 47 0x4604cf50022118133d4000044bfdb9800e309542ba0050b14ed32802a230267a801f))))))))) 29 ⟨⟨⟨⟨⟨A,B⟩,⟨C.1,C.2⟩⟩,⟨⟨H.1,H.2⟩,⟨L,P⟩⟩⟩,⟨⟨⟨Q,S⟩,⟨U,Ua⟩⟩,⟨⟨Uf,Ug⟩,⟨Un,⟨Uo,V.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨V.2,W⟩,⟨d,f.1⟩⟩,⟨⟨f.2,m⟩,⟨q,s.1⟩⟩⟩,⟨⟨⟨s.2,t.1⟩,⟨t.2,y⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g:=by omega
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have Uq:b ≤ i:=by clear * - bi;omega
  have j:0 ≤ v:=by clear * - vn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have Uf:e ≤ 1:=by clear * - eu;omega
  have Un:0 ≤ r:=by clear * - rn;omega
  have Uo:0 ≤ k+i:=by clear * - ki;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have Ub:0 ≤ z:=by clear * - zn;omega
  have Ur:z ≤ 4*(z/4) ∧ 4*(z/4) ≤ z:=by clear * - zd;omega
  have V:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u:=by clear * - ord;omega
  have d:-1 ≤ D:=by clear * - lo;omega
  have Ua:2*(u/2)-u ≤ D:=by clear * - lo;omega
  have t:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1:=by clear * - ii;omega
  have Ug:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k:=by clear * - sh;omega
  have f:4 ≤ g:=by clear * - ge gd;omega
  have m:4*(g/4) ≤ g ∧ g ≤ 4*(g/4):=by clear * - gd;omega
  have Uc:0 ≤ z ∧ z ≤ 0:=by clear * - zz;omega
  have S:v ≤ e:=by clear * - ve ii iv en;omega
  have E:g ≤ r:=by clear * - far;omega
  have L:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far;omega
  have q:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - far;omega
  have s:w ≤ 2*r+i:=by clear * - far;omega
  have H:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have Q:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e ≤ 0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 35 (_B 9 (_B 4 (_B 2 (_B 1 (_L b) (_L e)) (_B 3 (_L w) (_L r))) (_B 6 (_B 5 (_L i) (_L k)) (_B 7 (_L a) (_B 8 (_L g) (_L u))))) (_B 14 (_B 11 (_B 10 (_L z) (_L D)) (_B 12 (_L v) (_B 13 (_L (g/8)) (_L (a/2))))) (_B 16 (_B 15 (_L ((r-e)/2)) (_L (u/2))) (_B 17 (_L (g/4)) (_B 18 (_L (0:ℤ)) (_L (z/4))))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L _cqe47_0) (_L _cqe47_1))) (_B 4 (_L _cqe47_2) (_B 5 (_L (_le _v7 _v3)) (_L (_le (_m 8 _v12) _v7))))) (_B 9 (_B 7 (_L _cqe47_4) (_B 8 (_L (_al (_le (_m 2 _v7) (_a _v2 _v3)) (_le (_s (_m 2 _v7) _v4) _v3))) (_L (_p _v6)))) (_B 10 (_L (_le (_m 2 _v13) _v6)) (_B 11 (_L _cqe47_3) (_L (_le _v11 _v1)))))) (_B 18 (_B 15 (_B 13 (_L (_p _v4)) (_B 14 (_L (_le (_s (_m 2 _v15) _v8) _v10)) (_L (_p _v9)))) (_B 16 (_L (_p _v9)) (_B 17 (_L (_le _v9 (_n 0))) (_L (_le _v1 (_n 1)))))) (_B 21 (_B 19 (_L _cqe47_5) (_B 20 (_L (_p _v3)) (_L (_p (_a _v5 _v4))))) (_B 22 (_L (_le _v0 _v4)) (_B 23 (_L (_le _v9 (_m 4 _v18))) (_L (_le (_m 4 _v18) _v9))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_m 1 _v8) (_a (_s (_a _v9 _v5) _v3) _v2))) (_B 26 (_L (_le (_a (_s (_a _v9 _v5) _v3) _v2) (_m 1 _v8))) (_L (_p _v1)))) (_B 28 (_L (_le (_n (-1)) _v10)) (_B 29 (_L (_le (_n 4) _v7)) (_L (_p _v11))))) (_B 33 (_B 31 (_L (_le (_m 4 _v16) _v7)) (_B 32 (_L (_le _v7 (_m 4 _v16))) (_L _cqe47_6))) (_B 34 (_L (_al (_le _v2 (_a _v3 _v4)) (_bo (_le _v2 (_s (_a (_m 2 _v7) _v6) _v3)) (_le (_s (_a (_m 2 _v7) _v6) _v3) _v2)))) (_B 35 (_L (_le _v2 (_a (_m 2 _v3) _v4))) (_L (_le (_m 2 _v15) _v8)))))) (_B 42 (_B 39 (_B 37 (_L (_le _v8 (_a (_m 2 _v15) (_n 1)))) (_B 38 (_L (_le (_a _v4 _v11) (_n 1))) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))))))) (_J 18 (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_V 3 0x10a01080228) (_C 15 0 (_C 1 0 (_C 4 0 (_V 13 _h10) (_C 5 0 (_V 8 0x20106250e1d021c011201080200052c) (_V 16 _h11))) (_V 15 _h12)) (_J 33 (_C 16 1 (_C 14 1 (_V 5 0x1110104011c0102022b) (_C 11 0 (_V 16 (_x2 _h11 153 0x251e06adbbdbf6b5d9a615167bf5f77d0905691ff0215cf4b9eca06114bc7e273b5bd94e38182bc1f7b003401e78f70001043ae447005604c08dee01304adeca7 16 0x400000dde525)) (_V 17 _h13))) (_V 6 0x1110104011e0102042a0227)) (_C 10 (-1) (_C 5 2 (_C 4 0 (_V 12 0x101041d01040110011c010d01180100012b0229032d032c) (_V 16 _h14)) (_C 14 1 (_V 5 0x1110104011c0102022d) (_C 16 1 (_C 11 0 (_V 16 (_x2 _h11 542 0xa469c49 49 0x4e0f69373e00101d5d251001c00cac7f4007023d2e63801)) (_V 17 (_x0 _h13 1 0x584df59c0018022f94800022d5af6ea0039d673995800400000000003))) (_V 6 0x1110104011e01020227042e)))) (_V 12 _h15))))) (_C 16 1 (_V 15 0x9a7ec8812047503e79849a052003e0805f12281313e69848605eacc5f122c3065976c49f027179711248570549b449b0651f9d01220405f7ea048312c2a0a112004d3f645448c3065976c12a080befd404a7) (_V 17 (_x0 (_x0 (_x0 _h12 599 0x19bfcc202408989f34e893413ffcbe124b60d5) 415 0x1) 1 0x2c3434ec0040e2ebb2a0018356815c00130d929f350002007be700007)))) (_J 33 (_V 16 _h16) (_C 13 0 (_C 14 1 (_V 5 0x1110104011c01020229) (_V 17 _h17)) (_V 13 (_x0 (_xL _h15 46 360 0x3a52e6300a41525f0c403d000003991aad003c0e646ab4001) 2 0xf4d9fc5006c086e719800d0f8bbfd200c41390946c0280642412b123))))) (_V 13 0x9a7ec88120434a468f849a052003e0805f12281313e6984861017dfa8121c17ab317c48b14165975127009c5e5c449215c1526d126c1947e74048812c2a0a112000cdfe5b448c)) (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_V 3 0x10a01080228) (_J 33 (_C 15 0 (_C 1 0 (_C 4 0 (_V 13 (_x0 _h10 2 0x1804040c3838243)) (_C 15 (-1) (_V 13 0x1010325071d0307061c02240219020e05020100052a0a27042c) (_C 10 (-1) (_C 5 0 (_V 12 0x1010325071d01040110011c010d01180100032e012d022c) (_V 16 _h18)) (_V 12 (_x0 _h15 0 0x1561059c0240000000000181561059c003))))) (_V 15 _h12)) (_C 14 1 (_V 5 0x1110104011c0102022a) (_C 11 0 (_V 16 0x401022001e863dc12183807270c4a10365ab59121c15771fe048b08b3ba92124022ceea4848d08b3ba921260090f1de848203a4480e120015383d0c48c1167752412a40c6801304a804878ef4129c31ccdd784ab) (_V 16 0x12ad0d14481022001e863dc12180d96ad644870a090b39122e8b2fc03a408b3ba92126e8b2fc0399a2cbf00e38099def1c483084f8b4f120015383d0c48c04cef78e12a80c6801304a8014597e012982b94639c4ab)))) (_C 5 2 (_C 15 0 (_C 1 0 (_C 4 0 (_V 13 (_x0 _h10 0 0x7000f0d07040f0b)) (_C 5 0 (_V 10 0x1010325071d0107021c010201000227022e012c) (_V 16 (_x2 _h18 185 0x1 1 0x3)))) (_V 15 (_x0 _h12 2 0x14ef15a3000400f7ce0000114d2e623001))) (_C 4 0 (_V 15 0x54e0f3712040f431ee449a01200c4fbd291277d0c7b83860791d6d1121011677524490042c2b7812701167752448d0459dd4912601c80ccf048008b3ba9212ac2a7079a84aa018d002612a0190904704ac) (_V 16 (_x0 _h14 0 0x800000000001)))) (_C 16 1 (_C 14 1 (_V 5 0x1110104011c0102022c) (_C 11 0 (_V 16 (_x2 _h11 542 0xa469c49 0 0x9c0dde5208000006563fa00040f3b1d6000f03aba4a200040dde5208001)) (_V 14 0x11677534481022001e863dc121809c5e5c44870ba00911122c07a18f4049f08b3ba92126c0ff9e67c48307fe25571200190904ac48c07a18f4012ac0c6801304a80b367edf12b41ff3ccf84ac))) (_V 6 0x1110104011e0102042b0227))))) (_C 16 1 (_C 15 (-2) (_C 13 (-1) (_V 3 0x10a0108022a) (_V 16 0x12ad0d144810a090b39126808837036b839d01e863dc12180d96ad64487a2cbf00e9022ceea4849ba2cbf00e668b2fc038e02677bc7120c213e2d3c480054e0f4312300c6801304aa014597e012a4133bde384a7)) (_V 18 (_x0 (_xL _h14 92 720 0x726004c00010dd6fb5) 0 0x1f4b085002a0d889f1900500aa901c8014018f00e600742ef7f604007018f00e600542d7279f40130fe71f9e006c0ce601f40000af164c400942e0fab0400428c4082c12a060cb30484a7))) (_V 17 (_x0 (_x0 (_x0 _h12 599 0x19bfcc202408989f34e893413ffcbe124b60d5) 415 0x1) 1 0x2c3434ec0040e2ebb2a0018356815c00130d929f350002007be700007)))) (_J 33 (_V 16 _h16) (_C 13 0 (_C 14 1 (_V 5 0x1110104011c01020229) (_V 17 _h17)) (_V 13 (_x0 (_xL _h15 46 360 0x3a52e6300a41525f0c403d000003991aad003c0e646ab4001) 2 0xf4d9fc5006c086e719800d0f8bbfd200c41390946c0280642412b123))))) (_V 13 0xa9c1e7612042f88a7f049a062004a70072122816e4ae5048615c152a1121c2c0a116848b1720a12c127009c5e5c44921a1b2fb6126c129c01c84881588f6941200116774cc48c))) 38 ⟨⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨C.2,⟨E,H.1⟩⟩⟩,⟨⟨H.2,⟨L,P⟩⟩,⟨Q.1,⟨Q.2,S⟩⟩⟩⟩,⟨⟨⟨U,⟨Ua,Ub⟩⟩,⟨Uc.1,⟨Uc.2,Uf⟩⟩⟩,⟨⟨Ug,⟨Un,Uo⟩⟩,⟨Uq,⟨Ur.1,Ur.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨V.1,⟨V.2,W⟩⟩,⟨d,⟨f,j⟩⟩⟩,⟨⟨m.1,⟨m.2,o⟩⟩,⟨q,⟨s,t.1⟩⟩⟩⟩,⟨⟨⟨t.2,⟨y,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g:=by omega
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have j:0 ≤ v:=by clear * - vn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have V:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u:=by clear * - ord;omega
  have Ua:2*(u/2)-u ≤ D:=by clear * - lo;omega
  have t:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1:=by clear * - ii;omega
  have f:4 ≤ g:=by clear * - ge gd;omega
  have m:4*(g/4) ≤ g ∧ g ≤ 4*(g/4):=by clear * - gd;omega
  have Uc:0 ≤ z ∧ z ≤ 0:=by clear * - zz;omega
  have S:v ≤ e:=by clear * - ve ii iv en;omega
  have E:k ≤ r-w ∧ r-w ≤ k:=by clear * - near;omega
  have L:g-1*D ≤ r+i:=by clear * - near;omega
  have q:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n:=by clear * - near;omega
  have s:a+2*g-w-r ≤ 1*n ∨ 2*g-r-i ≤ 2*n:=by clear * - near;omega
  have H:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have Q:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e ≤ 0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 36 (_B 10 (_B 5 (_B 2 (_B 1 (_L b) (_L e)) (_B 3 (_L w) (_B 4 (_L r) (_L i)))) (_B 7 (_B 6 (_L k) (_L a)) (_B 8 (_L g) (_B 9 (_L u) (_L z))))) (_B 15 (_B 12 (_B 11 (_L D) (_L v)) (_B 13 (_L (g/8)) (_B 14 (_L (a/2)) (_L ((r-e)/2))))) (_B 17 (_B 16 (_L (u/2)) (_L (g/4))) (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L n)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L _cqe47_0)) (_B 3 (_L _cqe47_1) (_B 4 (_L _cqe47_2) (_L (_le _v5 (_s _v3 _v2)))))) (_B 7 (_B 6 (_L (_le (_s _v3 _v2) _v5)) (_L (_le (_m 8 _v12) _v7))) (_B 8 (_L _cqe47_4) (_B 9 (_L (_le (_s _v7 (_m 1 _v10)) (_a _v3 _v4))) (_L (_p _v6)))))) (_B 15 (_B 12 (_B 11 (_L (_le (_m 2 _v13) _v6)) (_L _cqe47_3)) (_B 13 (_L (_le _v11 _v1)) (_B 14 (_L (_p _v4)) (_L (_le (_s (_m 2 _v15) _v8) _v10))))) (_B 17 (_B 16 (_L (_p _v9)) (_L (_le _v9 (_n 0)))) (_B 18 (_L (_le (_m 1 _v8) (_a (_s (_a _v9 _v5) _v3) _v2))) (_B 19 (_L (_le (_a (_s (_a _v9 _v5) _v3) _v2) (_m 1 _v8))) (_L (_p _v1))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_le (_n 4) _v7)) (_L (_p _v11))) (_B 23 (_L (_le (_m 4 _v16) _v7)) (_B 24 (_L (_le _v7 (_m 4 _v16))) (_L _cqe47_6)))) (_B 27 (_B 26 (_L (_le _v8 (_n 0))) (_L (_p _v8))) (_B 28 (_L (_le (_n 1) _v19)) (_B 29 (_L (_al (_le (_s (_s (_a _v6 (_m 2 _v7)) _v2) _v3) (_m 1 _v19)) (_le (_s (_s (_m 2 _v7) _v3) _v4) (_m 2 _v19)))) (_L (_le (_m 2 _v15) _v8)))))) (_B 35 (_B 32 (_B 31 (_L (_le _v8 (_a (_m 2 _v15) (_n 1)))) (_L (_le (_a _v4 _v11) (_n 1)))) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_J 28 (_C 15 (-1) (_V 3 0x11a011e0220) (_C 13 (-1) (_V 3 0x10b01090221) (_C 14 0 (_V 13 _h19) (_C 19 5 (_C 5 1 (_C 5 0 (_C 14 1 (_C 4 0 (_V 9 _h1a) (_C 5 (-1) (_V 9 _h1b) (_V 13 0x72dcda9127c0463d0c7b83870459dd491223d0c7b838401bab20a1233d0c7c0394021615af120807489014480042c2b5e1298063400984a1054e0f3b12a031ef73a44a7))) (_V 9 (_x0 _h1b 0 0x4000d))) (_C 14 1 (_C 11 0 (_V 13 _h1c) (_V 9 _h1d)) (_C 16 1 (_V 17 _h1e) (_V 13 _h1f)))) (_C 14 1 (_V 13 0x72dcda9120414601313e69848715c1526d122009a3500c4850fd347db12301313e6c049403409ec212084122070848004fce34512341a04f6104a504fce32c12901f0402f84a1) (_C 16 1 (_V 16 0xb4fc180481051804c4f9a6121c570549b449901f10946121084eaf3fc48c10fc58bd125c570549b448e0e26d662120c2fba91e448027cbcd8d12350fc58bd04a61c4dacc412944829ec1c4a407c100be1284ae0a93684a0) (_V 15 (_x0 (_xL _h19 106 559 0x86fbe9) 5 0x1f2788baaec20d8bb831990ee9f0667e0c4c1cf5c61112a38a45838a7f7ad4a2151596ec97f4c0e9aa185498f7a16b225302538039094203d0c74825))))) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_V 9 (_x0 _h1a 32 0x1)) (_C 5 (-1) (_V 9 _h1b) (_V 13 (_x0 _h1c 14 0x263c2e900ac0000000000304c30f1d0010130c3c740090263c2e9)))) (_V 9 (_x0 _h1d 0 0xb0201060a05))) (_V 9 (_x0 _h1b 2 0x1c003))) (_C 11 0 (_C 5 1 (_C 14 1 (_V 13 (_x2 _h1c 92 0x301e6f7000c00000000001 14 0x301e6f7)) (_C 16 1 (_V 17 (_x0 _h1e 15 0x7572fba00000ba9bad0002849f5d5a00020a4a2fec00403b097af)) (_V 13 (_x2 _h1f 93 0x1 0 0xf)))) (_V 15 _h1g)) (_V 15 _h1h))))))) (_C 15 (-1) (_V 3 0x11a011e0220) (_C 13 (-1) (_V 3 0x10b01090221) (_C 14 0 (_V 13 _h19) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_V 9 (_x0 _h1a 0 0x301010105)) (_C 19 2 (_V 14 0x15383cec4810a7e254a127c0c6013f38c7449502dc95ca121c29f8956449c0d0d97db122009c5e5c448517d8e08212502dc95cac4820ac47b4a12005b92b9584a404a70072128453f12ac84a7) (_C 5 (-1) (_V 9 _h1b) (_V 13 (_x2 _h1c 92 0x2b0301e6f7000c05889194001 0 0x98f0a4800f))))) (_V 9 (_x0 _h1d 0 0xb0101010a05))) (_V 9 (_x0 _h1b 0 0x6000b))) (_C 11 0 (_C 5 1 (_C 14 1 (_V 13 (_x0 _h1c 1 0x4c785240008261878e80040d419b1e003)) (_C 16 1 (_V 17 (_x0 _h1e 138 0x1)) (_V 13 (_x0 _h1f 92 0x1)))) (_V 15 (_x0 _h1g 92 0xc000000001))) (_V 15 (_x0 _h1h 92 0x1)))))))) 32 ⟨⟨⟨⟨⟨A,B⟩,⟨C.1,⟨C.2,E.1⟩⟩⟩,⟨⟨E.2,H.1⟩,⟨H.2,⟨L,P⟩⟩⟩⟩,⟨⟨⟨Q.1,Q.2⟩,⟨S,⟨U,Ua⟩⟩⟩,⟨⟨Uc.1,Uc.2⟩,⟨V.1,⟨V.2,W⟩⟩⟩⟩⟩,⟨⟨⟨⟨f,j⟩,⟨m.1,⟨m.2,o⟩⟩⟩,⟨⟨q.1,q.2.1⟩,⟨q.2.2,⟨s,t.1⟩⟩⟩⟩,⟨⟨⟨t.2,y⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g:=by omega
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have j:0 ≤ v:=by clear * - vn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have Uf:e ≤ 1:=by clear * - eu;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have Ub:0 ≤ z:=by clear * - zn;omega
  have V:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u:=by clear * - ord;omega
  have d:-1 ≤ D:=by clear * - lo;omega
  have Ua:2*(u/2)-u ≤ D:=by clear * - lo;omega
  have t:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1:=by clear * - ii;omega
  have f:4 ≤ g:=by clear * - ge gd;omega
  have m:4*(g/4) ≤ g ∧ g ≤ 4*(g/4):=by clear * - gd;omega
  have Uc:0 ≤ z ∧ z ≤ 0:=by clear * - zz;omega
  have S:v ≤ e:=by clear * - ve ii iv en;omega
  have E:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - high;omega
  have L:w ≤ 2*r+i-4*v:=by clear * - high;omega
  have Up:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - high;omega
  have q:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - high ii iv;omega
  have s:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have H:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e ≤ 0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  obtain Uj|Uj:=lt_or_ge ((r-e)/2) 2
  ·obtain Ud|Ud:=lt_or_ge (u/2) 3
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,H]
    ·obtain O|O:=lt_or_ge e 1
     ·linarith only[Uj,O,C,P,f,E,L,j,y]
     ·obtain G|G:=lt_or_ge ((r-e)/2) 1
      ·linarith only[G,C,P,f,E,L,j,y,Uf]
      ·obtain K|K:=lt_or_ge k 3
       ·obtain M|M:=lt_or_ge (u/2) 2
        ·linarith only[Uj,F,O,M,A,C,P,Ub,V,d,t,f,E,s,j,Q,B]
        ·obtain N|N:=lt_or_ge (g/4) 2
         ·linarith only[F,O,G,K,M,N,A,C,V,d,Ua,m,Uc,s,j,Q,B]
         ·linarith only[Uj,Ud,N,A,C,P,Ub,V,t,m,E,j,y,Uf,B]
       ·obtain q|q:=q
        ·linarith only[Uj,Ud,F,O,K,U,A,C,P,Ub,V,d,t,E,q,s,Q]
        ·linarith only[Uj,Ud,K,C,Ub,V,t,f,E,q,Uf]
   ·linarith only[Uj,Ud,A,C,P,V,Ua,Uc,E,L,Up,s,H,j,Q,Uf,B]
  ·obtain Ud|Ud:=lt_or_ge (u/2) 2
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,H]
    ·obtain O|O:=lt_or_ge k 3
     ·obtain G|G:=lt_or_ge (u/2) 1
      ·obtain K|K:=lt_or_ge ((r-e)/2) 3
       ·obtain M|M:=lt_or_ge e 1
        ·obtain N|N:=lt_or_ge i 1
         ·linarith only[G,K,M,N,A,C,P,Ub,V,t,f,E,j,B]
         ·obtain T|T:=lt_or_ge k 1
          ·linarith only[T,K,M,A,C,P,f,E,j,y,B]
          ·linarith only[T,F,G,K,M,N,A,C,P,Ub,V,d,t,S,E,s,Q]
        ·linarith only[Uj,F,G,M,U,A,C,P,Ub,V,d,t,E,s,j,Q,B]
       ·obtain M|M:=lt_or_ge (g/4) 2
        ·linarith only[F,K,M,U,A,C,P,d,m,S,E,s,Q,W,B]
        ·linarith only[F,O,G,M,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      ·obtain K|K:=lt_or_ge (g/4) 2
       ·obtain M|M:=lt_or_ge i 1
        ·linarith only[Uj,F,O,G,M,A,C,P,V,Ua,Uc,E,s,j,Q,W,B]
        ·linarith only[Uj,G,K,M,A,C,V,d,Ua,m,Uc,S,E,s,H,Q,W,B]
       ·linarith only[F,O,K,A,P,d,m,E,s,j,Q,y,W,B]
     ·obtain q|q:=q
      ·obtain K|K:=lt_or_ge (g/4) 2
       ·linarith only[Ud,F,O,K,U,A,P,Ub,V,d,t,m,S,E,q,s,Q]
       ·linarith only[Ud,F,K,U,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      ·obtain K|K:=lt_or_ge ((r-e)/2) 3
       ·linarith only[Ud,F,O,K,U,A,C,Ub,V,d,t,f,E,q,s,Q,B]
       ·obtain M|M:=lt_or_ge (g/4) 2
        ·linarith only[F,O,K,M,U,A,C,d,m,S,E,s,H,Q,B]
        ·linarith only[Ud,F,M,U,A,Ub,V,d,t,m,E,q,s,j,Q,W,B]
   ·obtain F|F:=lt_or_ge (a/2) 1
    ·obtain O|O:=lt_or_ge (g/4) 2
     ·linarith only[Uj,Ud,F,O,U,A,C,V,Ua,m,Uc,S,E,s,H,Q,W,B]
     ·obtain G|G:=lt_or_ge (g/8) 1
      ·linarith only[O,G,m,s]
      ·obtain K|K:=lt_or_ge ((r-e)/2) 4
       ·obtain M|M:=lt_or_ge (u/2) 4
        ·linarith only[O,G,K,M,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 3
         ·linarith only[O,G,N,A,C,P,d,m,E,L,Up,H,j,Q,B]
         ·obtain T|T:=lt_or_ge (g/4) 3
          ·obtain l|l:=lt_or_ge (a/2) 0
           ·linarith only[l,P,H]
           ·linarith only[T,l,G,N,U,A,C,P,d,m,S,E,Q,W,B]
          ·linarith only[T,G,K,A,C,P,d,m,E,L,H,j,Q,Uf,B]
       ·obtain M|M:=lt_or_ge (g/4) 3
        ·linarith only[G,K,M,U,A,C,P,d,m,S,E,H,Q,W,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 6
         ·obtain T|T:=lt_or_ge (u/2) 5
          ·linarith only[T,G,M,N,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
          ·obtain l|l:=lt_or_ge (a/2) 0
           ·linarith only[l,P,H]
           ·obtain Ue|Ue:=lt_or_ge ((r-e)/2) 5
            ·obtain Uh|Uh:=lt_or_ge (u/2) 7
             ·linarith only[l,Ue,Uh,G,M,A,C,P,Ub,V,d,t,m,E,j,Q,y,B]
             ·obtain Um|Um:=lt_or_ge i 1
              ·obtain Ui|Ui:=lt_or_ge (g/8) 2
               ·obtain Uk|Uk:=lt_or_ge e 1
                ·obtain Ul|Ul:=lt_or_ge (u/2) 8
                 ·linarith only[Ue,Um,Uk,Ul,M,A,C,P,Ub,V,t,m,E,j,B]
                 ·linarith only[l,Ue,Uk,Ul,U,A,C,P,V,Ua,Uc,E,L,s,j,Q,B]
                ·linarith only[l,Ui,Uk,K,U,A,C,P,d,E,L,s,Q,B]
               ·linarith only[l,Ue,Um,Ui,A,C,P,d,E,L,Up,s,Q,B]
              ·obtain Ui|Ui:=lt_or_ge e 1
               ·obtain Uk|Uk:=lt_or_ge (g/8) 2
                ·obtain Ul|Ul:=lt_or_ge k 7
                 ·linarith only[l,Uh,Ul,G,K,A,C,P,V,Ua,Uc,E,j,Q,y,W,B]
                 ·linarith only[l,Um,Uk,Ul,K,A,C,d,S,L,s,Q,W]
                ·linarith only[l,Ue,Ui,Uk,A,C,P,d,E,L,s,j,Q,B]
               ·linarith only[l,Um,Ui,K,A,C,P,d,E,L,s,j,Q,B]
            ·obtain Uh|Uh:=lt_or_ge (g/4) 4
             ·linarith only[l,Ue,Uh,U,A,C,P,d,m,S,E,s,Q,W,B]
             ·linarith only[l,Uh,N,U,A,C,P,d,m,E,L,s,j,Q,B]
         ·obtain T|T:=lt_or_ge (g/4) 4
          ·linarith only[T,N,U,A,C,P,d,m,S,E,s,H,Q,W,B]
          ·obtain l|l:=lt_or_ge (g/8) 2
           ·linarith only[T,l,m,s]
           ·obtain Ue|Ue:=lt_or_ge (g/4) 5
            ·linarith only[l,Ue,N,U,A,C,P,d,m,S,E,H,Q,W,B]
            ·obtain Uh|Uh:=lt_or_ge ((r-e)/2) 8
             ·obtain Um|Um:=lt_or_ge (u/2) 12
              ·linarith only[l,Ue,Uh,Um,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
              ·obtain Ui|Ui:=lt_or_ge (a/2) 0
               ·linarith only[Ui,P,H]
               ·obtain Uk|Uk:=lt_or_ge ((r-e)/2) 7
                ·linarith only[l,Ue,Ui,Uk,A,C,P,d,m,E,L,Up,j,Q,B]
                ·obtain Ul|Ul:=lt_or_ge (g/4) 6
                 ·linarith only[Ui,Uk,Ul,U,A,C,P,d,m,S,E,s,Q,W,B]
                 ·linarith only[Uh,Ui,Ul,A,C,P,d,m,E,L,Up,s,j,Q,B]
             ·linarith only[Uh,U,A,C,P,d,E,L,s,H,j,Q,W,B]
    ·obtain O|O:=lt_or_ge (g/4) 2
     ·linarith only[Uj,F,O,U,A,C,d,m,S,E,s,H,Q,W,B]
     ·linarith only[F,O,U,A,d,m,S,E,Up,s,H,Q,W,B]

end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma pd80 (st:Site i b v k r e w) (an:0≤a) (cn:0≤c) (td8:(k-r+w)%8=0) (wi:w≤r+i) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 first | omega | grind -ring
lemma pd81 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (cd8:c=g-g%16)
  (td8:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 have ex2:g%16≤8:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w)/8≤1
 ·by_cases bc1:(r-e)/2≤2<;>omega
 have bc1:(g)/16≤0:=by omega
 have bc2:3≤(r-e)/2:=by omega
 by_cases bc3:v≤0
 ·by_cases bc4:k≤10<;>omega
 by_cases bc4:r≤8<;>omega
end
section
end
section
end
section
lemma psp0 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (wi:w≤r+i) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cn:0≤c:=by omega
 grind -ring
lemma psp1 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (dv4:g%4=0)
  (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w≤2*r+i) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:0≤c:=by omega
 have ex2:g%8≤4:=by omega
 by_contra! bad
 by_cases bc0:(r-e)/2≤0
 ·have bc1:(g)/4≤0:=by omega
  by_cases bc2:e≤0<;>omega
 by_cases bc1:r≤2
 ·by_cases bc2:(g)/4≤0<;>omega
 by_cases bc2:(g)/8≤0
 ·by_cases bc3:(k-r+w)/2≤2
  ·have bc4:1≤(g)/4:=by omega
   by_cases bc5:i≤0
   ·have bc6:2≤(r-e)/2:=by omega
    have bc7:3≤k:=by omega
    by_cases bc8:v≤0<;>omega
   have bc6:k≤1:=by omega
   by_cases bc7:(k-r+w)/2≤1<;>omega
  by_cases bc4:w≤5
  ·have bc5:1≤v:=by omega
   have bc6:5≤k:=by omega
   have bc7:(k-r+w)/2≤3:=by omega
   by_cases bc8:(r-e)/2≤1<;>omega
  by_cases bc5:i≤0
  ·have bc6:2≤(r-e)/2:=by omega
   have bc7:2≤3*r-2*g-a:=by omega
   by_cases bc8:r≤4
   ·have bc9:1≤(a)/2:=by omega
    have bc10:(k-r+w)/2≤3:=by omega
    by_cases bc11:v≤0<;>omega
   have bc9:2≤(a)/2:=by omega
   have bc10:3≤3*r-2*g-a:=by omega
   have bc11:(r-e)/2≤2:=by omega
   have bc12:k≤5:=by omega
   by_cases bc13:v≤0<;>omega
  have bc6:1≤(a)/2:=by omega
  by_cases bc7:(r-e)/2≤1
  ·by_cases bc8:w≤6<;>omega
  have bc8:3≤k:=by omega
  by_cases bc9:(k-r+w)/2≤3<;>omega
 have bc3:4≤(r-e)/2:=by omega
 have bc4:9≤r:=by omega
 by_cases bc5:(g)/8≤1<;>omega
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
private def smOne74 : TerminalSiteKind → ℤ
 | .one => 1
 | _ => 0
private def smExc74 : TerminalSiteKind → ℤ
 | .exception => 1
 | _ => 0
private theorem smCredits74 {kind:TerminalSiteKind} {x:L} (atSite:TerminalSiteAt D x kind) :
 uem D x=smOne74 kind ∧ u5m (terminalExceptional D) x=smExc74 kind := by
 have rep:uem D x=u5m (fun i=>D.k i=1) x:=by
  have e : x∈ui8 D ↔ x∈uwH (fun i=>D.k i=1):=by
   unfold ui8 uwH
   simp only[Finset.mem_map,Finset.mem_filter]
   constructor
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
  simp only[uem,u5m,e]
 rw [rep]
 cases atSite with
 | exterior away => rw[uDh8 _ _ away,uDh8 _ _ away];exact ⟨rfl,rfl⟩
 | high i h two reg => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [two,reg,smOne74,smExc74]
 | exception i h exc => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [exc.1,exc,smOne74,smExc74]
 | one i h val => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
 | zero i h val => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
 | three i h val => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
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
  (j=0 → 0≤613*r₀-512*e₀-700*w+44*(a-a%2)+788*c+1000*i+184*b-1000*v+300*mid) ∧
  (j=1 → 0≤154*k+491*r₀-237*e₀-418*w+54*(a-a%2)+191*c+1000*i-154*b-783*v+21*a) ∧
  (j=2 → (∃ f:EL,rho data=f^2) → 0≤43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 have st:=u6G data input atSite pr
 have hoG:=uk9 j J Jn x
 dsimp only at hoG
 rw[←gPow] at hoG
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
  dsimp only[r,w]; clear * - hr this ph;omega
 have cases:w≤ r+i∨(w=2*n.secondNumerator+n.leading-r∧w≤2*r+i ∧
   5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*i+2):=by
  by_cases hw:w≤ r+i
  ·exact Or.inl hw
  right
  have gp:0< n.secondNumerator:=by
   by_contra! h
   have hh:=pr.second_numerator_nonneg
   have:=(ul6 pr (by clear * - h hh;omega)).2.2.2.1
   dsimp only[r,w,i] at hw; clear * - this hw;omega
  have cl:n.crossPolynomial< n.secondNumerator:=by
   by_contra! h
   have aux:=(unb pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw; clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=ukb pr gp cl
  have sh:n.shiftedRoot=r-w:=by
   have:=pr.w_eq; have hh:=pr.phi_eq
   dsimp only[r,w]; clear * - this hh gc hr;omega
  have equ:w=2*n.secondNumerator+n.leading-r:=by
   have hp:=pr.polar_eq
   have hh:=pr.polar_triangle
   have hq:=pr.shift_triangle
   have hk : -i≤n.determinantRoot:=st.k
   dsimp only[i,w,r] at hw sh ⊢; clear * - hp hh hq hk hw sh;omega
  have qi:0 ≤ i∧i≤1:=by have:=st.ii; have hv:=st.vn; have hi:=st.iv; unfold i; omega
  have bound:w-i≤ n.effectivePole:=by
   have hp:=pr.shift_cap
   dsimp only[r,w,i] at hw loss qi ⊢; clear * - hp qc hw qi loss rg;omega
  have lim:w≤2*r+i:=by
   have:=pr.effective_pole_cap
   unfold r at *; clear * - this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay:=pr.middle_plane
  have hcf:=pr.umD
  have hD:=pr.D_eq
  have hsf:=pr.second_factor
  have hml:=pr.middle_lower
  have hcap:=pr.effective_pole_cap
  have h4pb:4*n.middlePayment i≤2*r-n.effectivePole+2:=by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only[i,r] at hml ⊢
   clear * - hcap hml qc;omega
  dsimp only[w,r,i] at pay h4pb bound ⊢
  clear * - pay hcf hD hsf h4pb bound gc;omega
 have an:=pr.leading_nonneg
 have gn:=pr.second_numerator_nonneg
 have smAux:
   (j=0 → 0≤613*r-512*n.finalSource-700*w+44*(n.leading-n.leading%2)+788*c+1000*i+184*uem D x-1000*kind.threeCredit+300*n.middle) ∧
   (j=1 → 0≤154*n.determinantRoot+491*r-237*n.finalSource-418*w+54*(n.leading-n.leading%2)+191*c+1000*i-154*uem D x-783*kind.threeCredit+21*n.leading) := by
  have sr:=st.so
  have rn:=st.rn
  have kn:=st.k
  obtain ⟨ob,ex⟩:=smCredits74 atSite
  rw [ob] at sr
  rw [ob]
  dsimp only [r,w,i,g] at cases dg cg
  constructor
  ·intro hj
   subst j
   have keep:n.secondNumerator%1=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%2:=by clear * - cg dg; omega
   rw [eq]
   cases kind
   ·exact Sm740exterior.row n pr keep sr rn kn cases
   ·exact Sm740high.row n pr keep sr rn kn cases
   ·exact Sm740exception.row n pr keep sr rn kn cases
   ·exact Sm740three.row n pr keep sr rn kn cases
   ·exact Sm740one.row n pr keep sr rn kn cases
   ·exact Sm740zero.row n pr keep sr rn kn cases
  ·intro hj
   subst j
   have keep:n.secondNumerator%2=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%4:=by clear * - cg dg; omega
   rw [eq]
   cases kind
   ·have aux:=Sm741exterior.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741high.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741exception.row n pr keep sr rn kn cases;have aa:=pr.exception_leading rfl;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741three.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741one.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741zero.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
 refine ⟨smAux.1,smAux.2,?_⟩
 ·intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear * - dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact psp0 st an gn lg h
  have ord:=rho_order data x m pr
  have fn:f≠0:=by intro z;apply rho_ne data;rw[hf,z,zero_pow (by decide)]
  rw[hf,ord_pow x fn] at ord
  have hoD:=uk9 2 e en x
  dsimp only at hoD
  rw[←dPow] at hoD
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
 have sg:terminalSupport g ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sv:uil D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sb:ui8 D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have av:=umP D sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 have osum:(∑ x∈sites,ord x lead%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ sites:=by
   intro x hx; apply us; simp[hx]
  have he:=unq (algebraMap K L) (D.gj 2) D.ucc sites cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[lead]
  rw[ucj]
  omega
 have asum:(∑ x∈sites,ord x lead)=((D.gj 2).natDegree:ℤ):=by
  have cover:terminalSupport lead⊆sites:=by intro x hx; apply us; simp[hx]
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
 ·have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [terminalCoordinates,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 ·simp[terminalCoordinates]
 ·simp[terminalCoordinates]
 ·have hk':=congrArg (fun a:ℤ => (a:ℚ)) hk
  push_cast at hk'
  exact hk'
 ·have hd':=congrArg (fun a:ℤ => (a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 ·push_cast;exact yo
 ·rfl
 ·unfold qDegree
  push_cast
  rw[den]
 ·rfl
 ·simp
 ·have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
section
theorem small_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (sm:j≤1∨(j=2∧∃ f:EL,rho data=f^2)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(basicSites A B ∪ uwH (terminalExceptional D)) ∪
    (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input j J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have hp:=small_at data input j J e Jn en gPow dPow
 rcases sm with lo|⟨hj,sq⟩
 ·have j01:j=0∨j=1:=by omega
  rcases j01 with hj|hj
  ·have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)≤terminalCoordinates A B r 9:=by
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
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   simp only [Finset.sum_sub_distrib]
   exact pay
  ·apply ac.sm1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).2.1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
 ·apply ac.sp
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).2.2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem log_sum (f:EL) (fn:f≠0) (df:rationalDerivative f≠0)
  (S:Finset L) (cover:terminalSupport (rationalDerivative f/f) ⊆ S) :
  (∑x∈S,ord x (rationalDerivative f/f))≤0:=by
 rw[ucW _ S cover]
 exact (utG fn df).trans (by decide)
theorem charge_at (j:ℕ) (jj:j=2∨j=3) (J:K[X]) (Jn:J≠0)
   (gPow:A.secondG B=J^(2^j)) (x:L) :
  let g:=ord x (ext (planeMap (A.secondG B)))
  uf0 j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=uk9 j J Jn x
 dsimp only at hp
 rw[←gPow] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:uf0 j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear * - dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
local notation "jK" => algebraMap K L
theorem uAP1 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 udQ D x=1 → ord x (ext (planeMap (D.gj 2)))=1:=by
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
 (∀x:L,(ord x (ext (A.terminalY B))-ord x f)%4≤1) ∨
 ∃ tw:L→ℤ,(∑x∈S,tw x)≤0 ∧ ∀x:L,-2≤tw x ∧ -((ord x (ext (A.terminalY B))-ord x f)%4)≤tw x ∧
  (ord x f=0 → 0<ord x (f+1) → 4*((ord x (ext (A.terminalY B))+ord x (f+1))/4)-ord x (ext (A.terminalY B))≤tw x):=by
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
 ·left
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
 ·rw[ey,sub_eq_add_neg];exact rb
 intro hu _
 have v:=tw_near yn fi pn x a (by rw[oi,hu,neg_zero]) ty zp
 rw[op,ord_div x (add_one df) fn,hu,sub_zero] at v
 rw[ey]
 unfold P
 clear * - v;omega

theorem denSum74 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (S:Finset L) (hs:terminalSupport (ext (planeMap B.den)) ⊆ S) :
  ((∑x∈S,ord x (ext (planeMap B.den)):ℤ):ℚ)≤(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
 rw[←uqq,ucW _ S hs,uec _ _ (plane_ne B.den_ne),spatialDegree_algebraMap,Int.cast_natCast]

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
 have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)≤terminalCoordinates A B r 9:=by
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
 have more74: ((0≤12*((terminalCoordinates A B r) 10/2)+3*uDegree (terminalCoordinates A B r)-yDegree (terminalCoordinates A B r)-6*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-3*qDegree (terminalCoordinates A B r)+25*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-18*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)) ∨ (0≤8*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+24*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)) ∨ ((0≤6*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-2*qDegree (terminalCoordinates A B r)+21*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*0+(terminalCoordinates A B r) 9) ∧ (0≤8*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-2*(terminalCoordinates A B r) 5-3*(terminalCoordinates A B r) 6+3*((terminalCoordinates A B r) 10/2)+uDegree (terminalCoordinates A B r)+yDegree (terminalCoordinates A B r)-(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-qDegree (terminalCoordinates A B r)-4*(ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ)))) ∧
  ((240:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2) → ((0≤8*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-2*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+19*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-20*(terminalCoordinates A B r) 6+2*(terminalCoordinates A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+8*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)) ∨ (0≤41*((terminalCoordinates A B r) 10/2)+41*uDegree (terminalCoordinates A B r)-82*yDegree (terminalCoordinates A B r)-11*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-41*qDegree (terminalCoordinates A B r)+100*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+3*(terminalCoordinates A B r) 5-100*(terminalCoordinates A B r) 6+41*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+85*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+97*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)) ∨ ((0≤19*((terminalCoordinates A B r) 10/2)+21*uDegree (terminalCoordinates A B r)-7*yDegree (terminalCoordinates A B r)-17*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-9*qDegree (terminalCoordinates A B r)+66*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-14*(terminalCoordinates A B r) 5-52*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+0+8*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+3*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)+6*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)+6*0+(terminalCoordinates A B r) 9) ∧ (0≤16*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-3*(terminalCoordinates A B r) 5-12*(terminalCoordinates A B r) 6+4*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-2*qDegree (terminalCoordinates A B r)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+(terminalCoordinates A B r) 9+((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240))))):=by
  have gm (x:L):ord x (ext (planeMap (A.secondG B)))=4*((J.map jK).rootMultiplicity x:ℤ):=by
   rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
  have em (x:L):ord x (ext (planeMap B.den))=4*((e.map jK).rootMultiplicity x:ℤ):=by
   rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
  have aux (x:L):=hpass x (J.map jK) (e.map jK)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df (2*ord x (ext (planeMap (A.secondG B)))) (2*ord x (ext (planeMap B.den))) (by have:=gm x;clear * - this;omega) (by have:=em x;clear * - this;omega)
  have dz:=denSum74 A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  by_cases mz:m=0
  ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
       (div:ord x f%4=0):2≤ord x (rationalDerivative f/f):=by
    obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
    obtain ⟨wn,wo⟩:=lr df
    have gj:(J.map jK).rootMultiplicity x=1:=by have :=gm x;clear * - this gh;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have :=em x;clear * - this eh;omega
    rw[wo,ofr]
    rw[ofr] at div
    exact ufC.uCEE x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
     (zero:ord x f=0):2≤ord x (rationalDerivative f/f) ∧ (4≤ord x (f+1) → 6≤ord x (rationalDerivative f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) (by rw[eh];norm_num) (by rw[gh];norm_num)).2 nn
    clear * - a0;omega
   constructor
   ·left
    apply ac.pf2wa dn
    have pt (x:L) := xf2wa74 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·intro jfee
    left
    apply ac.pf2fa dn jfee
    have pt (x:L) := xf2fa74 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  have cp:=uAGf A B 2 J e Jn gPow dPow f fn mz S
   (((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
   ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have ym:(16:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) ≤
     4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr cp
   rw[Finset.sum_sub_distrib] at h
   push_cast at h ⊢
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linarith only[h]
  have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
      -1≤ord x m-|ord x f|:=by
   obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
   have gj:(J.map jK).rootMultiplicity x=0:=by have :=gm x;clear * - this gz;omega
   rw[ofr] at hu ⊢
   exact ufC.uCNX x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
  rcases inverse74 A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·
   constructor
   ·right;left
    apply ac.pf2wb ym
    have pt (x:L) := xf2wb74 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·intro jfee
    right;left
    apply ac.pf2fb dn dz jfee
    have pt (x:L) := xf2fb74 (hp x) (uqy data input x (hp x)) (uBOC data input x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  ·
   constructor
   ·right;right
    constructor
    ·apply ac.pf2wc0 tcap fee
     have pt (x:L) := xf2wc074 (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2 (uAP1 data input x) (uA8z data input x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [Finset.sum_sub_distrib]
     exact pay
    apply ac.twist78s4 (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S) tcap
    have pt (x:L):=twistF2x784 (hp x) (hua x).1 (hua x).2.1 (hua x).2.2 (uqy data input x (hp x)) (uBOC data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
    exact pay
   ·intro jfee
    right;right
    constructor
    ·apply ac.pf2fc0 dn ym jfee tcap fee
     have pt (x:L) := xf2fc074 (hp x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (uAP1 data input x) (uA8z data input x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [Finset.sum_sub_distrib]
     exact pay
    apply ac.twist78s3 jfee tcap fee
    have pt (x:L):=twistF2x783 (hp x) (hua x).1 (hua x).2.1 (hua x).2.2 (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
    simp only[Finset.sum_sub_distrib]
    exact pay
 have baseline78: ((0≤12*((terminalCoordinates A B r) 10/2)+3*uDegree (terminalCoordinates A B r)-yDegree (terminalCoordinates A B r)-6*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-3*qDegree (terminalCoordinates A B r)+25*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-18*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)) ∨ (0≤8*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+24*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)) ∨ (0≤6*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-2*qDegree (terminalCoordinates A B r)+21*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*0+(terminalCoordinates A B r) 9)):=by
  rcases more74.1 with a|b|c
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr c.1)
 by_cases e0:120000≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 ·have pt (x:L):=uCGq (uA8z data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE6 baseline78 dn qht qe0 fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
 have e0:((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤120000:=by omega
 have more73:
     (59*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤4194400+52*(B.den.natDegree:ℤ) ∧
       239*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤16777216+196*(B.den.natDegree:ℤ) ∧
       48*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+8*B.den.natDegree+17*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) ∧
       (63*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤4194304+268*(B.den.natDegree:ℤ) ∨
        128*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤
        4194304+65*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*(B.den.natDegree:ℤ)) ∧
       (301*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤20971520+236*(B.den.natDegree:ℤ) ∨
        2560*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤
        20971520+1923*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+52*(B.den.natDegree:ℤ))) ∨
     (∀x:L,ord x (ext (planeMap (A.secondG B)))=4→ ord x (ext (A.terminalY B))=1) ∨
     240*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+130*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*B.den.natDegree:=by
  by_cases lo:110000≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  ·exact .inr (ucG.uCRP A B J e Jn en gPow dPow num S lo e0)
  rcases paths with h|⟨h,w⟩|h|h
  ·omega
  ·omega
  ·exact .inl h
  exact .inr (.inr h.2)
 rcases more73 with ⟨e0,short76,jj,axis,step⟩|ng|jj
 ·have pt (x:L):=R75x77 (hp x) (uqy data input x (hp x))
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
   ·left
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   ·right
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  have qs:F2Step76 (terminalCoordinates A B r)
      (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
   rcases step with hs | hs
   ·left
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   ·right
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  apply ac.uAE4 more74.1 h76 dn qht qe0 qjj qa qs
  ·have po (x:L):=uCGo (hp x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => po x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  ·have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  have more9 (x:L):=payF2x94 (hp x) (uqy data input x (hp x)) (uBOC data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => more9 x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simpa only [sub_eq_add_neg,neg_mul] using! pay
 ·have pt (x:L):=uCGp (ng x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE5 baseline78 dn qht qe0
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=payF2x93 (hp x) (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.uAE3 (more74.2 qjj) dn qht qe0 qjj fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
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
  change (∑ x∈S₀,ord x Λ)≤0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    let a:=ord x (ext (planeMap (D.gj 2)))
    0≤29*i-28*v+9*k+13*t-6*y-5*w-9*g+9*d+(g-g%16)+(ord x Λ+ord x l)+2*(a-a%2):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   have mid78:=uqy data input x (hp x)
   rw[ai,av] at ft mid78
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAcm data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=uAsG data input x e dPow hf pr dlog N.middle le_rfl
   have res:=logF3x78 ft mid78 pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp fee.1 fee.2
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,iv,ik,ir,ie,iw,ig,ia,iz,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 case neg =>
  apply Bill.f3flat73
  have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)≤terminalCoordinates A B r 16-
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
    change (spatialDegree (rationalDerivative (ux6 A B)):ℚ)≤ (A.layer.den.natDegree:ℤ)-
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
    0≤1485036*(i)-1406020*(v)+374585*(k)+846610*(t)-353635*(y)-334454*(w)-374585*(g)+374585*(d)+55774*(g-g%16)-59195*(ord x l)+4766*(ord x χ):=by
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
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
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
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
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
   0≤92000*(i)-108053*(v)+30000*(k)+59300*(t)-29300*(y)-3400*(w)-55225*(g)+30000*(d)+2000*(g-g%16):=by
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
  have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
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
    (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
  exact res
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd]
private def u4n : ueU :=⟨13,20,-33,0,-20,50,-36,20,0⟩
private theorem uAh8 {j l:ℕ} (lj:l+3≤j) (mid:4≤l) :
    u4n.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have pr:=uCG7 node sharp ft (by omega) (by omega) lj (by omega) mid pos floor
 simp only[ueU.value,u4n,zero_mul,add_zero]
 linarith only[pr]
private theorem uCX6 {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:64*d≤ -64) (high:yDegree x=1024) (fee:(jm:ℚ)≤1)
  (pay:169*(db:ℤ)+106*dp≤53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
  {cash:ℕ} {spent:ℤ} (le:spent≤(cash:ℤ))
  (better:166*(db:ℤ)+104*dp≤52*k+52*(2*t+y)-104*y-10*(g-w)-52*g+92*i-208*v+52*(64*d)+320*jm+spent)
  (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*(64*d)+2*spent)
  (ext0:14*(db:ℤ)+13*dp≤(3)*k+(10)*(2*t+y)+(2)*(g-w)+(-10)*g+(14)*i+(10)*(64*d)+(1)*spent)
  (addL372:12149*(db:ℤ)+12146*dp≤(2135)*k+(10011)*(2*t+y)+(-9997)*y+(2132)*(g-w)+(-9997)*g+(10005)*i+(2)*v+(9999)*(64*d)+(10000)*jm+(1136)*spent):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 left
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL372
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  have l75:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv dn75 l75
  linarith only[cv,dn75,l75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  have l74:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv74 dn74 l74
  linear_combination cv74 + (3/2) * ik + (10) * ir - (8) * ig - (2) * iw + (14) * ii + (10) * dn74 + l74
 refine ⟨⟨high,?_,?_⟩,?_⟩ <;> (have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee,l]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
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
  (df₂:(J*e).derivative≠0) (hj:9≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
  (gap:yDegree (terminalCoordinates A B r)=1024) : uoJ A B r:=by
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℤ):ℚ)≤1:=by
  rcases uAsr (B:=B) input j hj J e Jn en gPow dPow S with ⟨_,hm⟩|⟨low,_⟩|up
  ·exact hm
  ·linarith only[gap,low]
  ·linarith only[gap,up]
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
  rw[ucW _ S Finset.subset_union_right]
  exact utG fn df
 have bound:64*(∑ x∈S,ord x (rationalDerivative f/f))≤ -64:=by clear * - dn;omega
 have cs:=uABF cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have pay:=Finset.sum_le_sum (s:=S)
   (fun x _ => uCYk data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay
 have better:=Finset.sum_le_sum (s:=S)
   (fun x _ => uCYl data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(uhB D cut pole x:ℤ))≤(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole S
 have gd73:=uAh8 (j:=j) (l:=6) hj (by decide)
 have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 u4n 2 gd73 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
 have gd740:=uCVQ (l:=6) hj rfl
 have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 uAUr 1 gd740 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,uAUr,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
 have gdL372:=T75gL372 (l:=6) hj (by omega)
 have payL372:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 T75L372 1136 gdL372 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,T75L372,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL372
 exact uCX6 ac bound gap mass pay le better pay73 pay740 payL372

private def uAU9 : ueU :=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem uCVm {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    uAU9.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU9,zero_mul,add_zero]
 have le:(if 0<g then e else 0)≤e:=by split <;> first | exact le_rfl | exact ft.st.en
 linarith only[p,le]
private def uAVA : ueU :=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem uCVn {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    uAVA.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG4 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVA,zero_mul,add_zero]
 linarith only[p]
private def uAVC : ueU :=⟨30,30,-13,-6,-30,62,-73,30,0⟩
private theorem uCVp {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=2) :
    uAVC.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG5 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVC,zero_mul,add_zero]
 linarith only[p]
private def uAVD : ueU :=⟨135,150,-75,-21,-150,276,-350,150,0⟩
private theorem uCVq {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=3) :
    uAVD.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG6 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVD,zero_mul,add_zero]
 linarith only[p]
private def uAVB : ueU :=⟨384,368,-224,-80,-367,800,-1024,368,0⟩
private theorem uCVo {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    uAVB.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 have gd:(32:ℤ)∣g:=(show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)).trans ft.gd
 have gn:0≤g:=by
  rcases ft.cases with t|t
  ·have:=t.1;omega
  ·have:=t.1;omega
 have bound:32*(if 0<g then e else 0)≤g:=by
  have eu:=ft.st.eu
  clear * - gn gd eu
  split <;> omega
 simp only[ueU.value,uAVB,zero_mul,add_zero]
 linarith only[p,bound]
private theorem uA8U {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -4) (lo:64≤yDegree x)
  (pay:76*(db:ℤ)+47*dp≤(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
  (extra:99*(db:ℤ)+62*dp≤31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d)
  (limit:1216*(db:ℤ)+752*dp≤384*k+368*(2*t+y)+(-224)*y+(-80)*(g-w)+(-367)*g+800*i+(-1024)*v+368*d)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:(11601*(db:ℤ)+7816*dp≤(3404)*k+(4412)*(2*t+y)+(-2458)*y+(-381)*(g-w)+(-4397)*g+(10005)*i+(-9382)*v+(4400)*d+1000*(fund+2*dp) ∧ 192*(db:ℤ)+120*dp≤(60)*k+(60)*(2*t+y)+(-29)*y+(-12)*(g-w)+(-58)*g+(72)*i+(-240)*v+(60)*d ∧ 10881*(db:ℤ)+6802*dp≤(3399)*k+(3403)*(2*t+y)+(-2230)*y+(-680)*(g-w)+(-3397)*g+(8746)*i+(-9999)*v+(3398)*d ∧ 16*(db:ℤ)+10*dp≤(5)*k+(5)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-5)*g+(14)*i+(-2)*v+(5)*d+(1)*fund ∧ 96*(db:ℤ)+60*dp≤30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d ∧ 1272*(db:ℤ)+883*dp≤(363)*k+(520)*(2*t+y)+(-263)*y+(-26)*(g-w)+(-514)*g+(1002)*i+(-999)*v+(515)*d+(22)*(fund+2*dp)) ∨ d≤ -8 ∧ 55*(db:ℤ)+38*dp≤(16)*k+(22)*(2*t+y)+(-13)*y+(-1)*(g-w)+(-22)*g+(48)*i+(-40)*v+(22)*d+(1)*(fund+2*dp) ∧ 8007*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(1)*y+(-500)*(g-w)+(-2499)*g+(3002)*i+(-9999)*v+(2500)*d ∧ 7976*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-2654)*y+(-469)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d ∧ 196044*(db:ℤ)+196041*dp≤(35516)*k+(160525)*(2*t+y)+(2700)*y+(35513)*(g-w)+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*d+(33334)*fund ∧ 441*(db:ℤ)+285*dp≤135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*fund ∧ 116577*(db:ℤ)+77514*dp≤(34946)*k+(42568)*(2*t+y)+(-23215)*y+(-4117)*(g-w)+(-42562)*g+(100002)*i+(-95795)*v+(42563)*d+(521)*(fund+2*dp))
  (ext0:41*(db:ℤ)+26*dp≤(13)*k+(13)*(2*t+y)+(15)*y+(-2)*(g-w)+(-13)*g+(28)*i+(-50)*v+(13)*d)
  (ext1:45*(db:ℤ)+28*dp≤(14)*k+(14)*(2*t+y)+(-15)*y+(-3)*(g-w)+(-13)*g+(17)*i+(-56)*v+(14)*d):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;left;refine ⟨?_,?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (13/2) * ik + (13) * ir + (15) * ie - (15) * ig + (2) * iw + (28) * ii - (50) * iv + (13) * dn74
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7) * ik + (14) * ir - (15) * ie - (16) * ig + (3) * iw + (17) * ii - (56) * iv + (14) * dn74
 refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr limit
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·rcases added with ⟨addL411,newL9x196,addL83,sa,added,l76⟩|⟨dn8,newL9x598,addL118,addL121,addL449,added,m76⟩
  ·left
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL411
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr newL9x196
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL83
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv74:=Int.cast_le (R:=ℚ).mpr sa
    have dn74:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv74 dn74
    linear_combination cv74 + (5/2) * ik + (5) * ir - (6) * ie - (6) * ig + iw + (14) * ii - (2) * iv + (5) * dn74 + refund
   refine ⟨?_,?_⟩
   ·have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr l76
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
  ·right
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr newL9x598
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL118
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL121
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL449
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   ·have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr m76
   have dn:=Int.cast_le (R:=ℚ).mpr dn8
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]

private def uAUx : ueU :=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem uCVX {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    uAUx.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGr node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUx,zero_mul,add_zero]
 linarith only[p]
private def uAUy : ueU :=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem uCVY {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    uAUy.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGs node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUy,zero_mul,add_zero]
 linarith only[p]
private def uAUz : ueU :=⟨19,21,-40,-3,-21,38,-49,21,46⟩
private theorem uCVZ {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    uAUz.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGt node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAUz,zero_mul,add_zero]
 linarith only[p]
private theorem uCVW {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:256≤yDegree x) (fee:2*(jm:ℚ)≤yDegree x+44)
  (pay:83*(db:ℤ)+52*dp≤(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
  (extra:182*(db:ℤ)+114*dp≤57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:62*(db:ℤ)+40*dp≤19*k+21*(2*t+y)+(-40)*y+(-3)*(g-w)+(-21)*g+38*i+(-49)*v+21*d+46*jm+1*fund)
  (ext0:16*(db:ℤ)+16*dp≤(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(58)*i+(13)*d+(2)*fund)
  (newL9x638:64*(db:ℤ)+43*dp≤(19)*k+(24)*(2*t+y)+(-43)*y+(-2)*(g-w)+(-24)*g+(50)*i+(-51)*v+(24)*d+(41)*jm+(1)*fund)
  (addL485:5441*(db:ℤ)+5438*dp≤(955)*k+(4483)*(2*t+y)+(-4574)*y+(952)*(g-w)+(-4469)*g+(10005)*i+(-6748)*v+(4471)*d+(10000)*jm+(909)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr newL9x638
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL485
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (3/2) * ik + (13) * ir - (10) * ig - (3) * iw + (58) * ii + (13) * dn74 + (2) * refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def uAU6 : ueU :=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem uCVj {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    uAU6.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG0 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU6,zero_mul,add_zero]
 linarith only[p]
private def uAU7 : ueU :=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem uCVk {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    uAU7.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG1 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU7,zero_mul,add_zero]
 linarith only[p]
private def uAU8 : ueU :=⟨7,32,-29,7,-32,52,-52,32,52⟩
private theorem uCVl {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    uAU8.Good72 5 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG2 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU8,zero_mul,add_zero]
 linarith only[p]
private theorem uCVi {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -32) (lo:512≤yDegree x) (fee:3*(jm:ℚ)≤yDegree x)
  (pay:67*(db:ℤ)+42*dp≤(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
  (extra:265*(db:ℤ)+166*dp≤83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:39*(db:ℤ)+39*dp≤7*k+32*(2*t+y)+(-29)*y+7*(g-w)+(-32)*g+52*i+(-52)*v+32*d+52*jm+5*fund)
  (addL183:7988*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6332)*i+(-9999)*v+(2500)*d+(7019)*jm)
  (addL192:7988*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7019)*jm):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL183
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL192
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def uAU3 : ueU :=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem uCVf {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    uAU3.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGx node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU3,zero_mul,add_zero]
 linarith only[p]
private def uAU4 : ueU :=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem uCVg {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    uAU4.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGy node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU4,zero_mul,add_zero]
 linarith only[p]
private def uAU5 : ueU :=⟨23,30,-53,-2,-30,64,-43,30,77⟩
private theorem uCVh {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    uAU5.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGz node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU5,zero_mul,add_zero]
 linarith only[p]
private theorem uCVe {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -64) (lo:2048≤yDegree x) (fee:4*(jm:ℚ)≤yDegree x)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
  (extra:1470*(db:ℤ)+922*dp≤461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:78*(db:ℤ)+53*dp≤23*k+30*(2*t+y)+(-53)*y+(-2)*(g-w)+(-30)*g+64*i+(-43)*v+30*d+77*jm+1*fund)
  (ext0:16*(db:ℤ)+16*dp≤(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(13)*i+(-14)*v+(13)*d+(5)*jm+(4)*fund)
  (addL228:7978*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-472)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7029)*jm)
  (newL9x349:38*(db:ℤ)+24*dp≤(12)*k+(12)*(2*t+y)+(-24)*y+(-2)*(g-w)+(-12)*g+(14)*i+(-40)*v+(12)*d+(33)*jm)
  (addL556:12138*(db:ℤ)+12137*dp≤(2133)*k+(10004)*(2*t+y)+(-9999)*y+(2132)*(g-w)+(-9999)*g+(10002)*i+(-9999)*v+(10000)*d+(10001)*jm+(1135)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL228
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr newL9x349
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL556
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (3/2) * ik + (13) * ir - (10) * ig - (3) * iw + (13) * ii - (14) * iv + (13) * dn74 + (5/4) * fee + (4) * refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def uAVE : ueU :=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem uCVs {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    uAVE.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG8 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVE,zero_mul,add_zero]
 linarith only[p]
private def uAVF : ueU :=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem uCVt {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    uAVF.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG9 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVF,zero_mul,add_zero]
 linarith only[p]
private def uAVG : ueU :=⟨7000,7000,-14000,-1322,-7000,12008,-17061,7000,19678⟩
private theorem uCVu {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    uAVG.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCHA node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVG,zero_mul,add_zero]
 linarith only[p]
private theorem uCVr {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -128) (lo:2048≤yDegree x) (fee:(jm:ℚ)≤1)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
  (extra:41*(db:ℤ)+26*dp≤13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm)
  (added:22322*(db:ℤ)+14000*dp≤7000*k+7000*(2*t+y)+(-14000)*y+(-1322)*(g-w)+(-7000)*g+12008*i+(-17061)*v+7000*d+19678*jm)
  {spent:ℤ} (le:(spent:ℚ)≤cash) (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
  (q76:126*(db:ℤ)+125*dp≤(21)*k+(104)*(2*t+y)+(-99)*y+(20)*(g-w)+(-99)*g+(102)*i+(-99)*v+(100)*d+(100)*jm+(11)*(spent+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr q76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]

private def uAU0 : ueU :=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem uCVb {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    uAU0.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGu node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU0,zero_mul,add_zero]
 linarith only[p]
private def uAU1 : ueU :=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem uCVc {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    uAU1.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGv node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU1,zero_mul,add_zero]
 linarith only[p]
private def uAU2 : ueU :=⟨152,152,-304,-28,-152,390,-368,152,0⟩
private theorem uCVd {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    uAU2.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGw node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU2,zero_mul,add_zero]
 linarith only[p]
private theorem uCVa {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:4096≤yDegree x)
  (pay:35*(db:ℤ)+22*dp≤(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
  (extra:35*(db:ℤ)+22*dp≤11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d)
  (added:484*(db:ℤ)+304*dp≤152*k+152*(2*t+y)+(-304)*y+(-28)*(g-w)+(-152)*g+390*i+(-368)*v+152*d)
  {spent:ℤ} (le:(spent:ℚ)≤cash) (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
  (ext0:22*(db:ℤ)+14*dp≤(7)*k+(7)*(2*t+y)+(-7)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (ext1:22*(db:ℤ)+14*dp≤(7)*k+(7)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (newL9x807:118*(db:ℤ)+80*dp≤(35)*k+(45)*(2*t+y)+(-78)*y+(-3)*(g-w)+(-45)*g+(96)*i+(-94)*v+(45)*d+(2)*spent)
  (addL299:7948*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2499)*g+(2943)*i+(-9999)*v+(2500)*d)
  (addL302:7948*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2500)*g+(6551)*i+(-9999)*v+(2500)*d)
  (r76:4232*(db:ℤ)+4231*dp≤(762)*k+(3469)*(2*t+y)+(-4224)*y+(761)*(g-w)+(-3464)*g+(10002)*i+(-3459)*v+(3464)*d+(652)*(spent+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr newL9x807
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,le]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL299
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL302
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7/2) * ik + (7) * ir - (7) * ie - (8) * ig + iw + (8) * ii - (28) * iv + (7) * dn74
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7/2) * ik + (7) * ir - (6) * ie - (8) * ig + iw + (8) * ii - (28) * iv + (7) * dn74
 refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr r76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]

private theorem uCcV {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -2) (lo:32≤yDegree x)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (newL9x463:144*(db:ℤ)+90*dp≤(45)*k+(45)*(2*t+y)+(-36)*y+(-9)*(g-w)+(-45)*g+(119)*i+(-125)*v+(45)*d)
  (newL9x845:27*(db:ℤ)+18*dp≤(8)*k+(10)*(2*t+y)+(-5)*y+(-1)*(g-w)+(-10)*g+(18)*i+(-14)*v+(10)*d+(1)*(fund+2*dp))
  (addL664:15061*(db:ℤ)+10686*dp≤(4245)*k+(6441)*(2*t+y)+(-3179)*y+(-130)*(g-w)+(-6426)*g+(10005)*i+(2)*v+(6429)*d+1094*(fund+2*dp))
  (plain:0≤7*k+8*(2*t+y)-4*y-2*(g-w)-7*g+20*i-1*b-19*v+7*d)
  (pay:64*(db:ℤ)+40*dp≤20*k+20*(2*t+y)+(-9)*y+(-4)*(g-w)+(-20)*g+41*i+(-63)*v+20*d)
  (variation:0≤39*k+39*(2*t+y)-77*y-7*(g-w)-36*g+100*i-100*v+39*d+65*b):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;right
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr newL9x463
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr newL9x845
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL664
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨lo,?_,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr plain
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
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
  (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1≤l) (lj:l+3≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r:=by
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 by_cases h:l=1
 ·right
  intro cut pole T₀ tn cn pn moved
  left
  let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
           terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
  have ac:=account data input j J e Jn en gPow dPow df₂ S (by
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=uABF cn S (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
  have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
  have small:32≤yDegree (terminalCoordinates A B r):=by
   have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
   have pw:(2:ℚ)^4≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw]
  have bound:(2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))≤ -2:=by
   have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
    rw[ucW _ S Finset.subset_union_right]
    exact utG fn df
   rw[h,pow_one]
   omega
  have plain:=Finset.sum_le_sum (s:=S) (fun x _=>uCG3 (hp x) (by omega) hl lj h)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at plain
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVw (uCcW lj h) hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gL9x463:=longRate77x9x463good (l:=l) lj (by omega)
  have pL9x463:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l longRate77x9x463 0 gL9x463 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x463,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL9x463
  have gL9x845:=longRate77x9x845good (l:=l) lj (by omega)
  have pL9x845:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l longRate77x9x845 1 gL9x845 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x845,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL9x845
  have gdL664:=T75gL664 (l:=l) lj (by omega)
  have payL664:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75L664 1094 gdL664 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L664,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL664
  have refund75:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have variation:=Finset.sum_le_sum (s:=S) (fun x _ =>
   h2VariationRow (hp x) lj h (u26 data input x) (uAB1 data input x))
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at variation
  exact uCcV ac bound small refund75 pL9x463 pL9x845 payL664 plain paid variation
 right
 by_cases special:l=6 ∧ yDegree (terminalCoordinates A B r)=1024
 ·obtain ⟨rfl,gap⟩:=special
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
 have bound (w:ℤ) (hw:w≤(2:ℤ)^l) :
   (2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))≤ -w:=by
  have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
   rw[ucW _ S Finset.subset_union_right]
   exact utG fn df
  have u:=mul_le_mul_of_nonneg_left logdeg (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have two:2≤l:=by omega
 have h2:(2:ℤ)^2≤2^l:=pow_le_pow_right₀ (by decide) two
 have small:64≤yDegree (terminalCoordinates A B r):=by
  have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
  have pw:(2:ℚ)^5≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l≤3
 ·have gd:=uCVm lj two hs
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU9 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVn lj two hs
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVA gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have gd73:=uCVo lj two hs
  have limit73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVB gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVB,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at limit73
  have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  rcases (show l=2 ∨ l=3 by omega) with atS|atS
  ·have gd72:=uCVp lj two atS
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAVC 0 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAVC,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gd740:=uA8S (l:=l) lj (by omega)
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAA9 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
   have gd741:=uA8T (l:=l) lj (by omega)
   have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uABA 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay741
   have gd742:=uCVR (l:=l) lj atS
   have pay742:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUs 1 gd742 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUs,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay742
   have gL9x196:=longRate77x9x196good (l:=l) lj (by omega)
   have pL9x196:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate77x9x196 0 gL9x196 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate77x9x196,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL9x196
   have gdL83:=T75gL83 (l:=l) lj (by omega)
   have payL83:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L83 0 gdL83 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L83,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL83
   have gdL411:=T75gL411 (l:=l) lj (by omega)
   have payL411:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc75 data input cut pole T₀ (moved data) j l T75L411 1000 gdL411 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L411,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL411
   have goodL:=T75gL76 (l:=l) lj atS
   have payL:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc75 data input cut pole T₀ (moved data) j l T75L76 22 goodL hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L76,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL
   exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inl ⟨payL411,pL9x196,payL83,pay742,extra72,payL⟩) pay740 pay741
  have gd72:=uCVq lj two atS
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAVD 4 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVD,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have gd740:=uA8S (l:=l) lj (by omega)
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAA9 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
  have gd741:=uA8T (l:=l) lj (by omega)
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uABA 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay741
  have gdL118:=T75gL118 (l:=l) lj (by omega)
  have payL118:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L118 0 gdL118 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L118,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL118
  have gdL121:=T75gL121 (l:=l) lj (by omega)
  have payL121:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L121 0 gdL121 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L121,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL121
  have gdL449:=T75gL449 (l:=l) lj (by omega)
  have payL449:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L449 33334 gdL449 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L449,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL449
  have gL9x598:=longRate77x9x598good (l:=l) lj atS
  have pL9x598:=Finset.sum_le_sum (s:=S) (fun x _ =>
    lowSum9 data input cut pole T₀ (moved data) j l longRate77x9x598 1 gL9x598 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x598,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL9x598
  have goodM:=T75gM76 (l:=l) lj atS
  have payM:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75M76 521 goodM hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75M76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payM
  exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inr ⟨bound 8 (by rw[atS];decide),pL9x598,payL118,payL121,payL449,extra72,payM⟩) pay740 pay741
 have late:4≤l:=by omega
 have h4:(2:ℤ)^4≤2^l:=pow_le_pow_right₀ (by decide) late
 have wide (h:4096≤yDegree (terminalCoordinates A B r)) : uwU (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole):=by
  have gd:=uCVb lj two late
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU0 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVc lj two late
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU1 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU1,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVd lj two late
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU2 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU2,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj late
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  have gd740:=uCVU (l:=l) lj late
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUv 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUv,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
  have gd741:=uCVV (l:=l) lj late
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUw 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay741
  have gL9x807:=longRate77x9x807good (l:=l) lj (by omega)
  have pL9x807:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l longRate77x9x807 2 gL9x807 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate77x9x807,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL9x807
  have gdL299:=T75gL299 (l:=l) lj (by omega)
  have payL299:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L299 0 gdL299 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L299,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL299
  have gdL302:=T75gL302 (l:=l) lj (by omega)
  have payL302:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L302 0 gdL302 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L302,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL302
  have goodR:=T75gR76 (l:=l) lj late
  have payR:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75R76 652 goodR hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75R76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payR
  exact uCVa ac (bound 16 h4) h paid uju extra72 refund73 pay73 pay740 pay741 pL9x807 payL299 payL302 payR
 by_cases at4:l=4
 ·rcases uBj7 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=uCVX lj two at4
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUx gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUx,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVY lj two at4
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUy gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUy,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVZ lj two at4
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUz 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUz,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVS lj at4
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUt 2 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUt,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
   have gL9x638:=longRate77x9x638good (l:=l) lj (by omega)
   have pL9x638:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate77x9x638 1 gL9x638 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate77x9x638,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL9x638
   have gdL485:=T75gL485 (l:=l) lj (by omega)
   have payL485:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L485 909 gdL485 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L485,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL485
   exact uCVW ac (bound 16 h4) lo mass paid uju refund72 extra72 pay740 pL9x638 payL485
  exact wide up
 have h5:(2:ℤ)^5≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 ·rcases uBj8 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=uCVj lj two at5
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU6 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU6,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVk lj two at5
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU7 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU7,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVl lj two at5
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU8 5 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU8,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gdL183:=T75gL183 (l:=l) lj (by omega)
   have payL183:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L183 0 gdL183 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L183,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL183
   have gdL192:=T75gL192 (l:=l) lj (by omega)
   have payL192:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L192 0 gdL192 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L192,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL192
   exact uCVi ac (bound 32 h5) lo mass paid uju refund72 extra72 payL183 payL192
  exact wide up
 have h6:(2:ℤ)^6≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 ·rcases uAsr (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨gap,hm⟩|⟨lo,hi,mass⟩|up
  ·exact (special ⟨at6,gap⟩).elim
  ·have gd:=uCVf lj two at6
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU3 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU3,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVg lj two at6
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU4 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU4,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVh lj two at6
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU5 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU5,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVT lj at6
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUu 4 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUu,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
   have gdL228:=T75gL228 (l:=l) lj (by omega)
   have payL228:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L228 0 gdL228 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L228,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL228
   have gL9x349:=longRate77x9x349good (l:=l) lj (by omega)
   have pL9x349:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate77x9x349 0 gL9x349 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate77x9x349,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL9x349
   have gdL556:=T75gL556 (l:=l) lj (by omega)
   have payL556:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L556 1135 gdL556 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L556,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL556
   exact uCVe ac (bound 64 h6) lo mass paid uju refund72 extra72 pay740 payL228 pL9x349 payL556
  exact wide up
 have h7:(2:ℤ)^7≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases uBj4 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,mass⟩|up
 ·have at7:l=7:=by
   have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
   by_contra h
   have pw:(2:ℚ)^11≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=uCVs lj two at7
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVE gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVE,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVt lj two at7
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVF gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVF,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVu lj two at7
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVG gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVG,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj (by omega)
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  have goodQ:=T75gQ76 (l:=l) lj at7
  have payQ:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75Q76 11 goodQ hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75Q76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payQ
  exact uCVr ac (bound 128 h7) lo.ge mass paid uju extra72 refund73 pay73 payQ
 exact wide up

end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
