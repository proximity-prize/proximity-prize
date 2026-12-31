import ProximityPrize.SubmissionBinaryLower.CrossExtra65
import ProximityPrize.SubmissionBinaryLower.P8Pay74x0
import ProximityPrize.SubmissionBinaryLower.P8Small74
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.ExtraLong74
import ProximityPrize.SubmissionBinaryLower.TOneMove73
import ProximityPrize.SubmissionBinaryLower.F3PayNo73
import ProximityPrize.SubmissionBinaryLower.F3PayYes73
import ProximityPrize.SubmissionBinaryLower.TLocalF2Nosingle73
import ProximityPrize.SubmissionBinaryLower.PureAt72
import ProximityPrize.SubmissionBinaryLower.MarkAt71
import ProximityPrize.SubmissionBinaryLower.TU3lo70
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.TLongWide69
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
import ProximityPrize.SubmissionBinaryLower.TZHLast70
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TZ5Log67
import ProximityPrize.SubmissionBinaryLower.TU3hi70
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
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
private abbrev s2B (i:ℕ) (x:Lean.RArray ugQ.Formula) (y:Lean.RArray ugQ.Formula) : Lean.RArray ugQ.Formula := (.branch i x y)
private abbrev p2aP := ugQ.Proof.step 37
private abbrev p2aQ := ugQ.Proof.step 29
private abbrev p2aR := ugQ.Proof.step 26
private abbrev p2aS := ugQ.Proof.step 27
private abbrev p2aT := ugQ.Proof.step 34
private abbrev p2aU := ugQ.Proof.step 21
private abbrev p2aV := ugQ.Proof.step 33
private abbrev p2aW := ugQ.Proof.step 38
private abbrev p2aX := ugQ.Proof.step 32
private abbrev p2aY := ugQ.Proof.step 30
private abbrev p2aZ := ugQ.Proof.step 39
private abbrev p2a0 := ugQ.Proof.step 43
private abbrev p2a1 := ugQ.Proof.step 42
private abbrev p2a2 := ugQ.Proof.step 46
private abbrev p2a3 := ugQ.Proof.step 25
private abbrev p2a4 := ugQ.Proof.step 45
private abbrev p2a5 := ugQ.Proof.step 49
private abbrev p2a6 := ugQ.Proof.step 31
private abbrev p2a7 := ugQ.Proof.step 24
private abbrev p2a8 := ugQ.Proof.step 40
private abbrev p2a9 := ugQ.Proof.step 35
private abbrev p2ba := ugQ.Proof.step 19
private abbrev p2bb := ugQ.Proof.step 20
private abbrev p2bc := ugQ.Proof.step 22
private abbrev p2bd := ugQ.Proof.step 47
private abbrev p2be := ugQ.Proof.step 44
private abbrev p2bf := ugQ.Proof.step 36
private abbrev p2bg := ugQ.Proof.step 41
private abbrev p2bh := ugQ.Proof.step 52
private abbrev p2bi := ugQ.Proof.step 18
private abbrev p2bj := ugQ.Proof.step 50
private abbrev p2bk := ugQ.Proof.step 48
private abbrev p2bl := ugQ.Proof.step 54
private abbrev p2bm := ugQ.Proof.sum 24 15
private abbrev p2bn := ugQ.Proof.sum 22 15
private abbrev p2bo := ugQ.Proof.sum 19 18
private abbrev p2bp := ugQ.Proof.sum 22 14
private abbrev p2bq := ugQ.Proof.sum 21 14
private abbrev p2br := ugQ.Proof.sum 17 17
private abbrev p2bs := ugQ.Proof.sum 22 13
private abbrev p2bt := ugQ.Proof.c 1340304
private abbrev p2bu := ugQ.Proof.c 1340303
private abbrev p2bv := ugQ.Proof.c 1205135
private abbrev p2bw := ugQ.Proof.c 1205136
private abbrev p2bx := ugQ.Proof.c 1209231
private abbrev p2by := ugQ.Proof.c 1209230
private abbrev p2bz := ugQ.Proof.c 1205134
private abbrev p2bA := ugQ.Proof.c 1074062
private abbrev p2bB := ugQ.Proof.c 132484
private abbrev p2bC := ugQ.Proof.sum 12 2
private abbrev p2bD := ugQ.Proof.c 398467
private abbrev p2bE := ugQ.Proof.c 132483
private abbrev p2bF := ugQ.Proof.c 132482
private def p2aO : ugQ.Proof := (p2bF 0x5b)
private def p2aN : ugQ.Proof := (p2bF 0x11b)
private def p2aM : ugQ.Proof := (.c 394628 0xea7c010c)
private def p2aL : ugQ.Proof := (.c 132485 0x3a08b006)
private def p2aK : ugQ.Proof := (.c 394628 0xe279010b)
private def p2aJ : ugQ.Proof := (.sum 13 3 0x4149040812)
private def p2aI : ugQ.Proof := (.sum 15 4 0x80d8816040e0818)
private def p2aH : ugQ.Proof := (.sum 16 4 0x80504056081a0816)
private def p2aG : ugQ.Proof := (.c 398473 0x2f01024094140093)
private def p2aF : ugQ.Proof := (.sum 13 5 0x106241920b101c80c)
private def p2aE : ugQ.Proof := (.c 398729 0x5e8082900940a10123)
private def p2aD : ugQ.Proof := (.c 398729 0x2a2de0414804a20123)
private def p2aC : ugQ.Proof := (.c 394634 0xe2af0109210240410083)
private def p2aB : ugQ.Proof := (.c 668810 0x2f48e20c0a269110c18083)
private def p2aA : ugQ.Proof := (.step 55 (.sum 16 4 0x806e4068081a0816) (.sum 19 16 _h00))
private def p2az : ugQ.Proof := (.c 1344398 0x1658a11b3e0085ac478e250f490cab219614606fe11e8)
private def p2ay : ugQ.Proof := (p2bp (_x2 _h0t 298 0xef 55 0x1d20006e4000000003bc000b7))
private def p2ax : ugQ.Proof := (.c 1614736 0x61b9d0cfe56691e607640c004157548d13950e539d42914c34e6aaaf71)
private def p2aw : ugQ.Proof := (p2bs (_x0 _h0u 12 0x59000000000630041c80f0c500c398068f180e1ca0083b))
private def p2av : ugQ.Proof := (p2bp (_x2 _h0t 298 0x75 11 0x6c40700000011c060c803c0fc020ae01c1d8001cd))
private def p2au : ugQ.Proof := (p2bg p2aJ (.step 51 (.sum 21 18 _hT) (p2bh (.sum 20 17 _hU) (p2br _hV))))
private def p2at : ugQ.Proof := (p2ba (p2bp (_x0 _h0r 13 0x1c80000000017c00c04c063b900400000006018000001f00007b)) (p2bC 0x830826))
private def p2as : ugQ.Proof := (p2aQ (.sum 13 4 0x81d2099014808) p2av)
private def p2ar : ugQ.Proof := (p2ba (.c 1073805 0x6a7be0022e465e3ad2616803ee8026dbb4257c) (.c 1344397 0x35c7bf80304608f1401d61b743a253b1b7a9b21ad8))
private def p2aq : ugQ.Proof := (p2a8 p2aH (p2bo (_x0 _hH 115 0x480508800c0000000000306a170044c010f4050d8024307cb00082805)))
private def p2ap : ugQ.Proof := (p2a1 (.sum 17 18 _hR) (.sum 21 19 (_x2 _hO 169 0x6c0a93800e950050d40601e030180780083d0ea0600c0081880e02801 1 0x380002180617c01)))
private def p2ao : ugQ.Proof := (.step 16 (.c 1610638 0x25189fa8980145a228c571312b192c89642d0845b3db256e9) (.c 1475214 0x85313f448022d0488e410682916a584b07680360e93ed))
private def p2an : ugQ.Proof := (p2a0 (.c 1209232 0x18b8b3c04f66000b104535a51ea100b4be8593660c5ec60b48) (.c 1209487 0x35f9660002944228d6858b08f4840168be8758999f181690))
private def p2am : ugQ.Proof := (p2a0 (p2bt 0x34567ee2f013d980028a364887a4e6d697d0316d982cfd8c1548) (.c 1340047 0x287809d9800a29b2887ab3c026b57d250e6696947b63139c))
private def p2al : ugQ.Proof := (p2a1 (p2a4 (.sum 15 12 _h07) (.sum 18 18 _h08)) (p2a0 (.sum 21 18 _h09) (p2a8 p2aH (.sum 18 16 _h0a))))
private def p2ak : ugQ.Proof := (p2aZ (.c 132227 0x792e) (p2a8 (.c 1336206 0x8c61d1a4b668cb400188d2f82f2a5f9b4523c172b4fb) (p2bA 0x2d074564b7db400189563b453e96e404d386e8)))
private def p2aj : ugQ.Proof := (p2bg (p2aS (p2bF 0x5db) (p2bw 0x141bb7f5a001c42f15a443b38ed02ddf00a0a5c9d50d78)) (p2aS (p2bF 0x5db) (p2bv 0x44fad000e2178ad15061c768912b822e416e9d511b8)))
private def p2ai : ugQ.Proof := (p2a2 (p2a8 p2aH (p2bj (.sum 20 17 (_x2 _hY 172 0x53014000060d8023b0784b01e1b80211 12 0x370000000071)) (p2bl (.sum 17 9 _h04) (p2br _h05)))) (.sum 19 17 _h06))
private def p2ah : ugQ.Proof := (p2bc (.c 1049230 0xd4db3bc001a4232441e9282d00fb1cda00f40229) (p2bc (p2aQ (p2bB 0x990004) p2az) (p2bc (p2bF 0x56) (.c 1073805 0x6a7be006308b1e530b401f63804db6a048a918))))
private def p2ag : ugQ.Proof := (p2aT (.c 394628 0xe171010c) (p2a9 (.c 1344399 0x2cc2cfba10ab20216b35c11e42c24329547cc5185bf8c10) (p2bf (.c 1074063 0x608ed35079a0063378154744e179af0701989749) (p2bc (p2bA 0x1563b4d4c018c56a5e198dd1387c46dbb18798) (.c 1340302 0x4603bf0d7b06247cda1f6300fb8bb153b1b7b9b21318)))))
private def p2af : ugQ.Proof := (p2bc (p2bs (_x0 _h0u 24 0x1de078fc00206e0186300c3b6010ab83a4f40c00001611605)) (p2bc (p2aQ (.sum 13 4 0x81d20b1014808) p2ay) (p2bc (p2bC 0x83082c) (p2bs (_x2 _h0u 122 0x3540000000023a000ff 1 0x7a80001800822001)))))
private def p2ae : ugQ.Proof := (p2aX (.c 263299 0x3338d) p2ag)
private def p2ad : ugQ.Proof := (p2aQ (.sum 13 4 0x81d20c1014808) (.step 15 (p2bb (p2bp (_x2 _h0t 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) p2av) (p2bb (p2bp (_x2 _h0t 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) p2av)))
private def p2ac : ugQ.Proof := (p2bc (p2bp (_x0 _h0r 1 0x1d800000000376000000002dd004000000060180000012a00865001)) (p2bc (p2aQ (.sum 13 4 0x81d20b1014808) (.step 15 (p2bb (p2bp (_x2 _h0t 298 0x59 12 0x39003800000116000570000b2000fb8000ec00039)) (p2bC 0x830828)) (p2bb (p2bp (_x2 _h0t 298 0xbd 12 0x3900386c00015e0005700017a000098000ec00039)) (p2bC 0x830828)))) (p2bc (p2bC 0x83082c) (.step 15 p2aw (p2bb (p2bs (_x0 _h0u 1 0x7e0000000003540715a0007b0000ae0005380006e00822001)) (p2bC 0x82c828))))))
private def p2ab : ugQ.Proof := (p2aX (p2aV (.c 1344398 0x6de3fc75c5ec40c63d500ddc0fc94e8460d669b21668) (p2a6 (p2bf (.c 263305 0x22061648083c02) (p2bc (p2bA 0xb2bfc751784018c75ad16dd03c9d46dbd08d68) (.c 1344398 0x463ff1d717b10318f1d634037703f253b1b7b9b21ad8))) (.c 1180559 0x5f88f0508b282e101135d0f32c817a8625914b1231df9))) p2ag)
private def p2aa : ugQ.Proof := (p2ba (p2bc (p2bp (_x0 (_x0 (_x0 _h0r 166 0xae00000000195) 68 0xad0061080f) 13 0x2f)) (p2bc (.step 15 (p2bs (_x0 _h0u 1 0x1de03c7e00106000c318063d30084201e0fa0180000019e00857801)) (p2bs (_x0 _h0u 1 0x8203c7e001000000ab40015a0007b00002c000538001ec00863001))) (p2bc (p2bp (_x0 (_x0 (_x0 _h0r 278 0x41) 166 0xae00000000013) 13 0x6002453802000000ed)) (.step 15 (.sum 23 13 (_x2 _h0s 221 0x29 14 0x720000000000f60000a400000000069)) (p2bs (_x0 _h0u 1 0x7e0000000003540015a0007b0000ae0005380006e00822001)))))) (.step 15 (p2bb (p2bs (_x0 _h0u 1 0x1de03c7e001000000c54070600084201e0fa0180000019e00857801)) p2as) (p2bb (p2bs (_x0 _h0u 1 0x8203c7e001000000ab40715a0007b00002c000538001ec00863001)) p2as)))
private abbrev s2F (i:ℕ) (a:ℤ) (b:ℤ) : Lean.RArray ugQ.Formula := (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var i)) (.num a))) (.le (.num 0) (.add (.var i) (.num b)))))
private abbrev s2G (i:ℕ) : Lean.RArray ugQ.Formula := (.leaf (.alt (.le (.num 0) (.mulL (-1) (.var i))) (.le (.num 0) (.add (.var i) (.num (-1))))))
private abbrev s2I (i:ℕ) : Lean.RArray ugQ.Formula := (.leaf (.alt (.le (.num 0) (.add (.mulL (-1) (.var i)) (.num (-1)))) (.le (.num 0) (.var i))))
private abbrev s2R (i:ℕ) : Lean.RArray ugQ.Formula := (.leaf (.le (.num 0) (.var i)))
private abbrev s2P (i:ℕ) (j:ℕ) : Lean.RArray ugQ.Formula := (.leaf (.le (.num 0) (.add (.var i) (.mulL (-1) (.var j)))))
private abbrev s2U (e:Int.Internal.Linear.Expr) (d:Int.Internal.Linear.Expr) : Lean.RArray ugQ.Formula := (.leaf (.alt (.le (.num 0) e) (.le (.num 0) d)))
private abbrev s2H (e:Int.Internal.Linear.Expr) : Lean.RArray ugQ.Formula := (.leaf (.le (.num 0) e))
private abbrev s2L (s:ugQ.Formula) : Lean.RArray ugQ.Formula := (.leaf s)
private abbrev s2D (e:Int.Internal.Linear.Expr) (t:ugQ.Formula) : ugQ.Formula := (.alt (.le (.num 0) e) t)
private abbrev s2Q (e:Int.Internal.Linear.Expr) : ugQ.Formula := (.le (.num 0) e)
private abbrev s2J (e:Int.Internal.Linear.Expr) (i:ℕ) : Int.Internal.Linear.Expr := (.add e (.mulL (-1) (.var i)))
private abbrev s2Y (e:Int.Internal.Linear.Expr) (a:ℤ) (i:ℕ) : Int.Internal.Linear.Expr := (.add e (.mulL a (.var i)))
private abbrev s2X (e:Int.Internal.Linear.Expr) (i:ℕ) : Int.Internal.Linear.Expr := (.add e (.var i))
private abbrev s2Z (e:Int.Internal.Linear.Expr) (a:ℤ) : Int.Internal.Linear.Expr := (.add e (.num a))
private abbrev s2K (i:ℕ) : Int.Internal.Linear.Expr := (.mulL (-1) (.var i))
private abbrev s2M (a:ℤ) (i:ℕ) : Int.Internal.Linear.Expr := (.mulL a (.var i))
private abbrev s2V (i:ℕ) : Int.Internal.Linear.Expr := (.var i)
namespace FP2x9x79W0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 15 (s2B 7 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 2))) (s2B 5 (s2B 4 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2H (s2Z (s2K 5) 1))) (s2B 6 (s2H (s2Y (s2X (s2K 4) 5) 2 11)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 11))))) (s2B 11 (s2B 9 (s2B 8 (s2R 4) (s2H (s2X (s2V 0) 3))) (s2B 10 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 13 (s2B 12 (s2H (s2Z (s2Y (s2K 7) 8 12) 4)) (s2H (s2Z (s2V 9) 1))) (s2B 14 (s2H (s2Z (s2Y (s2K 8) 2 13) 1)) (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6)))))) (s2B 22 (s2B 18 (s2B 16 (s2U (s2Y (s2X (s2M 2 0) 4) (-2) 6) (s2X (s2J (s2J (s2X (s2V 0) 4) 5) 6) 7)) (s2B 17 (s2R 7) (s2H (s2K 7)))) (s2B 20 (s2B 19 (s2H (s2J (s2X (s2V 0) 4) 6)) (s2U (s2K 2) (s2Z (s2V 4) (-2)))) (s2B 21 (s2U (s2K 2) (s2K 6)) (s2U (s2X (s2X (s2J (s2V 3) 4) 6) 9) (s2X (s2J (s2X (s2K 3) 4) 6) 9))))) (s2B 26 (s2B 24 (s2B 23 (s2L (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2K 6) (s2Q (s2Z (s2V 6) (-2))))))) (s2H (s2X (s2V 0) 10))) (s2B 25 (s2L (s2D (s2Z (s2K 3) (-1)) (s2D (s2Z (s2V 3) (-1)) (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2Z (s2V 6) (-1)) (s2D (s2Z (s2K 6) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 10) (-2))))))))))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-550) 0) 239 1) 335 2) (-169) 3) (-70) 4) 110 5) 100 6) 46 7) (-31) 9) (-36) 10) (-240) 12) (-54) 13) (-1))))) (s2B 28 (s2B 27 (s2I 12) (s2I 11)) (s2B 29 (s2I 13) (s2G 11))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aR (p2bD 0xf910b) (p2aS (p2bB 0xcc1004) (.step 28 (.c 132227 0x784a) (p2aU (p2ba (.step 15 (p2a7 (.c 1049230 0xd4c93bc002202347801e5a01f8203164421bc1ad) (p2a7 (.c 1340046 0x6b046c77e01089c8e5e9a76db2414047189299dd88fc) (p2a7 (p2bA 0xd436e3be0009c231787a1b45e544a6dca984a8) (p2a7 (.c 1074061 0x351ef800116231787a1b45e544c6daa984a8) (p2a7 (p2bc (.c 1180558 0x358db8ef80084a82384d01e93a92d944544a6dca99) (p2bc (.c 1074061 0x351ef800630458787a1b45e544c6daa984a8) (p2bc (p2bF 0x56) (.c 1049485 0x1a9ef00048c4581e65a592a246d080014549)))) (p2a7 (.c 1204878 0x1a864c77c0020a465e34eb6804689a64a42774444) (p2a7 (.c 1073806 0x1a88b9df00095232f1e8da5e005d1322d9d54d) (.c 1073806 0x1a88b9df0011a78f46d2f002e89916ceaa6374)))))))) (.step 14 (p2a7 (.c 1049230 0xd4c93bc002202347801e5a01f8203164421bc1ad) (p2a7 (.c 1049485 0x1a9ef0001341191e3ac648b251d810b40388) (p2a7 (.c 1475214 0x436caf8080b05999a279aa4ba8962f801ebe094403ee06730) (p2a7 (.c 1074061 0xd47be00098231787a16b9f55132f2a984a8) (p2a7 (.c 1074061 0xd47be00098231787a192964d44c20aa6230) (p2a7 (.c 1204878 0x1a864c77c0020a465e34eb6804689a64a42774444) (p2a7 (.c 1073806 0x1a84d9df00095232f1e8b5df401744d312154d) (.c 1479566 0x868caf80202cc9343c214853f8026993426282c26f11b50)))))))) (p2bA 0xd4290ef8006317857a61a562084ec944b28418))) (p2bb (.step 15 (.c 1074061 0x351ef800631783a0459b45e544c6daa984a8) (.c 1074061 0xd47be0018c5e0e82616b9f55132f2a984a8)) (.c 1073805 0x6a7be00632f0f4325b401f44804db6746a661c))) (.step 14 (p2a7 (.c 1204879 0x6a1171df00091918046b178ac12388b6708084c2e5) (p2a7 p2ar (p2a7 (.c 1475471 0x1af8dbf1dfe01c11bc11f9f73f923a33a053b1902dbf26cc2928) (p2a7 (p2aQ (p2bB 0x912004) p2az) (p2a7 p2ah (p2a7 (.c 1344399 0x3504d0ef000075208c4791619c73c7326146053a7b82618) (p2a7 (.c 1344398 0x2841658b3e00811e86b11e38943d2432ac86585181bf9) (.c 1475471 0x1af84df1dfe01c08fd7b9fc91d19d029d8c8126f28dea6cc3b28)))))))) (p2a7 (.c 1336206 0xd40db83be0005ae23178ed211b0d2a1b68928a3e1b1) (p2a7 p2ar (p2a7 (.c 1479566 0x35e1b7e3bfc01c3f811f17b9dbc8748a7611a2dbf26cc2cd8) (p2a7 (p2aQ (p2bB 0x912004) p2az) (p2a7 p2ah (p2a7 (p2ba (p2bz 0xd41b70ef800219118bc34e9b48c7ce01b71dd1128) (.c 1340045 0x35277c0010c88c9e24555ab1804fb429d4ee930c)) (p2a7 (.c 1344398 0x2841278b3e00811e86b15c38921e4432a4c6d45181bf9) (.c 1344398 0x2841278b3e0081ac970e2487910ca931b514606fe18a8)))))))))))))
  h (by decide +kernel)
end FP2x9x79W0
namespace FP2x9x79W1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 21 (s2B 10 (s2B 5 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 2) (s2B 4 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 13))))) (s2B 7 (s2B 6 (s2H (s2Y (s2J (s2V 4) 5) (-2) 13)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6))) (s2B 8 (s2R 8) (s2B 9 (s2R 9) (s2H (s2Y (s2V 7) (-4) 15)))))) (s2B 15 (s2B 12 (s2B 11 (s2H (s2Y (s2K 7) 4 15)) (s2H (s2Z (s2Y (s2K 7) 8 14) 4))) (s2B 13 (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)) (s2B 14 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2H (s2Z (s2V 11) 1))))) (s2B 18 (s2B 16 (s2H (s2Y (s2X (s2V 10) 11) (-2) 16)) (s2B 17 (s2H (s2Z (s2Y (s2K 10) 2 16) 1)) (s2H (s2Z (s2Y (s2K 8) 2 17) 1)))) (s2B 19 (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6)) (s2B 20 (s2L (s2D (s2J (s2X (s2V 0) 4) 6) (s2D (s2Y (s2Y (s2J (s2X (s2M 2 0) 4) 5) (-2) 6) 2 7) (s2Q (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 10 0) 8 4) (-4) 5) (-10) 6) 8 7) 4))))) (s2H (s2Z (s2V 7) (-4)))))))) (s2B 32 (s2B 26 (s2B 23 (s2B 22 (s2H (s2K 9)) (s2H (s2X (s2K 2) 5))) (s2B 24 (s2P 4 7) (s2B 25 (s2U (s2Y (s2X (s2V 4) 6) (-2) 7) (s2Y (s2X (s2V 0) 4) (-2) 7)) (s2U (s2J (s2X (s2V 0) 4) 6) (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8))))) (s2B 29 (s2B 27 (s2U (s2J (s2X (s2V 0) 4) 6) (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2B 28 (s2H (s2J (s2Y (s2V 0) 2 4) 6)) (s2U (s2K 2) (s2Z (s2K 8) 1)))) (s2B 30 (s2H (s2X (s2V 0) 12)) (s2B 31 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-3))))))))))))) (s2B 37 (s2B 34 (s2B 33 (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 12) (-2)))))))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-550) 0) 239 1) 335 2) (-169) 3) (-70) 4) 110 5) 100 6) 46 7) (-31) 11) (-36) 12) (-240) 14) (-54) 17) (-1)))) (s2B 35 (s2I 17) (s2B 36 (s2F 3 2 (-3)) (s2F 13 1 (-2))))) (s2B 40 (s2B 38 (s2G 17) (s2B 39 (s2F 15 1 (-2)) (s2F 6 5 (-6)))) (s2B 41 (s2F 16 1 (-2)) (s2B 42 (s2F 3 3 (-4)) (s2G 0)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aY (p2bF 0x254) (p2aY (p2bE 0x6094) (p2aY (p2a7 (p2aT (p2bE 0x30247) (p2a3 (.c 1344397 0x35c00c9b788f3aa06c39957b2774546c2c2698fc0) (p2a9 (.c 1074061 0x1e0d40026d88d516b55789d463b4088a84a8) (p2aX (p2bF 0x5e) (p2aX (.c 1069966 0x58401013310477a16082a9d168bc5d448ca59) (p2aX (p2bz 0x992003430488cf513dc25b1a2789d4b51810b68) (p2aX (p2bz 0x82c2db823dbc2aaa2656a5e9768a8b142690d38) (.c 1069966 0x58400473319a16082a9d168bc5d448ca58a48)))))))) (p2by 0x24db88e278a69fb26a4f49d9b505458509a4660)) (p2aY (p2bf (.c 132485 0x2c08f003) (p2aP (p2bE 0x26311) (p2aW (p2a3 (p2bx 0xfe1ac1b3404e399e00aef49d81f35446c1dc0142690b48) (p2a9 (.c 1074063 0x1f86a1170f080718077789d03cd8e1166704088a84a8) (.step 28 (p2aZ (p2bv 0xc71f86a08b85448071853a037bc4e81e84599c5dd1128) (p2a8 (.c 1479570 0x3078d7045fac4880cd1e66b007e6b0c189ec30627708b8e0c69c5b714d91ad0) (p2bg (.c 1069970 0x3dc1ec9fc1ac64d00c8e01ff97c5e0e83ce0a192501790d70c0) (.c 1201040 0x58a2f2c1a0188e0555a007fa2f17408b6488304b054b0808)))) (p2bF 0x5c)))) (p2ba (p2by 0x99c6b30271d7619e47a4ec6612a29b70142690b48) (p2ba (.c 1340302 0x1eb835ec1991fa7c59e4f65dc7d12a34cc40b09a61698) (.c 1598350 0x247e10ded332cfd47fb7909ae895e491e9a66a06e3b0c1187118)))))) (p2aY (p2bf (.c 132485 0x2c08f003) (p2aW (p2a3 (.c 1204880 0xff5b3814b4847803de007f55eaec3eb50a886ca6e8289a5) (.c 1204880 0x2ef6ab814d3847803de007f55eaec1772c151155700289a5)) (p2a3 (p2bv 0x2678092d208f6f09b3752f4bb1264ea0a8a6dc0a1349) (p2bv 0x26780934e08f6f0aab752f4bb1264ac0a8a6dc0a1349)))) (p2a6 (p2bF 0x294) (p2a6 (p2bE 0x7094) (p2a6 (p2a3 (p2bz 0x8b6e08f8f09b28995a97a5d9ea0a8b142690fc8) (p2bz 0x8b6e08f8f0aaa8995a97a5d9ac0a8b1426911b8)) (p2a6 (p2a7 (p2bf (.c 132485 0x2c08f003) (p2aR (p2bv 0x266811d408f7709eda97a5da2a209928e8142690ec8) (p2aW (p2a3 (p2bw 0x1fe5b3408ea047c7801fea5e9760f9aa20d926e8142690fc8) (p2bw 0x5de6ab408ac047c7801fea5e97605db5442aa7001426911b8)) (p2ba (.c 1344399 0x267c031d808f36c6aa16b27b27719925469b780b09a618c8) (p2ba (p2bu 0x1ebc063ac08fe3e2cf0eb2f65dc7d12a34cc40b09a61f98) (.c 1598351 0x247f13121b82cfe47fb78486e89ae895e491e9a66a06e3b0c1189e18)))))) (p2bz 0x8ea047a7889b67bad4bd2ed1514db8142690ae8)) (p2a6 (p2bz 0x117e411e9e326d5a5a97a5d9ea0a8a6dc0a1349) (p2a7 (p2bf (.c 132485 0x2c08f003) (p2a3 (p2bv 0x26681123edc07b6a5e9767a82a209928e8142690ec8) (p2bv 0x13340891f5e12eeea5e9766b02a209928e81426911b8))) (p2bz 0x891ede226d9eeb52f4bb3d41514db8142690ae8))))))))))))
  h (by decide +kernel)
end FP2x9x79W1
namespace FP2x9x79W2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 21 (s2B 10 (s2B 5 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2B 4 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1))))) (s2B 7 (s2B 6 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 12))) (s2B 8 (s2H (s2Y (s2J (s2V 4) 5) (-2) 12)) (s2B 9 (s2R 4) (s2H (s2X (s2V 0) 3)))))) (s2B 15 (s2B 12 (s2B 11 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8)) (s2B 13 (s2H (s2Y (s2V 7) (-4) 14)) (s2B 14 (s2H (s2Y (s2K 7) 4 14)) (s2H (s2Z (s2Y (s2K 7) 8 13) 4))))) (s2B 18 (s2B 16 (s2H (s2Z (s2Y (s2K 8) 2 15) 1)) (s2B 17 (s2H (s2Z (s2V 7) (-4))) (s2H (s2X (s2K 2) 5)))) (s2B 19 (s2H (s2J (s2X (s2K 3) 4) 6)) (s2B 20 (s2H (s2X (s2J (s2V 3) 4) 6)) (s2H (s2X (s2J (s2X (s2V 0) 4) 7) 10))))))) (s2B 31 (s2B 26 (s2B 23 (s2B 22 (s2U (s2X (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8) 9) (s2Y (s2Y (s2X (s2V 0) 4) (-2) 7) 2 9)) (s2U (s2K 2) (s2Z (s2V 4) (-2)))) (s2B 24 (s2U (s2K 2) (s2Z (s2K 8) 1)) (s2B 25 (s2H (s2X (s2V 0) 11)) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-2)))))))))))) (s2B 28 (s2B 27 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-550) 0) 239 1) 335 2) (-169) 3) (-70) 4) 110 5) 100 6) 46 7) (-31) 10) (-36) 11) (-240) 13) (-54) 15) (-1))) (s2L (s2D (s2Z (s2V 7) (-5)) (s2D (s2Z (s2K 7) 3) (s2Q (s2Z (s2V 10) (-2))))))) (s2B 29 (s2L (s2D (s2Z (s2V 7) (-5)) (s2D (s2Z (s2K 7) 3) (s2D (s2Z (s2K 9) 3) (s2Q (s2Z (s2V 10) (-6))))))) (s2B 30 (s2I 12) (s2I 15))))) (s2B 36 (s2B 33 (s2B 32 (s2G 0) (s2F 14 1 (-2))) (s2B 34 (s2G 5) (s2B 35 (s2G 13) (s2F 14 2 (-3))))) (s2B 39 (s2B 37 (s2G 3) (s2B 38 (s2G 2) (s2G 12))) (s2B 40 (s2F 3 1 (-2)) (s2B 41 (s2G 15) (s2I 3)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aU (p2aQ (p2bB 0xd01005) (p2aY (.c 132227 0x786b) (.step 28 p2ae (.step 28 (p2bF 0x2d0) (.step 28 (p2aS (p2aX (.c 263299 0x3434d) p2ag) (p2aS (p2bF 0x290) (p2a3 (p2bF 0x210) (p2a3 (.c 1336207 0x3516fe1e0002ae88c9bfa4d276f9749bf83bb06d832a337b) (p2a3 (.c 1344143 0x10db6426802089659ab2554515b2aac83f700dac96ae8b34) (p2a3 (.c 1344399 0x2c82680101398b32b22aa1456218254dfbc8965649aba1668) (p2a3 (.c 1344143 0x10db6426802059a59ab2554515b2aac83f7009c4b564b575) (.c 1344399 0x10d9b209a0040b33b22aa1456654ac81fbc8965649aba21a8)))))))) p2ab))))) (p2aQ (p2bB 0xd01005) (p2aY (.c 132227 0x786b) (.step 28 p2ae (.step 28 (p2bF 0x2d0) (.step 28 (p2a6 (p2bf (.c 263049 0x14d382269b02) (p2aP (p2aV (.c 1074061 0x2d42ad36d6a600c66f0cc270ba7e0047b18798) (p2aW (.c 132231 0x585626405) (p2aS (p2a3 (p2bF 0x210) (p2a3 (p2bB 0x907447) (p2a3 (p2bF 0x1d9) (p2a3 (p2aX (.c 263299 0x3434d) (p2bt 0x363b2ae410500d65542e09e2a01644d8943314998c2dfc6b0)) (p2a3 (p2bF 0x159) (.c 1180558 0x5095586c001035b2a82e10f32cb864a49231df86b8)))))) (p2aS (p2bF 0x290) (p2a3 (p2bF 0x210) (p2a3 (p2bB 0x907447) (p2a3 (p2bF 0x1d9) (p2a3 (p2aZ (p2a8 (p2bE 0x2e24f) (p2aX (.c 1180559 0x509b2d5fc2e001135d0f32c817a8625914b1231df88f0) (.c 1479567 0xa1035b5f7bd6817000426b26b08110b237d19825245ac39b1))) (.c 1069967 0x26a6da023bc3c000d011d1c8f6b41d325c6dbc88be8)) (p2a3 (p2bF 0x159) (p2bx 0x26b00fd432bc2e0020d665c8f1d9386526a55d31877f1728)))))))))) (p2aW (.c 132231 0x585626405) (p2aS (p2a3 (p2bF 0x210) (p2a3 (.c 132485 0x28210d5) (p2a3 (p2bE 0xb1d1) (p2a3 (.step 23 (p2bF 0x357) (p2bF 0x57)) (p2a3 (p2bF 0x159) (.c 1180558 0x5095586c001035b2a82e10f32cb864a49231df86b8)))))) (p2aS (p2bF 0x290) (p2a3 (p2bF 0x210) (p2a3 (.c 132229 0x1059d27) (p2a3 (p2bE 0xb1d1) (p2a3 (.step 23 (p2bF 0x357) (p2bF 0x57)) (p2a3 (p2bF 0x159) (p2bx 0x4d62332865785c0041accb91e3b270ca4d4abaf7f1728))))))))))) (p2aV (p2by 0x2933ac1432ab9043acaa85c13c2d89b270ce8c3bf9) (p2bg (.c 1336206 0x37f00fc43ad4163a006337808aa385d33ba8b1a3a6356b) (p2aS (p2aX (.c 263299 0x3434d) (p2bu 0x3638d6050c957208759550b8278ec89b128662933185bf9)) (p2aS (p2bF 0x290) (p2aX (p2aW (.c 1336206 0x21942df4a31a91c000c66788c76e803fb409b853a8ee9) (.c 1180559 0xb2d5f88f050a2e001135d0f32c817a8625914b1231df9)) (p2bu 0x3638d6050c957208759550b8278ec89b128662933185bf9))))))) p2ab))))))
  h (by decide +kernel)
end FP2x9x79W2
namespace FP2x9x79W3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 29 (s2B 14 (s2B 7 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 5 (s2B 4 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1))) (s2B 6 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 13))))) (s2B 10 (s2B 8 (s2H (s2Y (s2J (s2V 4) 5) (-2) 13)) (s2B 9 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 12 (s2B 11 (s2R 9) (s2H (s2Y (s2V 7) (-4) 15))) (s2B 13 (s2H (s2Y (s2K 7) 4 15)) (s2H (s2Z (s2Y (s2K 7) 8 14) 4)))))) (s2B 21 (s2B 17 (s2B 15 (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)) (s2B 16 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2H (s2Z (s2V 11) 1)))) (s2B 19 (s2B 18 (s2H (s2Y (s2X (s2V 10) 11) (-2) 16)) (s2H (s2Z (s2Y (s2K 10) 2 16) 1))) (s2B 20 (s2H (s2Z (s2Y (s2K 8) 2 17) 1)) (s2H (s2Z (s2V 7) (-4)))))) (s2B 25 (s2B 23 (s2B 22 (s2H (s2K 9)) (s2H (s2X (s2K 2) 5))) (s2B 24 (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)))) (s2B 27 (s2B 26 (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2))) (s2B 28 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2U (s2K 2) (s2Z (s2K 8) 1))))))) (s2B 44 (s2B 36 (s2B 32 (s2B 30 (s2H (s2X (s2V 0) 12)) (s2B 31 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2K 8) (s2Q (s2Z (s2V 12) (-2))))))))))) (s2B 34 (s2B 33 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-3))))))))) (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 12) (-2))))))))) (s2B 35 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-550) 0) 239 1) 335 2) (-169) 3) (-70) 4) 110 5) 100 6) 46 7) (-31) 11) (-36) 12) (-240) 14) (-54) 17) (-1))) (s2F 13 2 (-3))))) (s2B 40 (s2B 38 (s2B 37 (s2G 0) (s2I 17)) (s2B 39 (s2F 13 1 (-2)) (s2F 15 1 (-2)))) (s2B 42 (s2B 41 (s2F 3 2 (-3)) (s2G 1)) (s2B 43 (s2G 14) (s2F 15 2 (-3)))))) (s2B 51 (s2B 47 (s2B 45 (s2F 13 4 (-5)) (s2B 46 (s2F 16 7 (-8)) (s2F 15 3 (-4)))) (s2B 49 (s2B 48 (s2F 14 1 (-2)) (s2F 6 5 (-6))) (s2B 50 (s2F 16 1 (-2)) (s2F 3 3 (-4))))) (s2B 55 (s2B 53 (s2B 52 (s2G 5) (s2G 13)) (s2B 54 (s2F 3 1 (-2)) (s2F 3 4 (-5)))) (s2B 57 (s2B 56 (s2F 13 3 (-4)) (s2F 15 4 (-5))) (s2B 58 (s2F 13 6 (-7)) (s2F 3 12 (-13))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aY (p2bF 0x254) (p2aY (.c 398471 0x15010aa10093) (p2aY (p2a9 (p2bf (p2aP (p2bE 0x31249) (p2aW (.c 398473 0x2c4554042a825273) (p2aZ (p2a8 (.c 1074063 0x2e17b8d4803bc2351d9e274c706b8f4d8260a3a0) (p2aV (p2bF 0x9e) (p2aV (.c 132738 0x121) (p2aV (.c 1344400 0x2a035f854ec00120912823463153a86887887435d2a57b81128) (p2aV (p2bz 0x103ad2d608f4917e4986a5e9768a8c146690748) (p2bt 0xa183c56315481811f579602402f65dc0c1b53a158d9b223d8)))))) (.c 394378 0x3900a89008b2209133)))) (p2aW (.c 398473 0x2dd5010aa0944093) (p2aZ (p2bw 0xbbc5565a7209e0047c79352f4bb02ed2c0a885558a3349) (.c 394378 0x39d448045910484043)))) (p2aZ (p2bw 0xbbdd56013c008f8f26a5e97605da581510aab146690d38) (p2bf (p2a1 p2aK (p2a0 (.c 1336208 0x99e1dfe556013c0047c79352f4c99a580a882aac514d20d38) (p2be (p2aP (p2bE 0x31249) (p2a4 (.c 664463 0x18262fd293a44932c210024ac02) (.c 1074066 0x3d05ded48039c88cd1647178de2781d31c1126e2dc9a98428))) (p2a2 (p2bw 0x5de6ab013c13c008f8f26a5e97605da581510aab146690d38) (p2bd (.c 394884 0xe0380020b) (p2bz 0x27e033826db823df02c9ea5e94e64f85463a666909a8)))))) (p2a0 (p2bw 0xbbf34e2ab009e0047c79352f4bb02ed2c0a885558a3349) (p2bv 0x9fc9a904db7047be0593d4bd2ec53127c2a31d33349))))) (p2aY (p2a9 (p2bf (p2a8 (.c 1344399 0x134bca0890003a502358a24160688788753b85102c866cb) (p2aV (p2aW (.c 668808 0x8c6160c0a0ab510c5) (p2aZ (.step 28 (p2bk (p2bv 0x1ae01faa24f7601c411853b073689e2757d1bcddd1128) (p2a5 (.c 132489 0x201c4c02103005) (p2bj (.c 1201043 0x8b03d809f1787fd8022623cd178743e2f07408b66783fd94250d0428) (.c 1606544 0x1a64057a078181b044b3068a94818648629a2950281cc01d234aa83f18)))) (p2bF 0x5c)) (.c 668809 0x2f2808d20c0a2e9110c5))) (p2aV (.c 132738 0x121) (p2aV (p2bF 0x9e) (p2aV (p2aW (.c 668808 0x8c60a180a0ab510c5) (p2a5 (.c 263307 0x18131242442103415) (p2aZ (p2bj (.c 1069970 0x8b83d80af732210011591e9c7c3a1f1783a9150b9301dc9639) (.step 28 (.c 1606544 0x1a64057a078181b044b3068a94818648629a2950281cc01d234aa83f18) (p2bF 0x11c))) (.c 668809 0x2f2808c6180a2e9110c5)))) (p2aW (.c 668808 0x8c6160c0a0ab510c5) (p2aZ (p2bt 0xa183c56360c08fa54b013597b2ee060da9d0ac4de39b223d8) (.c 668809 0x2f2808d20c0a2e9110c5)))))))) (p2aW (.c 668809 0x8de0c0a0ab510c08083) (p2aZ (p2bw 0xbbc5565a7209ac047c79352f4bb02edaa21553808a3349) (.c 668810 0x2f38d20c0a2e9110c08083)))) (p2aZ (p2bw 0xbbdd560135808f8f26a5e97605db5442aa701146690d38) (p2a1 p2aK (p2a0 (.c 1336208 0x99e1dfe55601358047c79352f4c99b2a20aa9c04514d20d38) (p2be (p2bf (.c 668809 0x230bda160c0a2e9110c5) (p2bv 0x13f8e92099d608f4917e7a97a5d8a64a8a5ac8a3349)) (p2a2 (p2bw 0x5de6ab013c135808f8f26a5e97605db5442aa701146690d38) (p2bd (.c 394884 0xe0380020b) (p2bz 0x4fc06704ceb047a48bf3d4bd29d1514b59146690748)))))))) (p2aY (p2bh (.c 398729 0x5e8082940940a00123) (p2bg (p2aZ (.c 1336208 0x2ab015d3495df013822047c79352f4bb01769602a20aa9c0453) (p2bv 0x26924fc04f9f047be0593d4bd2ec53127c2a29b72e9b)) (p2aW (.step 53 (.c 398475 0x2b0ae0aa00100050d3) (.step 51 (.c 398473 0x172f010aa0944093) (p2aP (p2bE 0x31249) (p2a5 (.c 263307 0x36be091084002415) (p2aZ (p2a6 (p2bF 0x294) (p2a6 (p2bB 0x8135c7) (p2a6 (.c 132738 0x99f) (p2a6 (.c 668809 0x8da100a0ab510c08083) (p2a6 (.c 1475475 0x2240e7c3c89e804f8af26a400504098608d208878c7887807408ae73914eaee1) (p2bw 0x556033dde6d20488f11bd791e2f4bb02edaa21553808a3349)))))) (.c 394378 0x385c022c8824080043)))))) (p2aZ (p2bw 0xbbc556c1369c11f1e4d4bd2ec0bb4b02a21553808a3349) (p2a1 p2aK (p2a9 (p2bl (p2bx 0x155017ddf577c0088d6299a23c9747002a6b68400cccc41) (p2bv 0x54405f77f6360034bc4667a958da279b126344d25392ee9)) (p2a0 (.c 1336208 0x99e1dfe55601334e047c79352f4c99a580a882aa701145349) (.step 55 (.c 394634 0xabf1010b210240400083) (p2a2 (.c 1205392 0xaae2efb046d3811e8f13517a2ec05d92c05441551c02286691) (p2bd (.c 394884 0xe0380020b) (.step 56 (.c 1205391 0x4fe3bfc0469a811e7c0591ea2f473889f05449b7174c6691) (.step 57 (.step 58 (p2bx 0x554fbe05780446b14cd11e23a3ec7002a6b68400cccc41) (p2bv 0xa8899c0b700d4d1199ae473689e274e224cc41e4c12ee9)) (p2bv 0x3b016e09a9208f7709e7a97a5d99161510e8af65833349))))))))))))) (p2aW (p2aX (p2bF 0x2d4) (p2aX (.c 398471 0x15810aa10093) (p2aX (.c 1479567 0x551b008b84923a46c5f85d901a90f48767320540aa8a8eb3341) (p2aX (p2bf (.c 668808 0x8c60e140a0ab510c5) (p2bh (.c 398729 0x5e8082940940a00123) (p2aZ (p2bw 0x556033ddea37208ac247d79352f4bb02edaa21553808a3349) (.c 394378 0x385c022c8824080043)))) (p2aX (p2bh (.c 398729 0x5e8082940940a00123) (.step 53 (p2by 0x2aa04b80346d14bd81a23c474f002a6b681c0bacc41) (p2aZ (.c 1201040 0x58183019e2f80167c88f749a2f17408b6488304b00554a59) (.c 394378 0x385c022c8824080043)))) (p2bh (.c 398729 0x5e8082940940a00123) (p2a8 (p2bf (.c 262795 0x1560199202b0101c2) (.c 1074319 0x3deee1af4400c681c6d09e13a3880d70f43785823051)) (p2aP (p2bE 0x31249) (p2aS (p2aZ (p2bk (p2bv 0x1eecd700fd515a90031a53ac76789d31c7d1bcddd1368) (.c 1750159 0x20f1da60295f0df6021a200811664d14026c9134212a0a5656fa066a39541)) (.c 394378 0x385c022c8824080043)) (p2bf (.c 668808 0x8c622000a0ab510c5) (.c 1610639 0x3f5cf37c143c460c82c75e92103001f64c85ae656767378b9dbb339))))))))))) (p2aZ (p2bw 0xbbc556c1323ebc9a97a5d81769605442aa7011466911b8) (p2aX (p2bF 0x2d4) (p2aX (.c 398471 0x15810aa10093) (p2aX (p2a1 p2aK (p2bz 0x27e01f822db923e702c9ea5e94e64f85463a66690e28)) (p2aX (p2a1 p2aK (p2a0 (p2bv 0x9f8efc03f044eb247b48bf3d4bd39cd514b59146690bc8) (.step 55 (.c 394634 0xabf1010b210240400083) (p2a2 (.c 1205392 0xaae2efb042b048f5789a8bd17602ecd5105547008a19a42370) (p2bv 0x9f017c113ac91ed22fcf52f4bb14c9514b59146690bc8))))) (p2aX (p2a1 p2aK (p2bz 0x27e01f822e2923e702c9ea5e94e64f854536e5d33349)) (p2a1 p2aK (p2a0 (p2bv 0x9f8efc03f0448fa917e7a97a7391d61514b59146690bc8) (.step 55 (.c 394634 0xabf1010b210240400083) (p2a2 (.c 1205392 0xaae2efb04247bbc4d45e8bb01764b015105547008a19a42370) (p2bd (.c 394884 0xe0380020b) (p2bz 0x4fc0670448fa917e7a97a5399d61514b59146690bc8))))))))))))))))))
  h (by decide +kernel)
end FP2x9x79W3

private theorem split2Lo79 (x:ℤ) : 0≤(-1)*x+(-1) ∨ 0≤x := by omega
private theorem split2Hi79 (x:ℤ) : 0≤(-1)*x ∨ 0≤x+(-1) := by omega
private theorem split2Int79 (x u v:ℤ) (h:u+v= -1) : 0≤(-1)*x+u ∨ 0≤x+v := by omega

theorem payF279W (ft:Frame 2 0 i b v k r e w g a z u n D)
 (flat:g=4 → z=0 → u=0 → 2≤D ∧ (4≤n → 6≤D))
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 → a=1):
 0 ≤ (550)*i+(-239)*b+(-335)*v+(169)*k+(70)*r+(-110)*e+(-100)*w+(-46)*g+(31)*D+(30)*(g-g%8)+(36)*y+(27)*(a-a%2) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 have mZ0 : 0 ≤ i := by clear * - ii;omega
 have mZ1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
 have mZ2 : 0 ≤ v := by clear * - vn;omega
 have mZ3 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
 have mZ4 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
 have mZ5 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
 have mZ6 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
 have mZ7 : 0 ≤ r := by clear * - rn;omega
 have mZ8 : 0 ≤ i + k := by clear * - ki;omega
 have mZ9 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
 have mZ10 : 0 ≤ a := by clear * - an;omega
 have mZ11 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
 have mZ12 : 0 ≤ D + (1) := by clear * - lo;omega
 have mZ13 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
 have mZ14 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
 have mZ23 : 0 ≤ i + y := by clear * - mi0;omega
 have mZ27 := split2Lo79 ((r-e)/2)
 have mZ28 := split2Lo79 (a/2)
 have mZ29 := split2Hi79 ((r-e)/2)
 have mZ30 : 0 ≤ z := by clear * - zn;omega
 have mZ31 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
 have mZ32 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
 have mZ33 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
 have mZ34 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
 have mZ35 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
 have mZ36 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
 have mZ46 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - vm ii iv;omega
 have mZ47 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
 have mZ48 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
 have mZ49 : (0 ≤ e + (-1) ∨ (0 ≤ i + (-1) ∨ (0 ≤ (-1)*a + (1) ∨ (0 ≤ a + (-3) ∨ 0 ≤ y + (-2))))) := by clear * - mi3 en ii;omega
 have mZ51 := split2Int79 k (2) (-3) rfl
 have mZ52 := split2Int79 ((r-e)/2) (1) (-2) rfl
 have mZ53 := split2Hi79 (a/2)
 have mZ54 := split2Int79 (g/4) (1) (-2) rfl
 have mZ55 := split2Int79 w (5) (-6) rfl
 have mZ56 := split2Int79 (u/2) (1) (-2) rfl
 have mZ57 := split2Int79 k (3) (-4) rfl
 have mZ58 := split2Hi79 i
 have mZ59 : 0 ≤ b := by clear * - bn;omega
 have mZ67 := split2Hi79 e
 have mZ68 := split2Hi79 (g/8)
 have mZ69 := split2Int79 (g/4) (2) (-3) rfl
 have mZ72 := split2Int79 k (1) (-2) rfl
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f30 : (0 ≤ (2)*i + r + (-2)*w ∨ 0 ≤ i + r + (-1)*e + (-1)*w + g) := by clear * - sp;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f36 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f38 : (0 ≤ k + (-1)*r + w + D ∨ 0 ≤ (-1)*k + r + (-1)*w + D) := by clear * - zl;omega
  have f39 : (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ (-1)*w ∨ 0 ≤ w + (-2)))) := by clear * - mz;omega
  have f49 : (0 ≤ (-1)*k + (-1) ∨ (0 ≤ k + (-1) ∨ (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ w + (-1) ∨ (0 ≤ (-1)*w + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))))) := by clear * - mi4 g0 ii;omega
  have f50 : 0 ≤ (-550)*i + (239)*b + (335)*v + (-169)*k + (-70)*r + (110)*e + (100)*w + (46)*g + (-31)*D + (-36)*y + (-240)*(g/8) + (-54)*(a/2) + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f51 := split2Lo79 (g/8)
  exact FP2x9x79W0.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf D))) (.branch 12 (.branch 11 (.leaf y) (.leaf ((r-e)/2))) (.branch 13 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨⟨mZ3,mZ4⟩,⟨mZ5,mZ6⟩⟩⟩,⟨⟨⟨mZ7,mZ8⟩,⟨mZ9,mZ10⟩⟩,⟨⟨mZ11,mZ12⟩,⟨mZ13,mZ14⟩⟩⟩⟩,⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨⟨f33,f35⟩,⟨f36,f38⟩⟩⟩,⟨⟨⟨f39,mZ23⟩,⟨f49,f50⟩⟩,⟨⟨f51,mZ27⟩,⟨mZ28,mZ29⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ38 : 0 ≤ g + (-4) := by clear * - ge;omega
  have mZ39 : 0 ≤ (-1)*z := by clear * - zz;omega
  have mZ40 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have mZ50 : 0 ≤ (-550)*i + (239)*b + (335)*v + (-169)*k + (-70)*r + (110)*e + (100)*w + (46)*g + (-31)*D + (-36)*y + (-240)*(g/8) + (-54)*(a/2) + (-1) := by clear * - bad;omega
  rcases mode9 with far|near|high
  ·have f29 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
   have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   have f38 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
   have f39 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
   have f40 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
   exact FP2x9x79W1.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,mZ9⟩,⟨mZ10,⟨mZ30,mZ31⟩⟩⟩⟩,⟨⟨⟨mZ32,mZ11⟩,⟨mZ33,⟨mZ34,mZ12⟩⟩⟩,⟨⟨mZ35,⟨mZ36,mZ13⟩⟩,⟨mZ14,⟨f29,mZ38⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ39,mZ40⟩,⟨f35,⟨f36,f38⟩⟩⟩,⟨⟨f39,⟨f40,mZ46⟩⟩,⟨mZ23,⟨mZ47,mZ48⟩⟩⟩⟩,⟨⟨⟨mZ49,mZ50⟩,⟨mZ28,⟨mZ51,mZ52⟩⟩⟩,⟨⟨mZ53,⟨mZ54,mZ55⟩⟩,⟨mZ56,⟨mZ57,mZ58⟩⟩⟩⟩⟩⟩
  ·have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f37 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
   have f41 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
   have f51 : (0 ≤ g + (-5) ∨ (0 ≤ (-1)*g + (3) ∨ 0 ≤ D + (-2))) := by clear * - near flat zz;omega
   have f52 : (0 ≤ g + (-5) ∨ (0 ≤ (-1)*g + (3) ∨ (0 ≤ (-1)*n + (3) ∨ 0 ≤ D + (-6)))) := by clear * - near flat zz;omega
   have f61 := split2Hi79 k
   have f62 := split2Hi79 v
   have f66 := split2Lo79 k
   exact FP2x9x79W2.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf n)) (.branch 11 (.leaf D) (.leaf y))) (.branch 14 (.branch 13 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 15 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ59,⟨mZ2,mZ3⟩⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,⟨mZ7,mZ8⟩⟩⟩⟩,⟨⟨⟨mZ9,mZ10⟩,⟨mZ31,⟨mZ32,mZ11⟩⟩⟩,⟨⟨mZ13,⟨mZ38,mZ40⟩⟩,⟨f35,⟨f36,f37⟩⟩⟩⟩⟩,⟨⟨⟨⟨f41,f42⟩,⟨mZ46,⟨mZ23,mZ47⟩⟩⟩,⟨⟨mZ50,f51⟩,⟨f52,⟨mZ27,mZ28⟩⟩⟩⟩,⟨⟨⟨mZ58,mZ54⟩,⟨mZ67,⟨mZ68,mZ69⟩⟩⟩,⟨⟨f61,⟨f62,mZ29⟩⟩,⟨mZ72,⟨mZ53,f66⟩⟩⟩⟩⟩⟩
  ·have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
   have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
   have f45 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ (-1)*a ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 eu;omega
   have f49 := split2Int79 ((r-e)/2) (2) (-3) rfl
   have f55 := split2Hi79 b
   have f58 := split2Int79 ((r-e)/2) (4) (-5) rfl
   have f59 := split2Int79 (u/2) (7) (-8) rfl
   have f60 := split2Int79 (g/4) (3) (-4) rfl
   have f61 := split2Int79 (g/8) (1) (-2) rfl
   have f68 := split2Int79 k (4) (-5) rfl
   have f69 := split2Int79 ((r-e)/2) (3) (-4) rfl
   have f70 := split2Int79 (g/4) (4) (-5) rfl
   have f71 := split2Int79 ((r-e)/2) (6) (-7) rfl
   have f72 := split2Int79 k (12) (-13) rfl
   exact FP2x9x79W3.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf D) (.leaf y))) (.branch 15 (.branch 14 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 16 (.leaf (g/4)) (.branch 17 (.leaf (u/2)) (.leaf (a/2))))))) ⟨⟨⟨⟨⟨mZ0,⟨mZ1,mZ59⟩⟩,⟨⟨mZ2,mZ3⟩,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,⟨mZ9,mZ10⟩⟩,⟨⟨mZ30,mZ31⟩,⟨mZ32,mZ11⟩⟩⟩⟩,⟨⟨⟨mZ33,⟨mZ34,mZ12⟩⟩,⟨⟨mZ35,mZ36⟩,⟨mZ13,mZ38⟩⟩⟩,⟨⟨⟨mZ39,mZ40⟩,⟨f35,f36⟩⟩,⟨⟨f37,f38⟩,⟨f39,f40⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ23,⟨mZ47,f45⟩⟩,⟨⟨mZ48,mZ49⟩,⟨mZ50,f49⟩⟩⟩,⟨⟨⟨mZ58,mZ28⟩,⟨mZ52,mZ54⟩⟩,⟨⟨mZ51,f55⟩,⟨mZ68,mZ69⟩⟩⟩⟩,⟨⟨⟨f58,⟨f59,f60⟩⟩,⟨⟨f61,mZ55⟩,⟨mZ56,mZ57⟩⟩⟩,⟨⟨⟨mZ67,mZ29⟩,⟨mZ72,f68⟩⟩,⟨⟨f69,f70⟩,⟨f71,f72⟩⟩⟩⟩⟩⟩

namespace FP2x9x79N0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 12 (s2B 6 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2H (s2Z (s2J (s2K 0) 2) 1)))) (s2B 4 (s2H (s2Z (s2K 5) 1)) (s2B 5 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 10))))) (s2B 9 (s2B 7 (s2R 4) (s2B 8 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 10 (s2H (s2Z (s2Y (s2K 7) 8 11) 4)) (s2B 11 (s2H (s2Z (s2Y (s2K 8) 2 12) 1)) (s2U (s2Y (s2X (s2M 2 0) 4) (-2) 6) (s2X (s2J (s2J (s2X (s2V 0) 4) 5) 6) 7)))))) (s2B 18 (s2B 15 (s2B 13 (s2R 7) (s2B 14 (s2H (s2K 7)) (s2H (s2J (s2X (s2V 0) 4) 6)))) (s2B 16 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2B 17 (s2U (s2K 2) (s2K 6)) (s2U (s2K 2) (s2Z (s2V 8) (-1)))))) (s2B 21 (s2B 19 (s2H (s2X (s2V 0) 9)) (s2B 20 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-600) 0) 322 1) 304 2) (-145) 3) (-79) 4) 27 5) 105 6) 48 7) (-24) 9) (-576) 11) (-48) 12) (-1))) (s2I 11))) (s2B 22 (s2I 10) (s2B 23 (s2G 3) (s2I 12))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 16 (.step 11 (p2bb (p2bD 0xf7089) (p2aU (.c 132228 0xf0403) (p2bc (.step 23 (.c 132227 0x7028) (.c 1336205 0x2f0183508fe0005cdc0bd44b8581a33d60488)) (.c 1471118 0x2433488ff0085e52febe7405e57a68401507094c)))) (p2bb (p2bD 0xf7089) (p2bc (.step 23 (.c 132227 0x7028) (.c 1340300 0x1780618fe000173021284d1cb06287ac480)) (.c 1331853 0x5cb1fc00b931e86704aba173719005d2783d4)))) (.step 15 (p2bb (p2bD 0xf7089) (p2aU (.c 132228 0xf0403) (p2bc (.step 23 (.c 132227 0x7028) (.c 1336205 0x2f0183508fe0005cdc0bd44b8581a33d60488)) (.c 1335950 0x484d447f000b9d025f3317a5cae9a003d41864c)))) (.step 17 (p2bb (p2bD 0xf7089) (.c 1475213 0x8ff0041781b080274afa2f25e24000f3527ca6c8)) (p2bb (p2bD 0xf7089) (.c 1475213 0x8ff0041782f080274afa2f5200079a81b07ca7a8)))))
  h (by decide +kernel)
end FP2x9x79N0
namespace FP2x9x79N1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 13 (s2B 6 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2H (s2Z (s2J (s2K 0) 2) 1)))) (s2B 4 (s2H (s2Z (s2K 5) 1)) (s2B 5 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 10))))) (s2B 9 (s2B 7 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2B 8 (s2R 8) (s2H (s2Y (s2V 7) (-4) 12)))) (s2B 11 (s2B 10 (s2H (s2Y (s2K 7) 4 12)) (s2H (s2Z (s2Y (s2K 7) 8 11) 4))) (s2B 12 (s2H (s2Z (s2Y (s2K 8) 2 13) 1)) (s2L (s2D (s2J (s2X (s2V 0) 4) 6) (s2D (s2Y (s2Y (s2J (s2X (s2M 2 0) 4) 5) (-2) 6) 2 7) (s2Q (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 10 0) 8 4) (-4) 5) (-10) 6) 8 7) 4))))))))) (s2B 20 (s2B 16 (s2B 14 (s2H (s2Z (s2V 7) (-4))) (s2B 15 (s2H (s2X (s2K 2) 5)) (s2P 4 7))) (s2B 18 (s2B 17 (s2U (s2Y (s2X (s2V 4) 6) (-2) 7) (s2Y (s2X (s2V 0) 4) (-2) 7)) (s2U (s2J (s2X (s2V 0) 4) 6) (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8))) (s2B 19 (s2H (s2J (s2Y (s2V 0) 2 4) 6)) (s2U (s2K 2) (s2Z (s2K 8) 1))))) (s2B 23 (s2B 21 (s2H (s2X (s2V 0) 9)) (s2B 22 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 9) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 9) (-3))))))))))) (s2B 25 (s2B 24 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-600) 0) 322 1) 304 2) (-145) 3) (-79) 4) 27 5) 105 6) 48 7) (-24) 9) (-576) 11) (-48) 13) (-1))) (s2L (s2D (s2Z (s2V 7) (-5)) (s2D (s2Z (s2K 7) 3) (s2Q (s2Z (s2V 5) (-1))))))) (s2B 26 (s2F 10 1 (-2)) (s2F 12 1 (-2)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 17 (.step 16 (p2aU (.c 132226 0xed) (p2aU (.c 132227 0x142d) (p2aU (p2a7 (.c 1340045 0x11980c9472fa37a5c2dd5f08febe121804fe586a4) (p2a7 (.c 132226 0x14d) (p2bF 0x95))) (p2aU (p2a3 (.c 132229 0x190a003) (.c 1340302 0x28f20c6f85f2232050b70ea37c11fb4860a3bf961268)) (p2aU (.c 1204877 0x12b497a2052e5465bc23f5e121b50d8f95) (p2bc (.c 132226 0x10d) (p2bc (.c 132227 0x182d) (p2bc (.c 1340301 0x6051c5f337a2e0b704666f823f57c121cf961348) (p2bc (.c 1340301 0x617c2f99bd1705b823337c11fb4868a39f961348) (p2bc (.c 1204877 0x8724bc00f2052e5465bc23f5e121b50d8f95) (.c 1340045 0x18be0099bd2e16e119b7c23faf84871477e589a4))))))))))) (.c 1204877 0x157a2042e674dbc23f5e121b50d8f942bc)) (p2aU (.c 132226 0xed) (p2aU (.c 132227 0x142d) (p2aU (p2a7 (p2aR (.c 263299 0x31389) (.c 1204878 0x3df81579405e557007de11f4f7521b50d8f94724)) (p2a7 (.c 132226 0x14d) (p2bF 0x95))) (p2aU (p2a3 (.c 132229 0x190a003) (p2a7 (p2aR (.c 263299 0x31389) (.c 1204878 0x3df81579405e557007de11f4f7521b50d8f94724)) (p2a7 (.c 132226 0x14d) (p2ba (p2aR (.step 12 (p2bz 0xb9898011bc2f06d6f02045e08fb484172fe50988) (.step 12 (p2bu 0x81e31584be0195f06e37d0805f047e081a48618abf961918) (.c 1741711 0x267e1e0f05ab809977c22e3df408077c0b3f0267a2d4c1e0ee6fb07d98))) (.c 1204878 0x3df815786c202f2ab803ef08fa7ba90da9f94644)) (p2bF 0x53))))) (p2aU (.c 1204877 0x12e4979405e5574f76f08f803d21b50d8f95) (p2a3 (.c 132229 0x190a003) (p2a7 (p2bz 0xa38a4011bc900bc4b30d95e08fb484146fe50f88) (p2a7 (.c 132226 0x14d) (p2bz 0x1ef1480237920178de0d95e08fb4841eefe50f88))))))))))
  h (by decide +kernel)
end FP2x9x79N1
namespace FP2x9x79N2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 17 (s2B 8 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2R 2))) (s2B 6 (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2H (s2Z (s2K 5) 1))) (s2B 7 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 10))))) (s2B 12 (s2B 10 (s2B 9 (s2R 4) (s2H (s2X (s2V 0) 3))) (s2B 11 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 14 (s2B 13 (s2H (s2Y (s2V 7) (-4) 12)) (s2H (s2Y (s2K 7) 4 12))) (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 11) 4)) (s2B 16 (s2H (s2Z (s2Y (s2K 8) 2 13) 1)) (s2H (s2Z (s2V 7) (-4)))))))) (s2B 25 (s2B 21 (s2B 19 (s2B 18 (s2H (s2J (s2X (s2K 3) 4) 6)) (s2H (s2X (s2J (s2V 3) 4) 6))) (s2B 20 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2H (s2X (s2V 0) 9)))) (s2B 23 (s2B 22 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 9) (-2))))))))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-600) 0) 322 1) 304 2) (-145) 3) (-79) 4) 27 5) 105 6) 48 7) (-24) 9) (-576) 11) (-48) 13) (-1)))) (s2B 24 (s2L (s2D (s2Z (s2V 7) (-5)) (s2D (s2Z (s2K 7) 3) (s2Q (s2Z (s2V 5) (-1)))))) (s2I 10)))) (s2B 29 (s2B 27 (s2B 26 (s2F 12 1 (-2)) (s2G 11)) (s2B 28 (s2F 12 2 (-3)) (s2I 13))) (s2B 31 (s2B 30 (s2G 3) (s2G 0)) (s2B 32 (s2I 3) (s2B 33 (s2G 10) (s2G 13)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2a7 (p2bB 0xbc1005) (.step 23 (p2a3 (.c 263299 0x3124d) (p2aR (.c 394372 0xe0e808c) (p2aS (.c 1331855 0xbf91fd0d680dd70dc85f6e04b95161a005cf5827c) (.step 28 (.c 132227 0x706b) (.c 1069710 0x2f8bf8d680dd7123db94b95161a005fd627c))))) (.step 23 (p2bF 0x190) (.step 28 (.c 132227 0x706b) (p2aQ (p2aY (.c 263305 0x20910107083c02) (p2a6 (.c 1467277 0x2cbabcd27c10c8005711b12b8847b283449e8c2c55db) (p2aX (.c 1335949 0x660f9916dbc01700ae8688b911e01f646812fca0d) (.c 1049485 0x64a8205f1240011722a45ca3b7e4c8f2ce11)))) (p2ba (p2aX (.c 1205133 0x664f98bd4015c25f26885c48f00fd90d0e830fd8) (p2aV (p2aU (p2bF 0x110) (p2aU (.c 132228 0xc05a7) (p2aU (p2bF 0x55) (p2aU (p2bE 0x2b14f) (p2aU (.c 1201036 0x55c0bf400c98b831e49d17123de5347279) (.c 1069965 0x18eaa05f960005cf817147b4ba31df587d8)))))) (.c 1069965 0xbe18eaab6000dcb817147b4ba31df58658))) (p2aX (.c 132228 0xe3005) (p2aV (p2aU (p2bF 0x110) (p2aU (.c 132228 0xc05a7) (p2aU (p2bF 0x55) (p2aU (p2bE 0x2b14f) (p2aU (.c 1201036 0x55c0bf401918b913a2e247bca6818f5279) (.c 1069965 0x18eaa05f960005cf817147b4ba31df587d8)))))) (.c 1069965 0xbe18eaab6000dcb817147b4ba31df58658)))))))))
  h (by decide +kernel)
end FP2x9x79N2
namespace FP2x9x79N3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 19 (s2B 9 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2R 2))) (s2B 6 (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2H (s2Z (s2K 5) 1))) (s2B 7 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2B 8 (s2H (s2Y (s2J (s2V 4) 5) (-2) 10)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)))))) (s2B 14 (s2B 11 (s2B 10 (s2R 8) (s2H (s2Y (s2V 7) (-4) 12))) (s2B 12 (s2H (s2Y (s2K 7) 4 12)) (s2B 13 (s2H (s2Z (s2Y (s2K 7) 8 11) 4)) (s2H (s2Z (s2Y (s2K 8) 2 13) 1))))) (s2B 16 (s2B 15 (s2H (s2Z (s2V 7) (-4))) (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8))) (s2B 17 (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)) (s2B 18 (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2))))))) (s2B 28 (s2B 23 (s2B 21 (s2B 20 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2U (s2K 2) (s2Z (s2K 8) 1))) (s2B 22 (s2H (s2X (s2V 0) 9)) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 9) (-2))))))))))) (s2B 25 (s2B 24 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2K 8) (s2Q (s2Z (s2V 9) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 9) (-3)))))))))) (s2B 26 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-600) 0) 322 1) 304 2) (-145) 3) (-79) 4) 27 5) 105 6) 48 7) (-24) 9) (-576) 11) (-48) 13) (-1))) (s2B 27 (s2L (s2D (s2Z (s2V 7) (-5)) (s2D (s2Z (s2K 7) 3) (s2Q (s2Z (s2V 5) (-1)))))) (s2F 12 1 (-2)))))) (s2B 33 (s2B 30 (s2B 29 (s2G 11) (s2F 10 1 (-2))) (s2B 31 (s2G 10) (s2B 32 (s2F 3 1 (-2)) (s2F 3 2 (-3))))) (s2B 35 (s2B 34 (s2G 0) (s2G 2)) (s2B 36 (s2F 3 3 (-4)) (s2B 37 (s2I 13) (s2F 6 5 (-6))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aR (p2aS (.c 263299 0x3038b) (.step 28 (.c 394372 0xe0f808a) (.c 1745805 0x4afe81136bc8c900f85e716bc2b72e5c0a314289c62a3780))) (p2aR (.c 132226 0x16e) (p2bc (.c 132226 0xee) (p2bc (.c 398215 0x2c0828404b) (p2bc (p2bF 0xd6) (p2bc (p2aQ (.c 668809 0x8da0c0a029d10c08083) (p2bb (p2aS (.c 1606543 0x78394cf82d58093ef08b1101ef2ef02cf8133a2d483c1d9be83ec8) (.c 1745550 0x95fa08af0435e0fb26f2844b5e0a1f6572518c13801f18a9a70)) (p2bF 0x54))) (p2bc (p2aY p2aG (p2a6 (.c 1340301 0xded0065d67016b05c2396602de8d07108864899) (p2aS (.step 23 (.c 132226 0x10e) (.step 23 (p2bB 0x8c23c7) (.step 23 (p2bF 0x97) (.step 23 (p2aQ (.c 668809 0x8d6100a029d10c08083) (.c 1606287 0xf07533e16ac0948f13bd081ef5de0b3e099e2d48783a2d4df5)) (.step 23 (.c 1344399 0x24016fab9e27000054022d8174682170470b93b724be9419) (p2aX (.c 1069967 0x4073697e12e0037073db95c11e2e4a10cd731f09) (.c 1606542 0x365c5ef90518f08c1b3a0be08f28f01af817bd2b0423a78b9))))))) (.c 1475214 0x31fa0a8d748f003f788d98f06bee38ab06cb50964f6ec5)))) (p2a7 (.c 132226 0x12e) (p2a7 (.c 398215 0x2e0828404b) (p2a7 (p2bF 0x58) (p2a7 (p2aQ (p2aV (.c 668808 0x838d2140a029d10c5) (p2aY p2aG (p2aS (p2aX (.c 1069966 0xb705136b67f00058dd5657047b5c85ab439e49) (.c 1606542 0x8c18365c5ef90528f33a0be08f28f01af817bd2b0423a78b9)) (.c 394378 0x28f902108024080043)))) (p2aT (p2aS (.c 1606543 0x8b478394cf82d58092ef3101ef2ef02cf8133a2d483c1d9be84dc8) (.c 1745806 0x1f6c95f90443c116bccde28445af0287ccae2518a09ce31504fe8)) (p2bz 0x87c63d5a0082e37a500b95e08fb48418f7e50e08))) (p2a7 (p2aY p2aG (p2aS (p2aX (.c 1069967 0x4073697e12e000e7375b95c11e2e4a10cd731f09) (.c 1606542 0x365c5ef90508c198f33a0be08f28f01af817bd2b0423a78b9)) (.c 1475214 0x31fa0a11f58f004f788d98f06bee38ab06cb50964f6ec5))) (p2aQ (p2aV (p2aX (.c 262795 0x21901b820130101c2) (p2bf (p2bE 0x360c9) (p2aY p2aG (p2aS (p2aP (p2ba (.c 1209229 0x1a0179a4253b6cc00017497e1718e9396831158) (.c 132231 0x1f2305c05)) (.c 525448 0x434371f806343015)) (.c 394378 0x28f902108024080043))))) (p2aY p2aG (p2aS (.c 1606287 0x568cf07933e16ac091de00b881ef5de0b3e099e2d48783a2d4df5) (.c 394378 0x28f902108024080043)))) (p2ba (p2aS (.c 1606543 0x78394cf82d58090ef48b0101ef2ef02cf8133a2d483c1d9be84dc8) (.c 1741710 0x12bf2110d7ab2407c3e71d78143e44af0397828c5144e31505288)) (.c 1475470 0x12bd66802847a4581080a00194781afb36504af6ec425e8)))))))))))))))
  h (by decide +kernel)
end FP2x9x79N3

theorem payF279N (ft:Frame 2 0 i b v k r e w g a z u n D)
 (ng:g=4→e=1)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 → a=1):
 0 ≤ (600)*i+(-322)*b+(-304)*v+(145)*k+(79)*r+(-27)*e+(-105)*w+(-48)*g+(72)*(g-g%8)+(24)*y+(24)*(a-a%2) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 have mZ0 : 0 ≤ i := by clear * - ii;omega
 have mZ1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
 have mZ2 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
 have mZ3 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
 have mZ4 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
 have mZ5 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
 have mZ6 : 0 ≤ r := by clear * - rn;omega
 have mZ7 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
 have mZ8 : 0 ≤ a := by clear * - an;omega
 have mZ9 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
 have mZ10 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
 have mZ18 : 0 ≤ i + y := by clear * - mi0;omega
 have mZ21 := split2Lo79 ((r-e)/2)
 have mZ22 := split2Hi79 k
 have mZ23 := split2Lo79 (a/2)
 have mZ24 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
 have mZ25 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
 have mZ34 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
 have mZ35 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
 have mZ37 : (0 ≤ g + (-5) ∨ (0 ≤ (-1)*g + (3) ∨ 0 ≤ e + (-1))) := by clear * - ng;omega
 have mZ38 := split2Int79 ((r-e)/2) (1) (-2) rfl
 have mZ39 := split2Int79 (g/4) (1) (-2) rfl
 have mZ40 : 0 ≤ b := by clear * - bn;omega
 have mZ41 : 0 ≤ v := by clear * - vn;omega
 have mZ46 := split2Hi79 (g/8)
 have mZ48 := split2Hi79 i
 have mZ50 := split2Hi79 ((r-e)/2)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f30 : (0 ≤ (2)*i + r + (-2)*w ∨ 0 ≤ i + r + (-1)*e + (-1)*w + g) := by clear * - sp;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f36 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f42 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - vm ii iv;omega
  have f50 : 0 ≤ (-600)*i + (322)*b + (304)*v + (-145)*k + (-79)*r + (27)*e + (105)*w + (48)*g + (-24)*y + (-576)*(g/8) + (-48)*(a/2) + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f51 := split2Lo79 (g/8)
  exact FP2x9x79N0.cert (.branch 6 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 4 (.leaf k) (.branch 5 (.leaf r) (.leaf e)))) (.branch 9 (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))) (.branch 11 (.branch 10 (.leaf y) (.leaf ((r-e)/2))) (.branch 12 (.leaf (g/8)) (.leaf (a/2)))))) ⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨mZ3,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,⟨mZ7,mZ8⟩⟩,⟨mZ9,⟨mZ10,f30⟩⟩⟩⟩,⟨⟨⟨f31,⟨f32,f33⟩⟩,⟨f35,⟨f36,f42⟩⟩⟩,⟨⟨mZ18,⟨f50,f51⟩⟩,⟨mZ21,⟨mZ22,mZ23⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ27 : 0 ≤ g + (-4) := by clear * - ge;omega
  have mZ36 : 0 ≤ (-600)*i + (322)*b + (304)*v + (-145)*k + (-79)*r + (27)*e + (105)*w + (48)*g + (-24)*y + (-576)*(g/8) + (-48)*(a/2) + (-1) := by clear * - bad;omega
  rcases mode9 with far|near|high
  ·have f29 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
   have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
   have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   have f38 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
   have f40 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - vm ii iv;omega
   exact FP2x9x79N1.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf y))) (.branch 12 (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 13 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨mZ3,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ7,⟨mZ8,mZ24⟩⟩,⟨⟨mZ25,mZ9⟩,⟨mZ10,f29⟩⟩⟩⟩,⟨⟨⟨mZ27,⟨f34,f35⟩⟩,⟨⟨f36,f38⟩,⟨f40,f42⟩⟩⟩,⟨⟨mZ18,⟨mZ34,mZ35⟩⟩,⟨⟨mZ36,mZ37⟩,⟨mZ38,mZ39⟩⟩⟩⟩⟩
  ·have f10 : 0 ≤ i + k := by clear * - ki;omega
   have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
   have f56 := split2Int79 (g/4) (2) (-3) rfl
   have f60 := split2Lo79 k
   have f62 := split2Hi79 (a/2)
   exact FP2x9x79N2.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf y))) (.branch 12 (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 13 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ40,mZ41⟩⟩,⟨⟨mZ2,mZ3⟩,⟨mZ4,mZ5⟩⟩⟩,⟨⟨⟨mZ6,f10⟩,⟨mZ7,mZ8⟩⟩,⟨⟨mZ24,mZ25⟩,⟨mZ9,⟨mZ10,mZ27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f35,f36⟩,⟨f42,mZ18⟩⟩,⟨⟨mZ34,mZ36⟩,⟨mZ37,mZ21⟩⟩⟩,⟨⟨⟨mZ39,mZ46⟩,⟨f56,mZ23⟩⟩,⟨⟨mZ22,mZ48⟩,⟨f60,⟨mZ50,f62⟩⟩⟩⟩⟩⟩
  ·have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
   have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
   have f45 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ (-1)*a ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 eu;omega
   have f54 := split2Int79 k (1) (-2) rfl
   have f55 := split2Int79 k (2) (-3) rfl
   have f57 := split2Hi79 v
   have f58 := split2Int79 k (3) (-4) rfl
   have f60 := split2Int79 w (5) (-6) rfl
   exact FP2x9x79N3.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf y))) (.branch 12 (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8))) (.branch 13 (.leaf (g/4)) (.leaf (a/2)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ40,mZ41⟩⟩,⟨⟨mZ2,mZ3⟩,⟨mZ4,⟨mZ5,mZ7⟩⟩⟩⟩,⟨⟨⟨mZ8,mZ24⟩,⟨mZ25,⟨mZ9,mZ10⟩⟩⟩,⟨⟨mZ27,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩,⟨⟨⟨⟨f39,f40⟩,⟨mZ18,mZ34⟩⟩,⟨⟨f45,mZ35⟩,⟨mZ36,⟨mZ37,mZ39⟩⟩⟩⟩,⟨⟨⟨mZ46,mZ38⟩,⟨mZ50,⟨f54,f55⟩⟩⟩,⟨⟨mZ48,f57⟩,⟨f58,⟨mZ23,f60⟩⟩⟩⟩⟩⟩

namespace FP2x9x79C0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 19 (s2B 9 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2R 2))) (s2B 6 (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)) (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 10)))))) (s2B 14 (s2B 11 (s2B 10 (s2R 4) (s2H (s2X (s2V 0) 3))) (s2B 12 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2B 13 (s2R 8) (s2H (s2Z (s2Y (s2K 7) 8 11) 4))))) (s2B 16 (s2B 15 (s2H (s2Z (s2Y (s2K 8) 2 12) 1)) (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6))) (s2B 17 (s2U (s2Y (s2X (s2M 2 0) 4) (-2) 6) (s2X (s2J (s2J (s2X (s2V 0) 4) 5) 6) 7)) (s2B 18 (s2R 7) (s2H (s2K 7))))))) (s2B 28 (s2B 23 (s2B 21 (s2B 20 (s2H (s2J (s2X (s2V 0) 4) 6)) (s2U (s2K 2) (s2Z (s2V 4) (-2)))) (s2B 22 (s2U (s2K 2) (s2K 6)) (s2L (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2K 6) (s2Q (s2Z (s2V 6) (-2))))))))) (s2B 25 (s2B 24 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2H (s2X (s2V 0) 9))) (s2B 26 (s2L (s2D (s2Z (s2K 3) (-1)) (s2D (s2Z (s2V 3) (-1)) (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2Z (s2V 6) (-1)) (s2D (s2Z (s2K 6) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 9) (-2))))))))))) (s2B 27 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-598) 0) 292 1) 320 2) (-114) 3) (-115) 4) 93 5) 103 6) 46 7) (-35) 9) (-368) 11) (-30) 12) (-46) 13) (-1))) (s2H (s2Z (s2V 13) 2)))))) (s2B 33 (s2B 30 (s2B 29 (s2H (s2Z (s2Y (s2X (s2J (s2J (s2V 3) 4) 5) 6) 4 14) 3)) (s2H (s2Y (s2X (s2J (s2X (s2X (s2K 3) 4) 5) 6) 13) (-4) 14))) (s2B 31 (s2I 11) (s2B 32 (s2I 10) (s2G 3)))) (s2B 35 (s2B 34 (s2G 0) (s2I 12)) (s2B 36 (s2I 14) (s2B 37 (s2G 10) (s2G 5)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2bb (p2aY (p2bD 0xfc0cd) (p2a6 (p2bB 0xd41006) (p2aX (.step 15 (p2aV (p2a3 (.c 132227 0x1dca) (p2a3 (p2bF 0x199) (p2a3 (p2aT (p2bE 0x3304c) (p2a9 (.c 263302 0xc400c8345) (.c 1336208 0x5be3b15822b8b7e05ba0408b81176d25896027e915e69e0dd8))) (p2a3 (p2by 0x2d8dbe968000e40895698e11c1992e15b15e4400) (p2a3 (.c 263302 0x816347c02) (p2a3 (.c 132229 0x6bc44c) (p2a3 (p2bF 0x1d9) (p2aT (p2bE 0x3304c) (p2a9 (.c 263302 0xc400c8345) (.c 1201039 0x16e3a3605bc5be2c3600008b85bc4fa2dcdd1a70918)))))))))) (p2bc (p2bv 0x374ae62df56800310ae25b8b42d3384e0e08b9cea9) (p2bc (p2by 0x2005b1b7d2d000288791ad31c2383325c2b62bc9) (p2bc (.c 1180303 0x872b92df0b400222694cfe5aa7101ca020a85c00dc8d) p2ao)))) (p2aV (p2aT (p2bE 0x3304c) (p2a9 (.c 263302 0xc400c8345) (p2bx 0x2de0e87a0bac4562df0b4800a255a514d8948ace9cde1))) (p2bc (p2bv 0x374ae62df56800310ae25b8b42d3384e0e08b9cea9) (p2bc (p2by 0x2005b1b7d2d000288791ad31c2383325c2b62bc9) (p2bc (.c 1204879 0x21d5732dfad00188b62cfedab80713913a17201b91d) p2ao))))) (.step 16 (p2bc (p2bu 0xe385ce2dfab6004628ba19fe6d8e613a274cb9e91e14f8) (p2bc (.c 1340302 0x38e6dfab6004628fe19fe6d8e613a2754b9c91e14f8) (p2bc (p2bv 0x1c617316fab4001887a19fcda2a89c271973a470e28) (.c 1340302 0x12336fd5b002314526976e6d89cb2744e82842e721e9)))) (.c 1196686 0x71b6fc2d80445007cfe484552e5e3cac01f91c53c))))) (.step 16 (.step 23 (p2aY (p2bD 0xfc0cd) (p2bf (p2bB 0xbcc006) (p2bv 0x5bedbead0006202de5a2b09c2707045b9011d506e8))) (p2aY (p2bD 0xfc0cd) (p2bf (p2bB 0xbcc006) (p2aU (p2bv 0x5bedbead000620384b7568ac2717045b9011d506e8) (p2bv 0x5cedbead000620386d0546d338b822e596e9d50f88))))) (.step 23 (p2aP (p2aY (p2bD 0xfc0cd) (p2bz 0x5ceb7d5a000c405ba2245a1699c27070013dd506e8)) (p2aY (p2bD 0xfc0cd) (p2bf (p2bB 0xbcc006) (p2bv 0x2a089db7d5a000c405bc2dcda2709c1c11139d506e8)))) (p2aY (p2bD 0xfc0cd) (p2bf (p2bB 0xbcc006) (p2aU (p2bv 0x2eedbead000620384b70a896e6d138b82b99d506e8) (p2bv 0x5cedbead000620386d0546d338b822e596e9d50f88)))))))
  h (by decide +kernel)
end FP2x9x79C0
namespace FP2x9x79C1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 26 (s2B 13 (s2B 6 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 4 (s2R 2) (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2H (s2Z (s2K 5) 1))))) (s2B 9 (s2B 7 (s2H (s2Y (s2X (s2K 4) 5) 2 12)) (s2B 8 (s2H (s2Y (s2J (s2V 4) 5) (-2) 12)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)))) (s2B 11 (s2B 10 (s2R 8) (s2R 9)) (s2B 12 (s2H (s2Y (s2V 7) (-4) 14)) (s2H (s2Y (s2K 7) 4 14)))))) (s2B 19 (s2B 16 (s2B 14 (s2H (s2Z (s2Y (s2K 7) 8 13) 4)) (s2B 15 (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)) (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)))) (s2B 17 (s2H (s2Y (s2V 8) (-2) 15)) (s2B 18 (s2H (s2Z (s2Y (s2K 8) 2 15) 1)) (s2L (s2D (s2J (s2X (s2V 0) 4) 6) (s2D (s2Y (s2Y (s2J (s2X (s2M 2 0) 4) 5) (-2) 6) 2 7) (s2Q (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 10 0) 8 4) (-4) 5) (-10) 6) 8 7) 4)))))))) (s2B 22 (s2B 20 (s2H (s2Z (s2V 7) (-4))) (s2B 21 (s2H (s2K 9)) (s2H (s2X (s2K 2) 5)))) (s2B 24 (s2B 23 (s2P 4 7) (s2U (s2Y (s2X (s2V 4) 6) (-2) 7) (s2Y (s2X (s2V 0) 4) (-2) 7))) (s2B 25 (s2U (s2J (s2X (s2V 0) 4) 6) (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)) (s2U (s2J (s2X (s2V 0) 4) 6) (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8))))))) (s2B 39 (s2B 32 (s2B 29 (s2B 27 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2B 28 (s2U (s2K 2) (s2Z (s2K 8) 1)) (s2H (s2X (s2V 0) 11)))) (s2B 30 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-2))))))))) (s2B 31 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2K 8) (s2Q (s2Z (s2V 11) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-3)))))))))))) (s2B 35 (s2B 33 (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 11) (-2)))))))) (s2B 34 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-598) 0) 292 1) 320 2) (-114) 3) (-115) 4) 93 5) 103 6) 46 7) (-35) 11) (-368) 13) (-30) 15) (-46) 16) (-1))) (s2H (s2Z (s2V 16) 2)))) (s2B 37 (s2B 36 (s2H (s2Y (s2X (s2J (s2V 5) 10) 16) (-4) 17)) (s2H (s2Z (s2Y (s2X (s2K 5) 10) 4 17) 3))) (s2B 38 (s2I 15) (s2F 3 2 (-3)))))) (s2B 45 (s2B 42 (s2B 40 (s2G 0) (s2B 41 (s2F 12 2 (-3)) (s2F 14 1 (-2)))) (s2B 43 (s2F 6 5 (-6)) (s2B 44 (s2G 15) (s2F 3 3 (-4))))) (s2B 48 (s2B 46 (s2F 12 1 (-2)) (s2B 47 (s2F 17 (-2) 1) (s2F 3 4 (-5)))) (s2B 50 (s2B 49 (s2F 15 1 (-2)) (s2F 6 7 (-8))) (s2B 51 (s2G 5) (s2G 2)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 23 (p2aQ (p2bF 0x253) (p2aQ (p2bE 0x6093) (p2aQ (p2aP (p2bE 0x331c9) (p2a3 (.c 1209229 0x3b2b6004ee311494131056f289db69c5bab0988) (p2aW (.c 1049485 0x2d81d45a001ae022ae49ca96c668b66f0200) (p2a7 (.c 1205133 0x1c61d2b4003ce44466c81467f25ada017e470a18) (p2aX (p2bF 0x9d) (p2aX (p2bi (.c 1205133 0x1c61d2b400053d6722252c27f25819b2d00bf239) (p2bi (.c 1340302 0xd5b2260103c95b9468358290c57f58c1619138fdb2b9) (.c 1610638 0xe5802413ae9af62ba695141b83979fb807812a7cb4239e92d9))) (p2aX (p2bz 0x1c6ed0000af59c888ccd2d989fc96271da017e4710e8) (p2aX (p2aZ (p2bi (p2by 0x2d8010c457188a510d6f28985041d3b69c5bab0988) (p2bi (.c 1344398 0x2240083909898682b7344e4b42800b0e252a9ac08940) (p2a8 (.c 803976 0x8e1269168e4b6005a36) (p2bg (.c 1614736 0x223e20df5cb0024ea10574c952e5c81e0254dcb088ce39041bd92d84eb8) (.c 1610639 0x7dfee58024daf62ba695141b8397a0f0254f963f72239e92d84eb8))))) (p2bi (p2by 0x13196c008622b8c452886b7944c2820e9db4e2dd59) (p2bi (.c 1344398 0x6a22dce240080b0b278685e50a0e9c80b0e25139b1c9) (.c 1610638 0x4ebce58024daf62ba695141b83979fb807812a7cb4239e92d9)))) (p2a1 (p2bz 0x15ece3768001116730e140c4fe4c7271da017e471318) (p2a0 (.c 1049486 0x18e11003f2d0000895c4723ca16db932d871ba85f8) (p2be (.c 1049485 0x16c0e808e5a0001125cce49ca96c668b66f0318) (p2bi (.c 1049740 0x1d04472d0000222b875b27242d4386ea04c0) (p2bi (.c 1344397 0x5b82c8047890020682c9fb94283a7248944e6c722118) (.c 1475470 0x3ec027db8018459477c3b127f0d9e8600ecedd195a14c3018)))))))))))))) (p2aQ (p2a4 (.c 132485 0x3608c005) (p2aX (p2aW (.c 1049486 0x1cb96d9680002a8381100ae1ccb6330726b66f0200) (p2a7 (p2aS (p2bz 0x17638dda0019c1104fe8cdc71daa58942e470a78) p2aO) (p2aS (p2a1 (p2bz 0x72d19ace3768000a91c1104fe0279c76a9cb64710e8) (p2a2 (p2bi (p2bw 0xe3d96a719b4000508e08827fc7197241c4718b402fc8e290) (p2bi (p2bg (.c 1340307 0xe3c23b7cfe7115a000108b4409fd0e3e23900717105a073e11da91c440) (p2bx 0x1abeb60052282de8e8b92cf01d3b63a8b8926afab0fb8)) (p2bd (p2bk (p2bg (.c 398477 0x2001c1cfd03570c2081927) (p2bx 0x16d797cb40018e044bc9071ad1e4598ae0db15e4400)) (p2be (.c 1340560 0x76140e126c17abc00db001015b38a7805800b6443a0934dbb8a711) (p2a5 (.c 1205389 0x3341d1396071cda0000a8e204ffb694e5591c21d0) (p2bg (.c 1606543 0x202c1529ffeb700348b019ba3b54003b3b7027fbd826f33b69) (p2bx 0x16d797cb40018e044bc9071ad1e4598ae0db15e4400))))) (p2bg (.c 1475472 0x473294efebf728020041d7063fa4a52b04a3e503eb84a76d9c3928) (.c 1610639 0x7dfee580252ba072f495141bb0f0254f963f72239a325b92d84eb8))))) (p2bg (.c 1074066 0x2de29ea5077db440488ce6386d1b41d1b453e14e763d386e8) (.c 1205137 0x2df2dfb6880670448b05a870da36896e2d127d22ada706e8)))) p2aO))) (p2aX (p2a7 (p2bA 0x113015ed00032a8e088ed638ed4e01125705baea9) (p2bi (.c 1074318 0x89d5a0001952381126d01c3b49c01122b816e5d51) (p2bi (p2bx 0x6ac057b6004367714ce8f933c074eda710d42bc16f5d59) (p2bj (.c 1610639 0x262e1f7c057e5802413aeeba69512238397a0f0254f9684731f7592d9) (p2bg (.c 1610640 0x7aa41bdc47f72c012110775d34aa87812a7cb0223b239841ba397a92d9) (.c 1610639 0x7dfee58024220eeba695141bb0f0254f963f72239a3258397a92d9)))))) (p2aX (p2bF 0x9d) (p2aX (p2a3 (p2aS (.c 1074318 0x89d5a000070e202dc6d39c3b49c01122b8faa0dd0) p2aN) (p2aZ (p2bi (p2aS (p2by 0x2d8010c471416f3115130a083a76d3892e6fab0988) p2aN) (p2bi (p2bj (.c 1344398 0xc4c07f890020e43682b7344e4b42800b0e252a9ac08940) (p2a8 (p2a2 (p2aS (.c 1180562 0x103e3dcc851238916800073b1109f96c43896c007238816e664919) p2aN) (.c 1074065 0x16f0b7013ed10025388965b44e1b46d2b453e2d15cbd386e8)) (p2aS (.c 1074063 0xb56d0003c38816e6d6b40e3b538058573ea8408) p2aN))) (p2a8 (p2a2 (p2bj (.c 803976 0xd4c709349a4b6005a36) (p2a7 (.c 263304 0xc0618011c415) (p2be (.c 263052 0x2f08a4801fca500f02) (p2bd (p2bk (p2bg (.c 398477 0x146001c1cfd0b0c2081927) (.c 263558 0x30311410005)) (p2aS (p2a5 (.c 1205389 0x5406683a272c0e39b40012204ffb694e5591c21d0) (.c 668809 0x2839ef04f59805a570e5)) p2aN)) (p2aS (p2bg (.c 1475472 0x82473294efebf72802257063fa4a52b04a3e503eb84a76d9c3928) (.c 263558 0x30311410005)) p2aN))))) (.c 1074065 0x16f0b7013ed10025388965b44e1b46d2b453e2d15cbd386e8)) (p2a7 (p2bA 0x2276d0000e388ed638ed4e01125705baea8ca8) (p2aS (p2bg (.c 1610640 0x88f8837de580252ba054349527a907812a7cb0223b239841bd92d84eb8) (.c 1610639 0x7dfee580252ba072f495141bb0f0254f963f72239a325b92d84eb8)) p2aN))))) (p2bi (p2bA 0x113b9596800071c4013ed038ed4e01125705baea9) (p2bi (.c 1074063 0xb56732d0003c388ad6b40e3b5380585705baea9) (p2a7 (p2bA 0x22772b2d0000e388ed638ed4e01125705baea9) (p2bj (.c 1610639 0x4c5c3efd4ebce580252ba69512238397a0f0254f9684731f7592d9) (p2bg (.c 1610640 0x7aa41bdc47cc41e72c01295d34aa87812a7cb0223b239841ba397a92d9) (.c 1610639 0x7df9883ce580252ba695141bb0f0254f963f72239a3258397a92d9)))))))) (p2a0 (p2bE 0x2d2d1) (p2a7 (p2aS (.c 1074317 0x1131751680004445b95aab49c01122b8faa1230) p2aO) (p2be (.c 1049742 0xb905b01d82d00002291521552d46605c35b1bc0630) (p2aS (p2bi (.c 1205389 0xb80e30751680004449fe0cd4b4a584a1391c1950) (p2bi (.c 1344397 0x16e0b2011e240081a1283ce537248944e2a33c722118) (p2bj (.c 1475470 0x87efd804fb700308b46cf47624fec600ecedd195a14c3018) (p2bg (.c 1475472 0x844a708e6bebf72802057263fa4a52b04a3e503eb84a76d9c4418) (.c 1610639 0x7dfee580242ba872f495141bb0f0254f963f72239a325b92d86498))))) p2aO))))))))) (p2aQ (p2a7 (p2bA 0xb4003ca888ed144a44938ed3383825c85baea9) (p2aY (p2bF 0x293) (p2aY (p2bE 0x7093) (p2aY (p2bi (p2bA 0xb4002b887d888ce16285b9448780e3b5386ea9) (p2bi (p2by 0xb6004aa50fb88a6745c90b79d40780e9db4e2dd59) (.c 1610638 0xe580249af613ae2ba695141b83979fb807812a7cb4239e92d9))) (p2aY (p2a4 (.c 132485 0x3608c005) (p2bi (.c 1074318 0x89d5a00047032a1126d01c3b49c01122b816e5d51) (p2bi (p2bx 0x6ac057b6004f67114ce8f933c074eda710d42bc16f5d59) (p2bj (.c 1610639 0x262e1f7c057e58024d3ae2ba69512238397a0f0254f9684731f7592d9) (p2bg (.c 1610640 0x7aa41bdc47f72c012710715d34aa87812a7cb0223b239841ba397a92d9) (.c 1610639 0x7dfee58024e20e2ba695141bb0f0254f963f72239a3258397a92d9)))))) (p2aY (p2bA 0xb4002783e2223b46829124e3b53825c85baea9) (p2bi (p2bA 0xb4002883f30e162a448780e3b53825c85baea9) (p2bi (p2by 0xb6004a287e70e8b92b501e03a76d38926a16f5d59) (.c 1610638 0xe58024aba13c3895141bafb807812a7cb4239a3258397a92d9))))))))) (p2a6 (p2bF 0x2d3) (p2a6 (p2bE 0x8093) (p2a6 (p2a7 (p2by 0x2d8011b8cc545044415bca264e9db33a1c5bab0de8) (p2aW (p2bA 0xf4ed0005726243860698e4e3b515f1f1cb8818) (p2a1 (p2bz 0x15ece37680039c9890e140c4fe4c7271da017e471318) (p2a0 (.c 1049486 0x18e11003f2d0006e0914723ca16db932d871ba85f8) (p2be (.c 1049485 0x16c0e808e5a000ae122ce49ca96c668b66f0318) (p2bi (.c 1049740 0x1d04472d0001b812275b27242d4386ea04c0) (p2bi (.c 1344397 0x5b82c8047890021c9e5a1b94283a7248944e6c722118) (.c 1475470 0x3ec027db8018c7798b43b127f0d9e8600ecedd195a14c3018)))))))) (p2a6 (p2a4 (.c 132485 0x3608c005) (p2a7 (.step 51 (p2bA 0xb7b13015ed0004e1892d638ed4e0112573ea8918) (p2bd (.c 1049742 0x7135b1e5a2d00010e12271530e32d4660725bc0630) (p2bz 0x7195c02bda0009c31219aa7f671daa58e42e470ca8))) (.step 51 (p2aW (.c 1074063 0xb9e5bbb4001386265495138ed46685cb5b9bc8638) (p2a1 (p2bv 0x4ff573457b38dda001c4870c84309c76a9736471318) (p2a0 (.c 1074063 0xb7b133e8047b4003892d15bcb4ed4e0112573ea8bf8) (p2be (.c 1049486 0x17216c0e808e5a0019161542b4b63305c6b66f0318) (p2bi (.c 1205388 0x27f638c1d0167b4000e251ca969cb9391c17d0) (p2bi (.c 1344397 0x141f5b82c8047890023686e537248944e2a33c722118) (p2bj (.c 1475470 0x1b3c10fdfb009f6e00671687624fec600ecedd195a14c3018) (p2bg (.c 1475472 0xc7f010894e11cd7d7ee50043ae44a52b04a3e503eb84a76d9c4418) (.c 1610639 0x1cbc04f7dfee58024eba895141bb0f0254f963f72239a325b92d86498))))))))) p2aj))) (p2a6 (p2a7 (p2bA 0xb4001ed9892d144a44938ed3383825c85baea9) (p2bi (p2bA 0xb4001fc9890e162a448780e3b53825c85baea9) (p2bi (p2by 0xb60047f33150e8b92b501e03a76d38926a16f5d59) (.c 1610638 0xe5802467866ba895141bafb807812a7cb4239a3258397a92d9)))) (p2a4 (.c 132485 0x3608c005) (p2a7 (p2aR (p2bA 0x113015ed0006245b9b58e3b4ce0e0112573ea8918) (.step 51 (p2bA 0xb7b13015ed000624386d638ed4e0112573ea8918) (p2bd (.c 1049486 0xe2d6cf280ae5a0009140e82ac3996c660e56f0318) (p2bz 0x7195c02bda000c487099aa7f671daa58e42e470ca8)))) (p2aR (p2bi (.c 1074318 0x89d5a00031116ef680e1da3381c01122b8faa1230) (p2bi (p2bx 0x6ac057b600462a2de4e8f933c074eda710d42bcfab1418) (p2bj (.c 1610639 0x96a1f7c057e580246ba872f2951223b0f0254f9684731f7592d86498) (p2bg (.c 1610640 0x7aa41bdc47f72c01235d439794aa87812a7cb0223b239841bd92d86498) (.c 1610639 0x7dfee580246ba872f295141bb0f0254f963f72239a325b92d86498))))) (.step 51 (p2bi (.c 1074318 0x5bac4ead000188871ed01c3b49c01122b8faa1230) (p2bi (p2bx 0x5beb5602bdb0023158e8f933c074eda710d42bcfab1418) (p2bj (.c 1610639 0x397896a1f7c057e580246bac951223b0f0254f9684731f7592d86498) (p2bg (.c 1610640 0x39787aa41bdc47f72c01235d64aa87812a7cb0223b239841bd92d86498) (.c 1610639 0x1cbc04f7dfee580246bac95141bb0f0254f963f72239a325b92d86498))))) p2aj)))))))))))))) (p2a7 (p2bA 0x2d001223b411256e6264e3b4ce0e0ae2faa290) (p2bi (p2bA 0xb400488ce062ba78780e3b53825c85baea8768) (p2bi (.c 1201038 0xb701422df41c974f8f074cb7871a4d42debab0ce8) (.c 1610638 0x72c01295d34a820ddb09c07812a7cb4239a3258397a92d84678)))))
  h (by decide +kernel)
end FP2x9x79C1
namespace FP2x9x79C2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 22 (s2B 11 (s2B 5 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2B 4 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1))))) (s2B 8 (s2B 6 (s2R 5) (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 11)))) (s2B 9 (s2H (s2Y (s2J (s2V 4) 5) (-2) 11)) (s2B 10 (s2R 4) (s2H (s2X (s2V 0) 3)))))) (s2B 16 (s2B 13 (s2B 12 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8)) (s2B 14 (s2H (s2Z (s2Y (s2K 7) 8 12) 4)) (s2B 15 (s2H (s2Z (s2Y (s2K 8) 2 13) 1)) (s2H (s2Z (s2V 7) (-4)))))) (s2B 19 (s2B 17 (s2H (s2X (s2K 2) 5)) (s2B 18 (s2H (s2J (s2X (s2K 3) 4) 6)) (s2H (s2X (s2J (s2V 3) 4) 6)))) (s2B 20 (s2U (s2X (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8) 9) (s2Y (s2Y (s2X (s2V 0) 4) (-2) 7) 2 9)) (s2B 21 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2U (s2K 2) (s2Z (s2V 8) (-1)))))))) (s2B 33 (s2B 27 (s2B 24 (s2B 23 (s2U (s2K 2) (s2Z (s2K 8) 1)) (s2H (s2X (s2V 0) 10))) (s2B 25 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 10) (-2))))))))) (s2B 26 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-598) 0) 292 1) 320 2) (-114) 3) (-115) 4) 93 5) 103 6) 46 7) (-35) 10) (-368) 12) (-30) 13) (-46) 14) (-1))) (s2H (s2Z (s2X (s2K 9) 14) 3))))) (s2B 30 (s2B 28 (s2H (s2X (s2V 5) 14)) (s2B 29 (s2H (s2Y (s2X (s2V 5) 14) (-4) 15)) (s2H (s2Z (s2Y (s2J (s2K 5) 9) 4 15) 3)))) (s2B 31 (s2G 5) (s2B 32 (s2G 0) (s2G 11))))) (s2B 38 (s2B 35 (s2B 34 (s2G 3) (s2I 11)) (s2B 36 (s2I 13) (s2B 37 (s2G 15) (s2F 3 1 (-2))))) (s2B 41 (s2B 39 (s2F 9 3 (-4)) (s2B 40 (s2G 13) (s2F 9 2 (-3)))) (s2B 42 (s2G 2) (s2B 43 (s2F 3 2 (-3)) (s2I 3)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2ba (p2a7 (p2bF 0x20f) (p2a7 (p2aY (p2bA 0x2e5da000c4768a24adc1c1687809f0b0047d38578) (p2a6 (p2aX (p2aV (p2aT (p2bB 0xe01006) (.c 263305 0x108602c6084c02)) (p2bb (p2bw 0x41a13fb68003114fe2d14a496e0e0b43c427c2b324710e8) (.c 132228 0xdb006))) (p2bB 0x8453c8)) (.c 1344399 0x11ec890021683891b7144e0b02242d8106916245a96c6649))) (p2a7 (.c 1073806 0xb40017244007da512adc385a3c09f16008f4e2bc) (p2a7 (p2bA 0xb4000f0223b451256e0e0b453e1635ccd38578) (p2a7 (.c 1344143 0x22401047a34001f126dca270b0448b608351648b65b3325) (p2bA 0xb4000892d14495b8382d0f013e1635ccd387a8)))))) (p2a6 (p2aX (p2aV (p2a9 (p2bE 0x3404c) (p2aT (p2bB 0xe01006) (p2bf (.c 398472 0x3ce00690e7045) (p2bz 0xb787422b0a3cb480189174b44fd48ac5dca92100)))) (p2aY (p2bw 0x1b10a8e9eed000623584cd13f8b40e0b40e4296470f78) (p2a9 (p2bE 0x3404c) (p2aW (.c 132231 0x560b1dc06) (p2aT (p2bB 0xe01006) (p2bf (.c 263556 0x39401d) (p2bb (p2bz 0xb78741706c65a400c453fa335da8589fb24710e8) (.c 132228 0xdb006)))))))) (p2aV (.c 263305 0x2042c182081c02) (p2aU (p2a7 (p2bF 0x20f) (p2a7 (p2bw 0x6c42e76d0000cf110cfe561334da0705a071973a470f78) (p2a7 (.c 1200783 0x1b100bd45c001ca08acfeac99adc380b63802b91c814) (p2a7 (p2aP p2ak (.c 1201039 0x1b1013ea170003804533f95899a6e0e016f1cb2471028)) (p2a7 (p2bF 0x198) (.c 1344400 0x16fd8900206825b14415b18902c08902c0d82b715e4a4a19e8)))))) (p2a7 (p2bF 0x20f) (p2a7 (.c 1336208 0x362339db400069e2213856119a13f8b40e0b519ce48e0f78) (p2a7 (.c 1200783 0x1b100bd45c006ca08ab8ac99a4fe5c380b602f91c814) (p2a7 (p2aP p2ak (p2bc (.c 1201039 0x1b1013ea170003804513fa5899a6e0e016f1cb2471028) (p2bF 0x56))) (p2a7 (p2bF 0x198) (p2bg (.c 1344400 0xb6011d6fd8900206822c14415b18902c0891d82b715e4a4a19e8) (p2a1 (.c 1467536 0x5250817846302594b40002211c15802f222ee1680e05a124722318) (.c 1335951 0x6c4076a85c00224712c8cd57070b401b1caa7f923932c))))))))))) (p2a0 (.c 1467279 0x525021ed0006235805e55a0705a070123923141724a7c49fb) (p2aY (.c 1336463 0x6c6e4280e52540b8000c432c23345701c0b4071d3f92471) (p2aV (p2a9 (p2bE 0x3404c) (p2aX (.c 1336207 0x6c403f749508df2d000623584669b46d52806794fe9239) (.c 1340301 0xec57a89364815b1023152025b143a926c6ee5389))) (.c 1336207 0xd8990ad505c00188cb119a570382d03947294fe9239))))))
  h (by decide +kernel)
end FP2x9x79C2
namespace FP2x9x79C3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 32 (s2B 16 (s2B 8 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2R 2))) (s2B 6 (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)) (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 12))))) (s2B 12 (s2B 10 (s2B 9 (s2H (s2Y (s2J (s2V 4) 5) (-2) 12)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6))) (s2B 11 (s2R 8) (s2R 9))) (s2B 14 (s2B 13 (s2H (s2Y (s2V 7) (-4) 14)) (s2H (s2Y (s2K 7) 4 14))) (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 13) 4)) (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)))))) (s2B 24 (s2B 20 (s2B 18 (s2B 17 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2H (s2Y (s2V 8) (-2) 15))) (s2B 19 (s2H (s2Z (s2Y (s2K 8) 2 15) 1)) (s2H (s2Z (s2V 7) (-4))))) (s2B 22 (s2B 21 (s2H (s2K 9)) (s2H (s2X (s2K 2) 5))) (s2B 23 (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8))))) (s2B 28 (s2B 26 (s2B 25 (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2))) (s2B 27 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2U (s2K 2) (s2Z (s2K 8) 1)))) (s2B 30 (s2B 29 (s2H (s2X (s2V 0) 11)) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-2)))))))))) (s2B 31 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2K 8) (s2Q (s2Z (s2V 11) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-3)))))))))))))) (s2B 48 (s2B 40 (s2B 36 (s2B 34 (s2B 33 (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 11) (-2)))))))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-598) 0) 292 1) 320 2) (-114) 3) (-115) 4) 93 5) 103 6) 46 7) (-35) 11) (-368) 13) (-30) 15) (-46) 16) (-1)))) (s2B 35 (s2H (s2Z (s2V 16) 2)) (s2H (s2Y (s2X (s2J (s2V 5) 10) 16) (-4) 17)))) (s2B 38 (s2B 37 (s2H (s2Y (s2J (s2V 5) 10) (-4) 17)) (s2H (s2Z (s2Y (s2X (s2K 5) 10) 4 17) 3))) (s2B 39 (s2G 0) (s2F 12 1 (-2))))) (s2B 44 (s2B 42 (s2B 41 (s2G 5) (s2G 12)) (s2B 43 (s2F 3 2 (-3)) (s2I 15))) (s2B 46 (s2B 45 (s2F 17 (-2) 1) (s2F 3 3 (-4))) (s2B 47 (s2F 14 1 (-2)) (s2F 6 5 (-6)))))) (s2B 56 (s2B 52 (s2B 50 (s2B 49 (s2F 3 4 (-5)) (s2F 15 1 (-2))) (s2B 51 (s2F 6 7 (-8)) (s2F 12 2 (-3)))) (s2B 54 (s2B 53 (s2G 15) (s2G 13)) (s2B 55 (s2F 14 2 (-3)) (s2F 12 4 (-5))))) (s2B 60 (s2B 58 (s2B 57 (s2F 17 (-5) 4) (s2F 14 3 (-4))) (s2B 59 (s2F 13 1 (-2)) (s2G 2))) (s2B 62 (s2B 61 (s2F 12 3 (-4)) (s2F 3 8 (-9))) (s2B 63 (s2G 1) (s2F 3 1 (-2))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aW (p2aZ (p2a6 (p2bF 0x2d3) (p2a6 (.c 263303 0x69810981b3) (p2a6 (.c 398473 0x2c0656042a025373) (p2a6 (.c 668808 0x8c21a140a0aad10c6) (p2a6 (.c 132738 0x31f) (p2a8 (.c 398473 0x142f810a80948093) (p2bg (.c 398729 0x5c0082900940a10123) (p2a1 (.c 262795 0x19201f920230102c2) (p2a0 (p2bE 0x381ca) (p2be (p2a4 (p2a2 (.c 668812 0x7c2027220e1808b0484816408) (.c 668809 0x2f68c2300a26860910c6)) (p2aR (p2bd (.c 1205133 0xcd2719745cb0aada000c493f80bf6a9cba471318) (p2a2 (.c 525448 0x40f6704c0b353016) (.c 668809 0x2f68c2300a26860910c6))) (.c 668808 0x8c22e000a0aad10c6))) (p2aR (p2bw 0x66e1d06c42e9c05a200c493f809e669b48cd458adf2471318) (.c 668808 0x8c22e000a0aad10c6)))))))))))) (p2a0 (p2bE 0x381ca) (p2a1 (.c 1049485 0x742dae585a0021100de5b198392152b66f0200) (p2a2 (p2aX (p2aQ (p2bF 0x253) (p2aQ (p2bB 0x982508) (p2aQ (p2bF 0x9d) (p2aQ (p2aS (p2bd (p2bz 0x3361c69cb968000a91c1104fe0239c76a9cba4710e8) (p2be (p2bk (p2a5 (.c 398477 0x2007c5d1c4458081081928) (p2a4 (.c 263052 0x4388811017c8501302) (p2bj (.c 1205133 0xcd0e99c75cb968000a9c413f80cf6a9cba4710e8) (.c 1471375 0x20d73fe01f8a3b60052280b79802750e9db027f7c49ba1d59)))) (.c 1475472 0x4733f5f929e728020041d7063f95714a44a3e503eb84a7ad9c3928)) (.c 1074066 0x250779b7ca7bb4404890e4386d1b41d1b453e14e764d386e8))) p2aO) (p2aQ (p2bF 0x21d) (p2aS (p2a4 (p2bw 0xef1eac0f2d000242894e438ed074caf081c7c5970818) (.c 1475472 0xfaf08e7529e728020041570e3f95714a44a3e503eb84a7ad9c4418)) (p2bw 0x16fea0e5a001c42f1da25ba38ed02ddf00a095d1d50bf8))))))) (p2aX (.c 132738 0x2a0) (p2aX (p2aQ (p2bF 0x253) (p2aQ (p2bB 0xa54085) (p2aQ (p2bt 0xcdef893678b400057230a1126614fe871ad03370d9e48e10e8) (p2aQ (p2bF 0x9d) (p2aQ (p2bF 0x21d) (p2bw 0x16fea0e5a0003c512da243a38ed02ddf00a0b5c9d50d78)))))) (p2aX (.step 51 (p2a8 (.c 668808 0x8eb0616180a0aad17) (p2be (p2bk (p2a4 (.c 263052 0x4368440021c8501302) (p2a5 (.c 398477 0x2007c5cd41c4d081081928) (p2aS (p2bj (.c 1205133 0xcd0e99c715072e5a0024413f80cf6a9cba4710e8) (.c 525448 0x7043f74c0b353016)) p2aN))) (p2aS (.c 1475472 0x4733f5f420129e72802257063f95714a44a3e503eb84a7ad9c3928) p2aN)) (.c 1074065 0x2df16eed10025389562b40e1b46d2b453e2d15ccd386e8))) (.c 1479568 0x106f223c05f72801115c41e1250f2c8946e50889c70106cd4124b42758)) (p2bd (p2aS (.c 1205133 0x19add038d3972d00022494eaad6a9cba471318) (p2bw 0x16fea0e5a000448f1da243a38ed02ddf00a0b5c9d50d78)) (p2bh (.c 398217 0x280fd00fe425045) (p2a4 (.c 1049485 0x772dde585a00011011e5b198392152b66f0318) (p2aS (.c 1610640 0x115acf831dd321ca080181e8917f27c12fa17ce82056799067fb85ec8) (p2bE 0x38251))))))))) (.step 53 (.c 394884 0xe337c020c) (p2aQ (p2bF 0x253) (p2aQ (p2bB 0xa54085) (p2aQ (p2bl (.c 1475727 0x5be113f2b28890010c8b41a074011642d885815452df1581026b0) (.step 55 (.step 56 (p2bt 0x71e19980be757892d00065bc223362f8a7105ac665c47291c350) (.c 1344658 0x89e3cbe964f121021b4106819685c8b121890f282240e40ef2db867b823d0)) (.step 57 (.c 1479568 0x111e60dc0a7728010ea00ae20f092879644a3728444e380837a4b42758) (.step 58 (.c 394884 0xe03a8020c) (.c 1340558 0x5bfd65044c010d16868194112c7b632c02aaab7c6c0826b0))))) (p2aQ (p2aS (p2bl (.c 1614735 0x227c677c097674008383413a0cec4a02618c86444ce002809210a25f0) (p2aX (.step 55 (.c 669065 0x460bdf088180a134444186) (.step 57 (.c 1475472 0x4479837029f940101e8eb80e5c8f0a52251f28111b2390837a4b42758) (.step 58 (.c 394884 0xe03a8020c) (.c 1614734 0x227c0bf674008383413a0cec4a02618c86344d2002809210a25f0)))) (p2aX (.c 132738 0x2a0) (p2aX (p2bF 0x9d) (p2aX (.step 55 (.c 669065 0x460bdf058300a134444186) (.c 1344399 0x4480a789002088368044e4b496ccb0e252a81105d52c08f00)) (.step 55 (.c 669065 0x460bdf088180a134444186) (.c 1344399 0x112029e240081a0a2051392d25b32c3894aa0441754b021598))))))) p2aO) (p2aQ (p2bF 0x21d) (p2a6 (p2bF 0x2d3) (p2a6 (.c 263303 0x69810981b3) (p2a6 (p2bl (.c 1475727 0x5be113f2b2889001048b45a094011642d885815452df1581033d0) (.step 55 (.step 56 (p2bt 0x71e19980be757892d00025bca24362f8a7105ac665c47291c580) (.c 1344658 0x89e3cbe964f121020b4116821685c8b121890f282240e40ef2db867b830f0)) (.c 1074317 0x5ab75168000a2c6225a9b49c01622dc7aa1230))) (p2a6 (.step 59 (p2bl (.c 1610895 0x19dd113e19df986a33a004070c19d0d402c32226320091015210a07350) (.step 55 (p2a8 (.c 668809 0x230bf7061a140a269117) (.step 60 (.c 669065 0x465bdf068280a134444186) (.step 57 (.step 61 (.c 1049485 0xb63940871d42b4b40032201dcb6330728b66f0318) (.c 1475472 0x23984a718fe7ebc087085e50043ae35714a44a3e503eb84a7ad9c4418)) (.c 669065 0x5e18e1068280a134444186)))) (p2a8 (.c 1344655 0x44ad6454658900104b42d031602204b4f124aa0221ac0830f0) (.step 57 (.c 1475472 0x1cb988f306e03bbd2f28021d718f0a52251f28111b2390837a4b43248) (.step 58 (.c 394884 0xe03a8020c) (.c 1610894 0xcee089fe86a33a004070c19d0d402c31e26420091015210a07350)))))) (.c 1340558 0x5beab7e6ca0898020960e8214112c7b642aa48b52c0833d0)) (p2a6 (.c 132738 0x31f) (p2bl (.c 1610895 0x44f8677e61a8ce801019d14b606705f888989f8020091465210a08490) (p2a8 (.c 1344655 0x5ba96448b56240041683500458f1212d08b02a8ab7c6c0833d0) (.step 60 (.c 669065 0x465bdf0c01426830244186) (p2aR (.step 57 (.c 1475472 0x41ba88f021de97940106b90e5c0f0a52251f28111b2390837a4b43248) (.step 58 (.c 394884 0xe03a8020c) (.c 1610894 0x227fa1a8ce801019d14b606705f87898df8020091465210a08490))) (.step 59 (.step 57 (.c 1475472 0x41b8397311e043bd2f28020d728f0a52251f28111b2390837a4b43248) (.c 1614991 0x676189da86a19d001014e88c300a0130c76742448a001404484287340)) (.c 1344655 0x2df4b752ca22400416820b068022c7890968aa848b52c0833d0))))))))))))))))))))) (.step 62 (.c 1344398 0x58102fff6b890024683a011622d02c3893430aa245a96fb) (p2aZ (p2a8 (.c 398473 0x142f810a80948093) (p2bg (.c 398729 0x5c0082900940a10123) (.step 63 (.c 398731 0x100b500520001000541a3) (p2a0 (p2bE 0x381ca) (p2be (p2aY (p2bF 0x293) (p2aY (p2bB 0x809548) (p2aY (p2bF 0x25e) (p2aY (.c 668809 0x8e2100a0aad10c18083) (p2aY (p2a2 (.c 1471379 0x1b1e4e3c1d16f7074a52747125a00086c4a241b15c53882d036386f6c9fd1239) (.c 394378 0x3b5e02248824084043)) (p2a1 (.c 398220 0x23dca8848021c8500d46b) (p2a2 (.c 1606544 0x7d7b23982538081a81be50042ae45714a44a3e501f5c129b63fa5b39) (.c 394378 0x3b5e02248824084043)))))))) (p2aY (p2bF 0x293) (p2aY (p2bB 0x809548) (p2aY (p2bF 0x25e) (p2aY (.c 668809 0x8e2100a0aad10c18083) (p2aY (p2a2 (.c 1336211 0x4fc08771e4b78744fba93aad100b8189386b46d01c66d21f64c14fe9239) (.c 394378 0x3b5e02248824084043)) (.c 1204880 0x5a025ade3a513a37ad20288037b4daad3c022522d2de755))))))))))) (p2a2 (.c 1475472 0x88fd06e1e35f280225710f0a50bd1251f28111b2390836ca854969) (.step 53 (.c 394884 0xe337c020c) (p2bl (.c 1475471 0x5be227c07726b7120048d074022c6588b6486154445a8b7cac09) (.step 60 (.c 394634 0xa5fd0109210240410083) (p2a8 (p2bA 0x5a027d165baed001223b54e3b4ce0e01645b9ea9) (.step 57 (.c 1475472 0x41ba88f021de8620df280225710f0a52251f28111b2390836ce5d4969) (.step 58 (.c 394884 0xe03a8020c) (.c 1340302 0xb7c09f4d6c898049a0ca092c6b0ed9c302aa916a5be6c09)))))))))))
  h (by decide +kernel)
end FP2x9x79C3

theorem payF279C (ft:Frame 2 0 i b v k r e w g a z u n D)
 (tl:-2≤tw) (tc:-((e-u)%4)≤tw) (tn:u=0 → 0<n → 4*((e+n)/4)-e≤tw)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 → a=1):
 0 ≤ (598)*i+(-292)*b+(-320)*v+(114)*k+(115)*r+(-93)*e+(-103)*w+(-46)*g+(46)*(g-g%8)+(35)*y+(15)*(a-a%2)+(46)*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 have mZ0 : 0 ≤ i := by clear * - ii;omega
 have mZ1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
 have mZ2 : 0 ≤ b := by clear * - bn;omega
 have mZ3 : 0 ≤ v := by clear * - vn;omega
 have mZ4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
 have mZ5 : 0 ≤ e := by clear * - en;omega
 have mZ6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
 have mZ7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
 have mZ8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
 have mZ9 : 0 ≤ r := by clear * - rn;omega
 have mZ10 : 0 ≤ i + k := by clear * - ki;omega
 have mZ11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
 have mZ12 : 0 ≤ a := by clear * - an;omega
 have mZ13 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
 have mZ14 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
 have mZ23 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - vm ii iv;omega
 have mZ24 : 0 ≤ i + y := by clear * - mi0;omega
 have mZ27 : 0 ≤ tw + (2) := by clear * - tl;omega
 have mZ31 := split2Lo79 ((r-e)/2)
 have mZ32 := split2Hi79 k
 have mZ33 := split2Hi79 i
 have mZ34 := split2Lo79 (a/2)
 have mZ36 := split2Hi79 ((r-e)/2)
 have mZ37 := split2Hi79 e
 have mZ38 : 0 ≤ z := by clear * - zn;omega
 have mZ39 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
 have mZ40 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
 have mZ41 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
 have mZ42 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
 have mZ43 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
 have mZ52 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - vm ii iv;omega
 have mZ53 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
 have mZ54 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ (-1)*a ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 eu;omega
 have mZ55 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
 have mZ56 : (0 ≤ e + (-1) ∨ (0 ≤ i + (-1) ∨ (0 ≤ (-1)*a + (1) ∨ (0 ≤ a + (-3) ∨ 0 ≤ y + (-2))))) := by clear * - mi3 en ii;omega
 have mZ58 : 0 ≤ e + (-1)*u + tw + (-4)*((e-u)/4) := by clear * - tc;omega
 have mZ59 : 0 ≤ (-1)*e + u + (4)*((e-u)/4) + (3) := by clear * - ii;omega
 have mZ60 := split2Int79 k (2) (-3) rfl
 have mZ61 := split2Int79 ((r-e)/2) (2) (-3) rfl
 have mZ62 := split2Int79 (g/4) (1) (-2) rfl
 have mZ63 := split2Int79 w (5) (-6) rfl
 have mZ64 := split2Hi79 (a/2)
 have mZ65 := split2Int79 k (3) (-4) rfl
 have mZ66 := split2Int79 ((r-e)/2) (1) (-2) rfl
 have mZ67 := split2Int79 ((e-u)/4) (-2) (1) rfl
 have mZ68 := split2Int79 k (4) (-5) rfl
 have mZ69 := split2Int79 (a/2) (1) (-2) rfl
 have mZ70 := split2Int79 w (7) (-8) rfl
 have mZ71 := split2Hi79 v
 have mZ81 := split2Int79 k (1) (-2) rfl
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : (0 ≤ (2)*i + r + (-2)*w ∨ 0 ≤ i + r + (-1)*e + (-1)*w + g) := by clear * - sp;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f36 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f39 : (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ (-1)*w ∨ 0 ≤ w + (-2)))) := by clear * - mz;omega
  have f49 : (0 ≤ (-1)*k + (-1) ∨ (0 ≤ k + (-1) ∨ (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ w + (-1) ∨ (0 ≤ (-1)*w + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))))) := by clear * - mi4 g0 ii;omega
  have f50 : 0 ≤ (-598)*i + (292)*b + (320)*v + (-114)*k + (-115)*r + (93)*e + (103)*w + (46)*g + (-35)*y + (-368)*(g/8) + (-30)*(a/2) + (-46)*tw + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f59 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f60 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc ord zd;omega
  have f66 := split2Lo79 (g/8)
  have f71 := split2Lo79 ((e-(k-r+w))/4)
  exact FP2x9x79C0.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf y) (.leaf ((r-e)/2)))) (.branch 13 (.branch 12 (.leaf (g/8)) (.leaf (a/2))) (.branch 14 (.leaf tw) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,⟨mZ7,mZ8⟩⟩⟩⟩,⟨⟨⟨mZ9,mZ10⟩,⟨mZ11,⟨mZ12,mZ13⟩⟩⟩,⟨⟨mZ14,f28⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩,⟨⟨⟨⟨f33,f35⟩,⟨f36,f39⟩⟩,⟨⟨mZ23,mZ24⟩,⟨f49,⟨f50,mZ27⟩⟩⟩⟩,⟨⟨⟨f59,f60⟩,⟨f66,⟨mZ31,mZ32⟩⟩⟩,⟨⟨mZ33,mZ34⟩,⟨f71,⟨mZ36,mZ37⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ45 : 0 ≤ g + (-4) := by clear * - ge;omega
  have mZ46 : 0 ≤ (-1)*z := by clear * - zz;omega
  have mZ47 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have mZ57 : 0 ≤ (-598)*i + (292)*b + (320)*v + (-114)*k + (-115)*r + (93)*e + (103)*w + (46)*g + (-35)*y + (-368)*(g/8) + (-30)*(a/2) + (-46)*tw + (-1) := by clear * - bad;omega
  rcases mode9 with far|near|high
  ·have f29 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
   have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   have f38 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
   have f39 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
   exact FP2x9x79C1.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf y) (.leaf ((r-e)/2)))) (.branch 15 (.branch 14 (.leaf (g/8)) (.leaf (g/4))) (.branch 16 (.leaf (a/2)) (.branch 17 (.leaf tw) (.leaf ((e-u)/4))))))) ⟨⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨mZ3,⟨mZ4,mZ6⟩⟩⟩,⟨⟨mZ7,⟨mZ8,mZ11⟩⟩,⟨⟨mZ12,mZ38⟩,⟨mZ39,mZ40⟩⟩⟩⟩,⟨⟨⟨mZ13,⟨mZ41,mZ42⟩⟩,⟨mZ43,⟨mZ14,f29⟩⟩⟩,⟨⟨mZ45,⟨mZ46,mZ47⟩⟩,⟨⟨f35,f36⟩,⟨f38,f39⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ23,⟨mZ52,mZ24⟩⟩,⟨mZ53,⟨mZ54,mZ55⟩⟩⟩,⟨⟨mZ56,⟨mZ57,mZ27⟩⟩,⟨⟨mZ58,mZ59⟩,⟨mZ34,mZ60⟩⟩⟩⟩,⟨⟨⟨mZ33,⟨mZ61,mZ62⟩⟩,⟨mZ63,⟨mZ64,mZ65⟩⟩⟩,⟨⟨mZ66,⟨mZ67,mZ68⟩⟩,⟨⟨mZ69,mZ70⟩,⟨mZ37,mZ71⟩⟩⟩⟩⟩⟩
  ·have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f41 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
   have f58 : 0 ≤ (-1)*n + tw + (3) := by clear * - tn near;omega
   have f59 : 0 ≤ e + tw := by clear * - tn near en;omega
   have f60 : 0 ≤ e + tw + (-4)*((e+n)/4) := by clear * - tn near;omega
   have f62 : 0 ≤ (-1)*e + (-1)*n + (4)*((e+n)/4) + (3) := by clear * - ii;omega
   have f70 := split2Hi79 ((e+n)/4)
   have f72 := split2Int79 n (3) (-4) rfl
   have f74 := split2Int79 n (2) (-3) rfl
   have f77 := split2Lo79 k
   exact FP2x9x79C2.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf n)) (.branch 11 (.leaf y) (.leaf ((r-e)/2)))) (.branch 14 (.branch 13 (.leaf (g/8)) (.leaf (a/2))) (.branch 15 (.leaf tw) (.leaf ((e+n)/4)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,⟨mZ3,mZ4⟩⟩⟩,⟨⟨mZ5,⟨mZ6,mZ7⟩⟩,⟨mZ8,⟨mZ9,mZ10⟩⟩⟩⟩,⟨⟨⟨mZ11,mZ12⟩,⟨mZ13,⟨mZ14,mZ45⟩⟩⟩,⟨⟨mZ47,⟨f35,f36⟩⟩,⟨f41,⟨f42,mZ23⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ52,mZ24⟩,⟨mZ53,⟨mZ57,f58⟩⟩⟩,⟨⟨f59,⟨f60,f62⟩⟩,⟨mZ37,⟨mZ33,mZ36⟩⟩⟩⟩,⟨⟨⟨mZ32,mZ31⟩,⟨mZ34,⟨f70,mZ81⟩⟩⟩,⟨⟨f72,⟨mZ64,f74⟩⟩,⟨mZ71,⟨mZ60,f77⟩⟩⟩⟩⟩⟩
  ·have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
   have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
   have f51 : 0 ≤ e + (-1)*u + (-4)*((e-u)/4) := by clear * - ii;omega
   have f71 := split2Hi79 (g/8)
   have f72 := split2Int79 (g/4) (2) (-3) rfl
   have f73 := split2Int79 ((r-e)/2) (4) (-5) rfl
   have f74 := split2Int79 ((e-u)/4) (-5) (4) rfl
   have f75 := split2Int79 (g/4) (3) (-4) rfl
   have f76 := split2Int79 (g/8) (1) (-2) rfl
   have f78 := split2Int79 ((r-e)/2) (3) (-4) rfl
   have f79 := split2Int79 k (8) (-9) rfl
   have f80 := split2Hi79 b
   exact FP2x9x79C3.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf y) (.leaf ((r-e)/2)))) (.branch 15 (.branch 14 (.leaf (g/8)) (.leaf (g/4))) (.branch 16 (.leaf (a/2)) (.branch 17 (.leaf tw) (.leaf ((e-u)/4))))))) ⟨⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,mZ7⟩⟩⟩,⟨⟨⟨mZ8,mZ11⟩,⟨mZ12,mZ38⟩⟩,⟨⟨mZ39,mZ40⟩,⟨mZ13,mZ41⟩⟩⟩⟩,⟨⟨⟨⟨mZ42,mZ43⟩,⟨mZ14,mZ45⟩⟩,⟨⟨mZ46,mZ47⟩,⟨f35,f36⟩⟩⟩,⟨⟨⟨f37,f38⟩,⟨f39,f40⟩⟩,⟨⟨mZ24,mZ53⟩,⟨mZ54,mZ55⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨mZ56,mZ57⟩,⟨mZ27,mZ58⟩⟩,⟨⟨f51,mZ59⟩,⟨mZ33,mZ66⟩⟩⟩,⟨⟨⟨mZ37,mZ36⟩,⟨mZ60,mZ34⟩⟩,⟨⟨mZ67,mZ65⟩,⟨mZ62,mZ63⟩⟩⟩⟩,⟨⟨⟨⟨mZ68,mZ69⟩,⟨mZ70,mZ61⟩⟩,⟨⟨mZ64,f71⟩,⟨f72,f73⟩⟩⟩,⟨⟨⟨f74,f75⟩,⟨f76,mZ71⟩⟩,⟨⟨f78,f79⟩,⟨f80,mZ81⟩⟩⟩⟩⟩⟩

namespace FP2x9x79J0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 16 (s2B 8 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1)))) (s2B 6 (s2B 5 (s2R 5) (s2H (s2Z (s2K 5) 1))) (s2B 7 (s2H (s2Y (s2X (s2K 4) 5) 2 9)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 9))))) (s2B 12 (s2B 10 (s2B 9 (s2R 4) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6))) (s2B 11 (s2R 8) (s2H (s2Z (s2Y (s2K 7) 8 10) 4)))) (s2B 14 (s2B 13 (s2H (s2Z (s2Y (s2K 8) 2 11) 1)) (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6))) (s2B 15 (s2U (s2Y (s2X (s2M 2 0) 4) (-2) 6) (s2X (s2J (s2J (s2X (s2V 0) 4) 5) 6) 7)) (s2R 7))))) (s2B 24 (s2B 20 (s2B 18 (s2B 17 (s2H (s2K 7)) (s2H (s2J (s2X (s2V 0) 4) 6))) (s2B 19 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2U (s2K 2) (s2K 6)))) (s2B 22 (s2B 21 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-595) 0) 488 1) 160 2) (-56) 3) (-69) 4) 12 5) 50 6) 28 7) (-144) 10) (-26) 11) (-28) 12) (-1)))) (s2B 23 (s2H (s2Z (s2V 12) 2)) (s2H (s2Z (s2Y (s2X (s2J (s2J (s2V 3) 4) 5) 6) 4 13) 3))))) (s2B 28 (s2B 26 (s2B 25 (s2H (s2Y (s2X (s2J (s2X (s2X (s2K 3) 4) 5) 6) 12) (-4) 13)) (s2I 10)) (s2B 27 (s2I 9) (s2G 3))) (s2B 30 (s2B 29 (s2G 0) (s2I 11)) (s2B 31 (s2I 13) (s2B 32 (s2I 3) (s2G 6)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2bi (p2a3 (p2bD 0xf90cb) (p2aR (p2bB 0xc41005) (p2aS (.step 13 (.step 28 (p2aQ (p2bE 0x3004a) (p2aY (.c 263302 0xc400c5304) (.c 1336207 0xdf8cc4a027e11f8dc813041124892013e44fddfe330))) (p2a6 (.c 1598350 0x472c5c023e9b0014666436a0c10e781e78e00b33648a64a) (p2aQ (p2bE 0x3004a) (.c 1204877 0xdcb2382b847e6c0093f310d803e302c017f3d)))) (.step 28 (p2aQ (p2bE 0x3004a) (p2aY (.c 263302 0xc400c5304) (.c 1201038 0xdf1916813e11f1b2026c9062784809f77f1a0))) (p2a6 (.c 1594254 0x2a6e5c023eb6004d906d4305803cf02270b33648a64a) (p2aQ (p2bE 0x3004a) (.c 1204877 0xdcb2382b847e6c0093f310d803e302c017f3d))))) (p2aQ (p2bE 0x3004a) (.c 1204877 0x64ee1708fcd80127e621b007c605802fe79c0))))) (.step 14 (p2bb (p2a3 (p2bD 0xf90cb) (.c 1201037 0x8fad80005f2399d8a8582c0d9acf971c0)) (p2ba (p2a3 (p2bD 0xf90cb) (.c 1201037 0x8fad8001802f81ccec542c2d9acf971c0)) (p2a3 (p2bD 0xf90cb) (.c 1201037 0x8fad80018150224ecd85b3588be7970628)))) (p2bb (p2a3 (p2bD 0xf90cb) (.c 1204877 0x11f9b000bcdc091392c984c0d803fcb8e0)) (p2a3 (p2bD 0xf90cb) (p2ba (.c 1204877 0x11f9b000305e2e0489c964c4d803fcb8e0) (.c 1201037 0x8fad80018150224ecd85b3588be7970628))))))
  h (by decide +kernel)
end FP2x9x79J0
namespace FP2x9x79J1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 16 (s2B 8 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1)))) (s2B 6 (s2B 5 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 9))) (s2B 7 (s2H (s2Y (s2J (s2V 4) 5) (-2) 9)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6))))) (s2B 12 (s2B 10 (s2B 9 (s2R 8) (s2H (s2Y (s2V 7) (-4) 11))) (s2B 11 (s2H (s2Y (s2K 7) 4 11)) (s2H (s2Z (s2Y (s2K 7) 8 10) 4)))) (s2B 14 (s2B 13 (s2H (s2Y (s2V 8) (-2) 12)) (s2H (s2Z (s2Y (s2K 8) 2 12) 1))) (s2B 15 (s2L (s2D (s2J (s2X (s2V 0) 4) 6) (s2D (s2Y (s2Y (s2J (s2X (s2M 2 0) 4) 5) (-2) 6) 2 7) (s2Q (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 10 0) 8 4) (-4) 5) (-10) 6) 8 7) 4))))) (s2H (s2Z (s2V 7) (-4))))))) (s2B 24 (s2B 20 (s2B 18 (s2B 17 (s2H (s2X (s2K 2) 5)) (s2P 4 7)) (s2B 19 (s2U (s2Y (s2X (s2V 4) 6) (-2) 7) (s2Y (s2X (s2V 0) 4) (-2) 7)) (s2U (s2J (s2X (s2V 0) 4) 6) (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)))) (s2B 22 (s2B 21 (s2U (s2J (s2X (s2V 0) 4) 6) (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2H (s2J (s2Y (s2V 0) 2 4) 6))) (s2B 23 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-595) 0) 488 1) 160 2) (-56) 3) (-69) 4) 12 5) 50 6) 28 7) (-144) 10) (-26) 12) (-28) 13) (-1)))))) (s2B 28 (s2B 26 (s2B 25 (s2H (s2Z (s2V 13) 2)) (s2F 3 2 (-3))) (s2B 27 (s2F 6 5 (-6)) (s2G 12))) (s2B 30 (s2B 29 (s2F 3 3 (-4)) (s2F 9 1 (-2))) (s2B 31 (s2G 2) (s2F 11 1 (-2)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2bi (p2aQ (.c 132229 0x1b0a404) (p2ba (p2bc (.c 1336206 0xbd3700405fa13a222c45918c990dc174e5e160) (p2a6 (.c 1204879 0x9c9760136c000c4aa89185104a6c5c8c3cb948) (.c 1340302 0x49f9b801032568172191463245b9170be3cbc6a0))) (p2a3 (.c 1201038 0x2e770d800d22429124b06242013c2d37f1a0) (p2aY (p2aR (p2bz 0x4fc2e5206e0d800660916611305142d3cf06a8) (p2aS (p2bz 0x1782e2438605b000ee133ddc289b605a72e320) (p2bb (.c 1205132 0x7e4c840038360017444aa26b9165cf9) (.step 28 (.c 1205133 0xb8560c936002f0371a2788167386d6060) (.step 14 (.c 1205133 0x4fcee118102d800422fe22022c5979e2a0) (.step 14 (.c 1471372 0x29139c26953004a24e0b0ba26a67d6cbc08a8) (.c 1205133 0x3dcca01936001943b904050a2642f7a3a0))))))) (p2a6 (.step 14 (p2bv 0x11f0602471b000cc2f0480305108c9b024672e290) (.step 14 (.c 1336207 0x1678ac135cdc0136488b9201918c059adc09ace5e0538) (.c 1741711 0x1afe16e05d7c8b8024d02429790402045661af28b80baf23ef1a30))) (.c 1201038 0xdfdb000a05823fb60c4763b2580be7970598)))))) (p2ba (.c 1200781 0x6c0000fa817629d618a60da5817de5ce8) (.c 1200781 0x6c00a0b00ff16eb0c400fda5817de5cc8)))
  h (by decide +kernel)
end FP2x9x79J1
namespace FP2x9x79J2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 17 (s2B 8 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1)))) (s2B 6 (s2B 5 (s2R 5) (s2H (s2Z (s2K 5) 1))) (s2B 7 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 10))))) (s2B 12 (s2B 10 (s2B 9 (s2R 4) (s2H (s2X (s2V 0) 3))) (s2B 11 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 14 (s2B 13 (s2H (s2Y (s2V 7) (-4) 12)) (s2H (s2Y (s2K 7) 4 12))) (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 11) 4)) (s2B 16 (s2H (s2Z (s2Y (s2K 8) 2 13) 1)) (s2H (s2Z (s2V 7) (-4)))))))) (s2B 26 (s2B 21 (s2B 19 (s2B 18 (s2H (s2X (s2K 2) 5)) (s2H (s2J (s2X (s2K 3) 4) 6))) (s2B 20 (s2H (s2X (s2J (s2V 3) 4) 6)) (s2U (s2X (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8) 9) (s2Y (s2Y (s2X (s2V 0) 4) (-2) 7) 2 9)))) (s2B 23 (s2B 22 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-595) 0) 488 1) 160 2) (-56) 3) (-69) 4) 12 5) 50 6) 28 7) (-144) 11) (-26) 13) (-28) 14) (-1)))) (s2B 24 (s2H (s2Z (s2X (s2K 9) 14) 3)) (s2B 25 (s2H (s2Y (s2X (s2V 5) 14) (-4) 15)) (s2H (s2Z (s2Y (s2J (s2K 5) 9) 4 15) 3)))))) (s2B 30 (s2B 28 (s2B 27 (s2G 0) (s2I 13)) (s2B 29 (s2G 15) (s2G 3))) (s2B 32 (s2B 31 (s2G 5) (s2F 12 1 (-2))) (s2B 33 (s2G 11) (s2B 34 (s2I 10) (s2I 3)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2bb (.c 1204878 0x6c005b329b418115409c1a0245801fbf860) (p2aR (p2aS (.c 132227 0x6c6b) (.step 28 (p2aQ (.c 1594254 0x54d8f678c82afc1eccec0023f5036b47d73131e7d3cd96ffa) (.c 1204878 0xc07fc64fe5b001b4ac33051a8801ed0047cc830)) (p2aY (p2a6 (.c 1471374 0x3b80af929f134a98823560dc9a81d2d2228baa6c6c0) (p2aX (.c 394628 0xe070010c) (.c 1471372 0x35f36ca69d30042a4558376d23e1aa6c420))) (p2aV (p2bB 0xe01005) (p2a6 (p2aU (.c 1471375 0x5167b82a129f134a988206e4acda81d2d2428b6a6c6c0) (.c 1471374 0x3b914f89a54c4100a2a566d40e9694ee2dc6a6c0a48)) (p2aU (.c 1471375 0x3c646bc5429a74c010370522acda8b51d25e16a6c420) (.c 1471374 0x6bdcd3a60083c0291566d45a8e94462dc6a6c7a0))))))) (p2aV (p2bB 0xe01005) (p2aS (.c 132227 0x6c6b) (p2aT (.c 1594254 0x54d8bae4f6001680dad446263cf23c10b33728a72a) (.c 1201038 0xd3095c83f2b6001688c662316209853f3e79))))))
  h (by decide +kernel)
end FP2x9x79J2
namespace FP2x9x79J3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 29 (s2B 14 (s2B 7 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 5 (s2B 4 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1))) (s2B 6 (s2R 5) (s2H (s2Z (s2K 5) 1))))) (s2B 10 (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 11)) (s2B 9 (s2H (s2Y (s2J (s2V 4) 5) (-2) 11)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)))) (s2B 12 (s2B 11 (s2R 8) (s2R 9)) (s2B 13 (s2H (s2Y (s2V 7) (-4) 13)) (s2H (s2Y (s2K 7) 4 13)))))) (s2B 21 (s2B 17 (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 12) 4)) (s2B 16 (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)) (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)))) (s2B 19 (s2B 18 (s2H (s2Y (s2V 8) (-2) 14)) (s2H (s2Z (s2Y (s2K 8) 2 14) 1))) (s2B 20 (s2H (s2Z (s2V 7) (-4))) (s2H (s2K 9))))) (s2B 25 (s2B 23 (s2B 22 (s2H (s2X (s2K 2) 5)) (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8))) (s2B 24 (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)) (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)))) (s2B 27 (s2B 26 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2)) (s2U (s2K 2) (s2Z (s2V 8) (-1)))) (s2B 28 (s2U (s2K 2) (s2Z (s2K 8) 1)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-595) 0) 488 1) 160 2) (-56) 3) (-69) 4) 12 5) 50 6) 28 7) (-144) 12) (-26) 14) (-28) 15) (-1)))))))) (s2B 43 (s2B 36 (s2B 32 (s2B 30 (s2H (s2Z (s2V 15) 2)) (s2B 31 (s2H (s2Y (s2X (s2J (s2V 5) 10) 15) (-4) 16)) (s2H (s2Y (s2J (s2V 5) 10) (-4) 16)))) (s2B 34 (s2B 33 (s2H (s2Z (s2Y (s2X (s2K 5) 10) 4 16) 3)) (s2F 11 1 (-2))) (s2B 35 (s2G 5) (s2G 1)))) (s2B 39 (s2B 37 (s2G 11) (s2B 38 (s2F 3 1 (-2)) (s2I 14))) (s2B 41 (s2B 40 (s2F 16 (-2) 1) (s2F 13 1 (-2))) (s2B 42 (s2F 3 2 (-3)) (s2F 6 6 (-7)))))) (s2B 50 (s2B 46 (s2B 44 (s2F 6 5 (-6)) (s2B 45 (s2G 0) (s2F 3 3 (-4)))) (s2B 48 (s2B 47 (s2F 11 2 (-3)) (s2G 14)) (s2B 49 (s2G 12) (s2F 13 2 (-3))))) (s2B 54 (s2B 52 (s2B 51 (s2F 11 4 (-5)) (s2F 16 (-5) 4)) (s2B 53 (s2F 13 3 (-4)) (s2F 12 1 (-2)))) (s2B 56 (s2B 55 (s2F 13 4 (-5)) (s2F 11 6 (-7))) (s2B 57 (s2F 11 3 (-4)) (s2F 3 4 (-5))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aV (p2aT (.c 398473 0x142e010a80948093) (p2bf (.c 398473 0x2ec10a8094144093) (p2bg (p2be (.c 263307 0x225da098001002c02) (p2a9 (.c 1201294 0xecde60e5c0e4d80022016170d8388f60d8128) (p2aP (.c 1594254 0x397b2e1bd80146d68d86187131c281e79170817c93648a64b) (p2aW (p2bE 0x331ca) (p2aZ (.c 398220 0x29750044017c8500d46b) (p2a8 (.c 1201041 0x43589e0df19013c146407b10005fd8c4123b1a80a2c8f5d19) (.c 394378 0x3b5802248824084043))))))) (p2aW (p2bE 0x331ca) (p2aZ (p2a8 (p2a4 (p2be (.c 668556 0x4086f89d11e31824482d00047) (p2a1 (p2bz 0x2153886e138b22899e11b000037a204a112d3f5e79) (.c 525449 0x41f6770b3530114043))) (p2a0 (p2aR (p2bz 0x6e3b23227f9cd1b00053f62003f44c41fdbcf06a8) (.c 132231 0x26c316c06)) (p2be (.c 525448 0x4042f6770b353016) (.c 1610639 0x22e08fb6a3f64173134458010848240420196428e905331fa9879)))) (.c 394378 0x3b5802248824084043)) (p2aR (.c 1201041 0x6e96dc64629a0d88053f6451b4c486d041408e73cf06a8) (.c 263051 0x7b920c4a20d16))))))) (p2a8 (p2bg (p2bu 0x328176416db80150c664d18052401a8082ad43ac7649) (p2a0 (.c 1336207 0x1c15411fe51ef700519122e9938c047bb00a3ee8a07b8) (p2bd (.c 398473 0x8c2f6a44124085) (p2a4 (p2bu 0x208e542ec82db7002a190312300a7a8082ad43ac7649) (p2aS (p2bz 0xc8ee8c7ee4db0000f5249c8c88628e379e380) (p2bE 0x33251)))))) (p2bk (.c 394628 0xe779010c) (p2a2 (p2a9 (.c 1868687 0xb3e60efdac1f08fbd8b004207ca0ec498cb4052b0649cd88b141de0ccde) (.step 57 (.c 1201294 0x5ae11f7dbeb60014893614db128c0ed2585050df46e11) (.c 1340558 0xdd047c491d2a29b0001bf08d18c39a14805415f0c251))) (p2a5 (.c 1606543 0x263c167c975c0878b0042081401ef2404131b8b0175a5b38fb8d10) (.step 56 (.c 394634 0xa6f80109210240410083) (p2aW (p2bE 0x331ca) (.step 51 (p2bh (p2bj (p2aT (.c 1205137 0x4e0df856c05f64ea1dc9b000cd37ba6e08812a56b83cf9e000) (.c 1610642 0x1366c3f08bf021f2631724580108680c7020145c48051702c861d09ad30f0450)) (.c 1606543 0x1afc975c0a78b0042081401ef2403590d738b0175a5b38fb8d10)) (.step 53 (.c 394884 0xe0394020c) (p2bl (.c 1471630 0x10f035fe9a8a60042220481788422780a65061ac70320) (.step 55 (.c 1205391 0x1ee0bf80ff650d8001e4170e886f0b806c3e809324dc7971) (.c 1201294 0x4c043f28d8002002e131e23303604905f1e5c2a0))))) (p2aT (.c 1201042 0x29c37c9de02be4e47b102cd76311e86c260298a21c77b160) (p2aR (.c 1201041 0x2de11e033e4de71048005664588c4a20401240b7b850208) (.c 1201298 0x1ed0bf123eb27b8060005a3696e188620b844f0f0484dfc340)))))))))))
  h (by decide +kernel)
end FP2x9x79J3

theorem payF279J (ft:Frame 2 0 i b v k r e w g a z u n D)
 (tl:-2≤tw) (tc:-((e-u)%4)≤tw) (tn:u=0 → 0<n → 4*((e+n)/4)-e≤tw)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 → a=1):
 0 ≤ (595)*i+(-488)*b+(-160)*v+(56)*k+(69)*r+(-12)*e+(-50)*w+(-28)*g+(18)*(g-g%8)+(13)*(a-a%2)+(28)*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 have mZ0 : 0 ≤ i := by clear * - ii;omega
 have mZ1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
 have mZ2 : 0 ≤ v := by clear * - vn;omega
 have mZ3 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
 have mZ4 : 0 ≤ e := by clear * - en;omega
 have mZ5 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
 have mZ6 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
 have mZ7 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
 have mZ8 : 0 ≤ r := by clear * - rn;omega
 have mZ9 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
 have mZ10 : 0 ≤ a := by clear * - an;omega
 have mZ11 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
 have mZ12 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
 have mZ20 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - vm ii iv;omega
 have mZ22 : 0 ≤ tw + (2) := by clear * - tl;omega
 have mZ26 := split2Lo79 ((r-e)/2)
 have mZ27 := split2Hi79 k
 have mZ28 := split2Hi79 i
 have mZ29 := split2Lo79 (a/2)
 have mZ31 := split2Lo79 k
 have mZ33 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
 have mZ34 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
 have mZ35 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
 have mZ45 := split2Int79 k (2) (-3) rfl
 have mZ46 := split2Int79 w (5) (-6) rfl
 have mZ47 := split2Hi79 (a/2)
 have mZ48 := split2Int79 k (3) (-4) rfl
 have mZ49 := split2Int79 ((r-e)/2) (1) (-2) rfl
 have mZ51 := split2Int79 (g/4) (1) (-2) rfl
 have mZ61 := split2Hi79 e
 have mZ62 := split2Hi79 (g/8)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : (0 ≤ (2)*i + r + (-2)*w ∨ 0 ≤ i + r + (-1)*e + (-1)*w + g) := by clear * - sp;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f36 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f50 : 0 ≤ (-595)*i + (488)*b + (160)*v + (-56)*k + (-69)*r + (12)*e + (50)*w + (28)*g + (-144)*(g/8) + (-26)*(a/2) + (-28)*tw + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f59 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f60 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc ord zd;omega
  have f66 := split2Lo79 (g/8)
  have f71 := split2Lo79 ((e-(k-r+w))/4)
  have f75 := split2Hi79 w
  exact FP2x9x79J0.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf ((r-e)/2)))) (.branch 12 (.branch 11 (.leaf (g/8)) (.leaf (a/2))) (.branch 13 (.leaf tw) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,mZ7⟩⟩⟩,⟨⟨⟨mZ8,mZ9⟩,⟨mZ10,mZ11⟩⟩,⟨⟨mZ12,f28⟩,⟨f30,f31⟩⟩⟩⟩,⟨⟨⟨⟨f32,f33⟩,⟨f35,f36⟩⟩,⟨⟨mZ20,f50⟩,⟨mZ22,f59⟩⟩⟩,⟨⟨⟨f60,f66⟩,⟨mZ26,mZ27⟩⟩,⟨⟨mZ28,mZ29⟩,⟨f71,⟨mZ31,f75⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ37 : 0 ≤ g + (-4) := by clear * - ge;omega
  have mZ38 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have mZ44 : 0 ≤ (-595)*i + (488)*b + (160)*v + (-56)*k + (-69)*r + (12)*e + (50)*w + (28)*g + (-144)*(g/8) + (-26)*(a/2) + (-28)*tw + (-1) := by clear * - bad;omega
  rcases mode9 with far|near|high
  ·have f29 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
   have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   have f38 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
   have f39 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
   have f40 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
   have f64 := split2Hi79 v
   exact FP2x9x79J1.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 10 (.branch 8 (.leaf g) (.branch 9 (.leaf a) (.leaf ((r-e)/2)))) (.branch 12 (.branch 11 (.leaf (g/8)) (.leaf (g/4))) (.branch 13 (.leaf (a/2)) (.leaf tw))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ5,mZ6⟩,⟨mZ7,mZ9⟩⟩⟩,⟨⟨⟨mZ10,mZ33⟩,⟨mZ34,mZ11⟩⟩,⟨⟨mZ35,mZ12⟩,⟨f29,mZ37⟩⟩⟩⟩,⟨⟨⟨⟨mZ38,f35⟩,⟨f36,f38⟩⟩,⟨⟨f39,f40⟩,⟨mZ20,mZ44⟩⟩⟩,⟨⟨⟨mZ22,mZ45⟩,⟨mZ46,mZ47⟩⟩,⟨⟨mZ48,mZ49⟩,⟨f64,mZ51⟩⟩⟩⟩⟩
  ·have f10 : 0 ≤ i + k := by clear * - ki;omega
   have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f41 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
   have f58 : 0 ≤ (-1)*n + tw + (3) := by clear * - tn near;omega
   have f60 : 0 ≤ e + tw + (-4)*((e+n)/4) := by clear * - tn near;omega
   have f62 : 0 ≤ (-1)*e + (-1)*n + (4)*((e+n)/4) + (3) := by clear * - ii;omega
   have f67 := split2Hi79 ((e+n)/4)
   exact FP2x9x79J2.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf n)) (.branch 11 (.leaf ((r-e)/2)) (.leaf (g/8)))) (.branch 14 (.branch 13 (.leaf (g/4)) (.leaf (a/2))) (.branch 15 (.leaf tw) (.leaf ((e+n)/4)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,mZ7⟩⟩⟩,⟨⟨⟨mZ8,f10⟩,⟨mZ9,mZ10⟩⟩,⟨⟨mZ33,mZ34⟩,⟨mZ11,⟨mZ12,mZ37⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ38,f35⟩,⟨f36,f41⟩⟩,⟨⟨f42,mZ44⟩,⟨f58,⟨f60,f62⟩⟩⟩⟩,⟨⟨⟨mZ28,mZ29⟩,⟨f67,mZ27⟩⟩,⟨⟨mZ61,mZ51⟩,⟨mZ62,⟨mZ26,mZ31⟩⟩⟩⟩⟩⟩
  ·have f2 : 0 ≤ b := by clear * - bn;omega
   have f13 : 0 ≤ z := by clear * - zn;omega
   have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
   have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
   have f33 : 0 ≤ (-1)*z := by clear * - zz;omega
   have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
   have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
   have f50 : 0 ≤ e + (-1)*u + tw + (-4)*((e-u)/4) := by clear * - tc;omega
   have f51 : 0 ≤ e + (-1)*u + (-4)*((e-u)/4) := by clear * - ii;omega
   have f52 : 0 ≤ (-1)*e + u + (4)*((e-u)/4) + (3) := by clear * - ii;omega
   have f58 := split2Hi79 b
   have f59 := split2Hi79 ((r-e)/2)
   have f60 := split2Int79 k (1) (-2) rfl
   have f62 := split2Int79 ((e-u)/4) (-2) (1) rfl
   have f65 := split2Int79 w (6) (-7) rfl
   have f69 := split2Int79 ((r-e)/2) (2) (-3) rfl
   have f72 := split2Int79 (g/4) (2) (-3) rfl
   have f73 := split2Int79 ((r-e)/2) (4) (-5) rfl
   have f74 := split2Int79 ((e-u)/4) (-5) (4) rfl
   have f75 := split2Int79 (g/4) (3) (-4) rfl
   have f76 := split2Int79 (g/8) (1) (-2) rfl
   have f77 := split2Int79 (g/4) (4) (-5) rfl
   have f78 := split2Int79 ((r-e)/2) (6) (-7) rfl
   have f80 := split2Int79 ((r-e)/2) (3) (-4) rfl
   have f82 := split2Int79 k (4) (-5) rfl
   exact FP2x9x79J3.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf z)) (.branch 11 (.leaf u) (.leaf ((r-e)/2)))) (.branch 14 (.branch 13 (.leaf (g/8)) (.leaf (g/4))) (.branch 15 (.leaf (a/2)) (.branch 16 (.leaf tw) (.leaf ((e-u)/4))))))) ⟨⟨⟨⟨⟨mZ0,⟨mZ1,f2⟩⟩,⟨⟨mZ2,mZ3⟩,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,⟨mZ7,mZ9⟩⟩,⟨⟨mZ10,f13⟩,⟨mZ33,mZ34⟩⟩⟩⟩,⟨⟨⟨mZ11,⟨f20,f21⟩⟩,⟨⟨mZ35,mZ12⟩,⟨mZ37,f33⟩⟩⟩,⟨⟨⟨mZ38,f35⟩,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,mZ44⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ22,⟨f50,f51⟩⟩,⟨⟨f52,mZ49⟩,⟨mZ61,f58⟩⟩⟩,⟨⟨f59,⟨f60,mZ29⟩⟩,⟨⟨f62,mZ51⟩,⟨mZ45,f65⟩⟩⟩⟩,⟨⟨⟨mZ46,⟨mZ28,mZ48⟩⟩,⟨⟨f69,mZ47⟩,⟨mZ62,f72⟩⟩⟩,⟨⟨⟨f73,f74⟩,⟨f75,f76⟩⟩,⟨⟨f77,f78⟩,⟨f80,f82⟩⟩⟩⟩⟩⟩

namespace FP2x9x79E0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 19 (s2B 9 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2R 2))) (s2B 6 (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)) (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 10)))))) (s2B 14 (s2B 11 (s2B 10 (s2R 4) (s2H (s2X (s2V 0) 3))) (s2B 12 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2B 13 (s2R 8) (s2H (s2Z (s2Y (s2K 7) 8 11) 4))))) (s2B 16 (s2B 15 (s2H (s2Z (s2Y (s2K 8) 2 12) 1)) (s2U (s2Y (s2X (s2M 2 0) 4) (-2) 6) (s2X (s2J (s2J (s2X (s2V 0) 4) 5) 6) 7))) (s2B 17 (s2R 7) (s2B 18 (s2H (s2K 7)) (s2H (s2J (s2X (s2V 0) 4) 6))))))) (s2B 28 (s2B 23 (s2B 21 (s2B 20 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2U (s2K 2) (s2K 6))) (s2B 22 (s2L (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2K 6) (s2Q (s2Z (s2V 6) (-2))))))) (s2U (s2K 2) (s2Z (s2V 8) (-1))))) (s2B 25 (s2B 24 (s2H (s2X (s2V 0) 9)) (s2L (s2D (s2Z (s2K 3) (-1)) (s2D (s2Z (s2V 3) (-1)) (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2Z (s2V 6) (-1)) (s2D (s2Z (s2K 6) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 9) (-2)))))))))))) (s2B 26 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-597) 0) 152 1) 495 2) (-104) 3) (-224) 4) 260 5) 188 6) 52 7) (-70) 9) (-1008) 11) (-92) 12) (-52) 13) (-1))) (s2B 27 (s2H (s2Z (s2V 13) 2)) (s2H (s2Z (s2Y (s2X (s2J (s2J (s2V 3) 4) 5) 6) 4 14) 3)))))) (s2B 33 (s2B 30 (s2B 29 (s2H (s2Y (s2X (s2J (s2X (s2X (s2K 3) 4) 5) 6) 13) (-4) 14)) (s2I 11)) (s2B 31 (s2I 10) (s2B 32 (s2G 3) (s2G 0)))) (s2B 35 (s2B 34 (s2I 12) (s2I 14)) (s2B 36 (s2I 3) (s2B 37 (s2G 5) (s2G 10)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2ba (p2aQ (p2bD 0xfc08d) (p2aY (p2bB 0xd01006) (p2a6 (p2aX (p2a7 (.c 132227 0x1daa) (p2a7 (p2bF 0x198) (p2a7 (p2aV (p2bE 0x3204c) (p2aT (.c 263302 0xc400c8305) (.c 1610639 0xcfe2de36d09bf8fbf867900c098222e830067afb8937f8e01cc0))) (p2a7 (.c 1336206 0x9010f9fbeb30000df8117732b46d02ef103a402232) (p2a7 (.c 263302 0x816307c02) (p2a7 (.c 1336207 0x1bf8fbeb30000bb8116dee9ccad1b4467937e63425e10e8) (p2a7 (p2bF 0x1d8) (p2aV (p2bE 0x3204c) (.c 1336206 0x16e50f86fe3efacc000117b352ee8df98c90088c600))))))))) (p2a9 (.c 1336207 0x10fc6fe3efacc001117732b46d02ee8df98c640496232) (.step 15 (p2aU (p2bu 0x339175303c7df4cc000c512065ee966374168ad340f8979) (p2aU (.c 1741710 0x3f2047b9fbfd67c00e222f92ff5e7c60016f1b780f77103f8e11) (p2aU (.c 1336207 0x67a5da5bf8fbeb300044592ee5ee9ccad1b4cdf98d0979) (.c 1606542 0x6d1bcfa9b0021d113deb9b129f8891890d2430b9280af41)))) (p2bu 0x6722ea6387df4cc000c537ba4ef92ee168ad34628d0979)))) (.step 15 (p2aV (p2bE 0x3204c) (p2aU (.c 1340302 0x5b1ce103c7df4cc000c512065ee966375903e25e0ba8) (p2aU (.c 1340045 0x2d9ce7efccc003149035eeaccdd008d03804c9785d4) (p2aU (p2bf (.c 1340557 0x10395b0e70fdf26600018a37ba05dc199d19c9781750) (p2aT (.c 1340047 0x15759f96d51f3efb9c33000c5291d7bab3008d47806c978bb4) (.c 1344143 0x6785b3361579f7c33400514c397ba9980475662c013970bb4))) (.c 1340045 0x5b39cfdf9980062940eb4b59937e02340ec844bd))))) (p2aV (p2bE 0x3204c) (p2bf (.c 1340557 0x10395b0e70fdf26600018a37ba05dc199d19c9781750) (p2aT (p2bu 0xab967e2d9470fbe73833000314dee955e523e46c4bc520) (.c 1344399 0xcf05b19b0470fbe0cc800514dee9bb18762318b4970ee0)))))))) (.step 15 (p2bc (p2aQ (p2bD 0xfc08d) (p2aP (p2bB 0xc4b006) (p2bu 0x26f00ffefa6600062823d8cc6182d15a0cc89b9ce98c0868))) (p2aQ (p2bD 0xfc08d) (p2aP (p2bB 0xc4b006) (p2bb (.c 1340047 0x26f00ffdf998006285a51ecccc30b53344ddce009e30434) (.c 1335951 0x1bf807fefd980088b2d243ecd5ab346fd8ca3d863916c))))) (p2bc (p2aQ (p2bD 0xfc08d) (p2aP (p2bB 0xc4b006) (p2aV (p2bE 0x3204c) (.c 1340302 0x2beed9fdf4cc000c5047b0bb921ed995714698c0868)))) (p2aQ (p2bD 0xfc08d) (p2bb (p2aP (p2bB 0xc4b006) (.c 1340047 0xaf807fefccc003142d28f62ee90f16a66ab946009e30434)) (p2aP (p2bB 0xc4b006) (.c 1335951 0x1bf807fefd980088b2d243ecd5ab346fd8ca3d863916c)))))))
  h (by decide +kernel)
end FP2x9x79E0
namespace FP2x9x79E1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 27 (s2B 13 (s2B 6 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 4 (s2R 2) (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)))) (s2B 9 (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 12)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 12)))) (s2B 11 (s2B 10 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8)) (s2B 12 (s2R 9) (s2H (s2Y (s2V 7) (-4) 14)))))) (s2B 20 (s2B 16 (s2B 14 (s2H (s2Y (s2K 7) 4 14)) (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 13) 4)) (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)))) (s2B 18 (s2B 17 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2H (s2Z (s2Y (s2K 8) 2 15) 1))) (s2B 19 (s2L (s2D (s2J (s2X (s2V 0) 4) 6) (s2D (s2Y (s2Y (s2J (s2X (s2M 2 0) 4) 5) (-2) 6) 2 7) (s2Q (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 10 0) 8 4) (-4) 5) (-10) 6) 8 7) 4))))) (s2H (s2Z (s2V 7) (-4)))))) (s2B 23 (s2B 21 (s2H (s2K 9)) (s2B 22 (s2H (s2X (s2K 2) 5)) (s2P 4 7))) (s2B 25 (s2B 24 (s2U (s2Y (s2X (s2V 4) 6) (-2) 7) (s2Y (s2X (s2V 0) 4) (-2) 7)) (s2U (s2J (s2X (s2V 0) 4) 6) (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8))) (s2B 26 (s2U (s2J (s2X (s2V 0) 4) 6) (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2U (s2K 2) (s2Z (s2V 8) (-1)))))))) (s2B 40 (s2B 33 (s2B 30 (s2B 28 (s2U (s2K 2) (s2Z (s2K 8) 1)) (s2B 29 (s2H (s2X (s2V 0) 11)) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-2))))))))))) (s2B 31 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-3))))))))) (s2B 32 (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 11) (-2)))))))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-597) 0) 152 1) 495 2) (-104) 3) (-224) 4) 46 5) 188 6) 52 7) (-70) 11) (-1008) 13) (-92) 15) (-52) 16) (-1)))))) (s2B 36 (s2B 34 (s2H (s2Z (s2V 16) 2)) (s2B 35 (s2H (s2Y (s2X (s2J (s2V 5) 10) 16) (-4) 17)) (s2H (s2Y (s2J (s2V 5) 10) (-4) 17)))) (s2B 38 (s2B 37 (s2H (s2Z (s2Y (s2X (s2K 5) 10) 4 17) 3)) (s2I 15)) (s2B 39 (s2F 3 2 (-3)) (s2F 6 4 (-5)))))) (s2B 47 (s2B 43 (s2B 41 (s2F 17 (-2) 1) (s2B 42 (s2F 6 7 (-8)) (s2G 1))) (s2B 45 (s2B 44 (s2F 14 1 (-2)) (s2F 12 2 (-3))) (s2B 46 (s2G 0) (s2F 3 3 (-4))))) (s2B 50 (s2B 48 (s2G 15) (s2B 49 (s2F 6 6 (-7)) (s2F 12 1 (-2)))) (s2B 52 (s2B 51 (s2G 5) (s2F 6 5 (-6))) (s2B 53 (s2G 2) (s2F 3 4 (-5))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aQ (p2bF 0x253) (p2aQ (p2bE 0x6093) (p2aQ (.step 23 (p2aP (p2bE 0x3318a) (p2a3 (.c 1209229 0x2d9b300054c88a4b395631e950e7d46600ff185a0) (p2a7 (.c 1209229 0x2d9b300054c88a6b385631e950e7d46600ff185a0) (p2aW (.c 1344398 0xb96324e6c008a24344c906c4ad62490979c83b66e8462) (p2a8 (p2a6 (p2bF 0x5d) (p2a6 (p2bg (.c 1340302 0x8dace8cc0002ed30e44535a286c3dd27dcad2fa019c979) (p2bi (p2bz 0x50da279800048d3208b72147aa091211f733007e639) (p2bi (p2by 0x4d007ecc00057ea29ad15cc252a60b4bea3347c5631) (p2be (.c 656520 0xf926d6c73053c92093) p2an)))) (p2a6 (.c 1340305 0x19fbce4cc0001eb2da445348e66b87ba3386d15a39c3e806725e1768) (p2a6 (p2a4 (p2bi (.c 1209233 0xcfde72660001f8ed2229113f74670da13585a39c3e80674bc400) (p2bi (p2be (.c 398472 0x82f218e580a57) (p2bx 0xfa015d98000d62aa88a4f4e3d5881697d4660f9b18480)) (p2be (.c 803976 0x9047c90e8e4b6005237) p2an))) (p2bg (.c 1340302 0x176b236b3a3300050e44535a286c3dd27dcad2fa019c979) (p2bi (.c 1205390 0x12350df300002034c8116720a3d28242d11f6999cc71) (p2bi (.c 1209486 0x330e69d980009f108a35a15cc23d2a605a2fa4667c61) (p2a0 (p2be (.c 656520 0xf926d6c73053c92093) (.c 1209232 0xb48c5c59e027b3000588229ad28f50805a5f42c9b3062f631)) (.c 1209487 0x1691d7e598000a5108a35a162c23d21005a2fa1d62667c61)))))) (p2a2 (p2bd (.c 263306 0x405ccb051081245) (.c 1209229 0xb610f80cecc0004515acdfa94e7d45dec02118a00)) (p2bk (.c 1340558 0x46c73b19800022861ca2d0a1b07ba27dc568beb09783790) (p2bi (.c 1209486 0x50e888d9800022869944828f4a090482fa4667c609e0) (p2bi (.c 1209486 0xc873b19800022879145a15cc3dd2a605a2fac4bc2290) (p2a0 (p2a4 (p2be (.c 656520 0x49241e1fd1d010ea77) (.c 1209232 0x18b8b3c04f66000228e245a51ea100b4be8593660c5ec60fa8)) (.c 1614990 0x81c0bd5b40c002015d0cba50e50e1a09aa88f601180728a7565ee1)) (.c 1209487 0x35f96600008a194516858b08f4840168be8758999f181f50)))))))))) (.c 1340049 0x8de9ebac866402aaa45003d69fe1eebb4ad046dfa88d809c978bb4)))))) (p2a7 (p2by 0xcc001532229a1e2b8c7a5f32b4be9ad06600ff182e0) (p2bi (p2by 0xcc001532229ad059cc7a6ab1641697d46600ff18000) (p2bi (p2bz 0x198004f3822dda0e09794d562c0b48fb99a564639) (p2bz 0x19800517822dda0c5986ccc6080b48fb99a204639))))) (p2aQ (p2a3 (.step 23 (p2aS (p2by 0x660009684508f4ace559a865697d4664b53185a0) p2aO) (p2by 0x1980025a11490f35c63d2f995a5f51995333182e0)) (p2a5 p2aL (p2a6 (p2a7 (p2aS (p2bx 0xb601fd980028411423d2501399cc5697d4660b5b18710) p2aO) (p2aS (p2a0 (p2a2 (p2bt 0x21ba2cea3804f660000dfa8a6b59697d022646c21b9204485a0) (p2bg (p2bt 0x86eb3947123601fb300006fd4507ba96b2d2fa04510de25e1768) (p2bi (p2bv 0x8f2b3807f980064588f55ab0d8b48fb089e656a18e000) (p2bi (.c 1606799 0x338a2de231b733000037c48a01499169443605a27d0116e29052e1) (.c 1741967 0x21228ffc46b176780060b18a2e0347c96e543016e2fb808ff3251c4291))))) (p2bi (p2bu 0xa1e027b300056422823d2ad8b385a5f44a1a664b53185a0) (p2bi (p2bx 0xe9c04f66000e2847a968b82d602d2fa3d0999004c60b48) (p2bx 0xd7c04f66000e2847a968b16c402d2fa3ac999094c60b48)))) p2aO)) (p2a6 (p2a7 (p2bx 0x2d807f660003213082291404e67315a5f51982d38f5631) (p2aW (.c 1049487 0x5b015ece198000b4915969df59a4b53ec8d05b120849) (p2bg (p2bu 0xfbc03f236b3a3300014bd4535a2440cdb5a5f54fbb4828979) (p2bi (p2bz 0x50c03fcc00094490045b916091691f7332b463d4639) (p2bi (p2by 0x4d007ecc00057ea29ad15cc252a60b4bea3347c5631) (p2a0 (p2be (.c 1737616 0x215c575e4b014029360047a2712b4e112417982badcd0885686c1412c9) (.c 1209232 0x18b8b3c04f6600022f514d692ee8402d2fa164d98316f11631)) (p2bx 0xd7c04f660003a7514d68b16c402d2fa3ac9990918f5631))))))) (p2a6 (p2bF 0x5d) (p2a6 (p2be (p2bi (.c 1471375 0xbcf015d980003a75148d2eb95845b0b4bea3315e70c8648f5631) (p2bi (p2aS (p2a4 (p2bx 0x15037602bb30000dfa8a11e958ef304e42d2fa8cc772e31) (p2a1 (.c 1049742 0x822638330000952450d416734912907702d27d4339) (p2aW (p2bv 0xb7d19c3f330002d222eac69f73691f7177169c8125b) (p2by 0x26bb3a33000134a286ba4f95107e5b41697d00ce979)))) p2aO) (p2bj (p2a4 (.c 803976 0xd24823e4964b6005237) (p2a1 (p2a7 (.c 1209486 0x29945f4b1a1980002c8a2895816728f454315a2fa4669) (.c 1209486 0x9452312c686600038a35a162c23d1d601005a2fa4669)) (p2aW (p2bv 0xb7d19c3f330002d222eac69f73691f7177169c8125b) (p2a7 (.c 1209486 0xa652d2d980002c8a2895816728f454315a2fa4667c61) (p2bg (p2bx 0x4823ef776b46d67466000e29ad1221eeb5a5f55f7c979) (.c 656776 0x597e24c8e3029e248123)))))) (p2aS (p2a7 (p2by 0x660002c94508f4ab059e2865697d4664b53185a0) (p2a0 (p2a2 (p2bu 0x1ad104d18b019d9800010514d232d2fa84b42099b0400480) (p2bg (p2bt 0x37e21bace51c48d807ecc001c507ba96b2d2fa04510de25e1768) (.c 1606544 0x499e78bb84f7c8e8c03f6700138b03dda5b54a05b2fb027bd3b512f9))) (.c 263558 0x10741210006))) (p2bF 0xdb))))) (p2a7 (p2bx 0x15f015d980005a514d0f51e9922b4bea330ae2f4cc60868) (p2a0 (p2bi (.c 1209232 0x16788e013d980038a6b490b5641697d0226cc167698ac614d8) (p2bi (.c 1209232 0x1c18d7c04f66000e29ad26fd2c05a5f4359b30705be2c60f38) (.c 1209232 0x18b8b3c04f66000e29ad25dd0805a5f42c9b3062de22c61178))) (p2aS (p2bi (p2bu 0xa1e027b3000164a2823d2ad8b385a5f44a1a664b53185a0) (p2bi (.c 1209487 0xe7e598000008a2823d25616ecd68168be8798999f181650) (p2bx 0xd7c04f66000e2847a968b16c402d2fa3ac999094c60b48))) (p2bF 0xdb))))) (p2be (p2bd (p2bE 0x312d1) (p2a7 (p2by 0x16c037b3000114559ab059e2873ea3325a31eac61bf8) (p2a2 (.c 1209486 0x2d86d821fc6600008a858c9f74fa45dc1692010461400) (p2aS (p2bk (p2by 0x16c17716c33806766000229fbb1634fbcfaab592f1bc8) (p2bi (p2by 0x28608806f66000229c7a922c121217d4664b53184f0) (p2bi (p2by 0x3f0b619c53f015d980008a7eec58dfd3fad3d52f0c08) (p2bj (.c 1475470 0x46728062dc33c73bc0576700108b37bb88ced60fed99de92f9) (p2a0 (.c 1614736 0x6860c375039523c04f40c0040574e6aa8e551180e529d42914c35af705ea8) (.c 263558 0x10741210006)))))) p2aO)))) (p2a7 (p2bx 0x57c05766000228ad443d291922b4bea330ae6f4ac61c18) (p2bi (p2bx 0xa1c05766000228884485ccb102d2fa8cc1436aaac619c8) (p2bi (p2bx 0x1d3015d980008acb4758732580b4bea330e86aaac61a58) (p2aS (.c 1049487 0xd7015ccc000457788b4ac8614100b53ec330d798c7d0) p2aO))))))))))) (p2aQ (p2a7 (p2by 0x198002d2c45343cd7250cad2fa6b41992d18f5631) (p2a5 p2aL (p2aW (.c 1049487 0x5b015ece198004b4115969df59a4b53ec8d05b120849) (p2bg (p2bu 0xfbc03f236b3a3300054bc4535a2440cdb5a5f54fbb4828979) (p2bi (p2bz 0x50c03fcc00298c116ed144df71691f7332b463d4639) (p2bi (p2by 0x4d007ecc00157e229ad15cc252a60b4bea3347c5631) (p2a0 (p2be (.c 1737616 0x215c575e4b014029360047a2712b4e112417982badcd0885686c1412c9) (.c 1209232 0x18b8b3c04f66000a2f114d692ee8402d2fa164d98316f11631)) (p2bx 0xd7c04f66000ba7114d68b16c402d2fa3ac9990918f5631)))))))) (p2aY (p2bF 0x293) (p2aY (p2bE 0x7093) (p2aY (p2a7 (p2by 0x3300034c88a8879ae11e950cad2fa6b419803fc60cc8) (p2aW (p2bz 0x59e66000da045cb461b4fb9b48fb88dd244920a08) (.step 51 (.c 1340558 0x46f33919800061c84522d0a1b07ba27dc568beb09783790) (p2bd (.c 1340558 0x2866fbf59800054c8452253182608f4d2997d2333e302a90) (p2a2 (.c 1209229 0xb610f80cecc000ad08acdfa94e7d45dec02118a00) (p2bk (.c 1340557 0x5dc2d833b19800061c84531bf07ba294d3eb09783790) (p2bi (.c 1209486 0x50c08b59800069908a44828f4a090482fa4667c609e0) (p2bi (.c 1479821 0xf822609bb136001069641a26ba82e64a523bcb38e05c50) (p2a0 (p2a4 (p2be (.c 656519 0x24921fd5b9cc14f7) (.c 1209232 0x18b8b3c04f660007104545a51ea100b4be8593660c5ec60fa8)) (.c 1340302 0x21980becc0014545a262d6b0100b4bea3321228f5631)) (.c 1209487 0x35f966000194422916858b08f4840168be8758999f181f50)))))))))) (p2aY (p2a3 (p2bh (p2by 0x11e812ecc000ad08a687aae4a195a5f51992d4c60cc8) (p2a5 p2aL (.step 53 (p2bv 0x43e3655bf80ff980036811601fac64933691f71770dfd8c600) (p2aZ (.c 1340559 0x19c6dfe4bbab30000ad045396319215a2fa537e69e489785f30) (p2a8 (.c 1209233 0xcfc232ce4cc000ad08a747bf74670922b47387d007fb4c4bc740) (.c 1340305 0x137019ccf8468cc400ad08a655dbdd324568331fa4cd250c25e1108)))))) (p2a4 (p2a5 p2aL (p2a7 (p2bh (p2bx 0x23d56c03fb30003082299404e67315a5f51982d6c60b78) (.step 53 (p2bv 0x43e3655bf80ff980036811601fac64933691f71770dfd8c600) (p2aZ (.c 1340559 0x19c6dfe4bbab30000ad045396319215a2fa537e69e489785f30) (p2a8 (.c 1209233 0xcfc232ce4cc000ad08a947af74670922b47387d007fb4c4bc740) (.c 1340305 0x26e03399f08d1988015a1150abc922b4198fd2669845eea25e2ff8))))) (p2aW (p2bv 0x5b80af25ccc001e008b65129aa0d3691f718d16a4b22e2) (p2aS (.step 51 (p2bx 0x46cdb00af9d1980028a3eea5a2dfa66cad2faab592f1bc8) (p2bd (p2bx 0xe636c73701bd980028a31ea7dceb71f75f51982d6c61548) (p2a2 (p2by 0x5b1b610f80cecc00145658d3ef3ea2ee16a402118a00) (p2bk (p2by 0x16c17716c33806766000a28fbb1634fbcfaab592f1bc8) (p2bi (p2by 0x28608806f66000a28c7a922c121217d4664b53184f0) (p2bi (.c 1479821 0x3e089826ec4d8004268869652ea04f8a523bcb38e05c50) (p2a0 (p2be (.c 1471376 0x1a19ce1c80b1c747809ecc0014513dd4b55b82d2fa0747458e8979) (.c 1209232 0x18b8b3c04f66000a28e225a4bba100b4be8593660c5ec60fa8)) (p2bx 0xd7c04f66000a28c7a968b16c402d2fa3ac999094c60fa8)))))))) (p2bh (p2bx 0xf755b00af9d1980028a28da5dcdb69f8ad2faab592f1bc8) p2am))))) (p2a7 (p2by 0x1bf80becc000d908a6ac1678a195a5f51992d18f5631) (p2bi (p2by 0x1eb80becc000ad08ad5c94308785a5f51992d18f5631) (p2bi (.c 1340302 0x21980becc0014545a2705740580b4bea3320028f5631) (.c 1340302 0x21980becc0014545a262d6b0100b4bea3321228f5631)))))) (p2aY (p2a7 (p2by 0x198001f5c45443cd7250cad2fa6b41992d18f5631) (p2bi (.c 1340302 0x19800186622a2d12ce8a18b20b4bea3325a28f5631) (p2bi (.c 1340302 0x3300030cc4545a2705740580b4bea3320028f5631) (.c 1340302 0x3300030cc4545a262d6b0100b4bea3321228f5631)))) (p2a7 (p2aR (p2by 0x1980018a71e943cd7250cad2fa6b41992d4c60cc8) (p2a5 p2aL (p2bx 0x57c07f66000629ad143d291922b4bea330ae6f4ac61c18))) (p2aR (p2a5 p2aL (p2a2 (.c 1049487 0x5b5660339980028b4b4efacd25a9f64682d890424500) (p2bi (p2bx 0xb659c033b3000314fdd2111f82da1697d3502b592f1058) (p2bi (.c 1209486 0xcec6600018a3eac56858d03014c08c05a2fac4bc25d0) (.c 1606798 0x81f820700408aece5d23ca130d81a85ec08c0e5113af0bde0bd50))))) (p2bh (p2a5 p2aL (p2a2 (.c 1049487 0x5b5660339980028b4b4efacd25a9f64682d890424500) (p2bi (p2bx 0xf755b2ce019d980018a6a04223f05b42d2faab592f1058) (p2bi (.c 1209486 0xead73b19800062956858d03014c08c05a2fac4bc25d0) (.c 1606798 0x25d2a40fc10380204576bca130d81a85ec08c0e5113af0bde0bd50))))) (p2a5 p2aL (p2aS (p2bF 0x61b) p2am)))))))))))))))
  h (by decide +kernel)
end FP2x9x79E1
namespace FP2x9x79E2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 17 (s2B 8 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2R 2))) (s2B 6 (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)) (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 11))))) (s2B 12 (s2B 10 (s2B 9 (s2H (s2Y (s2J (s2V 4) 5) (-2) 11)) (s2R 4)) (s2B 11 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 14 (s2B 13 (s2H (s2Z (s2Y (s2K 7) 8 12) 4)) (s2H (s2Z (s2Y (s2K 8) 2 13) 1))) (s2B 15 (s2H (s2Z (s2V 7) (-4))) (s2B 16 (s2H (s2X (s2K 2) 5)) (s2H (s2J (s2X (s2K 3) 4) 6))))))) (s2B 25 (s2B 21 (s2B 19 (s2B 18 (s2H (s2X (s2J (s2V 3) 4) 6)) (s2U (s2X (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8) 9) (s2Y (s2Y (s2X (s2V 0) 4) (-2) 7) 2 9))) (s2B 20 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2U (s2K 2) (s2Z (s2V 8) (-1))))) (s2B 23 (s2B 22 (s2H (s2X (s2V 0) 10)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-597) 0) 152 1) 495 2) (-104) 3) (-224) 4) 46 5) 188 6) 52 7) (-70) 10) (-1008) 12) (-92) 13) (-52) 14) (-1)))) (s2B 24 (s2H (s2Z (s2X (s2K 9) 14) 3)) (s2H (s2Y (s2X (s2V 5) 14) (-4) 15))))) (s2B 29 (s2B 27 (s2B 26 (s2H (s2Z (s2Y (s2J (s2K 5) 9) 4 15) 3)) (s2I 11)) (s2B 28 (s2G 0) (s2G 11))) (s2B 31 (s2B 30 (s2G 5) (s2G 3)) (s2B 32 (s2I 13) (s2B 33 (s2G 15) (s2I 3)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2bi (p2aR (p2bB 0xc01006) (p2ba (.c 1344144 0x89e9b004344b609b2bbd8564485e624b15780222401b6f0da4) (.c 1344143 0x9b004344c589b2bbd8564485e624b157803e24b626f110c))) (p2aS (.step 28 (p2aQ (p2aY (p2a6 (p2bE 0x3104b) (p2aX (.c 398216 0x3dc0361d825) (.c 1311630 0x19f85bc278187867900c22f10029397dcbdc27e00fc700fe8))) (.c 1340047 0x12390e402ecc001151925dc7ba7d0b47d0b489007c978ae4)) (p2aR (p2bB 0xc01006) (p2aY (.c 263305 0x20060606044c02) (p2ba (p2bw 0x91da6598000459f74322bb93ec5a07d8b48918d12f15c8) (.c 132228 0xc2c06))))) (p2bb (.c 1344400 0x283c9b0020d108414d143e2dc17988905e62241239507a8c1ce8) (.c 1344400 0x283c9b0020d108914d143e2dc17988905e65239506e10a8c2538))) (p2aV (p2aQ (.c 1074063 0xa3bb46c3cc00045a646317d8b41f62d0978a1d70b) (p2aR (p2bB 0xc01006) (p2bw 0x342d05561acc00022d322a09f62d03ec5a0a695862b20e2))) (p2bu 0x48f74bb660002291912ee7e82d0fa0b44492d17ba8979))))
  h (by decide +kernel)
end FP2x9x79E2
namespace FP2x9x79E3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 30 (s2B 15 (s2B 7 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 5 (s2B 4 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1))) (s2B 6 (s2R 5) (s2H (s2Z (s2K 5) 1))))) (s2B 11 (s2B 9 (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 12)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 12))) (s2B 10 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 13 (s2B 12 (s2R 9) (s2H (s2Y (s2V 7) (-4) 14))) (s2B 14 (s2H (s2Y (s2K 7) 4 14)) (s2H (s2Z (s2Y (s2K 7) 8 13) 4)))))) (s2B 22 (s2B 18 (s2B 16 (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)) (s2B 17 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2H (s2Y (s2V 8) (-2) 15)))) (s2B 20 (s2B 19 (s2H (s2Z (s2Y (s2K 8) 2 15) 1)) (s2H (s2Z (s2V 7) (-4)))) (s2B 21 (s2H (s2K 9)) (s2H (s2X (s2K 2) 5))))) (s2B 26 (s2B 24 (s2B 23 (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8))) (s2B 25 (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2)))) (s2B 28 (s2B 27 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2U (s2K 2) (s2Z (s2K 8) 1))) (s2B 29 (s2H (s2X (s2V 0) 11)) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-2)))))))))))))) (s2B 45 (s2B 37 (s2B 33 (s2B 31 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2K 8) (s2Q (s2Z (s2V 11) (-2))))))))) (s2B 32 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 11) (-3))))))))) (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 11) (-2)))))))))) (s2B 35 (s2B 34 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-597) 0) 152 1) 495 2) (-104) 3) (-224) 4) 46 5) 188 6) 52 7) (-70) 11) (-1008) 13) (-92) 15) (-52) 16) (-1))) (s2H (s2Z (s2V 16) 2))) (s2B 36 (s2H (s2Y (s2X (s2J (s2V 5) 10) 16) (-4) 17)) (s2H (s2Y (s2J (s2V 5) 10) (-4) 17))))) (s2B 41 (s2B 39 (s2B 38 (s2H (s2Z (s2Y (s2X (s2K 5) 10) 4 17) 3)) (s2F 12 2 (-3))) (s2B 40 (s2I 15) (s2F 12 1 (-2)))) (s2B 43 (s2B 42 (s2F 3 2 (-3)) (s2F 17 (-2) 1)) (s2B 44 (s2F 14 1 (-2)) (s2F 6 7 (-8)))))) (s2B 52 (s2B 48 (s2B 46 (s2G 0) (s2B 47 (s2F 3 3 (-4)) (s2G 15))) (s2B 50 (s2B 49 (s2F 6 6 (-7)) (s2G 5)) (s2B 51 (s2G 1) (s2G 12)))) (s2B 56 (s2B 54 (s2B 53 (s2F 3 1 (-2)) (s2F 6 5 (-6))) (s2B 55 (s2G 13) (s2F 14 2 (-3)))) (s2B 58 (s2B 57 (s2F 17 (-5) 4) (s2F 12 4 (-5))) (s2B 59 (s2F 14 3 (-4)) (s2F 12 3 (-4))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aW (p2aQ (p2bF 0x253) (p2aQ (.c 398471 0x15010a814093) (p2aQ (p2aZ (p2bE 0x341ca) (p2a8 (.c 398473 0x2e95010a80948093) (p2bg (.c 1475471 0xb962c4c64a4d801268a121c98121979c41d0b1291d4a6e8462) (p2a1 (p2a0 (p2aX (p2bF 0x9d) (p2aX (p2be (p2bt 0x46c471ce10deb30000bb521d115168bdd4b4fe81144378979) (.c 525449 0x40f478130b35324043)) (p2aX (.c 1475475 0xfef067e66bd3391980007a9a2a12393dd0ce25a4ce0fa07f7135d5b1cb81768) (p2aX (p2a4 (.c 668808 0x868d60b0c0a0aad17) (p2be (p2bu 0x176825ab38413acc00008245e22a2417ba969fd54138979) (.c 525449 0x40f478130b35324043))) (p2a2 (p2bd (.c 398221 0x80bc397400de20883492d) (p2by 0x16c21fbbfd66000228067929f51770dfa58cc02118a00)) (p2bk (p2bt 0x46ce728e50deb300011490ed5a2f752d3fa04510de25e1bc8) (.c 1471376 0x25d39caebe0abb660002291c0bb02b44f752d3fa05d76aa8979))))))) (.c 394378 0x3a5848044910488043)) (.c 1344402 0x96e3f836c0449880cc400e4584542417ba8906585f4a589b5a5c1768))))) (p2aQ (p2aX (p2a8 (.c 668809 0x8ea0c0a0aad10c18083) (p2aS (p2a0 (p2a2 (p2bt 0x16751ca1bd660000dfb8a8b5169fd022646c21b9204485a0) (p2be (p2bt 0x19c48d88e50deb300006fdc507bad6a2d3fa04510de25e1768) (.c 1471376 0xce23a227be3b366000249c503dd32856a2d3fa04f74ea8979))) p2aB) p2aO)) (p2aX (p2a8 (.c 668809 0x8ea0c0a0aad10c18083) (p2a0 (p2bg (p2bu 0x316209d660002410808a891169fd425a104a35a760801) (p2be (p2bt 0x46c471ce10deb3000142dc545a26fd2d3fa04510db43a8979) (.c 1741712 0x2c04575e402442bb4d80091a254f144a224ef20575b4d0885686c152c1))) p2aB)) (p2aX (p2bF 0x9d) (p2aX (p2a5 (p2a4 (.c 668808 0xc3868d6180a0aad17) (p2a8 p2aD (p2bj (p2a0 (.c 1209232 0x31a5ee6cf58bd660012291115a2bba5a7f42c9b3062de24) p2aB) (p2bg (.c 1475471 0x354023a7385b5330000df3455b1235b05a6fa85b60b4d1d4603b) (p2a0 (p2be (p2bu 0x117b5da096ace104eb3000020e2a2417ba969fd54138979) (.c 525449 0x1440f47c0b35324043)) (.c 668810 0x316f48d6180a2691128083)))))) (p2a8 (.c 668809 0x8de180a0aad10c18083) (p2aS (p2a0 (p2a2 (p2bu 0x35a8c5d827598000107151222d3fa84b42099b0400480) (p2be (p2bt 0x6fd671236239437acc0024507bad6a2d3fa04510de25e1768) (.c 1471376 0x9259c47444f7c766cc0024503dd32856a2d3fa04f74ea8979))) (.c 668810 0x2f48d6180a269110c18083)) p2aN))) (p2a5 (p2bd (p2bE 0x31292) (p2a8 p2aD (p2a2 (p2by 0x16c21fbbfd66000228067929f51770dfa58cc02118a00) (p2bk (.c 1180558 0x4f02ec16c19eefe8cc000114057f7124c3ed6fe4b8de0) (p2a0 (.c 1471375 0x7ba08045b0ce519f083db3000115ac19eeefa0467441e8979) p2aB))))) (p2a8 (.c 668809 0x8ea0c0a0aad10c18083) (p2aS (p2a0 (.c 1209232 0x5ded9eb17acc0004548f49115a8b4fe8593660c5ec60fa8) p2aB) p2aO))))))) (p2aQ (p2a8 (p2a5 p2aD (.step 51 p2aE (p2aZ (p2bE 0x341ca) (p2aY (p2bF 0x293) (p2aY (p2bB 0x852548) (p2aY (p2bF 0x49e) (p2aY (.c 668809 0x8e6100a0aad10c18083) (p2aY (p2bj (p2a0 (p2bt 0x2cf8c609cee2f76d19800221e29188a843c047fa062db3059ed1ec) p2aC) (p2bh (.c 1471374 0xb3e481c057b68cc0024551bf48273e98df83374b45624745b) (p2a1 (p2a0 (.c 1471379 0x135e552eff7833f56c73933000448e1b2c45424759d3387d03fb89aecf750979) p2aC) (p2a0 (.c 1344403 0x26c2679d15c5e33c96cccc400a1c36584548763317d0c513324cedeea971) p2aC)))) (p2bj (p2a0 (p2bt 0xc5c6302ef567808ecc0014509f6c88ad45a7f42c9b30316d1ec) p2aC) (p2a1 (p2a0 (p2bg (.c 398220 0x401670ac021c8500d46b) (p2bk (.c 1344398 0xdfcd885db338ada198001228757013d251f577cdeea971) (.c 1606544 0x31dcc0796703c3d330002454bb12d42d37d0301d1e189711eea971))) p2aC) (.c 1614738 0xed7011e73ea6f241c16b10189e909cfd024df100246731dc4a731a943b53bc09811))))))))))) (p2a0 (p2bg (p2bt 0x4712ce21bd66000ed04545a8b4fe811323610da37e640891) (p2be (p2bt 0x46c471ce10deb3000742c4545a26fd2d3fa04510db43a8979) (.c 1741712 0x2c04575e402442bb4d80091a254f144a224ef20575b4d0885686c152c1))) (p2bl p2aM (p2bu 0x3ef80fe7ddb30007b0229943264d6803f8e0cc7e81574b44e31)))) (p2a8 (p2a6 (p2bF 0x2d3) (p2a6 (.c 398471 0x15810a814093) (p2a6 (.c 398473 0x2e15810a80948093) (p2a6 (p2a4 (.c 668808 0x848e2140a0aad10c6) (p2a5 p2aD (.step 51 p2aE (p2bj (p2a0 (p2bt 0xc5c6302eee7d959e023b3000714c88ad45a7f42c9b30316d1ec) p2aC) (p2a1 (p2a0 (p2bg (.c 398220 0x401670ac021c8500d46b) (p2bk (p2bu 0xdfc96305dd75779d9980015a314027c905a7f54dfb7ba8979) (.c 1606544 0x31dcc0796703c3d330003453bb12d42d37d0301d1e189711eea971))) p2aC) (.c 1614738 0x1daf673ea73f50705ac40614dc5e95024df105046731dc4a731a943b53bc09811)))))) (p2a6 (p2a5 p2aD (.step 51 p2aE (p2a0 (p2bh (p2bu 0xc7881e4d580eecc0009193155198105a7f4c4812f081e703) (.step 53 (.c 1340559 0x5dc3381bf8963e660001eae3153240b47f46b426fcdee912f1) (p2bj (.c 1745808 0x40e061b8bdc3435523c04740c0041946caba64689ca8729cea148a61a69aac) (p2a1 (p2bg (.c 398220 0x401670ac021c8500d46b) (p2bk (p2bt 0x10dc9bf046e471ceccc000f5731556a2d3fa04510db7ba8979) (.c 1606544 0x31dcc0796703c3d330003453bb12d42d37d0301d1e189711eea971))) (.c 1209235 0x9a33b807f1c37faec19880191cc555a8b4778fd0223bc758276df12b1))))) p2aC))) (p2bg (p2a4 (.c 262795 0x1003d1023920230102c2) (p2a5 p2aD (.step 51 p2aE (p2bu 0x209935ac8eb3179980018a00fd222d3fa6200968413360801)))) (p2aZ (p2bE 0x341ca) (p2a1 (p2a5 p2aD (.step 51 p2aE (p2a0 (p2a2 (p2a4 (.c 668812 0x21e280817c2748b0484816408) p2ax) (p2aR (.step 53 (.c 1180558 0x5d9df958a33e2dc19800122cf7624c3ed6fe4b8de0) (p2a4 (.c 525448 0x4741f27e0b353016) p2ax)) (p2a4 (.c 668808 0x848f6000a0aad10c6) p2ax))) p2aC))) (p2aR (.c 1344401 0xcde13595b29903310014547bac449b4b345f4b34044fed25c1bc8) (.c 263051 0x300d80278c4a20d16)))))))))) (p2a0 (p2bg (p2bu 0x18b104eb30007155222d3fa62009684128d69d820008e8) (.step 53 (p2aS (p2bt 0x236027c71ce10deb300071450eb5a26fd2d3fa04510de25e1bc8) (p2bt 0x1afc910b875980038a388c90950a969fd035ed502e1db01668)) (p2bd (.c 398217 0xb3f5010e425045) (p2a2 (p2by 0x16c21fbbfd66000e2804f929f51770dfa58cc02118a00) (p2bk (p2aS (.c 1180558 0x5d82d833ddfd1980032299e558924c3ed6fe4b8de0) (p2bE 0x33251)) (p2aS (.c 1471374 0x4022d86728cf841ed980038a27ba6c0057fa0467441e8979) (p2bE 0x33251))))))) (p2bj (.c 1602448 0x18daabf1e16d980038a837122616b4fe8955c8af43313c283f0a5c4b) (p2bl p2aM (.c 1881231 0x179fcec8acbcf9a6f000b1b471968035c0c091a273e31026f0de7053d214831)))))))))) (p2a0 (.c 1209232 0x2cf98bb660012291115a2bba5a7f42c9b3062de22c61178) (p2aQ (p2bF 0x253) (p2aQ (p2bB 0xa14085) (p2aQ (p2bl p2aM (.step 55 (.c 2012048 0x318f89d7f01fc8bddc0f002695dc824059a072e8e5d0631dc0f0117b56dcfe780e238) (p2aZ (p2bE 0x341ca) (.step 56 (.step 57 (.c 1340306 0xffc33f093c07fb639c998003316229a4779d3387d19287fdd4124bc520) (.step 58 (.c 1209232 0x1678c5c0b766000f10452222b463d4b4fe8593660c5ec60b48) (.c 1049486 0xa7025d6e1980063a1150385f013df494a33ac058c430))) (.c 1479570 0x9be29bc07f899a6c4047250689b9446ea9b1bc8d34136037074adc85ba1aa0))))) (p2aQ (p2aX (p2aS (.step 55 (p2bl p2aM (p2bu 0x53e3ef813ecc000212da11411e94e4fcd6a5336600ff18460)) (p2bx 0x29e053b3000084b684508f4a727e6b4fe8a926600ff18460)) p2aO) (p2aX (.step 55 (p2bl p2aM (.c 2012048 0x29ef8dc7f01fdf19daf00360384eadb87a723141f604579d07414f776bc0f8b0aef9)) (.c 1074063 0x53c0a7cc000bba4b845a5832174ed37d9a4b3452a639)) (p2aX (p2bF 0x9d) (p2aX (p2bl p2aM (p2aS (p2by 0xa7c09f66000369c507e4a727e084969d346600ff18460) p2aN)) (p2bl p2aM (.c 1614734 0x1f7f027e6f002c3472ba4cc00d704c1389cfef49bc8a544af88d98)))))) (p2aQ (.step 55 (p2bl p2aM (p2bt 0x23f8fbe03f9676cc001969114ec82d45a847db30b24ac640e31)) (.step 59 (.c 394634 0xa3fe0109210240410083) (.c 1074063 0x3ec0c7cc003ab845b628912d37db20330f89016c9639))) (.step 55 (p2bl p2aM (.c 1610640 0x62f8fbf80feb3367800ce2e62e09a2add3164b706781650ae38f03338)) (.step 57 (p2a6 (p2bF 0x2d3) (p2a6 (p2bB 0x996085) (p2a6 (p2aZ (p2bE 0x341ca) (p2bx 0x5f193c07fb68cc000dd18a887809ff46493315e7009c60cc8)) (p2a6 (.c 1614735 0xfbf029e6f002c6e91d1ccc00d704c1389cd79e5f729bc8a544af88d98) (p2a6 (.c 1074063 0x53c0a7cc001cc945b1c17f6d37d9a46d0cc9d2609639) (.c 1614735 0xfbf029e6f002c747530035c1304e2735e797dc6e909bc8a544af88d98)))))) (.c 1074063 0x3ec0b7cc00345c628912d37db20330f89016c9638f18))))))))))
  h (by decide +kernel)
end FP2x9x79E3

theorem payF279E (ft:Frame 2 0 i b v k r e w g a z u n D)
 (tl:-2≤tw) (tc:-((e-u)%4)≤tw) (tn:u=0 → 0<n → 4*((e+n)/4)-e≤tw)
 (mid:Middle69 i v k r e w g a) (sp:2*w≤r+2*i ∨ w+e≤r+g+i) {y:ℤ} (m9:Mid72 i k r e w g a y) (vm:v=1 → a=1):
 0 ≤ (597)*i+(-152)*b+(-495)*v+(104)*k+(224)*r+(-260)*e+(-188)*w+(-52)*g+(126)*(g-g%8)+(214)*(if 0<g then e else 0)+(70)*y+(46)*(a-a%2)+(52)*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mi0,mi1,mi2,mi3,mi4⟩:=m9
 by_contra! bad
 have mZ0 : 0 ≤ i := by clear * - ii;omega
 have mZ1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
 have mZ2 : 0 ≤ b := by clear * - bn;omega
 have mZ3 : 0 ≤ v := by clear * - vn;omega
 have mZ4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
 have mZ5 : 0 ≤ e := by clear * - en;omega
 have mZ6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
 have mZ7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
 have mZ8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
 have mZ9 : 0 ≤ r := by clear * - rn;omega
 have mZ11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
 have mZ12 : 0 ≤ a := by clear * - an;omega
 have mZ13 : 0 ≤ (-1)*g + (8)*(g/8) + (4) := by clear * - gd;omega
 have mZ14 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
 have mZ22 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - vm ii iv;omega
 have mZ23 : 0 ≤ i + y := by clear * - mi0;omega
 have mZ26 : 0 ≤ tw + (2) := by clear * - tl;omega
 have mZ30 := split2Lo79 ((r-e)/2)
 have mZ31 := split2Hi79 k
 have mZ32 := split2Hi79 i
 have mZ33 := split2Lo79 (a/2)
 have mZ35 := split2Lo79 k
 have mZ36 := split2Hi79 e
 have mZ37 := split2Hi79 ((r-e)/2)
 have mZ38 : 0 ≤ z := by clear * - zn;omega
 have mZ39 : 0 ≤ g + (-4)*(g/4) := by clear * - gd;omega
 have mZ40 : 0 ≤ (-1)*g + (4)*(g/4) := by clear * - gd;omega
 have mZ41 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
 have mZ42 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
 have mZ52 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 ii eu;omega
 have mZ53 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-3)))))) := by clear * - mi2 eu an ii;omega
 have mZ54 : (0 ≤ e + (-1) ∨ (0 ≤ i + (-1) ∨ (0 ≤ (-1)*a + (1) ∨ (0 ≤ a + (-3) ∨ 0 ≤ y + (-2))))) := by clear * - mi3 en ii;omega
 have mZ56 : 0 ≤ e + (-1)*u + tw + (-4)*((e-u)/4) := by clear * - tc;omega
 have mZ57 : 0 ≤ e + (-1)*u + (-4)*((e-u)/4) := by clear * - ii;omega
 have mZ58 : 0 ≤ (-1)*e + u + (4)*((e-u)/4) + (3) := by clear * - ii;omega
 have mZ59 := split2Int79 k (2) (-3) rfl
 have mZ61 := split2Int79 ((e-u)/4) (-2) (1) rfl
 have mZ62 := split2Int79 w (7) (-8) rfl
 have mZ63 := split2Hi79 b
 have mZ64 := split2Int79 (g/4) (1) (-2) rfl
 have mZ65 := split2Int79 ((r-e)/2) (2) (-3) rfl
 have mZ66 := split2Int79 k (3) (-4) rfl
 have mZ67 := split2Hi79 (a/2)
 have mZ68 := split2Int79 w (6) (-7) rfl
 have mZ69 := split2Int79 ((r-e)/2) (1) (-2) rfl
 have mZ70 := split2Int79 w (5) (-6) rfl
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f30 : (0 ≤ (2)*i + r + (-2)*w ∨ 0 ≤ i + r + (-1)*e + (-1)*w + g) := by clear * - sp;omega
  have f31 : 0 ≤ g := by clear * - g0;omega
  have f32 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f33 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f36 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f39 : (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ (-1)*w ∨ 0 ≤ w + (-2)))) := by clear * - mz;omega
  have f49 : (0 ≤ (-1)*k + (-1) ∨ (0 ≤ k + (-1) ∨ (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ w + (-1) ∨ (0 ≤ (-1)*w + (-1) ∨ (0 ≤ i + (-1) ∨ 0 ≤ y + (-2)))))))) := by clear * - mi4 g0 ii;omega
  have f50 : 0 ≤ (-597)*i + (152)*b + (495)*v + (-104)*k + (-224)*r + (260)*e + (188)*w + (52)*g + (-70)*y + (-1008)*(g/8) + (-92)*(a/2) + (-52)*tw + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  have f59 : 0 ≤ k + (-1)*r + (-1)*e + w + (4)*((e-(k-r+w))/4) + (3) := by clear * - ii;omega
  have f60 : 0 ≤ (-1)*k + r + e + (-1)*w + tw + (-4)*((e-(k-r+w))/4) := by clear * - tc ord zd;omega
  have f66 := split2Lo79 (g/8)
  have f71 := split2Lo79 ((e-(k-r+w))/4)
  exact FP2x9x79E0.cert (.branch 7 (.branch 3 (.branch 1 (.leaf i) (.branch 2 (.leaf b) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf r)) (.branch 6 (.leaf e) (.leaf w)))) (.branch 11 (.branch 9 (.branch 8 (.leaf g) (.leaf a)) (.branch 10 (.leaf y) (.leaf ((r-e)/2)))) (.branch 13 (.branch 12 (.leaf (g/8)) (.leaf (a/2))) (.branch 14 (.leaf tw) (.leaf ((e-(k-r+w))/4)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,⟨mZ7,mZ8⟩⟩⟩⟩,⟨⟨⟨mZ9,f10⟩,⟨mZ11,⟨mZ12,mZ13⟩⟩⟩,⟨⟨mZ14,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩⟩⟩,⟨⟨⟨⟨f35,f36⟩,⟨f39,mZ22⟩⟩,⟨⟨mZ23,f49⟩,⟨f50,⟨mZ26,f59⟩⟩⟩⟩,⟨⟨⟨f60,f66⟩,⟨mZ30,⟨mZ31,mZ32⟩⟩⟩,⟨⟨mZ33,f71⟩,⟨mZ35,⟨mZ36,mZ37⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ44 : 0 ≤ g + (-4) := by clear * - ge;omega
  have mZ45 : 0 ≤ (-1)*z := by clear * - zz;omega
  have mZ46 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have mZ55 : 0 ≤ (-597)*i + (152)*b + (495)*v + (-104)*k + (-224)*r + (46)*e + (188)*w + (52)*g + (-70)*y + (-1008)*(g/8) + (-92)*(a/2) + (-52)*tw + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  rcases mode9 with far|near|high
  ·have f29 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
   have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   have f38 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
   have f39 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - vm ii iv;omega
   have f58 := split2Int79 w (4) (-5) rfl
   have f71 := split2Hi79 v
   have f72 := split2Int79 k (4) (-5) rfl
   exact FP2x9x79E1.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf y) (.leaf ((r-e)/2)))) (.branch 15 (.branch 14 (.leaf (g/8)) (.leaf (g/4))) (.branch 16 (.leaf (a/2)) (.branch 17 (.leaf tw) (.leaf ((e-u)/4))))))) ⟨⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨mZ3,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,⟨mZ7,mZ8⟩⟩,⟨⟨mZ11,mZ12⟩,⟨mZ38,mZ39⟩⟩⟩⟩,⟨⟨⟨mZ40,⟨mZ13,mZ41⟩⟩,⟨⟨mZ42,mZ14⟩,⟨f29,mZ44⟩⟩⟩,⟨⟨mZ45,⟨mZ46,f35⟩⟩,⟨⟨f36,f38⟩,⟨f39,mZ22⟩⟩⟩⟩⟩,⟨⟨⟨⟨f42,⟨mZ23,mZ52⟩⟩,⟨mZ53,⟨mZ54,mZ55⟩⟩⟩,⟨⟨mZ26,⟨mZ56,mZ57⟩⟩,⟨⟨mZ58,mZ33⟩,⟨mZ59,f58⟩⟩⟩⟩,⟨⟨⟨mZ61,⟨mZ62,mZ63⟩⟩,⟨⟨mZ64,mZ65⟩,⟨mZ32,mZ66⟩⟩⟩,⟨⟨mZ67,⟨mZ68,mZ69⟩⟩,⟨⟨mZ36,mZ70⟩,⟨f71,f72⟩⟩⟩⟩⟩⟩
  ·have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f41 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
   have f58 : 0 ≤ (-1)*n + tw + (3) := by clear * - tn near;omega
   have f60 : 0 ≤ e + tw + (-4)*((e+n)/4) := by clear * - tn near;omega
   have f62 : 0 ≤ (-1)*e + (-1)*n + (4)*((e+n)/4) + (3) := by clear * - ii;omega
   have f71 := split2Hi79 ((e+n)/4)
   exact FP2x9x79E2.cert (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.leaf g)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a) (.leaf n)) (.branch 11 (.leaf y) (.leaf ((r-e)/2)))) (.branch 14 (.branch 13 (.leaf (g/8)) (.leaf (a/2))) (.branch 15 (.leaf tw) (.leaf ((e+n)/4)))))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,mZ7⟩⟩⟩,⟨⟨⟨mZ8,mZ9⟩,⟨mZ11,mZ12⟩⟩,⟨⟨mZ13,mZ14⟩,⟨mZ44,⟨mZ46,f35⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36,f41⟩,⟨f42,mZ22⟩⟩,⟨⟨mZ23,mZ55⟩,⟨f58,f60⟩⟩⟩,⟨⟨⟨f62,mZ30⟩,⟨mZ32,mZ37⟩⟩,⟨⟨mZ36,mZ31⟩,⟨mZ33,⟨f71,mZ35⟩⟩⟩⟩⟩⟩
  ·have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
   have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
   have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
   have f45 : (0 ≤ (-1)*g ∨ (0 ≤ (-1)*r + (2) ∨ (0 ≤ (-1)*e ∨ (0 ≤ a + (-2) ∨ (0 ≤ (-1)*a ∨ 0 ≤ y + (-2)))))) := by clear * - mi1 eu;omega
   have f71 := split2Int79 k (1) (-2) rfl
   have f73 := split2Hi79 (g/8)
   have f74 := split2Int79 (g/4) (2) (-3) rfl
   have f75 := split2Int79 ((e-u)/4) (-5) (4) rfl
   have f76 := split2Int79 ((r-e)/2) (4) (-5) rfl
   have f77 := split2Int79 (g/4) (3) (-4) rfl
   have f78 := split2Int79 ((r-e)/2) (3) (-4) rfl
   exact FP2x9x79E3.cert (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf y) (.leaf ((r-e)/2)))) (.branch 15 (.branch 14 (.leaf (g/8)) (.leaf (g/4))) (.branch 16 (.leaf (a/2)) (.branch 17 (.leaf tw) (.leaf ((e-u)/4))))))) ⟨⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨⟨mZ3,mZ4⟩,⟨mZ5,mZ6⟩⟩⟩,⟨⟨⟨mZ7,mZ8⟩,⟨mZ11,mZ12⟩⟩,⟨⟨mZ38,mZ39⟩,⟨mZ40,mZ13⟩⟩⟩⟩,⟨⟨⟨mZ41,⟨mZ42,f26⟩⟩,⟨⟨mZ14,mZ44⟩,⟨mZ45,mZ46⟩⟩⟩,⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨mZ23,mZ52⟩⟩⟩⟩⟩,⟨⟨⟨⟨f45,⟨mZ53,mZ54⟩⟩,⟨⟨mZ55,mZ26⟩,⟨mZ56,mZ57⟩⟩⟩,⟨⟨⟨mZ58,mZ65⟩,⟨mZ33,mZ69⟩⟩,⟨⟨mZ59,mZ61⟩,⟨mZ64,mZ62⟩⟩⟩⟩,⟨⟨⟨mZ32,⟨mZ66,mZ67⟩⟩,⟨⟨mZ68,mZ36⟩,⟨mZ63,mZ37⟩⟩⟩,⟨⟨⟨f71,mZ70⟩,⟨f73,f74⟩⟩,⟨⟨f75,f76⟩,⟨f77,f78⟩⟩⟩⟩⟩⟩

namespace F3log78xL0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 21 (s2B 10 (s2B 5 (s2B 2 (s2B 1 (s2R 0) (s2R 1)) (s2B 3 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2B 4 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 15))))) (s2B 7 (s2B 6 (s2H (s2Y (s2J (s2V 4) 5) (-2) 15)) (s2R 4)) (s2B 8 (s2H (s2X (s2V 0) 3)) (s2B 9 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))))) (s2B 15 (s2B 12 (s2B 11 (s2H (s2Z (s2Y (s2K 7) 16 16) 8)) (s2H (s2Z (s2V 9) 1))) (s2B 13 (s2H (s2Z (s2Y (s2K 8) 2 17) 1)) (s2B 14 (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6)) (s2H (s2X (s2V 0) 10))))) (s2B 18 (s2B 16 (s2R 7) (s2B 17 (s2H (s2K 7)) (s2H (s2J (s2X (s2V 0) 4) 6)))) (s2B 19 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2B 20 (s2U (s2K 2) (s2K 6)) (s2H (s2X (s2V 0) 11))))))) (s2B 31 (s2B 26 (s2B 23 (s2B 22 (s2H (s2Y (s2X (s2X (s2J (s2V 3) 4) 6) 9) (-2) 20)) (s2H (s2Z (s2Y (s2J (s2X (s2K 3) 4) 6) 2 20) 1))) (s2B 24 (s2H (s2Y (s2J (s2V 4) 11) (-2) 12)) (s2B 25 (s2H (s2Y (s2X (s2K 4) 11) 2 12)) (s2R 13)))) (s2B 28 (s2B 27 (s2H (s2J (s2Y (s2X (s2V 8) 10) (-2) 11) 13)) (s2H (s2Z (s2X (s2K 10) 14) 1))) (s2B 29 (s2H (s2Y (s2X (s2K 6) 14) (-2) 18)) (s2B 30 (s2H (s2Z (s2Y (s2J (s2V 6) 10) 2 18) 1)) (s2H (s2Y (s2X (s2V 0) 4) (-2) 19)))))) (s2B 36 (s2B 33 (s2B 32 (s2H (s2Z (s2Y (s2J (s2K 0) 4) 2 19) 1)) (s2H (s2Z (s2Y (s2Y (s2J (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-29) 0) 28 2) (-9) 3) (-13) 4) 6 5) 5 6) 9 7) (-9) 9) 14) (-16) 16) (-4) 17) (-1)))) (s2B 34 (s2I 16) (s2B 35 (s2I 15) (s2I 17)))) (s2B 39 (s2B 37 (s2I 20) (s2B 38 (s2G 5) (s2G 19))) (s2B 40 (s2I 18) (s2B 41 (s2G 12) (s2G 18)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aV (.sum 16 3 0x8042081e0814) (p2aT (.sum 13 4 0x8222031010806) (p2a9 (.sum 13 3 0x4119030812) (p2bf (.step 13 (p2aP (.sum 17 16 0x302568120808d00420820040d9a058601e080e1e069202c7812380802038e0046800) (p2aW (p2a8 (p2bg (.sum 17 21 0x705280280412aa09020464022201081080383a041b100d08064803054160e078803448161c081003880143802) (.sum 16 15 0x1052d0482046804208400838682c381e401a481640123810300638024000)) (.sum 13 5 0x105082620f905c828)) (.sum 18 16 0x98130104818119804206101303c060d8082c36080181c36058701024018e0041c0090000))) (.sum 19 15 0x13412030231804203080060d934160d820030384c0686c0b070101200c38010380123000)) (p2aZ (p2bi (.sum 16 15 0x204e90482046604480420840103a0836482ae02480224820181c300a5000) (p2ba (.sum 17 14 0x808d00420820040d9404cc824041124080203890162408180189004e000) (.sum 18 14 0xe0138904808118804202101c03a020d8482a8c098b02412081c81c0c018e004))) (p2bi (.sum 16 14 0x104e904820466044804208400838482ae02468224820180c300a8000) (.sum 18 15 0x304e041206046601081840060e0082a50090d8203405868102401900041a00a8000)))))))
  h (by decide +kernel)
end F3log78xL0
namespace F3log78xL1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 9 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2R 1)) (s2B 3 (s2H (s2Z (s2K 5) 1)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)))) (s2B 6 (s2B 5 (s2R 8) (s2R 9)) (s2B 7 (s2H (s2Z (s2Y (s2K 7) 16 14) 8)) (s2B 8 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2H (s2Z (s2V 11) 1)))))) (s2B 14 (s2B 11 (s2B 10 (s2H (s2Z (s2Y (s2K 8) 2 15) 1)) (s2H (s2X (s2V 0) 12))) (s2B 12 (s2H (s2Z (s2V 7) (-8))) (s2B 13 (s2H (s2X (s2K 2) 5)) (s2P 4 7)))) (s2B 16 (s2B 15 (s2H (s2J (s2Y (s2V 0) 2 4) 6)) (s2H (s2Z (s2X (s2K 12) 13) 1))) (s2B 17 (s2H (s2Y (s2X (s2V 0) 4) (-2) 16)) (s2B 18 (s2L (s2D (s2K 10) (s2D (s2Y (s2X (s2V 0) 4) (-2) 7) (s2D (s2Z (s2X (s2J (s2K 10) 12) 13) 1) (s2D (s2Z (s2X (s2X (s2J (s2K 7) 12) 13) 16) 1) (s2Q (s2X (s2X (s2X (s2M (-2) 4) 5) 8) 13))))))) (s2H (s2Z (s2Y (s2Y (s2J (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-29) 0) 28 2) (-9) 3) (-13) 4) 6 5) 5 6) 9 7) (-9) 11) 13) (-16) 14) (-4) 15) (-1))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 17 (p2br _hG) (.step 17 (.sum 17 15 0x40918044101e040e28062002c10141009240402018200824034001090042000) (.step 17 (p2br (_x0 _hG 249 0x1)) (.step 17 (.sum 17 16 0x812040881040081c5c0d28060902c1014100924040201820082403400109004d800) (.sum 17 14 0x20481022040e3806940306016100924040201810082403440109004f000)))))
  h (by decide +kernel)
end F3log78xL1
namespace F3log78xL2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 16 (s2B 8 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2R 1)) (s2B 3 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1)))) (s2B 6 (s2B 5 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 12))) (s2B 7 (s2H (s2Y (s2J (s2V 4) 5) (-2) 12)) (s2R 4)))) (s2B 12 (s2B 10 (s2B 9 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8)) (s2B 11 (s2H (s2Z (s2Y (s2K 7) 16 13) 8)) (s2H (s2Z (s2Y (s2K 8) 2 14) 1)))) (s2B 14 (s2B 13 (s2H (s2X (s2V 0) 10)) (s2H (s2Z (s2V 7) (-8)))) (s2B 15 (s2H (s2X (s2K 2) 5)) (s2H (s2J (s2X (s2K 3) 4) 6)))))) (s2B 24 (s2B 20 (s2B 18 (s2B 17 (s2H (s2X (s2J (s2V 3) 4) 6)) (s2H (s2X (s2J (s2X (s2V 0) 4) 7) 9))) (s2B 19 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2H (s2Z (s2X (s2K 10) 11) 1)))) (s2B 22 (s2B 21 (s2H (s2Y (s2X (s2K 6) 11) (-2) 15)) (s2H (s2Z (s2Y (s2J (s2V 6) 10) 2 15) 1))) (s2B 23 (s2H (s2Z (s2Y (s2Y (s2J (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-29) 0) 28 2) (-9) 3) (-13) 4) 6 5) 5 6) 9 7) (-9) 9) 11) (-16) 13) (-4) 14) (-1))) (s2I 12)))) (s2B 28 (s2B 26 (s2B 25 (s2I 14) (s2I 15)) (s2B 27 (s2G 0) (s2G 5))) (s2B 30 (s2B 29 (s2G 12) (s2G 2)) (s2B 31 (s2F 12 1 (-2)) (s2B 32 (s2G 3) (s2F 3 2 (-3))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 23 (.sum 13 4 0x8172039014808) (p2a7 (.sum 13 3 0x40c102c812) (p2a3 (p2aR (.step 28 (.sum 14 11 0x2038c0d303260a901e606081040290088010802) (p2aQ (.sum 16 15 0xe03ab0386030182c1826d822081e181a181818147010580c380870027800) (p2aY (.sum 14 11 0x203c80eb034c0c982a4079818204100a4020802) (.sum 17 15 0x2c0f0c060182c0c1336088103c181a0c0c06050e020580c1c0438018e0055800)))) (.sum 17 15 0x560d0c060b02e0c1606099b044081e0c0d06060302870102c060e021c00c7002)) (p2bi (p2aS (.sum 17 14 0x1206c30323018060b0305100246c11020803034181434081a038d004a800) (p2a6 (.sum 17 15 0x2a0f8206c30323018500b8305818281012360888040181a0c0a280414018a002) (.sum 16 12 0x683e10322030082c0828e0244822201e081a08143008a000))) (p2aQ (.sum 17 14 0x2007430323018060b0305068246c110208030341814340824020d004a800) (.step 28 (.sum 13 4 0x81c2091014808) (p2aX (.sum 15 9 0x1840207100e8410081c10202030c030802) (.sum 17 12 0x3420040c84060082c041412088403c081a040a0c021c00d8000))))))))
  h (by decide +kernel)
end F3log78xL2
namespace F3log78xL3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 30 (s2B 15 (s2B 7 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2R 1) (s2R 2))) (s2B 5 (s2B 4 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)) (s2B 6 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 17))))) (s2B 11 (s2B 9 (s2B 8 (s2H (s2Y (s2J (s2V 4) 5) (-2) 17)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6))) (s2B 10 (s2R 8) (s2R 9))) (s2B 13 (s2B 12 (s2H (s2Y (s2V 7) (-8) 19)) (s2H (s2Y (s2K 7) 8 19))) (s2B 14 (s2H (s2Z (s2Y (s2K 7) 16 18) 8)) (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)))))) (s2B 22 (s2B 18 (s2B 16 (s2H (s2Z (s2V 11) 1)) (s2B 17 (s2H (s2Z (s2Y (s2K 8) 2 20) 1)) (s2H (s2X (s2V 0) 12)))) (s2B 20 (s2B 19 (s2H (s2Z (s2V 7) (-8))) (s2H (s2X (s2K 2) 5))) (s2B 21 (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8))))) (s2B 26 (s2B 24 (s2B 23 (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2))) (s2B 25 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2U (s2K 2) (s2Z (s2K 8) 1)))) (s2B 28 (s2B 27 (s2H (s2Y (s2X (s2X (s2J (s2V 3) 4) 6) 11) (-2) 22)) (s2H (s2Z (s2Y (s2J (s2X (s2K 3) 4) 6) 2 22) 1))) (s2B 29 (s2H (s2Y (s2J (s2V 4) 13) (-2) 14)) (s2H (s2Y (s2X (s2K 4) 13) 2 14))))))) (s2B 45 (s2B 37 (s2B 33 (s2B 31 (s2R 15) (s2B 32 (s2H (s2Z (s2K 15) 1)) (s2H (s2X (s2Y (s2J (s2K 8) 12) 2 13) 15)))) (s2B 35 (s2B 34 (s2H (s2J (s2Y (s2X (s2V 8) 12) (-2) 13) 15)) (s2L (s2D (s2Z (s2V 7) (-16)) (s2D (s2Z (s2K 4) 5) (s2D (s2Z (s2V 4) (-7)) (s2D (s2Z (s2K 6) 9) (s2D (s2Z (s2V 6) (-11)) (s2D (s2Z (s2K 3) 4) (s2D (s2Z (s2V 3) (-6)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 5) (-1)) (s2Q (s2Z (s2V 12) (-3))))))))))))))) (s2B 36 (s2H (s2Z (s2X (s2K 12) 16) 1)) (s2H (s2Y (s2X (s2V 0) 4) (-2) 21))))) (s2B 41 (s2B 39 (s2B 38 (s2L (s2D (s2K 10) (s2D (s2Y (s2X (s2V 0) 4) (-2) 7) (s2D (s2Z (s2X (s2J (s2K 10) 12) 16) 1) (s2D (s2Z (s2X (s2X (s2J (s2K 7) 12) 16) 21) 1) (s2Q (s2X (s2X (s2X (s2M (-2) 4) 5) 8) 16))))))) (s2H (s2Z (s2Y (s2Y (s2J (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-29) 0) 28 2) (-9) 3) (-13) 4) 6 5) 5 6) 9 7) (-9) 11) 16) (-16) 18) (-4) 20) (-1)))) (s2B 40 (s2G 5) (s2G 18))) (s2B 43 (s2B 42 (s2I 20) (s2F 22 4 (-5))) (s2B 44 (s2F 19 1 (-2)) (s2G 2))))) (s2B 52 (s2B 48 (s2B 46 (s2F 17 3 (-4)) (s2B 47 (s2G 0) (s2F 17 2 (-3)))) (s2B 50 (s2B 49 (s2F 17 4 (-5)) (s2F 17 5 (-6))) (s2B 51 (s2F 19 2 (-3)) (s2F 22 15 (-16))))) (s2B 56 (s2B 54 (s2B 53 (s2F 19 3 (-4)) (s2F 3 10 (-11))) (s2B 55 (s2F 17 7 (-8)) (s2F 18 1 (-2)))) (s2B 58 (s2B 57 (s2F 3 5 (-6)) (s2F 6 11 (-12))) (s2B 59 (s2F 17 8 (-9)) (s2F 14 2 (-3))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aP (p2br 0x284c6c250a11a60512024141114082d03cd81c140d360530025201078050801240050000) (p2aP (.sum 17 15 0x4131b094104604154809020442020480f04068302448103005280189004b000) (p2aP (p2aT (p2a8 (.sum 16 3 0x80500844081a) (.sum 19 17 _hH)) (p2aT (p2bg p2aJ (p2a1 (.sum 14 10 _hI) (p2bo _hJ))) (p2aT (p2a0 (p2a7 (.sum 17 18 _hK) (p2be (.sum 17 18 (_x0 _hK 69 0x1c00ec40d00018a01c1874080c000283004583e2001000187004380c0803)) (p2a4 (p2a1 (.sum 18 19 0x1a05480168e05806130184a340d98030540a1e02406088302036078181c06068181438041000c64028e002) (.sum 19 20 0x240a820168c02c400560209804128481a02030190580408810100101c0203420060080a00810080182802804010e000)) (.sum 17 19 (_x0 (_x0 (_x0 _hK 307 0x582d) 205 0x80e848182407) 45 0x18011c0785))))) p2aq) (p2aT (p2a7 (.sum 16 17 0x84c084a584440306028802408221020481e081c081a081470122810300a28026800) (.sum 16 17 0x84c084a5844703060284026802408221020481e081c081a08142810700a28026800)) (p2aT (p2aZ (p2a2 (p2a0 (p2bd (.sum 14 7 0x205e217104e211082c4032004) (.sum 18 18 _hL)) (.sum 17 18 _hM)) (.sum 15 17 0x485c609c21304250844405880a04111020903c207040d08146024a0420022802)) (p2bg p2aJ (p2a1 (.sum 16 18 0x80542052084c084a4844403620280822481e081c081a081420124810300a400448020800) (p2a2 (p2a7 (p2bd (.sum 15 8 _hN) (p2a0 (.sum 18 20 (_x2 _hL 156 0xc0159005e3002b5018000000000021c0701a140300000000007 11 0x4001e00004001d)) (p2a8 p2aH (p2bo (_x2 _hH 248 0x24028440062d03c000182807 88 0x2183e5800414028000039))))) (p2be (p2bd (.sum 16 8 0x905e285c2830082e28283024480c380a) (p2a0 (.sum 18 20 (_x2 _hL 156 0xc0159005e2001b200216008000604038001e140300000000007 11 0x4001e00004001d)) (.sum 18 18 0xc015a405848148484c1212a0030160ba00281208a881e12070481a1805848145a041000a5a009f000))) (p2a0 (.sum 18 18 (_x2 _hL 200 0xf8023a00e0000000001200028061403 11 0x800800000b)) (.sum 17 18 (_x0 _hM 35 0x602c781e0003101980030400e2004300f1800400061c060e009700c00001807))))) (p2a0 (.sum 21 18 _hO) (.sum 17 18 (_x2 _hM 171 0xe024781e0003101985008680a1401 1 0x680000000601cd8064c01))))))) (p2aT (p2aZ (p2br 0x604e082604128e088282c38141809020442020480f040702034101448092204200088802) (p2a2 (p2br 0xa05c042602129608860284012020882040481e040e020681028701240080c02a40088002) (p2bd (p2bg p2aJ (p2a1 (.sum 15 12 _hP) (.sum 18 18 0x48150405204130104a401109034220b0402804088101c040681014100488810180286006b80108802))) (.sum 16 18 0x805e205c104e084c084a3044202808221020481e081c081a081430124010400e20044002)))) (p2aT (p2bd (.sum 19 17 0x4405e010980212828220e02c18050500900411010200903c02070040d008141a0248803128052a004) (p2a0 (p2a7 (.sum 21 18 _hQ) (p2be (.sum 21 18 (_x0 _hQ 254 0x920074b802079024000060dc070b41d)) p2ap)) p2aq)) (p2aT (p2aZ (.sum 16 17 0x904e184c184ae044582c7028202418223020d81e181c181a1814a0127810a0047802) (p2bd (p2bg p2aJ (p2a1 (.sum 15 12 _hP) (.sum 18 19 0x120541014a005e04130104a281109034420b0402804088101c04068101410048081040031600aa00100802))) (p2a0 (.sum 17 19 (_x2 _hK 223 0xc02b4c0204004000628073a1d 1 0xd00868042001)) (.sum 17 18 (_x2 _hM 239 0x1100400067c07 1 0x601cd8064c01))))) (p2aT (p2bd (.sum 20 18 0x8605e0284c0284a3c0440a82e370283002402822050201681e0281c0281a028140c8104300c3d00a140060c802) (p2a0 (p2be (.sum 17 19 0x616300acb05e042602128308808281413020882040481e040e020686030081414081603850046800) (p2a1 (.sum 17 18 (_x0 _hR 205 0x130729803)) (.sum 21 19 (_x2 _hO 169 0x6c0a93800e950050d40601e030010080c03f0ea0600c0081880e02801 1 0x380002180617c01)))) (.sum 18 18 0xc0158484c1212a30440a0b8902c680a0482224082881e12070481a1805848145a041600a5a00a5000))) (p2aT (p2bd (p2bg p2aJ (p2a1 (.sum 15 12 _hP) (.sum 19 19 (_x0 (_xL _hJ 19 267 0xba024000197807) 1 0x28006c801d420180401)))) (p2a0 (p2a7 (.sum 17 19 (_x2 _hK 250 0x1805698040000000007 36 0x1a01)) (p2be (.sum 17 19 0x1016300acb05e042602128508818300414020882040481e040e020686030081414081603850046800) p2ap)) p2aq)) (p2bd (p2bg p2aJ (.sum 17 18 0x40a5f05e0426021281088702c3c142c090903c081c040d02050f02428107c064a02b00082802)) (p2a0 (p2a7 (.sum 17 19 (_x2 _hK 189 0x300ad3008000000000a000580000000801 11 0x3402000003)) (.sum 16 19 0x8056505e084c084a08442830102c18281020481e081c081a101808142810280e080a28026000)) (p2a8 p2aH (p2bo (_x0 (_x0 (_x0 _hH 259 0x480508800c00000000005) 115 0xd8024307cb00082805) 11 0x19))))))))))))))) (p2aP (p2aT (p2a8 (.sum 16 3 0x80500844081a) (p2bk (.sum 14 9 0x3060411082c20a0812603180a201a804) (p2aZ (p2a5 (.sum 18 17 0x3a0628c139005004130104a021213044380b0d82804088202024078f81212041d00cb80104802) (p2bj (p2bo _hS) p2au)) (p2bj (p2a7 (.step 53 (.sum 18 17 _hW) (.sum 22 17 _hX)) (.sum 20 17 _hY)) (p2bl (.sum 16 10 _hZ) (p2bh (p2a7 (p2bo (_x0 _hS 107 0x800c0001c10000880e00006030042a1e000000b004060042c0f8400201)) (.sum 17 18 0x300d0b06c082604128109040301416080a020442020480f04068603048102c07020289004b800)) p2aA)))))) (p2aT (p2bg p2aJ (p2a1 (.sum 14 10 _hI) (.sum 19 15 (_xR _hJ 57 2 0x2e80c4c0e04e060ac021980c2a00c000f800000c806100314a05)))) (p2aT (p2a7 (p2a0 (.sum 19 17 _h01) (p2aZ (p2a2 (p2a8 p2aH (p2a5 (.sum 16 10 0x3062085c184e8056082c082810160812180c2004) (p2bj (p2bo (_x0 _hS 183 0x4c078880e00006030040e1e000000d)) p2au))) (p2br (_x2 _hV 241 0x681a78070403 1 0x740fb0008100c4c027000b7029b8068401))) (p2a8 p2aH (p2bk (.sum 16 10 (_x0 _hZ 129 0x60019)) (.step 53 (.sum 18 18 (_x2 _hW 235 0xe0355c015b80f6a05dc003 93 0x1b0d87c050a004e81f3401)) (p2bj (.sum 22 17 (_x0 _hX 265 0x1368074da01c2ec170520603a40f)) (p2a2 (p2bl (.sum 17 9 _h02) (p2bh (p2bo (_x2 _h01 230 0x800d1680e8300100006030043603 40 0x2c01)) p2aA)) (p2br _h03)))))))) (p2be (p2a0 (.sum 19 17 (_x0 _h01 77 0xb0140000c060086c0607074020340602018010b03e10008240084c05)) p2ai) p2al)) (p2aT (p2a7 (.sum 17 16 0x826041281090d0445018320a2404810221010240782034e8122408180289004e000) (.sum 17 16 0x826041281090d0447418320a1404d2024081108081203c101a2408400289004e000)) (p2aT (p2a2 (p2bd (.sum 15 8 _hN) (.step 56 (.sum 14 6 0x41c185c21108108010802) (p2a3 (p2a0 (.step 57 (.sum 19 17 _h0b) (.sum 22 17 _h0c)) (p2a8 p2aH (p2a5 (p2bk (.sum 17 9 (_x0 _h02 105 0x66a02b507)) (.step 53 (.sum 20 17 _h0d) (p2aZ (.sum 17 16 _h0e) (p2bj (.sum 22 17 (_x2 _hX 310 0x9b403a6482a02609 177 0x1)) (.sum 17 9 (_x0 _h02 105 0x88042e0fb507)))))) (p2bj (p2bo (_x0 _hS 183 0x4c078880e00006030040e1e800000d)) (p2bl (.sum 17 9 (_x0 _h02 105 0x6a0e3507)) (p2aZ (.step 58 (p2bg p2aJ (.step 51 (.sum 21 18 (_x0 _hT 295 0x12e02a97015)) (.sum 18 16 _h0f))) (p2bh (p2bo (_x0 (_x0 (_x0 _h01 305 0x1001a2d011) 192 0xe076150341e03) 40 0x2c01)) (p2br (_x2 _h03 256 0xd0341015 1 0x801db8068401)))) (p2bh (p2bo (_x2 _h01 210 0x800d11c060d8100000603004360300001 40 0x2c01)) p2aA))))))) (p2be (p2a0 (.sum 20 17 0x8805610858090702305e0104c0104a00848030320502a0b82601022020200901e0101a110181180e1b800) (p2a8 p2aH (p2a5 (p2bk (.sum 17 9 (_x0 _h02 105 0x66a02b507)) (.step 53 (.sum 20 17 _h0d) (p2aZ (.sum 17 16 _h0e) (p2bj (.sum 22 17 (_x0 _hX 179 0x4da01d32415013048000000000004480a00000c03c0111d0f)) (.sum 17 9 (_x0 _h02 105 0x88042e0fb507)))))) (p2bj (p2bo (_x2 _hS 269 0x1301e2601 183 0xd)) (p2bl (.sum 17 9 (_x0 _h02 105 0x6a0e3507)) (p2aZ (.step 58 (p2bg p2aJ (.step 51 (.sum 21 18 (_x0 _hT 295 0x12e02a97015)) (.sum 18 16 _h0f))) (p2bh (p2bo (_x2 _h01 192 0x200345a02204028000180c010d80c150341e03 40 0x2c01)) (p2br (_x2 _h03 256 0xd0341015 1 0x801db8068401)))) (p2bh (p2bo (_x2 _h01 212 0x2003447018360402c0480c020c00e150f 40 0x2c01)) p2aA))))))) (p2a0 (.sum 17 8 0x802b0816010b818440819020b020542018) (p2a7 (p2bC 0x858830) (p2a8 p2aH (.sum 18 16 _h0a)))))))) (p2bd (p2bg p2aJ (p2a1 (.sum 14 10 (_x0 _hI 43 0x1034439103dc1a103cc0d)) (.sum 18 16 (_x2 _h0f 217 0x64000000054e809 2 0x3d00e8001)))) (p2a0 (p2bo (_x2 _h01 192 0x2002b5a00820020000180c010d80c150341e03 1 0x160081e0105401)) (p2a8 p2aH (.sum 18 16 _h0g))))) (p2aT (p2bd (p2bg p2aJ (p2a1 (.sum 15 12 _hP) (.sum 18 17 0x1205410148104c041280848441109034240b0382804088101a0e0488810180287006c40108802))) (.sum 18 17 0x3205e0c130304a06121c044320a040240c08860206c078301a4a049b81064038700868011b802)) (p2aT (p2bd (.sum 20 16 0x8205e0104c0104a00848090441b82c168282602401022020200901e0101a188124100c4700a52004) (p2a7 (p2a0 (.step 57 (.sum 19 17 (_x0 _h0b 172 0x500b8e0090000603004260300001)) (.sum 22 17 (_x0 _h0c 221 0x781e00000c0300101201800001))) (p2a8 p2aH (p2a5 (p2a2 (p2bk (.sum 17 9 (_x0 _h02 103 0x1800000019)) (.step 53 (.sum 20 17 (_x0 _h0d 261 0x48064c00348805)) (p2aZ (.sum 17 16 _h0e) (p2bj (.sum 22 17 (_x0 _hX 310 0x9b403a6482a02609)) (.sum 17 9 (_x0 _h02 103 0x2201000008803)))))) (p2br 0x985c0831401402098104a0424120b080501022101024078c024481004061a02900084802)) (p2bj (p2bo (_x0 _hS 183 0x4c078880e00006030040e1e000000d)) (p2a2 (.step 58 (p2aZ (p2bg p2aJ (.step 51 (.sum 21 18 (_x0 _hT 295 0x12e02a97015)) (.sum 18 16 (_x0 _h0f 217 0x6a075a81d)))) (p2bl (.sum 17 9 _h02) (p2bh (p2bo (_x2 _h01 230 0x800d1680e8300100006030043603 40 0x2c01)) (.sum 17 9 (_x0 _h02 105 0x88022e0a3507))))) (p2bh (p2bo (_x0 (_x0 (_x0 _h01 305 0x1001a2d011) 192 0xe074150341e03) 40 0x2c01)) p2aA)) (p2br _h03)))))) (p2be (p2a0 (.step 57 (.sum 17 16 _h0h) (.sum 22 17 (_x2 _h0c 311 0x6405 221 0x1903b))) p2ai) p2al))) (p2aT (p2bd (p2bg p2aJ (p2a1 (.sum 15 12 _hP) (.sum 18 16 (_x2 _h0f 164 0xc80000000a960020001818022a03 2 0x3d00e8001)))) (p2a0 (p2bo (_x0 (_x0 (_x0 _h01 307 0x40056b401) 192 0x1c000150341e03) 1 0x160081e0105401)) (p2a8 p2aH (.sum 18 16 (_x0 _h0g 200 0x1e0100001828027203))))) (p2aT (p2bd (.sum 16 9 0x905e2844082e28283024480c380a28062804) (.step 56 (.sum 18 17 0x1c070c8178304c0c12818484a110c82810090302218081b01e0c069b81064038700868011b802) (p2be (p2a0 (.step 57 (.sum 17 16 (_x0 _h0h 138 0xd8174c048000c18024c06001d)) (.sum 22 17 (_x0 _h0c 221 0x1901401e0780000300c0041d83d))) (p2a2 (p2a8 p2aH (p2bj (.sum 20 17 (_x2 _hY 172 0x53014000060d8023b0784b06a1b80211 12 0x370000000071)) (p2bl (.sum 17 9 (_x0 _h04 87 0x1d)) (p2br (_x0 _h05 189 0x1d))))) (.sum 19 17 (_x0 _h06 211 0x1d)))) (p2a1 (p2a4 (.sum 15 12 (_x0 _h07 106 0x21c8403)) (.sum 18 18 (_x0 _h08 199 0x310e4c403))) (p2a0 (.sum 21 18 _h09) (p2a8 p2aH (.sum 18 16 (_x0 _h0a 182 0x1d)))))))) (p2aT (p2bd (p2bg p2aJ (p2a1 (.sum 15 12 _hP) (.sum 19 16 0x240a81014af02f0104c0209402120481a1b82c1b0505009008110101a1b024bc031a80552004))) (p2a7 (p2a0 (p2bo (_x0 (_x0 (_x0 _h01 307 0x40056b401) 241 0x5) 40 0x2c01)) (p2a8 p2aH (p2bk (.sum 16 10 (_x0 _hZ 129 0x60019)) (.step 53 (.sum 18 18 (_x0 _hW 93 0x380d570056e03dd01b6603800030500434061b0d87c050a004e81f3401)) (p2bj (.sum 22 17 (_x0 _hX 200 0x26d00e9b40385d82e0a40c05501c0000180780209803)) (p2a2 (p2bl (.sum 17 9 _h02) (p2bh (p2bo (_x0 (_x0 (_x0 _h01 305 0x1001a2d01d) 241 0x5) 40 0x2c01)) p2aA)) (p2br _h03))))))) (p2be (p2a0 (p2bo (_x2 _hS 173 0x200c8801d1901022038000180c010780c020342a03 77 0x200084c05)) p2ai) p2al))) (p2bd (p2bg p2aJ (p2a1 (.sum 15 12 _hP) (.sum 19 16 0x240a81014b202f0104c0209402120082209034390583a0a0b0120101a1d024c8031c00556004))) (p2bg p2aJ (.step 59 (p2a0 (.step 56 (.sum 17 20 0x4038101d880a5605e08260412810901042081e080e87050901e080d0a0491020b00e28041801110043000) (p2a3 (.sum 22 17 0x2d0708601587905e0141300504a00a1200504419e0c80302e0280a8248260280802d01e014068430180f20387f800) (p2be (.sum 20 17 0x1085809070880562305e0104c0104a0084801044030320502a0b826020200901e0101a110181180e1c800) (p2a7 (p2bC 0x858830) (p2a1 (.sum 16 20 0xc054205840764052104c104a08481042103c203a603678308828a024901e101a7810600a78026000) (.sum 19 19 0x48150b02c50056080ec0413008250084802084040f0101d0903401064320b00c15020200203428060300510000)))))) (.sum 18 20 0xc0158c07630148304c0c12818480c108303c180e8282e1e0b128286c078301a18058f81236040d00a360099000)) (p2a0 (p2a7 (.sum 19 21 0x400561c0ec10148602f0104c02094021202422038400707c1c0e050180082a1203c04068400c03012090201803824010f000) (.sum 19 20 0x800ac681d820290104c02094021203c22068400d07c340e030180082a1203c04068400c048100c01428018240119000)) (p2a2 (p2a8 p2aH (p2bk (.sum 17 9 (_x0 _h02 103 0x1800000019)) (p2bj (.sum 18 18 0x80190b06040140405204130104a0212010440a0b0202824078401808048481016038080a12008c800) (p2bl (.sum 17 9 (_x0 _h02 105 0x6a0e3507)) (p2bh (.sum 17 18 0x300d0b06c2029041302094084808220a0b04050901e080d0c060402448102c07020289004c800) (.sum 19 17 0x30068480a42413048250484812088160b8b4162d828a203c24068300b2d81251020ac029440155000)))))) (.sum 18 17 (_x2 _h0g 253 0x1002e6000c8807 85 0x70340d00844053a07cc00206018d))))))))))))))))) (p2bd (p2bg p2aJ (p2a1 (.sum 18 16 0x7c15060527c178184c06128f8365a0a2102436078181a54048e8103e031a00a40010e802) (.sum 18 14 0x241502052c4178084c0212848343a0b078282c090081a1c049880c7002ac004))) (p2a0 (.sum 19 16 0x900ac7c17808260104a010542209810100901e02034240600409048101f01c06018240111000) (p2a8 p2aH (.sum 20 15 0x90050180560904c0904a0802e1682c3a028120205101e0301643012288102f00a288024d000))))))))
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
private def tbl : Lean.RArray ugQ.Formula := (s2B 11 (s2B 5 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2B 4 (s2R 5) (s2H (s2Y (s2X (s2K 4) 5) 2 10))))) (s2B 8 (s2B 6 (s2H (s2Y (s2J (s2V 4) 5) (-2) 10)) (s2B 7 (s2R 4) (s2H (s2X (s2V 0) 3)))) (s2B 9 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2B 10 (s2R 8) (s2H (s2Z (s2Y (s2K 7) 8 11) 4)))))) (s2B 17 (s2B 14 (s2B 12 (s2H (s2Z (s2V 9) 1)) (s2B 13 (s2H (s2Z (s2Y (s2K 8) 2 12) 1)) (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6)))) (s2B 15 (s2R 7) (s2B 16 (s2H (s2K 7)) (s2H (s2J (s2X (s2V 0) 4) 6))))) (s2B 20 (s2B 18 (s2U (s2K 2) (s2Z (s2V 4) (-2))) (s2B 19 (s2U (s2X (s2X (s2J (s2V 3) 4) 6) 9) (s2X (s2J (s2X (s2K 3) 4) 6) 9)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2X (s2J (s2Y (s2Y (s2Y (s2Y (s2M (-20) 0) 12 1) 9 2) (-4) 3) (-3) 4) 5) 6) 4 7) (-4) 9) (-8) 11) (-2) 12) (-1))))) (s2B 21 (s2I 11) (s2B 22 (s2I 12) (s2G 10))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2bb (.sum 15 3 0x100a040e0814) (p2aU (.sum 13 3 0x40a9030812) (p2bi (.step 17 (.sum 15 11 0x40aa014082640492089410201e2018201b0011800) (.sum 16 12 0x302ac028182610245822601e5016281018063804f802a800)) (.step 13 (p2bc (.sum 18 13 0x802c200aa002810099002414070a81a2a04890100e03840089c008a800) (.sum 17 14 0x1e058502aa0140a099003c101a500b040489020780a5003120133004f800)) (.step 17 (.sum 16 12 0x302ac028182660243822601e381a2810200c1806f8027000) (.sum 16 12 0x302ac028182660242022601e381a281018063804f802a800))))))
  h (by decide +kernel)
end FP2x940
namespace FP2x941
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 20 (s2B 10 (s2B 5 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2R 1) (s2B 4 (s2R 2) (s2R 5)))) (s2B 7 (s2B 6 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 12))) (s2B 8 (s2H (s2Y (s2J (s2V 4) 5) (-2) 12)) (s2B 9 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))))) (s2B 15 (s2B 12 (s2B 11 (s2R 9) (s2H (s2Y (s2V 7) (-4) 14))) (s2B 13 (s2H (s2Y (s2K 7) 4 14)) (s2B 14 (s2H (s2Z (s2Y (s2K 7) 8 13) 4)) (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10))))) (s2B 17 (s2B 16 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2H (s2Z (s2V 11) 1))) (s2B 18 (s2H (s2Y (s2X (s2V 10) 11) (-2) 15)) (s2B 19 (s2H (s2Z (s2Y (s2K 10) 2 15) 1)) (s2H (s2Y (s2V 8) (-2) 16))))))) (s2B 30 (s2B 25 (s2B 22 (s2B 21 (s2H (s2Z (s2Y (s2K 8) 2 16) 1)) (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6))) (s2B 23 (s2H (s2Z (s2V 7) (-4))) (s2B 24 (s2H (s2K 9)) (s2H (s2X (s2K 2) 5))))) (s2B 27 (s2B 26 (s2P 4 7) (s2U (s2Y (s2X (s2V 4) 6) (-2) 7) (s2Y (s2X (s2V 0) 4) (-2) 7))) (s2B 28 (s2U (s2J (s2X (s2V 0) 4) 6) (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)) (s2B 29 (s2U (s2J (s2X (s2V 0) 4) 6) (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2X (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-20) 0) 12 1) 9 2) (-4) 3) (-3) 4) (-4) 5) 6) 4 7) (-4) 11) (-8) 13) (-2) 16) (-1))))))) (s2B 35 (s2B 32 (s2B 31 (s2G 0) (s2F 12 2 (-3))) (s2B 33 (s2G 5) (s2B 34 (s2I 16) (s2G 15)))) (s2B 38 (s2B 36 (s2F 3 2 (-3)) (s2B 37 (s2F 15 1 (-2)) (s2G 16))) (s2B 39 (s2F 12 1 (-2)) (s2B 40 (s2F 14 1 (-2)) (s2G 13)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aU (p2aR (p2aY (p2a6 (p2aX (p2aV (.sum 13 3 0x4109050812) (p2aT (.sum 15 13 _h0i) (p2aS (.sum 16 15 _h0j) (p2a9 (.sum 15 15 _h0k) (p2bf (.sum 15 16 _h0l) (p2aP (.sum 15 16 _h0m) (.sum 17 15 0x1012820902846101d1a0c90060082e041602088f040081c100d0a042b004b000))))))) (p2aW (.sum 13 5 0x104c41920b101880a) (p2aZ (.sum 15 15 0x81390262840107420d041808284040206840c08122020403a8012000) (.sum 14 6 0x813903e20c8816203080a)))) (p2aZ (.sum 17 15 0x58139e07c283a2418040a85050a020140d16060702448103c07340233004b000) (p2a8 (.sum 15 4 0x80a0813840d0816) (.sum 15 12 0x80a020e841a1032106020a10100812202060228012000)))) (p2aV (.sum 13 3 0x4109050812) (.sum 15 12 _h0n))) (.sum 17 13 0x283a3c1a120c13058102a1414280805034381224081602330043800)) (p2aR (p2aY (p2aV (.sum 13 3 0x4109050812) (p2a6 (p2aX (p2aT (.sum 15 13 _h0i) (.step 28 (.sum 16 15 (_x0 _h0j 145 0x2001203f003e00000007)) (p2aS (.sum 16 15 (_x0 _h0j 178 0x1000901f801f)) (p2a9 (.sum 15 15 _h0k) (p2bf (.sum 15 16 (_x0 _h0l 167 0x200240fc01f)) (p2aP (.sum 15 16 _h0m) (.sum 15 13 0x204a107420e0819083010582099010081a202060228012000))))))) (p2aW (.sum 13 5 0x104c41920b101880a) (.sum 15 13 0x104c4080410841d0834106420c1010081a2020203a8012000))) (p2aZ (.sum 15 14 0x1027203e208420e841a08304040206840c1010201ca0228012000) (.sum 15 13 0x204e208420e841a10321060808040d0816202060228012000)))) (p2aV (.sum 13 3 0x4109050812) (.sum 15 12 _h0n))) (.sum 16 13 0x183a50343830582c082a18286020181a181228102808f8022000)))
  h (by decide +kernel)
end FP2x941
namespace FP2x942
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 12 (s2B 6 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 2))) (s2B 4 (s2R 5) (s2B 5 (s2H (s2Y (s2X (s2K 4) 5) 2 10)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 10))))) (s2B 9 (s2B 7 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2B 8 (s2R 8) (s2H (s2Y (s2V 7) (-4) 12)))) (s2B 10 (s2H (s2Y (s2K 7) 4 12)) (s2B 11 (s2H (s2Z (s2Y (s2K 7) 8 11) 4)) (s2H (s2Z (s2V 9) 1)))))) (s2B 18 (s2B 15 (s2B 13 (s2H (s2Z (s2Y (s2K 8) 2 13) 1)) (s2B 14 (s2H (s2Z (s2V 7) (-4))) (s2H (s2X (s2K 2) 5)))) (s2B 16 (s2H (s2J (s2X (s2K 3) 4) 6)) (s2B 17 (s2H (s2X (s2J (s2V 3) 4) 6)) (s2H (s2X (s2J (s2X (s2V 0) 4) 7) 9))))) (s2B 21 (s2B 19 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2X (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-20) 0) 12 1) 9 2) (-4) 3) (-3) 4) (-4) 5) 6) 4 7) (-4) 9) (-8) 11) (-2) 13) (-1))) (s2B 20 (s2I 13) (s2F 10 1 (-2)))) (s2B 23 (s2B 22 (s2G 0) (s2F 12 1 (-2))) (s2B 24 (s2F 3 1 (-2)) (s2G 2))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2ba (.sum 13 3 0x409903080e) (p2bb (.sum 16 13 0x10283026182460221020381c181a1814280c08082006f8021000) (p2aU (p2bc (.step 23 (.sum 17 13 0xf82e5015280a0204c082410111608010340814300614028e00d3804) (p2a7 (.sum 15 13 0x2830505c80b081308242044207900e10161028204b0013000) (.sum 16 12 0x28303026182458221020601c101a08161814280cf8021800))) (.sum 16 13 0x402c3026182458221020381c081618141010280c2806f8021800)) (.sum 16 12 0x182a3026182458221020381c101a08161814280c2806f802))))
  h (by decide +kernel)
end FP2x942
namespace FP2x943
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 26 (s2B 13 (s2B 6 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 4 (s2R 2) (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)))) (s2B 9 (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 12)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 12)))) (s2B 11 (s2B 10 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8)) (s2B 12 (s2R 9) (s2H (s2Y (s2V 7) (-4) 14)))))) (s2B 19 (s2B 16 (s2B 14 (s2H (s2Y (s2K 7) 4 14)) (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 13) 4)) (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)))) (s2B 17 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2B 18 (s2H (s2Z (s2V 11) 1)) (s2H (s2Y (s2X (s2V 10) 11) (-2) 15))))) (s2B 22 (s2B 20 (s2H (s2Z (s2Y (s2K 10) 2 15) 1)) (s2B 21 (s2H (s2Y (s2V 8) (-2) 16)) (s2H (s2Z (s2Y (s2K 8) 2 16) 1)))) (s2B 24 (s2B 23 (s2H (s2Z (s2V 7) (-4))) (s2H (s2K 9))) (s2B 25 (s2H (s2X (s2K 2) 5)) (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8))))))) (s2B 39 (s2B 32 (s2B 29 (s2B 27 (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)) (s2B 28 (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2)))) (s2B 30 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2B 31 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2X (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-20) 0) 12 1) 9 2) (-4) 3) (-3) 4) (-4) 5) 6) 4 7) (-4) 11) (-8) 13) (-2) 16) (-1))) (s2G 0)))) (s2B 35 (s2B 33 (s2F 12 1 (-2)) (s2B 34 (s2G 5) (s2G 12))) (s2B 37 (s2B 36 (s2F 3 2 (-3)) (s2I 16)) (s2B 38 (s2F 14 1 (-2)) (s2F 12 2 (-3)))))) (s2B 45 (s2B 42 (s2B 40 (s2G 15) (s2B 41 (s2F 15 1 (-2)) (s2G 16))) (s2B 43 (s2G 2) (s2B 44 (s2G 13) (s2F 14 2 (-3))))) (s2B 48 (s2B 46 (s2F 15 7 (-8)) (s2B 47 (s2F 12 4 (-5)) (s2F 14 3 (-4)))) (s2B 50 (s2B 49 (s2F 13 1 (-2)) (s2F 14 4 (-5))) (s2B 51 (s2F 12 6 (-7)) (s2F 14 5 (-6))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2a6 (p2aX (p2aV (.sum 14 9 0x1842c10083e20d883240b0814603a006) (p2aT (.sum 16 8 _h0o) (p2a9 (.sum 14 11 (_x0 _h1 57 0x82310f5c03300c00f2074019)) (p2bf (.sum 13 3 0x4121054814) (p2aQ (p2aP (.sum 18 14 0x98128504828118b04442108283c5a0e8083828088281c260685810780091800) (.sum 16 9 (_x2 _h0o 114 0x30128001 50 0xd))) (.sum 16 8 0x9040283e283a08382832302c480e380c)))))) (p2bf (.sum 13 3 0x4121054814) (p2aW (p2aZ (p2aV (.sum 15 14 0x1421204ea09860f8c19302c204c408080b18141024a0390030804) (p2br 0x98421027101206080203c1c19040b0204c8022081008070202c381424090604270047000)) (p2aP (p2a9 (p2br 0xd0464027081216080503e081e060c8805c4024200f04070302868122c082602a200c5802) (p2aQ (p2a8 (.sum 15 17 0x2050608c8128824083c507420c901810264044408040e081a202c20530014000) (p2bg (p2br _h0p) (.sum 15 15 _h0q))) (p2a1 (p2a8 (.sum 15 17 0x405090a9011a0261048107860e8c19182c404c8089010081c402c803b0014000) (p2bg (p2br _h0p) (.sum 15 15 _h0q))) (.sum 15 15 0xa1510251048408020f041d08326060808840e081a202440428012000)))) (.sum 16 9 (_x2 _h0o 115 0x18094001 50 0xd)))) (p2aP (.sum 15 15 (_x0 _h0q 76 0x60003300800000000000280a507c0018007)) (p2a0 (.sum 15 4 0x80ac812840e0818) (p2be (.sum 15 15 (_x0 _h0q 76 0x1802b00e000c30e80038001001800006018007)) (p2a4 (p2a2 (p2aV (.sum 16 15 0x2842505c205ac058183e1832102610203018101618140812280e20060804) (p2br 0xa042202d38160a090283c2c190809940442020140e0e060402c581430090601b00048000)) (p2bd (.sum 15 15 (_x0 _h0q 76 0x3000b300800000000000280a507c0018007)) (p2br 0xe05e202d14120507858321013280884040281c1c0c08058b028601250050601b00048000))) (p2bd (p2a2 (.sum 15 16 0x60b9817a02d10481078a0d90172024403c2070c0d180e1015601b0011800) (.sum 17 18 0x200b9e05e202d060f0306858301017060a840484022100f06070f034201240082202a00048000)) (p2bk (.sum 15 4 0x80c0817840e0818) (p2a5 (.sum 16 14 0x4062c0603048183c103628326022101a28143012600a2806f0025000) (p2bj (.sum 18 14 0x58192006210120203c060e00836280c880220807080182805040122c0394002) (.step 51 (.sum 15 15 (_x0 _h0q 76 0xd0017300800000000000280a507c0018007)) (.sum 16 14 0x20663048183c103628326022181c081828143012600a2806f0025000))))))))))))) (p2aX (p2aV (.sum 14 9 0x1842c10083620c902c205180e2022806) (.sum 16 13 0x6042503e183c10362832082c182a6022181c401430122806f002)) (p2bf (.sum 13 3 0x4121054814) (p2aP (.sum 15 15 0x81288242040407c20f041908304044207040d0814202440414055002) (p2a0 (.sum 15 4 0x80ac812840e0818) (.sum 16 13 0x40563048503e183c103628326022101c28143012600a2806f002))))))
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
private def tbl : Lean.RArray ugQ.Formula := (s2B 15 (s2B 7 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 2))) (s2B 5 (s2B 4 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2H (s2Z (s2K 5) 1))) (s2B 6 (s2H (s2Y (s2X (s2K 4) 5) 2 11)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 11))))) (s2B 11 (s2B 9 (s2B 8 (s2R 4) (s2H (s2X (s2V 0) 3))) (s2B 10 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))) (s2B 13 (s2B 12 (s2H (s2Z (s2Y (s2K 7) 8 12) 4)) (s2H (s2Z (s2V 9) 1))) (s2B 14 (s2H (s2Z (s2Y (s2K 8) 2 13) 1)) (s2U (s2J (s2Y (s2Y (s2V 3) 2 6) (-2) 7) 8) (s2Y (s2J (s2M 2 3) 4) 2 6)))))) (s2B 22 (s2B 18 (s2B 16 (s2U (s2Y (s2X (s2M 2 0) 4) (-2) 6) (s2X (s2J (s2J (s2X (s2V 0) 4) 5) 6) 7)) (s2B 17 (s2R 7) (s2H (s2K 7)))) (s2B 20 (s2B 19 (s2H (s2J (s2X (s2V 0) 4) 6)) (s2U (s2K 2) (s2Z (s2V 4) (-2)))) (s2B 21 (s2U (s2K 2) (s2K 6)) (s2U (s2X (s2X (s2J (s2V 3) 4) 6) 9) (s2X (s2J (s2X (s2K 3) 4) 6) 9))))) (s2B 26 (s2B 24 (s2B 23 (s2L (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2K 6) (s2Q (s2Z (s2V 6) (-2))))))) (s2H (s2X (s2V 0) 10))) (s2B 25 (s2L (s2D (s2Z (s2K 3) (-1)) (s2D (s2Z (s2V 3) (-1)) (s2D (s2K 4) (s2D (s2Z (s2V 4) (-2)) (s2D (s2Z (s2V 6) (-1)) (s2D (s2Z (s2K 6) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 10) (-2))))))))))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-1188) 0) 363 1) 897 2) (-334) 3) (-264) 4) 434 5) 346 6) 82 7) (-82) 9) (-126) 10) (-1736) 12) (-176) 13) (-1))))) (s2B 28 (s2B 27 (s2I 12) (s2I 11)) (s2B 29 (s2I 13) (s2G 11))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aR (.sum 15 3 0x100d04100816) (p2aS (.sum 13 4 0x81b2039014808) (.step 28 (.sum 13 3 0x40e1034814) (p2aU (.step 15 (p2ba (p2a7 (.sum 23 14 0x5801c273036d900680040c8ed01807e02e0a40541480881040f16b0122730181e20202e003287004) (p2a7 (p2bc (p2bp _h0r) (p2bc (p2bs (_x0 (_x0 (_x0 _h0r 265 0xb0070f5007) 166 0xd5) 46 0x1)) (p2bc (p2bp (_x0 (_x0 (_x0 _h0r 279 0x1d) 166 0x41) 13 0x18c0247a802000000ed)) (.sum 23 13 _h0s)))) (p2a7 (p2bp (_x0 _h0r 12 0x26000000002f8018ed80c7a60106283c1500300000030c000cf)) (p2a7 (p2aQ (.sum 13 4 0x81d20c1014808) (p2bp _h0t)) (p2a7 (p2bc (.sum 23 14 0x5801c364036d900680040c84881807e02e26f0581480a8c48130520221bf03c1f8048d90060ed002) (p2bc (p2aQ (.sum 13 4 0x81d20b1014808) (p2bp _h0t)) (p2bc (p2bC 0x83082c) (p2bs _h0u)))) (p2a7 (p2bp (_x2 _h0r 279 0x1d 15 0x540000000005f0033d3018f4c020ae064630091ea008000000b)) (p2a7 (p2bc (p2bp (_x0 _h0r 1 0x6d000000001c100000000208000000000410007300f0d901c78801)) (p2bc (p2bs (_x0 _h0u 23 0x3bc0f1f8004244030c601876c021080783a4061cc03451c07)) (p2bc (p2bp 0x1600e15a036d900d00083237e0c03f02e25c0b02902a312098290220fc048ad00c0b002076802) (p2bs _h0u)))) (p2bp (_x0 (_x0 (_x0 _h0t 265 0x1360044d807) 199 0xf) 12 0xcf))))))))) (p2aQ (.sum 13 4 0x81d2099014808) (p2bb (p2bp (_x0 _h0t 155 0x7)) (p2bp (_x2 _h0t 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9))))) (p2ba (.step 14 (p2a7 (p2bp (_x2 _h0r 276 0xab 2 0x93000000000be006182021e00382720c0e78123d40109b80471001)) (p2a7 (p2bs (_x0 _h0u 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (p2a7 (.sum 25 14 0x3700710f403400141903700c027605c0cd02a26f413100808887a03c08401c04200a03e40485250040a4800) (p2a7 (p2aQ (.sum 13 4 0x81d20c1014808) p2ay) (p2a7 p2af (p2a7 (p2bn 0x580385680db640340020c9d20300fc0b82902a702098d30201f80707e0142b40302c0082d60095d800) (p2a7 (p2bp (_x2 _h0r 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (.sum 25 14 0x3700710f403400141904ec0c019a05442e8261eb0110d8407805803802c01409280903700204cd004263800)))))))) (p2a7 (p2bp 0x1600e0c1036d900d0008325140c03f02e0a40a8a18221e20782c01c2d60486080c2180199b804) (p2a7 (p2bs (_x0 _h0u 1 0x2603c7e001000000ab4001fe0000000002c0007a8001ec00814001)) (p2a7 (p2bp (_x2 _h0r 277 0x9b 12 0x148000000002f8018ed80c402010be03c1500309b00030c000cf)) (p2a7 (p2aQ (.sum 13 4 0x81d20c1014808) p2ay) (p2a7 p2af (p2a7 (p2bp (_x0 _h0r 13 0x2540000000017c00cf4c063d30080b01f0f002000000000000ed)) (p2a7 (p2bp (_x2 _h0r 277 0xcf 1 0x6d0000000017c00c76c062010085f01e0a80186780013301478801)) (p2bs (_x0 _h0u 1 0x3c750031b301855802122078530010160007c0001f600805001)))))))))) (p2aQ (.sum 13 4 0x81d2099014808) (p2bb (p2bp (_x2 _h0t 298 0xef 55 0x71d20006e4000000003bc000b7)) (p2bp (_x2 _h0t 298 0x199 11 0x29c070000003a40612403c26c0216601c000003d9)))))) (.step 14 (p2a7 (.sum 23 15 0x2c00e10801b6c80340020646420c03f0170410220110381480600440a16b0122100182a80200d803246004) (p2a7 p2aa (p2a7 p2at (p2a7 p2ad (p2a7 p2ac (p2a7 (p2ba (p2bn 0x580382d80db640340020ca240300fc0b82902a70209977020340070d001416c0307e0082d60095d800) (p2bp (_xL _h0u 22 13 0xe200f1f8004568062de00c4701f10800c4c003000000dd0001860018f))) (p2a7 (p2bc (p2bp (_x0 _h0r 1 0x1d80000000001a000000003b9004000000060180000012a00865001)) (p2bc (p2bs (_x0 _h0u 12 0x2b4078fc0020580186300c0d40188403c15c000000001680003b)) (p2bc (p2bn 0x580384200db640340020cb1e0300fc0b9fb02c494080a701c0a4060a701421003055008702018b5802) (.step 15 p2aw (p2bs (_x0 _h0u 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (p2bc (p2bp (_x0 _h0r 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (p2bc (p2bs (_x0 _h0u 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (p2bc (p2ba (p2bp (_x2 _h0r 278 0x41 12 0x104000230022f80180980c7a6010410300c0048a70043e00004b)) (p2bs (_x0 _h0u 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (p2bs (_x0 _h0u 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))) (p2a7 (.sum 23 14 0x5801c1cf036d900680040c8cc81807e02e0a405414808818c0e16b0121cf01832a0200d803246004) (p2a7 p2aa (p2a7 p2at (p2a7 p2ad (p2a7 p2ac (p2a7 (p2ba (p2bp (_x2 _h0r 278 0xd 13 0x2540000000017c00cf4c063d30082081f15002467802000000ed)) (p2bs (_x0 _h0u 1 0x2d603c7e00100000044800000000628011cc0348cc0719e009b4401))) (p2a7 (.step 15 (p2bc (p2bp (_x0 _h0r 1 0x1d800000000036000000003d30081381e0060180000012a00865001)) (p2bc (p2bs (_x0 _h0u 12 0x2b4078fc0021900186300c000000a300015c000000001680003b)) (p2bc (p2bp 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) p2aw))) (p2bc (p2bp 0x1600e17a036d900d0008322480c03f02e1f80b02902a1140881c01e1a0048bd00c0820184d802) (p2bc (p2bs (_x0 _h0u 12 0x2b4078fc0020580186300c1b0000b100015c000640001680003b)) (p2bc (p2bp 0x1600e186036d900d000832c780c03f02e5500b02902a0a40886801c30c03016008702018b5802) (p2bs (_x0 _h0u 12 0x1b0078fc0020580186300c2b4000f600015c000a70001680003b)))))) (p2bc (p2bp (_x0 _h0r 11 0x2080014a0045f00306a01cf4c02082060590091f30147c0000ad)) (p2bc (p2bs (_x0 _h0u 1 0x3c7e0000000002b001000000628061cc0347cc0706e00853c01)) (p2bc (p2ba (p2bp (_x2 _h0r 278 0xd 12 0x1040016b0022f8019e980c7a60104103e2a0048cf0040000011b)) (p2bs (_x0 _h0u 1 0x3c6f80000000008800000000628061cc0347cc0706e0084dc01))) (p2bs (_x0 _h0u 1 0x3c7e00000000008801000000628061cc0347cc0706e00872401)))))))))))))))))
  h (by decide +kernel)
end FP2x930
namespace FP2x931
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 26 (s2B 13 (s2B 6 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 4 (s2R 2) (s2B 5 (s2H (s2Z (s2J (s2K 0) 2) 1)) (s2R 5)))) (s2B 9 (s2B 7 (s2H (s2Z (s2K 5) 1)) (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 13)) (s2H (s2Y (s2J (s2V 4) 5) (-2) 13)))) (s2B 11 (s2B 10 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8)) (s2B 12 (s2R 9) (s2H (s2Y (s2V 7) (-4) 15)))))) (s2B 19 (s2B 16 (s2B 14 (s2H (s2Y (s2K 7) 4 15)) (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 14) 4)) (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)))) (s2B 17 (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)) (s2B 18 (s2H (s2Z (s2V 11) 1)) (s2H (s2Y (s2X (s2V 10) 11) (-2) 16))))) (s2B 22 (s2B 20 (s2H (s2Z (s2Y (s2K 10) 2 16) 1)) (s2B 21 (s2H (s2Z (s2Y (s2K 8) 2 17) 1)) (s2L (s2D (s2J (s2X (s2V 0) 4) 6) (s2D (s2Y (s2Y (s2J (s2X (s2M 2 0) 4) 5) (-2) 6) 2 7) (s2Q (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 10 0) 8 4) (-4) 5) (-10) 6) 8 7) 4))))))) (s2B 24 (s2B 23 (s2H (s2Z (s2V 7) (-4))) (s2H (s2K 9))) (s2B 25 (s2H (s2X (s2K 2) 5)) (s2P 4 7)))))) (s2B 39 (s2B 32 (s2B 29 (s2B 27 (s2U (s2Y (s2X (s2V 4) 6) (-2) 7) (s2Y (s2X (s2V 0) 4) (-2) 7)) (s2B 28 (s2U (s2J (s2X (s2V 0) 4) 6) (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8)) (s2U (s2J (s2X (s2V 0) 4) 6) (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)))) (s2B 30 (s2H (s2J (s2Y (s2V 0) 2 4) 6)) (s2B 31 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2U (s2K 2) (s2Z (s2K 8) 1))))) (s2B 35 (s2B 33 (s2H (s2X (s2V 0) 12)) (s2B 34 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-3))))))))))) (s2B 37 (s2B 36 (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 12) (-2)))))))) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-1188) 0) 363 1) 897 2) (-334) 3) (-264) 4) 32 5) 346 6) 82 7) (-82) 11) (-126) 12) (-1736) 14) (-176) 17) (-1)))) (s2B 38 (s2G 0) (s2I 17))))) (s2B 45 (s2B 42 (s2B 40 (s2G 16) (s2B 41 (s2F 3 2 (-3)) (s2F 6 4 (-5)))) (s2B 43 (s2F 16 1 (-2)) (s2B 44 (s2F 13 2 (-3)) (s2F 15 1 (-2))))) (s2B 48 (s2B 46 (s2F 6 5 (-6)) (s2B 47 (s2G 17) (s2F 3 3 (-4)))) (s2B 50 (s2B 49 (s2F 6 7 (-8)) (s2F 13 1 (-2))) (s2B 51 (s2G 5) (s2G 2)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aR (p2aV (p2bC 0x84282c) (p2aV (.sum 12 3 0x84283282c) (p2aV (p2aP (p2aW (.sum 13 3 0x4131050814) (p2aZ (.sum 22 16 _h0v) (.step 28 (.sum 20 16 _h0w) (p2aS (.sum 20 16 (_x0 _h0w 201 0x7)) (p2a8 (.sum 21 16 0x97028148138b00986f04a004240401087e080ad032148173c20b0520482901e3640e35804b2f00c20804) (p2bg (.sum 21 13 0xad0525382816013001091d08421f8202100cb81060c782c148111b20716b0055d800) (p2a1 (.sum 22 17 0x2970540d414a998500a413001048e841087e04010e0db8103010e0a14b8261480894b8203640714b8165ac00abb000) (p2a9 (p2bC 0x846842) (p2a9 (p2bC 0x84a846) (p2a9 (.sum 21 17 0x520543f0280021215408dd08421f8203580db06065c08301481706a0b058050290241480f1b20716b0055d800) (p2a9 (p2a0 (p2aU (.sum 14 8 0x815884a211904220e102c20a900e) (p2aU (.sum 14 8 0xc15904a411904240e102c20a980e) (.sum 17 8 0x902b14128a08c7042281c180b01054900e))) (p2be (p2aU (.sum 21 18 0x2cc0aca405400824052119ec0847e04021c1b6240c0a405cea82a2c014148090a403cd901c3f0092cc041da004d4800) (p2aU (.sum 22 16 0x840162650560041207e0401600d8e50300b60a858028148088d901c210068a70124ca0405b00a31000912000) (.sum 24 16 _h0x))) (p2aU (p2bn 0x370058004120828464141087e0400aa0e0e50303760a858028148088d901c370060a70123100088f800) (p2aU (p2bn 0x2ba058004120d78421f8100580364ca0c8e50300b60a858028148088d901c2ba060a701231000912000) (p2bm _h0y))))) (p2a4 (.sum 21 17 0xaa05a2902a1f8140010903f046e84210b00d9b2065c0830148173120b058050290241480f1b20716b0059c800) (p2a2 (.sum 21 17 0x18905c2cc2d148150010903f0466a4213c20db3b064c4830148173c20a0520482901e3640e0fc048ed0051e800) (p2bd (.sum 20 13 _h0z) (p2aU (p2bq _h0A) (p2aU (.sum 21 13 _h0B) (p2be (p2bm _h0C) (p2bm (_x2 _h0y 265 0x30a80230a801 13 0x145))))))))))))))))))) (p2aS (.sum 20 14 0x5d04a00848828423f040598362a832728306e02c2c028290226c81c2c0145381262002) (p2a8 (.sum 20 14 0x5b0505b84a00848100423f0402c036b00329b82c2c028290226c81c810124380634802) (p2bk (p2bq 0x1020c0a7050aec25002123a10843f0401601b2c00cb810609b82c160140a4088d9038b5802) (p2aU (.sum 20 14 0x6e0601b04a00848828423f0402c03614832728309b82a2c028290226c81c5381262002) (p2aU (p2bq 0x15d0c0ec84a00c243b01097a08084036ba41955e0c137054840283d811516071f502526002) (p2be (p2a0 (.sum 17 9 0x8056802c141804084082a200d10038a0105006) (.sum 24 16 (_x0 (_xL _h0y 24 242 0x181003a3840404e40209cc020f381d933001) 1 0x810010000003500092258051ea001))) (p2bm 0xcec05855a04a0050484630422760401b803657403247903002d82a1b802819a02243d01c33b0183430123d4002)))))))) (p2aV (p2aP (p2a5 p2aF (p2a9 (p2aS (p2a6 (.sum 19 15 0x15418804241a84658084fc103941f5983687058b00a148116c81ca7024aa04310015d000) (p2bC 0x84283e)) (p2be (p2a8 (.sum 21 15 0x2cc142100c4008483a0230b01087e0804382c160140a4088d9038ad012420083ce0181100403800) (p2a6 (p2a4 (.sum 21 15 _h0D) (p2a1 (.sum 23 18 0x2c002a27c85a3b60a0520160010240fc04016006c2c00a1600130a40225800406c80702900d2c00163810241000308ac011f5000) (p2bd (.sum 21 19 _h0E) (p2aU (.sum 22 17 0xfc05e2901503505a004120148421f81038103e10e0d85202e6760a8580281480905201e3640702000c5ac0091d800) (p2aU (.sum 22 16 0x29c17a5605837c188008482801183f0407020f82c0361020a82c0280a40886c81c2560686f8102d6008dc800) (.sum 24 16 _h0F)))))) (p2bC 0x84283e))) (p2aU (p2bn 0x370058004120580421f81002a8343760a858028148088d901c370060a7012080030e500831000974800) (p2aU (p2bn 0x2ba0580041207e0401600d9328320360c02d82a1600a052022364070ae81829c048d7808310009e9800) (p2bm (_x0 _h0y 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))) (p2a9 (p2bC 0x84a846) (p2a9 (p2bC 0x846842) (p2a9 (.step 28 (p2a6 (.sum 20 15 0x4006201048580467e040e503ecd8381a834bc02c5802852022d901ca701220010c40029f800) (p2bC 0x84683e)) (p2aU (p2a6 (.sum 20 14 0x1048828467e040e503e2a838dc02cdd82a5802852022d901ca70122000cc40028f800) (p2bC 0x84683e)) (p2aU (p2a0 (p2a1 (.sum 22 17 (_x0 (_xL _h0v 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (p2a6 (.sum 21 18 0xa40a9140562a4250021219208c3f0406241f2740e05205c4982c4d0150b00a0520482901e3640e0fc0491401c76802) (p2bC 0x84683e))) (p2a6 (.sum 20 15 0xd905601048840467e0402903e2c038bc0306f82a5802852022d901ca70126c810c40028e000) (p2bC 0x84683e))) (p2a0 (p2a1 (.sum 22 17 (_x0 (_xL _h0v 22 222 0x69ba8046de0396b0027881e3da818f7e01) 11 0xb4c0506a0086c8013ab)) (p2bj (.sum 17 8 0x383248158a0945046281c180b01054900e) (p2aS (.sum 14 8 0x815884a211883820d902c403900c) (p2be (p2bd (.sum 22 18 _h0G) (p2a6 (.sum 24 16 (_x0 _h0F 265 0x6300316d41510e407)) (p2bC 0x84683e))) (.sum 14 6 0x816105620c8818203880c))))) (p2aS (.sum 20 15 _h0H) (p2be (.sum 24 16 _h0x) (p2bm (_x0 _h0y 12 0x6150023ce0764cc00456200245481a19580202200a5a703e70600407800a72001a000000ce7)))))))) (p2a2 (.sum 13 3 0x4171084828) (p2aS (.sum 20 14 (_x2 _h0H 142 0x15415962051e4090fe0219a1c10c018c4071be01 12 0x40000029)) (p2bd (.sum 20 14 (_x0 _h0z 61 0x5982f758013c01f00000000003203819c0f7740722c1f60c075e801)) (p2a6 (p2aU (p2bq 0x14e0bc2f05c004240fc11b8107c148360d4162620a829050290223640e0400316b00504000) (p2aU (.sum 20 13 _h0I) (p2be (p2bm (_x0 _h0C 179 0xf8000001c2d)) (p2bm (_x0 (_x0 (_x0 _h0y 265 0x30a80230a83f) 204 0x46f) 13 0x145))))) (p2bC 0x84283e)))))))))) (.step 28 (.sum 20 14 0xcf84a008482c0423f040598382a8326e02c2c028290226c81c538121000c7280862002) (p2aS (p2bq 0x2e909401048414211f810055070dd8366e0161600a0a4044d901c53809080031ca010c4002) (p2a5 p2aF (p2a8 (.sum 20 15 _h0J) (p2bk (p2bn _h0K) (p2aU (p2bq 0x1b80c10684a00824052108fc08043836a5c151600a0a4044d901c53809080031ca010c4002) (p2aU (p2bq _h0L) (p2be (p2a0 (.sum 24 16 _h0M) (.sum 24 16 0xae80568e405855a04a0050482760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (p2bm (_x0 (_x0 (_x0 _h0y 289 0x4dc001233005) 204 0x46f) 1 0x3db805347001))))))))))) (p2aV (p2a5 p2aF (p2aS (.sum 20 15 0x2006200848cf8423f040598361a8325e02c2c028290226c81c2c01453812100107280862002) (p2a8 (.sum 20 15 (_x0 _h0J 221 0x2d8012d805)) (p2bk (p2bn (_x0 _h0K 221 0x52400549005)) (p2aU (.sum 20 14 0x6e060008488d8423f0402c036148329b82a2c028290226c81c538121000c7280862002) (p2aU (p2bq (_x0 _h0L 232 0x1d9002ec805)) (p2be (p2a0 (.sum 24 16 _h0M) (.sum 24 16 0xae80568e405800504855a0422760401b803647903002d82a1b802819a02243d01c23901a34301257401011100a3d4002)) (p2bm (_x0 (_x0 (_x0 _h0y 301 0x6ef) 204 0x46f) 1 0x3db805347001))))))))) (p2aT (p2bC 0x84482c) (p2aT (.sum 12 3 0x84483282c) (p2aT (p2aS (p2bq _h0N) (p2a8 (.sum 20 14 0x5b05000848100443f0422c036b00329b82c2c028290226c81c8101243806348029a800) (p2a4 (p2bq 0x1020b4a7050004247421107e0842c036580197020c1370582c028148111b20716b0059c800) (p2a2 (p2bq 0x26e0b86e05a0042420a1107e084c7836a5c191ca0c18f050290223640e14e048c4004f5800) (p2bd (.sum 20 13 (_x0 _h0z 172 0x2f0022f)) (p2aU (p2bq (_x0 _h0A 201 0x2f60057b)) (p2aU (.sum 21 13 (_x0 _h0B 180 0x1a2004d1)) (p2be (p2bm (_x0 _h0C 227 0x1f8b005f8b)) (p2bm (_x2 _h0y 265 0x3000001 13 0x145)))))))))) (p2aT (.step 28 (p2a5 p2aF (.sum 20 15 (_x2 _h0H 201 0x1a00000000010000100007 12 0x41))) (p2a5 p2aF (p2aS (.sum 20 15 (_x2 _h0H 195 0x6800000000040000400000d 12 0x40000029)) (p2a8 (.sum 21 15 0x394140400c400848228220fc108320705b032684160b00a0520446c81c63009040042af00c10804) (.step 51 (p2a4 (.sum 21 15 0x20416b810cca7050100310021207e0842c0365001922e0b058050290223640e0400416b0059c800) (p2a2 (.sum 21 15 0x45c170bc0b472866100310021207e084b783695c192de0a0520446c81c29c09040040c4004f5800) (p2bd (.sum 20 14 (_x0 _h0z 61 0x5982f758013c01f00000000023203819c0f7740722c1f60c075e801)) (p2aU (p2bq (_x0 _h0A 43 0xe402e3f8075ec00000001ae81a840010460291607c7e00e4380f)) (p2aU (.sum 20 13 (_x0 _h0I 162 0x3ba0b8fe03b441f)) (p2be (p2bm (_x0 _h0C 179 0x1bec05c46701df8b000000001c2d)) (p2bm (_x0 (_x0 (_x0 _h0y 265 0x233017233005000001) 204 0x46f) 13 0x145)))))))) (p2be (p2a6 (p2bC 0x86683e) (.sum 21 16 0xdf02c16c19b760c4008481f8210b60f8b306ccd830160140a4088d90386f81a29c09376040c4004f5800)) (p2aU (p2bn 0x370058004120828441f81082a8383760a858028148088d901c370060a7012080030e5008310009f2800) (p2aU (p2bn 0x2ba0580041207e0421600d9328320360c02d82a1600a052022364070ae81829c048d780831000a67800) (p2bm 0xcec0580050482760421b803657403201603002d82a1b802819a02243d01c33b0183430124630083d4002c33000))))))))) (p2aT (p2aS (p2bq 0x10910e8441f8211660d8550646e02c160140a4088d90382c01429c09040030e501062002) (p2bq 0x10913a8441f8210b60e85806c55032204160b00a0520446c81c29c09040030e501062002)) (p2aS (p2aY (p2bq 0x20907e0447281e3760d855068dc02c2c014148089b20385801453809080031880050d800) (p2bq (_x2 _h0N 232 0x17b0001303f 43 0xff006d100f))) (p2aY (p2a5 p2aF (p2bd (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (p2aU (.sum 21 15 0x29c178400c4008481f8227020f03906c0a82c484150b00a0520446c81c07c0a0400416b0050c000) (p2aU (p2bp _h0O) (.sum 25 14 _h0P))))) (.step 51 (p2a5 p2aF (p2bd (.sum 20 15 0x5b05e20062008483f0442c036a00328b82c2c028290226c81c810121001043806348029a800) (p2aU (.sum 21 15 0x29c178400c5c0866004240fc1101f0781c836054162420a858050290223640e0400416b0050c000) (p2aU (p2bp (_x0 _h0O 223 0x74f05c5e4066360f)) (.sum 25 14 (_x0 _h0P 253 0x9570170fe00322ac0f)))))) (p2a5 p2aF (p2a6 (p2bC 0x86683e) (.sum 21 15 0x370188010903f04416c1f1660d8df0645e030160140a4088d90385381237008052020c40050a000)))))))))))))))) (p2aV (p2bC 0x84282c) (p2aV (.sum 13 5 0x84241a40b1010806) (p2aV (p2aS (.sum 20 14 0x848828423f040598362a834728309882c2c028290226c81c2c014538126200232800) (.sum 20 14 0x848828423f0402d83a2c03655034728309582c2c028290226c81c538126200234000)) (p2aV (p2aS (.sum 20 14 0x8482c0423f040598362a8349882c2c028290226c81c538121000c7280862002a5000) (p2aU (.sum 20 14 0x8483f0402c0368283472830f082c2d82a2c028290226c81c538128280c6200206800) (p2aU (p2bq (_x2 _h0N 148 0x17b0041303a7bc0084e0090401c78c03 11 0xff0063840d00000375)) (.sum 24 14 0x50482760401b80365740340160308af02c02d82a1b802819a02243d01c3430124630083d4002449000)))) (p2aV (p2aS (.sum 20 14 0x848a50423f040598362a8349882c2c028290226c81c2c014538121000c7280862002) (.sum 20 14 0x848a68423f0402d83a2c036550349582c2c028290226c81c538121000c7280862002)) (p2aS (.sum 20 14 0x8483f042598362a834728309882c2c028290226c81c2c014538128280c6200271800) (.sum 20 14 0x8483f0422d83a2c03655034728309582c2c028290226c81c538128280c6200273000))))))))
  h (by decide +kernel)
end FP2x931
namespace FP2x932
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 9 (s2B 4 (s2B 2 (s2B 1 (s2R 0) (s2P 0 1)) (s2B 3 (s2H (s2Z (s2K 5) 1)) (s2H (s2Y (s2X (s2K 4) 5) 2 11)))) (s2B 6 (s2B 5 (s2H (s2Y (s2J (s2V 4) 5) (-2) 11)) (s2R 4)) (s2B 7 (s2H (s2X (s2V 0) 3)) (s2B 8 (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)) (s2R 8))))) (s2B 13 (s2B 11 (s2B 10 (s2H (s2Z (s2Y (s2K 7) 8 12) 4)) (s2H (s2Z (s2Y (s2K 8) 2 13) 1))) (s2B 12 (s2H (s2Z (s2V 7) (-4))) (s2H (s2J (s2X (s2K 3) 4) 6)))) (s2B 15 (s2B 14 (s2H (s2X (s2J (s2X (s2V 0) 4) 7) 9)) (s2H (s2X (s2V 0) 10))) (s2B 16 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-1188) 0) 363 1) 897 2) (-334) 3) (-264) 4) 32 5) 346 6) 82 7) (-82) 9) (-126) 10) (-1736) 12) (-176) 13) (-1))) (s2B 17 (s2I 11) (s2I 13))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (.step 16 (.sum 13 4 0x810202900c804) (.step 17 (.sum 13 3 0x4089028810) (p2bq 0x2c0044800200100f3f007148034f3818d900b6c804b8101c0e80c1c4051000222b00542800)))
  h (by decide +kernel)
end FP2x932
namespace FP2x933
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (s2B 29 (s2B 14 (s2B 7 (s2B 3 (s2B 1 (s2R 0) (s2B 2 (s2P 0 1) (s2R 1))) (s2B 5 (s2B 4 (s2R 2) (s2H (s2Z (s2J (s2K 0) 2) 1))) (s2B 6 (s2R 5) (s2H (s2Z (s2K 5) 1))))) (s2B 10 (s2B 8 (s2H (s2Y (s2X (s2K 4) 5) 2 13)) (s2B 9 (s2H (s2Y (s2J (s2V 4) 5) (-2) 13)) (s2H (s2J (s2Y (s2Y (s2J (s2M 3 0) 1) (-4) 2) 2 3) 6)))) (s2B 12 (s2B 11 (s2R 8) (s2R 9)) (s2B 13 (s2H (s2Y (s2V 7) (-4) 15)) (s2H (s2Y (s2K 7) 4 15)))))) (s2B 21 (s2B 17 (s2B 15 (s2H (s2Z (s2Y (s2K 7) 8 14) 4)) (s2B 16 (s2H (s2J (s2X (s2X (s2J (s2V 3) 4) 6) 9) 10)) (s2H (s2X (s2J (s2J (s2X (s2K 3) 4) 6) 9) 10)))) (s2B 19 (s2B 18 (s2H (s2Z (s2V 11) 1)) (s2H (s2Y (s2X (s2V 10) 11) (-2) 16))) (s2B 20 (s2H (s2Z (s2Y (s2K 10) 2 16) 1)) (s2H (s2Y (s2V 8) (-2) 17))))) (s2B 25 (s2B 23 (s2B 22 (s2H (s2Z (s2Y (s2K 8) 2 17) 1)) (s2H (s2Z (s2V 7) (-4)))) (s2B 24 (s2H (s2K 9)) (s2H (s2X (s2K 2) 5)))) (s2B 27 (s2B 26 (s2H (s2J (s2Y (s2X (s2V 4) 6) (-2) 7) 8)) (s2H (s2X (s2Y (s2J (s2K 4) 6) 2 7) 8))) (s2B 28 (s2H (s2J (s2Y (s2Y (s2V 0) (-4) 2) 2 4) 6)) (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2M 5 0) 4 4) (-2) 5) (-5) 6) 4 7) 2))))))) (s2B 43 (s2B 36 (s2B 32 (s2B 30 (s2U (s2K 2) (s2Z (s2V 8) (-1))) (s2B 31 (s2U (s2K 2) (s2Z (s2K 8) 1)) (s2H (s2X (s2V 0) 12)))) (s2B 34 (s2B 33 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-2))))))))) (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-2)) (s2D (s2K 8) (s2Q (s2Z (s2V 12) (-2)))))))))) (s2B 35 (s2L (s2D (s2K 7) (s2D (s2Z (s2K 4) 2) (s2D (s2K 5) (s2D (s2Z (s2V 8) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2Q (s2Z (s2V 12) (-3))))))))) (s2L (s2D (s2Z (s2V 5) (-1)) (s2D (s2Z (s2V 0) (-1)) (s2D (s2Z (s2K 8) 1) (s2D (s2Z (s2V 8) (-3)) (s2Q (s2Z (s2V 12) (-2))))))))))) (s2B 39 (s2B 37 (s2H (s2Z (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2Y (s2M (-1188) 0) 363 1) 897 2) (-334) 3) (-264) 4) 32 5) 346 6) 82 7) (-82) 11) (-126) 12) (-1736) 14) (-176) 17) (-1))) (s2B 38 (s2F 13 2 (-3)) (s2G 0))) (s2B 41 (s2B 40 (s2I 17) (s2F 13 1 (-2))) (s2B 42 (s2G 16) (s2F 3 2 (-3)))))) (s2B 50 (s2B 46 (s2B 44 (s2F 6 4 (-5)) (s2B 45 (s2F 15 1 (-2)) (s2F 16 1 (-2)))) (s2B 48 (s2B 47 (s2F 6 5 (-6)) (s2G 17)) (s2B 49 (s2F 3 3 (-4)) (s2F 6 7 (-8))))) (s2B 54 (s2B 52 (s2B 51 (s2G 5) (s2G 1)) (s2B 53 (s2G 13) (s2F 3 1 (-2)))) (s2B 56 (s2B 55 (s2G 14) (s2F 15 2 (-3))) (s2B 57 (s2F 13 4 (-5)) (s2F 16 7 (-8))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 ugQ.sumFalse c tbl
  (p2aP (p2aX (p2bC 0x84082c) (p2aX (.sum 14 7 0x184020d883240b08142022806) (p2aX (p2aW (p2aZ (.sum 13 3 0x4139054814) (p2a8 (.sum 14 9 0x3050213184020d883240b0814603a006) (p2bg (.sum 22 18 0xb68148b004eeac128010487d61007e03e5c20cb6802c5b4098520225b4080d901c5b405970814576049d580e7d40180d802) (p2a1 (.sum 21 17 0x12e05429029568140b009c6f04c004240fc0f85205c4382c148120a4078d9038d60125680827402b2f00c20804) (p2a0 (p2bq (_x0 _h0D 107 0x5682d02801b5e06d08818160040b202ae7001ff800c180e1be01)) (p2be (p2a4 (.sum 13 9 0x105a42b2152094840413208102c80e) (p2a9 (p2bC 0x846840) (p2a9 (p2bC 0x84c846) (p2a9 (.sum 23 19 0x14816ad102c07e05460c0a00021205502304d84007e07c3580d0e041802902e0580540a40901480f06c81c2d103460c0405ac0115d800) (p2a9 (.sum 16 8 0x284c904a2846384008382832302c480e) (p2a2 (.sum 22 18 0x5a2170a405a3f01533b0500a4138010481f811a0384010e0d3810301480b84382a1480905201e3640719d8105ac00b39000) (p2bd (.sum 15 9 _h0Q) (p2bk (p2bq _h0R) (p2bm _h0S))))))))) (.sum 15 10 0x202c084c6094610041b083220302050c072006))))))) (p2a8 (.sum 14 9 0x3050610083620c902c205180e2022806) (p2be (p2a1 (.sum 21 16 _h0T) (p2a5 (.sum 21 16 0x4083129c150a40b160050aec26002122410803f03e1601a7020c058054290223640e05206960020b5802) (.sum 16 9 0x28628058404a10400838201a200e28082806))) (.sum 15 10 0x202c304a308020d84191018102860384042806)))) (p2aX (p2a8 (.sum 16 9 (_x0 _hw 66 0x5001e800280078001)) (p2a9 (p2be (p2a1 (p2bn 0x16d054824140010483921185b8401f80f8038322380b05802a148088d901c576049048107d40180d802) (p2aY (p2a2 (.sum 21 15 (_x2 _h0D 253 0xc0000400019 106 0x10001f8000040000000001)) (p2a4 (.sum 13 9 0x105a42e2152094826410205901c80c) (p2bk (.sum 21 19 (_x2 _h0E 316 0xf80001c0000000019 190 0x1f8000040000000001)) (.sum 24 16 (_x2 _h0F 313 0x1f000000000019 145 0x3f00000102e80704e40f000001))))) (p2bC 0x84083c))) (.sum 16 10 (_x0 _hw 68 0xc058000e007a000a001e003))) (p2a9 (p2be (p2a1 (p2bn 0xdf054a5c14001048238118148401f80f8438341600a8520223640711681252e0412b80a36401854802) (p2a5 (.sum 22 16 _h0U) (.sum 24 16 (_x0 _h0M 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (.sum 16 10 (_x0 _hw 68 0xc058000e007a000a001e003))) (p2a9 (p2bC 0x846840) (p2a9 (p2aW (p2a4 (.sum 22 17 (_x0 (_xL _h0v 22 221 0xa375008dbc072d60f8f10397b5031efc03) 11 0xb4c0506a0086c8013ab)) (p2bj (.sum 16 8 0x3864284c904a284608382832302c480e) (p2be (p2bk (.sum 22 18 (_x2 _h0G 287 0x1f0000000000765a05d9680d 155 0xfc0000100000000001)) (p2aY (.sum 24 16 (_x0 _h0F 145 0x1f00000006300316d40c10e40700003f00000102e80704e40f000001)) (p2bC 0x84683c))) (.sum 16 9 0xc058284c904a2846083828323018480e380c)))) (.step 51 (p2be (.sum 23 16 0x8e40b07a819a4b8265740500050904ec0f816c1c0dc0344790603700a86681121e81c2390346860495d00808880a) (.sum 23 16 0xb540b0188199e98250008482bb08c0fc0f82781c1318320580540a40883640e16a8180a70247a6038adc06072808)) (p2bj (p2a1 (.sum 23 14 0xdd82a0100640f70cc0021205802303f03e10806452e0b0160150290220d90384c4048c0004483806) (p2be (p2a5 (p2bn 0x11686253815255864aec13297050004120148461f80f843834e040c05802a148088d901c52e0416b002) (.sum 16 9 0x286280581064404a0838201a200e28082806)) (.sum 16 10 0xc0583864904a2846083828323018480e28082806))) (p2be (.sum 23 16 0x8e40b0b1419274c265740500050904ec0f816c1c0dc0341b80543340890f40e11c81a343024ae80411e4041ea002) (.sum 16 10 (_x0 _hw 68 0xc058000e007c000a001e003)))))) (p2bj (p2aW (p2bd (.sum 13 3 0x417908082a) (p2bk (p2bq _h0R) (p2be (p2bm (_x0 _h0S 193 0x36481c17d81f2190033cc41702140109cc07371c03)) (.sum 16 9 0xc058284c3864904a2840083828323018480e)))) (p2bm 0xc8804c87a05000a0484ec0463180401258380ea83605803454803037002a33402287a01c68601243d0107a8002)) (p2be (p2aY (.sum 23 16 0x8e40b0b14192ba02800284827608c8f20f016c1c0dc0341b80543340890f40e11c81a343024ae8040f50013e8000) (p2bC 0x84083c)) (.sum 24 16 0xce00587f604a0020480fc0463200400ad8380728362700320b002a0a40221b201c33801814e0123fb00e2e000c188002)))))))) (p2aX (p2a8 (p2bj (.sum 14 9 0x1864c14083620c902c205180e2022806) (p2bh (.sum 14 9 0x306820d883240b0814603980c2022806) (p2aZ (.sum 13 3 0x4139054814) (.step 51 (p2aV (p2bC 0x84282c) (p2aV (.sum 13 4 0x8342191084810) (p2aV (p2bC 0x864842) (p2aV (.sum 16 9 (_x0 _hw 66 0x5001e000280078001)) (p2aV (p2be (.sum 21 16 0xdf02c188198b009dbb06866c32002120b30858b0401f81f1660d0520446c81c37c0d14e049bb02072808) (.sum 15 10 (_x0 _hx 76 0xa0014000c0078007))) (p2bm 0x4980662a804e5160682a40640060482f4042ca404006c8381578360bc0340bc02a1ec02251601c3ea01228b010)))))) (.step 53 (.sum 14 11 0x106a219905020c902c2050812203880c6023806) (p2a4 (.sum 14 11 0x105a21aa05020c902c20988202058814403900c) (p2be (p2aV (p2bC 0x84282c) (p2aV (.sum 13 4 0x8342191084810) (p2aV (p2bC 0x864842) (p2aV (.sum 16 9 (_x0 _hw 66 0x5001e000280078001)) (p2aV (.sum 23 19 0x16881602902d07e06a0b009cc181a0b98320008481ac084c781001f81f0d603405205c0a40901480f06c81c2d103460c040e04040b5802) (p2a1 (p2bn 0xdf0540a413a970684ae190010481f81090c04010e0d04382a148088d901c45a0494b81036401854802) (.sum 23 15 _h0V))))))) (.sum 15 10 (_x0 _hx 76 0xa0014000c0078007))))))))) (p2be (p2a1 (.sum 21 16 (_x0 _h0T 234 0x16c010b601)) (p2a5 (.sum 22 16 (_x0 _h0U 221 0x3)) (.sum 24 16 (_x0 _h0M 169 0x4a01a7c880660101c18380d00000000003f03a00707e00f000001)))) (p2bl p2aI (p2bn 0x36406c364128008481221003f03e1b80d8148320b00a829022102050538121b20387c80c51601862002)))) (p2a8 (p2aT (p2bC 0x84482c) (p2aT (.sum 14 7 0x184420d883240b08142022806) (p2aT (.sum 14 9 0x3050611083620c902c205180e2022806) (p2aT (p2aW (.sum 16 8 0x284c9050284408382832302c480e380c) (p2bj (.sum 14 9 0x1864c14084420d883240b180e2022806) (p2bh (.sum 16 9 (_x0 _hw 66 0xb001f800280078001)) (p2be (p2a1 (p2bn 0xdf054a5c1a12b864430130010480521107e04010e0d05802a148088d901c45a0494b81036401854802) (.sum 23 15 (_x0 _h0V 219 0x16f60105e405501))) (.sum 16 10 (_x0 _hw 68 0xc0580014007e000a001e003)))))) (p2aT (p2bj (.sum 14 9 0x1864c14083620c902c205180e2022806) (p2bh (.sum 14 9 0x306820d883240b0814603980c2022806) (p2be (p2a1 (.sum 21 16 (_x0 _h0T 43 0xe1f70500000052c3d04c1d00003c0500822c1f1e00192b010310020800d)) (.sum 23 15 (_x0 _h0V 219 0x280803501))) (.sum 15 10 (_x0 _hx 76 0xa0014000c0078007))))) (p2aW (p2a1 (.sum 14 11 0x1054613105020c902c2050812203880c8018804) (p2aZ (.sum 13 3 0x4139054814) (p2bj (.sum 14 9 0x1864213305020d883240b0814603a006) (p2bh (.sum 16 8 (_x0 _h0o 97 0x160039)) (p2aQ (p2a2 (p2bq 0x15a0b9080683a0321601394e0a8008481f8227020e887058290223640e2100416b0059c800) (p2be (.sum 16 8 0x8058285c284c40500838201a200e100c) (.sum 16 9 0xc058284c90500838283230182814480e380c))) (.sum 16 8 0x284c9050283a08382832302c480e380c)))))) (p2bj (.sum 14 9 0x1864c14083620c902c205180e2022806) (p2bh (.sum 14 9 0x306820d883240b0814603980c2022806) (.sum 21 15 0x3641a0990c97b84c008241f8110df06c438342c015148089b203814814538091b2041b200cc4002))))))))) (p2be (p2a1 (p2bn 0xdf054a5c140010481f8100438341600a8520223640701481445a0494b8104ae028d90061520090c000) (p2a2 (.sum 23 16 0x1c70b816c150a402c5800500040903f01005801a280030160054290088d900e05201a241024b00040dac01431000) (p2bd (.sum 15 9 _h0Q) (p2bk (p2bq (_x0 _h0R 190 0x3)) (p2aY (.sum 23 15 0xd0c180dc02f58a05808009400a1209d8207d883c15a0703a80c06681121e81c2c5034080039c5c014ad800) (.sum 13 3 0x4179078828)))))) (.sum 23 16 0xbdc0b10181280042403f0401eb06c2700c8160150290220d90385ee0606400a05381240601c84c031b1c03062002)))))))) (p2be (.sum 23 16 0x8e40b15d01280142413b03e05b0703700d11e4180dc02a19a04487a0708e40d1a1812574020222028f50012ad000) (p2aX (p2bC 0x84082c) (p2aX (.sum 13 4 0x825210102080a) (p2aX (p2aW (p2bl p2aI (.step 55 (.sum 22 16 0x8101bb6406c2a8128008480fc0f82d8360b00d02c02a0a40888101a14e048550101140284380618800889000) (p2aZ (.sum 13 3 0x4139054814) (.step 56 (.step 57 (.sum 23 19 0x6201c90c83805804eee40dc0361300042411c84007e07c3320c8620130290221880401b2070ee40c0c40161990282d604886407115806) (.sum 21 18 0xa40e5020702c0274381b801090910401f81f25c0d85205c290241480f1b2070870303f0124080765e018ed00448800)) (p2bm 0x87a07063004e00a0484ec03e1258380ea83605803454803005802a33402287a01c68601243d0107a800279c000))))) (.step 55 (p2bl p2aI (.sum 22 16 _h0W)) (p2bn 0x1b206e518130018480c0100bd03e3760d82f0342100a87b0225160706c818154050fa81287a01926002))) (p2aX (p2a9 (.step 55 (p2bl p2aI (.sum 27 15 _h0X)) (.sum 25 15 _h0Y)) (p2a9 (.step 55 (p2bl p2aI (.sum 27 15 (_x2 _h0X 310 0x57b 1 0x30d4020361801))) (.sum 25 15 (_x2 _h0Y 313 0x57b 1 0xc35008361801))) (p2a9 (p2bC 0x846840) (p2a9 (p2bl p2aI (.sum 26 14 0x87a01b000f0481cbc11876203e07ba0e02db836081c0c81fd03014a00a84ce02221e80709c90122df00088df000)) (p2aY (.sum 23 15 0x145816002424237046574080b6e0f06ec1c12e0322560606300a8b88113d081c28b030bbe049b900144e000) (p2bC 0x84083c)))))) (p2aX (.step 55 (p2bl p2aI (.sum 22 16 (_x0 _h0W 245 0x4600c5540111301))) (p2bn 0x1b206e006121460402f40f8dd8360bc0d08402a1ec0894581c1b2060550143ea0483000c87a01926002)) (.step 55 (p2bl p2aI (p2bm 0xa2c06c36406e0018480bd04001803809583600103208402a07b0220d901a0850140fa8120fe8061260021d3000)) (.sum 21 15 0x6c81b803090bd0400c01c2560d8020648402a3d811516070d9030850147d4093fa01a4c005d3000)))))))))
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
 have more74: (((0≤(550)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-239)*((terminalCoordinates A B r) 5)+(-335)*((terminalCoordinates A B r) 6)+(169)*((terminalCoordinates A B r) 10/2)+(70)*(uDegree (terminalCoordinates A B r))+(-110)*(yDegree (terminalCoordinates A B r))+(-100)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-46)*(qDegree (terminalCoordinates A B r))+(31)*(0)+(30)*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4))+(36)*((terminalCoordinates A B r) 9)+(27)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))) ∧ (0≤12*((terminalCoordinates A B r) 10/2)+3*uDegree (terminalCoordinates A B r)-yDegree (terminalCoordinates A B r)-6*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-3*qDegree (terminalCoordinates A B r)+25*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-18*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4))) ∨ (0≤8*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+24*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)) ∨ ((0≤(598)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-292)*((terminalCoordinates A B r) 5)+(-320)*((terminalCoordinates A B r) 6)+(114)*((terminalCoordinates A B r) 10/2)+(115)*(uDegree (terminalCoordinates A B r))+(-93)*(yDegree (terminalCoordinates A B r))+(-103)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-46)*(qDegree (terminalCoordinates A B r))+(46)*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4))+(35)*((terminalCoordinates A B r) 9)+(15)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(46)*(0)) ∧ (0≤(595)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-488)*((terminalCoordinates A B r) 5)+(-160)*((terminalCoordinates A B r) 6)+(56)*((terminalCoordinates A B r) 10/2)+(69)*(uDegree (terminalCoordinates A B r))+(-12)*(yDegree (terminalCoordinates A B r))+(-50)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-28)*(qDegree (terminalCoordinates A B r))+(18)*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4))+(13)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(28)*(0)))) ∧
  ((240:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2) → ((0≤8*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-2*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+19*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-20*(terminalCoordinates A B r) 6+2*(terminalCoordinates A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+8*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)) ∨ (0≤41*((terminalCoordinates A B r) 10/2)+41*uDegree (terminalCoordinates A B r)-82*yDegree (terminalCoordinates A B r)-11*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-41*qDegree (terminalCoordinates A B r)+100*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+3*(terminalCoordinates A B r) 5-100*(terminalCoordinates A B r) 6+41*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+85*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+97*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)) ∨ ((0≤19*((terminalCoordinates A B r) 10/2)+21*uDegree (terminalCoordinates A B r)-7*yDegree (terminalCoordinates A B r)-17*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-9*qDegree (terminalCoordinates A B r)+66*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-14*(terminalCoordinates A B r) 5-52*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+0+8*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+3*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)+6*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)+6*0+(terminalCoordinates A B r) 9) ∧ (0≤(597)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-152)*((terminalCoordinates A B r) 5)+(-495)*((terminalCoordinates A B r) 6)+(104)*((terminalCoordinates A B r) 10/2)+(224)*(uDegree (terminalCoordinates A B r))+(-260)*(yDegree (terminalCoordinates A B r))+(-188)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-52)*(qDegree (terminalCoordinates A B r))+(126)*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4))+(214)*(((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240))+(70)*((terminalCoordinates A B r) 9)+(46)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(52)*(0))))):=by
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
    constructor
    ·apply ac.sumF279W dn fee
     have pt79 (x:L):=payF279W (hp x) (flat x) (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt79 x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
     simp only[Finset.sum_sub_distrib]
     exact pay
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
    ·apply ac.sumF279C fee tcap
     have pt79 (x:L):=payF279C (hp x) (hua x).1 (hua x).2.1 (hua x).2.2 (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt79 x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
     simp only[Finset.sum_sub_distrib]
     exact pay
    apply ac.sumF279J tcap
    have pt79 (x:L):=payF279J (hp x) (hua x).1 (hua x).2.1 (hua x).2.2 (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt79 x)
    simp only[←eq] at pay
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
    apply ac.sumF279E jfee fee tcap
    have pt79 (x:L):=payF279E (hp x) (hua x).1 (hua x).2.1 (hua x).2.2 (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt79 x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
    simp only[Finset.sum_sub_distrib]
    exact pay
 have baseline78: ((0≤(550)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-239)*((terminalCoordinates A B r) 5)+(-335)*((terminalCoordinates A B r) 6)+(169)*((terminalCoordinates A B r) 10/2)+(70)*(uDegree (terminalCoordinates A B r))+(-110)*(yDegree (terminalCoordinates A B r))+(-100)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-46)*(qDegree (terminalCoordinates A B r))+(31)*(0)+(30)*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4))+(36)*((terminalCoordinates A B r) 9)+(27)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))) ∨ (0≤8*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+24*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)) ∨ (0≤(598)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-292)*((terminalCoordinates A B r) 5)+(-320)*((terminalCoordinates A B r) 6)+(114)*((terminalCoordinates A B r) 10/2)+(115)*(uDegree (terminalCoordinates A B r))+(-93)*(yDegree (terminalCoordinates A B r))+(-103)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-46)*(qDegree (terminalCoordinates A B r))+(46)*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4))+(35)*((terminalCoordinates A B r) 9)+(15)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(46)*(0))):=by
  rcases more74.1 with a|b|c
  · exact .inl a.1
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
 ·have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply Bill.uAE5 baseline78 qht qe0
  apply ac.sumF279N fee
  have pt79 (x:L):=payF279N (hp x) (ng x) (uqy data input x (hp x)) (uBOC data input x) (uA8z data input x) (uAP1 data input x)
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt79 x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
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
  (added:(11601*(db:ℤ)+7816*dp≤(3404)*k+(4412)*(2*t+y)+(-2458)*y+(-381)*(g-w)+(-4397)*g+(10005)*i+(-9382)*v+(4400)*d+1000*(fund+2*dp) ∧ 192*(db:ℤ)+120*dp≤(60)*k+(60)*(2*t+y)+(-29)*y+(-12)*(g-w)+(-58)*g+(72)*i+(-240)*v+(60)*d ∧ 112*(db:ℤ)+70*dp≤(35)*k+(35)*(2*t+y)+(-14)*y+(-7)*(g-w)+(-34)*g+(42)*i+(-140)*v+(35)*d ∧ 10881*(db:ℤ)+6802*dp≤(3399)*k+(3403)*(2*t+y)+(-2230)*y+(-680)*(g-w)+(-3397)*g+(8746)*i+(-9999)*v+(3398)*d ∧ 16*(db:ℤ)+10*dp≤(5)*k+(5)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-5)*g+(14)*i+(-2)*v+(5)*d+(1)*fund ∧ 96*(db:ℤ)+60*dp≤30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d ∧ 1272*(db:ℤ)+883*dp≤(363)*k+(520)*(2*t+y)+(-263)*y+(-26)*(g-w)+(-514)*g+(1002)*i+(-999)*v+(515)*d+(22)*(fund+2*dp)) ∨ d≤ -8 ∧ 217*(db:ℤ)+147*dp≤(64)*k+(83)*(2*t+y)+(-27)*y+(-6)*(g-w)+(-83)*g+(155)*i+(-210)*v+(83)*d+(2)*(fund+2*dp) ∧ 55*(db:ℤ)+38*dp≤(16)*k+(22)*(2*t+y)+(-13)*y+(-1)*(g-w)+(-22)*g+(48)*i+(-40)*v+(22)*d+(1)*(fund+2*dp) ∧ 8007*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(1)*y+(-500)*(g-w)+(-2499)*g+(3002)*i+(-9999)*v+(2500)*d ∧ 7976*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-2654)*y+(-469)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d ∧ 196044*(db:ℤ)+196041*dp≤(35516)*k+(160525)*(2*t+y)+(2700)*y+(35513)*(g-w)+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*d+(33334)*fund ∧ 441*(db:ℤ)+285*dp≤135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*fund ∧ 116577*(db:ℤ)+77514*dp≤(34946)*k+(42568)*(2*t+y)+(-23215)*y+(-4117)*(g-w)+(-42562)*g+(100002)*i+(-95795)*v+(42563)*d+(521)*(fund+2*dp))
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
 ·rcases added with ⟨addL411,newL9x196,range79,addL83,sa,added,l76⟩|⟨dn8,p79m,newL9x598,addL118,addL121,addL449,added,m76⟩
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
   ·have cv:=Int.cast_le (R:=ℚ).mpr range79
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
   ·have cv:=Int.cast_le (R:=ℚ).mpr p79m
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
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
  (p79n:84*(db:ℤ)+59*dp≤(24)*k+(35)*(2*t+y)+(-35)*y+(-1)*(g-w)+(-35)*g+(71)*i+(-74)*v+(35)*d+(40)*jm+(2)*(fund+2*dp))
  (newL9x638:64*(db:ℤ)+43*dp≤(19)*k+(24)*(2*t+y)+(-43)*y+(-2)*(g-w)+(-24)*g+(50)*i+(-51)*v+(24)*d+(41)*jm+(1)*fund)
  (addL485:5441*(db:ℤ)+5438*dp≤(955)*k+(4483)*(2*t+y)+(-4574)*y+(952)*(g-w)+(-4469)*g+(10005)*i+(-6748)*v+(4471)*d+(10000)*jm+(909)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr p79n
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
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
  (p79o:17*(db:ℤ)+17*dp≤(3)*k+(14)*(2*t+y)+(3)*(g-w)+(-14)*g+(68)*i+(-25)*v+(14)*d+(9)*jm+(2)*fund)
  (addL183:7988*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6332)*i+(-9999)*v+(2500)*d+(7019)*jm)
  (addL192:7988*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7019)*jm):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr p79o
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee,refund]
 refine ⟨?_,?_⟩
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
  (p79r:62*(db:ℤ)+43*dp≤(18)*k+(25)*(2*t+y)+(-29)*y+(-1)*(g-w)+(-25)*g+(55)*i+(-57)*v+(25)*d+(1)*(spent+2*dp))
  (newL9x807:118*(db:ℤ)+80*dp≤(35)*k+(45)*(2*t+y)+(-78)*y+(-3)*(g-w)+(-45)*g+(96)*i+(-94)*v+(45)*d+(2)*spent)
  (addL299:7948*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2499)*g+(2943)*i+(-9999)*v+(2500)*d)
  (addL302:7948*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2500)*g+(6551)*i+(-9999)*v+(2500)*d)
  (r76:4232*(db:ℤ)+4231*dp≤(762)*k+(3469)*(2*t+y)+(-4224)*y+(761)*(g-w)+(-3464)*g+(10002)*i+(-3459)*v+(3464)*d+(652)*(spent+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr p79r
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,le]
 refine ⟨?_,?_⟩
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
  (newL9x845:135*(db:ℤ)+90*dp≤(40)*k+(50)*(2*t+y)+(-25)*y+(-5)*(g-w)+(-50)*g+(90)*i+(-116)*v+(50)*d+(4)*(fund+2*dp))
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
    urc75 data input cut pole T₀ (moved data) j l longRate77x9x845 4 gL9x845 hl lj J e Jn en gPow dPow f df hf x)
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
   have gRange79:=longRate79rangeGood (l:=l) lj (by omega)
   have pRange79:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate79range 0 gRange79 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate79range,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pRange79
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
   exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inl ⟨payL411,pL9x196,pRange79,payL83,pay742,extra72,payL⟩) pay740 pay741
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
  have gL79M:=longRate79Mgood (l:=l) lj atS
  have pL79M:=Finset.sum_le_sum (s:=S) (fun x _ =>
    lowSum9 data input cut pole T₀ (moved data) j l longRate79M 2 gL79M hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate79M,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL79M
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
  exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inr ⟨bound 8 (by rw[atS];decide),pL79M,pL9x598,payL118,payL121,payL449,extra72,payM⟩) pay740 pay741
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
  have gL79R:=longRate79Rgood (l:=l) lj (by omega)
  have pL79R:=Finset.sum_le_sum (s:=S) (fun x _ =>
    lowSum9 data input cut pole T₀ (moved data) j l longRate79R 1 gL79R hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,longRate79R,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL79R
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
  exact uCVa ac (bound 16 h4) h paid uju extra72 refund73 pay73 pay740 pay741 pL79R pL9x807 payL299 payL302 payR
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
   have gL79N:=longRate79Ngood (l:=l) lj (by omega)
   have pL79N:=Finset.sum_le_sum (s:=S) (fun x _ =>
     lowSum9 data input cut pole T₀ (moved data) j l longRate79N 2 gL79N hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate79N,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pL79N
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
   exact uCVW ac (bound 16 h4) lo mass paid uju refund72 extra72 pay740 pL79N pL9x638 payL485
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
   have gdL79O:=longRate79Ogood (l:=l) lj at5
   have payL79O:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l longRate79O 2 gdL79O hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,longRate79O,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL79O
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
   exact uCVi ac (bound 32 h5) lo mass paid uju refund72 extra72 payL79O payL183 payL192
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
