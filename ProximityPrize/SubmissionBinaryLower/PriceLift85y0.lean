import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BonusArithmeticI61
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaX65
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHb68
import ProximityPrize.SubmissionBinaryLower.Rates85EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Rates85Join70F32
import ProximityPrize.SubmissionBinaryLower.Rates85LLBill69
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72D
import ProximityPrize.SubmissionBinaryLower.Rates85LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row15_75231
import ProximityPrize.SubmissionBinaryLower.Rates85PEMoveD48
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreBands69
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.Rates85StableP3263
import ProximityPrize.SubmissionBinaryLower.SpRateF73
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x399281789c71bf8a6f87087a45ba41c3ce5817dc70340494ff1c211c0f5788800ea0811af736d870a2dbee841c83982e886019e9a09d80
private def _h1:=0x10ebe13e1c44973b560712c6cf3b41c2342638b97091ab08621c31c7e51cee80067579a3da012e61f1356800a42f2879200874204f95ffb31c2135da56a581c7585ef180
private def _h2:=0x839e2da1c44973b560711b187b4c1c21c6812cb708896d0061c3d2a1400a70323d0aa09c113276d5a28004fd0e45b20041c204793af691c299af8bcf71c7585ef180
private def _h3:=0x7fdc06a0c802ff5fc3986115661cc680845661242203739defb62801d8627fc3a02a139aa3a480084d0c1f4e1720c7094268aefca0740ea1cb67009d4e7ad80
private def _h4:=0x1f071d4184125ced587109371f8c1c28447fea60a0659ec1832bffa8cc700bd7e1691c1510b36147012d0e1261c0f8105c943a218225cd1332719d617bd40
private def _h5:=0x2fb5d0d4c81078eb0a18267d4282a709a311fd41c32c244d798800b24897d32023cd92aae8803220815c6bbbf87087976f6d8a07169fe4567008766ded80
private def _h6:=0x1bca06dac80899a767d8444f2a078709178dea61c31d7c5089a80076ee0812a022897408ac802170813da6fd6470850f2c4cf207134b80ac7011e56b8980
private def _h7:=0xa024b85114be02d18424f9040aaad01542a735c850d713e569803d206a660455ffe8980611d504600504193812c508c31b5458725f0f45004bb4d940
private def _h8:=0xcd95d14337b5f2a6106b93c4181807ebc514e742b541708458500c15a8143d5cbffc60842645b1805b65fe86010009b3f0c500c73b485872b05725034840
private def _h9:=0xa73bfa504406701451c3b4b561a4751669861c39ae503470290350d4c06604cea8c1b90949260444e60f69c12000907119406d173a5004670ee182564ead860185fc2498338735c0600ec40
private def _ha:=0x803600880810054071000801
private def _hb:=0x296b3a1984f8e821c6123ad9f81822001c0f6087d6856183184de2e4700beece518111c8cd8070048d5fc31c03c1046ea0e118292547f360897c3d14287a605e60a12a62940
private def _hc:=0x1dded9521c99d47f6b0709195534fdc27cc1203870cdcbe3b08a002d9b2f5da80544144306a004874dedfc803bb0816e0d5fd4708834fa33ce02b048e6861466d53121c0
private def _hd:=0x1a2d1bd84c91d08816ea8e0248118ae3880ca57a0f4712401ea8ec43a29004eeb7e1a20129db5f2cfc90227b0c13f93494d4808523af09d5e42cbc2a84e717ad4698580
private def _he:=0x9a87809dc518218f2070087f39a2420318218f20718f5fc6dc1c216470a197094fc45241c1f093b3107007a2eae52600fcce7a0070cd40803fddf4e070c8008d601c1
private def _hf:=0xd2131015481c817f488f60221d7928a880c47c418c61240e65b66f668005b690ed220113a7becdf49010310c11dda94b7c80a6f1c8b566025c6e078a717ad4698580
private def _hg:=0x1b52b6cfdc7128b61d870843edd941c372a2b7ec701ce619e31c29dcfa26870082081efb1e7860941e0ce41c19a8cab51479f6ae9803deb58a6006509a619c0
private def _hh:=0x398d3221891f0dace070a89b904d82f05d4f860d91141469c057de98ea7069cd233d9c08b9a235c70073081d409af460903ba279dc216091cd610cdaa62580
private def _hi:=0xa024b85117cc9a4187aab40550a9cd721436239b68600f481a99811a95140601847541180141064e04b14230c6d51608725fb5431c463d500be48a8180
private def _hj:=0x11eabd0c289190009ede32035e86532d88085f4c88fdc22b662b70880485f9b53720010464e5038908500a8d720242404212d93c11adc1
private def _hk:=0x370dab4c482c83a61b074647397c166610e1935cf2600accd5eb58808f2706e00200159d21665c90281084397c1660080ab41724f8600
private def _hl:=0x2b706046084cc0d5449783d050a9cd72143603babe6011c8ad7982611d504600504193812c508be4f4718228048451443669940
private def _hm:=0x19ed838471cd561065823440ce860c66e09ca9c0163ad8d6702e3741009d8b5c26007964a451c064104b86177182f3e229560a911ae145196e0c5017a883940
private def _hn:=0xa87bcb8600565b63722025da943d9702a1ef2e1861d63f7b070362b485e1c11dac2dbb7086ec6d481c1cbf30cfb7056d8ef531c335020461b8c6c1c122ddf1ee70602b4f621c0
private def _ho:=0x7e001701c533d514807015224f49020221a4d547700cf545201c614728e807014a31c4582018b40d159710a5f857026003e5e9e68080062ac5684203d4020586e31b01c36ec6d480700ba684721c1
private def _hp:=0x80bc7e50140189002007585158b59a1442033c6e60a1d9e15412171285046a96714243c5225026d88694440047600f14314647951328dce940
private def _hq:=0x591d321471563879cff20ba8db94a0c808541c70ed6021396365d880c473290c1a00124eec99a80520d6ff47203257c304451d2c912024d6aab6f78086203f1de2241542e2ad0703206e07c6202
private def _hr:=0x36368d861896b9bd438c10100fb494c584f8d060096b78d422db2ff46008004d9f86500e108b140182b50500b756f6981
private def _hs:=0x66bd10d1c329d073b615413cd61884652b7060078d89018088762bd60abe0dd32dc251b1d9f600e47efc41c028101841d9e1801cdf1c887046d2b56581
private def _ht:=0x19a9a51436f6e2a8610d71e73181100fd78615ce831141e108b050182b501432320b98b709c78728580b6cbfd06020001367e186018e766b1811e10558316d43
private def _hu:=0xcd64994337b6b786106b96d7981807ebc514e742b541708458500c15a8143d038a2460a06ec5f1805b65fe86010009b3f0c500c73b485836910cac176d40
private def _hv:=0xc468f6461c75c5cc31c7109053d607c6c481452122909c7088d7fb551c114100c20ecf18023295b8605e3d44a58025b541b070d09053d01c0
private def _hw:=0x11a90569dc518218f2070087f39a2420318218f20718f5fc6dc1c216470a197094fc45241c1f093b310700722e20f2600fcce7a0070cd40803fddf4e070c8008d601c0
private def _hx:=0x2a58f0f81c4304d40060602649f01c0134e3e52081552c787d8127541e060051d16b81c16fe99a3f70258225481c21b3a430e080580406c54d20602360180181
private def _hy:=0x4fece340718b6b29a01c613fb38d6099ea0801811d5537cd70cb512101808489e0060300402efccf407007f86f0181
private def _hz:=0xd5225e187210f92b625353781413bc1b5d6006d65335811a967466007bf99b98418100ff0de1408202605009a9bc143
private def _hA:=0x57f2b15048aae3e98073530428917022d8057f34250c40014390450441f5c6188
private def _hB:=0x4dd62f5048d355f18b2276b05601b0b11943100bce785145a1c824028720900
private def _hC:=0x57f2b15048d355f18b2276b0560174060d40143904508402fdba965114390501
private def _hD:=0x2106225b7046def5d58bc18202be66ae985123ba150eab88091dd0806046de75ad821ce439ae7054002dc242f4712c207d5180
private def _hE:=0x32aa91e5828e11b2062a38451018611c2175085675e101c34500d8607023b1c6981c011c21700705d418751dc12010c44b3bda1c1
private def _hF:=0x11d8e4280206ff0ae30070c7f853b402026744df760ab3af0801c547638e90080840082206c3070080757eca301c0
private def _hG:=0x2e9441e614476390a1c7b327d096251bbc819815039e1d608601f0c51c016dc82457077c0295583c000eb06c4988
private def _hH:=0x50f5e006116b2629418785ffb61850f5e143105ee6e601139209426f8771c60048f129582bc1d948605800a17234500a3acb49807797a78604f66170980
private def _hI:=0x188c40060e1728d224024444c1a856081c65bac66a90281229069f6180a5db5badfe013d3a5e43a0900d1c8e3fb024125dae6e0a0900b9c6ccf002449300301d2371480200ba669f58180173fbb15c203
private def _hJ:=0x1ae3ecf61870451c12c5bb516d8312468896004001d75d650061e59540a8e74402bf011d41
private def _hK:=0x2ac9c40c432f1de9c48688e1061d21176d411e97be46034c8441432351327c708aef5d941c016d82ab4700504024d34b8602f57f36d82110a30f5c392940
private def _hL:=0x165da691888688e1061d21176d411e97be46034c8441432241040c702cdc29c98216d82ab4700504024d34b8602f57f36d828f6fe650d1ebdb940
private def _hM:=0x605653b1009174d15b396824715078f2d7e918b9dd6a39a01240dd4e9a090c9d6a3ec04240860b6392bc902cfb38febea4517920400ad98db830240f8d1aa2808024db09e90a6422c92f7aabd0a02548b2556203
private def _hN:=0x192e1153100a14dce1e4156828733dd696d7e91abfeb2e8e20196c6de59a09010423698a0242b49c98dc1090086210f9baf28031485acaefaa158a48100b57e9200c0900929cc6390a681b062a021bd0a0488ad824d6243
private def _hO:=0x93911a4600bbcfc4a1cd32c93578718e6cfd505c35bfd7fc608bbcfc4a1c1773593ec70480113bbc455709aeb8c271cb5732c094700bbcfc4a1c0
private def _hP:=0x8a58089c738be728882206daf40ef60eb5c16cf1c0862735460cbd26fbada011e1044a00203ee003e5fdeece804bed62ed120d1e2f1bdc704cfef56f1c0
private def _hQ:=0x93911a4638cb24d5e1c676570b960f8890da182507d80c60499ea4b59c120044eef1155c050bb0116704e57eb051cdbbcf9c860541f603180
private def _hR:=0x1a2cdf9370240b0dc2bef0091443549153a021519855020901c220715820010d52454e0900541595760243acabeb13009073008527b93360a79061aa48a9dc1
private def _hS:=0x1399451f0024dd166fc9b80900586e15f78028521aa48a9c808a8cc2a810240e11038ac080086a922a702402a0acabb0090c5655f589802811980314507fb9069e41
private def _hT:=0x4f790df6009ef20341cd1a7daf1c718c1b6f461c312c2089ef20341c12e5bf268704401a5918686052a05d5c5cc48d9970f7009ef20341c0
private def _hU:=0x12a05f4448398d5d42a42062cb40c9c70c4f790d89a00d2520cb2d05bc6a013c1049b386e182016495341788020492cb2ca0d4f78fffe7067bc85d25c0
private def _hV:=0x9ef21be638d3ed78e1c61162772670f4fb60bd82d3ed46d604d3ed6815c1200452c8c341c14589e7d87009ef22b2dcd1a7da98f7074fb51b580
private def _hW:=0x18865b4d120d2e5c2ac470082131fef324941d046ff701bbee28eaa04e4b79dfd58044f081c979df59c8047e950c3642402a3494ad7b93f15c353f5c12a3842b2700b0f386e2a00
private def _hX:=0x4f790df63869f6bc71c68b1397460da7db1c98269f6872604d3081100696461a18122c4f1cd700b96fbc71d1d3ed199601a7da1c980
private def _hY:=0x861c4785735974802cb417197814ee6ad9d84da8ce1487044f79156dc2c6ae9c087046c41117658c9b804af16acb960041d03db7c8484f79156dc0
private def _hZ:=0x773594e9ce9ef21aa87174fb6b143d3ecd076009ef236e1c227bc637070572dfa2fdc16004f85a49c1c19ba2646a702e5bf16c5c23a5218d3ed7a99c0
private def _h00:=0x1ba1158ef0240b866e0918091446c7cfefa02156ba0f240901c8f8143020011b1f3fbe090059682e6e82438ecd83da00907300852ac5de4c5f906363e7f7dc1
private def _h01:=0x151c27564024ddd08ac77809005c337048c02852363e7f7c808ab5d07920240e47c0a1808008d8f9fdf02402cb417374090c4766c1ed00281198031456a6dbd87e41
private def _h02:=0xa4a7ba660f83f94759c014da6fa52815fb388bd849db7ce5a707f6711781c216109fb388bd80
private def _h03:=0x4e65147c20d3459bf26e80161b857de2061399451f0806a330aa05c038440e2b7021aa48a9dc0a82b2aec70d5957d62620166104507fb9069e40
private def _h04:=0x7bac42d678038597dcd1608fe96b7ca70153739fb9c010d52454e8009e54f3d4a03b16628494807c04486a922a7714b8755d60203
private def _h05:=0x2d2915a6bd900dcb9809c2648f7e6d3b458014a891a45e002c2271d8a8110d68aaf6be4099ff52e348014b0853651c73270267fd4b8d200
private def _h06:=0x63574fb4737eb58454dc01a8aede3b8198d5d3ed1c13b9acadd7004f790e7dc02cb4178c7009502f771c51e105988a44b3200
private def _h07:=0xee6b29d6393de43551c569f6d650c84745ea5c169f7249605c25886edc1211d17cd704c011f0b49387053744c8d5c04f78f6477034fb6b0180
private def _h08:=0x7d6b08a98803515dbc76205165a0bc6708773595ba2009ef21cf870059682f1820012a05eee0817c042325e78383806cb4178d81
private def _h09:=0x63574fb40837eb58454c2001a8aede3b0914b2d05e31c23b9acadd08004f790e7c2002cb4178c08009502f7702051e02086622912ce01
private def _h0a:=0x5f920cb8a6401c8453c2c992203057c2ee002aeb1fae980058c93e9b20552e3401f4800a58851b519d1c7014b8d007d200
private def _h0b:=0x13de437d8d69f6c5f6004f790af5c620492b0c7184f79063dc113de40ec70440213de418f7089ef20f01c03b9ac096048b13c8fdc0
private def _h0c:=0xd3ed83660c4dd1326ce001fdf36ad0816614ab958412a05f1bb8044c2957282021f10a614ab9580
private def _h0d:=0x54709d5920d37422b1de80170cdc123206151c27564806ad741e49c0391f0286702363e7f7dc0b2d05cdd70d1d9b07b42016610456a6dbd87e40
open ProximityPrize.SubmissionBinaryLower.ZCert76 ProximityPrize.SubmissionBinaryLower.ZCert76.ZTree
private def zc0:=L _h0
private def zc1:=L _h1
private def zc2:=L (_x2 _h1 514 0x7c412c5 38 0x4e602b200002570ab2800046cff50000115ebff500001b2c29e40007be502f90000fced0228003e200004b50908000014e638c801)
private def zc3:=L _h2
private def zc4:=L _h3
private def zc5:=L _h4
private def zc6:=L _h5
private def zc7:=L _h6
private def zc8:=L _h7
private def zc9:=L (_x0 _h0 76 0xf)
private def zc10:=L (_x0 _h0 77 0x7)
private def zc11:=L 0x2f9fce867246dc9a3c1c286eb52f60af8ce4e18372254e00700852b8171c162b4b62c701b9def9f1c016c2069f255518233c7ae6370cdc5b2021c1243d323e700eb0bde180
private def zc12:=L 0x1004400
private def zc13:=L 0x2337739e7104973b561c4143be1107093f95d9d8259e01b860d4585b901c0304ce24605354108b1c03432f4bc702b0414f48a1460865e7dd6dc51dd637d67007585ef180
private def zc14:=L 0x1a08fcf27313f95d9d8259e01b860d4d7aa261c0c3344d060050ef8441c0143c3fcc700d0cbd2f1c0ac1053d22851821979f75b7087585ef1801b8b6404704529f04a9c0
private def zc15:=L (_x0 _h1 38 0x1)
private def zc16:=L 0x105bc0321c9254667c87089d8804ddc244522cb870c7efef9fda0018f9d843a8049e3fd38da0027ae2d63c8020b0813c44fa947084820c76ae025824734613ac2f78180
private def zc17:=L 0xfbb9b7a1c9595bcc88708b6679ecdc241b5559870c7373705fa001805569a2804a42729c7a002629b822c801f708139f6f5e4708474d07bde02582473460fac2f78180
private def zc18:=L (_x0 _h2 38 0x1)
private def zc19:=L 0xecb59b9844d0a652610a6920f982aab40550a9cd721438a83ddf602fd53c1415ddcac5601847541180141064e04b14230c6d5160a5f0f502312b1b6604bd87b540
private def zc20:=L 0x1f9f74f9080a61c8a9d846fd4d8e7709db80f0c1c344f89899e800ca4ab535202450ad70d88038e08168ddd5487088853a53be021ca5c2ca712f20bc4980
private def zc21:=L 0x1584ef218c4fe576760967806e18352f2c87e700836c17e9c149dff436700d0cbd2f1c0ac1053d22851821979f75b7087585ef180ef79dc50850ef8441c0
private def zc22:=L 0xa024b8510edd203187aab40550a9cd72143508dd06600f481a998194f49e501847541180141064e04b14230c6d516187118f5401c97ed502f5107140
private def zc23:=L 0x1000400
private def zc24:=L (_x0 _h0 76 0x1)
private def zc25:=L 0x1008400
private def zc26:=L 0x33ff2346221a23841874845db5047a5ef9180d3211050c5e054ef9c0d8e81e260457cc65f9c016d82ab4700504024d34b8602f57f36d86d70e4a5004428c0
private def zc27:=L _h8
private def zc28:=L 0x4332305071889a0b9e1c311de0251c808ac516d58253c231f870842d8d19d201f308b844700540cd7e52011f68ceec8805f0445628c5c37092ac7a940
private def zc29:=L 0x45de5a336b72c12425b9d870f14095e1201a8b15e46d1987b1b08d7166a1dc24552453946af3a02113a7f7197e8034634a4e3cfa1761d8900aba0e9c78c9007c5d852765a8081a76339163a085b977862addac18ddfa0ef089005f20aec0f2682
private def zc30:=L 0x1e4421c9c6245a7e4ccb80c904649bcdcf824525c0bc4e6491a26b6efbfa01210ef236e890ca918c3b1a240acade700ae900569f38c24da8512cdc400b6734c3e5240e33c37c60802abffeab5d64233e3698bcd8a0a0db618f1203
private def zc31:=L 0x100c400
private def zc32:=L 0xa4c4feae4816915d75b5b24b244503af9a90b4b4818b72022437255c38908e34612688a4048104f1d869027101a1fcfa45454ec4047fca35e752414fd315847390460ce3167aa28136571c3b080271593952aa42
private def zc33:=L 0x61e7f74e4815869b4badb24b89f7a7d96a90b98ac301a6021584eb48389087f0e516aca40540359ae1690144f30e75ba45292ec4044beecc6f52424fd315847390864b6521eaa282541e108f08005ba30be06a42
private def zc34:=L 0x2c026e2100247b2c618c2009004ad0da6b80282b009b2a800900f4138a5b002812402bee0a810b009b8840241155b2b977b90170ba86b802402cbe777e009158008217214d078590cb009b8840240
private def zc35:=L 0xa58faa4c716948608c920bfb0d5bf7e808654d6ca3a053568b55d680251639a68a00879ac3aca8151690c12019d949c804918ec45a2008bec41cd1808b0e3ea48e243962521107007048e11ba02
private def zc36:=L _h9
private def zc37:=L 0x9fd30848f2403bf37b467195abfa3f7a0256bf96d2880c90856ba3aa4024e7b1fb46908c98814c8d240a6043053219ce8f20219302dabba9098ab97461c5e1e43276703128865d80
private def zc38:=L _ha
private def zc39:=L (_x0 _ha 28 0xc000000001)
private def zc40:=L 0x22276483b81d72e3a4e1c254e94f9070c8f4b65e7200241fa05bc808c5438b02200a282052b9e6161c21925901d0804c12fd5d8053f88a761261d168980e1a030b601f9303e79c0
private def zc41:=L 0x3ba34509f20720724c8d280882f59f24203dcb5835f88037b6af71f2009725cc86044c0f755a22403ea83047386aaf620297d4b48ea80899a12d81c54ab72a4e702a50259d80
private def zc42:=L 0x22bc88917202c01141b610562f489620215d7164f880e4db64ac0a0094a98a17280b2bd10ad720029cc3044d10bcbd202652f7602c8089bfd7d31c5397a2410700597b19a9c0
private def zc43:=L 0xd33ec140f51055bd080858411d95c44e6eba65708b5b2988b20312adabd1369006befb3da4a4228b28a56449004f10c0fabfcd18700c94e47246057ad9dfa270167005989c0
private def zc44:=L _hb
private def zc45:=L (_x0 _hb 34 0x3)
private def zc46:=L 0x17805ff5a607999e913170a3c2c0861c347ac89014800f36ac65aa02531413a6c8004470c17e2f80a4708a8ce054d6013cb48756007a20151dc4121e08a7700ca9ea084a00
private def zc47:=L 0x43767563a02185c3447481caaf70c7dc22f28916870c4ab74087200140ffd4b68021808b561c11b63aad54801690812999d49c70b5acf496dc11992ff9470067d59102201
private def zc48:=L _hc
private def zc49:=L (_x0 _hc 42 0x1)
private def zc50:=L (_x0 _h1 38 0xf)
private def zc51:=L (_x2 _h1 514 0x7c412c5 49 0x9cc056400004ae156500008d9fea000022bd7fea0000365853c8000f7ca05f20001f9da0450007c4000096a1210000029cc719)
private def zc52:=L 0xf15b2f56202494c1ff61320848001c2c8857ed870db694ab82a00554ea01ba809d1d89cf320017fc306c38f9f11c23a352562480883677ca1c3ffbf16c07017905e2580
private def zc53:=L 0xb28c28572025786b3a6123ce99485c291a7d93870d4d878ee62003df73c6e28095262239f200116c30601f61551c22a25ace5580867e4a1c9c38f8e00787007daca0d80
private def zc54:=L 0x1ca1e8efb491d2ba6554860249e18cee880ca2d72bc0b2401f6e52fc56900cede54ee2012ae8dd52149023590c1412c9c8dc80856143dfa7642e0b86d5a713ad4698580
private def zc55:=L _hd
private def zc56:=L (_x0 _hd 39 0x3)
private def zc57:=L 0xcd5df4cc60788bfcd99709e8912461c34992ec050800cfd96b6aa0246f0699ec803a70816bbf5b2470891888a0760160726f96007a20151dc4b0243676031a2118b9c0
private def zc58:=L 0x138ff20472c62f6dc01c099352cd604c44ecc58244f962860921721b58010eeb0517006205c36dc584104f361ef181139cfec60961e46961c01172bc237084cbad6583
private def zc59:=L _he
private def zc60:=L 0x67221096e073f11e83a708c68fdd81c319be6e514800547937fa2021cd4b3d308017c0812bca591070bd053ab29c16323b5f6024ce25e9837ae6afe600628c2994a00
private def zc61:=L 0x5626ea36881c4566fb49e0218b8e6d2080c4c8f821dd240a847b63f8800debd1ac6201e5bc8b710800bd40c115cf0c5b0809adff2ad5e013f98defc7024718ed0b201
private def zc62:=L _hf
private def zc63:=L (_x0 _hf 39 0x3)
private def zc64:=L (_x0 _h2 38 0xf)
private def zc65:=L 0xc495f806144885bb01c42977240606442bad42655d14060c4a570140af758e060086ad2201c127cd06c070100404d1f58060897d6c8d80d6ae1a860b02298140
private def zc66:=L 0x28092e1443b7480c61eaad01542a735c850d4237419803d206a660653d27940611d504600504193812c508c31b54582a18dc40ef51071401c463d50049fc4540
private def zc67:=L (_x0 _h3 80 0xf)
private def zc68:=L _hg
private def zc69:=L (_x0 _hg 118 0x1)
private def zc70:=L _hh
private def zc71:=L (_x0 _hh 38 0x7)
private def zc72:=L 0x1404970611dba406187155680a608539ae4183d652612601e90353181b242d4e60308ea821802810449c096182618daa2608725fb54355246750135157f980
private def zc73:=L (_x0 _h4 34 0x1)
private def zc74:=L (_x0 _h5 80 0xf)
private def zc75:=L (_x0 _h6 80 0xf)
private def zc76:=L _hi
private def zc77:=L (_x0 (_x0 (_xR _hi 4 424 0x1911ba7) 242 0x931fa1) 3 0x14204420019ea0bab)
private def zc78:=L (_x2 _h7 202 0x2a89bcf5017d78bf2717949117e8133098f914626a6c44c47a0a6948897d9118f26c43 34 0x1400000005)
private def zc79:=L (_x2 _h7 202 0x2a89bcf5017d78bf2717949117e8133098f914626a6c44c47a0a6948897d9118f26c43 34 0x1400000003)
private def zc80:=L 0xa024b85105f4b0a1842f7600060aaad01542a735c850ce34b419803d206a6605a13719980611d504600504193812c508c31b5458216883125da6d00
private def zc81:=L 0x2289f19476a912f518b4bf514632f6e413fa71c941946de4048bfe7598129ec3ec6048005504a400451ac14041196f50aff732943cbdb80500f440
private def zc82:=L 0x1a5c341e1c6564f45a608402b7cfe20115ea97f6c800ccda825d2014567294c4801593d168020160412fcc88045f08354f459c8709623d1d15c0
private def zc83:=L 0x1b2e269414e78f54601c066d14512cbd6461cdd1aea981750c0c5109e929002c62bac6050febad980e0059d03494349ed59505d8ecc1180
private def zc84:=L 0x16b789e87406c2ae9d8240cb3d86016a83b69825471053a709cb66ad98025a1c24c701f041392874460841d3d52dc1d0f24850be0e3a941
private def zc85:=L _hj
private def zc86:=L _hk
private def zc87:=L 0x403103c4005010401
private def zc88:=L 0x3e1090104004801100858401111cf841
private def zc89:=L 0x69861d86416d67bd4212cfa686007aba82d8218950a5f70aabb96d40aece5d46009041109821c6092936aad818b4c340920421941
private def zc90:=L 0x3a9fd786188b4c314948084550a9cd72140eb00f250b675f8a982134beae601847541180141064e04b1422a9c19160ca024b941
private def zc91:=L _hl
private def zc92:=L (_x0 _hl 35 0x3)
private def zc93:=L 0x3e205901abcc300400eb1452af67c518cc3f90210b89451166ce19406573f45066d8869402007b0079022d394f5090c1fd00
private def zc94:=L 0x9db6ef51b36bfb5458d12c5a4262d80cdaf60508611d50580500493812d4329cd725034ef5e541
private def zc95:=L 0xd04a2910238446d48159d78460d7e9035d808ec714360a06c30718120105675e1181
private def zc96:=L 0x1f443461011c21714c2fd1fd76011d8e34d8240d860e604405acebc2500aceba9581
private def zc97:=L 0x101c400
private def zc98:=L 0xbd768a18113745e6870497d172d892001806519181
private def zc99:=L 0x809104c4003008402
private def zc100:=L 0x1010400
private def zc101:=L 0x200d800a005c086028400c016800
private def zc102:=L 0x200d800a005c086020400c006800
private def zc103:=L 0x8032b10880310150031000400
private def zc104:=L (_x0 _ha 29 0x7)
private def zc105:=L (_x0 _ha 28 0xc00000000f)
private def zc106:=B7 0 (B2 36 0 zc23 zc89) zc61 (B8 0 zc23 zc12 zc21 zc13 zc10 zc11 zc18 zc15) (B8 0 zc23 zc12 (B7 1 zc12 zc25 zc77 zc66 zc20 zc52 zc53) zc79 zc10 zc92 zc63 zc56) zc14 (B7 1 zc23 zc12 (B8 0 zc12 zc25 zc72 zc19 zc9 zc16 zc3 zc1) (B8 0 zc25 zc31 zc22 zc8 zc0 zc7 zc6 zc4) zc17 zc5 zc2) (B7 1 zc23 zc12 (B8 0 zc12 zc25 zc76 zc45 zc9 zc49 zc3 zc1) (B8 0 zc25 zc31 zc22 zc8 zc0 zc7 zc6 zc4) zc71 zc5 zc2)
private def zc107:=B7 1 zc23 zc12 (B8 0 zc12 zc25 zc60 zc19 zc9 zc16 zc3 zc1) (B8 0 zc25 zc31 zc69 zc8 zc0 zc7 zc6 zc4) zc17 zc5 zc2
private def zc108:=B8 0 zc23 zc12 zc21 zc13 zc10 zc11 zc18 zc15
private def zc109:=B8 0 zc25 zc31 zc57 zc78 zc0 zc91 zc62 zc55
private def zc110:=B8 0 zc25 zc31 zc46 zc44 zc0 zc48 zc64 zc50
private def zc111:=B2 30 7 (L 0x804400d0091001000) zc83
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem give0 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> RulesSp73 .f 16 d E -> 0<=T0 16 z d+E*z.x23):F276 z:=by
 exact (le_refl (0:ℚ))
theorem give1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):F277 z:=by
 have h:=pay ⟨100000000,58804561,-100000000,39280416,43458667,-82707379,-19524145,15852,5219631,-31704,0,100000000,-24231088,0,1837643,2134208,380967⟩ ⟨by decide,by decide,by decide,uDCu⟩
 dsimp only [F277,holds,coords,R277,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give2 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> RulesSp73 .p 16 d E -> 0<=T0 16 z d+E*z.x23):F278 z:=by
 exact (le_refl (0:ℚ))
theorem give3 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F352 z:=by
 have h:=pay ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩ ⟨by decide,by decide,by decide,uBSa⟩
 dsimp only [F352,holds,coords,R352,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give4 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F353 z:=by
 have h:=pay ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBQh⟩⟩
 dsimp only [F353,holds,coords,R353,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F354 z:=by
 have h:=pay ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ (0) ⟨by decide,by decide,by decide,uB7t⟩
 dsimp only [F354,holds,coords,R354,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give6 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F355 z:=by
 have h:=pay ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,uBQ4⟩
 dsimp only [F355,holds,coords,R355,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give7 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F356 z:=by
 have h:=pay ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩ ⟨by decide,by decide,by decide,uBSd⟩
 dsimp only [F356,holds,coords,R356,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F357 z:=by
 have h:=pay ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩ ⟨by decide,by decide,by decide,uBQj⟩
 dsimp only [F357,holds,coords,R357,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give9 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F358 z:=by
 have h:=pay ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,uBQ6⟩
 dsimp only [F358,holds,coords,R358,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give10 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F359 z:=by
 have h:=pay ⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩ ⟨by decide,by decide,by decide,uBSZ⟩
 dsimp only [F359,holds,coords,R359,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give11 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):F360 z:=by
 have h:=pay ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ (929) ⟨by decide,by decide,by decide,uBRn⟩
 dsimp only [F360,holds,coords,R360,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give12 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=T0 128 z d+C*z.mix):F361 z:=by
 have h:=pay ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ (0) ⟨by decide,by decide,by decide,uBRz⟩
 dsimp only [F361,holds,coords,R361,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give13 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):F362 z:=by
 have h:=pay ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩ ⟨by decide,by decide,by decide,uBRx⟩
 dsimp only [F362,holds,coords,R362,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give14 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F363 z:=by
 have h:=pay ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ (0) ⟨by decide,by decide,by decide,uBcA⟩
 dsimp only [F363,holds,coords,R363,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give15 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):F364 z:=by
 have h:=pay ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ (259) ⟨by decide,by decide,by decide,uBb6⟩
 dsimp only [F364,holds,coords,R364,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give16 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F365 z:=by
 have h:=pay ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩ ⟨by decide,by decide,by decide,uBSY⟩
 dsimp only [F365,holds,coords,R365,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give17 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F366 z:=by
 have h:=pay ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ (0) ⟨by decide,by decide,by decide,uBb9⟩
 dsimp only [F366,holds,coords,R366,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give18 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F367 z:=by
 have h:=pay ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ (0) ⟨by decide,by decide,by decide,uBR0⟩
 dsimp only [F367,holds,coords,R367,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give19 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):F368 z:=by
 have h:=pay ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ (2694) ⟨by decide,by decide,by decide,uBb7⟩
 dsimp only [F368,holds,coords,R368,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give20 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):F369 z:=by
 have h:=pay ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ (2999) ⟨by decide,by decide,by decide,uBb8⟩
 dsimp only [F369,holds,coords,R369,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give21 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F370 z:=by
 exact (le_refl (0:ℚ))
theorem give22 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F371 z:=by
 have h:=pay ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ (16302) ⟨by decide,by decide,by decide,uBR1⟩
 dsimp only [F371,holds,coords,R371,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give23 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F372 z:=by
 have h:=pay ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ (14654) ⟨by decide,by decide,by decide,uBR2⟩
 dsimp only [F372,holds,coords,R372,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give24 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F373 z:=by
 have h:=pay ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,uBQi⟩
 dsimp only [F373,holds,coords,R373,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give25 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):F374 z:=by
 have h:=pay ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩ ⟨by decide,by decide,by decide,uBR4⟩
 dsimp only [F374,holds,coords,R374,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give26 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F375 z:=by
 have h:=pay ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,uBQ7⟩
 dsimp only [F375,holds,coords,R375,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give27 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):F376 z:=by
 have h:=pay ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩ ⟨by decide,by decide,by decide,uBR5⟩
 dsimp only [F376,holds,coords,R376,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give28 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F377 z:=by
 have h:=pay ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,uBQ5⟩
 dsimp only [F377,holds,coords,R377,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give29 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=1024) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give30 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=2048) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give31 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=256) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give32 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=512) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give33 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F379 z:=by
 have h:=pay ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ (0) ⟨by decide,by decide,by decide,uCXa⟩
 dsimp only [F379,holds,coords,R379,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give34 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F380 z:=by
 have h:=pay ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,uBWx⟩
 dsimp only [F380,holds,coords,R380,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give35 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F381 z:=by
 have h:=pay ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩ ⟨by decide,by decide,by decide,uBYf⟩
 dsimp only [F381,holds,coords,R381,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give36 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F382 z:=by
 have h:=pay ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,uCrL⟩
 dsimp only [F382,holds,coords,R382,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give37 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F383 z:=by
 have h:=pay ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrR⟩⟩
 dsimp only [F383,holds,coords,R383,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give38 (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d -> 0<=T0 64 z d):F384 z:=by
 have h:=pay ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,uBYZ⟩
 dsimp only [F384,holds,coords,R384,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give39 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F385 z:=by
 have h:=pay ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,uC9K⟩
 dsimp only [F385,holds,coords,R385,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give40 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):F386 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=128) (by decide))⟩
 dsimp only [F386,holds,coords,R386,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give41 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):F387 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=256) (by decide))⟩
 dsimp only [F387,holds,coords,R387,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give42 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):F388 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=512) (by decide))⟩
 dsimp only [F388,holds,coords,R388,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give43 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F389 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=1024) (by decide))⟩
 dsimp only [F389,holds,coords,R389,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give44 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F390 z:=by
 have h:=pay ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩ ⟨by decide,by decide,by decide,uBYe⟩
 dsimp only [F390,holds,coords,R390,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give45 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):F391 z:=by
 have h:=pay ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,uC9D⟩
 dsimp only [F391,holds,coords,R391,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give46 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):F392 z:=by
 have h:=pay ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBSi (P:=2048) (by decide))⟩⟩
 dsimp only [F392,holds,coords,R392,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give47 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):F393 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,(uD0U (P:=128) (by decide))⟩
 dsimp only [F393,holds,coords,R393,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give48 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F394 z:=by
 have h:=pay ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,(uBYW (P:=128) (by decide))⟩
 dsimp only [F394,holds,coords,R394,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give49 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F395 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,(uD0R (P:=128) (by decide))⟩
 dsimp only [F395,holds,coords,R395,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give50 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F396 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩ ⟨by decide,by decide,by decide,(uDdu (P:=128) (by decide))⟩
 dsimp only [F396,holds,coords,R396,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give51 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):F397 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩ ⟨by decide,by decide,by decide,uDdv⟩
 dsimp only [F397,holds,coords,R397,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give52 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):F398 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=512) (by decide))⟩
 dsimp only [F398,holds,coords,R398,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give53 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F399 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=1024) (by decide))⟩
 dsimp only [F399,holds,coords,R399,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give54 (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):F400 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=2048) (by decide))⟩
 dsimp only [F400,holds,coords,R400,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh325k6:MixRules62 .psi 32 ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ 483343:=mC [zc94,zc94,B3 2 0 (B7 0 (B2 36 0 zc23 zc84) zc47 zc108 (B2 42 0 (B7 1 zc12 zc25 zc109 (B8 0 zc31 zc100 zc40 (L _hm) zc24 zc42 zc41 zc37) zc20 zc80 zc54) zc88) zc14 zc107 (B2 42 0 (B7 1 zc12 zc25 zc110 (B8 0 zc31 zc100 zc68 (L (_x0 (_x0 (_x0 _h7 448 0xa024b851) 209 0x1c05bf0003d016fc00015fb7f) 68 0xf)) zc24 zc75 zc74 zc67) zc70 zc73 zc51) zc88)) (B2 36 0 zc23 zc90) zc106,B3 2 0 (B7 0 (B2 36 0 zc23 zc84) zc47 zc108 (B2 42 0 (B7 1 zc12 zc25 zc109 (B8 0 zc31 zc100 zc40 (L (_x2 _hm 510 0x320b79861 251 0x2b07cf40000a41f3d00000000001ede97d)) zc24 zc42 zc41 zc37) zc20 zc80 zc54) zc88) zc14 zc107 (B2 42 0 (B7 1 zc12 zc25 zc110 (B8 0 zc31 zc100 zc68 (L (_x0 _h7 68 0xf)) zc24 zc75 zc74 zc67) zc70 zc73 zc51) zc88)) (B2 36 0 zc23 zc90) zc106,B3 2 0 (L 0x6817de189528cce5a709aea2ba9821b2bf08600d1d4451839eede16600624c6d49c02f7416cc703f1fda9180341045fe0c31818b52e1d604d1d445180) (B2 36 0 zc23 (L 0x2bd414a64096777942ea181850395da514210dc8354700a5ae0318287f5d6c6007041ce81a4504bcd7f9d812e6f4404abf64141)) (B7 0 (L 0x693b86dfa021c24aa198801507f6d21202629420c4a802e050a139a00136822dac09005d291460aa4010586bd82c900d770c118d39a7e480596d2558de0151bf15207005fd5f951c1) (L 0x1d97bf98881c6eb7edfba0238774fca080ccea80ac9d2401805abeb189011ded0b61c120cb8c8cd0901b040c131cfc54f0806fe07d645e01830761dc70261baad5b201) (L 0x5dabbbbee810a75c4e6c2072c58e16668092c4ad5ee203493694878c9006855a73152411c8e79ef00900ae6864def2408fac30508e73ac5201102633784b90536fb9261c0b7900fdc7085714fd89a00) (L 0x48ad5b394891c79f0aff74a422a21b419c890c8962405bd728011ec85f5a5ea00d79c5c174241187843d5704a014285101252a9f172c9064f3b354546414ae8f4b3480130dd56ada03) (L 0x37919e46249224b789c2438985c8701081747d1c23ca6565e880072edadd7a022739a3d04802050813b93f92c7079b151565c2dd46cca602c0b00f39c2) (L 0x125f0d596b8a1ca3c8ba7f6a422d58b0ce2890c719a2766e3280134aa4ccd06a030428e4f052411a56401c6b4a015b2110128009edbbc9068c9d3128d6415cf30735880130dd56ada03) (L 0x10b4fb1e210a1c83447bd3ea42280f55836890c68ffc059a5280110ae3dcc36a02633e6bbae24117443adae54a0132a91012356c15f9c90639d1f96c1641468b1650c80130dd56ada03)),L 0x7d213306265d6984582f05d4f8601f484cc182bb613d22701990795c9c024ce35c0700525082e9c08b9a235c70073081d409af46048aa97badc0,zc93,zc93,L 0x2609b05370a5a2141481ae05105db5554285c4a050e2bdde14038e8918600bb6aa81814b5072060040417600f05084993a8183,zc111,zc111,L 0x55665775c23a8d6ce614f89519186205bfbf608f48b749812399f9ac70aeb2a30d8040b7f7e07048e07abc5c075104d7b9b6d8022811bd605fe1b14980] [B2 44 0 (L _hn) (L 0x99aeb8ed2043c7d9086708c14d28983211fb35248015149a3442017afe77a070a1ddd7c21c13cf7888f08049d446c7ba031034305de01cc31c15ffcd0c57049d5b18d4a00),L 0x104d49ae020365f4f9c77019b080e01c63877e67408023bbc2f78201d0e19ce170b97a7cc01c16103da6c98050bf214642031b803072b467201c042c4272c08059dde5061c0,L (_x0 (_x0 (_x0 _hn 368 0xafc9d48cf75cfa8c5c38283e2dec000c00000000085e61fef) 201 0x32c4b66f) 11 0x344e198cc004eeac8af),B2 44 0 (L (_x0 (_x0 (_xR _hn 4 445 0x1ad823e7) 197 0x5382023) 2 0xe1087c821d98a7ee50f7)) (L 0x53bb86152041f81a87670945d971c9c3e25a7104700c2d5671c20140e74369709273af521c1228e1bd8080445a1b02ba038d4205047011b1c31783a24770055bbe0d8a00),L 0x18c20e2e1c5a175852070042833d2a6243a17585207093cefa0c1c411e8dd66c89046ff690bf60215c446a90805c87426dca00dc5b8a904801263ce5b3a0329a83044cce5c36200184699c348061f6eddedc1,B3 3 0 (L 0x40f1000400) (L _ho) (L 0x262fb9b18514512b907006306137720314512b9071948f1fff1c01bf84f928804ca143205c221929928706c106a221c012e6f09c88019ba64011c07a1fb5c4709010811d9dbc3c70c7ec5c69dc0),L (_x2 _ho 384 0x70d79229f0099d70a691e0728434966f0c0000000000476c4a1f 0 0x191ee30503a1244876559880ff50bcc862025eb35f9663ee01420f7e12400080000000001),L (_x2 _ho 384 0x7a8354d2f0099d70a691e068d17add6f0c0000000000a42066af 0 0x191ee30503a1223fb49c9880ff50bcc862025eb35f9663ee01420f7e12400040000000001)] [B2 45 0 (L 0x3dbc28a79202e4596013881217248d01c2ced61cd928113cfd40fc824130820376d81111d6d3ca203c822b68fe8120c10c13c6452d3c804ff72819fe001a665a420490611495569e00) (L 0x31c13722ca025a0332e2700558841a8fa435a0332e2709f947a6826042c3672827e9049b19df5da0428fd7a4f480993360db4a00e31c2ebd71139c8c12428d58ae8064c780fed200173854c4d6906f06df92a200),B2 45 0 (L 0x33e4adb3bc9085371dfa5a2441a62533c08086f931f0aba44858f9f78c09057b4120b0a07c122cf710800476ceae94a441017c405dac06591202868b2fdd8802cd554399600b8648a3dc806cd554399600) (L 0x2559e0b78a023e31211270338e93003a033e3121127094f857f886041bf050d34e904622cf7efa074a43c588280255efcad5c433a23045f33719fa021afad24d4801ba9926ea200bfe22cd66805ba9926ea200),B2 45 0 (L 0x6d52b0e414908ea8fb0dee24440b26a72080914f7c20a6a44160d784eca0a07d4a54e3de0414f3eaa4c890b04faa9642003416c971c6910a065101127bc917ac90f2b052199e004a4abd70f4904867ffcacbe40) (B2 30 7 (L 0x24b53e6600bf25d9457f0c9b50f0c8099405cbf4d86079ef745443229bc50c457bbd446004b101694322366eb601e1071398125590a76005bf3bc980) (L 0x9fbe2942d1ca4636007fa9782b6002d0a53c070b472918d82ab8e62dc710770ae863602e9b4ae5870cbc1c8101c31049001071168081297c546070cf8e76821c26d40fa487008b3cd489a00)),B2 45 0 (L 0x137233da08087d777e2482428f0a3be808136afa1481c2e3e3d0970810fb85726a82412df755247811118b9530202aa18ab8a0801cb73cb8c20482e0304f14eeac820444f4da1c0801118b9530200) (B2 46 0 (L 0x13ab4262708b325ea01a02d4d08d6602e4a61429c3d4d08d660b9192144dc43292b914a804b4d20859c714dd374a68005fcf9e3dc4846204f412f069c2452b8c3c7049bc6e3cb2002d30ba18700b4c2e861c0) (B2 36 0 (B2 33 0 (B2 2 0 (L 0xe43a2408929e4298357c0300c02c11457f0c9b518af887f0d952500457bbd446004b1016944fb3bbc508c8a6f14112c69a8600846b37180) (B2 0 0 (L 0x2609b40859b3dd442db2165068e2ae94348268e513a808175124a92949431005d803d0429df4a50a171290025b04050a40f79540) (L 0x4c13640b8ec5f54f905b25507a848f37204ee2b4d422007b00790453be9450842e251411c523e060640f79540))) (B2 30 0 (L 0x10244172004400) (L 0xf99f93182238b4f7670962135b98077e696fa701d609d65825884d6e608e37aa069c449718a4e706ffd0c84bff55a61069081c19989c61112c955a1c2db76968626fab4d6c9c0))) (B2 35 0 zc23 (B2 34 0 (B2 32 0 (L 0x4002000400) (B2 0 0 (L 0x21487a5094b4eb0582cf17540ce8b7c51832ca6fbf61053d349181666227d27a8d43e0059d03494424a360c609d4303140296b14084bbd2cd8265bef0500f4433ed80) (L 0x9826c40861cd77186803bce50c922cd544e0a79a504750881ba1e95110011d803c5129df4a14221712850ca28340182200758501813ee940))) (L 0x1304d902ebc28a528f99a1944744581507a84819cc1a510801ec01e4114efa514210b894501003ad0264963c505e02af941140497504c0a5c940))))),B2 45 0 (L 0x3517b123020288188f7008122dc21301c2965440ba0810c65529370241220d1df7a818b65d0e2020034dd31c0701ec2488082045740304a0df4730201393e60c7d80141be8e60200) (L 0x51df01582cf8fdada70923e5c6980a0384f2670d23e5c6982593666fd71066d66e61a0116b520d171070154011c263a8bd6a7026d01e058435a20462dfc919c132b8e8b370135d4d241c0)] [zc104,zc105,L 0x45e9e011080444afbfb82021050dc8970bade40ad8411dcb556ce90680ee5421c467231d5e98023f02c841c29113ce4408108940c1fd1002b070447b7aac82011b48aeec48027dec60ac201,B2 30 14 (L 0x61cd771816016085144f8010466fabe06056247ad426453785049cc0231833fa36686130015880b450aec4aad404502034604a9828140) (L 0x13e11849080498be3a75c21957074a7085c8fab3ee043acabcfde8088a68968c6014bb3a60c704fd8cbaa9c04611a1560855be976c60490e2050b1f1f49c24645319f708a2a78461e00),L 0xd46a3e74201d0afd9607086ed806e9c21a7f1e7471363b6bbb320189e8394c7112347f86da00b893ccd470523ef9769c05995773508106840c1c03786f070b67952281c1108741bfd8018b09edc8201,B2 33 0 (B2 36 0 (B2 30 11 (B2 2 0 (L 0x2019c0860098071003003a0004040) (B2 30 10 zc101 (L 0x2609b10562f43078c37614a1219aa060b2ff925412171285064274114390fff85110011d803c50c77d3e541b41d840051fa9d180c306805084d7868180))) (L _hp)) (B2 30 11 (B2 30 10 zc101 (B2 34 0 (L 0x1e97d2e470b8b70add813657e10604565c8489c31454e8ee711a0412ff061860cfe820fd80919e4946056ec86a1804071a45008fbe18181162164ae700aee21741c0) (L 0x8036002801702180a1003004a00d802))) (L 0x2141159b08052c387541c51de1e73e2811ac702ebb20222c083f1d8062bb656b1c114a98e433802429ed3adc216432a12d8104278c17a8e394270d4daeedf5c3e801931604cf6cc8ffe00))) (B2 30 11 (L 0xa005c086028400c00c801600e800) (L (_x0 _hp 35 0x7))),B2 33 0 (B2 36 0 (B5 0 zc12 (B2 12 53 (L 0x1c874451471d12318ba9cc4a460855e6be9896529f0860f0015880b4505914de14031c714b60840b40da1c242f0785015a7b1018021b8cb4605068c9140) (B2 30 10 (L 0x97c18453289b89941cdbfe252289c2094440047600f141217128500bac28541e1cd04044796ff9816f1c3007528fd98215e10c50058e733980) (L 0x965e4bc61657e8fdd1cc82c496cd725bdcad0bdc15c1e7ca570cfd0811d27bb4c70484335221c06078adc3708787dbefca0257638236004b1708da202b8e95ee600f906a5d80))) (L 0x2609b107e3a2465290a74ee181299ad65144a186098020964550083a60541307683260d0011d803c50485c4a1409c15dd508c7394e180436b12c606d7e89014c1d105030e6bb940) zc35 zc35) (L 0x70549bc61571556741c4888fe5b61c49b4330f2011986fb12716586cee05c0212b6d13701b1bb28b5c118c141e0480cbd08115c7ac4c70462c22a21c06b73a4c770888b4a4be2008f6053147017a56bf981)) (B5 0 zc97 (L 0x58b49771c5161e648d482c85c23eb1a0233dab0ee71f1a880449c118d3e819880e5508144cc0bec70537f38921c01283de6318097641daa6204139f7c5128046d20e43520113bf8292700d8e85d72a02) zc99 zc87 zc87),B2 33 0 (B5 0 (B2 36 0 zc23 (L 0x7ab1bf747159368b61c2042e6b4fe071c5471abf572411981e54498086bdebec62021c0d191728018e0cf5a5a009d968d6b6814ce70c117ca18624809a2172dd8e02210c74d00890d9d3ec069c1)) (L _hq) (L 0xc35a40a471442a37b172001c44f5a960900a47db73220976e318f6c8010793667442414bac4e4a1808abbfe42e20231e9ee03c802fef82b80200d2a172bec81548b0c125e09509480aedd3016ee023ba1bd8ea890753b914f1c3) zc33 zc33) (B5 0 zc97 (L (_x0 _hq 88 0x9)) zc99 zc87 zc87),B5 0 (L 0x240f28ff52058a3d42076491295956fde206279dd6b014900804cd328c3281205de8772c9087ecf50a9624229f741f7c490106e91048e240aa6ee93e64914f2af1011bf763610490536c2014c7e4117ca2277188a006bf4c0bd201) (L 0x23076bd47148bc0754f20c287cea060805415605f1c27b2fd258705abba8611c215411997c8062cea0ce1c3ebc205b2ad7411c111cd7687d8055b0a958a200123b175c700f846f9f3202) (L 0x15d7c91e88917f1fa369e0a408d1d379ca2901264679304242159bb106b391d7383025ec1a81589a9c68889093342c21bc2425e26a5f9559027342daf296401c014015ec3a164c0610143c33ad168907003c707732413aea269f7f0a014a06eeae203) zc32 zc32,B3 4 0 (L 0x21ca16641c4519a39a608564bd5f1c41f110b06c80453cf0d5dc21dc8c7a0705e8c6fdd9c0265a6d1470461592189c089312e30710e40811a4635707061e0a0c1819f7d7a907045fdd5505c0) (L 0x1e5bae1c705d7ac86d8a8b48cbc0705169197984184b50dd7025770ac58114cdc1757006a36db99c4ee105b6d37c981235d01a6045236ba51c17c5cccc604937645d80) (B2 33 0 (B5 0 (B2 36 0 zc23 (L 0x17732306312b741a1813a7355509914de1423925fda6053aa61018fee51c60f0015880b4504721d114273c10286005bd0ebd8091567d860860160941)) (B2 30 20 (L 0x3001401801440d401d800) (B2 11 0 (L 0x8373e017084473df11982039c84422f7015f2bf642601c3247836080cddc0c1198dd3f908060f2e4341c22b25dbbf5c9021333f5ea20199c97e7e7004bb44fd632421358dbafa8004f96dbc92240) (L 0x2aae6d263626b3abd81645378511b321614117ade7260f0015880b4504721d114267d823c601fc326d407a80b886045145e018035c6f250092b432980663e3be6020ee40d180))) (B2 30 20 (L 0x400800600510350051005800) (B2 11 0 (B4 1 zc31 (B2 30 21 (B2 0 45 (L 0x3a11740110049c4a1a102803400880411000a040) (L 0x2741a4077fd07d4a419418a608d3eae018121712850a6978094315ae99860d0011d803c506609b1021799cf06051af181980b5fa240affb31d43494f84009c15dd180)) (L 0xc020c0a600500130004036002400)) (L 0x1defac8a73283cb9d42dc3f4405a63499181a16a0d52328415d1cbd6604780e939823b6d79f47031d4f2318049a685f3719c483394048c34f7b700ba7603c1c1) (B2 30 21 (L 0x1401801440d4020c023005800) (L 0x6396fea629a887d9182f6d594b607a860614312532666008af9639851c1073a0691414290f450b34658418012872bf600406ed041c95593c82602db0b2b180))) (L 0x30604021008800))) zc58 zc58) (B5 0 zc97 (L 0x40d5352c2014ea901a62888bc0f432011cee9d19708e77b40e1c418717a1e4807acebc621c36ec204cc339f51c11074b0e4708f7f1ae0a200c57ef87b7189c3c13da201c6bcda46005c966f74202) zc99 zc87 zc87)),B3 5 0 (L 0x85eed2f4704820ea165ca2612031608044c24062dc2224a8784705cce7d67dc026a3c13b7054ef0b81dc0853d84e2711068811e3ffd86704d004fa9806ce207327078c0af5580) (L 0x3e5d7abe60900784017f0c2433b404697681c427a207b09281d2f08ef50810c830d4290a402344b1cb949048be50b758a402e795fc708107a1c101e12569e90806b3162d01c3ff3957060800a54ed8b1e01) (L 0x10cf50741c11083c96070be9058542e1a71b51050594547a01b150e2060844f96281c11d6984517007f90b101c145c8749871484081f361ef0604689aa41811d67a4b07022945ec180),L 0xfbf4fce80801dc631960203e131fb4071d09e6d17e024133e9f211c8090115e380201db14a568080215360e702017bd2de700800e437df202047b00304e2c9cd402017542a547700c843a840200] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5014 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):F5014 z:=by
 have h:=pay ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ (483343) ⟨by decide,by decide,by decide,cast75xh325k6⟩
 dsimp only [F5014,holds,coords,R5014,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5194 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F5194 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp495k1:Rules53 .p 64 ⟨100000500,97895237,-95070155,24030841,53162256,-77192957,-22269633,0,6751082,108085548,1409826,15446281,-23959546,0,791976,1843478,2543555⟩:=rC [L _hr,L (_x0 _hr 106 0x1),B3 2 0 (L 0xbf7fd751c66866f8c6087a6cba3ba02157d9d8b7056dae1e180274662060050ce6695c36322036c36ae35c015985703a801290b7b21c034101f88ce71803b060f6f70450ce6695c0) (L _hs) (B2 42 0 (B7 0 (L (_x2 _hs 188 0xa799f46303458760a008586493000259003f402249046467ab479cfc0432a33945 39 0x1)) (L 0x20dacb018806dad0cd41c541d7f04b7067ff0b481c044bb2b8070c4e4bc2f6524053c7f90a8802cbf10121c181f505de08016c080dcbda5107011731194ee0121be567c70501f4f057201) (L _ht) (B7 1 zc23 zc12 (L (_x2 _h8 187 0xbe73ec004891a21 8 0x4f915b891681)) zc27 (L 0xcc6d245206b93c4181807ebc514e742b541708458500c15a8143c28b378600b895de9825b65fe86010009b3f0c500c73b485831caf1e50f95c9900) (L 0x1310cc518314b5a29a712f10a5c1813837724614652d2ed813139e686005497981835e136008701362a914227fc9f58700704043eb9546005729ef9dc32b0b3050cac15c940) (L 0x50df74f1c3199120827107fbeb3e1c18886a7c614f5b6df581778c9d8600cd7028183e0a0da7870043484301c2611c5e687011040a4f2fcc600d3aefcc5c3d7292c50cac15c940)) (L 0xa364340a2022c9616c60e948b7e71c5416cd6f170642685461c03e1f53a0700d3df6991c21468ed566c9008b8277b9a0275761412880149080c784066c700fdd31a0160335d9245e700c3a87941a02) (B7 1 zc23 zc12 (L _hu) zc27 (L 0x1823d24983176d305e7170e53c94034060ee6145b2ebbd8138422c060060ad4018360824e0070868b70ba9c02db2ff4070080404d9f86060062167a3dc35ddf2050fe94c0140) (L 0x112705f1832b963a8a7106b954dc1c16866f8c614bbe6325815b6b8786009d1988183ab30ed44708a3d8251804a42dec8700d0407e2339c600a1e02ab5c32b0b3050d582ed940) (L 0x38e0f851834ac2d2e271142bac8c1c1e8e5b4c615a328e6581cbefdf86015e740818317941bb788004744d3c1c2a5a8dd48701d0401196245c701691b72f5c3d7292c50d582ed940)) (B7 1 zc23 zc12 (L (_x0 (_x0 (_x0 _hu 399 0x61500000009d4000001a5f) 187 0x185c0000012dd) 10 0x2ec000000a9)) zc27 (L 0x32922ad4386aa2e061527d03540f748c9515ae3ea9411194adc601e36241431eacba2570a2a48f9180e47efc46028001841d9e601e8d5b31832044b350d2d2bdd40) (L 0x1be8709436ede77a6108f6a381808f7aa403e01739456f25855078422c14060ad4050c666aae21c231751ea602db2ff418080004d9f861806355e6d61f95db100) (L 0xfa276e9833703ac267123da8e0180b34cfa501d527b19853436453605c211601803056a0060f33557101c2296527527016d97fa01c0401026cfc3018031752b9371ce576c140))) (B7 0 zc97 (L 0x73484d8600598cf87220580f0a1ad7044ffe16902008976570070ca1e673b89240a78ff215080840fa82ef0240b602006e5ed2882008b6c98b8d8051c89f1f1c835625d8e0809e04ac909201) (L (_x0 (_xL _ht 34 485 0x1c5145) 0 0x47a1ba002939be24662d974d198becbf9dffa618155e382a61c9f27e78d4542158316d43)) (L 0x81deb298950abbf860601faf14539d0ad505c21161403056a050deb5de61803a7d7fe6096d97fa18040026cfc314031ced2160c6b8d9d1804339240620ac191143) (L 0x5bff8050709ae4f11431797448471656a51dd8114a84c2870237f9d81807fcc52c608ba42f195200511698b2708431ee6e6200bc10072024cd1c0910ccdc37084567a418a7b05c9a601be335149c2) (L 0x28279ac1861c2785a6023295b81803c6c48060f3d93cd91c049a75c58709c8fdf881c050103083b3c18037fbc0b67045056b1981cd4e274470125793ecdc563704a967085e9d49d83) (L 0xa6dfda81c6f9dfdaa60a8b7cc3181504f35861d194adc1801e3624060d8575a401c0ff7b2dc608e47efc41c028101841d9e1801cdf1c88705ce8569414943e97a70186685ed8535438cb4708403328583))),L 0x3217bbd423891747072900fd78184807da40604807da54138422c060060ad401834c43c5a070197b2d41822ceaa05170080404d9f8606065cde36181,B3 2 0 zc103 (L 0x6b51a3e625413cd61884652b7060078d8901805dbf47560a67b10e69c018429f79708e47efc41c028101841d9e18017883ff87004aff6c581) (L 0xda7d62c4a818805e9c51205e34e3f36704706836ea200c12a29607018be3c0fb202387be7b2f090043e361c6200df038c3608045b4f25006240ffc2009b183c3d2009d8ffe2cf801a6484551c0),L 0x4b3b8ad1c52dd5cf20710c58bc961c116eaded608c15a80183271de120700a0759cb1c02a4888e87056d97fa01c0401007b90fbb5c09b3f0c0601c21160182,L 0xe3a6b7d8dedb3520607df53401841aca321605c211601803056a0060c9c778481c03aec49e0701aca32101c157d763a17010040165133007026cfc30183,L 0x1b9ec2a11c8125e1a5c7104b8e4718142ed48d605a5f04a1802d51360605e1f81351c310a86ea2480556be7a61c03c10085b200d80918b1b4600916198e5c0] [B2 44 0 (L 0xb73f2a6108046b963a17024612dd4f80f091b50f5cc5dc121bbad6208039f7e1e01c04066e8007005d9f04e0de4365fa6fd908044cc0c02e8b26d908076cda819c200) (L 0x286ffaf3281d0b98ca8da06cfef3ed605b8660071c02f4cc390701ffd6c21804a7f5df29806ed686885c33ea2025fa4c4f9c0262e2937700b2de9b10a00),L 0x99a312e020017454991409039d2680002022668c4b808089d13cd7602461a38fae61804e2cac160200185ba6a00804ab7ab1c046402e0e653e809108100c04e3ac50c0800d2409a0c201,L 0x27a80402c2c426985b09f4e861a7a8811518d0860bffdc3918011231fb87085f563d91c1c000746f491809103e05044e3bc2580,L 0x560c88060196d8e901c3560c8806251c90db5817084580600c15a80181395973467016d97fa01c0346a00067007e02d1a1c02deaefe870500409b3f0c0601ddde23580] [B2 45 0 (L 0x44be5631c7123a7fc0707a615bd483139e686005497981831124316a710704043eb9546010b78ea1801ca2642870624f81c180) (L 0x1fe185c40804a7a97788b6421fe185c40808ab9a29072e4610efcf10280d56fd6dc120024d683ff08087e13ec25e6409efcf1829810c318c0764f940d28006e3800426a40473635b2dc9048cdd781e3a40),B2 45 0 (L 0x5cdf28c0718f455d19b22474cd622bcf491bdac310f9c3aacee8170810b61e3ec822446128303aeb2565e201496180a40802281392f2600faa30f0b88044d34f334e640) (L 0x183969e408046f265f88f642183969e4080875c09268ee46cde8041270ce5980d112031391233349901a9b32bfe60420a63013cc8c61ca0118a8b0af08004071fc72aa40202b6d779c9044ecb7d43ba40),B2 45 0 (L 0x1489281462890c3c071cd102ae81c6da314950dc211601803056a0060c71168081c4401026cfc3018215f105060adb2ff4180) (L 0x3bae69b81c1d727222a080bbae69b81c2f47454b10819fb4a829dc31c59582c08030b74d401c2817fc9ac0800d2409a0c20410203009c758a1820233959f010809707329f4200),L 0xa42d70f1c35de80c7d7056e00c45b803092438c06dc6309c31d954c8125c014c7df997119840f76c7b2602cd4bb11804d0a0f0605a27cc581c0,B2 45 0 (L 0x75d893c61df72fa81815dac1b5285463421809103e0505d2f59c984c000746f4918027a83a8600e8de92180) (L 0x3a924e40704e13c7095e023a924e40708fadd4d346061f1db99270dd80b3931c0fdcc2526048b5861f9c023928217b8036b3c8d2dc44322028b4e8059c013053ac5480072e1b432a00)] [zc38,zc39,L 0x311a3d91878956cdf6208ca56e18214dbfc4370210c82212272de71050403083b3c603c6c4814178f4c3460096d49d01c1,L 0x112f958c71ca2095159c83139e6860054979818297bff1508b1052aa9c41c1010fae55181a3a64dc600cb93d701c1,B2 30 25 (L 0x75d893c61c4dd30821c613d47a84710d25293183231c46447130001d1bd246005463421809103e0505c4beafd8035156cd070465879201c0) (B2 33 0 (B4 1 (L 0x447aa825207204006be881c951bbd87203432e4c2470c521da2a72041cc20116f54991c0328b738870056dba781c1659a3773708b4af3016201286e06c60049accea4200) (L 0x1350a3e185f4106c3131b18571688a461cab2650f1c8bda44cc60f0001d1bd246005463421809103e0503031c654224038058700d38eb7c1c027a5ba00702f69170180) (L 0x44051f181216a5e461559a8ab18721c079461d4a7cc718440026cfc3140708458500c15a8141144a2dd60127619418127045b060d0677a8181) (L 0xe4d348e4124779ebb3904491de8952acb524743ff11fb6c91174d0c0e215c0a9c8028f6eed9e200466526e208045688822d36402e3ab461080659ec0172424198603058701359f77be202)) (L 0x9d20c51873735e9461d4bed9d1872db2ff46099a287218140026cfc3140708458500c15a8141e22d0150992381218212e58606059ab38143)),B2 33 0 (B2 30 22 (B2 11 0 (L 0x9d20c5187c31831ad8ce67d823056a05064cb2c51831090b59c7110009b3f0c501c211614132b189d6006dac2d41c2109053d07033d7a72180) (L _hv)) (L 0x4d428f86144959101b0a95c4616c295ad18717cf787b706440f8145125644085f557541c1c000746f491801518d086044e47fbd81c4cabf860484829e81c0)) (L (_x0 (_x0 (_xL _hv 38 421 0x7b4b643) 266 0xffc78c1) 0 0xf7d4776674537004e1c3)),B2 33 0 (B5 0 (L 0x5b011c1c92451dfda61a9691d70fb71bc206f89e0c3e7058d99a977202aa28cab3701f734d37d6001f13c187c090108acb27a4e45388a3022497a9c7a002ab406c908007caa4f3d464296d9c47ccc9045a7772f8a01) (L 0x1ce3a21b0e2455d0c6758ac905f3460ad9224524090aa31491aad1b6c69a011f8ded59c890ce8a99eeb20085172844ba90056e1adf86ea8511f2c400ae265d4a1240d8e5b10e08029bd459f4464232c5fb61cf8a060db618f1203) (L 0x51a7a8c9b8918c168f140bad2f84e4c908f225ce21c319769d4b5491551a4c31ca01164c09dc4890f6e494826200649f33d0de9004d0b17a2d8a85caec3007b0edd9712409943a86e0801ca2be3430e4222bbb8555d8a0508ffd222203) zc30 zc30) (L 0x1824ccd871531081373d7e1c70942aefe1837876d04615bee2901697c128610402e0181c084b1a33c7074ac107181131e23f8704f040918b1b4600b544d81801f91b10770a603b6de1c58204ce860347958861c1),B2 33 0 (B5 0 (L 0x49850f443d28514ce6b19e4ea1d236f457c2061310b22b779054135af803240227faad3d0904ae4debdb3e4043a93c59b99009885915bb8280387f7392c4fa14b6b49016ecc487bf69009227b9c4f5682b674f2cd2bca048acb92d32a41) (B2 30 21 (B2 11 0 (L 0x274831462201faf1451115a24f705c21161403056a05099830511811e3c9906067994a518340066cfc314031ced2160dab889d1802b06445017e34d918219aff0c870042beb8e1c0) (L 0x1688bf30714897cac61c8706ee4861d89cf341802a4bcc060ced7fd94046bd62547053c904395c3381061f5caa1802b94f7ce70b62988489c125a57b8605867b19a5c1d8da7550270284319c0)) (L 0x19c0da861cebb127986807ebc519677931d80708458500c15a814427407026061fa4e5d818ea8da66050019b3f0c500c73b485821517796e700fbfd5f9802b0644505b4153bd807a102175676580)) (B2 30 21 (B2 2 0 (L 0x4021008c00) (L 0x4d428f8617d041b0c4c6c618605f0d18597de155045463421809103e05085736c5f1c12ffef00604f1795e21c3c004746f49180956c763608b7537f81c042159880702044b314311245146005aa45af1c0)) (L 0x19c0da861cebb127986807ebc518dfeef7580708458500c15a81426a20e40122e37798119a587e6110019b3f0c500c73b4858212f950847007c0a5271c02b06445053ede081807a1014c071e980)) (L 0x2b5d322a4d8a149b798d7c7c28128e9af29c5aa1b617397c412455a6cb60351906f5d59fa4a2405164ac736090d4906e8d193a807d36b528d12a0d1bc09e90572816bc3c404415a0f796d28057e91e8486fa086de3f246abe2c12d772c8df490085cb93852243) (L 0x52dbb7ef65a2c5416b89c604bd93cce9c612c6675ab82c65ca149456182235e815a80a236898a009b85e0a16828224d567630cea00a528bb80e242c04b9a8713f568b0f8381fea5a2281337a64505f37c81458b28029c3cdff49e9b0b43020edb1d22c113cf59d97c6a004614716765a83)) (B5 0 zc97 (L 0x39f1eba1852dc20484939511c6484749c61973bfa5403f4a7186006cc2e81844d5e7c30704cd6c8b11c3241055d4ddb1801c04562970a2e8ca721c551a24e4601a5e96c41c118338646047c833351c1) (L 0x80910444003008402) (L 0x40310344005010401) (L 0x40310344005010401)),L 0x1392a20fe89146ab814deda414c32d11bd808eeca3e3aa0361a851c1c814b0f216d820155839521880092f357e82027a6496a44800642d4b91da4035c9604dd290c87350c7c3a4130a4301d7f46a3b20018e1398f35905dde0e0542240,B3 4 0 (L 0xf931f86e2074beb5d0c68185ddad01b271e39070132a58701c22316a5818800bbb58140344be52be81596080f635fd08700a35f6a1c2012432f39608046748d1f5c0) (L 0x1978cfef881f2e34d259c6c0f12e50523d74441c2e8ff0d5070356101061c0181e25c0700648e52ffa0529820192ab8721c010b30daf080532188f81c11f582bc07004dfc060dc1) (L 0x13a418a1874556af26195268d01e108b050182b5014225357c8602a4d181405c5a31a6160001367e18600ce06d418218c16e0602ca9de540),B3 5 0 (L 0x1d7624f1873e585eb6205463421809103e05061dde9ed803056edb604b2e52b1806c4b7266130001d1bd2460067036a180bb42550604789d32180) (L 0x75d893c61dfe5c9a1861c20314df91469803840040247fce0185c000746f4918019c0da86085463421809103e05013d48dd41) (L 0x23e7fd04881fb5dd5329c6427778d6059b63e1c1c02c2f2e407060a461dc1c0eb05c7e870213bbc681c032e548f42814ea0808de7a0f8701f630a4c1c12a53ffe908025c9c31f5c0),L 0x7d54d800205934eb8b0081d3190f9a020618a37f4604697c1280200b544d8007057df6294020050eec1000800c51bfa01c08349dcb00817c00802462c6d00800a845bddf601] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5154 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F5154 z:=by
 have h:=pay ⟨100000500,97895237,-95070155,24030841,53162256,-77192957,-22269633,0,6751082,108085548,1409826,15446281,-23959546,0,791976,1843478,2543555⟩ ⟨by decide,by decide,by decide,cast75xp495k1⟩
 dsimp only [F5154,holds,coords,R5154,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5143 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F5143 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75tj394k0:uAos .skip 64 ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ 0 1263574:=aC [L 0x3f388f1463b953050e2c40910aeb5306ced5bd803b94a55084f9a0d98020009a3eb14432ae8a500428122981,L 0x4e1e1b18a18b2024427ad4580186cec9bd803b94a55008008113e6836600800268fac505347d814232ae8a5004280a2981,B7 0 (L 0xaf438d860c4103e324a059e903f66096b7bc5b9c03be8915a708d27e7c8de0011c93fc1f80041745c3420021a54f4fd8008eb93634a00396201148e6591c3ef0f282c706729e06981) (L 0x3285ea431c18d97f24b0805f1754eb4205b423dbd7708add29d4c203172efc82549027dffc2ca200958535d788044440969342401b703008440bfe820378d74504780668e5b36f201) (L 0x182a1feb5c443f1fb10706222f2859c5a3cfc36608bed93fa9c3241126d8280139dbb399c046ead190703c3232bb9c012bc01ad680078880244d40ec70e0a3737e1c16cb65e860907fa1c580) (L 0x2b448ba57007141b698147e5abe8704d508d551c5596347e6084a705ab1c3841d12ec70111387669c026dd2c30705d3a90f51c0bc1038a304a1833483cd7a7049d27e3d83) (L 0x2f3a071471916c206c9c54853eea60861677139c3129d8220f800a89af675c01f1e9a107035af2ce58098fc11f2703d840128707a470d07b4aa01c1365b2f4600cbd5f131c2) (B3 2 0 (L 0x17811f4303a411b1785055691521ba69112029776bd4aa80c84f0deac324022beed81339012b9f5a414a413b7914fe169017e88c0733dbdf6c80c719834df1a4113337ae0980c7f3a55b0a00) zc12 (L 0x2c2c7426a39b2d51c12913beeb715c1a232582e5a6e1560e89f43918035d39098702624b3f49c15a2c834b7024440aebb03660cace15d29c1229b6cb60d1a389140)) (L 0x7da03da5cb7244e0357059c53f5d9ae411e12b4533890c43c9c9a9c241433292b5c80aa0860d322032be5d68ad89009d38a8baca403b7c5b93a19050811cd48e2406a28301ffb0755c2031eb2c50b049045ea78d1c203),L 0x1f9c6a5461dc9825112216ed4819574550f676e21401dca0d50a7cd06d4010004d1f59411ea63d5048502d141,L 0x1ada4348729bc50c940c07e7f260f784201413784240916bff718324247eca70163739b9821b5cf4a4700b04035058c86095fe535d81,L 0xf3cf60e1c63aa9df2070c47b65a59c02598cc9670c8f6b0b01c18f6b0b5084d9b4351c37103505e700a2f12229c279e3e4ac7031040ec2ffd860841fafa15c0,L 0x3b07791411d1b854600624afc1851f63f7460137b99142215d005087a15b942caba2850756b6e1435ae462c6053e6836180800268fac1431bc2ff560986340540,zc65,zc65,L 0xd7b07771c1322f3eec70278c2b641c5d7c4d54c70046a67271c58a3831960946439861c1113d7e48709648ba781c01f6b18754804801bedba200338200f83ce341c2b109be337084a92393dc0,L 0x93707a01c53676e200711f195b01811b3b56f6084c05cf01c420e60aa0701949c1401c1776714407030040e75e0806053172f1d8028454a6870892ba80180,L 0x9eb871c608a8f0e121c53b19b5ec700ce4db2183459b700604801e7b98215c6ff4c71082f1f7d1c07bc4c48070623431cd1c0dc1004246efa1c12e8e8ae3704dd0883580] [L (_x0 (_x0 (_x0 _he 498 0x203e4a801) 165 0x7c00caf) 42 0x1),L 0x13fb9e728090cb4d5e4dc60020e5d05808184c65669b024216406d18780a0aa7ef20201f5526149f8047888c0efc24352803018da99dc020119a72559c0905a9b359da200,L 0x3da6faab580a40e01701c0c9f784f0b80e40e01701c312cb1fc0709c9658e0d6029bb1fd2b7089e616f402013d4d96b4b805c09108d020319003007880f9802017c60b5180804c11986b8200,zc59,zc59,L _hw,L (_x2 _hw 509 0x1c01d47 165 0x14012c1),L (_x2 _hw 158 0x47260d5576468f9052382231a49a82f7c668e5f49da5ea8eac7778dc8deae39e76ce05d9777a5dc8be4403c7e41ab9 42 0x1)] [B2 45 0 (L 0x226c0d249a9084e9c646092446d5217ac7088c5f0856024014fef537680cae4e0915a241e861a5a97132e203442a031626bdef4c9120208c09adb57aac80865d3e331e0022939cf8d290793f41774600) (L 0x6964959326428ba596d470076f7363b3a438ba596d47085b478248e244159667328a90445e032c9a047dd1dd07580b11648ce92001e5ae13708113dc4c05fbadbf7680b3d3d1922a0021e0ee7f11904534848d3fe40),B2 45 0 (L 0xdf34bee700908d1980c7a0244509a528c080a7098d33c02445b3c7178c0905068460e260412261661d790889968a33024042c3063bc091082e0100276d661d0090c86af7cdea640168bcb44f9908a2c7869b4240) (L 0x9332d15c602b33c49460074594787a03b33c4946086c6d72de204139967f7a804487dbb95c710eeeda248008f00c3c1c45d9201c2fc4999c3942f527d70051970f79e001767945b980451970f79e00),B2 45 0 (L 0x8041705bd59088ee4e5d3da44315e0bcda809820a0c3cc2444261a3520c904ab497c672041c00fbfa9590b188d5733a002d1368b6cc91050ff5001866b1007e90d044ad4e7201168bcb44f99047003efea5640) (L 0x13310664a808436c3191c0a1095565c80c436c3191c245c7160008006df00e89c385c609a1c8054aa0d95dc418fb68a5e80adf12d679c0606f12a0713f18801301f19848115cad1e47e00123a7c2c12905c09ac0df600),L 0x1fb761617087c7e5dd5c01d5dd404b880c12f5ac25608b880c2d4080386004c8902585188131c5195323dc0137cc50610cc403d74fa260d4318afd82,B2 45 0 (L 0x78facd0ae79089aa96aa24a4431448c41e8098427ecb042444af714a2c4904b3a8beaee041e80e6da5790471d325412005265d369a800c1d6afd012441461f400623f40dbaa4229379521739007a039b695e40) (L 0x67938e40708f2a51ccdc218dfe4045c46bb99c218dfe40898da1ac1c036e43b160c742c6411c174ffd3513a34727d823ac0d390700e0ad9418493102c48ff8982465d153b703a34727d80)] [zc104,zc105,L 0x1d90ca6e10913b9303ea9c2bf8e661b48106baa66a3b241ea42cef67108fb129fe7a40ab8bc6f3c804f0338c34a002064939050911e840c093170796080b054b159420163b167e158007f0d42f78241,L 0x6c2d484c7069000ba45ca6fd79bc07046fd79bd8258e4200a7046d0b695ba00205804088815374ea043822010e87f2b1c36571db4f700848f426fa01,L 0x2a93fdbb880444f196b9c2110de927708426d44536042415cd9d280448535d11c43b351e6138032e9defa1c23e88d64ec812cb080d7668ac870c46c6bdb7201c8e8ce727010347a6f5201,L 0xfaa02cc6045ef1c945ca1031354070503135542cde510a604fc8b9db9c01e5004093b1cece9c482102729eab184eae984f60132f652f9c1,L 0,L 0xf3cac38008153ab4ce2aa017b217771709bebb0a99c36204bebe08091e504639a0050e8c4936805e92e4851c2223ff34208085f985f2b20031af0a46c802072a51ab20515a0300683c5cf02033ae74b9cc8092a15cbb8200,L 0x20a449a48c24525697ca4989046f3d7a0e72423e1da53e480e8cf0191120336de58a914904dd15f8e620216ddbf43009046e79d6b17a40146207ff06900447142314a404ac25fe3fc9179c00c01165d21a009085fd770f66642,L 0x13f7e4088090075e4625e02431277a3e4081c4dd7f8d60241160b54c4680b0b3b89c0201249215f100900478356a10241a8ff232808006fffb0a02047b0030250e0f48020211850a5ea39044029562e8e41,L 0x3be7ac198090161ad271a02433766ebac081ce987ea8202414221fe4d2808921b29d402416db641d300900d68a03e302411fafd697809014fff11e0204171004006f2a2dd80242124264c8239008052ac5d1a41,L 0x2f569a6008149fbf204402403af2312f0090c93bd1f2020726ebfc6b00904b05aa6232021859dc4e009052490af88024023c1ab5080904547f9194024037ffd8500813d800c0128707a400908431ebfd48e41] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5128j (z:Site74) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 64 d C E -> 0<=T0 64 z d+C*z.mix+E*J):F5128 z:=by
 have h:=pay ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ (0) (1263574) ⟨by decide,by decide,by decide,jet75tj394k0⟩
 dsimp only [F5128,holds,coords,R5128,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1263574:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs778k5:RulesSp73 .f 512 ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ 3798034471:=spC [L 0x1f443461013eb10089cc526b5338700932900c9c23aade82c700402ebfd120600ee5d7429c1,L 0x130330be9c34c0c8b8c7013ffe317512454c0c4550bb7543090203522c050f70900944f52c9924098188a00704ec8d0ff16240102207b76733a1600,L 0xc95830126507099c5bc95d506004cb9e9142059ef25d508ebfd1201c21265138388084f78fc2a201eab7a0b070100027bc97bd7044f867c81c0] [L 0xb009b8840090d0e8c863c7e43df84904000903fa13c8c0024216866f60400a00dd07e1ef8028126e433ee180961fb9b000241188b801ee191980080b009b884009050986a7800240,L 0xdcbd82760090b1c5ee4b6c643a4d6a814009004e4cb697002822266accc200a00bfb0edd980281300f6034f80961fb9b000241a72b8d84f81980080b009b8840090544348fac0240,L 0x57bf9e55f6462bfebf31a691875156ac73e4031aeb10b63909a0ae55175a407c8321d684906215aec9dc2eb1114ee080494a53e7e1240248352ae57901a221a999c375949090f803fc42] [B2 45 0 (L 0x587ee60672280161fb8ddbb6a184e205211c7e8020b20573ba9a0daaa8285a12a814064e17a281161fb9819ca414232ee562e901502760c50e405da27a906f9169f4825c85341e1490561fb9819ca40) (L 0x161fb93b7b6a19ed3a4aebda40ea498a57d290cb6949dff12a8121e2705da81108cbb67282426f7089c5579045364e6514a4447d204592fe1a74a405a9d0d0c4c90561fb9819ca40),B2 45 0 zc34 (L 0x9295d8a25e461b5da2e752900cffbc5011a421659cc66fb9028853e781ba416e8a1e3871c8a0ddd2e76414a08069c6813fc42eb1114ee0803aff43889a008c0944c4707aff43889a00),B2 45 0 zc34 (L 0xdb040771164628e33eb0f690136c074a74a427a3cc74971903c8ad8d192a41d194963671057cde8f282427255b4057805ba723994a0417d20c592fe1a74a4059a8f8104c904b0fdca99ca40),L 0x2108e4449c25cc7040ee4c11006e561181716935aa051c013932da5c80cf412173f2011e829f861c60639786a011bdee15c711802587ee6c07076fbf7fd9c0,B2 45 0 (L 0x318c48802200c6311bd6681af056fd85e0013ad9972f190d00c9e43a6a41264ac566710c6312200a012b8e8f99e8012d5d5056e003367221e7815944119f87a6b4800c6312200a00) (L 0xae8f6f5e9818b0fdca920246149ad502809009c996d2e02437a09c52d809054c926fa5c4b0fdcd800808684b2e85024137bdc2b808130041b25fc34e9802c3f73600200)] [L (_x0 _ha 28 0xf),L (_x0 _ha 66 0x3),L 0x93bc2aa5a42866d5cbb89be903a7368d7ea037f3c3f9d5bca0525094ce5a04241e29a6364a09e9ab2ef3aa40241e29a6364a04469a8f50132831010307b3a43c4802416853d7283990354ef4e102241,L 0x653d5ad1ca405abef65acdea2d85e97a8848a815e1caa7e780b381dc4dc02412c9500e4e4ea0cb8a7d940b0284fa0587fc7a9037e082948d6e5553900a46461b7b8281,L 0x75d5f5446691ab1857f69c3772eb56c0a9004e6d6641e42811135d21dc811da095a910243768256a4409105072e8b5fa402a82089cb60df402411404d7dc71901449af24e8241,B2 30 179 (B2 33 0 (L 0x8e5c9f03a00f4a004007369baeee05865d5230719e9482937e2b4070596cb3bed2038949f6bc281235f38461a00a00cb6f2adbee00ede73c5cc80bbbef41eca00) (L 0xa005c086024400c0068022005803)) (L 0x1ba869718641caea24081853f31e342033daab3b3080cdf0d2837e013aff4480705c79b0ca9c371e6c32a708b867153220138985a09c801003a54240677093ea515f9a00),B2 33 0 (L 0x8423911271db97b04edc61de09827080cdd43008aa011ba8aba6156ce2d5b1c04b8eb4037308ed85c1111aa2044811801587ee6c0701658c3185c2192742e7a80088de8081200) (L 0x294b1d55a81c89f67189e069562f8c3080c4c45f55daa418a4b5a26192ef65007e03ae157804721053262041e1046e9ea0702001beef3de5809f7113a18a051c8414c98800e41735ed201),L 0x365ea25b6891a58c89906424627d5a40312c4f20d9a4316c28f435c0a0444fcf49460224698c470090c4b19145562406d999695ea9189e08224c76a83e790a965f1c9a6240,L 0x494bba77fc919e9c47975d24613792dd6cf90347d488211e431f8fa9428b2a0450054ff6202311663fe809044775ecf616405f47e69d780197d9a53b600826c378bab918d50811ee99c53a4905eeaabb9b3240,L 0x932901a4002866cefcbbe009006b8f7e37802838bbaff82e00a0557db5d1ca02ebfd1200009045bf2c83c80282149c8b15c00a005bf2c83c80281497915da0090c4000c1143f6809639a05e2b8fee8e641,L 0x528215b37b2a1af589c8b9464038df7e521b5a086dd9ad3e55a80135eff2dd6ffb0747d0e278a022113eedfe40a04dbf110f879682275bf89841ea00dbf110f8796812a440750c8f88c11076ae6dce2a02d328420ada41,L 0x39dcd2dc00246372f609d800a19faac9ac00240260a06a6000a08497915da00280cf4cb695800a0631b4b953202161fb9b0000a04931b4f16002821a533f43000a00931b4f160028518003065235b9554e41] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5206 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> RulesSp73 .f 512 d E -> 0<=T0 512 z d+E*z.x23):F5206 z:=by
 have h:=pay ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ (3798034471) (by decide) (by decide) (by decide) cast75xs778k5
 dsimp only [F5206,holds,coords,R5206,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xt1133k0:Rules53 .g 32 ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩:=rC [B2 42 0 (L 0x20338101119c3b8600dd37c558cb77e16500b75e1b58219016e3600400120e23501a381500368b9d50860969140) (L 0x20323109541044670ee180374df15632ddf859402e98b3f6086405b8d80100048388d4068e05400da2e75434064641a0323102),L 0x304b4814440670050501ef90024710eaa715825a5013470285006d173a183201a32b6703886b59982c80b7186020009071185011942c0581,L 0x60969018480ce0050513a72f980449b901271704b490168e050500da2e741833360bda67008227a039c219016e307004040120e230601a9b3d8581,L 0x304d4014189931be601931845e9c224387606084870ed419d50785014745ae18346a74896700cbc88ad9c22582254870060401b153486023a24f0580,L 0x11673a08710c13501415d390fc6005610ff49c243dcd850a3562dd4127541e50051d16b9826a20480605f72cad982960895260180022346a1601b1534941] [L _hx,L 0x1e3048060c8d287891c776608b4c7026c367301c7189492c603322e33185bed7910470062a4290dc03c101c809dd71c043b5034600a7e80d45c0,L (_xL _hx 4 4 0x3cd6e0c800e34cb58b9e20d3b4222192fc180000000000244a9fd39d),L (_x0 _hx 0 0x3332044e6700c4cd6761d6689136d772deecc442401a5a5307dd0201c00000000004ebf9d8001),L 0x152c787c0811826a00181101324f808009a71f290205a963c3e6053aa0f018028e8b5c0704a59e6901c0192bed8bf808d9d21870201c01019ab6b9fdc0d8a9a406045bbf0b01c0,L (_x2 _hx 197 0xeb077d 0 0x4000000001),L (_x2 _hx 198 0x459f8d 15 0x1d7f3b),L 0xe1da5a81c41019c00607122d101806e9be2a071470ed2d581d1c0a0501b45ce8181254dde15700c80b7181c016efc2c0706bf2efa81c120100907118181] [B2 45 0 (L 0xa90e6050f167c3cd87171d0e18701225932e5c989a6695011e5cf85821baf087f70332083d98221930229704544017b28df6033ea1ed40dc4358960574b0b1580) (L (_x0 (_x0 (_xL _hx 84 442 0xe93042c00001fcc10b) 389 0x1) 6 0xf174c19240080e757e00011052d3e9e176111aa467c998202f8cd5105a5f024d1c13fe127957)),B2 45 0 (L 0x1826a0060c70ed2d41c734d4b28070297a74fc1c91114a7360213cfb7d8029567d50565fed961c017f89878708b5199801c130100d8a9a41811eaee9160e582254980) (L 0x54b1e1f0204609a8006074d4b2801c0297a74fc0816a58f0f9834ea83c060c628e4430a002ddf85807094b5900f1c1c010362a69018128e8b5c07017fd77dfdc0677062bc70593818cfdc0),B2 45 0 (L 0x304d40143e1da5a861c69a96501c052f4e9f87204288a1d809d507850104bd0c5822cbfdb2c702ff130f18216a3330070460401b153486152c112a580) (L (_x0 (_x0 (_xL _hx 84 442 0xe93042c00001fcc10b) 389 0x1) 6 0xeb065ea740080e757e0000c3e0b249e176111aa467c99a14c46ebf104d83e0371c13306057f7)),L 0x7d6cfb98630a4405014cb2ffd83304d40505a6a59418014bd3a7e7146148907129fceba7005bbf0b182603d985058006c54d25009d50794014745ae605dab559180,B2 45 0 (L 0x609a81431c3b4b561cd352ca180a5e9d3f62c4ea83d40a3a2d750151391a58019027ba608ce06e3d813000d8a9a5405b14a550289fced40) (L 0x14fbb57d86a963c3e0710c1350018169a9650070052f4e9f820554b1e1f60c9d507818014745ae070b4e278d81c016efc2c070b241a8818160101b153481801c1c68bf700ace61081c0)] [zc38,zc39,L 0x426a3801c43a3a4b55081aed4ed109c02940b2e5e8144c384b59c1d84ea50608c2da1c862021538ff77a800c700c006201141e25a9080884080253d2830701c1ffcf41c1c0cc3d6d700bfb5b300201,L 0x1c2d10018418b3e1e608188d1f06d9c0f3ca479a717167c3cd815bc4460600bee8a581c1172de3508808ee9eac39c0179e9790880858622ccc201e0103f317a81814fcd5adf700656fbadc201,L 0x1019c00184e1da5a8071868b43959c0b56b61da715c3b4b5184bbdc7b2870900abb6b9c0bfe2eb2870a67923741c18010241c46018034702806006d173a01c12493d6bf702dee99341c1,B2 30 11 (B2 2 0 (L 0x2019c0860098051003001a0004040) (L 0x40670050e5f8abb18e10d223417086d173a18114f26dee70c7ac3ff69c2129ac406000907118500d1c0a1416122817600c3852271c119d11e1e70076d0b9d1c0)) (B2 31 1 (L 0x7d6cfb981ddf030dd84154b1d6e616027727980134df43071b8f107dd8114745ae6177998c225cf564e7058006c54d25009d507941b7a327505da462618012fef690700bdbd4140) (L 0x7c880921c3e1da5a861cbc567aa9c03e49a48e718f3066a58151d16b8611c6a709402d3fa7f07092e817661c1181006c54d21809d50785069568ad58034fd2a9870879833521c0)),B2 33 0 (B5 0 (L 0x3eb67dd411826a050c70ed2d588dabe867618a95a154013aa0f50d032254180266730070f6c7181a49c09b60cc00362a695028e8b5d401a6a59460a05d8111801a284379704a963add80) (B2 30 10 (L 0x87e0bb2607453b0143b960e8460563c5dad86767c88d27146f450619c1aa6c8250d089d1b18065151fc60123975981c51a100755be398058a2df260393bc1618228dfbd9c714af811c29c0) (L (_xL _h9 12 7 0x4c1eb16c6e6e572602a5132cc9049d384111c6883945c51ed701c8cb238a8b525a0d4cd704da6bd3489c907eff8fcae204b9540e1da0ea4b0d03))) (L 0x1f5b3ee604c135014416220152c75b9861b57d0ce71952b4294027541e50c40670140241148960335d431d837dd97806058006c54d250051d16b98034d4b2860840bb0221c01247d318709e2f976981) zc36 zc36) (L (_xR _h9 30 0 0x18e7b67c00024f5f80846d60451892b83d377599422cd35f51b03be7a193ca752b8f5dd6f50067739693239d1d4f1)),L 0x3eb67dd411826a050cec412a58eb761b6afa19d852942044ea83d40a3a2d75089233c9180294030152d1ba5816c2469160773922fd813000d8a9a5411a6a59460a05d811180,L 0x3cc0c9d27057656b0184148314b828186d35b311c033454dc2e8175f1a121814c32fa26009e85c049c21f31e40600ceb77afdc01972c970580d9b240e79c1ba10347915b98058b563767046b36b646200,L 0x1826a050c70e06d5809900318bcb7d9980a04317d6153208113aa0f5028e8b5d415a6bc25091723965802361417608a3f8f95813000d8a9a540fad9f7506daf5f141,B3 5 0 (L 0x304d400612a58f0f81c61cb7a8767031ea66569c554b1e1f6049d507818014745ae0705a2379621c25d8d86ce701ae4ae621c22abc7cb070580406c54d206029cefe818056045d3070773851fd80) (L 0x18873a801c3283eb31508037d5a3280206777d49b2a800940c7b655a456fab465071161ed95be2021269723f829021b6f9c92204c3020370312a41c01184d05008093f8b73c1c0298c58970800d4ecc0bdc1) (L 0x9cfb10060e1980f101c0902eba207006699b7185117105b2e8011db183aaa0548175d1605ff4586180427a27587108c3507d1a00902fed407104e08016013aa870087e0bb21c1834bac9870080ac5a25c0),L 0x5ad0a401c180ce00060ca4bfae01c014824f28081a393c9a01c02e96a83808169049e518168e0500600da2e7401c18b7491807085d0bdcc0200bcb15d0071040080120e23007009ac76095c1] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5060 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):F5060 z:=by
 have h:=pay ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩ ⟨by decide,by decide,by decide,cast75xt1133k0⟩
 dsimp only [F5060,holds,coords,R5060,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp635k0:EvenRules53 512 ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩:=evC (B3 0 0 (B2 30 9 (B2 30 0 (B2 31 0 (L 0x3244be7181700ef35046d0cbd61c148fbdee6249025e961c440115ee957580) (L 0x17aed14605c3fcac9817e4f6752709aa9f5841000860ca6984)) (B2 31 1 (L 0x7f5a825604da197ac1c191f7bdc60b8ac51f9864812f4b0712003af74aba600f8701ed80) (L 0x5ebb4518181c0bff605f93d9d42218329a61a4097a5984100c430653581))) (L 0x11da0c6a87040f604ecd42c81c11109fd970804b675ad31c26da8eb447185a17b1dc204281095ee957580)) (L 0x72ced4186648101fe015f31af1648046d950d4cba41492b3c8bb80abdd2ae8020157ba55d610911be48416444052015ee957580) (L 0x71b1341866a6cee06015e44dae9c8046c846d734a4148cc8134580abdd2ae8020157ba55d6108f2fee3bee443fb2015ee957580)) (B2 40 0 (B2 2 0 zc98 zc98) (L 0x5ebb45181918aacd6224097a5980286119c604401)) (B2 40 2 (B2 40 1 (L 0x664e4e2c5892ca331365dc8e813ed5cbc28c9107b2c6dd5c344345d3e6a9007b2c6dd40240138db114f591257613b4aaa40451e30656e60edcd640) (B2 30 206 (L 0x5ebb45062cd99a9a09ca3ef2084809de49c262b139b600901fda71c04000480fed39c2) (L 0xe5cc466120b1e6ae565a591e719c5b4860221411c1a708ccdb714da036edacb7978009b48085a0f125c80705b3c3c0200))) (B4 0 (B2 30 170 (L 0x16a1264a0ca411dbf86b6f492c85593f6f60086e4eba229916240a5fdebe439ea823cfc801bce86d517240a720296bb290da495042a52411419302d2ed6ed1224113aaae1fcf7a0336aade082a40) (L 0x6797002e704882d3331cb373f302730863edc5adc7b950cc3b8c0adc7b900704882ae809c237ee819b48045c40d137212c70482d826e7601)) (L 0x2c67c8580092c42d0fd4c0028632451d1a7096803b5802001bba927800900c9147468024012ed8412009147800c15a2d0b148d904648a3a35c1) (L 0x470c73c62c6d28019dc671720e392d3d98071700401299447181163d57a670cc01481000260097481) (L 0x2d09f4430024158cf90b00092c8872020300286648a3a3470cddd493c00240648a3a3400900976c209002453c00304b48c5b463641))) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5171 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F5171 z:=by
 have h:=pay ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp635k0⟩⟩
 dsimp only [F5171,holds,coords,R5171,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp582k0:EvenRules53 1024 ⟨106815327,93414398,-186827777,53446719,39967294,-66612015,-53368155,0,80143848,213367928,0,0,120,0,0,0,0⟩:=evC (B3 0 0 (B2 42 0 (L 0xff9a42f6047c8894f6857cf701f7483141007f0d5319c2) (L 0xfeda749607e449fe1ac53601fc3648183a013f86a98d88)) (L 0x2cb2fec22f9059691ea7ca04fe1aa63610e5ef52d73e40163bfcb9dd900fe1aa63002422414303f86a98d80) (L 0x2c930b79d19059691e983a04fe1aa63610e3741018c640163bfcaa23900fe1aa630024223ec303f86a98d80)) (L 0x32f883f620cb489dd809876706604800) (B2 40 2 (L 0x32f88b762465a3a49823eb20065a3a498232d1b32600cb4785180200065a3c2980) (L 0x1ca9600c73932b91198526a2b40d2b015b9804d456006025cd4901e04104a6050aab2af9c1600263a62f580)) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5162 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F5162 z:=by
 have h:=pay ⟨106815327,93414398,-186827777,53446719,39967294,-66612015,-53368155,0,80143848,213367928,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp582k0⟩⟩
 dsimp only [F5162,holds,coords,R5162,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa163k1:Rules53 .f 64 ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩:=rC [L 0x6a912f5191843461005a5e914cb6b1c850dc90559401000aa095018a35840208c94941,L 0x6a90f552894401697c552228d6103b6b22b50074427241565004002a82540228d6100,B2 30 7 (L 0x404400d0051001000) (B2 43 (-2) (L 0x85357ac6207ee25d1843c61285053f4f5542acc2e0505eaa56718313b894187063b46ae18014102a44b85403522e4508a707a940) (L 0x27f61ca614b6b29a1848986285045b58e54267a8205115408052c081860556c402180c0007d9934d801fe1bc5085df99e980))] [L 0x429abd61c725506b067045f561b58740c9140605738fb618410ec9690701e040233d9b707004fb456181,L _hy,L (_x0 _hy 0 0x38c8e20000de3d61219ca65da8466370442f02d4801001b4b68001)] [B2 45 0 (L 0x174fc24871c9592a329c12aa04076256acc70183ed8b9d8612a0401be5848601e224401801ea335907074cf0b0180) (L 0x1b9f20143d1370d5145b594d18b33d41050852c12b9813266cc50d800ff0de403974601401b90e3c604466964180),B2 45 0 (L 0x9fd9c6861c44b4b4c9c190fd035354d918e18448102fd29a14126df0c060132e0d0180639b9d060532e0d0180) (L 0xf0180143103ad8d6145b594d18e14b04ae604c99b31436003fc3790133d4105004cb83418021dfb3c6044cb834180),B2 45 0 (L 0x354897861d75291998122df015273d4101431a1d76861060403fc37850ad6ae0140171bdf0604613ef0180) (L 0xc71e8006016370505722fa04618c71e81441032450608f88d9941fc01fc50c78404fb45650a2b723018019600c2c7066c3b44180),L 0x818549a60d8fa070589722fa04624900846771766607f007f1431e1013ed15941103221060552d4de980,B2 45 0 (L 0x31f40e0871d63cfcb69c114be89f624bf6fdc181927f4506045bf538e1c4168200ef1d02180cb43bd060056b00e61c0) (B2 46 0 (L 0x209d61b60c5b88327f65ac614b6b29a18b67a820508a5825718164cd9850f0001fe1bc5032c250d402a1c6e960066ad87580) (L 0x19e720c60c4fece358916d653463852c12b9813266cc50d800ff0de403fc2e81404fb456504cf504140))] [zc38,zc39,L _hz,B2 30 28 (L 0x6a912f51c4944235862b41a550867a8214514b19d9610c007f86f404c388814013f6fb0604c5be6140) (L 0x713a41f61ffb050a587d0806ed6046e22a218216d2240ad7a9f3584331021dfd7d4117a018660b984888180),L (_x2 _hz 286 0x56593 48 0x136391),B2 30 21 zc102 (B2 31 0 (B2 30 22 (L 0x6a912f53881664bd8219ea085046c70195832f12961610c007f86f409dce8314048b8ec060cbc37b4180) (L 0x33ceea5454a913067da7b545b6cb7551c5a300658119ea085152a44c214a56b1604c007f86f405901b10286f3375087d7a78180)) (L 0x1f5e9e060df11cc1109b08b61475fd98d87faf4f404acc2e1451f66627611400d48b940924ee71401b185a06087d7a78180)),B5 0 (L 0x679dd4985d5225e5221e3df14698e4a410546482180de9964038c2fd14131f93ba604fa92ff9816003fc3790033d4105030d31354223f965e6044fecb5980) (B2 30 21 (L 0x21cca259856a912f06210f1ef81851630d29a7169800f55801b05875603bb3de7181ae2cafb60cc0407f86f050067a82018061a626861c86ef9d7dc0) (L 0x2289f19476a912f518b4bf5146691d2e51a87d6414165b7d2504f0249141200154129001146b05010465bd42125ca8a60996df49403d10263928140)) (B2 30 21 (L 0x818549a6150a6af59882a5cd6c615402cce98556dcb1c6068b11bf181b3ca71060c78404fb45650040c9141803d07d81609835d4a982360b0ea605f22e00980) (L 0x2948e2ab1c52aa8c6505fc863415c636032b6871894035691c4e38424009ac047b9c0f3529e8271499080659f8746005299f981c04dd066ae70841a203672027f541d46704c72cd8f1c0)) zc81 zc81,L 0x27a66d5242055201b92b081d4d81d666a0671ff95d6084fc460a0202288abaca48038ffcae81c064653317281493c0c06222d6b070485d2834ee03,L 0x40273811424583f5c733081d1663793fa06c47b2f8608805b2fa02013c7deb01c801009a42f1200188f65f00802968081c4a053b7030277a85cc1c037df5903b8065dcac101c0,L (_x0 (_xL _hz 4 140 0x2087680007b572600000b91380000f57e20000d9591) 0 0xdacfe8004d327635b1),L 0xd5225e18761a62686273d4101421996f5960457065998028a822e61060403fc3785071286c141,L 0x354897861caae53ad89cf5040504dbb35f58016846ed60457065998028a822e61060403fc3785024de51141] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6009 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F6009 z:=by
 have h:=pay ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩ ⟨by decide,by decide,by decide,cast76xa163k1⟩
 dsimp only [F6009,holds,coords,R6009,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb616k5:EvenRules53 256 ⟨164952783,128126117,-250487450,74033912,54091819,-43889613,-73154689,-5763761,110811823,79653325,0,1560326235,22635,0,0,0,0⟩:=evC (B3 0 0 (B2 42 0 (B2 30 3 (B2 31 5 (B2 30 2 (B2 31 3 (B2 30 1 (B2 31 1 (B2 30 0 (B2 31 0 (L 0x15fceb5048d355f18b2276b0560397ed4143102907d71940) (L _hA)) (L _hB)) (L (_x0 _hA 1 0x7))) (B2 31 2 (L (_x0 _hB 60 0x1)) (L _hC))) (L (_x2 _hC 233 0x6519b 0 0x194e6c000ecfb400000007e15601d9425c01))) (L (_x2 _hC 122 0x3b16d 0 0x7e1560199425c01))) (L 0x1c1d9f7606c20adb18bac517196007585741807956185094024d64f686068720900)) (L 0xafe5625051a6abe18b44ed60a602fc451d402872085088021f158aa6014390500)) (L 0x107d718627ec4169e807462d9d9043d802b1f1f060cc0383eb8c51841f5c6182)) (L 0x2bf95881814679b49d70c7ad6e119c220fae351115414525c0c20fd9d600914aae9822010083eb8d40) (L 0x2bf958818146bbaa6370c78c732e9c220fae35111229bfddc0c62f363600b245919822010083eb8d40)) (B2 40 0 (L 0x305c9394857f2b1504bb28f4d83586b0050961acc22e3284e60161acc01002df395d40) (L 0xe6dd10a6057040fc45c020d3d350aa5235401c2a948d5505711f929dc05987dc00703a0639002a1026b1d1d40)) (B2 33 0 (B5 0 (L 0x229e27d60441f604d8b69e807461c8a789f58221b091c600489ad0012751b76055250d05818826ff2604c00530af30604453c983ae00) (B2 40 2 (B2 30 102 (L 0x15fcac54b38bc2ac618434dc85861dd5c8b60b3934d5403bb1181600405156ed306005475b0180) (L 0x107d81362e2dadfd98721fb59d6066ae539431a29161609e128af9803462c03600c052b2f0d0600a8eb60180)) (B2 30 85 (L 0xd5d898b826414bb00bf3582e2de4e585c01dae0b2ef190b0a450a2da02240bece31891357ae7a762002f96355c8d91771482e533f214700f57333486011dd6065b0b900d830f7e2de40) (L 0xd00d0dc6a012b49731e72c4b63d00114920b1d81472de54585e5bd2dff704680bf778a011f6c24894805f8421cb795100808457ff95e601))) (B2 40 2 (L 0x10937ddc482e60e40a8f6071d1966660590c2fa51c21ce2cc6c9800cfbfc09620367f08a75c800c10821d1966600808d01b47b8600) (L _hD)) (B2 40 2 (L (_x0 _hk 46 0x3)) (L (_x0 _hD 38 0x1))) (B3 1 0 (B2 40 2 zc86 (B2 30 86 (L 0x5578dae0201149ce17c7320ecf4761c53742afb070db7bd751803716423c7010248d5fdc3a35694a6704f0401da30b176814951af2f5c084620910701466e3699c0) (L 0x332a73088e01ac1df46572f3a82acd8043ecd0d7f814b5a03218389d0d606005ad019002019246cc45709c2c5c0d82011f520057e52a24da45219528265801111ef03e601))) (L 0x100c4061004400) (B2 40 2 zc86 (L (_x0 _hD 39 0x1))))) (B2 40 2 (L 0x36f7aea62c800418e5c7a8eb6416aea53b9821549412070055e27829c0a00b439bfd4174b1a0460eb06598180) (L 0x270272953a0181dc595a72ce22b50033db62157815589afcd84daea6a9b70160b90f4b20132abac47080c5e8853ac971dca808d07fec1ae00))) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6015 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F6015 z:=by
 have h:=pay ⟨164952783,128126117,-250487450,74033912,54091819,-43889613,-73154689,-5763761,110811823,79653325,0,1560326235,22635,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb616k5⟩⟩
 dsimp only [F6015,holds,coords,R6015,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1063k9:JRulesB72 .z .skip 256 ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ 0 0:=jC [zc96,zc96,zc95,zc95,L _hE,L (_x0 (_x0 (_x0 _hE 342 0x117d379812c000000009) 73 0x2dbe613) 0 0x1),zc28,zc28,zc28,zc82,zc82,L 0x2c1e5c9e1c6818a2ff6086b666d7e20115c40a96c80156dc331d2017b9dc71448020628bfc0201a11990ac88049f082ac048328705623d1d15c0] [L (_x0 (_x0 (_x0 _hj 266 0x36abbd4000000ceaaeb) 182 0xda66eb) 42 0xba9f9b0000000007),L 0x7063355ba0716f08e1c880c5985c740202166171d60a4d030cd1c53ccac766a80b68421c18cd56e806529b6945c0,L _hF,zc85,zc85,L (_x0 (_x0 (_x0 (_x0 _hj 266 0xdd66ebc00000f5b9995) 182 0x375abbd) 82 0x74faaad) 0 0x1),L (_x2 _hF 371 0x5f3f6b92e3 19 0xef57bd626e002bb0c308dc64c0142fc4eb9),L (_x2 _hF 371 0x114d8d692e3 19 0xefea42976e002bb0c308dc64c01417c4eb9)] [B2 45 0 (L 0xbe5ed7061eb3af3118b3609b0960842953181c0290f7bc6085218ecc1c2800081b0c1d83aceb05509036183980) (L 0x81b0a2802001a2cfd80715fe15c601c6206c28a61052687b6dc21b74073008056b32d601c480101076f0895c36d16a2e570a06c30701c0),B2 45 0 (L 0x5f2f6b861d59d79898b159d80260a14a98c1801487bde60a90c76618240145675c1980aceb0550881b0c1d80) (L (_xL _hF 88 9 0xab105bcec294db5b200f0632e55200025eb606423c462046c7768083b842829ba6130e0b161bc0a4022b824c30b)),B2 45 0 (L 0x2c9e3a6471ca21d0f7dcb1036173c708deaac0d9c0af9770b609544988c1c21e11503626018181b043c60440d85cf1c0) (L 0x1356dc401c6bf482a4619356dc54481b0d1860b06d29018833104604d62aabb1c2c0186279f345c05243defc70482e627a5c0),L 0x3609acf60df44323b1c08617fc2b8d4e5754370606d665ad441002b3ae0d453f106b3acfd40,B2 45 0 (L 0x8ec721461e06c364d8b33e04d86073e06d140b2221ee6008c7937d821103aed070980319f026c600cf8136180) (L 0x3609acf618404010023a9c05617fc2b8d46101212b3af094241b6c69606d665ad412b2ad0e608403206c3c9602b3af0940)] [L (_x0 _ha 30 0x3),L (_x0 _ha 29 0x6000000007),L _hG,L 0x14d25f8471dc45d45589974e49c607647d3a982e51dfaf600899151b9c22ff63bac70b804dccfd450302d506181,L (_x0 _hG 0 0x1),B2 30 89 (L 0x476390a1c711d8ee5471895114efdc281b0d1860447b4ccf1c34774dcc4708477bcaa1c2c0167200cd5805e4770e0704d663ae01c0) (B4 1 (L 0x5f2f6b861cbfcff9187339fc01604acebc2181474dcd860e99f4e418217d760087090051065f2d6012663ba18147d59c46063b1c66180) (L 0xd826b3c61861371008ebafa6614621010011a9a48618752c0ecdc12b3af0861afbfa791813b9323d47090042b2eb116086a4e0311c029ba4030702fbfa79180) (B2 30 90 (L 0xbd50120600c07c61185bf1722461071b68141c7caeeb608acebc218517dfd3c871500534509e16007e263d61c417dfd3c870447d54511c0) (L 0x105c267a1c73199c71071d01b27eddc11db885587045ee3ad31c2b30b2c50164a614d1c21261f1a88808b0456f0d21361d6a79aa01c0)) (L 0x91c09c9c20731d90f94681cacb757581108c90110804d7b8d2c1c227bc7da068014bf3810820518821683da18e5c042ae6c2d080cacb75740202)),L 0,L 0x324bf688714cf6bdf19c0dfb902a6187686ea2dc919aafecc7117de109edc033daf7c67044bbe8501c326112b688c3183,L 0xd99390061446121f51c0fd14fc51ab2426818981b0d18610752a99c1c0118487d470610ece4183c00cada230d82,L 0x2f97b5c00207776fe060081e52ac639815675e1000804d5efaf8020210052cb800903cf6b0b8020194ab18e0080e0008349fe1c339804abc26bce601,L 0x476390a1c710361b2672606c3461841807c3147005b720915c1df00a5560f0032ce7993600acebc2181,L 0x1f0d814616f97b5c187776fe0662559d784181357bebe6084014b2e1c0f3dac2e60652ac63983800c758362581] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6020 (z:Site74) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6020 z:=by
 have h:=pay ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1063k9⟩
 dsimp only [F6020,holds,coords,R6020,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1401k0:Rules53 .p 64 ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩:=rC [B2 42 0 (L 0x1e432e504790f054022626f56325056575801ce0dc1608a90d0c1802000d742f140574f7a5005bdb59405690dd0605e42b0140) (B2 31 0 (L 0x3877cd5581fc12d6cb5ce58017bb861d70b4d413c180a0004344eb1801b48d62601cb48b94419dea6407225d3f9940) (L 0x42c1008400)),B2 42 0 (L 0x790cb9412d65c150085c13d585791031a44fcd75801dd2fc1600791001412a4343060080035d0bc501e440c0574f7a5005bdb594054ac9d06056b1b0140) (L 0x79090149ee104b4b2aa586791031848f1295804bf1929600700812a4343060080035d0bc501e440c0574f7a5005bdb594452c879061479090142),L 0x1e42b01441e432e507c95cc0243785f614790ad01574f7a5005bdb59439994d9b6006c2f15d822a4343060080035d0bc5005a3b0a581,L 0xe90d9e0620809d839811498351170047cb8415c594adaa5057311c6980186643660d96573db5c022b3c53170094adaa01c12ce777307008840392dc7c6076ce805181,L 0x49177206045338be9818781b8b60041e1e91dc5395992504f01a8f980fc9b3250d413500fdc01674526b7039599201811d0e3e10700584024ff814602d2d337180,L 0x5701245812361fc59718486992982108169d609176c09581154ac3e970121a64a01c11e6058287005c4085f32dc6009ab81c9803ec11fb604a3173a980,L 0x1e432e504c9d44058618486a5055d3de94016f6d650c98c6754020a93216018486a01812a43430600800b321f8500d742f1407910304a90cb140,L 0x366080194ccf3470ce2f7d91815f80eca0719326473d81a3b504c600ac3b4518178b0e9447007261381821326466288053cf87681c03c101969af5d8064e760860076daefa9c0] [L 0xdb449401c43d7875760595e4c7bdc27e7108360095f9e901c21713e7d606c565bf5802ea562b6050e130759c055d8a01870bedc43411c141101b53ff7981,L 0x4476ef861a72a4f01802a142050ed64c5141133849407189ca93d4120bdcdc6022724114111c53b18702e4728a18233b9b740707000142e46860048f129581,B2 44 0 (L 0x367cc5980810b8696051c14e14a994081b67cc59981850313dc708e5edcad6203c36cab180804c308051fbfe687008bf02811c14a14ede570080c4f024200) (L 0x3968a950cd7e5001857c2a6b5045771f5c1c820bdcdc60842534689c32f93e640707000142e46860227241141275debd601fb2724180),L 0x35f9400610f21971454fb924060885b26541ae9ef4500b7b6b1412d180dc601521a181804ba553c6013bd1414012dd54d07050006ba178501d6802d40] [B2 45 0 (L 0x9ee0b1983bce860061ced2a7f75ca7298502600788fe39821f3013e47005d15ebadc24ff3ef18704a84046a1f6c6009b23cf980244a5680706de14f3980) (L _hH),B2 45 0 (L 0x44172798350f5e0061c65a47fc5ca311cb4a60c5e7a9d31c07ec397f60857d856a1c1121007915a7181cead865013b95894033fafb0604d82c2b180) (L (_x0 _hH 11 0x19cdd5fab4dd496ac6c1c1d5adb35543b79b511283cb2d6c00075291400058fb6d000059a555)),B2 45 0 (L 0x5ac98a50c6bf2801878785ffb62216b710044e482503f64e49438c6933c6009d77af58263ccca8605800a17234517f64e4940) (L (_x0 (_x0 (_x0 _hH 251 0x1f45c1f) 176 0xd3c4ef) 12 0x8f4c42f0005cc42900005c7c27)),L 0x27fc77a6196dfa0140259efc060d6b2629418785ffb6185b7e907eab82a060048f12958210fa1c0605800a17234500417b9b98044e4825055b3545980,B2 45 0 (L 0x5ac98a50c6bf2801878785ffb630417b9b98044e482501be1e151802d24a8560a19d4d6181600285c8d140124696b60050b91a180) (L 0x236b92007109ee0b19813b4a9fdd71a36b9214363ce6a0600788fe3980ec9e6250513272151c07fa6083608a93f8f61c12a1011a87db180c554c2860043cd9419c0)] [zc38,zc39,L 0x25d3f99432cfa60061e54f751d881b48d6260ad5247a982cef15d503aee1f41821aa75fc870680010d13ac601cb48b9413453cf260041082ac1c1,L 0x34f5909433ef820061f3545095882632c5660282ff694110c4860e708405cc01587de507089c80b361c1e0005e2d491814eb07ca60062493d41c1,B2 30 25 (L 0x3c865c50c47f700187898bdf0619487f5018412cade860e85fe921825ec44a06050006ba178502ba7bd1402dedac50483fad0d80ee78c30605a47a00180) (L 0x6aa13f1813c865c50e5fb0c11aee61e6159f1df6187801d2c061cf4792142142f58b47050006ba178502ba7bd1402dedac505adc50d41323a6d460276b700180),B2 30 22 (B2 11 0 (L 0x3c865c50c47f7001877f2afd061a8a83a75822dedac504ddd42e183f05b8586110006ba178502ba7bd1412e2359b600630c2141c1ec8cf70602790846180) (L 0x12e9fcc60d67d300187214d1d6871fb233dd41e5a45c5063f05741831ec22b68708df93dc81c1141008689d61803691ac4605c1a913d80231a4cf0708ec8cf701c0)) (L 0x13fe3bd181b5931450c49e910150da28a6144dd4c8a1c71540aa3170627241145b6bab8508f23dfef1c1c00050b91a18020bdcdc604508e4658196c34bc60076467b81c0),B2 33 0 (L 0x13fe3bd181b5931450fa04150f5ca461b66a01118521fbfa50482f7371837963e046010fdfd0180e5e397060458349841c3c00050b91a18089c9045021e17fed822998fb3c70143b22561c0) (L 0x6aa13f1813c865c5146bf280186488d56c616d4ff901ae9ef451292caa540c2a4e6d604f59f619834001ae85e1402dedac500b4b2aa582ddda914605d04341303e2600a1da6d181),L 0x6aa13f1813c865c510d7e500187488d56c60877ba5b1822a682b506ba7bd1402dedac50b6f80c02adc6aa6018356aa98039f2bc50842b79fb1c14005ae85e1402d2caa960b776a45180,L 0x13ae42e0c804b2bcc7b1c427d90440081866bcc0942001be128e6c81443ff6311c180eb5a2470087a1dff1c2ee510a460384cbda01c04f9b63cd080d4fb053e02012f42013dd8d661c0148261d9d8057d321e11200,L 0x77a191d9c38e3e360071c91936416e0798e20159262e49c016b1f17e7061012e2a9c2250870db18004c0ad4c82012638040074846dca2011fa200d4bd2731c0d2c2b6867065b472559c1,B3 5 0 (L 0x1e432e50e3fb80147224c8536215d3de94016f6d650449d1a098218d6fd1600755dec18231aff6860480035d0bc5011c58a940194e784604f2885940) (L 0x1dabde1a1c319b4422c880072e7f3ea20692e7b447a8196d220a187c955f36ea800847ce6cc2015e7dc5a8709f6080d30ea15070045b2bb2e20140a7f9c70800559aec9e2005a100f48703c86f14a5c1) (L 0x22665d4a1c31ac43c748800a99fc88a206a68620a1a81a9a07d458118cfd5eb8801a1a95421c4ebb24f38a8008d774f1c201c774de860a46080f4b116d070050ce31be2015107143708004dc1edca600),L 0x19ade089811c5efb260dc0035dd8044cad9b6188a1846e5c851da826600561da29817d3ce2e60897fbfa75c01099cb57705132b66d80d4d62de60478403273b0460184db50181] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6029 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F6029 z:=by
 have h:=pay ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩ ⟨by decide,by decide,by decide,cast76xa1401k0⟩
 dsimp only [F6029,holds,coords,R6029,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa135k7:Rules53 .f 256 ⟨65433574,65433574,-60503230,12705798,47202464,-59906064,-1392495,-684,21661134,10,1409826,9513009,-34544289,0,2409787,0,831398⟩:=rC [L 0x337f8f546f67f74504ab083a612f5c6e4540f67ece50883c6a858010032be990124c53b5030775b941,B3 2 0 (L 0x8032b10840310150031000400) (L 0x306d84237228979892d209f7608a69db359c03b7120eb7085d1a64d560015e3d2084803f5919a11c01d1d7aa8380095470a98a0012220397be831802c7976cd702489378581) (B7 0 (L 0x6de18448bb133fd825e82f1a670300d378bdc2507ba1941800c6ab805920085f0ba1070077adce87e0054ad271d2800a4880209b78ac70185bcfa95c05e8459660052e62065c1) (L 0x13ba83018082ccddd8d891d823a2411e0243e053b93090cc78836711128028524c2e108a02e406133f22413cd0197d290a007624100176afcdd6090127a4f125de40bd17b83fc8004d04c6a527281) (L 0xb2d49d25ce90daa9ce4180f5dbd208e491e395b87e12025bbc3d8da490d6bc836f34c6802b51606dc18a04a739bcdf3fe805230683222ca009fab1001fa645b7889019286aeb4a240bf77639a70066d4b9f2c643) (L 0x47979667880667de10048a2434dc81c493d3675c2846e567e70e617090055bf2a01a8009140ea2520176a65e7da800e68802db09bdc7025af6906dc019c43009af3f651c3) (L 0x26320f861701d777202026ecec6c2724b561b664e0220da5fd8de90211935259a021d54884cce0a004b0ead90d56821d6f2b0bcfaa0392e8c0b55a7769c8008ebf9ac9c64195a4ec7558022176b370b642) (B7 1 zc23 zc12 (L 0x62868140103c5464b491ca1071999c2152fa37e880e57e8560d200c95e0dc3c8084becf5f0e240938201d3cd0941c017b3bfe4e80054ab4b9802dc716fc70ccd9557ddc0) zc43 (L 0x367b30140483e3d30ac90a06fc4345c411cf2f89780aedc5a70c20350263379fa901bd65baa62242a7efebeb909014640c040ab6536080335026531e0119764586a80c7579da89a00) (L 0xd70dfc180112878a4ef0a08667028256044cb2eb12d808b8f96bdcf24314a60e86416a006de200647aa82296e6c94274a00507d100ff4569038800cc2626a1a6412838ad25080c7579da89a00) (L 0x1c85bbc18025fb9786bb0a08e659a1dfe049f8450f638098886b1e3f2432e32b812cfaa00e92d7ce362a8257eb71cf3b4a00aacd10021db338fb8901b067c6217e416adc432ac80c7579da89a00)) (B7 1 zc23 zc12 (L 0x2e647c14076a498363491c45c2e1022029f9d245bc80d3ee0c1f282405ed14dcdaa90a3c0415d7d2404574300dc45d54e200b10ddc9c4803b43eec9801851c435e80c53ed8372e00) zc43 (L 0x2c4395143b56b8f460cd5c0c32fe83d510d71f55422df689c60c65df6a51c0f460f32607db353e980292e14947005040fdb8f8500c54c1c58140896650e5a57b940) (L 0x46d28818312245b2070d5600c08f6a380608ce372d446f25855092629d81832d01b83070061c06141c1790ce2e601078d5081c020100657d30180507cce5614e576c140) (L 0x23694401839122d90070cab0010023da8e00708748d8b58434364536089314ec01c31680dc1808030e030a01c182f8de7270083c6a8402001002032be98018028089f5371795db0140))),L 0x6030c27def5096019e8750066c03ff601468e685826922941d9d63f54121b52350852bbc4d8112c6313d70c68097249c11287efa970240016ca436601c8b35941] [L 0x502801436d3759e8081d6ab2012020416083b79009045820ede5c2113c73a808052fde2d002041fd8734f9801e0080ab2ec20008017c957401c1,L 0x26130050343e22e5260267f0fd807006284a489de4368171080709678c6b702033e1cebc89800620ee59c024142d9c17770882fea230201ce67d24b78179008010f0a08800902d31bf601c1,L 0x6fe7051a689079e4e4143629f69034801f8c0beaef2402dfc145fba9098ab788f1202215e54e9ec91194911258f2411b505f50280b1cbd9569201be7bf616069010a384b7f1240baf21580280d5ab0c044b87c7888018df89224e00] [B2 45 0 (L 0x5050140600411c3fdd2828215ee7812cf0a1e78af6ad26241bf885f71c8096c354094402815b0d5025181114511e1d4243bbb35e6cb4910783c10017d53beba0901acfb08339e401a45835cac8a06c14c2650de40) (L 0x476af9060069406636dd282391414e1e800b80095d8bfa83395b7fdae80a1888d6e7b24444e7ce94ce6a05ea186c186043d6dadeca490a1461a181ba41544c40ffa090c6aeb10015317fe5889004c52d346bee8024a505baf50a045bae3ec1e7e80),B2 45 0 (L 0x911e6b0600c78c9cab9f28220cdb2049f8a12d3bc5c792021764c03b69ca123d5e1c276e281a75f481be820457dd46a4928436504400ac41c4f262417cd2145bec900442d58a21be801885d7353f4a04442d58a21be80) (L 0x2f89b90603d5eb7521d242206eb1a1e800836d59d6bfa83209e3b5ae8095f92cf43b244300f40dcde6a0554fe6cd2a0749a5d43f6e904e071fcde824311cac40386d88ae220128e381f7a4900433ced5367e801e9ab24b650a04433ced5367e80),B2 45 0 (L 0xda044bc1c014d419131eccb0ae7e2d9b54628467238e2a1490a558071a6bb284339b9315fc58b0505392fde4e442ee16a991fca0892711c170240613f994c794a105198d140102c987d1b8a08c8b9562e4de806875bd0cae4a05843f0092cce80) (L 0x71fe3850277319ea1c2c0ee696601a4e900dc7a40540a1c2c980b203933982c255a451e8125eb29e8e1a4110290063e8118831a9cba04868d25c3080caaa8c021d3de03c808e724bba0da40a7cf7024a6904ffa7d63d9240),B2 45 0 (L 0x3b8b0c60f00a06bb5d00180661971c4b00a08661868af002841685f5f80090879a35d0940284822632e4700a06c80b764de049662a44d0090880fbc23c402806153cbf80091105c010033e25fea00912598a91340240) (B2 46 0 (L 0x2dba71171a24117a87906004cf4628d5d2822dd84061e80119a105cbfa432defe8dae808ccabb99fb244c32cdaaee69045accbabce07747b6a7e6e9046fb2f5be82438dac301c1511c6220114595602a4905b32830d3124011ba6239f80046e988e7e00) (B2 33 0 (L 0x52a1739823025906620ab08147b5275123efc01418fbf31d5fe8c13275b850c400cafa640cc5ff9d4224c53b5009eec0b980) (L 0x2950b9c6055608010d61b86108d12bf58a616ce5460447df9074f80af860593adc1432000657d314362ffce5092629d941112054b6023da93942558200ae6b1d181))),B2 45 0 (L 0x28f1e6bc1c0429cfe3784ccb088656c6fc1462c41394a3df614a08706cd281f3b2c4970989c72e58b070295980776441e4916ff59ba05ba57e9279868040e6b47ebc0a0042ef05a44e52c43d4c34500c26851bd6e280a6f7f3fdce4a004452df4b08cec0) (B2 46 0 (L 0x2dba71171a24117a87906032720df75d2421ce10001e802ce7fbf73fa431cf8a87ae808bbb4793fb24412e45a10ce6a0487dd7dbbe0414595602a49091b8bb5f1ba411becbd6fa090e36b0c0705447188801c41292d1b2404cec8dd09f90055e386594e40) (L 0xa542e718238ab3b060cd8e9100f3f02f50d560818f6a4e510e65f1718139ce041c9eab9418164eb7050c800195f4c500661c889817edc7c5012629d940))] [zc38,zc39,L _hI,L 0x38240450c4c7e77ab664c387d31c700904e1f4c71dc23049c26b18044a25c00c6e40cfbf740897d0d847ca44150330042a3ab3ca0154a4e7a0980082950e3b7641,L (_x2 _hI 379 0x7f9169c9 61 0xa9f167d9),B2 30 88 zc102 (B2 11 0 (B2 30 89 (L 0x8005c04200d80810030028002800) (L 0xa542e71815582113d66ad180402e7f516377379441205b7c6090cbd9c981498a7650495b510325c2c410800195f4c5046358a942184714e609805f6f180)) (B2 0 165 (L 0x1003800940b40104034007000) (L 0xab020cfc4d8418b9c7cae0602cfb7351826831ecf6064c53b1412cf48250d078d509844000cafa61421118f9f608b723b098018adb870701bcf564180))),B5 0 (L 0x3df916a181201030e6a5a44184a163b251850d71dc9c01b4e2d1870513f68145cfb582e6014dba50086bd8956047f36b269c3c00260ef21401b93ec4601d3fe9c98214f9ce0470183079941) (L 0x1efc8b5181100830d5d7dec98ba66b42e6088a7d61467c3fd65087e2ddf183600130779140dc9f62500ea0b81582a7deb4260102259940a64c4d460155e4c141) (L 0x9aeeb891c1502830e99ea10128e5263b72a08ba1b81c1ad1cb85145e028499c01ed802f600855b7275c139dc55b670c784017c957460113c73a9801248e619708d1d66129c0142aefe6085f8c4335c0) zc29 zc29,L 0x60ff7e2ab60a07d348b018353650a2cd30a1104016a55ba47107455babbb4b0469487e486642d293c031b0905d4e810182a4020c88cb0084a02777b9f096240366f3421ca2a156e8410048a6a79660904573d7ccfbbe83,L 0x36309b6456e0b05eba35701c329de09243bf0b108756225269a878493f54b7184b07609a4107a24269b7c17a270a047ac9cf908ca80ff820edd614a01759b1755ce2801d167d21cdaab14b801414024793cae3e0a02feaf377caae82,L 0x623100060c85ca348900284f4a8f0e8081d927d6fef40281851dcbfaa80951d40e10024111bd1831e00a02f9f56f7a0241708391730090047974958c028424c00400748dc52002409cf3385d580617370fe75641,L 0x61fdbbc600d0c052d0ae42204ac0c90dea13b166efa9207620c7360e38a0605c179582025448eafe3f90446525d82bde80b2409e6cd0905da581f6b6e4012414d7095fa1092b35001d143aa3ee90563cc6ba44641,L 0x12b40006008db5376002425a204b0800910a53317c0207118eeabfe00a045c2c7427202101649d000904d2f0cb3002401c3d899f0090466d5fce802403ad2bffa00911c000c058cd8a0008032d40f609e01] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6040 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):F6040 z:=by
 have h:=pay ⟨65433574,65433574,-60503230,12705798,47202464,-59906064,-1392495,-684,21661134,10,1409826,9513009,-34544289,0,2409787,0,831398⟩ ⟨by decide,by decide,by decide,cast76xa135k7⟩
 dsimp only [F6040,holds,coords,R6040,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa465k13:Rules53 .p 256 ⟨77516202,77516202,-45158492,11518135,40719131,-52237126,-12522572,0,4285768,80433652,1409826,14098249,-19163273,0,691828,1603941,1930710⟩:=rC [L _hJ,L (_x0 _hJ 98 0x1),B3 2 0 (L 0x8032b10840310150031004400) (L 0x1464c3cd92c3cb2850151ce814019fca496085d233f9dc246bbf0b60248d1121808003aebac14049f16006054ca1d541) (B7 0 (L 0x1a09ea7581c2a577447014fd3ca41c0240d8dc218084710e40bca4055e686ee580629b65ccd2009158f6194801fd080ea4d29f870127aa766760110061a207010d311035c1) (L 0x2cd83386b224754a15d8d9804b4b65a034240137c96014090cf9130e83e328018d1ae87e38a005a4227b4624121bc5376510a0076241003661d4d8609004591d5d936681b140b15b480056635d1815281) (L 0x2bc1440d047f5850204208fde04481c46025761c1768c0138700cc880781c3e105595f1809459fdb82e005885a5798801360808eb2c490700b774b9f6201110a300d065f325c3) (B7 1 zc23 zc12 (L _hK) zc26 (L _hL) (L (_x0 (_x0 (_x0 _hL 430 0x169990b183ebf664e03) 205 0x3f50c0a005396ce8c01) 13 0x48d30b000b22f1)) (L 0x8b40aa5c70dd3418669c49fbe8cd871d3328e2d8120813a24703814c8418329fec8e4c8007692a601c21845ad5f4800550802720803870324d72a2dc2434691c60f5c392940)) (L 0x1d73261c8809ae82d149985f0c5605242925b1c01f812230702000c3f182800173f30802ab3d5c69c2368a7f8dc800bf08057ebaaa870070b7a9716021fe3dc6270076a3e866a02) (B7 1 zc23 zc12 (L 0xad7030c43371a99c48698da661d21176d411e97be46034c844143235187ae708aef9d799c016d82ab4700504024d34b8602f57f36d8288520f5c5b3d40) zc26 (L 0x3255ac1d882a07c78e71e422ed9413d2f7c8600699088183394d4a20700541df495c22db05568700a04049a69706005eafe6d9c2d727d950f5c5b3d40) (L 0x3299361c70e9f8abc09c48690ddb071ceae307d8118db4a94702ae2b741831d53e53d8808d9d05e11c0128fa2b24800410801debad5870267775c7dc2d7859050c6b8b67980) (L 0x8823f05470c57cfcd8aa0419397f97081e0bfa73d81377308d47005faafb41c3458b2562c808f629e41802967cd6648009108042bef8d870055cf6933e02434691c60c6b8b67980)) (B7 1 zc23 zc12 (L (_x2 _hK 400 0x3fb48000001b6ce000003b9b 209 0x2afb)) zc26 (L (_x0 (_x0 (_xL _hK 8 371 0x324025949899d086b9ef5e02c61bec107) 215 0x79917704001f3453d1) 6 0x16820e001460d5a9498dfbe5)) (L 0x530fbe060c56cbc441c48f6a3806091f5cd046f2585504c3cb28180151ce8060cdb44dd01c211d262ee70092344481c020100ebaeb018012eb7d85718e576c140) (L 0x2987df0070eb65e2201c423da8e0070966cdb544343645360461e59401c0a8e740060c6da26e80202d5058472700491a224020010020075d75801c09726245371b95db0140))),L 0xc74dca992071f22208072508a2145815b65552c7009dafe4c1c36cf7cfd34800652f6c54202443f65f9c800ef0806e040b287078964af65c1,B3 2 0 zc103 (L 0x137b5c9992c3cb2850151ce8140128c7cd6085c39d869c0b15c4950a48d1121808003aebac1403b11108600ed6ca541) (B7 0 (L 0x6b1ec3981199f15bc702c3485c18050747b9770893286c4ba00ce8d3803705a62e1f71c01321d6f6c800430801ed75c08701f207e04dc041eb8c0600eec86ad81) (L 0x9f8bf4b820216e4746b68115c5db339c135df35d188005cf241582034bfe6e2468900766168149242283a4198f89008ce0c040d8e08d080041b036c27e40d03e1ff4703ac74ec8b201) (L 0x4492022c22930ef604477a012269905744903b5f51ca42001c1f6ec194908d06f3a5ffc280e9e811e70490441bdeb337d28019b254bc194a0059fd100296c5369f89029fe4d55d8e4055f65e17c8014fc9d61e203) (L 0x2e058d233fa2821a9ced94bb1a13e67bb74d1a417d646541c20a00d85776f720283ad653cb43242b01138acefb30c2c25da233c796a0b0147e6814096f02bccbc0a00994333bd5d0ec0178bb4c5b1ca0047a2e80496a83) (L 0x10ccdecba64a24510d828b2ca81be45bf58e6ca014847eac58c2802ade9a9084ecb08421b7195fc3030068873b09f062b0a38535a7f8772c07c63fc50394254e702a2803a08c67d71d5b03aaafabbb824028ab2045a9aa00605e4545a54ac2) (L 0x79c4f4328d32c7b91ee414de905691a32cb0528026f046743d0a0dd746ac4e6c12c0319808444f5eb01e70713dc5228143693ffb0aa4b00ec1211406caad5a1a58a006e6209fc9dcec012680d5b4eca02628a141caa43) (L 0x71b9a16e7e52c7938661ec7e905330acdfaad280211bf041a50a0d951cac94e3f2c02a2b53abb74eb01587e15d9b12813951b0dd95c4b00c8ba91405c661d7f118a005dc7cdcb058ec0e31199e398902628a141caa43)),L 0x4b8d51ac7155f816e01c4afc02b00706bf00ad42a8e740060d9ccfc201c08b9215d4708491a22402001002017a8d14adc01d75d60070061e59401c2,L 0x466f6f75cfafc0b700708a746acc020136ec16360587965001c02a39d00070c6733f08020035c7d9e00803469ac001c1480064823801000801030f9540801d75d6001c3,L 0x5a466bbd2021f361268728e382b5c1c12df2cc8604605dfdb1c0a643a306045d84e8b72032a64c1a9080447f5b9b7200fc10317230e9801cfffea8701be2ba30dc0] [B2 44 0 (L 0xc5b08468024053b88c500800b07607cc024011a66e17009094ee231402022d889d0c0091b7816b075c1838c7ee00800e2f6be00201503cf3d81d9155800c09e595e400804c4763c0c0240) (L 0x47b522861c7f88a9981298a0751b0f2ca1405473a0505d88884181245298860e000ebaeb0505246889180),L 0xfd21ea01c136c7d179e808fd21ea01c227865c56481a19e8115816e842c14700bead0f41c146b5b03548014a1a02a920081ab93d870d2108085081a58700e03ca41dc1,L 0x34e00400d6b5a79851e91c04618d388161e594509041d47180491a224608c720d81814001d75d61402a39d050513352d40,L 0x1c225aac880256d1aa1c200b9766c45c80870896ab22094524475770489aad820200ed85320070445c57db24a4019b3300a8090317283c2ca003e4f902188085a00c0296db4f008004ca5b8a5e00] [B2 45 0 (L 0x17876f521c7c9aba6a6045a210345c8100faa48701bb5f081834cea855c712a040135554707004710e0a1c086265a98704a3057a41c0) (L 0x3dab0b9a70495f74201c1237cc558e80895f74201c21ae1265a88193ead6c5834e02f1f070086984701c36da72f88710cc0805de79a2070057f92f7ae0039a29d1bc80473e37066e00),B2 45 0 (L 0x35c7d9e1874867b7660476d1a3d8824b617861210da4518418100b0c304181fd5ae05005efd6d1802d0ec88604f1d5cb180) (L 0x8df6ec0a70463fa2c01c1115adff6680863fa2c01c211eb6ee70818d4739d9833401f6a071124687ec1c4220200fa699b01c1166eb6807033a68612dc019d12188c80440a703bae00),B2 45 0 (L 0xd71f67861d3fa8b898119f32d962092d85e180fd5ae050df2d06a18418100b0c304182247d43508db4e66d80) (L 0x2b8fff0a1c1c7f45806048e49e641c2c7f458060a3d6ddce1c61a8e73b60c6803ed41c0b375b4060c92343f61c41102007d34cd81c228736dd470936af1191c0),L 0x22bdce41831c9174bf705e800c47a0030aeb6d09d86103431f50cb36180491a1fb61088403e9a66c600d007da980166eb686047899ba89c0,B2 45 0 (L 0x47b522861eee6a0941101b42d62b0f2ca1405473a0504e1ec6b1848003aebac14014d944460075d758180) (L 0x3f114973a8055deb9a01c11cbaca0ce8095deb9a01c23eb80428881ae794a7583844bb7ab7013a0dfb01c031bb278570bff6dbba1c47702036c719e81c01a5569bbc800a242016ae00)] [zc38,zc39,L 0x2cd135918737da6036207a5ef9182eb1f36760210c8219e62802710504024d34b86034c8441415a9092260073d11971c1,L 0x3ebe7e31874a2a2d7620ab51c318012794b06045149098dc06b7f875088afd8d69c41c100ce38da1817ac2d9c6009cc55751c1,B2 30 102 (B2 11 0 (L 0x8f6a45187320fc41a93a85b1846363e4860f3c32701844001d75d614061e594500a8e7414126ceeeb600553fc571c1cef390060199c95b180) (L 0xb344d6461c48be8d51c733bce451c67991701c2de3bcb4604504024d34b86007a5ef9180d321105056a4385d801cf460cc708cef39001c0)) (L 0x310bf606152c90101a0e6d7a6156f393318714d0ffbc71d2c901029547ee06070001618608600496c2f1807ead705073cc10541a9ac28c6006779c801c0),B2 30 89 (L 0x6b8fb3c61d740b4e186f4e559f609fab5c141980471460c72fd8301c4c000586182180125b0bc605663e005802bc9db14704580d6e01c0) (B4 1 (L 0x35c7d9e61cfc55a498751e5fc1604fd5ae14110bbfd50cdb4e66d846002c30c114092d85e507e5a0d54273d1833604ed57a4980) (L 0xc42fd8185f4106855ddb18591d1841c98ad6e5dc17ead70518445a9371c120284efc7070001618608600496c2f18020ab399608b345c311c036615884700445a9741c0) (L 0xd71f679852dc250461cb04fbad812a39d0514b646c01844001d75d614061e594506f9472d4012093dc604f8ba901822d91b00601e840) (L 0xaec64e8e704434d1195c5e2b9d65671c49e5fb67a01db0be70616f66f2359c414c20098d34621c01fbd6efc704e185bf59c21a4513366807b55e92182)),B5 0 (L 0x1930e0ad28245c100209e20938552a446ba0125b5ec73c490d2acf3cef6240aa5488d70090364bb4863924518a74400b592d303e24010440714909025e8b31be9e422dc4cc5f014a02192e546fa01) (L _hM) (L 0x1cbb033cbd8285b9fe2ee4c58a058c36ac09d5a8212f7684d026a2531e09d090a412b0266b86bca0d3249247165a80c028c6691cea0047e4c9f0e91ac51c1e0c500cf16262682280128d1e04570a02c756e2c4e068235d49f74f5ecb019133b7eea243) (L (_x0 _hM 0 0x7)) (L 0x18cfce5648245d9a7035f9493889ca0a49a0125249bac1490d2b263720c640aaa90815399033c19147fde4518484400b2d72469624010055943d09025a77a9800e422d803e565a4a06192e546fa03),B5 0 (L 0x3f8238dd282451a11d305420a3951ff5fbd6015f12712bc4900a4079bd242429d13518758900a8ffafdea0280234e7241364a14f89d1017270e250f890093aa6f6be9e82b8d8737a814a00a7fe1ae2fa41) (B2 30 85 (B2 12 2114 (B2 11 0 (L 0x11850a00c4002810940402001e840) (L 0x41654818523da9146386fc350161e594500a8e741435a30fb500886985d8137262ba60d00175d758500977fd7d82bd99664600ac19114151d50f460de1e520980)) (L 0x8f6a4518e19f2f5d605879651402a39d05085139d898145d370e61500175d758502bf02dd4181fb6450c57873f98169fc51c60158322140)) (L 0x105952061cd71f6798d367da39601879651402a39d05109adaab9815db915360445a5ae1814005d75d614025dff5f60bd0cbea9802b06445050b54aad807a10147997a580)) (B2 30 85 (B2 2 0 (L 0x201c80010248021001c0130006840) (L 0x1885fb01851e820450abbb61cce20ac8c60492d85e180fd5ae05086f4d5fddc0fd27140054c47699c149648e0d70c60412c30c106038cff0e9823903541a70040896618315214b5d701b46c83180)) (B2 33 0 (L 0x457b9c81c73924577e73473e0622dc06803ed4600b375b41829860db8600d0541ea9c0874656a61510417d34cd8600a0f7d53dc2e688c50c700b6daa1181347043c0702068802ba0ac9c70040b2d636200) (L 0x4018401202500130098055000401))) (L 0x161e267c3a0a149c94bd0abca81e0a30f010b93045abeb7e06418470cb4224900e480a1484242ec1236f0e800ba6bf5ae01a8029129d5297ea0c7676549251a81569544067db0b5c0e24033cdcdeb5dba0840e0c79378d2c0394d80bc0c90073a02044203) (L 0x54515d115a82c569f0df25808a04eda3f6bbbaeacccfc550a371905f8e489dbc12803671a07f990a0a4418fa0d86e80346c06828bb3b010a4cbeff1d76c55284b45065fc1014c9e280313c87a729cbb0bda6d0a1c9052c028a5e53b9d7a03de0dff2ce643),B2 30 84 (L 0x3001401401440a4005800) (B5 0 (L 0x21f13059b824510685f74360a386e5b808d20132cfa74bec90057aa5e70c24265c47d564890372dc04680240124032edf4ca1484df1003d29aff5a8903138cfcea36413b317c4755ca06a444fffaa01) (L _hN) (L 0x7323159ebd82c5354954fbe458b07b07fcefed5a8252838ca5426a244c591ec5e9281ac5bfd856bca01296004615c282142d0a7a7596b00b73aff8b473ac044b394cac246b15c2b83140cf79518fa08a00a835a0934e06c1ca7298ebc5ecb044f59ae586a283) (L (_x0 _hN 0 0x7)) (L 0x65727eb648285379e926cf94a3a134e2dd320197dda51c149010604640f424213545a1ac31a00a696fb6a4e68034e74e813f7a158d21100b6ce243a58900936936e800e81b14fe6cd5a4a087ecceffefa43)),B3 4 0 (L 0x7076959bc24eaa81bd50533131f3c200211cd5dc08045703dc8afa4010e85292b490155037a01c04fd38c5d6814c8c0c05c689e4208033482c36020115cb1382a090490d56652e00) (L 0x2d3cc543c2078fb4939be81854d8c9411ee12a6f080db734a2cd200a9b190060071a24095a05143030094aeb4082005282c9d8080658830628201d51bc5c070441a90052e00) (L 0x22a0d8c912049430d85f7247018580dc117a33ecc48028c856241c2343f232f18010af328cc60083bfea6db817dd0801c740eef8800fca447282021153780974900f3d74cee600),B3 5 0 (L 0x6b8fb3c61d5c1a4d48125b0bc601fab5c14171001cf600bb2800d825031d026130001618608600416548180a0efde4604691083180) (L 0x1ae3ecf071fa1692c9867080316f87f0b180384000500607709e9c530101618608180416548060925b0bc1801fab5c0603e8d8ed41) (L 0x42ce40a4424e921097b604b668c4c420013ab6e24080480599a50a00721deb14c80124212f60200de1637a2a8147740c036e48fbe0800a2779ee020112b447ae20901074d47d2e00),L 0x7677e18008150ce74160024ea40052c606de39d6002004f2c66000804a4c4ab900240258a631e009014800a58020016c04bce00915e000c0dcf3c5000803ef4cbcd2e01] (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ZCert76 ZCert76.ZTree
private def zContour274x0x0:=L 0x1004400
private def zContour274x0x1:=L 0x1070400
private def zContour274x0x2:=L 0x1018400
private def zContour274x0x3:=L 0x88d8bca5c029f7a10b72aba8c08d812e94294d708c00f86b823604a11a09f5c1f86b8956007c35c4a9c1
private def zContour274x0x4:=L 0x84746b1dc02e5bf2907284f790ebdc127bc863e708c00d3ed71e6047a8548f9c1d3ed79060069f6bc81c1
private def zContour274x0x5:=L 0x4271018400
private def zContour274x0x6:=L 0x2018402801080340008043008c00
private def zContour274x0x7:=L 0x10031014c044010c068005800
private def zContour274x0x8:=L 0x814201840720204022000c00
private def zContour274x0x9:=L 0x30490031014c04402e0003001800
private def zContour274x0x10:=L 0x141260104015009404602f0025002400
private def zContour274x0x11:=L 0x814201840720204053000800
private def zContour274x0x12:=L 0x4341000400
private def zContour274x0x13:=L 0x60104015009404602f0055006400
private def zContour274x0x14:=L 0x600d0035019809500c800c00e400
private def zContour274x0x15:=L 0x8142018407202c4042000c00
private def zContour274x0x16:=L 0x904b003302b00850144c4290004840
private def zContour274x0x17:=L 0x3c1212110c01f01c484870147444f0006c40
private def zContour274x0x18:=L 0x8142018407202c4073000800
private def zContour274x0x19:=L 0x4391000400
private def zContour274x0x20:=L 0x12110c01f01c484870147447f0046c40
private def zContour274x0x21:=L 0x4064018c02300180130004005002000
private def zContour274x0x22:=L 0x40330014014018c036004c001009400
private def zContour274x0x23:=L 0x80360088061005407200c801
private def zContour274x0x24:=L 0x80360090061005407200c800
private def zContour274x0x25:=L 0x8049004802100d00380094002004c00
private def zContour274x0x26:=L 0x403102480520084013000800
private def zContour274x0x27:=L 0x10031014c05400cc068005800
private def zContour274x0x28:=L 0x8142018408201c4022000c00
private def zContour274x0x29:=L 0x30490031014c05402a0003001800
private def zContour274x0x30:=L _hO
private def zContour274x0x31:=L 0x141260104015009405602b0025002400
private def zContour274x0x32:=L 0x8142018408201c4053000800
private def zContour274x0x33:=L _hP
private def zContour274x0x34:=L _hQ
private def zContour274x0x35:=L (_xR _hQ 12 0 0x31bb77cc6de6bd74e176575046c038cd0b09752907703ea710467b94ee7104e31549f716041e12bef4393b3bf83)
private def zContour274x0x36:=L (_xL _hQ 18 7 0x18ddbbe636f35c965cc71243b053001cb5cefeecf3004a172b2e00b85fa7fcb08dcbd5c010a8e65ad5bb7681fd8e33703)
private def zContour274x0x37:=L 0x600d003501d808500c800c00e400
private def zContour274x0x38:=L 0x814201840820284042000c00
private def zContour274x0x39:=L 0x904b003302f00750144c4290004840
private def zContour274x0x40:=L (_x0 _hO 84 0x25731dd03611dc1648e57b900c000000001b)
private def zContour274x0x41:=L 0x3c1212110c01f020484770147444f0006c40
private def zContour274x0x42:=L 0x814201840820284073000800
private def zContour274x0x43:=L (_x0 _hP 84 0x1f)
private def zContour274x0x44:=L (_x0 (_x0 (_x0 _hQ 232 0x19cd63b) 134 0x19575db) 76 0x1f)
private def zContour274x0x45:=L (_xR _hQ 12 0 0x31bb77cc6de6bd74e176575046c038cd0b0961d72e503ea710467b94ee7119b7af31f716041e12be98393b3bf83)
private def zContour274x0x46:=L _hR
private def zContour274x0x47:=L _hS
private def zContour274x0x48:=L 0x4a817d11738635750a9205211d22e615f75427d5c1e7cbbc0d70fc019b386e1870461457ec26007096027a709a7d8815824f7909ca7027bc85121c1
private def zContour274x0x49:=L 0x684ee24b7388b13d7532063f546f7870d08480773596eb70459682c11a018b13d6967045441d94f008870498bca3b1602165a0b0468218d5d1bedc0
private def zContour274x0x50:=L _hT
private def zContour274x0x51:=L _hU
private def zContour274x0x52:=L _hV
private def zContour274x0x53:=L _hW
private def zContour274x0x54:=L _hX
private def zContour274x0x55:=L _hY
private def zContour274x0x56:=L _hZ
private def zContour274x0x57:=L (_x0 _hT 86 0x8f97590b9a97054361b4644164da871907)
private def zContour274x0x58:=L (_x0 _hU 84 0x1f)
private def zContour274x0x59:=L (_xR _hV 20 0 0x10257a15840c8866d4d7195f380ee6aaaf8eeaf0a8a17828aaec0c56fa35)
private def zContour274x0x60:=L (_x0 _hW 130 0x1b)
private def zContour274x0x61:=L (_xL _hX 20 7 0x175fd764b50e8ce6f8e71b9c7c27e2e83f710c804860e951a07d740dcb4393)
private def zContour274x0x62:=L (_xL _hY 4 6 0x377fc00d4e10aa140184f5148e13979f19cbd810bfa9411e3362e3a10ec7)
private def zContour274x0x63:=L 0x4589ec327385cb7e4e5a062a384a5070cb0c804f790f45707b9ac80a9c111627ae3680780190df55b070465d317cba02ee6b202a72108e8bd49c0
private def zContour274x0x64:=L (_x2 _hT 336 0x1 189 0xae09dcf)
private def zContour274x0x65:=L (_x0 (_x0 (_x0 _hU 408 0x17) 252 0x1cbaea6e1) 96 0x31)
private def zContour274x0x66:=L (_x0 (_x0 (_x0 _hV 391 0x1) 231 0x3dc12993) 91 0x1)
private def zContour274x0x67:=L (_x2 _hW 304 0x190e3ef9c32dfcb9e8683708a322e0ad16dd5cd4290871a050ca640a450ee722b8c1 142 0x51)
private def zContour274x0x68:=L (_x2 _hX 220 0x4f79428f359fced5837afad51c559ae1d6bb433a074eed08069b265d 86 0x7)
private def zContour274x0x69:=L (_x0 (_xL _hY 4 376 0x25) 6 0x391a9a626a10aa140184f5148e13979f19cbd811734f9b2a7332e3a10ec7)
private def zContour274x0x70:=L (_x0 (_x0 (_x0 _hZ 413 0x3) 215 0x78438f53) 75 0xd)
private def zContour274x0x71:=L (_x2 _hT 336 0x1 86 0x8f97590b9a97054361b46441711bbc8707)
private def zContour274x0x72:=L (_x0 (_x0 (_x0 _hU 408 0x17) 252 0x1cbaea6e1) 84 0x3101f)
private def zContour274x0x73:=L (_x0 (_x0 (_x0 _hV 391 0x1) 233 0x5d0dd05) 80 0x1ec2dadd01f)
private def zContour274x0x74:=L (_x2 _hW 304 0x190e3ef9c32dfcb9e8683708a322e0ad16dd5cd4290871a050ca640a450ee722b8c1 130 0x5101b)
private def zContour274x0x75:=L (_x2 _hX 218 0x13de42406a2da54ebaab5303fffdcd34eef1b965d5ba86e5b3b2491545 76 0xf616a30807)
private def zContour274x0x76:=L (_x0 (_xL _hY 4 376 0x25) 6 0x3dc14efdba10aa140184f5148e13979f19cbd810bfa941177362e3a10ec7)
private def zContour274x0x77:=L _h00
private def zContour274x0x78:=L _h01
theorem tariff77x152621:EvenRules53 32 ⟨696056277,270032665,-999999990,331072597,199447385,-321527248,-303943733,0,77367506,533785487,0,1000000006,0,0,0,0,0⟩:=
 evC (B2 11 0 (B2 2 0 (L 0x3a3656660c4eef1155c01f0d712372841ff7055c03a3653760c80017c6a68d703a3653b980) (B3 0 0 (L 0x4c4363a7cef6004ca87735ca132a1dbd710400f86b882605d1b29dd81) (L 0x29cd77814801152ab5d520515d45f8b710a0be0d602012ba8bf16080918409b71337270457517e2dc0) (L _h02))) (B3 0 0 (B7 0 (L 0x143856159c07a437d8a728f0a26d39c15d28533270a0023e48e04604ba50a665c0) (B2 9 0 (L 0x746cacd8380c2f8f602c033a3654061b6d41775841000e8d9501803a3653760c4561ac89c0) (B2 4 0 (L 0xaea2fdc60c40617c65c022b0d65f72c6da82f11c320048ac35905c11b6a0bc97086da82f25c0) (B2 3 0 (L 0x1d1b2a858310185f197008ac3597dcb17c6a689701d1b29d9822001d1b29d980746ca786146da82f25c0) (B2 30 0 zContour274x0x26 (L 0x19a8a371dc07de6e2d572882fa3e15c15d28533270a4021bab3491714ba50a665c0))))) zContour274x0x3 zContour274x0x3 zContour274x0x3 zContour274x0x3 zContour274x0x3) (L 0x24bf61fbe800f699d672a0517c6a68d7106ad799b02012f8d4d1a08026dc4cdc9c13e1045f1a9a35c0) (L (_x0 _h02 38 0x3)))) (B2 10 0 (L 0x13bbc4557007c35c48dc7107fdc1570065366df9c12003be39c6980) (B2 40 0 (L 0x64eee171c0198d7d1c720491aca19c120055ffd01d80) (L 0x10cc849198006e8e28dde02ef8e71a0709df1ce3581fd7363cd700588fa0392011c105df1ce3580))) (B4 2 (L _h03) (B2 40 2 (B2 30 13 (B2 2 0 zContour274x0x21 (B2 30 12 zContour274x0x22 (L 0x193bb85c7006635f471c6affe80e620491aca19c120055ffd01d8113cda51870331afa9180))) (L 0x18cd54f2700647c66c9c6a6cb8d6605b98da94024cbce5144ad457c1c0932f3850080157ff407602fa7df4180)) (B2 33 0 (B4 0 (B4 1 (L (_x0 _h03 50 0x7)) (L (_x0 _hQ 12 0x31bb77cc6f1120d4b99d535988a64bb5eb0845d3af4060c815d5d16b074441700684e8acddea30a32c1062ef5bb)) (L (_x2 _hQ 230 0xc6eddf31d2a5311ee64e195b920401d53809 0 0xced7f4f07488668094ddf6b5a460106a85fda001)) (B5 0 zContour274x0x0 (L (_xR _hQ 4 0 0x31bb77cc74bb3fff90434d1f368274d0ad8f2f5d32040a01e0409c5a8311337488668094d9007c17ce63bdb6b9299)) (L 0x8a58089c73683ee629802efba687e814c564f2d84d5af30a270093912191c3139e8a1d0804784111df0c7718016ab03d4fa012cc64b9ec81a9157cfc9c1) (B7 2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x27 zContour274x0x28) (B2 30 11 zContour274x0x29 (B2 31 2 zContour274x0x30 (B2 30 12 zContour274x0x31 (B2 31 3 zContour274x0x32 (B3 1 2 zContour274x0x33 zContour274x0x34 zContour274x0x35)))))) zContour274x0x1 zContour274x0x36 zContour274x0x2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x37 zContour274x0x38) (B2 30 11 zContour274x0x39 (B2 31 2 zContour274x0x40 (B2 30 12 zContour274x0x41 (B2 31 3 zContour274x0x42 (B3 1 2 zContour274x0x43 zContour274x0x44 zContour274x0x45))))))) (B7 2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x27 zContour274x0x28) (B2 30 11 zContour274x0x29 (B2 31 2 zContour274x0x30 (B2 30 12 zContour274x0x31 (B2 31 3 zContour274x0x32 (B3 1 2 zContour274x0x33 zContour274x0x34 zContour274x0x35)))))) zContour274x0x1 zContour274x0x36 zContour274x0x2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x37 zContour274x0x38) (B2 30 11 zContour274x0x39 (B2 31 2 zContour274x0x40 (B2 30 12 zContour274x0x41 (B2 31 3 zContour274x0x42 (B3 1 2 zContour274x0x43 zContour274x0x44 zContour274x0x45))))))))) (L (_x0 _hR 93 0x3)) (L 0x2500101f6800e8e4d086a05a5020d70e592c1c025d2d23b701a3576ed5c1c907d39a704c53af7bf2013c1012e9169d9c25c3ab068700dc081) (L (_x0 _hS 51 0x3))) (B4 0 (L 0x2e1d583473bf7b82d61c52256253610810a891dc086ca573b70549a12b19c18723cba470680162aad5a971549a12b19c04e4144f470bdef719d1c0) (L _h04) (L (_x0 _h04 0 0xe44ff3d0001)) (L 0xb8755d6020d7bac42d678038597dcd1608fe96b7ca70153739fb9c010d52454e8009e54f3d4a03b16628494807c04486a922a7716e1d57581c1)))) (B2 40 2 (B2 30 12 (L 0x2c1418c180258216eb6a4898213e2167870c4408b391c21d9d7b1e70088116721c02008b7fa65181b2b5853603e48db6180) (B2 40 1 (L _h05) (B4 0 (L 0x24e446918df54e5d06008dd13ea1c6329b323e71876d1de91c139e1fcac7048021db477a4708f9236d81c0466de85604c8bf7691c0) (L (_x0 _h05 0 0x1cb3d4084b54ac62850000000000c00000000001)) zContour274x0x23 zContour274x0x24))) (B4 0 (L (_xR _hQ 42 3 0x18ddbbe638a78468dcc1e58c246081b821c920e84edc3c840aeaf7fb0e32bb1a50537f2c87e1bcabc7b)) zContour274x0x46 (L 0xeccd33fdc05d285369714420841080300a119451dc1938f078604f86c0cbdc1600a4e3c1e18293911a46016041) zContour274x0x47)) (B2 40 2 zContour274x0x25 (B4 0 (L 0x1bab34ec73a616e81a1c5149a16561069679c65c0476344b77048dd15269c153934a7a705801b7fa192600bbcfd8b1c13b334cff706529442b1c0) zContour274x0x46 (L 0xeccd33fdc05d2853697144208449c88bc6008ea7642dc33e1b032f705801938f0786024e3c1e18293911a46016041) zContour274x0x47))) (by decide +kernel)
theorem tariff77x154135:EvenRules53 32 ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=uCnt
theorem tariff77x154477:EvenRules53 32 ⟨1000000010,555555566,-777777768,347222224,208333343,-333333327,-319444444,0,83333343,333333339,0,1000000006,0,0,0,0,0⟩:=
 evC (B2 2 0 (L 0x3b9acab60e96461a180102496b472a2c4f5d1841001dcd64c180) (B3 0 0 (L 0x1310da7daf418013de434c7284f790cf1c41005dcd64c181) (L 0xee6b2ac9c61110eb0c3c941c011627ae8c80ddcd64c01c13b9ac986127bc869f1c411104ee6b26180) (L 0xee6b2a39c6f00e7bc86ac1c0ee6b27f470ddcd64c01c13b9ac98611dcd65011c4f004ee6b26180))) (B2 10 0 (L 0xa59186860040925ad1c78b13d7460300110013de42f180) (B2 40 0 (L 0x27bc86ac7009ef21aa1ca30062c4f5d180) (L 0x4731c6a9701c8f80c6dc227bc85e07084f790bd8140925ab9701504170044f790bd80))) (B4 2 (L _h06) (B2 40 2 (B2 30 13 (B2 2 0 zContour274x0x21 (B2 30 12 zContour274x0x22 (B4 0 (B2 33 0 (B4 1 (L 0x2a62b1b9807f2814c619fca031413f940b160cfe502c58410050e352dd837f2816260dfca030180) (L 0x4f790df1cd2e5bf3b9700ee6b22ddc631aba33c7184f78fe15c340053de4865813b9ac3ff700ee6b0f3dc113de3b8e7044f78fe15c0) (B2 40 1 (L 0x40330014015018c0750098043004400) (B2 31 0 (L 0x42a1008400) (B2 4 2 (L 0x4f790df635a7db4358013de420f7188124a151c613de3f8570c40327bc80667009ef20169c122c4ee2b7004f78f8d1c43b9ab5b6044f78fe15c0) (L 0x211d199f7004f791265c313de3ccd707b9ab5b18613de3f85710801c6ae8cf6004f78f395c227bc7f0a7204f78fe15c0)))) (L 0x2011c012018c062000402600cc02)) (L 0x79dbbe9602bb5c745867f280c504fe502c5833f940b1610401438d4b7604fe4fdb1817f2816260cbebc21585)) (L 0x100cc00500680630184005011801) (L 0x100cc00500440463018400500d801) (L 0x100cc00500458463018400500d800)))) (L 0x63574ff7e0018d5d3fb781ab7632511c12d9203cc463cc200784156ec66887031aba7381c0)) (B4 0 (B2 33 0 (B4 1 (L (_x0 _h06 46 0x7)) (L _h07) (B5 0 zContour274x0x0 zContour274x0x48 (L (_xR _hZ 64 0 0x6e7178e1270c9dfcfd55e312304c7100f2cc4394e6670296d3d86803c71580b801261cb486003)) (B2 31 0 zContour274x0x5 (B2 30 11 zContour274x0x6 zContour274x0x49)) (B2 31 0 zContour274x0x5 (B2 30 11 zContour274x0x6 zContour274x0x49))) (B5 0 zContour274x0x0 zContour274x0x48 (L 0x10c388f0a83965a0bbfa2057735b0c60da7d8785801a7dae79280069f789b9c5361048bb2c97c201578b587ba8029e8d2a59e0213de25a370c4731c44be01) (B7 2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x7 zContour274x0x8) (B2 30 11 zContour274x0x9 (B2 31 2 zContour274x0x50 (B2 30 12 zContour274x0x10 (B2 31 3 zContour274x0x11 (B3 1 2 zContour274x0x51 zContour274x0x52 (B2 31 5 zContour274x0x12 (B2 30 13 zContour274x0x13 (B3 1 3 zContour274x0x53 zContour274x0x54 zContour274x0x55))))))))) zContour274x0x1 zContour274x0x56 zContour274x0x2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x14 zContour274x0x15) (B2 30 11 zContour274x0x16 (B2 31 2 zContour274x0x57 (B2 30 12 zContour274x0x17 (B2 31 3 zContour274x0x18 (B3 1 2 zContour274x0x58 zContour274x0x59 (B2 31 5 zContour274x0x19 (B2 30 13 zContour274x0x20 (B3 1 3 zContour274x0x60 zContour274x0x61 zContour274x0x62)))))))))) (B7 2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x7 zContour274x0x8) (B2 30 11 zContour274x0x9 (B2 31 2 zContour274x0x50 (B2 30 12 zContour274x0x10 (B2 31 3 zContour274x0x11 (B3 1 2 zContour274x0x51 zContour274x0x52 (B2 31 5 zContour274x0x12 (B2 30 13 zContour274x0x13 (B3 1 3 zContour274x0x53 zContour274x0x54 zContour274x0x55))))))))) zContour274x0x1 zContour274x0x56 zContour274x0x2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x14 zContour274x0x15) (B2 30 11 zContour274x0x16 (B2 31 2 zContour274x0x57 (B2 30 12 zContour274x0x17 (B2 31 3 zContour274x0x18 (B3 1 2 zContour274x0x58 zContour274x0x59 (B2 31 5 zContour274x0x19 (B2 30 13 zContour274x0x20 (B3 1 3 zContour274x0x60 zContour274x0x61 zContour274x0x62)))))))))))) (L 0xee6b29d1ce13de4355081469f6d618427bc87d9702b0c3bb85c169f6b9f270f0017c2d24e07044dd1323520569f6b9f270211d17a91c1)) (L _h08) (L 0x7c2d24e1c0306dc41c71610434f780496009ef4de5803b9ac966067bba9a58330013de59c9814f790df600b041) (L _h09))) (B2 40 2 (B2 30 12 (L 0x1a7db039808c115dcd62d1829ef214160e7bc85058313de428270040463574e76027bc83c180) (B2 40 1 (L _h0a) (B4 0 (L _h0b) (L 0xe8ef21eb2640459dc9e8b1914da8ce8e1c213ca652dbf901a633192560036a33a38081994884c9f1167388132e98c115201) zContour274x0x23 zContour274x0x24))) (B4 0 (L (_xR _hZ 64 1 0x60ed59edb85504aef021311ac47600074223c260100061c2ab3aa0052da7b0d002459b43b601)) (L 0xda8ce37e024066720ad28091455ae82a4a021ebbd07a8090063575440200861c46560800ee6b1ea8205840204684ee21e02431bfcf956c9906ad741525c1) (L 0xda8cc315c05968268d7144208277361ab600458988f5c01080301dcd64b1812cb3c50c70d8059ef21be6016041) (L 0xda8ce28c024d6d4671bf009033390569402452ad741524808f5de83d4024031abaa200800430e232b024077358f5408144200c13427710f0090f950acb82601))) (B2 40 2 zContour274x0x25 (B4 0 (L 0xa3e9acbf738da8ce4a720548d9b3260c8473f821c0a241e60a7006acaaa53e01fba99a7f70c8441b2d065d470052c8c18ee011557c2568804d5ff4a11e00) (L (_x0 _h08 84 0x7)) (L 0x3bf598bd7017aea3a15c5108208883e6cd80c0ffa45601c626c8180aff9e7c6044f777f71c360078c45501839ef21be6016041) (L (_x0 _h09 46 0x7))))) (by decide +kernel)
theorem tariff77x155462:EvenRules53 32 ⟨777777788,333333343,-999999990,347222224,208333343,-333333327,-319444444,0,83333343,555555562,0,1000000006,0,0,0,0,0⟩:=
 evC (B2 11 0 (B2 2 0 (L 0x34fb5f460e96461a180102496b572a2c4f5d18069f6b750c4009852ae5601dcd64c180) (B3 0 0 (L 0x4c4369f6bd06004f790d35ca13de433c710400d3ed77d605dcd64c181) (L _h0c) (L 0x5cb7e54a70c57c0541360020b324270816614ab9584102496b458044c2957282022110a614ab9580))) (B3 0 0 (B7 0 (L 0xd3ed7b18314b230d07008124b5a9ca11627ae87044c295729c22012614ab9580) (B2 9 0 (L 0xd3ed7d1839ef21b160380369f6bc261a7bc8665841001a7daf0980d3ed6e50c423a3579c0) (B2 4 0 (L 0x13de436670c4f790d7dc0211d1adb72c4f790ce1c3200456187875c113de433b7084f790cedc0) (B2 3 0 (L 0x34fb5e9d8313de435f70084746b6dcbd3ed7796034fb5df98220034fb5df9801a7dae26144f790cedc0) (B2 30 0 zContour274x0x26 (L 0x18d5d4285c08b13d764728ee6b28a5c14f790d1470a402c6ae9f26149ef21a29c0))))) zContour274x0x4 zContour274x0x4 zContour274x0x4 zContour274x0x4 zContour274x0x4) (L (_x0 _h0c 38 0x3)) (L 0x5cb7e54a70c57c0541360020b324270816614ab9584102496b458044c29572820221106614ab9580))) (B2 10 0 (L 0xa59186860040925ad5c78b13d746034fb5e6d8110013de42ed80) (B2 40 0 (L 0x9ef21ab1c027bc86ab7204f790cedc130062c4f5d180) (L 0x11cc71aa5800723e0321e029ef217607093de42ed81102496ae18005cb7e53d2011c1053de42ed80))) (B4 2 (L _h0d) (B2 40 2 (B2 30 13 (B2 2 0 zContour274x0x21 (B2 30 12 zContour274x0x22 (L 0x27bc86ac7009ef21aadc611627ae87204f790cedc130062c4f5d18127bc831e7004f790dd5c0))) (L 0x18d5d3fdf80063574ff5606add8c944704b6480f31171aba8c9dc03cc200784156ec66887031aba7381c0)) (B4 0 (B2 33 0 (B4 1 (L (_x0 _h0d 50 0x7)) (L (_x0 (_x0 (_x0 _h07 386 0x3) 188 0x69c489b7) 48 0x3)) (B5 0 zContour274x0x0 (L (_xR _h07 38 0 0x3000000000063b60b89b0011eb35bfdd43966679a2065b512e4f3057472cb95775d10efe8f5101b99787b801)) (L (_xR _hZ 60 1 0x300000000003738bc7093864efe7eaaf196ef21063a956f4e75a9883a4f59686daedf348d13ab9f6fc2997cf1)) (B2 31 0 zContour274x0x5 (B2 30 11 zContour274x0x6 zContour274x0x63)) (B2 31 0 zContour274x0x5 (B2 30 11 zContour274x0x6 zContour274x0x63))) (B5 0 zContour274x0x0 (L (_xL _h07 4 0 0xc00000000018ed82e26c0047acd6ff758a1fcfc7dd321d500fa2021d0bd65a1b27531dba0b95c12462c87103cbc2eebdc1)) (L 0x27bc86f98dd3edac500d09dc239caee6b25b6009ef22358391b343860480113de4324704c6ae9eb9c06fc2392b71bb9ac96d81) (B7 2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x7 zContour274x0x8) (B2 30 11 zContour274x0x9 (B2 31 2 zContour274x0x64 (B2 30 12 zContour274x0x10 (B2 31 3 zContour274x0x11 (B3 1 2 zContour274x0x65 zContour274x0x66 (B2 31 5 zContour274x0x12 (B2 30 13 zContour274x0x13 (B3 1 3 zContour274x0x67 zContour274x0x68 zContour274x0x69))))))))) zContour274x0x1 zContour274x0x70 zContour274x0x2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x14 zContour274x0x15) (B2 30 11 zContour274x0x16 (B2 31 2 zContour274x0x71 (B2 30 12 zContour274x0x17 (B2 31 3 zContour274x0x18 (B3 1 2 zContour274x0x72 zContour274x0x73 (B2 31 5 zContour274x0x19 (B2 30 13 zContour274x0x20 (B3 1 3 zContour274x0x74 zContour274x0x75 zContour274x0x76)))))))))) (B7 2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x7 zContour274x0x8) (B2 30 11 zContour274x0x9 (B2 31 2 zContour274x0x64 (B2 30 12 zContour274x0x10 (B2 31 3 zContour274x0x11 (B3 1 2 zContour274x0x65 zContour274x0x66 (B2 31 5 zContour274x0x12 (B2 30 13 zContour274x0x13 (B3 1 3 zContour274x0x67 zContour274x0x68 zContour274x0x69))))))))) zContour274x0x1 zContour274x0x70 zContour274x0x2 zContour274x0x0 (B2 31 1 (B2 30 11 zContour274x0x14 zContour274x0x15) (B2 30 11 zContour274x0x16 (B2 31 2 zContour274x0x71 (B2 30 12 zContour274x0x17 (B2 31 3 zContour274x0x18 (B3 1 2 zContour274x0x72 zContour274x0x73 (B2 31 5 zContour274x0x19 (B2 30 13 zContour274x0x20 (B3 1 3 zContour274x0x74 zContour274x0x75 zContour274x0x76)))))))))))) (L 0x9502fa22738c6aea159a05423a45c61172dfa17dc01c25896f18044589e9d720113de43baa804784113670dc30804c28afd84a0511627a75c80052c8bb26a01)) (L (_x0 _h00 92 0x7)) (L 0x13670dc3080079126a4da0552820cc6ac0b69c012a0d331700df8431ddc16fc0072c70450b7020e2011e10095040589c131aba8b67006e081) (L (_x0 _h01 50 0x7)))) (B2 40 2 (B2 30 12 (L 0x69f6c0e602344577358b460a7bc8505839ef214160b4fb5cfd8013de428270040463574e76027bc83c180) (B2 40 1 (L (_x0 (_xL _h0a 50 355 0x3cb) 9 0x2933efd8b7b216261036597a3dcc6bfc08c12a380a5c6803e9)) (B4 0 (L (_x2 _h0b 314 0x3 189 0x1961ac4b)) (L (_x0 (_xL _h0a 50 355 0x3cb) 0 0x5267dfb16f643bf43579fea4761252f811825470d4b8d007d201)) zContour274x0x23 zContour274x0x24))) (B4 0 (L (_xR _h07 38 11 0x60000000000e91d7835ee11321599080a3166c24001db052f98000019f0b2f48800a5b4f61a008154e239)) zContour274x0x77 (L 0x7c2d24e1c0306dc41f716104484020054703b4dc14f780496045e600199c130093de0125824f790df600b041) zContour274x0x78)) (B2 40 2 zContour274x0x25 (B4 0 (L (_xL _h07 4 6 0x30000000000731939bc50050bec7be5d6da8f82a100ed8297cc0000003355dc80016ccc259c00541cefdfc019e3c9e337)) zContour274x0x77 (L 0xf85a49c1c060db883e714420844f790c960095027575c32f3000cc7058019ef00926027bc0249829ef21be6016041) zContour274x0x78))) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
open ube.ubf
theorem boost77x152621 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F152621 z:=by
 have h:=pay ⟨696056277,270032665,-999999990,331072597,199447385,-321527248,-303943733,0,77367506,533785487,0,1000000006,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,tariff77x152621⟩⟩
 change (318708103774208+((-154735012)*z.cr+(2331072624*z.db+((-2086912792)*z.dt+(1061039964*z.du+((-1067570974)*z.joint+((-331072597)*z.x10+((-607887466)*z.x14+(244159726*z.x15+((-398894770)*z.x17+(303943733*z.x18+((-1191157955)*z.x19+((-1392112554)*z.x4+((-540065330)*z.x5+1999999980*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem boost77x154135 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F154135 z:=by
 have h:=pay ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,tariff77x154135⟩⟩
 change (56649727344640+((-30087286)*z.cr+(406320234*z.db+((-19662257530)*z.dt+(186015676*z.du+((-150152576)*z.joint+((-56126839)*z.x10+((-108050880)*z.x14+(55326642*z.x15+((-73761998)*z.x17+(54025390*z.x18+((-238440672)*z.x19+(2913332*z.x27+((-328330062)*z.x4+((-214478192)*z.x5+(264003946*z.x6+(-2913332)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem boost77x154477 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F154477 z:=by
 have h:=pay ⟨1000000010,555555566,-777777768,347222224,208333343,-333333327,-319444444,0,83333343,333333339,0,1000000006,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,tariff77x154477⟩⟩
 change (334961777311744+((-166666686)*z.cr+(2444444470*z.db+((-1999999958)*z.dt+(1111111134*z.du+((-666666678)*z.joint+((-347222224)*z.x10+((-638888888)*z.x14+(249999968*z.x15+((-416666686)*z.x17+(319444444*z.x18+((-1236111066)*z.x19+((-2000000020)*z.x4+((-1111111132)*z.x5+1555555536*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem boost77x155462 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F155462 z:=by
 have h:=pay ⟨777777788,333333343,-999999990,347222224,208333343,-333333327,-319444444,0,83333343,555555562,0,1000000006,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,tariff77x155462⟩⟩
 change (334961777311744+((-166666686)*z.cr+(2444444470*z.db+((-1999999958)*z.dt+(1111111134*z.du+((-1111111124)*z.joint+((-347222224)*z.x10+((-638888888)*z.x14+(249999968*z.x15+((-416666686)*z.x17+(319444444*z.x18+((-1236111066)*z.x19+((-1555555576)*z.x4+((-666666686)*z.x5+1999999980*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
end
