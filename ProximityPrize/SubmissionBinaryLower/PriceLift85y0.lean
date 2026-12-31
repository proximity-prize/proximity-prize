import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle00
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaX65
import ProximityPrize.SubmissionBinaryLower.Rates85EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Rates85LLBill69
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row15_75231
import ProximityPrize.SubmissionBinaryLower.Rates85PEMoveD48
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
set_option Elab.async false
set_option linter.all false
private def _x0(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x399281789c71bf8a6f87087a45ba41c3ce5817dc70340494ff1c211c0f5788800ea0811af736d870a2dbee841c83982e886019e9a09d80
private def _h1:=0x10ebe13e1c44973b560712c6cf3b41c2342638b97091ab08621c31c7e51cee80067579a3da012e61f1356800a42f2879200874204f95ffb31c2135da56a581c7585ef180
private def _h2:=0x839e2da1c44973b560711b187b4c1c21c6812cb708896d0061c3d2a1400a70323d0aa09c113276d5a28004fd0e45b20041c204793af691c299af8bcf71c7585ef180
private def _h3:=0x7fdc06a0c802ff5fc3986115661cc680845661242203739defb62801d8627fc3a02a139aa3a480084d0c1f4e1720c7094268aefca0740ea1cb67009d4e7ad80
private def _h4:=0x1f071d4184125ced587109371f8c1c28447fea60a0659ec1832bffa8cc700bd7e1691c1510b36147012d0e1261c0f8105c943a218225cd1332719d617bd40
private def _h5:=0x2fb5d0d4c81078eb0a18267d4282a709a311fd41c32c244d798800b24897d32023cd92aae8803220815c6bbbf87087976f6d8a07169fe4567008766ded80
private def _h6:=0x1bca06dac80899a767d8444f2a078709178dea61c31d7c5089a80076ee0812a022897408ac802170813da6fd6470850f2c4cf207134b80ac7011e56b8980
private def _h7:=0xa024b85114be02d18424f9040aaad01542a735c850d713e569803d206a660455ffe8980611d504600504193812c508c31b5458725f0f45004bb4d940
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
private def zc28:=L 0x4332305071889a0b9e1c311de0251c808ac516d58253c231f870842d8d19d201f308b844700540cd7e52011f68ceec8805f0445628c5c37092ac7a940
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
private abbrev T0(g:ℤ)(z:Site74)(d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem give0(z:Site74)(pay:∀ (d:Line53)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .f 16 d E->0<=T0 16 z d+E*z.x23):F276 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give1(z:Site74)(pay:∀ (d:Line53),ub6 .f 16 d->0<=T0 16 z d):F277 z:=by
 have h:=pay ⟨100000000,58804561,-100000000,39280416,43458667,-82707379,-19524145,15852,5219631,-31704,0,100000000,-24231088,0,1837643,2134208,380967⟩ ⟨by decide,by decide,by decide,uDCu⟩
 dsimp only[F277,holds,coords,R277,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give2(z:Site74)(pay:∀ (d:Line53)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .p 16 d E->0<=T0 16 z d+E*z.x23):F278 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give3(z:Site74)(pay:∀ (d:Line53),ub6 .a 32 d->0<=T0 32 z d):F352 z:=by
 have h:=pay ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩ ⟨by decide,by decide,by decide,uBSa⟩
 dsimp only[F352,holds,coords,R352,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give4(z:Site74)(pay:∀ (d:Line53),ub6 .even 32 d->0<=T0 32 z d):F353 z:=by
 have h:=pay ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBQh⟩⟩
 dsimp only[F353,holds,coords,R353,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give5(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 16 d C->0<=T0 16 z d+C*z.mix):F354 z:=by
 have h:=pay ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ (0) ⟨by decide,by decide,by decide,uB7t⟩
 dsimp only[F354,holds,coords,R354,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give6(z:Site74)(pay:∀ (d:Line53),ub6 .p 128 d->0<=T0 128 z d):F355 z:=by
 have h:=pay ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,uBQ4⟩
 dsimp only[F355,holds,coords,R355,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give7(z:Site74)(pay:∀ (d:Line53),ub6 .f 32 d->0<=T0 32 z d):F356 z:=by
 have h:=pay ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩ ⟨by decide,by decide,by decide,uBSd⟩
 dsimp only[F356,holds,coords,R356,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give8(z:Site74)(pay:∀ (d:Line53),ub6 .a 128 d->0<=T0 128 z d):F357 z:=by
 have h:=pay ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩ ⟨by decide,by decide,by decide,uBQj⟩
 dsimp only[F357,holds,coords,R357,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give9(z:Site74)(pay:∀ (d:Line53),ub6 .p 128 d->0<=T0 128 z d):F358 z:=by
 have h:=pay ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,uBQ6⟩
 dsimp only[F358,holds,coords,R358,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give10(z:Site74)(pay:∀ (d:Line53),ub6 .a 128 d->0<=T0 128 z d):F359 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give11(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 64 d C->0<=T0 64 z d+C*z.mix):F360 z:=by
 have h:=pay ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ (929) ⟨by decide,by decide,by decide,uBRn⟩
 dsimp only[F360,holds,coords,R360,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give12(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 128 d C->0<=T0 128 z d+C*z.mix):F361 z:=by
 have h:=pay ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ (0) ⟨by decide,by decide,by decide,uBRz⟩
 dsimp only[F361,holds,coords,R361,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give13(z:Site74)(pay:∀ (d:Line53),ub6 .g 128 d->0<=T0 128 z d):F362 z:=by
 have h:=pay ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩ ⟨by decide,by decide,by decide,uBRx⟩
 dsimp only[F362,holds,coords,R362,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give14(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 16 d C->0<=T0 16 z d+C*z.mix):F363 z:=by
 have h:=pay ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ (0) ⟨by decide,by decide,by decide,uBcA⟩
 dsimp only[F363,holds,coords,R363,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give15(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 16 d C->0<=T0 16 z d+C*z.mix):F364 z:=by
 have h:=pay ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ (259) ⟨by decide,by decide,by decide,uBb6⟩
 dsimp only[F364,holds,coords,R364,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give16(z:Site74)(pay:∀ (d:Line53),ub6 .a 128 d->0<=T0 128 z d):F365 z:=by
 have h:=pay ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩ ⟨by decide,by decide,by decide,uBSY⟩
 dsimp only[F365,holds,coords,R365,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give17(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 16 d C->0<=T0 16 z d+C*z.mix):F366 z:=by
 have h:=pay ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ (0) ⟨by decide,by decide,by decide,uBb9⟩
 dsimp only[F366,holds,coords,R366,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give18(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 128 d C->0<=T0 128 z d+C*z.mix):F367 z:=by
 have h:=pay ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ (0) ⟨by decide,by decide,by decide,uBR0⟩
 dsimp only[F367,holds,coords,R367,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give19(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 16 d C->0<=T0 16 z d+C*z.mix):F368 z:=by
 have h:=pay ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ (2694) ⟨by decide,by decide,by decide,uBb7⟩
 dsimp only[F368,holds,coords,R368,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give20(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 16 d C->0<=T0 16 z d+C*z.mix):F369 z:=by
 have h:=pay ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ (2999) ⟨by decide,by decide,by decide,uBb8⟩
 dsimp only[F369,holds,coords,R369,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give21(z:Site74)(pay:∀ (d:Line53),ub6 .even 1024 d->0<=T0 1024 z d):F370 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give22(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 128 d C->0<=T0 128 z d+C*z.mix):F371 z:=by
 have h:=pay ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ (16302) ⟨by decide,by decide,by decide,uBR1⟩
 dsimp only[F371,holds,coords,R371,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give23(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .aux 128 d C->0<=T0 128 z d+C*z.mix):F372 z:=by
 have h:=pay ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ (14654) ⟨by decide,by decide,by decide,uBR2⟩
 dsimp only[F372,holds,coords,R372,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give24(z:Site74)(pay:∀ (d:Line53),ub6 .a 64 d->0<=T0 64 z d):F373 z:=by
 have h:=pay ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,uBQi⟩
 dsimp only[F373,holds,coords,R373,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give25(z:Site74)(pay:∀ (d:Line53),ub6 .g 256 d->0<=T0 256 z d):F374 z:=by
 have h:=pay ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩ ⟨by decide,by decide,by decide,uBR4⟩
 dsimp only[F374,holds,coords,R374,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give26(z:Site74)(pay:∀ (d:Line53),ub6 .p 256 d->0<=T0 256 z d):F375 z:=by
 have h:=pay ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,uBQ7⟩
 dsimp only[F375,holds,coords,R375,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give27(z:Site74)(pay:∀ (d:Line53),ub6 .g 256 d->0<=T0 256 z d):F376 z:=by
 have h:=pay ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩ ⟨by decide,by decide,by decide,uBR5⟩
 dsimp only[F376,holds,coords,R376,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give28(z:Site74)(pay:∀ (d:Line53),ub6 .p 128 d->0<=T0 128 z d):F377 z:=by
 have h:=pay ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,uBQ5⟩
 dsimp only[F377,holds,coords,R377,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give29(z:Site74)(pay:∀ (d:Line53),ub6 .even 1024 d->0<=T0 1024 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=1024) (by decide))⟩⟩
 dsimp only[F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give30(z:Site74)(pay:∀ (d:Line53),ub6 .even 2048 d->0<=T0 2048 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=2048) (by decide))⟩⟩
 dsimp only[F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give31(z:Site74)(pay:∀ (d:Line53),ub6 .even 256 d->0<=T0 256 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=256) (by decide))⟩⟩
 dsimp only[F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give32(z:Site74)(pay:∀ (d:Line53),ub6 .even 512 d->0<=T0 512 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=512) (by decide))⟩⟩
 dsimp only[F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give33(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .skip 128 d C->0<=T0 128 z d+C*z.mix):F379 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give34(z:Site74)(pay:∀ (d:Line53),ub6 .p 512 d->0<=T0 512 z d):F380 z:=by
 have h:=pay ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,uBWx⟩
 dsimp only[F380,holds,coords,R380,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give35(z:Site74)(pay:∀ (d:Line53),ub6 .f 32 d->0<=T0 32 z d):F381 z:=by
 have h:=pay ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩ ⟨by decide,by decide,by decide,uBYf⟩
 dsimp only[F381,holds,coords,R381,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give36(z:Site74)(pay:∀ (d:Line53),ub6 .a 32 d->0<=T0 32 z d):F382 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give37(z:Site74)(pay:∀ (d:Line53),ub6 .even 64 d->0<=T0 64 z d):F383 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give38(z:Site74)(pay:∀ (d:Line53),ub6 .g 64 d->0<=T0 64 z d):F384 z:=by
 have h:=pay ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,uBYZ⟩
 dsimp only[F384,holds,coords,R384,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give39(z:Site74)(pay:∀ (d:Line53),ub6 .p 64 d->0<=T0 64 z d):F385 z:=by
 have h:=pay ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,uC9K⟩
 dsimp only[F385,holds,coords,R385,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give40(z:Site74)(pay:∀ (d:Line53),ub6 .g 128 d->0<=T0 128 z d):F386 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give41(z:Site74)(pay:∀ (d:Line53),ub6 .g 256 d->0<=T0 256 z d):F387 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give42(z:Site74)(pay:∀ (d:Line53),ub6 .g 512 d->0<=T0 512 z d):F388 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=512) (by decide))⟩
 dsimp only[F388,holds,coords,R388,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give43(z:Site74)(pay:∀ (d:Line53),ub6 .g 1024 d->0<=T0 1024 z d):F389 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=1024) (by decide))⟩
 dsimp only[F389,holds,coords,R389,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give44(z:Site74)(pay:∀ (d:Line53),ub6 .f 32 d->0<=T0 32 z d):F390 z:=by
 have h:=pay ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩ ⟨by decide,by decide,by decide,uBYe⟩
 dsimp only[F390,holds,coords,R390,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give45(z:Site74)(pay:∀ (d:Line53),ub6 .g 32 d->0<=T0 32 z d):F391 z:=by
 have h:=pay ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,uC9D⟩
 dsimp only[F391,holds,coords,R391,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give46(z:Site74)(pay:∀ (d:Line53),ub6 .even 2048 d->0<=T0 2048 z d):F392 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give47(z:Site74)(pay:∀ (d:Line53),ub6 .g 128 d->0<=T0 128 z d):F393 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,(uD0U (P:=128) (by decide))⟩
 dsimp only[F393,holds,coords,R393,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give48(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=T0 128 z d):F394 z:=by
 have h:=pay ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,(uBYW (P:=128) (by decide))⟩
 dsimp only[F394,holds,coords,R394,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give49(z:Site74)(pay:∀ (d:Line53),ub6 .a 128 d->0<=T0 128 z d):F395 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,(uD0R (P:=128) (by decide))⟩
 dsimp only[F395,holds,coords,R395,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give50(z:Site74)(pay:∀ (d:Line53),ub6 .f 128 d->0<=T0 128 z d):F396 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give51(z:Site74)(pay:∀ (d:Line53),ub6 .g 32 d->0<=T0 32 z d):F397 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give52(z:Site74)(pay:∀ (d:Line53),ub6 .g 512 d->0<=T0 512 z d):F398 z:=by change (0:ℚ)<=0;exact le_rfl
theorem give53(z:Site74)(pay:∀ (d:Line53),ub6 .g 1024 d->0<=T0 1024 z d):F399 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=1024) (by decide))⟩
 dsimp only[F399,holds,coords,R399,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give54(z:Site74)(pay:∀ (d:Line53),ub6 .g 2048 d->0<=T0 2048 z d):F400 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=2048) (by decide))⟩
 dsimp only[F400,holds,coords,R400,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh325k6:MixRules62 .psi 32 ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ 483343:=mC [zc94,zc94,B3 2 0 (B7 0 (B2 36 0 zc23 zc84) zc47 zc108 (B2 42 0 (B7 1 zc12 zc25 zc109 (B8 0 zc31 zc100 zc40 (L _hm) zc24 zc42 zc41 zc37) zc20 zc80 zc54) zc88) zc14 zc107 (B2 42 0 (B7 1 zc12 zc25 zc110 (B8 0 zc31 zc100 zc68 (L (_x0 (_x0 (_x0 _h7 448 0xa024b851) 209 0x1c05bf0003d016fc00015fb7f) 68 0xf)) zc24 zc75 zc74 zc67) zc70 zc73 zc51) zc88)) (B2 36 0 zc23 zc90) zc106,B3 2 0 (B7 0 (B2 36 0 zc23 zc84) zc47 zc108 (B2 42 0 (B7 1 zc12 zc25 zc109 (B8 0 zc31 zc100 zc40 (L (_x2 _hm 510 0x320b79861 251 0x2b07cf40000a41f3d00000000001ede97d)) zc24 zc42 zc41 zc37) zc20 zc80 zc54) zc88) zc14 zc107 (B2 42 0 (B7 1 zc12 zc25 zc110 (B8 0 zc31 zc100 zc68 (L (_x0 _h7 68 0xf)) zc24 zc75 zc74 zc67) zc70 zc73 zc51) zc88)) (B2 36 0 zc23 zc90) zc106,B3 2 0 (L 0x6817de189528cce5a709aea2ba9821b2bf08600d1d4451839eede16600624c6d49c02f7416cc703f1fda9180341045fe0c31818b52e1d604d1d445180) (B2 36 0 zc23 (L 0x2bd414a64096777942ea181850395da514210dc8354700a5ae0318287f5d6c6007041ce81a4504bcd7f9d812e6f4404abf64141)) (B7 0 (L 0x693b86dfa021c24aa198801507f6d21202629420c4a802e050a139a00136822dac09005d291460aa4010586bd82c900d770c118d39a7e480596d2558de0151bf15207005fd5f951c1) (L 0x1d97bf98881c6eb7edfba0238774fca080ccea80ac9d2401805abeb189011ded0b61c120cb8c8cd0901b040c131cfc54f0806fe07d645e01830761dc70261baad5b201) (L 0x5dabbbbee810a75c4e6c2072c58e16668092c4ad5ee203493694878c9006855a73152411c8e79ef00900ae6864def2408fac30508e73ac5201102633784b90536fb9261c0b7900fdc7085714fd89a00) (L 0x48ad5b394891c79f0aff74a422a21b419c890c8962405bd728011ec85f5a5ea00d79c5c174241187843d5704a014285101252a9f172c9064f3b354546414ae8f4b3480130dd56ada03) (L 0x37919e46249224b789c2438985c8701081747d1c23ca6565e880072edadd7a022739a3d04802050813b93f92c7079b151565c2dd46cca602c0b00f39c2) (L 0x125f0d596b8a1ca3c8ba7f6a422d58b0ce2890c719a2766e3280134aa4ccd06a030428e4f052411a56401c6b4a015b2110128009edbbc9068c9d3128d6415cf30735880130dd56ada03) (L 0x10b4fb1e210a1c83447bd3ea42280f55836890c68ffc059a5280110ae3dcc36a02633e6bbae24117443adae54a0132a91012356c15f9c90639d1f96c1641468b1650c80130dd56ada03)),L 0x7d213306265d6984582f05d4f8601f484cc182bb613d22701990795c9c024ce35c0700525082e9c08b9a235c70073081d409af46048aa97badc0,zc93,zc93,L 0x2609b05370a5a2141481ae05105db5554285c4a050e2bdde14038e8918600bb6aa81814b5072060040417600f05084993a8183,zc111,zc111,L 0x55665775c23a8d6ce614f89519186205bfbf608f48b749812399f9ac70aeb2a30d8040b7f7e07048e07abc5c075104d7b9b6d8022811bd605fe1b14980] [B2 44 0 (L _hn) (L 0x99aeb8ed2043c7d9086708c14d28983211fb35248015149a3442017afe77a070a1ddd7c21c13cf7888f08049d446c7ba031034305de01cc31c15ffcd0c57049d5b18d4a00),L 0x104d49ae020365f4f9c77019b080e01c63877e67408023bbc2f78201d0e19ce170b97a7cc01c16103da6c98050bf214642031b803072b467201c042c4272c08059dde5061c0,L (_x0 (_x0 (_x0 _hn 368 0xafc9d48cf75cfa8c5c38283e2dec000c00000000085e61fef) 201 0x32c4b66f) 11 0x344e198cc004eeac8af),B2 44 0 (L (_x0 (_x0 (_xR _hn 4 445 0x1ad823e7) 197 0x5382023) 2 0xe1087c821d98a7ee50f7)) (L 0x53bb86152041f81a87670945d971c9c3e25a7104700c2d5671c20140e74369709273af521c1228e1bd8080445a1b02ba038d4205047011b1c31783a24770055bbe0d8a00),L 0x18c20e2e1c5a175852070042833d2a6243a17585207093cefa0c1c411e8dd66c89046ff690bf60215c446a90805c87426dca00dc5b8a904801263ce5b3a0329a83044cce5c36200184699c348061f6eddedc1,B3 3 0 (L 0x40f1000400) (L _ho) (L 0x262fb9b18514512b907006306137720314512b9071948f1fff1c01bf84f928804ca143205c221929928706c106a221c012e6f09c88019ba64011c07a1fb5c4709010811d9dbc3c70c7ec5c69dc0),L (_x2 _ho 384 0x70d79229f0099d70a691e0728434966f0c0000000000476c4a1f 0 0x191ee30503a1244876559880ff50bcc862025eb35f9663ee01420f7e12400080000000001),L (_x2 _ho 384 0x7a8354d2f0099d70a691e068d17add6f0c0000000000a42066af 0 0x191ee30503a1223fb49c9880ff50bcc862025eb35f9663ee01420f7e12400040000000001)] [B2 45 0 (L 0x3dbc28a79202e4596013881217248d01c2ced61cd928113cfd40fc824130820376d81111d6d3ca203c822b68fe8120c10c13c6452d3c804ff72819fe001a665a420490611495569e00) (L 0x31c13722ca025a0332e2700558841a8fa435a0332e2709f947a6826042c3672827e9049b19df5da0428fd7a4f480993360db4a00e31c2ebd71139c8c12428d58ae8064c780fed200173854c4d6906f06df92a200),B2 45 0 (L 0x33e4adb3bc9085371dfa5a2441a62533c08086f931f0aba44858f9f78c09057b4120b0a07c122cf710800476ceae94a441017c405dac06591202868b2fdd8802cd554399600b8648a3dc806cd554399600) (L 0x2559e0b78a023e31211270338e93003a033e3121127094f857f886041bf050d34e904622cf7efa074a43c588280255efcad5c433a23045f33719fa021afad24d4801ba9926ea200bfe22cd66805ba9926ea200),B2 45 0 (L 0x6d52b0e414908ea8fb0dee24440b26a72080914f7c20a6a44160d784eca0a07d4a54e3de0414f3eaa4c890b04faa9642003416c971c6910a065101127bc917ac90f2b052199e004a4abd70f4904867ffcacbe40) (B2 30 7 (L 0x24b53e6600bf25d9457f0c9b50f0c8099405cbf4d86079ef745443229bc50c457bbd446004b101694322366eb601e1071398125590a76005bf3bc980) (L 0x9fbe2942d1ca4636007fa9782b6002d0a53c070b472918d82ab8e62dc710770ae863602e9b4ae5870cbc1c8101c31049001071168081297c546070cf8e76821c26d40fa487008b3cd489a00)),B2 45 0 (L 0x137233da08087d777e2482428f0a3be808136afa1481c2e3e3d0970810fb85726a82412df755247811118b9530202aa18ab8a0801cb73cb8c20482e0304f14eeac820444f4da1c0801118b9530200) (B2 46 0 (L 0x13ab4262708b325ea01a02d4d08d6602e4a61429c3d4d08d660b9192144dc43292b914a804b4d20859c714dd374a68005fcf9e3dc4846204f412f069c2452b8c3c7049bc6e3cb2002d30ba18700b4c2e861c0) (B2 36 0 (B2 33 0 (B2 2 0 (L 0xe43a2408929e4298357c0300c02c11457f0c9b518af887f0d952500457bbd446004b1016944fb3bbc508c8a6f14112c69a8600846b37180) (B2 0 0 (L 0x2609b40859b3dd442db2165068e2ae94348268e513a808175124a92949431005d803d0429df4a50a171290025b04050a40f79540) (L 0x4c13640b8ec5f54f905b25507a848f37204ee2b4d422007b00790453be9450842e251411c523e060640f79540))) (B2 30 0 (L 0x10244172004400) (L 0xf99f93182238b4f7670962135b98077e696fa701d609d65825884d6e608e37aa069c449718a4e706ffd0c84bff55a61069081c19989c61112c955a1c2db76968626fab4d6c9c0))) (B2 35 0 zc23 (B2 34 0 (B2 32 0 (L 0x4002000400) (B2 0 0 (L 0x21487a5094b4eb0582cf17540ce8b7c51832ca6fbf61053d349181666227d27a8d43e0059d03494424a360c609d4303140296b14084bbd2cd8265bef0500f4433ed80) (L 0x9826c40861cd77186803bce50c922cd544e0a79a504750881ba1e95110011d803c5129df4a14221712850ca28340182200758501813ee940))) (L 0x1304d902ebc28a528f99a1944744581507a84819cc1a510801ec01e4114efa514210b894501003ad0264963c505e02af941140497504c0a5c940))))),B2 45 0 (L 0x3517b123020288188f7008122dc21301c2965440ba0810c65529370241220d1df7a818b65d0e2020034dd31c0701ec2488082045740304a0df4730201393e60c7d80141be8e60200) (L 0x51df01582cf8fdada70923e5c6980a0384f2670d23e5c6982593666fd71066d66e61a0116b520d171070154011c263a8bd6a7026d01e058435a20462dfc919c132b8e8b370135d4d241c0)] [zc104,zc105,L 0x45e9e011080444afbfb82021050dc8970bade40ad8411dcb556ce90680ee5421c467231d5e98023f02c841c29113ce4408108940c1fd1002b070447b7aac82011b48aeec48027dec60ac201,B2 30 14 (L 0x61cd771816016085144f8010466fabe06056247ad426453785049cc0231833fa36686130015880b450aec4aad404502034604a9828140) (L 0x13e11849080498be3a75c21957074a7085c8fab3ee043acabcfde8088a68968c6014bb3a60c704fd8cbaa9c04611a1560855be976c60490e2050b1f1f49c24645319f708a2a78461e00),L 0xd46a3e74201d0afd9607086ed806e9c21a7f1e7471363b6bbb320189e8394c7112347f86da00b893ccd470523ef9769c05995773508106840c1c03786f070b67952281c1108741bfd8018b09edc8201,B2 33 0 (B2 36 0 (B2 30 11 (B2 2 0 (L 0x2019c0860098071003003a0004040) (B2 30 10 zc101 (L 0x2609b10562f43078c37614a1219aa060b2ff925412171285064274114390fff85110011d803c50c77d3e541b41d840051fa9d180c306805084d7868180))) (L _hp)) (B2 30 11 (B2 30 10 zc101 (B2 34 0 (L 0x1e97d2e470b8b70add813657e10604565c8489c31454e8ee711a0412ff061860cfe820fd80919e4946056ec86a1804071a45008fbe18181162164ae700aee21741c0) (L 0x8036002801702180a1003004a00d802))) (L 0x2141159b08052c387541c51de1e73e2811ac702ebb20222c083f1d8062bb656b1c114a98e433802429ed3adc216432a12d8104278c17a8e394270d4daeedf5c3e801931604cf6cc8ffe00))) (B2 30 11 (L 0xa005c086028400c00c801600e800) (L (_x0 _hp 35 0x7))),B2 33 0 (B2 36 0 (B5 0 zc12 (B2 12 53 (L 0x1c874451471d12318ba9cc4a460855e6be9896529f0860f0015880b4505914de14031c714b60840b40da1c242f0785015a7b1018021b8cb4605068c9140) (B2 30 10 (L 0x97c18453289b89941cdbfe252289c2094440047600f141217128500bac28541e1cd04044796ff9816f1c3007528fd98215e10c50058e733980) (L 0x965e4bc61657e8fdd1cc82c496cd725bdcad0bdc15c1e7ca570cfd0811d27bb4c70484335221c06078adc3708787dbefca0257638236004b1708da202b8e95ee600f906a5d80))) (L 0x2609b107e3a2465290a74ee181299ad65144a186098020964550083a60541307683260d0011d803c50485c4a1409c15dd508c7394e180436b12c606d7e89014c1d105030e6bb940) zc35 zc35) (L 0x70549bc61571556741c4888fe5b61c49b4330f2011986fb12716586cee05c0212b6d13701b1bb28b5c118c141e0480cbd08115c7ac4c70462c22a21c06b73a4c770888b4a4be2008f6053147017a56bf981)) (B5 0 zc97 (L 0x58b49771c5161e648d482c85c23eb1a0233dab0ee71f1a880449c118d3e819880e5508144cc0bec70537f38921c01283de6318097641daa6204139f7c5128046d20e43520113bf8292700d8e85d72a02) zc99 zc87 zc87),B2 33 0 (B5 0 (B2 36 0 zc23 (L 0x7ab1bf747159368b61c2042e6b4fe071c5471abf572411981e54498086bdebec62021c0d191728018e0cf5a5a009d968d6b6814ce70c117ca18624809a2172dd8e02210c74d00890d9d3ec069c1)) (L _hq) (L 0xc35a40a471442a37b172001c44f5a960900a47db73220976e318f6c8010793667442414bac4e4a1808abbfe42e20231e9ee03c802fef82b80200d2a172bec81548b0c125e09509480aedd3016ee023ba1bd8ea890753b914f1c3) zc33 zc33) (B5 0 zc97 (L (_x0 _hq 88 0x9)) zc99 zc87 zc87),B5 0 (L 0x240f28ff52058a3d42076491295956fde206279dd6b014900804cd328c3281205de8772c9087ecf50a9624229f741f7c490106e91048e240aa6ee93e64914f2af1011bf763610490536c2014c7e4117ca2277188a006bf4c0bd201) (L 0x23076bd47148bc0754f20c287cea060805415605f1c27b2fd258705abba8611c215411997c8062cea0ce1c3ebc205b2ad7411c111cd7687d8055b0a958a200123b175c700f846f9f3202) (L 0x15d7c91e88917f1fa369e0a408d1d379ca2901264679304242159bb106b391d7383025ec1a81589a9c68889093342c21bc2425e26a5f9559027342daf296401c014015ec3a164c0610143c33ad168907003c707732413aea269f7f0a014a06eeae203) zc32 zc32,B3 4 0 (L 0x21ca16641c4519a39a608564bd5f1c41f110b06c80453cf0d5dc21dc8c7a0705e8c6fdd9c0265a6d1470461592189c089312e30710e40811a4635707061e0a0c1819f7d7a907045fdd5505c0) (L 0x1e5bae1c705d7ac86d8a8b48cbc0705169197984184b50dd7025770ac58114cdc1757006a36db99c4ee105b6d37c981235d01a6045236ba51c17c5cccc604937645d80) (B2 33 0 (B5 0 (B2 36 0 zc23 (L 0x17732306312b741a1813a7355509914de1423925fda6053aa61018fee51c60f0015880b4504721d114273c10286005bd0ebd8091567d860860160941)) (B2 30 20 (L 0x3001401801440d401d800) (B2 11 0 (L 0x8373e017084473df11982039c84422f7015f2bf642601c3247836080cddc0c1198dd3f908060f2e4341c22b25dbbf5c9021333f5ea20199c97e7e7004bb44fd632421358dbafa8004f96dbc92240) (L 0x2aae6d263626b3abd81645378511b321614117ade7260f0015880b4504721d114267d823c601fc326d407a80b886045145e018035c6f250092b432980663e3be6020ee40d180))) (B2 30 20 (L 0x400800600510350051005800) (B2 11 0 (B4 1 zc31 (B2 30 21 (B2 0 45 (L 0x3a11740110049c4a1a102803400880411000a040) (L 0x2741a4077fd07d4a419418a608d3eae018121712850a6978094315ae99860d0011d803c506609b1021799cf06051af181980b5fa240affb31d43494f84009c15dd180)) (L 0xc020c0a600500130004036002400)) (L 0x1defac8a73283cb9d42dc3f4405a63499181a16a0d52328415d1cbd6604780e939823b6d79f47031d4f2318049a685f3719c483394048c34f7b700ba7603c1c1) (B2 30 21 (L 0x1401801440d4020c023005800) (L 0x6396fea629a887d9182f6d594b607a860614312532666008af9639851c1073a0691414290f450b34658418012872bf600406ed041c95593c82602db0b2b180))) (L 0x30604021008800))) zc58 zc58) (B5 0 zc97 (L 0x40d5352c2014ea901a62888bc0f432011cee9d19708e77b40e1c418717a1e4807acebc621c36ec204cc339f51c11074b0e4708f7f1ae0a200c57ef87b7189c3c13da201c6bcda46005c966f74202) zc99 zc87 zc87)),B3 5 0 (L 0x85eed2f4704820ea165ca2612031608044c24062dc2224a8784705cce7d67dc026a3c13b7054ef0b81dc0853d84e2711068811e3ffd86704d004fa9806ce207327078c0af5580) (L 0x3e5d7abe60900784017f0c2433b404697681c427a207b09281d2f08ef50810c830d4290a402344b1cb949048be50b758a402e795fc708107a1c101e12569e90806b3162d01c3ff3957060800a54ed8b1e01) (L 0x10cf50741c11083c96070be9058542e1a71b51050594547a01b150e2060844f96281c11d6984517007f90b101c145c8749871484081f361ef0604689aa41811d67a4b07022945ec180),L 0xfbf4fce80801dc631960203e131fb4071d09e6d17e024133e9f211c8090115e380201db14a568080215360e702017bd2de700800e437df202047b00304e2c9cd402017542a547700c843a840200] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5014(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 32 d C->0<=T0 32 z d+C*z.mix):F5014 z:=by
 have h:=pay ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ (483343) ⟨by decide,by decide,by decide,cast75xh325k6⟩
 dsimp only[F5014,holds,coords,R5014,qval,coord]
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
theorem LF5194(z:Site74)(pay:∀ (d:Line53)(C:ℤ),udV .psi 256 d C->0<=T0 256 z d+C*z.mix):F5194 z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem LF5154(z:Site74)(pay:∀ (d:Line53),ub6 .p 64 d->0<=T0 64 z d):F5154 z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem LF5143(z:Site74)(pay:∀ (d:Line53),ub6 .p 256 d->0<=T0 256 z d):F5143 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75tj394k0:uAos .skip 64 ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ 0 1263574:=aC [L 0x3f388f1463b953050e2c40910aeb5306ced5bd803b94a55084f9a0d98020009a3eb14432ae8a500428122981,L 0x4e1e1b18a18b2024427ad4580186cec9bd803b94a55008008113e6836600800268fac505347d814232ae8a5004280a2981,B7 0 (L 0xaf438d860c4103e324a059e903f66096b7bc5b9c03be8915a708d27e7c8de0011c93fc1f80041745c3420021a54f4fd8008eb93634a00396201148e6591c3ef0f282c706729e06981) (L 0x3285ea431c18d97f24b0805f1754eb4205b423dbd7708add29d4c203172efc82549027dffc2ca200958535d788044440969342401b703008440bfe820378d74504780668e5b36f201) (L 0x182a1feb5c443f1fb10706222f2859c5a3cfc36608bed93fa9c3241126d8280139dbb399c046ead190703c3232bb9c012bc01ad680078880244d40ec70e0a3737e1c16cb65e860907fa1c580) (L 0x2b448ba57007141b698147e5abe8704d508d551c5596347e6084a705ab1c3841d12ec70111387669c026dd2c30705d3a90f51c0bc1038a304a1833483cd7a7049d27e3d83) (L 0x2f3a071471916c206c9c54853eea60861677139c3129d8220f800a89af675c01f1e9a107035af2ce58098fc11f2703d840128707a470d07b4aa01c1365b2f4600cbd5f131c2) (B3 2 0 (L 0x17811f4303a411b1785055691521ba69112029776bd4aa80c84f0deac324022beed81339012b9f5a414a413b7914fe169017e88c0733dbdf6c80c719834df1a4113337ae0980c7f3a55b0a00) zc12 (L 0x2c2c7426a39b2d51c12913beeb715c1a232582e5a6e1560e89f43918035d39098702624b3f49c15a2c834b7024440aebb03660cace15d29c1229b6cb60d1a389140)) (L 0x7da03da5cb7244e0357059c53f5d9ae411e12b4533890c43c9c9a9c241433292b5c80aa0860d322032be5d68ad89009d38a8baca403b7c5b93a19050811cd48e2406a28301ffb0755c2031eb2c50b049045ea78d1c203),L 0x1f9c6a5461dc9825112216ed4819574550f676e21401dca0d50a7cd06d4010004d1f59411ea63d5048502d141,L 0x1ada4348729bc50c940c07e7f260f784201413784240916bff718324247eca70163739b9821b5cf4a4700b04035058c86095fe535d81,L 0xf3cf60e1c63aa9df2070c47b65a59c02598cc9670c8f6b0b01c18f6b0b5084d9b4351c37103505e700a2f12229c279e3e4ac7031040ec2ffd860841fafa15c0,L 0x3b07791411d1b854600624afc1851f63f7460137b99142215d005087a15b942caba2850756b6e1435ae462c6053e6836180800268fac1431bc2ff560986340540,zc65,zc65,L 0xd7b07771c1322f3eec70278c2b641c5d7c4d54c70046a67271c58a3831960946439861c1113d7e48709648ba781c01f6b18754804801bedba200338200f83ce341c2b109be337084a92393dc0,L 0x93707a01c53676e200711f195b01811b3b56f6084c05cf01c420e60aa0701949c1401c1776714407030040e75e0806053172f1d8028454a6870892ba80180,L 0x9eb871c608a8f0e121c53b19b5ec700ce4db2183459b700604801e7b98215c6ff4c71082f1f7d1c07bc4c48070623431cd1c0dc1004246efa1c12e8e8ae3704dd0883580] [L (_x0 (_x0 (_x0 _he 498 0x203e4a801) 165 0x7c00caf) 42 0x1),L 0x13fb9e728090cb4d5e4dc60020e5d05808184c65669b024216406d18780a0aa7ef20201f5526149f8047888c0efc24352803018da99dc020119a72559c0905a9b359da200,L 0x3da6faab580a40e01701c0c9f784f0b80e40e01701c312cb1fc0709c9658e0d6029bb1fd2b7089e616f402013d4d96b4b805c09108d020319003007880f9802017c60b5180804c11986b8200,zc59,zc59,L _hw,L (_x2 _hw 509 0x1c01d47 165 0x14012c1),L (_x2 _hw 158 0x47260d5576468f9052382231a49a82f7c668e5f49da5ea8eac7778dc8deae39e76ce05d9777a5dc8be4403c7e41ab9 42 0x1)] [B2 45 0 (L 0x226c0d249a9084e9c646092446d5217ac7088c5f0856024014fef537680cae4e0915a241e861a5a97132e203442a031626bdef4c9120208c09adb57aac80865d3e331e0022939cf8d290793f41774600) (L 0x6964959326428ba596d470076f7363b3a438ba596d47085b478248e244159667328a90445e032c9a047dd1dd07580b11648ce92001e5ae13708113dc4c05fbadbf7680b3d3d1922a0021e0ee7f11904534848d3fe40),B2 45 0 (L 0xdf34bee700908d1980c7a0244509a528c080a7098d33c02445b3c7178c0905068460e260412261661d790889968a33024042c3063bc091082e0100276d661d0090c86af7cdea640168bcb44f9908a2c7869b4240) (L 0x9332d15c602b33c49460074594787a03b33c4946086c6d72de204139967f7a804487dbb95c710eeeda248008f00c3c1c45d9201c2fc4999c3942f527d70051970f79e001767945b980451970f79e00),B2 45 0 (L 0x8041705bd59088ee4e5d3da44315e0bcda809820a0c3cc2444261a3520c904ab497c672041c00fbfa9590b188d5733a002d1368b6cc91050ff5001866b1007e90d044ad4e7201168bcb44f99047003efea5640) (L 0x13310664a808436c3191c0a1095565c80c436c3191c245c7160008006df00e89c385c609a1c8054aa0d95dc418fb68a5e80adf12d679c0606f12a0713f18801301f19848115cad1e47e00123a7c2c12905c09ac0df600),L 0x1fb761617087c7e5dd5c01d5dd404b880c12f5ac25608b880c2d4080386004c8902585188131c5195323dc0137cc50610cc403d74fa260d4318afd82,B2 45 0 (L 0x78facd0ae79089aa96aa24a4431448c41e8098427ecb042444af714a2c4904b3a8beaee041e80e6da5790471d325412005265d369a800c1d6afd012441461f400623f40dbaa4229379521739007a039b695e40) (L 0x67938e40708f2a51ccdc218dfe4045c46bb99c218dfe40898da1ac1c036e43b160c742c6411c174ffd3513a34727d823ac0d390700e0ad9418493102c48ff8982465d153b703a34727d80)] [zc104,zc105,L 0x1d90ca6e10913b9303ea9c2bf8e661b48106baa66a3b241ea42cef67108fb129fe7a40ab8bc6f3c804f0338c34a002064939050911e840c093170796080b054b159420163b167e158007f0d42f78241,L 0x6c2d484c7069000ba45ca6fd79bc07046fd79bd8258e4200a7046d0b695ba00205804088815374ea043822010e87f2b1c36571db4f700848f426fa01,L 0x2a93fdbb880444f196b9c2110de927708426d44536042415cd9d280448535d11c43b351e6138032e9defa1c23e88d64ec812cb080d7668ac870c46c6bdb7201c8e8ce727010347a6f5201,L 0xfaa02cc6045ef1c945ca1031354070503135542cde510a604fc8b9db9c01e5004093b1cece9c482102729eab184eae984f60132f652f9c1,L 0,L 0xf3cac38008153ab4ce2aa017b217771709bebb0a99c36204bebe08091e504639a0050e8c4936805e92e4851c2223ff34208085f985f2b20031af0a46c802072a51ab20515a0300683c5cf02033ae74b9cc8092a15cbb8200,L 0x20a449a48c24525697ca4989046f3d7a0e72423e1da53e480e8cf0191120336de58a914904dd15f8e620216ddbf43009046e79d6b17a40146207ff06900447142314a404ac25fe3fc9179c00c01165d21a009085fd770f66642,L 0x13f7e4088090075e4625e02431277a3e4081c4dd7f8d60241160b54c4680b0b3b89c0201249215f100900478356a10241a8ff232808006fffb0a02047b0030250e0f48020211850a5ea39044029562e8e41,L 0x3be7ac198090161ad271a02433766ebac081ce987ea8202414221fe4d2808921b29d402416db641d300900d68a03e302411fafd697809014fff11e0204171004006f2a2dd80242124264c8239008052ac5d1a41,L 0x2f569a6008149fbf204402403af2312f0090c93bd1f2020726ebfc6b00904b05aa6232021859dc4e009052490af88024023c1ab5080904547f9194024037ffd8500813d800c0128707a400908431ebfd48e41] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5128j(z:Site74)(J:ℚ)(b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:Line53)(C E:ℤ),u9u .skip 64 d C E->0<=T0 64 z d+C*z.mix+E*J):F5128 z:=by
 have h:=pay ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ (0) (1263574) ⟨by decide,by decide,by decide,jet75tj394k0⟩
 dsimp only[F5128,holds,coords,R5128,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h+(1263574:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs778k5:RulesSp73 .f 512 ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ 3798034471:=spC [L 0x1f443461013eb10089cc526b5338700932900c9c23aade82c700402ebfd120600ee5d7429c1,L 0x130330be9c34c0c8b8c7013ffe317512454c0c4550bb7543090203522c050f70900944f52c9924098188a00704ec8d0ff16240102207b76733a1600,L 0xc95830126507099c5bc95d506004cb9e9142059ef25d508ebfd1201c21265138388084f78fc2a201eab7a0b070100027bc97bd7044f867c81c0] [L 0xb009b8840090d0e8c863c7e43df84904000903fa13c8c0024216866f60400a00dd07e1ef8028126e433ee180961fb9b000241188b801ee191980080b009b884009050986a7800240,L 0xdcbd82760090b1c5ee4b6c643a4d6a814009004e4cb697002822266accc200a00bfb0edd980281300f6034f80961fb9b000241a72b8d84f81980080b009b8840090544348fac0240,L 0x57bf9e55f6462bfebf31a691875156ac73e4031aeb10b63909a0ae55175a407c8321d684906215aec9dc2eb1114ee080494a53e7e1240248352ae57901a221a999c375949090f803fc42] [B2 45 0 (L 0x587ee60672280161fb8ddbb6a184e205211c7e8020b20573ba9a0daaa8285a12a814064e17a281161fb9819ca414232ee562e901502760c50e405da27a906f9169f4825c85341e1490561fb9819ca40) (L 0x161fb93b7b6a19ed3a4aebda40ea498a57d290cb6949dff12a8121e2705da81108cbb67282426f7089c5579045364e6514a4447d204592fe1a74a405a9d0d0c4c90561fb9819ca40),B2 45 0 zc34 (L 0x9295d8a25e461b5da2e752900cffbc5011a421659cc66fb9028853e781ba416e8a1e3871c8a0ddd2e76414a08069c6813fc42eb1114ee0803aff43889a008c0944c4707aff43889a00),B2 45 0 zc34 (L 0xdb040771164628e33eb0f690136c074a74a427a3cc74971903c8ad8d192a41d194963671057cde8f282427255b4057805ba723994a0417d20c592fe1a74a4059a8f8104c904b0fdca99ca40),L 0x2108e4449c25cc7040ee4c11006e561181716935aa051c013932da5c80cf412173f2011e829f861c60639786a011bdee15c711802587ee6c07076fbf7fd9c0,B2 45 0 (L 0x318c48802200c6311bd6681af056fd85e0013ad9972f190d00c9e43a6a41264ac566710c6312200a012b8e8f99e8012d5d5056e003367221e7815944119f87a6b4800c6312200a00) (L 0xae8f6f5e9818b0fdca920246149ad502809009c996d2e02437a09c52d809054c926fa5c4b0fdcd800808684b2e85024137bdc2b808130041b25fc34e9802c3f73600200)] [L (_x0 _ha 28 0xf),L (_x0 _ha 66 0x3),L 0x93bc2aa5a42866d5cbb89be903a7368d7ea037f3c3f9d5bca0525094ce5a04241e29a6364a09e9ab2ef3aa40241e29a6364a04469a8f50132831010307b3a43c4802416853d7283990354ef4e102241,L 0x653d5ad1ca405abef65acdea2d85e97a8848a815e1caa7e780b381dc4dc02412c9500e4e4ea0cb8a7d940b0284fa0587fc7a9037e082948d6e5553900a46461b7b8281,L 0x75d5f5446691ab1857f69c3772eb56c0a9004e6d6641e42811135d21dc811da095a910243768256a4409105072e8b5fa402a82089cb60df402411404d7dc71901449af24e8241,B2 30 179 (B2 33 0 (L 0x8e5c9f03a00f4a004007369baeee05865d5230719e9482937e2b4070596cb3bed2038949f6bc281235f38461a00a00cb6f2adbee00ede73c5cc80bbbef41eca00) (L 0xa005c086024400c0068022005803)) (L 0x1ba869718641caea24081853f31e342033daab3b3080cdf0d2837e013aff4480705c79b0ca9c371e6c32a708b867153220138985a09c801003a54240677093ea515f9a00),B2 33 0 (L 0x8423911271db97b04edc61de09827080cdd43008aa011ba8aba6156ce2d5b1c04b8eb4037308ed85c1111aa2044811801587ee6c0701658c3185c2192742e7a80088de8081200) (L 0x294b1d55a81c89f67189e069562f8c3080c4c45f55daa418a4b5a26192ef65007e03ae157804721053262041e1046e9ea0702001beef3de5809f7113a18a051c8414c98800e41735ed201),L 0x365ea25b6891a58c89906424627d5a40312c4f20d9a4316c28f435c0a0444fcf49460224698c470090c4b19145562406d999695ea9189e08224c76a83e790a965f1c9a6240,L 0x494bba77fc919e9c47975d24613792dd6cf90347d488211e431f8fa9428b2a0450054ff6202311663fe809044775ecf616405f47e69d780197d9a53b600826c378bab918d50811ee99c53a4905eeaabb9b3240,L 0x932901a4002866cefcbbe009006b8f7e37802838bbaff82e00a0557db5d1ca02ebfd1200009045bf2c83c80282149c8b15c00a005bf2c83c80281497915da0090c4000c1143f6809639a05e2b8fee8e641,L 0x528215b37b2a1af589c8b9464038df7e521b5a086dd9ad3e55a80135eff2dd6ffb0747d0e278a022113eedfe40a04dbf110f879682275bf89841ea00dbf110f8796812a440750c8f88c11076ae6dce2a02d328420ada41,L 0x39dcd2dc00246372f609d800a19faac9ac00240260a06a6000a08497915da00280cf4cb695800a0631b4b953202161fb9b0000a04931b4f16002821a533f43000a00931b4f160028518003065235b9554e41] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5206(z:Site74)(pay:∀ (d:Line53)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .f 512 d E->0<=T0 512 z d+E*z.x23):F5206 z:=by
 have h:=pay ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ (3798034471) (by decide) (by decide) (by decide) cast75xs778k5
 dsimp only[F5206,holds,coords,R5206,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xt1133k0:Rules53 .g 32 ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩:=rC [B2 42 0 (L 0x20338101119c3b8600dd37c558cb77e16500b75e1b58219016e3600400120e23501a381500368b9d50860969140) (L 0x20323109541044670ee180374df15632ddf859402e98b3f6086405b8d80100048388d4068e05400da2e75434064641a0323102),L 0x304b4814440670050501ef90024710eaa715825a5013470285006d173a183201a32b6703886b59982c80b7186020009071185011942c0581,L 0x60969018480ce0050513a72f980449b901271704b490168e050500da2e741833360bda67008227a039c219016e307004040120e230601a9b3d8581,L 0x304d4014189931be601931845e9c224387606084870ed419d50785014745ae18346a74896700cbc88ad9c22582254870060401b153486023a24f0580,L 0x11673a08710c13501415d390fc6005610ff49c243dcd850a3562dd4127541e50051d16b9826a20480605f72cad982960895260180022346a1601b1534941] [L _hx,L 0x1e3048060c8d287891c776608b4c7026c367301c7189492c603322e33185bed7910470062a4290dc03c101c809dd71c043b5034600a7e80d45c0,L (_xL _hx 4 4 0x3cd6e0c800e34cb58b9e20d3b4222192fc180000000000244a9fd39d),L (_x0 _hx 0 0x3332044e6700c4cd6761d6689136d772deecc442401a5a5307dd0201c00000000004ebf9d8001),L 0x152c787c0811826a00181101324f808009a71f290205a963c3e6053aa0f018028e8b5c0704a59e6901c0192bed8bf808d9d21870201c01019ab6b9fdc0d8a9a406045bbf0b01c0,L (_x2 _hx 197 0xeb077d 0 0x4000000001),L (_x2 _hx 198 0x459f8d 15 0x1d7f3b),L 0xe1da5a81c41019c00607122d101806e9be2a071470ed2d581d1c0a0501b45ce8181254dde15700c80b7181c016efc2c0706bf2efa81c120100907118181] [B2 45 0 (L 0xa90e6050f167c3cd87171d0e18701225932e5c989a6695011e5cf85821baf087f70332083d98221930229704544017b28df6033ea1ed40dc4358960574b0b1580) (L (_x0 (_x0 (_xL _hx 84 442 0xe93042c00001fcc10b) 389 0x1) 6 0xf174c19240080e757e00011052d3e9e176111aa467c998202f8cd5105a5f024d1c13fe127957)),B2 45 0 (L 0x1826a0060c70ed2d41c734d4b28070297a74fc1c91114a7360213cfb7d8029567d50565fed961c017f89878708b5199801c130100d8a9a41811eaee9160e582254980) (L 0x54b1e1f0204609a8006074d4b2801c0297a74fc0816a58f0f9834ea83c060c628e4430a002ddf85807094b5900f1c1c010362a69018128e8b5c07017fd77dfdc0677062bc70593818cfdc0),B2 45 0 (L 0x304d40143e1da5a861c69a96501c052f4e9f87204288a1d809d507850104bd0c5822cbfdb2c702ff130f18216a3330070460401b153486152c112a580) (L (_x0 (_x0 (_xL _hx 84 442 0xe93042c00001fcc10b) 389 0x1) 6 0xeb065ea740080e757e0000c3e0b249e176111aa467c99a14c46ebf104d83e0371c13306057f7)),L 0x7d6cfb98630a4405014cb2ffd83304d40505a6a59418014bd3a7e7146148907129fceba7005bbf0b182603d985058006c54d25009d50794014745ae605dab559180,B2 45 0 (L 0x609a81431c3b4b561cd352ca180a5e9d3f62c4ea83d40a3a2d750151391a58019027ba608ce06e3d813000d8a9a5405b14a550289fced40) (L 0x14fbb57d86a963c3e0710c1350018169a9650070052f4e9f820554b1e1f60c9d507818014745ae070b4e278d81c016efc2c070b241a8818160101b153481801c1c68bf700ace61081c0)] [zc38,zc39,L 0x426a3801c43a3a4b55081aed4ed109c02940b2e5e8144c384b59c1d84ea50608c2da1c862021538ff77a800c700c006201141e25a9080884080253d2830701c1ffcf41c1c0cc3d6d700bfb5b300201,L 0x1c2d10018418b3e1e608188d1f06d9c0f3ca479a717167c3cd815bc4460600bee8a581c1172de3508808ee9eac39c0179e9790880858622ccc201e0103f317a81814fcd5adf700656fbadc201,L 0x1019c00184e1da5a8071868b43959c0b56b61da715c3b4b5184bbdc7b2870900abb6b9c0bfe2eb2870a67923741c18010241c46018034702806006d173a01c12493d6bf702dee99341c1,B2 30 11 (B2 2 0 (L 0x2019c0860098051003001a0004040) (L 0x40670050e5f8abb18e10d223417086d173a18114f26dee70c7ac3ff69c2129ac406000907118500d1c0a1416122817600c3852271c119d11e1e70076d0b9d1c0)) (B2 31 1 (L 0x7d6cfb981ddf030dd84154b1d6e616027727980134df43071b8f107dd8114745ae6177998c225cf564e7058006c54d25009d507941b7a327505da462618012fef690700bdbd4140) (L 0x7c880921c3e1da5a861cbc567aa9c03e49a48e718f3066a58151d16b8611c6a709402d3fa7f07092e817661c1181006c54d21809d50785069568ad58034fd2a9870879833521c0)),B2 33 0 (B5 0 (L 0x3eb67dd411826a050c70ed2d588dabe867618a95a154013aa0f50d032254180266730070f6c7181a49c09b60cc00362a695028e8b5d401a6a59460a05d8111801a284379704a963add80) (B2 30 10 (L 0x87e0bb2607453b0143b960e8460563c5dad86767c88d27146f450619c1aa6c8250d089d1b18065151fc60123975981c51a100755be398058a2df260393bc1618228dfbd9c714af811c29c0) (L (_xL _h9 12 7 0x4c1eb16c6e6e572602a5132cc9049d384111c6883945c51ed701c8cb238a8b525a0d4cd704da6bd3489c907eff8fcae204b9540e1da0ea4b0d03))) (L 0x1f5b3ee604c135014416220152c75b9861b57d0ce71952b4294027541e50c40670140241148960335d431d837dd97806058006c54d250051d16b98034d4b2860840bb0221c01247d318709e2f976981) zc36 zc36) (L (_xR _h9 30 0 0x18e7b67c00024f5f80846d60451892b83d377599422cd35f51b03be7a193ca752b8f5dd6f50067739693239d1d4f1)),L 0x3eb67dd411826a050cec412a58eb761b6afa19d852942044ea83d40a3a2d75089233c9180294030152d1ba5816c2469160773922fd813000d8a9a5411a6a59460a05d811180,L 0x3cc0c9d27057656b0184148314b828186d35b311c033454dc2e8175f1a121814c32fa26009e85c049c21f31e40600ceb77afdc01972c970580d9b240e79c1ba10347915b98058b563767046b36b646200,L 0x1826a050c70e06d5809900318bcb7d9980a04317d6153208113aa0f5028e8b5d415a6bc25091723965802361417608a3f8f95813000d8a9a540fad9f7506daf5f141,B3 5 0 (L 0x304d400612a58f0f81c61cb7a8767031ea66569c554b1e1f6049d507818014745ae0705a2379621c25d8d86ce701ae4ae621c22abc7cb070580406c54d206029cefe818056045d3070773851fd80) (L 0x18873a801c3283eb31508037d5a3280206777d49b2a800940c7b655a456fab465071161ed95be2021269723f829021b6f9c92204c3020370312a41c01184d05008093f8b73c1c0298c58970800d4ecc0bdc1) (L 0x9cfb10060e1980f101c0902eba207006699b7185117105b2e8011db183aaa0548175d1605ff4586180427a27587108c3507d1a00902fed407104e08016013aa870087e0bb21c1834bac9870080ac5a25c0),L 0x5ad0a401c180ce00060ca4bfae01c014824f28081a393c9a01c02e96a83808169049e518168e0500600da2e7401c18b7491807085d0bdcc0200bcb15d0071040080120e23007009ac76095c1] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5060(z:Site74)(pay:∀ (d:Line53),ub6 .g 32 d->0<=T0 32 z d):F5060 z:=by
 have h:=pay ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩ ⟨by decide,by decide,by decide,cast75xt1133k0⟩
 dsimp only[F5060,holds,coords,R5060,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp635k0:EvenRules53 512 ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩:=evC (B3 0 0 (B2 30 9 (B2 30 0 (B2 31 0 (L 0x3244be7181700ef35046d0cbd61c148fbdee6249025e961c440115ee957580) (L 0x17aed14605c3fcac9817e4f6752709aa9f5841000860ca6984)) (B2 31 1 (L 0x7f5a825604da197ac1c191f7bdc60b8ac51f9864812f4b0712003af74aba600f8701ed80) (L 0x5ebb4518181c0bff605f93d9d42218329a61a4097a5984100c430653581))) (L 0x11da0c6a87040f604ecd42c81c11109fd970804b675ad31c26da8eb447185a17b1dc204281095ee957580)) (L 0x72ced4186648101fe015f31af1648046d950d4cba41492b3c8bb80abdd2ae8020157ba55d610911be48416444052015ee957580) (L 0x71b1341866a6cee06015e44dae9c8046c846d734a4148cc8134580abdd2ae8020157ba55d6108f2fee3bee443fb2015ee957580)) (B2 40 0 (B2 2 0 zc98 zc98) (L 0x5ebb45181918aacd6224097a5980286119c604401)) (B2 40 2 (B2 40 1 (L 0x664e4e2c5892ca331365dc8e813ed5cbc28c9107b2c6dd5c344345d3e6a9007b2c6dd40240138db114f591257613b4aaa40451e30656e60edcd640) (B2 30 206 (L 0x5ebb45062cd99a9a09ca3ef2084809de49c262b139b600901fda71c04000480fed39c2) (L 0xe5cc466120b1e6ae565a591e719c5b4860221411c1a708ccdb714da036edacb7978009b48085a0f125c80705b3c3c0200))) (B4 0 (B2 30 170 (L 0x16a1264a0ca411dbf86b6f492c85593f6f60086e4eba229916240a5fdebe439ea823cfc801bce86d517240a720296bb290da495042a52411419302d2ed6ed1224113aaae1fcf7a0336aade082a40) (L 0x6797002e704882d3331cb373f302730863edc5adc7b950cc3b8c0adc7b900704882ae809c237ee819b48045c40d137212c70482d826e7601)) (L 0x2c67c8580092c42d0fd4c0028632451d1a7096803b5802001bba927800900c9147468024012ed8412009147800c15a2d0b148d904648a3a35c1) (L 0x470c73c62c6d28019dc671720e392d3d98071700401299447181163d57a670cc01481000260097481) (L 0x2d09f4430024158cf90b00092c8872020300286648a3a3470cddd493c00240648a3a3400900976c209002453c00304b48c5b463641))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5171(z:Site74)(pay:∀ (d:Line53),ub6 .even 512 d->0<=T0 512 z d):F5171 z:=by
 have h:=pay ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp635k0⟩⟩
 dsimp only[F5171,holds,coords,R5171,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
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
theorem LF5162(z:Site74)(pay:∀ (d:Line53),ub6 .even 1024 d->0<=T0 1024 z d):F5162 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa163k1:Rules53 .f 64 ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩:=rC [L 0x6a912f5191843461005a5e914cb6b1c850dc90559401000aa095018a35840208c94941,L 0x6a90f552894401697c552228d6103b6b22b50074427241565004002a82540228d6100,B2 30 7 (L 0x404400d0051001000) (B2 43 (-2) (L 0x85357ac6207ee25d1843c61285053f4f5542acc2e0505eaa56718313b894187063b46ae18014102a44b85403522e4508a707a940) (L 0x27f61ca614b6b29a1848986285045b58e54267a8205115408052c081860556c402180c0007d9934d801fe1bc5085df99e980))] [L 0x429abd61c725506b067045f561b58740c9140605738fb618410ec9690701e040233d9b707004fb456181,L _hy,L (_x0 _hy 0 0x38c8e20000de3d61219ca65da8466370442f02d4801001b4b68001)] [B2 45 0 (L 0x174fc24871c9592a329c12aa04076256acc70183ed8b9d8612a0401be5848601e224401801ea335907074cf0b0180) (L 0x1b9f20143d1370d5145b594d18b33d41050852c12b9813266cc50d800ff0de403974601401b90e3c604466964180),B2 45 0 (L 0x9fd9c6861c44b4b4c9c190fd035354d918e18448102fd29a14126df0c060132e0d0180639b9d060532e0d0180) (L 0xf0180143103ad8d6145b594d18e14b04ae604c99b31436003fc3790133d4105004cb83418021dfb3c6044cb834180),B2 45 0 (L 0x354897861d75291998122df015273d4101431a1d76861060403fc37850ad6ae0140171bdf0604613ef0180) (L 0xc71e8006016370505722fa04618c71e81441032450608f88d9941fc01fc50c78404fb45650a2b723018019600c2c7066c3b44180),L 0x818549a60d8fa070589722fa04624900846771766607f007f1431e1013ed15941103221060552d4de980,B2 45 0 (L 0x31f40e0871d63cfcb69c114be89f624bf6fdc181927f4506045bf538e1c4168200ef1d02180cb43bd060056b00e61c0) (B2 46 0 (L 0x209d61b60c5b88327f65ac614b6b29a18b67a820508a5825718164cd9850f0001fe1bc5032c250d402a1c6e960066ad87580) (L 0x19e720c60c4fece358916d653463852c12b9813266cc50d800ff0de403fc2e81404fb456504cf504140))] [zc38,zc39,L _hz,B2 30 28 (L 0x6a912f51c4944235862b41a550867a8214514b19d9610c007f86f404c388814013f6fb0604c5be6140) (L 0x713a41f61ffb050a587d0806ed6046e22a218216d2240ad7a9f3584331021dfd7d4117a018660b984888180),L (_x2 _hz 286 0x56593 48 0x136391),B2 30 21 zc102 (B2 31 0 (B2 30 22 (L 0x6a912f53881664bd8219ea085046c70195832f12961610c007f86f409dce8314048b8ec060cbc37b4180) (L 0x33ceea5454a913067da7b545b6cb7551c5a300658119ea085152a44c214a56b1604c007f86f405901b10286f3375087d7a78180)) (L 0x1f5e9e060df11cc1109b08b61475fd98d87faf4f404acc2e1451f66627611400d48b940924ee71401b185a06087d7a78180)),B5 0 (L 0x679dd4985d5225e5221e3df14698e4a410546482180de9964038c2fd14131f93ba604fa92ff9816003fc3790033d4105030d31354223f965e6044fecb5980) (B2 30 21 (L 0x21cca259856a912f06210f1ef81851630d29a7169800f55801b05875603bb3de7181ae2cafb60cc0407f86f050067a82018061a626861c86ef9d7dc0) (L 0x2289f19476a912f518b4bf5146691d2e51a87d6414165b7d2504f0249141200154129001146b05010465bd42125ca8a60996df49403d10263928140)) (B2 30 21 (L 0x818549a6150a6af59882a5cd6c615402cce98556dcb1c6068b11bf181b3ca71060c78404fb45650040c9141803d07d81609835d4a982360b0ea605f22e00980) (L 0x2948e2ab1c52aa8c6505fc863415c636032b6871894035691c4e38424009ac047b9c0f3529e8271499080659f8746005299f981c04dd066ae70841a203672027f541d46704c72cd8f1c0)) zc81 zc81,L 0x27a66d5242055201b92b081d4d81d666a0671ff95d6084fc460a0202288abaca48038ffcae81c064653317281493c0c06222d6b070485d2834ee03,L 0x40273811424583f5c733081d1663793fa06c47b2f8608805b2fa02013c7deb01c801009a42f1200188f65f00802968081c4a053b7030277a85cc1c037df5903b8065dcac101c0,L (_x0 (_xL _hz 4 140 0x2087680007b572600000b91380000f57e20000d9591) 0 0xdacfe8004d327635b1),L 0xd5225e18761a62686273d4101421996f5960457065998028a822e61060403fc3785071286c141,L 0x354897861caae53ad89cf5040504dbb35f58016846ed60457065998028a822e61060403fc3785024de51141] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6009(z:Site74)(pay:∀ (d:Line53),ub6 .f 64 d->0<=T0 64 z d):F6009 z:=by
 have h:=pay ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩ ⟨by decide,by decide,by decide,cast76xa163k1⟩
 dsimp only[F6009,holds,coords,R6009,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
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
theorem LF6015(z:Site74)(pay:∀ (d:Line53),ub6 .even 256 d->0<=T0 256 z d):F6015 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1063k9:JRulesB72 .z .skip 256 ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ 0 0:=jC [zc96,zc96,zc95,zc95,L _hE,L (_x0 (_x0 (_x0 _hE 342 0x117d379812c000000009) 73 0x2dbe613) 0 0x1),zc28,zc28,zc28,zc82,zc82,L 0x2c1e5c9e1c6818a2ff6086b666d7e20115c40a96c80156dc331d2017b9dc71448020628bfc0201a11990ac88049f082ac048328705623d1d15c0] [L (_x0 (_x0 (_x0 _hj 266 0x36abbd4000000ceaaeb) 182 0xda66eb) 42 0xba9f9b0000000007),L 0x7063355ba0716f08e1c880c5985c740202166171d60a4d030cd1c53ccac766a80b68421c18cd56e806529b6945c0,L _hF,zc85,zc85,L (_x0 (_x0 (_x0 (_x0 _hj 266 0xdd66ebc00000f5b9995) 182 0x375abbd) 82 0x74faaad) 0 0x1),L (_x2 _hF 371 0x5f3f6b92e3 19 0xef57bd626e002bb0c308dc64c0142fc4eb9),L (_x2 _hF 371 0x114d8d692e3 19 0xefea42976e002bb0c308dc64c01417c4eb9)] [B2 45 0 (L 0xbe5ed7061eb3af3118b3609b0960842953181c0290f7bc6085218ecc1c2800081b0c1d83aceb05509036183980) (L 0x81b0a2802001a2cfd80715fe15c601c6206c28a61052687b6dc21b74073008056b32d601c480101076f0895c36d16a2e570a06c30701c0),B2 45 0 (L 0x5f2f6b861d59d79898b159d80260a14a98c1801487bde60a90c76618240145675c1980aceb0550881b0c1d80) (L (_xL _hF 88 9 0xab105bcec294db5b200f0632e55200025eb606423c462046c7768083b842829ba6130e0b161bc0a4022b824c30b)),B2 45 0 (L 0x2c9e3a6471ca21d0f7dcb1036173c708deaac0d9c0af9770b609544988c1c21e11503626018181b043c60440d85cf1c0) (L 0x1356dc401c6bf482a4619356dc54481b0d1860b06d29018833104604d62aabb1c2c0186279f345c05243defc70482e627a5c0),L 0x3609acf60df44323b1c08617fc2b8d4e5754370606d665ad441002b3ae0d453f106b3acfd40,B2 45 0 (L 0x8ec721461e06c364d8b33e04d86073e06d140b2221ee6008c7937d821103aed070980319f026c600cf8136180) (L 0x3609acf618404010023a9c05617fc2b8d46101212b3af094241b6c69606d665ad412b2ad0e608403206c3c9602b3af0940)] [L (_x0 _ha 30 0x3),L (_x0 _ha 29 0x6000000007),L _hG,L 0x14d25f8471dc45d45589974e49c607647d3a982e51dfaf600899151b9c22ff63bac70b804dccfd450302d506181,L (_x0 _hG 0 0x1),B2 30 89 (L 0x476390a1c711d8ee5471895114efdc281b0d1860447b4ccf1c34774dcc4708477bcaa1c2c0167200cd5805e4770e0704d663ae01c0) (B4 1 (L 0x5f2f6b861cbfcff9187339fc01604acebc2181474dcd860e99f4e418217d760087090051065f2d6012663ba18147d59c46063b1c66180) (L 0xd826b3c61861371008ebafa6614621010011a9a48618752c0ecdc12b3af0861afbfa791813b9323d47090042b2eb116086a4e0311c029ba4030702fbfa79180) (B2 30 90 (L 0xbd50120600c07c61185bf1722461071b68141c7caeeb608acebc218517dfd3c871500534509e16007e263d61c417dfd3c870447d54511c0) (L 0x105c267a1c73199c71071d01b27eddc11db885587045ee3ad31c2b30b2c50164a614d1c21261f1a88808b0456f0d21361d6a79aa01c0)) (L 0x91c09c9c20731d90f94681cacb757581108c90110804d7b8d2c1c227bc7da068014bf3810820518821683da18e5c042ae6c2d080cacb75740202)),L 0,L 0x324bf688714cf6bdf19c0dfb902a6187686ea2dc919aafecc7117de109edc033daf7c67044bbe8501c326112b688c3183,L 0xd99390061446121f51c0fd14fc51ab2426818981b0d18610752a99c1c0118487d470610ece4183c00cada230d82,L 0x2f97b5c00207776fe060081e52ac639815675e1000804d5efaf8020210052cb800903cf6b0b8020194ab18e0080e0008349fe1c339804abc26bce601,L 0x476390a1c710361b2672606c3461841807c3147005b720915c1df00a5560f0032ce7993600acebc2181,L 0x1f0d814616f97b5c187776fe0662559d784181357bebe6084014b2e1c0f3dac2e60652ac63983800c758362581] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6020(z:Site74)(J:ℚ)(b:J<=0)(pay:∀ (d:Line53)(C E:ℤ),ule .z .skip 256 d C E->0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6020 z:=by
 have h:=pay ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1063k9⟩
 dsimp only[F6020,holds,coords,R6020,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h+(0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1401k0:Rules53 .p 64 ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩:=rC [B2 42 0 (L 0x1e432e504790f054022626f56325056575801ce0dc1608a90d0c1802000d742f140574f7a5005bdb59405690dd0605e42b0140) (B2 31 0 (L 0x3877cd5581fc12d6cb5ce58017bb861d70b4d413c180a0004344eb1801b48d62601cb48b94419dea6407225d3f9940) (L 0x42c1008400)),B2 42 0 (L 0x790cb9412d65c150085c13d585791031a44fcd75801dd2fc1600791001412a4343060080035d0bc501e440c0574f7a5005bdb594054ac9d06056b1b0140) (L 0x79090149ee104b4b2aa586791031848f1295804bf1929600700812a4343060080035d0bc501e440c0574f7a5005bdb594452c879061479090142),L 0x1e42b01441e432e507c95cc0243785f614790ad01574f7a5005bdb59439994d9b6006c2f15d822a4343060080035d0bc5005a3b0a581,L 0xe90d9e0620809d839811498351170047cb8415c594adaa5057311c6980186643660d96573db5c022b3c53170094adaa01c12ce777307008840392dc7c6076ce805181,L 0x49177206045338be9818781b8b60041e1e91dc5395992504f01a8f980fc9b3250d413500fdc01674526b7039599201811d0e3e10700584024ff814602d2d337180,L 0x5701245812361fc59718486992982108169d609176c09581154ac3e970121a64a01c11e6058287005c4085f32dc6009ab81c9803ec11fb604a3173a980,L 0x1e432e504c9d44058618486a5055d3de94016f6d650c98c6754020a93216018486a01812a43430600800b321f8500d742f1407910304a90cb140,L 0x366080194ccf3470ce2f7d91815f80eca0719326473d81a3b504c600ac3b4518178b0e9447007261381821326466288053cf87681c03c101969af5d8064e760860076daefa9c0] [L 0xdb449401c43d7875760595e4c7bdc27e7108360095f9e901c21713e7d606c565bf5802ea562b6050e130759c055d8a01870bedc43411c141101b53ff7981,L 0x4476ef861a72a4f01802a142050ed64c5141133849407189ca93d4120bdcdc6022724114111c53b18702e4728a18233b9b740707000142e46860048f129581,B2 44 0 (L 0x367cc5980810b8696051c14e14a994081b67cc59981850313dc708e5edcad6203c36cab180804c308051fbfe687008bf02811c14a14ede570080c4f024200) (L 0x3968a950cd7e5001857c2a6b5045771f5c1c820bdcdc60842534689c32f93e640707000142e46860227241141275debd601fb2724180),L 0x35f9400610f21971454fb924060885b26541ae9ef4500b7b6b1412d180dc601521a181804ba553c6013bd1414012dd54d07050006ba178501d6802d40] [B2 45 0 (L 0x9ee0b1983bce860061ced2a7f75ca7298502600788fe39821f3013e47005d15ebadc24ff3ef18704a84046a1f6c6009b23cf980244a5680706de14f3980) (L _hH),B2 45 0 (L 0x44172798350f5e0061c65a47fc5ca311cb4a60c5e7a9d31c07ec397f60857d856a1c1121007915a7181cead865013b95894033fafb0604d82c2b180) (L (_x0 _hH 11 0x19cdd5fab4dd496ac6c1c1d5adb35543b79b511283cb2d6c00075291400058fb6d000059a555)),B2 45 0 (L 0x5ac98a50c6bf2801878785ffb62216b710044e482503f64e49438c6933c6009d77af58263ccca8605800a17234517f64e4940) (L (_x0 (_x0 (_x0 _hH 251 0x1f45c1f) 176 0xd3c4ef) 12 0x8f4c42f0005cc42900005c7c27)),L 0x27fc77a6196dfa0140259efc060d6b2629418785ffb6185b7e907eab82a060048f12958210fa1c0605800a17234500417b9b98044e4825055b3545980,B2 45 0 (L 0x5ac98a50c6bf2801878785ffb630417b9b98044e482501be1e151802d24a8560a19d4d6181600285c8d140124696b60050b91a180) (L 0x236b92007109ee0b19813b4a9fdd71a36b9214363ce6a0600788fe3980ec9e6250513272151c07fa6083608a93f8f61c12a1011a87db180c554c2860043cd9419c0)] [zc38,zc39,L 0x25d3f99432cfa60061e54f751d881b48d6260ad5247a982cef15d503aee1f41821aa75fc870680010d13ac601cb48b9413453cf260041082ac1c1,L 0x34f5909433ef820061f3545095882632c5660282ff694110c4860e708405cc01587de507089c80b361c1e0005e2d491814eb07ca60062493d41c1,B2 30 25 (L 0x3c865c50c47f700187898bdf0619487f5018412cade860e85fe921825ec44a06050006ba178502ba7bd1402dedac50483fad0d80ee78c30605a47a00180) (L 0x6aa13f1813c865c50e5fb0c11aee61e6159f1df6187801d2c061cf4792142142f58b47050006ba178502ba7bd1402dedac505adc50d41323a6d460276b700180),B2 30 22 (B2 11 0 (L 0x3c865c50c47f7001877f2afd061a8a83a75822dedac504ddd42e183f05b8586110006ba178502ba7bd1412e2359b600630c2141c1ec8cf70602790846180) (L 0x12e9fcc60d67d300187214d1d6871fb233dd41e5a45c5063f05741831ec22b68708df93dc81c1141008689d61803691ac4605c1a913d80231a4cf0708ec8cf701c0)) (L 0x13fe3bd181b5931450c49e910150da28a6144dd4c8a1c71540aa3170627241145b6bab8508f23dfef1c1c00050b91a18020bdcdc604508e4658196c34bc60076467b81c0),B2 33 0 (L 0x13fe3bd181b5931450fa04150f5ca461b66a01118521fbfa50482f7371837963e046010fdfd0180e5e397060458349841c3c00050b91a18089c9045021e17fed822998fb3c70143b22561c0) (L 0x6aa13f1813c865c5146bf280186488d56c616d4ff901ae9ef451292caa540c2a4e6d604f59f619834001ae85e1402dedac500b4b2aa582ddda914605d04341303e2600a1da6d181),L 0x6aa13f1813c865c510d7e500187488d56c60877ba5b1822a682b506ba7bd1402dedac50b6f80c02adc6aa6018356aa98039f2bc50842b79fb1c14005ae85e1402d2caa960b776a45180,L 0x13ae42e0c804b2bcc7b1c427d90440081866bcc0942001be128e6c81443ff6311c180eb5a2470087a1dff1c2ee510a460384cbda01c04f9b63cd080d4fb053e02012f42013dd8d661c0148261d9d8057d321e11200,L 0x77a191d9c38e3e360071c91936416e0798e20159262e49c016b1f17e7061012e2a9c2250870db18004c0ad4c82012638040074846dca2011fa200d4bd2731c0d2c2b6867065b472559c1,B3 5 0 (L 0x1e432e50e3fb80147224c8536215d3de94016f6d650449d1a098218d6fd1600755dec18231aff6860480035d0bc5011c58a940194e784604f2885940) (L 0x1dabde1a1c319b4422c880072e7f3ea20692e7b447a8196d220a187c955f36ea800847ce6cc2015e7dc5a8709f6080d30ea15070045b2bb2e20140a7f9c70800559aec9e2005a100f48703c86f14a5c1) (L 0x22665d4a1c31ac43c748800a99fc88a206a68620a1a81a9a07d458118cfd5eb8801a1a95421c4ebb24f38a8008d774f1c201c774de860a46080f4b116d070050ce31be2015107143708004dc1edca600),L 0x19ade089811c5efb260dc0035dd8044cad9b6188a1846e5c851da826600561da29817d3ce2e60897fbfa75c01099cb57705132b66d80d4d62de60478403273b0460184db50181] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6029(z:Site74)(pay:∀ (d:Line53),ub6 .p 64 d->0<=T0 64 z d):F6029 z:=by
 have h:=pay ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩ ⟨by decide,by decide,by decide,cast76xa1401k0⟩
 dsimp only[F6029,holds,coords,R6029,qval,coord]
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
theorem LF6040(z:Site74)(pay:∀ (d:Line53),ub6 .f 256 d->0<=T0 256 z d):F6040 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ZCert76 ZCert76.ZTree
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
open ube.ubf
theorem boost77x152621(z:Site74)(pay:∀ (d:Line53),ub6 .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F152621 z:=by change (0:ℚ)<=0;exact le_rfl
theorem boost77x154135(z:Site74)(pay:∀ (d:Line53),ub6 .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F154135 z:=by change (0:ℚ)<=0;exact le_rfl
theorem boost77x154477(z:Site74)(pay:∀ (d:Line53),ub6 .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F154477 z:=by change (0:ℚ)<=0;exact le_rfl
theorem boost77x155462(z:Site74)(pay:∀ (d:Line53),ub6 .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F155462 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame
end
