import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psidx169a0n0sb
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x6fe2a6f968f373ca02bb2b1b724347710
def w1:_I:=0x12e8ebd08462277e31b3862262967e629
def w2:_I:=0x41bb0a313a68f38c6a4b8068d29324b7
def w3:_I:=0xbc5184c2913a49a015ecfa8eb9143b7e
def w4:_I:=0xa2936696e8283ef6c7b06b916362ac53
def w5:_I:=0x10cb6324bcce33231b7010633356ef0060
def w6:_I:=0xabf9b9ca1cba5d90751f6020c6098f60
def w7:_I:=0xdfc54df2d1e6e79405765636e4868ee20
def w8:_I:=-0x5745023b701bfd0a894905640ca70d185
def w9:_I:=0x9cd38b5263efbe67b445db17c32ba8950
def wa:_I:=0x55fcdce50e5d2ec83a8fb0106304c7b0
def wb:_I:=0x45ca261bdf368e35e94904a6e2bfe4b00
def wc:_I:=0x40864d60f63bc26ae943b25a2c8cbd300
def wd:_I:=0x7b504604385abd30069b814880a897880
def we:_I:=0x744939d47ff26d19bc42ba2268c095460
def wf:_I:=0x8080708535d60c2b1908e3a00a9ac89a0
def wg:_I:=0x8cd25b62dfdf29f730f1e0decfa9baa0
def wh:_I:=0x35be0a0f28fa3d3d2499ce0a3de2fcce0
def wi:_I:=0x577ebcc6846a1b7571ab7a15c55c3f520
def wj:_I:=0xc5311e93af3adaa53ee2813a77b96e25
def wk:_I:=0x13cda8671ef98251c050eaa092405a7ac0
def wl:_I:=0x107a19c028848955500eb17013ceceb100
def wm:_I:=0xd15e72539da3aaa1bbdb0df4a83fae100
def wn:_I:=0x4a9719fb9b4cf7dc01d21cbcf6d784f60
def wo:_I:=0x38bac3718d26767a951a926727c37b27b
def wp:_I:=0x234f48e47b3aedce041c6efac2b3cb27a
def wq:_I:=0xa90a47b14ee3712b53adcb1ce8ed02fb9
def wr:_I:=0x1eb9401653c9464827d53a7636895402b
def ws:_I:=0x1258f740eb11d75c9eebf5addc74673920
def wt:_I:=0x1e7ba33c4b878bce4571142b42a2804f9
def wu:_I:=0x46692db16fef94fb9878f06f67d4dd50
def wv:_I:=0x1cc1d475898dea8d6e81082ddc2060101
def ww:_I:=0x5263aa151f8980360997ad9e70f8da072
def wx:_I:=0xad12405d4a56fea45e566800effe29bb4
def wy:_I:=0x383b3d0c2070773949f60335906c5d360
def wz:_I:=0x47207ce205919b8bf75d2f0f9b7b2b645
def wA:_I:=0xb022df3c03de79df8f3f9ceb7790abbe0
def wB:_I:=0x1c2188e44020b71f39b232d60bc8982cf4
def wC:_I:=0xfd756b222ddccffd87efbdd7b06b5e5c0
def wD:_I:=0x3ca9024de0950f6992f537091f7a41cfe0
def wE:_I:=0x311d30a268011814ca3ef65df4141a8840
def wF:_I:=0x2e0b8c3ea31ecb88f090222ecb1441c6f4
def wG:_I:=0x1585e718bcac30cd1ecfec98e0b8091d20
def wH:_I:=0x283ea4521c3a201d40dcdbc8f58aa7d40
def wI:_I:=-0xa2936696e8283ef6c7b06b916362ac53
def wJ:_I:=0x1b123c0466f8a9235c151642b8cc63cf20
def wK:_I:=0x30f3290d1dea82a86131e2dc01fd6f4170
def wL:_I:=0x3262296e366a9969525031299a04cd0120
def wM:_I:=0x1bf8a9be5a3cdcf280aecac6dc90d1dc40
def wN:_I:=-0xb022df3c03de79df8f3f9ceb7790abbe0
def wO:_I:=0x1d9000e5625ec3ff6bcc624f5e52c99200
def wP:_I:=0x203ed2d5e562f18b15f5e2062521cae20
def wQ:_I:=0x2145d9f045234b14f1bffa80790d64a280
def wR:_I:=0x1c06d01d6973d3dacfa2f838a1c642b9a0
def wS:_I:=0x1729890811892625929a8781361e8a47a0
def wT:_I:=0xe54cf7b8264dd215f17f2ad65d62148
def wU:_I:=0x23d406b4c5fc28d36dbbdeb17e9753340
def wV:_I:=0x72a67bdc1326e90af8bf956b2eb10a4
def wW:_I:=0x11ea035a62fe1469b6ddef58bf4ba99a0
def wX:_I:=0x845e72b39eaf14735be8aaf0b21d74b1f
def wY:_I:=0x758fb60129a365f5c01072b667608902a0
def wZ:_I:=0x4e69c5a931f7df33da22ed8be195d44a8
def w00:_I:=0x5b72e9b4e296a36ad0533c81c7e780eeb
def w01:_I:=0x97267c4aa33fcc3bf6f0937cce0e670360
def w02:_I:=0x1252b2d87e30f56d67beb8868dcf8c5b8
def w03:_I:=0xaa304a54a773636fbf4fb735774a71771
def w04:_I:=0x24f935bbb0db08fefbca783af672c4a6f
def w05:_I:=0x69eddaad71b0c96a0c554cf0481b6176e
def w06:_I:=0x1dedd80c28d4e074edd443dc8a5988820
def w07:_I:=0x7e1f6a25614f917c6f04a769095ffc0
def w08:_I:=0x193e37156a961690012ad4701885892a39
def w09:_I:=0x5786b86a1e61d363fd52be68a6f8836c
def w0a:_I:=0x4b3d41486c9188ef333dba0e56a42eba0
def w0b:_I:=0x2901b3beb16bf0b5a75d698a453e89480
def w0c:_I:=0xd7ff2d4bba4027a08ab45db5cff707ec0
def w0d:_I:=0x16f86f658e2e590a8867c7bb98cf82220
def w0e:_I:=0x5745023b701bfd0a894905640ca70d185
def w0f:_I:=0x8d030c4a99163a47ade2d36e4a8a09e65
def w0g:_I:=0x3588d399836c4559b1d00a02c3cf9b5218
def w0h:_I:=0x14fa7f4ec3ada5b5e0831815256c9d6530
def w0i:_I:=0x23ac2abdc27b113e055c05130bec1a110
def w0j:_I:=0x509d0f16bd775bdbb6e6b50f5cd47b350
def w0k:_I:=0x12cb120be4a0e472ee75703d9c314cfffb0
def w0l:_I:=0x1b4ec23b58fec293738aa2116bb192f1f1
def w0m:_I:=0x32d1f9c063c7ca232592787c68f473a8e3
def w0n:_I:=0xb0a6ab644cfa0e895daae919b5eb72abd
def w0o:_I:=0x1fa1b14cae64ca5de3aece15f91665fe2a
def w0p:_I:=0x2d229a72bb6a296e59bd2c0a99f9a251020
def w0q:_I:=0x213d2aeae93811a109775e2321b919ae40
def w0r:_I:=0x583d72ab8cfa8cf5ce6f593d1f56440a0
def w0s:_I:=0x5ae827aaa545ce14223813064cd6aa0bd0
def w0t:_I:=0x61b90f2d4bafc79cd3f92d7849a841e8
def w0u:_I:=0x658bc540689182038d6d802e80b926c80
def w0v:_I:=0x952e33f73699efb803a43979edaf09ec0
def w0w:_I:=0x449c8cf40bb8e34d5ede8fda656319c130
def w0x:_I:=0x178a30985227493402bd9f51d722876fc
def w0y:_I:=-0x861be0b11c86ff3592bcdd673b1041294
def w0z:_I:=0x1a8569a90418c9f964e42461d9fcba1480
def w0A:_I:=0x3e6ee5fc19cd3715b7b6f99d6cf1e80fe
def w0B:_I:=0x54d3031eae66e2271112fb99c7c92c640
def w0C:_I:=0x29f4fe9d875b4b6bc106302a4ad93aca60
def w0D:_I:=0x1d67aa1f72bcf3b371cd191474982f9bf0
def w0E:_I:=0xbb4cb1f44d67a5412724ecd846d5b82fa
def w0F:_I:=0x160ae8d26b5944def72ca88baa29cfae00
def w0G:_I:=0xe71791a7969a6dba1d62292c0a1cd8a90
def w0H:_I:=0xe0a7b3e3c5565618f4b92d5337dd9cb80
def w0I:_I:=0x2afe6e72872e97641d47d808318263d8
def w0J:_I:=0x2231bf03ebb33c587d0540190ab2f898c0
def w0K:_I:=0x3178f23e84b0cc0511f3f7548bbac39e0
def w0L:_I:=0x49d753c5b3a9f12af4a789f3f4edd3ea0
def w0M:_I:=0xf7484a7ce037a529230cf6cae1400cf20
def w0N:_I:=0xb9f843e8402180972f909bc516305e9e0
def w0O:_I:=0x1a2341e310a7f51148b64f2ea08746c38
def w0P:_I:=0x15e1ae1a879874d8ff54af9a29be20db
def w0Q:_I:=0x15259bdab332f70ce13b2960d3cc6d9980
def w0R:_I:=0x92c7ba07588ebae4f75fad6ee3a339c90
def w0S:_I:=0xe0d0879e427668e1bc20618bb5ce7760
def w0T:_I:=0x1c3ac1da6bba250ec60d9e07737d92c500
def w0U:_I:=0x363122324d62bfa797e5793076763971
def w0V:_I:=0x7ae500594f2519209f54e9d8da25500ac
def w0W:_I:=0x2c08b7cf00f79e77e3cfe73adde42aef8
def w0X:_I:=0x5f00b5dc8fb96d88d638622a10dde288c
def w0Y:_I:=0x6f6f7868de53aa6bf0cb42444582abb68
def w0Z:_I:=0x39533dee099374857c5fcab597588520
def w10:_I:=0xfd350694d55a787776db956c05d6b7680
def w11:_I:=0x58b002b0271c4bfe436526ee1af85cb600
def w12:_I:=0x5136b40d34e9fb6a143f42c82a652b6d60
def w13:_I:=0x21f4853dc2a841dbe227e2e4430f5ddcc0
def w14:_I:=0x800795fc4b3098fdede4d4607c9dceda0
def w15:_I:=0xcaa736bfc2e649eed960a7d2058291600
def w16:_I:=0x16f6520b3f0d9ba0c8d258439c43a4df80
def w17:_I:=0x8417c35a9ca0b328823f576620c02c037
def w18:_I:=0xf5d3f996b8fc0168861dcfbf01a46b015
def w19:_I:=0x3567f847ff7545e2165d58552b178dd4b
def w1a:_I:=0x99023bde15ff5bd211d08b93f66070566
def w1b:_I:=0xda5408dd967898c864b0d5099b6a2304e0
def w1c:_I:=0xae9c676a2c037bde5a9a2752cf4c43b800
def w1d:_I:=0x3e338fd36d47bd11680f3e210b9356ec1c0
def w1e:_I:=0xfce20065e67cef7bf99920ff308c521a0
def w1f:_I:=0x559ec5603a1baada2787f9d4981082d3070
def w1g:_I:=-0x10a25b60c7a1ad5fbd027629cc8127d7497
def w1h:_I:=0x12bcb2b5b524fd71ba37a33c2bf551f9c0
def w1i:_I:=0x65e25e354baf302772a771e02c79b4740
def w1j:_I:=0xa13a1e2d7aeeb7b76dcd6a1eb9a8f66a0
def w1k:_I:=0x1bd417fb9fc0332df400ae18e7823de4
def w1l:_I:=0x3a28c4e96e9cfb9a468f01f77b8289cc
def w1m:_I:=0x58872809b0aa7d36959aa7a95f45ca2b0
def w1n:_I:=0x1a3edfcb08b5f94efaa97d93b3d1fae60
def w1o:_I:=0x32ce100f288c93ad1e67219d6f0ed5d9f
def w1p:_I:=0x22f6d42df0cc142f20da7d7893b5065350
def w1q:_I:=0x5e8c9b1295eac576f8819eabecf077ecd
def w1r:_I:=0x148a732f6240cc1be1379820c1cdfb793
def w1s:_I:=0x3ad9797ccd62370206da0e4c99d652976
def w1t:_I:=0x53f8efb7b006ffaf893051f000b2ab01e0
def w1u:_I:=-0x43de0722a73de763f0f86399f14bedd85d
def w1v:_I:=0xf2cd9618843eabda6e4683af77be5b028
def w1w:_I:=0x948ec41b289591626224d300230225600
def w1x:_I:=0x8945ec832c0486ff23e4bb8cb9873a0020
def w1y:_I:=0x82b0496f5347c9566b8f8be922a461d18
def w1z:_I:=0x39ded614b771941706a1e1cea0beffa020
def w1A:_I:=0x6fa6f7138f1234be30507cdf93028b6ff0
def w1B:_I:=0x29f2b7bc17f84d27ce9e0db2ca692e4760
def w1C:_I:=0x14a17884ac3e5156d252d3dd4c510ed320
def w1D:_I:=0x178299aec17f3e0737d46e3ff2237101d4
def w1E:_I:=0x7b49f230061518b89d8162dc306014ec
def w1F:_I:=0x1d5e3bea95228401bff06988b2a8b00880
def w1G:_I:=0xbf867b1cec83f608ef807430bf64c4000
def w1H:_I:=0x464845860497ddc765b8094e4bc944ac0
def w1I:_I:=0x199ef56f9cf25240f3943ead2684ae9030
def w1J:_I:=0x11dd3739ce5b265eeafdbe36db985f4be0
def w1K:_I:=0x8a8326f35bda39a79e6662afe645ac8a0
def w1L:_I:=-0xafd06bf7988fc92046aa7a42f7bbca29b
def w1M:_I:=0x306574e58a5d7b0bf36d73285dc81a2224
def w1N:_I:=0x6b66a11ea536feee6d99ff02212471b34
def w1O:_I:=0x323b819c1f073d3a7e40967501b3a2a628
def w1P:_I:=0x6f3d4ef59621d52d39d1c478255a232ee
def w1Q:_I:=0x6d1d283da4129ae2375d120fc17e02eaf8
def w1R:_I:=0x152123be088d3f462216e6788cc351831
def w1S:_I:=0x20e8b75551abac110f73524304b022d150
def w1T:_I:=0x450128c7f54d3566534047ed41d2f5cf48
def w1U:_I:=0x5923fdaec3621b2058a1421aa2efd5c974
def w1V:_I:=0x14de9e1888ce0731c66a3204f88b62fbc0
def w1W:_I:=0xa6f4f0c44670398e33519027c45b17de0
def w1X:_I:=0x38d05d2e8b76ae05d224c60f202b77040
def w1Y:_I:=0xcb82830f0ce5f147075eec16e227b0500
def w1Z:_I:=0x6339debde2aa1f195aae43dc04100d360
def w20:_I:=0x771614c9031512432788cf3c9066b7da0
def w21:_I:=0x7336dcf9a219e7924cda4211e2370690
def w22:_I:=0x8b944c37be6d1c6bd292094dc57fc9600
def w23:_I:=-0xaf4f707927a265cc3f8dd1a04dfb4d4a
def w24:_I:=-0x21f4853dc2a841dbe227e2e4430f5ddcc0
def w25:_I:=0x151e17330f009da52c15ae64df03fd820
def w26:_I:=0xf28384cf7947f7afd4d5689c5de8ed8e0
def w27:_I:=0xe67c8986aca44846e7f0bc598743ab920
def w28:_I:=0x59e1c8b1f5f8953b63155ff8a1d0c2480
def w29:_I:=0x97fd690fd22cb77323087ddd8421ed080
def w2a:_I:=0x28282329a0d2e3cd77d2c72203505eb020
def w2b:_I:=0x10244b68f35e7374caf4be169c5f9d61e0
def w2c:_I:=0x1118df81f5d99e2c3e82a00c85597c4c60
def w2d:_I:=0x5dd72894933fd748a4fb83716ea289320
def w2e:_I:=0xaa0743e3a8ecaa56e0dc882ca6a392140
def w2f:_I:=0x45923bf50f607ff2e201b33e42c59aba0
def w2g:_I:=0x3edae7b35dfa5f0768689f5510340abe0
def w2h:_I:=0x62aeee6823f687dad6247e068ecb5df20
def w2i:_I:=0x1284fc14d514ea7bfd030eab6350c43200
def w2j:_I:=0x57a41b4675dfabf2013f7c3574bc7d770
def w2k:_I:=0x14c23c802174ad0933decc967b3a396540
def w2l:_I:=0xe49d13c6629d9826369f50cc04af63a20
def w2m:_I:=0x108711a7b2899c0f9a45b2f7d8346b6d60
def w2n:_I:=0x1e0208b0ab0ca166a175cbd3b307dbfdc20
def w2o:_I:=0xdaa843c5b5c669554979125a9b218a0
def w2p:_I:=0x44fed138c8009f7153ab1665c2e68e780
def w2q:_I:=-0xaf70a5851d81108665fba792b54e4bd05
def w2r:_I:=0xd83e00e9000433b655bdb7f8d66baf880
def w2s:_I:=0x1d146274b74e7dcd234780fbbdc144e6
def w2t:_I:=-0x46e811d04b16bd988f8b54614a47baa3c1
def w2u:_I:=0xfcf56ccaccde61dbf293c4a5d0123b08
def w2v:_I:=0x183685902b780d907a53b900f687d7290
def w2w:_I:=0x63c7643153376d01c5914e9af6ff5bdc8
def w2x:_I:=0x7bfde9c17eaf7a923fe5079bed8733058
def w2y:_I:=0x4812d0e73e7d1531408f5903ef43a8be
def w2z:_I:=0xaed224e5b3fc64eba444735ae2891fa090
def w2A:_I:=0x128d65526a80221ea2ab1ebb45017e98
def w2B:_I:=0x436f7792a3dd0ca997e491551e034918
def w2C:_I:=0x84dd26482ca1197fe33e433097afe4d630
def w2D:_I:=0x16ad437c2a398a604e828a31dc0782257d0
def w2E:_I:=0x37701a247a92ebf8ed856d785a9da9818
def w2F:_I:=0x187ec6e3703a777c41c2c7c4360ec5d448
def w2G:_I:=0x91c1bd790eb8b102a17ebddbdbac97de60
def w2H:_I:=0x4cd8528bf810fa3af5ec771872adf2aa90
def w2I:_I:=0x246e16f62fe43f268227780700c8300
def w2J:_I:=0x4cda996d6773f87ee854998ff31dff2d90
def w2K:_I:=0xaf4f707927a265cc3f8dd1a04dfb4d4a
def w2L:_I:=0x901577c4bba7d8c6fa515ba73e22c2140
def w2M:_I:=0x13c1f877400cbb28fec7c64694e9335690
def w2N:_I:=0x54785ccc3c027694b056b9937c0ff608
def w2O:_I:=0x9dc7024c8901f93cd7638364112583fe0
def w2P:_I:=0xf93ac06354055862b74fcebf00a60a3e0
def w2Q:_I:=0x2e5bc1157efd85bf0d7dab5fc3915f8380
def w2R:_I:=0x2f79f13be800f69666492c044118426380
def w2S:_I:=0x37062f658ab90b7f7353235de78542365
def w2T:_I:=0x7fdece36d42c9366c5ac274c810cbb667
def w2U:_I:=0x9daaaf720ca415523eecb6fca1b988600
def w2V:_I:=0x58a422757f745e6a1d9422d5b2346c6c0
def w2W:_I:=0x30ba5e981326c56783f0c9ed27216571a0
def w2X:_I:=0xb6c1fd1be9fbe2be39c94470b4b34fc20
def w2Y:_I:=-0x8d030c4a99163a47ade2d36e4a8a09e65
def w2Z:_I:=-0x36940a6821bf68ec535b52889120dff7e0
def w30:_I:=0x268b2920057ac0c58cceeca2d845e7cc0
def w31:_I:=0x54c51ce432dffc6a79cc94a5a862afbc0
def w32:_I:=0x478cbf7eb6a7327af5dc8b1fd68c2499a8
def w33:_I:=0x16d8b669d163d44020b149ce8fee22f0a94
def w34:_I:=0x46285d7db70406119df03aaac305df63cd
def w35:_I:=0xb367d4561e4a7d77e2424313137d3a000
def w36:_I:=0x67117680fbb6833076129efd04d2a4fc0
def w37:_I:=0xb8bd1ab7893f754c8b640ab2b662747a0
def w38:_I:=0x171cf9e216b29dd2767ed401680e63f80
def w39:_I:=0x3da823021c2d5e98034dc0a440544bc40
def w3a:_I:=0xb1f15cd69c1fcbb1bf907ac6a914e10a0
def w3b:_I:=0xdc22ba44e288738212f66a701060826c0
def w3c:_I:=0x60209881426a3b726180185d121454ac0
def w3d:_I:=0x68edbe3770682e11d48f366aff0ef0560
def w3e:_I:=0x573d449b1550407ab8aab9c8fff007100
def w3f:_I:=0x60d27440aa2db6520c5ae9278fb7eae40
def w3g:_I:=-0x35be0a0f28fa3d3d2499ce0a3de2fcce0
def w3h:_I:=-0xb3337e1abd65f51ac028d1d5ff232dc0c
def w3i:_I:=0x3ed5dad5a7820f145d8c5ccfd7602e3480
def w3j:_I:=0x15d1408edc06ff42a25241590329c34614
def w3k:_I:=0x10f5586efd535a93c0c9bb25049c15c4e0
def w3l:_I:=0x14f45b1bac7517e05eed8298213a8a2e72
def w3m:_I:=0x191fcbfe7c9576f9b21c61187b4dac8cf
def w3n:_I:=0x37e58b0802ebdbdc19b3e6ece6ab83e84
def w3o:_I:=0x325bfd362b2f2564ef3f365ba875dbcc
def w3p:_I:=0x4ba3af4211889df8c6ce18898a59f98a4
def w3q:_I:=0x58c31020a02055a24ed9a7214ff51643c
def w3r:_I:=0x2650398624714d02bdb419e1ad7cb9c58
def w3s:_I:=0x970a96c2261f16523e1dd451945270588
def w3t:_I:=0x1a45d603e4fe6c17258aca3301593b9e0
def w3u:_I:=0x5b9d43eae6a2ae4ae4e91f85665f871d0
def w3v:_I:=0x2640775d113d5653c3b8e8272b3381920
def w3w:_I:=0x7ceff6e6fd5754a21686b8d8284855138
def w3x:_I:=0xaaf66fd1f8f4cf6fd9ad86f6bd1c9e2ac
def w3y:_I:=0x82b754d73dca7998d241fd55f460c9d7
def w3z:_I:=0x56457d609ca9bfa84b831889946120303
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r1o,r24],[1,1]⟩,⟨[r24,r1o],[1,1]⟩]
theorem Q7:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[rAO,rAP,r5y],[1,1,1]⟩]
theorem Qd:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rgg,rvI],[-1,1]⟩,⟨[rgg,rvJ],[-1,1]⟩,⟨[rat,rvK],[1,1]⟩,⟨[rgg,rjr],[-1,1]⟩,⟨[rat,rjr],[1,1]⟩,⟨[r0s,r6z],[1,-1]⟩,⟨[r0s,ren],[1,1]⟩,⟨[ran,r0s],[-1,1]⟩,⟨[ran,r6z],[1,-1]⟩,⟨[ran,ren],[1,1]⟩,⟨[r0s,rcx],[1,1]⟩,⟨[r9V,rcx],[1,1]⟩,⟨[r0s,rbg],[1,1]⟩,⟨[r9V,rbg],[1,1]⟩,⟨[r6z,rbg],[1,1]⟩,⟨[r0s,r7x],[1,1]⟩,⟨[r9V,r7x],[1,1]⟩,⟨[r6z,r7x],[1,1]⟩,⟨[rvL,r9p],[1,-1]⟩,⟨[r9p,rvM],[1,1]⟩,⟨[r6h,r5y,rco,rqM],[2,1,3,1]⟩]
theorem Q3:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r44,rqN,r7,rqO,ro2,rjs],[-1,1,2,1,4,-2]⟩]
theorem Qg:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r2,rqP,rqQ,rqR,rqS],[4,4,4,4,1]⟩,⟨[ro3,r7,ro4,ro5,ro6],[4,4,4,4,1]⟩,⟨[r6j,rqT,rg,rb5,rvN],[4,4,4,4,1]⟩,⟨[r6j,r1r,rvO,rc9,rAQ],[4,4,4,4,1]⟩,⟨[rgh,rqU,rch,rqV,r3B,rqW,rco],[12,10,2,1,-6,-6,10]⟩,⟨[r44,r0w,r54,rhG,r9q,rjt,rhH],[-6,-6,10,2,12,10,1]⟩,⟨[rba,r7,r5q,r54,rbb,r3B],[1,1,-3,2,1,1]⟩,⟨[r92,rj2,ro7,rqX,r3B],[-5,1,1,1,1]⟩,⟨[r92,rqY,rqZ,rl4,r47],[-5,1,1,1,1]⟩,⟨[r75,rkg,r1r,rr0,rr1,rr2,r7],[5,3,3,6,-4,1,3]⟩,⟨[rnc,rnd,r47,rco,rg,r5q],[1,1,-3,2,1,1]⟩,⟨[rfm,ro7,r95,rAR,r3B],[1,1,-5,1,1]⟩]
theorem Q8:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r2,rju,r3B,rdK,rr,rjv,ra4,rjw],[2,2,-62,17,22,1,62,-4]⟩]
theorem Qf:WidePrice73.allOkay73 7 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2m,rr3,rr4,r3,r5y,r7,r2,rr5,rdL],[8,-1,20,4,24,8,32,4,8]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL],[14,5,6,1,2,2,1,-1,2]⟩,⟨[r2m,r9g,r2,r3,rjx,r7,r27,rfn,rjy],[2,-6,14,6,10,2,6,12,1]⟩,⟨[r44,rjs,rr6,r9v,r9f,rr7,rr8,rr9],[36,24,12,28,4,4,36,9]⟩]
theorem Qa:WidePrice73.allOkay73 8 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[rfm,rjz,ra,rjA,rg,rjB,r2O,rdf,rjC,rjD],[6,-6,14,16,6,2,2,12,6,1]⟩,⟨[r2m,r7,r2,rap,r8Q,ro8,r7q,rbU,r27,ro9],[2,2,14,6,-6,10,10,12,6,1]⟩,⟨[rlC,r7,rjE,r4w,rg,rdf,rlD,rdY,r3,rlE],[10,6,-6,10,2,12,2,6,14,1]⟩,⟨[r44,r8,r7,rbp,r3,r9q,rra,rkh,rjF,rrb],[-6,14,6,2,2,12,6,6,16,1]⟩]
theorem Qb:WidePrice73.allOkay73 9 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r2T,r0F,r7,r6,r2,r1,rc,r5,ry,ro,rh,rF,r0],[1,w0y,w1V,wm,wl,w4,w7,w6,w0,w1,w2,w3,w5]⟩,⟨[r2T,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,rN],[1,w0y,w1W,wm,w1X,w4,wl,w6,w5,w1Y,w1,w2,w3,w9]⟩,⟨[r2T,r0F,r7,r6,r2,r1,rc,r5,ry,ro,rh,r0W,r0],[1,w0y,w1V,wm,wl,w4,w7,w6,w0,w1,w2,w3,w5]⟩,⟨[r2T,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r0W],[1,w0y,w1W,wm,w1X,w4,wl,w6,w5,w1Y,w9,w1,w2,w3]⟩,⟨[r2T,r1e,ru,rk,rc,r1,ri,re,r0d,rb,rs,rlF,r57,r0,r9G],[1,w0Z,w0z,w0z,wg,w4,0x8165f6bddd3f3a37f854f04d21881060,0x5256599bd6d838d66819d6c944fcf0860,0xf113118d1f45a615bd1aa31e69fb3a600,0xc5df83de7750a2923d4adb2bd5480f210,w1,w2,w3,0x46d6ae6d55928f9f79b62b076026e0e50,0x455afee10d1de8a0d26b160b4d5b637e5]⟩,⟨[r2T,rr,r4,r0n,r2,r1,rk,r0b,r5,r9,rs,r1V,r23,r0,r6X],[1,w1Z,w20,w7,wO,w4,wJ,wm,w6,w21,w1,w2,w3,w5,w0A]⟩,⟨[r2T,rU,rcy,rr,r1,ra,rb,r2,r5,rd,rs,r1V,r23,rj,r0,rfo],[1,w7,ws,w10,w4,wb,w0,wl,w6,wb,w1,w2,w3,w22,w9,w23]⟩,⟨[r2T,r0J,rk,r2,r1,r0n,r5,ri,r4,rs,r1V,r23,r0w,r0,r6X],[1,wm,wJ,wO,w4,w7,w6,w7,w0,w1,w2,w3,w24,w5,w0A]⟩,⟨[r2T,rr,r4,r0n,r2,r1,rk,r0b,r5,r9,rs,r1V,r23,r6X,r0],[1,w1Z,w20,w7,wO,w4,wJ,wm,w6,w21,w1,w2,w3,w0A,w5]⟩,⟨[r2T,rU,rcy,rr,r1,ra,rb,r2,r5,rd,rs,r1V,r23,rj,rfo,r0],[1,w7,ws,w10,w4,wb,w0,wl,w6,wb,w1,w2,w3,w22,w23,w9]⟩,⟨[r2T,r0J,rk,r2,r1,r0n,r5,ri,r4,rs,r1V,r23,r0w,r6X,r0],[1,wm,wJ,wO,w4,w7,w6,w7,w0,w1,w2,w3,w24,w0A,w5]⟩,⟨[r2T,r0J,r0n,r2,r1,rk,r0b,r5,rb,rs,r1V,r0W,ri,r0,r6X],[3,w0B,w0C,w11,wt,w12,w13,wP,w0h,wo,wj,wp,w14,w0D,w0E]⟩,⟨[r2T,r4,r2z,rr,r1,r0n,r2,r5,r9,raR,rs,r1V,rgs,rj,r0],[1,w7,wm,wQ,w4,w25,w26,w6,w0,w15,w1,w2,w3,w27,w5]⟩,⟨[r2T,rb,rg,r2z,rr,r1,rN,r2,r5,r0n,raR,rs,r1V,rgs,rj],[1,w5,w28,wm,wQ,w4,w9,w26,w6,w25,w15,w1,w2,w3,w27]⟩,⟨[r2T,r9,rk,r2,r1,r0J,r5,r4,r0w,r0n,rs,r1V,rgs,r0,r9r],[1,w0,wJ,wO,w4,wm,w6,w7,-0x13f8305e9589d362a1d07d80d4c6f4eea0,w7,w1,w2,w3,w5,0x32a9cdaff0b9927bb65829f48160a4580]⟩,⟨[r2T,rk,r0n,r1,r2,r0b,r5,ri,rb,rs,r1V,rgs,r0J,r0,rvP],[3,w12,w0C,wt,w11,w13,wP,w14,w0h,wo,wj,wp,w0B,w0D,w29]⟩,⟨[r2T,rk,r0n,r1,r2,r0b,r5,ri,rb,rs,r1V,rQ,r0J,r9r,r0],[3,w12,w0C,wt,w11,w13,wP,w14,w0h,wo,wj,wp,w0B,w0E,w0D]⟩]
theorem Q6:WidePrice73.allOkay73 15 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r2T,r7,rd,r0A,re,r1,ra,r8L,r5,r4,r9,rs,rC,rJ,r5o,r0,rt],[1,0x4dfde71aefa6f7a98b8f21789d1eda76840,w2a,0xbe6611d8c410d3c6a92d5057315b28b700,0x46083bef8bc473677cb66f5823db9914a40,w4,w2a,0xd9784ddd2b097cea05426699ea278c8620,w6,w7,w0,w1,w2,w3,wJ,w5,-0x5a86e96e0cbc5b9753dc56108766bc6c5d]⟩,⟨[r2T,rag,rc,r7,r6,r1,ru,r68,r4,rg,rs,rC,rJ,r26,r0,rt],[1,wa,0xdca493c417032d060f4546ffcce8fd5d0,0xacafc35b11f1bb64f8d5b630cf0d39520,0xb9a0277ac40a46911fbf3626a0ebc12e0,w4,0x114a04b3ec016538c95b4f8cd37e03efc0,0x22c91dfa87b03ff97100d99f2162cd5d0,w0,0xd983d9955c1f7278191437c8b54b6bd80,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r7J,r6,re,r1,ru,r3,r8,r4,r9,rs,rC,rJ,r0A,r0,rt],[1,wa,w2b,wd,w4,w2c,w2d,wg,w7,w0,w1,w2,w3,wh,w5,w8]⟩,⟨[r2T,r0A,re,r7,r1,rc,r6,r74,r4,r8,rs,rC,rJ,r3,r0,rt],[1,wh,wd,wR,w4,w0,wk,wa,w0,wu,w1,w2,w3,w9,w5,w8]⟩,⟨[r2T,rgt,re,r7,rc,r6,r1,r3,r68,r4,r9,rs,rC,rJ,r0,rt],[1,wa,wd,0x1937c1d7d9c40f30f48a4d38dcb7bca760,w0i,wS,w4,0xf1d72d443866139324b41f2e167d719f0,w0j,0xbc1923350f6bd656001a5123d89a74d10,0x4c367c3ba678628bfd5f260866572d600,w1,w2,w3,w5,w8]⟩,⟨[r2T,r7k,r7,rc,r0A,r1,r3,r6,r4,rg,rs,rC,rJ,re,r0,rt],[1,wT,0x1c93a278cc53b304c6d3ea198095ec7440,we,wU,w4,0xb3242187ddeccc2124ab597778f4a0040,wk,w0,wg,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r7l,r7,rc,r0A,r1,r3,r6,r4,rg,rs,rC,rJ,re,r0,rt],[1,wV,0x210e234f6513381f348b65efb068d6dac0,we,wW,w4,0xd6f8283ca3e8f4f492673828f78bf3380,w0F,w0,wg,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r3K,r8,r4,r1,rc,r6,rg,r5o,r7,rs,rC,rJ,r26,r0,rt],[43,w0G,0x2dbbb9e8f9b1f166c65dd2e8fe220b32230,w0k,w0l,0x2bbe58a0f889e762aeae7924e1cc3833770,0x17edcce64eacd292b486e25ba7f1bd75640,0x31e68d2a27d205df807211ce8b35d666f80,0x9165ec4794887501b06584eab4c6587e0,0x2dec9158d49e9a227cb6c5c7ce27ecdcfe0,w0m,w0n,w0o,0x1a835d255c119066cdc11b4e3e7a9b0b500,w0p,-0xfcb63388afdc46ac8700ef1a3899be4117]⟩,⟨[r2T,r7J,ru,r0A,r8,r9,r1,re,r6,r4,rs,rC,rJ,r3,r0,rt],[1,wa,w2c,wh,wg,w0,w4,wd,w2b,w7,w1,w2,w3,w2d,w5,w8]⟩,⟨[r2T,r0A,r74,re,r3,r1,r6,r7,r4,r9,rs,rC,rJ,r8,r0,rt],[1,wh,wa,wd,0x2cf0e458fafc4a9db18aaffc50e861240,w4,wk,w0H,w7,w0,w1,w2,w3,we,w5,w8]⟩,⟨[r2T,rgt,r3,r3K,r8,r1,r6,r7,r4,r9,rs,rC,rJ,re,r0,rt],[1,w0I,0x1f8161d530bdbb4e68643c79c16fa1f08,w0I,w2e,w4,wk,0xaae9a9d49c5c18dbd01f5f48f9fa9fea0,w7,w0,w1,w2,w3,w2f,w5,w8]⟩,⟨[r2T,r7k,r3,r7,r8,r1,r6,r0A,r4,r9,rs,rC,rJ,re,r0,rt],[1,wT,w2g,w0H,we,w4,wk,wU,w7,w0,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r7l,r3,r0A,r8,r1,r6,r7,r4,r9,rs,rC,rJ,re,r0,rt],[1,wV,w2h,wW,we,w4,w0F,w2i,w7,w0,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r3K,r7I,rk,r5o,r1,re,r68,r4,r9,rs,rC,rJ,r6,r0,rt],[79,0x1a89082aaf6ec16fca1257550e8e799f50,0x98619c3f0b56449d941a1f6cf3ef1d5b000,0x6f6798061ae34e51bbfa1e7a5f714a88eb0,0x7189ea2923ac8337a07dc4e7b47d0930a0,0x322b7ca891a46b6e279f7131ddab732d9d,0x27234dccc984d418caa8f6b3f3e9bef78d0,0x36dca5c8ca50b10fb99fcbfdf9f5e4f1aa0,0x450de30deec64176adaf849af0858617be0,0x2286f186f76320bb56d7c24d7842c30bdf0,0x5d5e0c558da4a2ff15666649c6c71006a7,0x1448b8253106632854cd4ca058fb685479,0x3a1d27f80ad0fcb866c421520b1d3e5be2,0x6deff1fb87b1026718067d6012b8bb0f00,0x52ec3985643a1c7d577950e9cd7d3c11da0,-0x291f88f57c0e337d346d4146d6772e3094b]⟩,⟨[r2T,rah,re,rk,r7,r1,r6,r68,r4,r9,rs,rC,rJ,r8,r0,rt],[1,wa,w2j,w0i,w2k,w4,wS,w0j,w7,w0,w1,w2,w3,w0i,w5,w8]⟩,⟨[r2T,r5d,r6y,r7,r26,r1,r4,rc,r5o,rg,rs,rC,rJ,r8,r0,rt],[7,0x24b8f9665480ec1be79d522c28bf3ac78,0xe5a73de1c7d85bb2018adb0292dc958,0x6d4875787c970adeeea015ce68c8f8eb90,0xb49c7a04bc31a526aa16dfde92370f5690,wz,wK,0xaba83e0bdd63f37214b0ee71bdaf268bf8,0x38fed81976fde9e2b3cb1c71b20e06c60,0xf56a29fd7ef2e19366fe172b77636e9510,wX,wv,ww,0xe831d33a09dfdae78cdeb19a7b19e4dc28,wY,-0x2d4e0bfd2febfbf0f28955e9fbcad69363]⟩,⟨[r2T,r8,r7J,r3,r0A,r1,r4,r7,r9,r6,rs,rC,rJ,re,r0,rt],[1,wg,wa,w16,wh,w4,w7,w0J,w0,w0q,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r5d,r26,r5o,rhI,r7,r1,rc,r4,rg,rs,rC,rJ,r8,r0,rt],[1,0x4f0ae6e4f00fee12d8733afd3651b8d8,0x190421ccda816721c59561fa94676cb3f0,0x7fa12eb410a0d95f8df62ccbcf18cce0,0x6f1f6001e4d40b5621c75132cb30ed8,0xf28390e28320b07c7db19ecfe5408aef0,w4,0x1837097f36aaab0e5ccd8a36bbb0b6a8b8,w0,0x2271be1f4036e7a37943af0a0919046350,w1,w2,w3,0x20a172926094116236afb22c7b89f7a2a8,w5,-0x67392811f23018367b07cafd868a26b45]⟩,⟨[r2T,r6,re,r0A,r3,r1,rc,r74,r4,r7,rs,rC,rJ,r8,r0,rt],[1,wk,wd,wh,w9,w4,w0,wa,w0,wR,w1,w2,w3,wu,w5,w8]⟩,⟨[r2T,r5d,r6N,r7,ru,r1,r6,re,r8,r4,r9,rs,rC,rJ,r0,rt],[11,0x101f696af2b178c58afaf1031290e5710,0x2afe6e72872e97641d47d808318263d80,0x197a851f4b57a80be6605ba179cd1a2b80,0x5651975ccecf827377cdf5780771d77d30,0x6fc55687bf9bab49a94949f3f453d6791,0x9e63aa191a6635ae5df9067360438a3010,0x4ab38e400f0f76958dae123fecd958c6e0,0x4ff257c217f6ab01b16ddff7a80466a020,0x99d7a596f04ebf35c3c15b45bd1c823b60,0x4cebd2cb78275f9ae1e0ada2de8e411db0,0xd00221f5b037b26c22b6c37a3c776e3c3,0x2d309701d82827708913e84810c5293dd,0x81780b45c3d8129e0f12ec421f3de8e6a,0xb8bd42941cdc32822dd0b44334bc450420,-0x3bff7188dd133df73e6233b4c8b2d900b7]⟩,⟨[r2T,r5d,r6q,r7,r8,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[61,0x13a5f3d890c0d94fbf12cac6952e74c8c8,0x23e221ab4739ce53d03db23866f2775c,0x3bfda4d982dcced73b56daffdf903591010,0x7be3d9a0f8a0b45bac6f267360ce92cd618,0x26bd1f71f5519700cd9509a1a4ae830fc7,0x5d6bf9dec539ae8b8a816304d689a29e448,0x1e524197923bfcf412e1f47ba5c3e94a90,0x1aa901c96e02029722a699458a3a0805ed0,0x8585f02aae6f57e8cfb5937e989f3530af0,0x4818030af8b636911d7c6f6317ddc1d7c5,0xfa9916dbaeb02087553fd98fa2d0fbf9b,0x2cdf6ca25c9ae38b253977b40219d22d06,0x60b2547586d28f434bb870d6bc8d6781a50,0x400769fc0fd222f5d89b3e7a33bb6f316e0,-0x1895b9bb1bfe2aea0512a4d84bbc4b481d1]⟩,⟨[r2T,r7k,ru,rk,re,r1,rc,r0A,r6,r4,rg,rs,rC,rJ,r0,rt],[1,wT,w2l,w0K,w0L,w4,we,wU,w0r,w0,wg,w1,w2,w3,w5,w8]⟩,⟨[r2T,r5d,r6r,r4,rg,r1,r7,r5o,rc,r8,rs,rC,rJ,r26,r0,rt],[13,0x4342b73a104ebdbeaaca13261fb0bcae0,0x378fb000f26a05ab10e3a899659876c,w0s,0x1c82fa77a677b4fa8cd3e5947ae660d04a0,w17,0xcd73e59c2f3c1bc0caeec6ce226544dbc0,0x67b2f5f24d82b09da3580465984426760,0x13efffb67d90375e888d73faa2409b08e20,0x1a73fbccce3605223fa822840a6e5183b00,w18,w19,w1a,0x14a5d4bfb2f0f92bda767189dc46d6a2780,w1b,-0x53de708e94c713ac43f654edfd503f7281]⟩,⟨[r2T,r7l,ru,re,r1,rc,r0A,r6,r4,rg,rs,rC,rJ,rk,r0,rt],[1,wV,w2m,w0L,w4,we,wW,w0r,w0,wg,w1,w2,w3,w0K,w5,w8]⟩,⟨[r2T,r4A,r6,r26,rr,r1,r4,rx,r5o,rc,rs,rC,rJ,r8,r0,rt],[43,w0G,w1c,w1d,w2n,w0l,w0k,0x258bd0f0a183a94a14cd1531ac1c1e73c40,w1e,w0k,w0m,w0n,w0o,w1f,w0p,w1g]⟩,⟨[r2T,r8,r7J,r9,r0A,r1,r4,r6,r7,r3,rs,rC,rJ,re,r0,rt],[1,wg,wa,w0,wh,w4,w7,w0q,w0J,w16,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r4A,r6,r8,rx,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[43,w0G,w1c,w1f,0x168acc984bfd5896c4122f47d2983074e30,w0l,0x21cc16643a2735263f30562775b53afedc0,w1e,w0k,w2n,w0m,w0n,w0o,w1d,w0p,w1g]⟩,⟨[r2T,r74,r8,r0A,r3,r1,rc,re,r4,r7,rs,rC,rJ,r6,r0,rt],[1,wa,wu,wh,w9,w4,w0,wd,w0,wR,w1,w2,w3,wk,w5,w8]⟩,⟨[r2T,r4A,r6N,rk,r1,rc,re,r6,r4,rg,rs,rC,rJ,ru,r0,rt],[1,0x19cbdbde511bf46f44c4b4d1b74e3be8,0x3c310106bd413a58f5cafb3eabb68bc8,0x20743bdbd9d9056d71078726a2cc7c188,w4,we,0x5adc0a285e81b7c29593fa21dddc1b6f8,w0r,w0,wg,w1,w2,w3,0x11a5b1dd58b97d5635b391ed6429260700,w5,w8]⟩,⟨[r2T,r4A,r6,r7,r8,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[43,w0G,w1c,0x2d15993097fab12d88245e8fa53060e9c60,w1f,w0l,0x3856e2fc86248dbd0342856f484d6b73bf0,w1e,w0k,0x4b17a1e143075294299a2a6358383ce7880,w0m,w0n,w0o,w1d,w0p,w1g]⟩,⟨[r2T,r0A,r7k,rk,r1,rc,re,r6,r4,rg,rs,rC,rJ,ru,r0,rt],[1,wU,wT,w0K,w4,we,w0L,w0r,w0,wg,w1,w2,w3,w2l,w5,w8]⟩,⟨[r2T,r0A,r7l,rk,r1,rc,re,r6,r4,rg,rs,rC,rJ,ru,r0,rt],[1,wW,wV,w0K,w4,we,w0L,w0r,w0,wg,w1,w2,w3,w2m,w5,w8]⟩]
theorem Q0:WidePrice73.allOkay73 16 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r2T,r4A,rk,re,r5o,r1,r6,r7I,r68,r4,r9,rs,rC,rJ,r0,rt],[1,wa,0x142e963e226a3dc1b1696999f36c7bcb50,0x509141398d659e3c1cf6a1f08ce10f9b0,0x12e9da686553fc002434ad4b507642ea0,w4,0x40717cf44f159b7bf439363be696beec0,0x20233760924189adec3b2b413f066c59c0,0x4e758503b54a751973d95f8bc7d40f720,w7,w0,w1,w2,w3,w5,-0x7d18b70c3ac3f50ad1b25ffaad9392ec5]⟩,⟨[r2T,r5c,r0A,rk,rc,r4,r1,r8L,rg,r3,rs,rC,rJ,r2,r0,rt],[1,w0Z,wS,w1h,we,w0,w4,w0z,wg,w2o,w1,w2,w3,w2p,w5,w2q]⟩,⟨[r2T,rjG,r8,r6,r1,rc,r0A,re,r4,rg,rs,rC,rJ,r7,r0,rt],[1,wa,wh,w1i,w4,w2e,w1j,0xfd431e5e66642b5bd67e53404e29dec0,w0,we,w1,w2,w3,0x1b49d7137d694663487031461a46e0d40,w5,w8]⟩,⟨[r2T,r7k,r4,r8,r1,r3,r6,r7,rc,re,rs,rC,rJ,r0A,r0,rt],[1,wT,w0,wu,w4,0xaebd8eacc6edd2d16b23ca708277522f0,wk,wR,w0,wd,w1,w2,w3,wU,w5,w8]⟩,⟨[r2T,r7l,r4,r0A,r6,re,r1,r3,r7,r8,rs,rC,rJ,rc,r0,rt],[1,wV,w0,wW,w0F,wd,w4,0xd29195618ce9fba4d8dfa922010ea5630,0x208150f4023358f53d5a740ed1992d2020,wu,w1,w2,w3,w0,w5,w8]⟩,⟨[r2T,r3K,r8,r3,r6,r1,rc,r6y,r4,r7,rs,rC,rJ,r26,r0,rt],[1,w1k,0x8f8b0ac535bff9357d8af5837c0883490,0x105decc4f89bf9dff8d9b5f32a5d411e3c,0x188ae36c474c01a2ad3727bb5960665700,w4,w0,w1l,w0,0x1941126539eee3019b828e3252559e35b0,w1,w2,w3,w1m,w5,w8]⟩,⟨[r2T,r3K,r6W,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[1,w1k,w1l,0x2bc5e9e42af2ee7d050317d296aa8d26c,w2r,w4,w0,w0M,w0,w0N,w1,w2,w3,w1m,w5,w8]⟩,⟨[r2T,r3K,r6N,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[1,0x38e87a70570eb0fb17482f14a54382ca,w2s,0x22af8b1fb1aa672ce9fcbf83eb5e279ee,0xb3e485d71ae21675e9a456be293a19688,w4,w0,w0M,w0,w0N,w1,w2,w3,0x342dacf7cb885ff62981466eb214340b8,w5,w8]⟩,⟨[r2T,r6q,r8,r3,r6,r1,rc,r3K,r4,r7,rs,rC,rJ,r26,r0,rt],[13,0x745189d2dd39f7348d1e03eef7051398,0xab27315b135f265c1826f952d8914bda90,0x1de2d2ce97180d33832e8c29ef5ad33a90,0xbfd45dc0fce4aee1517430362bb7a4fcc0,w17,w0s,w1n,w0s,0x84ecf9a3c18a29daa098cdf2cb6e81d0a0,w18,w19,w1a,0x4362a125a2e642144c0a7c1247c2817f00,w1b,w2t]⟩,⟨[r2T,r6r,r3,r3K,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[7,w2s,0x1203ca7b43a1376caed08f624c81110ff8,w2u,0x5a0ff103b35d92f7b7ffd4558828ea0790,wz,wK,0x6c2fa096a2185841ff55abf8c28c05a9e0,wK,0x515c9db59c0ea84224cf442639b5296520,wX,wv,ww,0x222ff22200a6531fd3f07d32c40855aee0,wY,-0x262e30fa010c3eb49c0ff25bc58915baa3]⟩,⟨[r2T,r7J,r6,r8,rk,r1,r3,r7,r4,r9,rs,rC,rJ,r0A,r0,rt],[1,wa,w0q,wg,wd,w4,0x1eab566b82934773c93c1058244e2e5800,w0J,w7,w0,w1,w2,w3,wh,w5,w8]⟩,⟨[r2T,r0A,r74,r6,rk,r1,r3,r8,r7,r4,rs,rC,rJ,r9,r0,rt],[1,wh,wa,wk,wd,w4,0xa8412a5d335707cdb8263144d190f8ac0,we,w0H,w7,w1,w2,w3,w0,w5,w8]⟩,⟨[r2T,rgt,r6,r3,r3K,r1,r7,re,rc,r4,rs,rC,rJ,r8,r0,rt],[1,w0I,wk,0x8f6408ce99b12f186b1f679533b2e9618,w0I,w4,0x18aaef7c76e43006fd595b57fde812ecc0,w2f,w0,w0,w1,w2,w3,0x3a249cea3ff9368cde215d1134604aa30,w5,w8]⟩,⟨[r2T,r7k,r6,r3,re,r1,r9,r0A,r7,r4,rs,rC,rJ,r8,r0,rt],[1,wT,wk,w2g,wd,w4,w0,wU,w0H,w7,w1,w2,w3,we,w5,w8]⟩,⟨[r2T,r7l,r3,r0A,r6,r1,r9,re,r7,r4,rs,rC,rJ,r8,r0,rt],[1,wV,w2h,wW,w0F,w4,w0,wd,w2i,w7,w1,w2,w3,we,w5,w8]⟩,⟨[r2T,r3K,r7I,rk,r6,r1,r2,r4,rg,rx,rs,rC,rJ,rc,r0,rt],[1,wa,w1j,w0j,w1i,w4,0xe202fb5e51ffd0dd674c39fa119ad3b30,w0,w2v,w2w,w1,w2,w3,w2x,w5,w8]⟩,⟨[r2T,r5d,ru,r9,r3,r1,r6y,r8,r4,r6,rs,rC,rJ,r26,r0,rt],[1,0xdea0bfdcfe01996fa00570c73c11ef2,0x743cc2ac4c47d43dee19e9ae7973c4424,w0,0x6baac25e34dadde9ace818dae10efa962,w4,w2y,0xff6db1be9eb36cff8046209eee4bcaba0,w7,0x1373a9212b02885e656596ba63df56e8ac,w1,w2,w3,0x729dfe85966ead31aa5b4ae0b84fe430c,w5,w8]⟩,⟨[r2T,r8,r7J,r0A,r7,r3,r1,re,r6,r4,r9,rs,rC,rJ,r0,rt],[1,wg,wa,wh,w0J,w16,w4,wd,w0q,w7,w0,w1,w2,w3,w5,w8]⟩,⟨[r2T,r26,r6W,r8,rhI,r6,r1,rc,r4,r7,rs,rC,rJ,r3,r0,rt],[1,w1m,w1l,w2r,w1k,w0M,w4,w0,w0,w0N,w1,w2,w3,0x57414f5d548f3e74d24427d980660ddb0,w5,w8]⟩,⟨[r2T,re,r74,r0A,r8,r6,r1,rc,r4,r7,rs,rC,rJ,r3,r0,rt],[1,wd,wa,wh,wu,wk,w4,w0,w0,wR,w1,w2,w3,w9,w5,w8]⟩,⟨[r2T,r5d,r6q,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[25,w1n,0x1204b439cf9f454c5023d640fbd0ea2f8,0x5f53ce5496837c0b20e1aa0d0fa75d9ed0,0x1676c8885b9267d1fed35e684d26c298650,0xfe06504bcabee2619803a8132b4a2d41b,w2z,0x16bdb131adacfdb70e29775cbc52eef7ec0,w2z,0xf588278a5d262bad71f85bc17d214a6020,0x1d8bf075ced95db52da88195ba0b257a01,0x66b43feceb43fc8b6615f8a3c905e95df,0x1263f5f7002eb130a2242477f012f9cf4e,0xb0462187b29c0bc9ada90b84f8a42ff4c0,0x1a3dcae967022fe6dadf199b0037d570960,-0x885bd37cdf2bbb607682186c53c50475fd]⟩,⟨[r2T,r5d,r6r,r4,r7,r1,r3,r6,rc,r8,rs,rC,rJ,r26,r0,rt],[13,w2u,w2y,w0s,0x9719b72cb41b387ad6a57e9022074ce060,w17,0x3974098028763680223d58152463b5dbd8,0xc8eabc85762d36316c7a8884d7040a84a0,w0s,0xb8329c9906413e59a2874aee851658dd70,w18,w19,w1a,0x5a4fa2a381c909e46de4935c6e6844d030,w1b,w2t]⟩,⟨[r2T,r4A,ru,r9,r3,r1,r6y,r8,r4,r6,rs,rC,rJ,r26,r0,rt],[1,w2A,0x6b8a7b2daa5bc43f91d9b346b11b10eb0,w0,0x5bb93f4b6154c097591d0a71f1c1b1cb8,w4,w2B,0x1169e7065a3d397a5cb9c0709048da8f80,w7,0x134547a3dcf8480918ceeaed8fb2d32c30,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r4A,r6W,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[1,w2A,w2B,0xfb071ee387b473afc6be9197f7ce7ce50,0x3a44610c8e270924f418c7d4e493b80d8,w4,w0,w0M,w0,w0N,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r74,r0A,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,re,r0,rt],[1,wa,wh,wu,w9,w4,w0,wk,w0,wR,w1,w2,w3,wd,w5,w8]⟩,⟨[r2T,r4A,r6q,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[19,w1n,0xca4e66b7eb9725fcc7adb3ff5a09db48,0x3e9b509196cdc49f52081b1b7f81186cb0,0x12a1874ae31264960bc024ce47645344ff0,0xc10f09d333afcac50d217fbca6052ca29,w2C,0x115d7b86debda45291a05d300f8734a3dc0,w2C,0xbd3a90970f582ac4094894da2447e61860,0x167498079d348ee5db052f48d512b6150b,0x4e0e1c1a755ca136be39a87c7a0ebb995,0xdfa0cda70c75376e1a0969897bc806a5a,0x926f532502ebc0a907d8a98618c833f180,0x13f185bba034dcb9b0951375ccf73bd0720,-0x67a1f2a695213c7c8306b666cf065f8cdf]⟩,⟨[r2T,r4A,r6r,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[5,0x7e7ab665666f30edf949e252e8091d84,0x1949ccd6fd72e4bf98f5b67feb413b69,0x12ddf4fedb05db7b344379dddc3931baf4,0x4e7239a71a686426ee1b8d7f7d70870790,w1o,w1p,0x4d4697470611639cdaf40d1f6664040ba0,w1p,0x3a1d9538940a782f3edd30ad96ef1d9160,w1q,w1r,w1s,0x268915e1519c5b1f02109866a834af5a80,w1t,-0x1b4590b29308bf134ae6d1af43f4341799]⟩,⟨[r2T,r7U,ru,r3,r7V,rk,r1,rb,rc,r5,r4I,rg,rs,rC,rJ,rt],[9,wZ,w2D,w2E,w2F,w2G,w00,w01,w2H,w02,w2I,w2J,w03,w04,w05,w1u]⟩,⟨[r2T,r8,r9,r6,r8M,r1,r4I,rx,r4,r7,r5,rs,rC,r0W,r0,rt],[43,0x944ae7c16ca8d3ffd0843cf0b245443900,0x113f9fa1e0d47792eef40f9b1a55e99f630,0x2f86708429dde4a92698d06c271dcd41700,wl,w0l,wl,0x1832ef2ba85619508bdef050284a9210260,0x240ab1adc5755c05dd697fd8b687369f5e0,0x6a8c8ee9c75381f587e9ab60a2488f9380,0xc68d874ca4ec461f39d93b56d74cc6420,w0m,w0n,w0o,w0p,-0x7b0eee775033c6229eb447a1834c8929b7]⟩,⟨[r2T,ru,r3,r7V,rk,r1,rb,rc,r5,r4I,rg,r7U,rs,rC,r0W,rt],[9,w2D,w2E,w2F,w2G,w00,w01,w2H,w02,w2I,w2J,wZ,w03,w04,w05,w1u]⟩,⟨[r2T,r7,rk,r7V,ru,r1,r5o,re,r5,r0d,rb,rs,r8i,r57,r0,r4m],[1,0xfaf12d0ddc6672c4a58857e936389cac30,0x14141194d06971e6bbe9639101a82f5810,w0,0x53038f811b7263085d72abd071ee0787a0,w4,w0,0x10822f56951204bf2db5eeed8ad9dd1f6a0,w6,w7,w0,w1,w2,w3,w9,-0x1014c461f1908a7616a258d90b34a9f2c5]⟩,⟨[r2T,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rs,r8i,r57,r8M,r4m],[3,w0O,0x7827d16c3da404e5a1f1e50d0f3890db64,0x37412f2e7b043f31c21f90bc53d43648ac,0x88cbda622802c5d038cf1ec0a73ee5f00,0xc0c089973e1c99140222cfba2af06c448,wt,0x4994c80c8ec66bad4c8a0c938daaf7d9c,0x9bed031259a825675fade857f19ea136c,wL,0xccf7ab7ce79292079ca1f569342574818,wo,wj,wp,w0t,-0x1762c9d49256acb089fabe38ebac9fcbef]⟩]
theorem Q1:WidePrice73.allOkay73 16 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r2T,r5c,r0A,rk,rc,r4,r1,r8L,rg,r3,rs,r8i,r57,r2,r0,r4m],[1,w0Z,wS,w1h,we,w0,w4,w0z,wg,w2o,w1,w2,w3,w2p,w5,w2q]⟩,⟨[r2T,rag,r6,r7,re,r1,ru,r0A,r4,r9,rs,r8i,r57,r8,r0,r4m],[1,wa,0x19644bb3edb0d73972f047d266dd4be8b0,0x12800095f4a4c7894ff7137794fb5d0da0,wd,w4,0x7d8df36fb873a6796871650badbcdc590,wh,w7,w0,w1,w2,w3,wg,w5,w8]⟩,⟨[r2T,r3K,rc,rk,r6,r1,r2,r4,rg,rx,rs,r8i,r57,r0A,r0,r4m],[1,wa,w2x,w0j,w1i,w4,0x40c8dd30d7111925f97ecfdb57f1dd490,w0,w2v,w2w,w1,w2,w3,w1j,w5,w8]⟩,⟨[r2T,rah,re,r7,r6,r1,r68,rk,r4,r9,rs,r8i,r57,r8,r0,r4m],[1,wa,w2j,w2k,wS,w4,w0j,w0i,w7,w0,w1,w2,w3,w0i,w5,w8]⟩,⟨[r2T,r5d,r5c,rk,r6,r1,rc,r2,r4,rg,rs,r8i,r57,r0A,r0,r4m],[305,0x4f673d6e573848b86eaea6721cf917f3a0,0xf5cae7f09edd2ad6a0f06e0f0aa66a360,0x15299323f531f98052ed1cd2ad95adfc09c0,0x949ee343cf8c3a15f796540164cc574200,0xc1b19d39ca97f30403e9302837688f4ee3,0x8a8b3de62c6fd3fba94b7fc2fecd71d8660,0xd4814e0b0fe0bf0d1543834506ee31bd840,0x854d08ef260a0cf3ad40fe5bb322281da10,0xa7c69ee0ccb8e0ff81502ce975693758a0,0x168780f36db8f10d5936e2cef7754c936d9,0x4e4fd724a6970a2a4aa3f3fce2e14ebe07,0xe05d1f2bcf0671b7ba1f56840a811ae11e,0x17e9d4f909aca761795fb29c7af3db788f60,0x1402511ec4f1aaecd3b08386302a92bf7260,-0x632c41211d7706a35c6b4d45e7ddc686e95]⟩,⟨[r2T,r4A,r5c,rk,r2,r1,rc,r4,rg,r3,rs,r8i,r57,r0A,r0,r4m],[1,0x54de1ee9a6b5b984760d41391ff586a8,0xbf2952451a4e2d2dac49e4d75f80b0,w1h,0xaf1477dcd863c756e73ba7ed2ad976ca0,w4,we,w0,wg,0x9b1cb7c1c68b46721958532f89a0a3b8,w1,w2,w3,wS,w5,-0x57094551ba83c49c6b032e4c895934e15]⟩,⟨[r2T,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rs,r8i,r57,rc,r5c,r4m],[9,wZ,0x16d0c20fad8784c0c3fc55d48d11d95a90c,0xa994c82336019b6166a66dfbae5d356d14,0x1e3ae5a8870cc272649683e5c2cfae33e0,0x1afac0601c8ce1fd0c872aafa1254e1f18,w00,0x93738cc3b38f6d5246a343a071c2b61f4,0x22948f67eaf323edf5883c0d1154f1d4f4,w01,w03,w04,w05,0x266e70276b6b7b616d5e5e03b9c705d848,w0t,-0x47af41ba6c32c53011401f60a42c806b6d]⟩,⟨[r2T,rj,r0n,r0b,r1,rb,rjg,r5,rk,r7U,rs,r1V,r23,r63,rr,r6X],[3,w1v,w1w,w1x,wt,wL,w1y,w0t,w1z,w0O,wo,wj,wp,w1A,w1B,w0E]⟩,⟨[r2T,r7U,rj,r0n,r0b,r1,rb,rjg,r5,rk,rs,r1V,r23,r63,r6X,rr],[3,w0O,w1v,w1w,w1x,wt,wL,w1y,w0t,w1z,wo,wj,wp,w1A,w0E,w1B]⟩,⟨[r2T,rjg,rj,r7U,r1,rb,r0b,r5,rk,r0n,rs,r1V,rgs,r63,rr,r9r],[3,w1y,w1v,w0O,wt,wL,w1x,w0t,w1z,w1w,wo,wj,wp,w1A,w1B,w29]⟩,⟨[r3d,rd,r6Y,rj,re,r1,ra,r1c,r5,ri,rb,rS,r9W,r2j,r7,r0,r0H],[1,wb,w2K,wc,w06,w4,wb,ws,w6,w7,w0,w1,w2,w3,w07,w9,w08]⟩,⟨[r3d,rd,rt,re,r1,ra,rj,r1c,r5,ri,rb,rS,r6t,r2j,r7,r0,r0H],[1,wb,w0P,w06,w4,wb,wc,ws,w6,w7,w0,w1,w2,w3,w07,w9,w08]⟩,⟨[r3d,r5,rd,r1c,rj,r1,ra,r0H,re,ri,rb,rh,rdg,r2j,r7,r0,raS],[1,w6,wb,ws,wc,w4,wb,w08,w06,w7,w0,w1,w2,w3,w07,w9,w2K]⟩,⟨[r3d,rq,r5F,r3M,rr,r0Q,r3,r2,r5,ry,rbV,rbh,r1n,r08,r0,r7y],[1,w09,0x22e5130def9b471af4a48253715ff2580,wb,wQ,wx,0x543d8bae8facbcb0005524cb63327800,0x4f73b01c6c666a606d03e76e70669d60,w6,w0,w3,w1,0xbce03ae4e24ba07910d1d3e373269c8a0,w4,w5,w2]⟩,⟨[r3d,rd,rq,r0Q,ra,r2,rj,r5,ri,ry,rbV,rbh,r0Z,r0w,r08,r0,r7y],[1,wb,w09,wx,wb,wl,wc,w6,wM,w0,w3,w1,ws,-0x30d747d6e30ae4244718fccbd51c34d800,w4,w5,w2]⟩,⟨[r3d,rd,rq,rx,rN,r2,r0Q,ra,r5F,r5,rb,rg,rbV,rbh,r0Z,r08,r7y],[5,w2L,0x1b5a19a1297e920f3f29db80b42da911c,0x1429f82e4cf2acc168e527bc2debfb1f00,0x31021b89bf3aeb806855d4776cfda4ae90,0x526280c0ca96aeaa90497730630a097500,0x3615b41d273b2f935d7b00804aff6d0a84,w2L,0x666ea363503477234a0dddcd97ce5aae0,wh,w1t,0x1c168eb79cddaea28ef6adfdb2913cb680,w1s,w1q,0x412bf1e01563409b7d15c6cc46dd2353c0,w1o,w1r]⟩,⟨[r3d,rdN,rU,rd,r2,r08,r0Q,ra,r69,r5,ri,ry,rS,r57,r1i,rf,r0],[1,ws,0x1a75ebbfe89550a0f998cbf855df01cbe0,wb,0x1ecaac2b0432a48b40666bf84d7a6a1720,w4,wx,wb,w0P,w6,0x182bdfe71a78c518715fece86b1d01060,w0,w1,w2,w3,0xe50926adbae1b35f057ba8839ab9b6620,w5]⟩,⟨[r3d,rj,rjH,ry,r08,ri,r0Q,ra,r69,rd,r2,r7,rS,r57,r1i,r5,r0],[1,wc,ws,w0,w4,wM,wx,wb,w0P,wb,wl,0xc2559550ce7356b094111701c336665c0,w1,w2,w3,w6,w5]⟩,⟨[r3d,rj,r2,rcz,rU,r0Q,ra,rr,r08,r5,rd,ry,rS,r0W,r0N,r0,r5k],[1,wc,wl,ws,wM,wx,wb,w10,w4,w6,wb,w0,w1,w2,w3,w5,w0P]⟩,⟨[r3d,r7,r5,rd,r0Q,ra,rdb,rf,r8O,r0d,ry,rS,r0W,r0N,r08,r0,r5k],[1,0x4b77f06d18d70f0a99ea0f1e3b00392970,w6,w2M,wx,w2M,0x2e300240864bf6d0e099a1f474379f22b0,0x1db5e8805dc76d7b908af0846068d071b0,0x21be4d566d2b29a23f1f2baa03319c44b0,wM,w0,w1,w2,w3,w4,w5,-0x3c373d745febc1c8f0d78cf6f858f2209]⟩]
theorem Q5:WidePrice73.allOkay73 16 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r3d,r2z,r1c,rj,r2,r20,r1,r01,re,r5,rb,rS,r9W,r8j,ri,r0,r0H],[1,0x110b8b7eccaa58391401c1923454ba6960,w15,0x3b3ec794327b9b019e3e46c0f4cbbdcf8,0x991e4888ebe9c5443a358575f5d12e818,w2N,w4,w2N,0x13f275cab07ce188dac9429031bd1ba070,0x57815cfde0b7e6fbc4c8a68d49f99958,w0,w1,w2,w3,0xcfeebc8c86a671582466136b3d4390c08,w9,0xde12f6b8ccf31149e7efe0ea04d0ce3f9]⟩,⟨[r3d,r2i,r9X,rj,rd,r2P,r1,ra,r2,r7,r5,r01,rb,rS,r9W,r8j,r0,r0H],[1,0x6a115e0efc1f403d28842b9a37c79688,wA,wc,wf,w0u,w4,wf,wi,wy,w6,wn,w0,w1,w2,w3,w9,wq]⟩,⟨[r3d,rd,r2i,rj,r7,r2,r1,ra,r01,r9X,r5,rb,rg,rS,r9W,r2j,r0,r0H],[1,wf,0x12662e2d18d5989dd3e712628f0dbd206,wc,w2O,wi,w4,wf,wA,wA,w6,w0,0x130a34fc139b4860aa848808b822b74580,w1,w2,w3,w9,wq]⟩,⟨[r3d,rt,rd,rj,r2P,r6h,r1,ra,r7,r9X,r5,r01,ry,rS,r6t,r2j,r0,r0H],[1,wr,wf,wc,0x1af4ab44cd448a278b9b637189e1a1d20,wi,w4,wf,0x82d25707bbbd6f154bc81ff28743e22c0,wA,w6,w0v,w0,w1,w2,w3,w5,wq]⟩,⟨[r3d,rlG,rt,rj,r2,r1,ra,r01,r9X,r5,ry,rr,rS,r6t,r2j,rd,r0,r0H],[1,0x86c758580256b2c5ba08f137b168291a0,0x25766ae7871a68d20abc13529901bc773,wc,w2P,w4,wn,w0v,w0v,w6,w0,w0B,w1,w2,w3,wn,w5,0x7320f127b45a5cdc3c770439d529bf579]⟩,⟨[r3d,rd,rt,rj,r2,r01,r1,ra,r0r,r9X,r5,r0w,ry,rS,r6t,r2j,r0,r0H],[1,wf,wr,wc,wi,w0v,w4,wf,-0x1af4ab44cd448a278b9b637189e1a1d20,wA,w6,-0x82d25707bbbd6f154bc81ff28743e22c0,w0,w1,w2,w3,w5,wq]⟩,⟨[r3d,rd,rt,rj,rN,r7,rg,r1,ra,rb,r9X,r5,r2,rS,r6t,r2j,r01,r0H],[1,wf,wr,wc,w9,w2O,0x26a4a6666019402da10d436bb0882c5820,w4,wf,w5,wA,w6,wi,w1,w2,w3,wA,wq]⟩,⟨[r3d,r5,rd,r9X,rbD,r2P,r2,r1,ra,r01,r0H,r3,ry,rh,rdg,r2j,r0,r4m],[1,w6,0xe08645e71904af876b9c7abd43f62b38,0x9fc8945b0c66cbfce5c698ed26a82f788,0x51c37664d556656d4f5d13f7948a6d5b8,0xa9a6063d5ccdc44e2225f7338f9258c8,0x67d907a77be1c9581b247e141644bb978,w4,0x5fcbdac346e6b065c616dba368c9d00f0,w0v,0x8855b1ef5ff4156600bbc320471c0a709,0x113d2903df1aa3026619619d67fdb02b8,w0,w1,w2,w3,w5,0x20be34c215deabb2a6e0e643e2540dae]⟩,⟨[r3d,rN,rd,r9X,r3,r7m,r2,r1,ra,rb,r0H,r5,rg,rh,rdg,r2j,r01,r4m],[7,w0w,w2Q,w2R,0x15136edd7f1678d43d417b07d1de267a60,0x314e30b7ead09de3034f190f455bb93f60,0x43dcc305339ecabeca1dae0c498f647380,wz,w2Q,wY,0xec9de80df22c40c23d6b7971f799fcecf,w0a,0xb5c09b81939fa50d2e34de098a141c2a00,wX,wv,ww,w2R,0x31e7c21569562fb25f9fbeffe0cd69e3a]⟩,⟨[r3d,r1q,r20,rf,rj,r7m,r33,r01,r08,r2,ri,rb,rS,rdg,r2j,r0,r9G],[1,w0Q,w6,w1C,w1D,w1E,wx,w6,w4,w1F,w1G,w0,w1,w2,w3,w9,0x4359414ec5acb929c7414b718f00d918a]⟩,⟨[r3d,r1q,r20,rf,r01,rj,r7m,r33,rb,r08,ri,r2,rS,rQ,r2j,r0,rgu],[1,w0Q,w6,w1C,w6,w1D,w1E,wx,w0,w4,w1G,w1F,w1,w2,w3,w9,w2S]⟩,⟨[r3d,r1q,r20,rf,r01,rj,r7m,r33,ri,r08,r2,rb,rS,r6t,r2j,r0,r52],[1,w0Q,w6,w1C,w6,w1D,w1E,wx,w1G,w4,w1F,w0,w1,w2,w3,w9,w2S]⟩,⟨[r3d,rd,rq,re,r4b,r1,ra,rj,r5,ri,rb,rrc,rgv,r3E,r8P,r7,r0,r0H],[1,wb,w09,w06,w0R,w4,wb,wc,w6,w7,w0,w2T,w2,w3,w1,w07,w9,w08]⟩,⟨[r3d,rd,rq,re,r1,ra,rj,r5,ri,rb,reo,rrd,r0H,r0N,r7,r4b,r0,rao],[1,wb,w09,w06,w4,wb,wc,w6,w7,w0,w2,w0R,w08,w3,w07,w0R,w9,w1]⟩,⟨[r3d,rd,rq,re,rgw,r1,ra,rj,r5,ri,rb,r0H,r4b,r0N,r8P,r7,r0,r7y],[1,wb,w09,w06,w2T,w4,wb,wc,w6,w7,w0,w08,w0R,w3,w1,w07,w9,w2]⟩,⟨[r3d,r5W,r16,ry,r7,rd,rj,r1,ra,r01,r0H,r83,r5,rh,rlH,r2j,r0,r4m],[7,0x12eb2578893bbd6857e507135296513800,-0x50d7e2c25d23ae66ad0cd6114806f4fb20,wK,0x57810ed43db5a940442f994c38eb01b340,0x3035c764493201f66c40e97e9c08aacf80,0xca715d43679cf889a98a11b8373322120,wz,0x4f5d1f70b3b2ad02c32ae3567c1d6c1740,0x414436bc27e358e08197d92557fc945740,0x5185c18dc96833acb15e0bb12d5704fe0f,w2P,w0a,wX,wv,ww,wY,0x1139ad21e01a67d46fce4afdfb93be992d]⟩,⟨[r3d,rN,r16,r5,r7,r2P,rd,r1,ra,rg,r0H,rb,r83,r5W,rh,rlH,r2j,r4m],[1,w9,-0xb3f6f1ccf0e6336150a63e35665dec190,w6,0xc44b797ed614b6b5358f0c80ffedb180,0x7370a46bfaaa70f667628bdb39d12ee90,0x47a2484619a9bcc3b29273d9bba88c200,w4,0xc8aee308062141998519d88e14c206800,w28,0xb0b26cd328f2e42ed67b0db0c68783b19,w5,wc,0x13245cd4a1269f88c7012671aa0241c70,w1,w2,w3,0x228d52a740d0ffc9e93bdbc02556945db]⟩,⟨[r3d,r0H,rep,r01,r5,r83,r1,ra,rr,rU,r69,r16,ry,rS,r57,r1i,req,r0],[1,0x6b87ba1344c1881ad8a1accd810f350f9,0x68fbd6e2f1063a75d7229ad0234c94b20,0x1b2194d775527559a28804864a569e800,w6,0x76400395897b0ffdaf31893d794b26480,w4,0xec80072b12f61ffb5e63127af2964c900,0x203bfbd6b6f5fbfebcb17e8b615312880,0x16e25dd5f43d66f1b23549edaea0942440,0x1999099e7d9bc83172e98d44ede182d9b,-0x9161986cfecd855751b98dc3c3a1c4c80,w0,w1,w2,w3,0x35b9b634933f4d92c5edd6e34cbe69180,w5]⟩,⟨[r3d,r7,r16,rj,rd,r9c,r5,r1,roa,r69,r0H,ra,r0d,ry,rS,r57,r1i,r0],[1,0x624d1ec3e05ba3f9dfb333eaf60fd7580,-0x107a19c028848955500eb17013ceceb100,wc,w2U,wl,w6,w4,0x91d33aa032062dc3bd7320cef399bede0,0x2d4e5f8cbf304adbbac724248218b3e5b,0x15807c13e57b7a8163704bf4873a5819f9,w2U,wM,w0,w1,w2,w3,w5]⟩,⟨[r3d,rN,r16,rb,rd,r83,r7,r1,ra,rg,r0H,r5,r3,rS,r57,r1i,r69,r01],[1,w9,wN,w5,w0b,wi,w1H,w4,w0c,0x163ce30127455b079bbd1c879b86e078c0,wq,w6,w0d,w1,w2,w3,wr,w2V]⟩,⟨[r3d,r01,r16,ra,rd,r83,r2P,r1,r3,r5,r0H,rb,r7,rh,rJ,rB,r0,r86],[1,wn,wN,w0c,w0b,wi,w0S,w4,w0d,w6,wq,w0,wy,w1,w2,w3,w9,wr]⟩,⟨[r3d,r16,r20,r0w,ri,r08,r2,r0Q,r8O,rf,ry,rS,r0W,r0N,r0r,r0,r5k],[1,w0Q,w6,-0x2cee0a5f3ae4033131c8ef257449c8d9c0,wM,w4,0x3af7fdf70eaea3fe9077b48a771dfcd560,0x351c5bbb3b0b5e04085bb941b698bdceb4,0x3597a5ad6b11731cc0f93aa492c91de3a0,0x323b3a9125ca7153a2da1edf10c65ba000,w0,w1,w2,w3,0x1479a220e9163caf50c60a00b306640a20,w5,-0x37062f658ab90b7f7353235de78542365]⟩,⟨[r3d,rdc,r8O,r16,r9c,r0Q,ri,r08,r2,r0I,ry,rS,r0W,r0N,r5,r0,r5k],[1,0x120fdf29c8b793d3649f45fe3043c96e90,wc,-0x4f9f8048edd592948e1951ee5bfce8d90,0x4f9f8048edd592948e1951ee5bfce8d90,0xdd33fcb6eabd97b4223c424380458094,wQ,w4,wO,0x2a69818f5733711388897dcce3e496320,0x9a4c2888c026e4dd8b44a8e85627dda30,w1,w2,w3,w6,w5,0x26b8847adbbc8f802dcde09ef24b156ff]⟩,⟨[r3d,rN,r16,rb,rd,r5,r83,r1,ra,r0H,r2,rg,rcz,rS,r0W,r0N,r01,r5k],[7,w0w,-0x3b931fbe162c2b0a7205dd752972a5dc80,wY,0x1629641122a71cd6f604487df2dc989180,w0a,w0T,wz,0x4e9ee7c5fa1b66f4821f848cd9d7be1b80,0x26fc3b853b792cf43b501a78f02e66c0cf,0x1b88d2a899b9713bf8535e93edb76e3580,0x855be178daf2d33cff421845e8aa8e4600,0x1d2438899dddf1219a69f153176fbe2060,wX,wv,ww,0x1f585de3aa7205fbabf83f6db5f5131780,0xa8706626811dd0901fc4b0b68b74e8abd]⟩,⟨[r3d,r14,rH,re,rr,r4f,r0Q,rf,rb,r5,r08,r01,rh,rQ,r1i,r16,r6n],[9,wZ,w1I,0x1d8f3af94021aab592c7799626e5d847f8,0x187a392091747af45cf282d5352eacce48,0x811ae7ec36d00a69bd2bc2ce275cf3e308,0x1615444b76cc74b0e70957739f5ad26cd94,0x75506a2a8bebe2cdce2098b724cc9bcf50,w01,w02,w00,w1I,w03,w04,w05,0x18232d019e71b42bc7819f3f90610ff7030,w1u]⟩,⟨[r3d,r8h,r7,re,rak,rj,r16,r0Q,r08,r4,r9,rh,rQ,r1i,rre,r0,r6n],[1,0x41b0e7d2868b58fa93e0c5d6a4ee14620,0x6d9a85b2f9abba7d66a1aa839990c74cc0,0x8ee05fa33ecf05925861a504129e2bef40,0x4420cce7fb0fc0bff88191e8dfe1308c60,0x482931be0a737ce6a715cd0e82a9fc5f60,0x6d2f5dcb8f26d85c94ee0d8f06f5fd49a0,0xe52fdf9cf2f320a36fc1819e1cebdd2ef4,w4,w7,w0,w1,w2,w3,0x78a234086b4b0c1c206f95ab3d7b8fce0,w5,-0x2b2700665889339972b76f1bc4010dc1e5]⟩,⟨[r3d,r8h,r2,rak,r9f,r2P,r16,r0Q,r08,rf,r4,r9,rh,rQ,r1i,r0,r6n],[1,wa,w2W,w1J,0x372b760022e22d9a8b51f3dcf76e8fc160,0xc90e56b8b2d26984360f4ec8112345020,w1K,wB,w4,wQ,w7,w0,w1,w2,w3,w5,w8]⟩,⟨[r3d,rvQ,r4f,rH,r16,r8p,r0Q,r01,rob,r08,r4,re,rh,rQ,r1i,r0,r6n],[3,0x4155ddd63a40e667435fa37d10e22465c0,0x22dd31174d453221dcdd9208facf5c5840,w7,0x5a9b3e66bab127ec564150b78225ac1aa0,0x16c402951f19fdadd120e0981274f8df40,0x4a352481be3dd7100abc8ccb460d8ea75c,w7,wP,wt,w0h,0x1de3e574edd1b8e0938af49043be2140e0,wo,wj,wp,wL,-0x169ec5fddbe68d9053b8c3401afd4c275f]⟩,⟨[r3d,r8h,rr,rj7,rvR,r2P,r16,r0Q,r08,r8p,r4,r9,rh,rQ,r1i,r0,r6n],[1,wa,0x198b979c5e218deba8a792ca2203643af0,0x7ba4253e701bd29491867b6570a006790,0xf346f58db061dd072d801c0c6d58e5678,0x77f6af8978071fd726e49ac3ecb04ddf8,0x396b7fc4210eeffa8f3baeabc1d2b5678,0x11fe93fe58c74de997ccdc55873a3948a4,w4,w2X,w7,w0,w1,w2,w3,w5,-0x1a7344d8040385c8bde8fe60f150d3be7]⟩,⟨[r3d,ral,r16,r08,r2P,r0Q,rj,r40,r4f,r4,r9,rh,rQ,r1i,rr,r0,r6n],[1,wa,w0q,w4,wu,wB,0x11268f70ef557d8ea9f57c3393c2b91468,0x3fdb6c6fa7acdb3fe0118827bb92f2ae8,0xc4a7c3dd9bd370347c87bfc11aa5f72d0,w7,w0,w1,w2,w3,0x2bfb51f924bd607094544cc43c82f36728,w5,w8]⟩,⟨[r3d,r70,r7,r71,r16,rf,r0Q,r4f,r08,r3,r4,r9,rh,rQ,r1i,r0,r6n],[1,w6,wC,we,wD,wE,wF,wG,w4,wH,w7,w0,w1,w2,w3,w5,w2Y]⟩,⟨[r3d,r70,r7,r08,r3,r16,r0Q,rf,r71,r4f,r4,r9,rh,rQ,r1i,r0,r6n],[1,w6,wC,w4,wH,wD,wF,wE,we,wG,w7,w0,w1,w2,w3,w5,w2Y]⟩]
theorem Q2:WidePrice73.allOkay73 17 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r3d,r8h,r0w,rH,re,r16,r0Q,r08,rj,ri,r4,rh,rQ,r1i,r0r,r0,r6n],[1,wa,w2Z,w1J,w30,w1K,wB,w4,wc,w7,w0,w1,w2,w3,w31,w5,w8]⟩,⟨[r3d,r14,rH,re,r20,rf,r0Q,r4f,r08,r7,rb,r01,rS,r5T,r2j,r16,r52],[9,wZ,0x17549f148d2c3393469c679c54cabd04c0,w32,w02,0x7b6bfb1d60a6df479b602b8ea9671fedd0,w33,0x86114db183a7f78cb3ef6a1d431a7f3bd0,w00,0xe7582eb7ab38e941f82c548b82a5d7428,w01,w1I,w03,w04,w05,0x1923b2c975586197c32e0d56ec2269a4040,w34]⟩,⟨[r3d,r8h,r7,rj,r16,r4f,rak,r0Q,r08,r4,r9,rS,r5T,r2j,rH,r0,r52],[1,wa,w35,w36,w37,w38,w39,wB,w4,w7,w0,w1,w2,w3,w3a,w5,w0e]⟩,⟨[r3d,ral,re,r08,r5u,rH,r0Q,rj,r2,r4,r9,rS,r5T,r2j,r16,r0,r52],[1,wa,w3b,w4,w3c,w3d,wB,w3e,w3f,w7,w0,w1,w2,w3,w3g,w5,w0e]⟩,⟨[r3d,r70,r7,r08,r16,rf,r71,r0Q,r3,r4f,r4,r9,rS,r5T,r2j,r0,r52],[1,w6,wC,w4,wD,wE,we,wF,wH,wG,w7,w0,w1,w2,w3,w5,w0f]⟩,⟨[r3d,r70,r08,r3,r71,r16,r0Q,r7,r4f,r4,r9,rS,r5T,r2j,rf,r0,r52],[1,w6,w4,wH,we,wD,wF,wC,wG,w7,w0,w1,w2,w3,wE,w5,w0f]⟩,⟨[r3d,r14,r01,re,rH,rf,r0Q,r08,r16,r4f,rb,rg,rS,r6t,r2j,r20,r8u],[9,wZ,0x1c07e096dc103f59a37f5f8e9a8bbe238c,w32,0x1282c8c60ef05961e6c625d96cbc9dde08,0x7dd4e6449fc4cc604b4b4c701d6e2f812c,w33,w00,0x1970d02e5d3c1f3ad92b71731aa34b966f8,0x887a38d8c2c5e4a563da8afeb7218ecf2c,w01,0x73ac175bd59c74a0fc162a45c152eba14,w03,w04,w05,w02,w34]⟩,⟨[r3d,r8h,r16,rH,rak,r4f,r7,r0Q,r08,rj,r4,r9,rS,r6t,r2j,r0,r8u],[1,wa,w37,w3a,w39,w38,w35,wB,w4,w36,w7,w0,w1,w2,w3,w5,w0e]⟩,⟨[r3d,ral,rj,r08,r5u,re,r0Q,rH,r2,r4,r9,rS,r6t,r2j,r16,r0,r8u],[1,wa,w3e,w4,w3c,w3b,wB,w3d,w3f,w7,w0,w1,w2,w3,w3g,w5,w0e]⟩,⟨[r3d,r70,r4f,r3,r16,rf,r71,r0Q,r7,r08,r4,r9,rS,r6t,r2j,r0,r8u],[1,w6,wG,wH,wD,wE,we,wF,wC,w4,w7,w0,w1,w2,w3,w5,w0f]⟩,⟨[r3d,r70,r7,r08,r71,r3,r0Q,r16,r4f,r4,r9,rS,r6t,r2j,rf,r0,r8u],[1,w6,wC,w4,we,wH,wF,wD,wG,w7,w0,w1,w2,w3,wE,w5,w0f]⟩,⟨[r3d,r7,r16,r83,r0f,r2P,rgx,ra,r3,rd,r5,r01,rb,rS,rJ,rB,r0,r4Y],[1,wy,wN,wi,wI,w0S,wr,w0c,w0d,w0b,w6,wn,w0,w1,w2,w3,w9,w3h]⟩,⟨[r3d,rd,r2P,r01,r0f,r16,r83,ra,r5,r4Y,r3,rb,r7,rh,rJ,rB,r0,rgy],[1,w0b,w0S,wn,wI,wN,wi,w0c,w6,w3h,w0d,w0,wy,w1,w2,w3,w9,wr]⟩,⟨[r3d,r8h,r16,r4Y,r0f,r9Q,r2,r9f,rf,r4,r9,rS,rJ,rB,rak,r0,r87],[1,wa,0xef0a524fb5436e69b96e0a13eed74f0b0,0x28b26e4fcb4dddb77d1327c28cdacc7d14,wI,0x12d9582150c3b9e465116f62c19b4e7830,w2W,0x1e09ab290c87e06a04900a03f54a272120,wQ,w7,w0,w1,w2,w3,0xb94c48408c49312c94d43c09b0f4523d0,w5,w0e]⟩,⟨[r3d,r16,rdz,r0f,re,r8p,rrf,r4Y,rj7,r5,r4,r9,rS,rJ,rB,r0,r87],[3,w3i,0x68cad9732edd5a801e928cfa223968fee0,-0x1e7ba33c4b878bce4571142b42a2804f9,0x24fbb2fb27e7d22a77b392b193c7ffb300,0x7192872920d8e9b4af5c082ec665f8f000,0x566a003ba1756e2a67dfa701cf346bc600,0x9e1f21bcccf46de78cc8ed1fdbc0043c1c,w3i,wP,w0C,w0h,wo,wj,wp,wL,0x1be3ce9735b3af811cd8c4214a91ddff6f]⟩,⟨[r3d,r8h,r16,r2P,r0f,r2,r4Y,rr,rgz,rdz,r4,r9,rS,rJ,rB,r0,rj7],[1,wa,0x2aff6af205feca36b47c576056e90e4ec,0x2b01c5cd9e19543be4bf4fd6fd404d174,wI,w2X,0x10311164156549311c74f16c19dd04658c,0x1f41a7853d716d019a75dceda7a8feb900,w3j,0x3e88d4e9bedda5d76765f3a1848659af8,w7,w0,w1,w2,w3,w5,0x204326b07b1de13574a1d92d16465e980]⟩,⟨[r3d,ral,r0f,r4Y,r2P,rgz,rr,rj,r4f,r4,r9,rS,rJ,rB,r2,r0,r16],[1,wa,wI,0xd96088502c6b79d782607455f0215fe3c,wu,w3j,0x27fd9b322a4292bc96533441c0c9c43c40,0xc732b4b9e92143390b8487476fa6cab0c,0x504bc0e3b10374267026633bb471e5b74,w7,w0,w1,w2,w3,0xdd5d300e71163daa65010540bb764f044,w5,0xb6bea5c0d31125e67251cca1e8f56682c]⟩,⟨[r3d,r70,r7,r4Y,r3,rf,r4f,r0f,r16,r4,r9,rS,rJ,rB,r71,r0,r87],[1,w6,wC,wF,wH,wE,wG,wI,wD,w7,w0,w1,w2,w3,we,w5,w0f]⟩,⟨[r3d,r70,r0f,r16,r4Y,r4f,r7,rf,r71,r3,r4,r9,rS,rJ,rB,r0,r87],[1,w6,wI,wD,wF,wG,wC,wE,we,wH,w7,w0,w1,w2,w3,w5,w0f]⟩,⟨[r3d,r14,r0f,rb,rf,r16,rr,r4Y,r3n,r4f,rH,r01,rS,rJ,rB,r2,r87],[7,0x38ea8e6fee609381cb7f0187c8d4a25e8,-0x47207ce205919b8bf75d2f0f9b7b2b645,wY,0x7007035b6441f6305011ae012365d01740,0x164c9ae652ec60194018d94abc9e7759ba0,0x2417380b8d14527f883d83c914eb8381e0,0x14250d5b675d790be93f0ef478d8dcc70ac,w02,0x74bea0cf2e0ea074561c01e41bd0144220,w3k,w3k,wX,wv,ww,0x6bde74e07ecf683b6c6c6ef090ba59c80,0x3db15560a2f9b97f5c133c80409c6454c3]⟩,⟨[r3d,r8h,r0w,r0f,rH,r16,re,r4Y,rj,ri,r4,rS,rJ,rB,r0r,r0,r87],[1,wa,w2Z,wI,w1J,w1K,w30,wB,wc,w7,w0,w1,w2,w3,w31,w5,w0e]⟩,⟨[r3d,r7,r1Y,r83,rjI,r2P,r16,ra,r3,rd,r5,r01,rb,rS,rJ,rB,r0,r5C],[1,wy,w0U,wi,wr,w0S,wN,w0c,w0d,w0b,w6,wn,w0,w1,w2,w3,w9,w1L]⟩,⟨[r3d,r5,r1Y,rd,r7,rU,r16,r83,ra,r3,r5C,r01,ry,rh,rJ,rB,r0,r9H],[1,w6,w0U,w0b,w1H,0xb59e34852570b3e9b23043ecb26fd8800,wN,wi,w0c,w0d,w1L,w2V,w0,w1,w2,w3,w5,wr]⟩,⟨[r3d,r1Y,r2,r9c,r16,rd,r5,rr,r5C,ra,r0d,ry,rh,rJ,rB,rj,r0,r9H],[1,w0U,wi,wA,wN,wf,w6,0x125bdcef7adc80a2b7dc1987666b27c00,w1L,wf,wM,w0,w1,w2,w3,wc,w5,wr]⟩,⟨[r3d,r01,r5C,r2,r5,ri,r16,rH,rj,r08,r0w,ry,rh,rJ,rB,r0,r9H],[1,0x4ccf3dfbc1669a6188918161417a0460,0xa378589dd22a2b582d4437d4c7cee92f4,0x102d4a822cc322baee861feeb28d54aca0,w6,wJ,-0x4ccf3dfbc1669a6188918161417a0460,0xd62b663359ba1447d464260abc574e560,wc,w4,-0x2fa40adef40549bac0f6b6c650164cc680,w0,w1,w2,w3,w5,-0x2186f82c4721bfcd64af3759cec4104a5]⟩,⟨[r3d,rN,r1Y,r7,r01,r83,r16,rH,ra,rb,r5C,rg,r5,rh,rJ,rB,r3,r9H],[1,w9,w0U,w1H,0x29c6c2c02266b90839bbaa37ac3618ac0,0x6eed6ca132f0ee266397b664c85b69320,-0x98b42f615557a72e9d53609c749181de0,0x1d4a5bd15a28875d2e674b62c3bef4580,0xdddad94265e1dc4cc72f6cc990b6d2640,w5,-0x80f30c423b8223be62d201a4f1bd7669b,0xd73610f25d2cc05410485e9fa6730c4c0,w6,w1,w2,w3,0x2e671f403cb52bbb7a54040a9bceac020,0x15efbe245256b745cd1ca3d89569a44eb]⟩,⟨[r3d,rjJ,r5C,r5,r4f,r16,rf,r20,r08,rH,r01,rb,rS,rJ,rB,rj,r0],[51,0xac3414e35cfc79c5f44e23eb53f318529f,0x3658439984495e1a52247849141999eba9c,0x197d1182698ad7025a56e67ff02d55d40,0x16c03ba1e55b52dd63ee7f662ecada27820,0x376f47a741f3aa6a91899f94cfbab01cb20,0x30179b41cb3f0e086d9b8cb88c328c6e5e0,0x20aaeeeb1d207333a1afd1be88711232e0,0x20635d701040048b29c8256df6cca85489,0xac6bc4fbc4c46fa6026e181d41ecd36a60,0xedc1a2d1ff05560d45cdbb9a52cef7d020,0x164a2743afe880113e8b499677c3673b830,0x3c466fa8a5f8dde23e6c3b8d9a3fb2da2b,0xd184307cea2e884f92d0a94e1f3505075,0x25843d72c2ee9caae45e35ea6edf07da1a,0x2427721b851f9bb31c0a8cbe6bc0aad43e0,0x1f3e24c169e8c2eea8e9eaa5bbe1b295af0]⟩,⟨[r3d,r01,r16,r2,rH,rbi,r4f,ra,rj,rd,r5,ry,rS,rJ,rB,ri,r0,rer],[5,0x2a158dbb885a85c7fa7dce96f5b4909e48,-0x4267599617456fd3dbaf3c74c572dbed8,0x284cf305423c28e295cba8996d5578d6b8,0x6b6e8007d5834aeaba6e05b5d3b759882,w1o,0xca5080b624cba439440f39a8dc9cb9fd0,w3l,0x784f022eaa5f27dd4a43421a0222f7f30,w3l,wh,w1p,w1q,w1r,w1s,0xd9aa7852a20bf6493f08a1d6db6677268,w1t,0x19e764232579e3a9d18435eade52f94cd]⟩,⟨[r3d,r01,r16,r83,rN,rH,rbi,r4f,ra,r2,rd,r5,rb,rg,rS,rJ,rB,rer],[3,0x1083a6a05a77ce659b64d039ca2c827bf0,-0x6b6fe7da507249206c11eb763c6066fa0,0x69fb8d8f5443ce223a498b414aa2b97ac,w0D,0x840dcbb828fdcc948b513103ab564bf06,wt,0x57975a938e6f791e81818bcd3b037e154,0x133255e98ff0e4cf29664d75c233b1b38a,0x13ab34ee348d53d60d7e12ae47eb9267b8,0x5f2e437a5686b0ae21d1c0d98df5a8432,wP,wL,0x426549826d86072bf4c272abfcdcabe150,wo,wj,wp,0xf8ad5aeb015eeff7db5b9f35231c8c7b]⟩]
theorem Q4:WidePrice73.allOkay73 17 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r3d,rq,r2,rd,r2P,r6P,r1,ra,rj,r7,r5,r01,rb,rhJ,rgv,r3E,r61,r0,r0H],[1,w0V,wi,wf,w0u,w0W,w4,wf,wc,wy,w6,wn,w0,w3m,w2,w3,w1,w9,wq]⟩,⟨[r3d,rq,r2,rd,r2P,r1,ra,rj,r7,r5,r01,rb,reo,rhK,r0H,r0N,r6P,r0,rao],[1,w0V,wi,wf,w0u,w4,wf,wc,wy,w6,wn,w0,w2,w0W,wq,w3,w0W,w9,w1]⟩,⟨[r3d,rq,r2,rd,r2P,rdh,r1,ra,rj,r7,r5,r01,rb,r0H,r6P,r0N,r61,r0,r7y],[1,w0V,wi,wf,w0u,w3m,w4,wf,wc,wy,w6,wn,w0,wq,w0W,w3,w1,w9,w2]⟩,⟨[r3d,rq,r2,rd,rf,r6P,r0Q,ra,r3,rg,r5,r01,rb,rx,r08,rbV,r61,r0,r7y],[1,w3n,0x108b505107886548f366d054d7597b8008,w0X,0x4cb7185001c65d32fc5006d5c304c67ac,w1,0x15cae1d92745c2b2d0ba36eddb4a36a6c,w0X,0x1a413f9a468cf98d687ece1df11efaab8,w3o,w6,w3p,w0,0xa77ea54b3e8f192b4e12874de0b07e564,w4,w3,w1,w9,w2]⟩]
theorem Qc:WidePrice73.allOkay73 18 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r3d,r08,rq,r7,r6P,rd,ra,rg,rj,rb,rbj,r2,r61,rx,rjK,r5,r01,r1I,r0,r4M],[1,w4,w3q,w3r,0x1f3bfdb9bf55d52885a1ae360a121544e,w0Y,w0Y,w3s,w3t,w0,w3,w3u,w1,w3v,w2,w6,w3w,w0x,w9,w3x]⟩,⟨[r3d,rd,rq,r2,r4b,r1n,ra,r08,r5,ri,rb,rbk,r0Z,rdi,r8P,r1I,r3M,rT,r0,r4M],[1,wb,w09,0x354e0e79618aafb1a3347f413545ef67e,w1,0x2440e3840d87e67f63b44a5618b1050ee,wb,w4,w6,0x56bd3989c09b582a54ca0f308697c7944,w0,w3,0x533be6858a5f90269108c31dbf9f77e9e,w2,w1,wj,wc,w0x,w9,0x2e0678eafb9d7acdc326ce1e94d449174]⟩]
theorem Qe:WidePrice73.allOkay73 19 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r3d,rq,r2,rd,r2P,r6P,r7,ra,rj,r08,r5,r01,rb,rbj,r9Y,rh,r61,rrg,rjL,r0,r4M],[1,w0V,wi,wf,w0u,w3y,wy,wf,wc,w4,w6,wn,w0,w3,w2,0xabd768310857fe4a48f664d035071c52,w3y,wj,w0x,w9,0xb3337e1abd65f51ac028d1d5ff232dc0c]⟩,⟨[r3d,r08,rq,r4b,r7,r10,rd,ra,rg,rj,r8P,rb,rvS,r2,r7z,r5,rhL,rp,r6b,r0,r4M],[7,wz,w1M,w1N,w1O,w1P,w0g,w0g,w1Q,w0T,w1R,wK,wv,w1S,w1P,w0a,ww,w1T,0xa4c7542a3f13006c132f5b3ce1f1b40e4,w0w,w1U]⟩,⟨[r3d,r08,rq,r4b,r7,r10,rd,ra,rg,rj,rb,rjM,r2,r7z,rx,r9Y,r5,rp,r6b,r0,r4M],[1,w4,w3q,w0x,w3r,w1,w0Y,w0Y,w3s,w3t,w0,w3,w3u,w1,w3v,w2,w6,w3w,wj,w9,w3x]⟩,⟨[r3d,r08,rq,r4b,r0Z,r10,rd,ra,rg,rj,rb,rjM,r2,rx,r9Y,r5,r5Y,rp,r7z,r0,r4M],[1,w4,w3n,w0x,0x265b8c2800e32e997e28036ae182633d6,w1,w0X,w0X,w3o,0x71db940d2c5c595c6b0bd422a9adebb4,w0,w3,0x744367bd5c8a099f8cc56facb556b4e1a,0x396894202375fcd52292f51801f1de74c,w2,w6,wj,w3p,w1,w9,0x79aa282d0d2618c689f4e6a81f2e42a18]⟩,⟨[r3d,r08,rq,r4b,r7,r10,rd,ra,rg,rj,r8P,rb,r2,r7z,r9Y,rbj,r6b,rp,r5,r0,r4M],[7,wz,w1M,w1N,w1O,0xbdbf25bf388b15f1017e072b72eab70cf,w0g,w0g,w1Q,w0T,w1N,wK,w1S,0x18f7d194f9781584ee4eabee90f902feb,wv,ww,w3z,w1T,w0a,w0w,w1U]⟩,⟨[r3d,r08,rq,r4b,r7,r10,rd,ra,rg,rj,r8P,rb,r9Y,r2,r7z,r5,rbj,rp,r5Y,r0,r4M],[7,wz,w1M,w1R,w1O,0x11404a31fd534d5994d011fb5074bd73d2,w0g,w0g,w1Q,w0T,w1R,wK,wv,w1S,w1P,w0a,ww,w1T,w3z,w0w,w1U]⟩]
theorem Q9:WidePrice73.allOkay73 20 C16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psidx169a0n0sb
end
open ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psidx169a0n0sb
open ProximityPrize.SubmissionBinaryLower.WidePrice73
open ProximityPrize.SubmissionBinaryLower.GPrice73
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G32Psi73psidx169a0n0sb:JRulesB72 .d .psi 32 ⟨10059602124565731026416457458083137425920,10059602124565731026416457458083137425920,-11322166441774401380689303555619179242112,2852180811877182909449173553287423857300,6359680826011663928374220614444492242060,-9211861637888846837823394167731916099360,-1600603921613521145665363486807986458220,0,216100283717214117332191348620355873875,7839574774898016078355634740991842843680,228594637455752172108779331393843466080,-2379538452199071391354428563818252891920,-3896919644992172218189463419017197078535,0,402167994911902549736370733438544111145,0,87370985962918553201076243130255353015⟩ 250318131946382506739049049515120409470 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have d:=h.q.hv.1
  have u1:=h.q.hr
  have u2:=h.q.hv.2
  have u4:=h.q.he.1
  have u7:=h.limit
  have u9:=hz.hw
  have v0:=h.pay.pos
  have v2:=h.q.hi
  have y3:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have o : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 32≤z∨4*(k-r+w)≤ -3*32∨(4*(k-r+w)= -2*32∧4*32≤yJ∧-4*32≤yW)∨(4*(k-r+w)= -32∧2*32≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c8,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,x,a9,c4⟩|⟨a7,x,a9,c4,d5⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p15 Q6 0 l d erz v2 n ezr v0 j m d1 c4 o;exact p15 Q6 1 l re erz ezr n v2 v0 v4 un m d1 c4 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p15 Q6 2 l d erz v2 n ezr v0 j m d1 d5 o;exact p15 Q6 3 l re erz ezr n v2 v0 v4 un j m d1 d5
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,x⟩|⟨a7,x,a9⟩
   ·rcases h.fix with j|⟨j,b3,c2⟩
    ·rcases h.noGPay with a4|⟨a4,b6⟩|a4
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩
      ·exact vd1 Q7 0 j a8
      ·exact p16 Q0 0 d h.so u7 u2 n h.b0 b2 v0 j ut s m x a4 o l
      ·rcases h.zero67plus with t|t|t|t|⟨t,c0⟩|t|t|t;exact vd1 Q7 1 t j;exact vd3 Q3 0 t b2;exact p16 Q0 1 b1 ezr d erz n u9 b4 j un s m x t o l;exact p16 Q0 2 t erz u2 n u9 u4 u1 j ut s m x u7 o l;exact p16 Q0 3 u7 u2 d n ezr erz c0 j u1 s m x u4 o l;exact p16 Q0 4 t u2 d ezr erz n u4 b4 j ut s m x o l;exact p16 Q0 5 t d ezr u7 n u4 erz j un s m x u2 o l;exact p16 Q0 6 t d ezr u7 n u4 erz j un s m x u2 o l
      ·rcases h.zero66 with t|t|t|t;exact vd1 Q7 1 t j;exact vd3 Q3 1 b2 t;rcases h.zero67plus with y|y|y|y|⟨y,c5⟩|y|y|y;exact vd1 Q7 1 y j;exact vd3 Q3 1 b2 y;exact p16 Q0 7 b1 u1 j n ezr erz un a4 d s m x y o l;exact p16 Q0 8 y u9 u7 u1 ut n u2 erz j s m x u4 o l;exact p16 Q0 9 u7 c5 u2 u4 n erz d j ut s m x u1 o l;exact p16 Q0 10 y u4 b1 u1 n erz d j ut s m x u2 o l;exact p16 Q0 11 y u4 d u1 n erz u7 j ut s m x u2 o l;exact p16 Q0 12 y u4 u7 u1 n erz d j ut s m x u2 o l;exact p16 Q0 13 b1 t ez a4 n u2 b4 j ut s m x erz o l
      ·exact p16 Q0 14 b1 u2 ez d n erz b4 j ut s m x u1 o l
      ·rcases h.alignedZero73 a8 b2 with ⟨t,alignedPay⟩|⟨⟨t,c0⟩,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q0 15 b1 t d y n j ezr a4 un s m x u1 o l;exact p16 Q0 16 u1 y u4 u7 n j d ut erz s m x u2 o l;rcases alignedPay with y|⟨y,c5⟩;exact p16 Q0 17 b1 y a4 t d n ezr j un s m x u1 o l;exact p16 Q0 18 erz u2 u7 u4 n ezr c5 j d s m x u1 o l;exact p16 Q0 19 b1 t d u9 n erz u2 u1 j ut s m x o l;rcases alignedPay with y|y;exact p16 Q0 20 b1 t d u1 n ezr a4 j un s m x y o l;exact p16 Q0 21 y u9 ez u2 n ezr u7 erz j un s m x o l;rcases alignedPay with y|y;exact p16 Q0 22 b1 t j un n d a4 ezr u1 s m x y o l;exact p16 Q0 23 y u9 u2 n ezr u7 erz j un s m x ez o l
      ·rcases h.zero66 with t|t|t|t
       ·exact vd1 Q7 1 t j
       ·exact vd3 Q3 1 b2 t
       ·rcases h.vCases with y|⟨y,c5,e0,e1,e2,e3⟩
        ·rcases h.alignedZero73 a8 b2 with ⟨b5,alignedPay⟩|⟨⟨b5,d2⟩,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩;rcases alignedPay with b7|b7;exact p16 Q0 24 b1 erz b7 y n j re a4 ezr s m x u1 o l;exact p16 Q0 25 u1 b7 ut u7 n j erz d u4 s m x u2 o l;rcases alignedPay with b7|⟨b7,d3⟩;exact p16 Q0 26 b1 erz u1 re n ezr a4 j un s m x b7 o l;exact p16 Q0 27 d3 u1 u7 u4 n ezr u2 j d s m x erz o l;exact p16 Q0 28 b1 b5 ez n ezr u2 erz j un s m x u9 o l;rcases alignedPay with b7|b7;exact p16 Q0 29 b1 erz d u1 n ezr a4 j un s m x b7 o l;exact p16 Q0 30 u7 b7 ez n ezr u2 erz j un s m x u9 o l;rcases alignedPay with b7|b7;exact p16 Q0 29 b1 erz d u1 n ezr a4 j un s m x b7 o l;exact p16 Q0 31 u7 b7 ez n ezr u2 erz j un s m x u9 o l
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
         exact vd7 Qf 0 u4 a4 y vr vw b4 u2 l
       ·exact p16 Q1 0 b1 ez u2 a4 n erz t b4 j ut s m x o l
     ·exact vd1 Q7 0 j a4
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩;exact vd1 Q7 0 j a8;exact p16 Q1 1 a4 u7 ez ezr j n b2 un u4 s m x v2 o l;rcases h.zero67plus with t|t|t|t|⟨t,c0⟩|t|t|t;exact vd1 Q7 1 t j;exact vd3 Q3 1 b2 t;exact p16 Q0 1 b1 ezr d erz n u9 b4 j un s m x t o l;exact p16 Q0 2 t erz u2 n u9 u4 u1 j ut s m x u7 o l;exact p16 Q1 2 t u1 erz n ezr u7 u2 j un s m x d o l;exact p16 Q0 4 t u2 d ezr erz n u4 b4 j ut s m x o l;exact p16 Q1 3 t j u1 n u4 erz d ezr u2 s m x u7 o l;exact p16 Q1 4 t j u7 erz u2 n u4 d u1 s m x ezr o l;rcases h.zero66 with t|t|t|t;exact vd1 Q7 1 t j;exact vd3 Q3 1 b2 t;rcases h.zero67plus with y|y|y|y|⟨y,c5⟩|y|y|y;exact vd1 Q7 1 y j;exact vd3 Q3 1 b2 y;rcases h.zero67 with b5|b5|b5|⟨b5,d2⟩|b5|b5|b5;exact vd1 Q7 1 b5 j;exact vd3 Q3 0 b5 b2;exact p16 Q1 5 b1 u1 u4 erz n ezr b5 j d s m x y o l;exact p16 Q1 6 b1 d2 u4 u1 n ezr erz j d s m x y o l;exact p16 Q1 7 b1 b5 u4 u1 n ezr erz j d s m x y o l;exact p16 Q1 8 b5 u1 u4 erz n ezr b1 j d s m x y o l;exact p16 Q1 9 b5 u4 b1 u1 n ezr erz j d s m x y o l;exact p16 Q1 10 y erz u1 ez n u4 d j ut s m x u7 o l;exact p16 Q1 11 u7 c5 erz ez n u4 u1 d j s m x ut o l;exact p16 Q1 12 y erz u4 b1 n d u2 ezr j s m x u1 o l;exact p16 Q1 13 y erz u4 u2 n ut u7 d j s m x u1 o l;exact p16 Q1 14 y u4 u7 erz n ut u2 d j s m x u1 o l;exact p16 Q1 15 b1 t ez erz n v2 j un re s m x ezr o l;exact p16 Q0 14 b1 u2 ez d n erz b4 j ut s m x u1 o l;rcases h.alignedZero73 a8 b2 with ⟨t,alignedPay⟩|⟨⟨t,c0⟩,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q1 16 b1 u9 ut u4 n t u1 j erz s m x y o l;exact p16 Q1 17 u1 y u7 d u4 n u2 erz j ut s m x o l;rcases alignedPay with y|⟨y,c5⟩;exact p16 Q1 18 y c0 u1 t erz n ezr j d s m x u4 o l;exact p16 Q1 19 u2 c5 u7 u1 erz n ezr j d s m x u4 o l;exact p16 Q0 19 b1 t d u9 n erz u2 u1 j ut s m x o l;rcases alignedPay with y|y;exact p16 Q1 20 b1 t u4 u1 n ezr erz j d s m x y o l;exact p16 Q0 21 y u9 ez u2 n ezr u7 erz j un s m x o l;rcases alignedPay with y|y;exact p16 Q1 21 b1 t j d n u4 erz ezr u1 s m x y o l;exact p16 Q0 23 y u9 u2 n ezr u7 erz j un s m x ez o l;rcases h.alignedZero73 a8 b2 with ⟨t,alignedPay⟩|⟨⟨t,c0⟩,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q1 22 b1 u9 ut u4 n t u1 j erz s m x y o l;exact p16 Q1 17 u1 y u7 d u4 n u2 erz j ut s m x o l;rcases alignedPay with y|⟨y,c5⟩;exact p16 Q1 23 b1 c0 u1 u4 n ezr erz j d s m x y o l;exact p16 Q1 24 c5 u7 u1 u4 n ezr erz j d s m x u2 o l;exact p16 Q0 28 b1 t ez n ezr u2 erz j un s m x u9 o l;rcases alignedPay with y|y;exact p16 Q1 25 b1 t u4 u1 n ezr erz j d s m x y o l;exact p16 Q0 30 u7 y ez n ezr u2 erz j un s m x u9 o l;rcases alignedPay with y|y;exact p16 Q1 26 b1 t u4 u1 n ezr erz j d s m x y o l;exact p16 Q0 31 u7 y ez n ezr u2 erz j un s m x u9 o l
    ·exact p16 Q1 27 c2 u9 u4 az ez n v4 ezr v0 av un s m x l
   ·rcases h.fix with j|⟨j,b3,c2⟩;exact p16 Q1 28 u1 ut erz h.pay.floor n av re j d v0 s m a9 o l;exact p16 Q1 29 u9 u4 az ez n v4 ezr v0 av un c2 s m a9 l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,x⟩
   ·rcases h.noGPay with j|⟨j,b3⟩|j;exact p16 Q1 30 d ez az u9 n j u2 v0 um v4 s m x o l;exact p16 Q1 31 b3 u9 ez az u1 n erz u2 v4 ezr s m x h.pay.floor l;rcases h.fix with a4|⟨a4,b6,b8⟩;rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩|⟨a8,b2,b4,b1⟩;exact vd1 Q7 1 a8 a4;exact p16 Q5 0 j u7 ez ezr a4 n b2 un u4 s m x v2 o l;exact p16 Q5 1 b1 erz d u2 n u9 u7 a4 ut s m x u1 o l;exact p16 Q5 2 b1 ezr ez erz n v2 a4 un re s m x u7 o l;exact p16 Q5 3 b1 u2 d erz n b4 ez a4 ut s m x u1 o l;exact p16 Q5 4 b1 j ez erz n ezr v2 a4 un s m x u7 o l;exact p16 Q5 5 b1 j ez v2 n ezr a4 un u4 s m x u7 o l;exact p16 Q5 6 b8 u9 ez az u1 n erz u2 v4 s m x ezr j l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,x⟩
   ·exact p15 Q6 4 rb u9 ez ezr n uv u2 um v4 s m x o l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,x,a9⟩|⟨a7,x,a9⟩|⟨a7,x⟩
   ·rcases cashZ with j|j|⟨j,b3,c2⟩|⟨j,b3⟩|j
    ·rcases h.vCases with a4|⟨a4,b6,b8,b9,c3,d4⟩
     ·rcases h.fix with a8|⟨a8,b2,b4⟩;exact p15 Q6 5 a4 a8 kwz v2 n ez uk v0 ut s m a9 o l;rcases h.uCases with t|⟨t,c0,c6,c9,d0⟩;rcases splitGap53 h.q.hp (by decide) (3) with y|y;exact vd6 Q8 0 d kwz ez y l;exact p15 Q6 6 t y a4 n h.b0 v4 v2 v0 h.so s m a9 y3 o a7;exact p16 Q5 7 y3 kwz uk n v4 c6 v0 ez b4 s m a9 t a4 l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a4
      exact p15 Q6 7 kz ez v2 n kwz v0 uv c3 s m a9 a4 o l
    ·exact vd3 Q3 2 a7 j
    ·exact vd3 Q3 3 a7 j
    ·rcases h.vCases with a4|⟨a4,b6,b8,b9,c3,d4⟩
     ·rcases h.fix with a8|⟨a8,b2,b4⟩;exact p15 Q6 8 a4 a8 kwz v2 n ez uk v0 ut s m a9 l o;rcases h.uCases with t|⟨t,c0,c6,c9,d0⟩;rcases splitGap53 h.q.hp (by decide) (3) with y|y;exact vd6 Q8 1 y d kwz ez l;exact p15 Q6 9 t y a4 n h.b0 v4 v2 v0 h.so s m a9 y3 a7 o;exact p16 Q5 8 b4 y3 kwz uk n v4 c6 v0 ez s m a9 t l a4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a4
      exact p15 Q6 10 kz ez v2 n kwz v0 uv c3 s m a9 a4 l o
    ·exact vd3 Q3 4 j l
   ·exact p15 Q6 11 kz kwz v2 n ez uk v0 v4 s m a9 uv o l
   ·rcases cashZ with j|j|⟨j,b3,c2⟩|⟨j,b3⟩|j
    ·rcases h.vCases with a4|⟨a4,b6,b8,b9,c3,d4⟩
     ·rcases h.fix with a8|⟨a8,b2,b4⟩;rcases splitGap53 h.q.hp (by decide) (7) with t|t;exact vd6 Q8 2 kwz t d ez a7;exact p15 Q6 12 a8 h.q.hK a4 n kwz v2 v0 ut t s m x y3 o;rcases h.uCases with t|⟨t,c0,c6,c9,d0⟩;rcases splitGap53 h.q.hp (by decide) (7) with y|y;exact vd6 Q8 3 kwz d y ez a7;rcases splitGap53 h.modT (by decide) (0) with b5|b5;exact vd2 Qd 0 a8 t b5;exact p15 Q6 13 v4 un h.q.hK a4 n b5 v2 v0 kwz y s m x y3;exact p16 Q5 9 c6 y3 b4 n v4 uk v0 ez kwz s m x t a4 a7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a4
      exact p15 Q6 14 ut ez v2 n kz v0 c3 a4 kwz s m x o a7
    ·exact p15 Q6 15 ez kwz n v2 uk v0 uv v4 s m x kz o j
    ·exact p15 Q6 16 ez kwz n v2 uk v0 uv v4 s m c2 kz a7 o
    ·exact vd3 Q3 5 j a7
    ·exact vd3 Q3 6 j a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.he.2
  have d:=h.q.hc
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u2:=h.q.hi
  have u6:=h.q.hv.1
  have u8:=h.pay.floor
  have u9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,t⟩|⟨m,t⟩|⟨m,t,c8⟩|⟨m,t,c8⟩|⟨m,t⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,s⟩|⟨j,l,s⟩|⟨j,l⟩;rcases hf with n|n;exact p17 Q2 0 h.q.hK n o u2 u8 d av u9 u0 y u1 t l uv x hg;exact p17 Q2 1 m n o h.so h.q.ha d h.b0 u2 u6 u0 av y u1 t l x hg;rcases hf with n|n;exact p16 Q5 10 h.so j o u9 d h.b0 n u0 uv y u1 t s u6 x hg;exact p17 Q2 2 h.so m o u6 u2 d h.b0 av n u0 y un u1 t s x hg;exact vd3 Q3 7 m j;exact vd3 Q3 8 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,s⟩|⟨j,l,s⟩|⟨j,l⟩;exact vd3 Q3 9 m j;rcases hf with n|n;exact p16 Q5 11 h.so m u9 d h.b0 o n u0 uv y u1 t s u6 x hg;rcases splitGap53 h.modT (by decide) (0) with a4|a4;rcases step53 k (14) with a8|a8;rcases step53 i (0) with a3|a3;exact vd8 Qa 0 h.so m a8 h.q.ha a3 h.b0 u6 n hg;exact p17 Q2 3 m h.so o h.q.ha a3 d h.b0 u6 n u0 av a4 u1 t s x hg;rcases h.vCases with a3|⟨a3,c0,c6,c9,d0,d7⟩;exact p17 Q2 4 a8 m o u2 d h.b0 av n u0 a4 a3 u1 t s h.so x hg;exact p17 Q2 5 h.so m o u2 av d h.b0 c0 n u0 a3 a4 u1 t s x hg;exact p17 Q2 6 h.so m o a4 u6 un d h.b0 y n u0 u2 u1 t s av hg;exact vd3 Q3 10 m j;exact vd3 Q3 11 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,s⟩|⟨j,l,s⟩|⟨j,l⟩;exact vd3 Q3 12 j m;exact vd3 Q3 13 l m;rcases hf with n|n;exact p16 Q5 12 u0 h.so n o d h.b0 hg u9 uv y l c8 s u6 x m;rcases splitGap53 h.modT (by decide) (0) with a4|a4;exact p17 Q2 7 u0 h.so n ef h.q.ha u2 d h.b0 av hg h.q.he.1 a4 l c8 s x j;exact p17 Q2 8 a4 h.so n h.q.he.1 her u2 d h.b0 y hg u0 un l c8 s av j;exact p17 Q2 9 hw u8 ie o her gr av cm u2 uv y u1 c8 l x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,s⟩|⟨j,l,s⟩|⟨j,l⟩;exact vd3 Q3 14 j m;exact vd3 Q3 15 l m;exact vd3 Q3 16 j m;exact p17 Q2 10 hw u8 ie av o her gr y cm uv u2 u1 c8 l x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,s⟩|⟨j,l,s⟩|⟨j,l⟩;exact vd3 Q3 17 j m;exact vd3 Q3 18 l m;exact vd3 Q3 19 j m;exact p17 Q2 11 hw u8 ie av o her gr uv cm u2 y u1 t l x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.pay.pos
  have o:=h.q.hi
  have d:=h.q.he.2
  have u0:=h.q.hv.1
  have u4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨m,a1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 Qc 0 hk o h.so h.q.ha j u4 h.b0 d u0 x av s m wax1 a1 lmu n hg
    ·have l:=j
     exact p17 Q2 12 h.so hk h.q.hv.2 j u4 h.b0 d x uv s m wax1 a1 lmu u0 n hg
   ·obtain ⟨m,a1,a9,c4⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 Qc 1 hk o h.so h.q.ha u4 h.b0 d u0 x av s wax3 m hg c4 l n wax1
    ·have l:=j
     exact p17 Q2 13 h.so hk h.q.hv.2 u4 h.b0 d x uv s wax3 m hg c4 u0 l n wax1
   ·obtain ⟨m,a1,a9,c4⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 Qc 2 hk o h.so h.q.ha m u4 h.b0 d u0 x av s hg j c4 lmu n wax3
    ·have l:=j
     exact p17 Q2 14 h.so hk h.q.hv.2 m u4 h.b0 d x uv s hg j c4 lmu u0 n wax3
   ·obtain ⟨m,a1,a9⟩:=mixCell
    rcases nu with j|j
    ·exact p18 Qc 3 hk o h.so ie j g0x0 h.b0 h.q.he.1 un x av s re cm a9 lmu n wax2
    ·have l:=j
     have a8:=j
     obtain ⟨a3,c0,c6⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a5|a5
     ·rcases h.vCases with b5|⟨b5,d2,e4,e5,e6,e7⟩
      ·exact p16 Q5 13 hk h.q.hs ue b5 g0x0 h.q.he.1 o x a5 a9 wax0 ur cm n wax2
      ·have vr:=hv b5
       exact p16 Q5 14 h.so hk g0x0 h.b0 o d x uv a5 a9 wax0 rv b5 cm n wax2
     ·exact p16 Q5 15 h.so hk re a5 o g0x0 h.b0 h.q.hs x s un a9 wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with m|m;rcases nu2 with j|j;rcases nu with l|l;exact p20 Q9 0 hk o h.so h.q.ha m u0 h.b0 d cm x av s y2 y hL lmu3 l j n g0x0;exact p20 Q9 1 cm hk l u0 m h.so h.b0 un d lmu s y o lmu3 x y2 av j n g0x0;rcases nu with l|l;exact p20 Q9 2 cm hk j u0 m h.so h.b0 un d s y2 o lmu3 re y x av l n g0x0;exact p20 Q9 3 cm hk j rv m h.so h.b0 un d s y2 o re y x l av lmu3 n g0x0;rcases nu2 with j|j;rcases nu with l|l;exact p20 Q9 4 cm hk m u0 j h.so h.b0 un d lmu3 s o lmu2 y y2 l av x n g0x0;exact p20 Q9 5 cm hk m u0 j h.so h.b0 un d lmu3 s y o lmu2 x y2 av l n g0x0;rcases nu with l|l;exact p19 Qe 0 cm hk u0 l h.so h.b0 un d s y2 o lmu re y x av j n g0x0;exact p19 Qe 1 h.so hk o m ur h.b0 cm x uv s y2 rv y lmu3 l ue j n g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have x:=h.q.hv.1
  have d:=h.q.hL
  have u3:=h.q.he.2
  have u5:=h.pay.pos
  have u9:=high.w2
  have v0:=h.q.ha
  have v1:=h.q.hi
  have v3:=h.q.hv.2
  have v5:=h.q.he.1
  have y6:=h.q.hc
  have y8:=h.q.hp
  have w3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*32∨4*(k-r+w)=3*32∧-3*32≤yW∨4*32≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Qa 1 hw l h.b0 v3 x h.so v0 wax0 hg
   ·exact vd8 Qa 2 x hw v3 v0 h.so h.b0 wax0 l hg
   ·obtain ⟨o,a1,a9⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;exact p17 Q2 15 hw l j x h.so u3 y6 h.b0 av hg la u5 wax1 wax2 a9 n wax0;exact p17 Q2 16 j l u5 x v0 h.so y6 h.b0 un hg v4 la hw wax1 wax2 a9 wax0
   ·obtain ⟨o,a1⟩:=mixCell
    rcases fresh73 with j|⟨j,t⟩|j
    ·exact vd3 Q3 20 j wax0
    ·obtain ⟨m,b6⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with s|s;rcases h.uCases with a3|⟨a3,c0,c6,c9,d0⟩;rcases splitGap53 y8 (by decide) (14) with a5|a5;rcases step53 r (28) with b5|b5;exact vd8 Qa 3 h.so l x v0 b5 h.b0 v3 hg wax0;rcases h.vCases with b7|⟨b7,d3,e8,d8,e9,g0⟩;exact p17 Q2 17 hg b5 av u5 la y6 h.b0 b7 a3 wax0 l s d wax1 t a5 n;exact vd6 Q8 4 hg a5 d8 wax0 d3 l u3;exact p16 Q5 16 a5 a3 h.so v1 cm g0x0 h.b0 wax0 u5 uv s d wax1 t ie n;rcases step53 r (30) with a5|a5;exact p17 Q2 18 x l u3 h.so c6 u5 y6 a5 wax0 hg h.b0 um s d wax1 t n;exact p16 Q5 17 u3 a5 s cm uv g0x0 h.b0 wax0 h.so v1 x d wax1 t u5 n;exact p17 Q2 19 s l v4 h.so la x y6 h.b0 un hg u5 v5 d wax1 t wax0 av
    ·exact vd3 Q3 21 wax0 j
   ·obtain ⟨o,a1,a9,c4⟩:=mixCell
    exact p17 Q2 20 av l h.b0 h.so la v0 y6 v5 u5 hg v4 x wax1 wax3 c4 n wax0
   ·obtain ⟨o,a1,a9⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases h.uCases with m|⟨m,b6,b8,b9,c3⟩;rcases step53 r (22) with s|s;rcases splitGap53 y8 (by decide) (10) with a3|a3;exact vd9 Qb 0 v3 x a3 v0 l u3 h.b0 hg h.so wax0;exact vd9 Qb 1 ie l x s v0 h.so h.b0 hg a3 wax0;rcases h.vCases with a3|⟨a3,c0,c6,c9,d0,d7⟩;exact p16 Q5 18 u3 v1 s m g0x0 h.b0 a3 cm u5 h.so j d wax2 a9 n wax0;rcases splitGap53 y8 (by decide) (11) with a5|a5;exact vd6 Q8 5 l c0 u3 c9 hg a5 wax0;exact p17 Q2 21 l w3 a3 uv cm v1 g0x0 a5 ie j d wax2 a9 c0 n wax0;rcases splitGap53 y8 (by decide) (11) with s|s;exact vd9 Qb 2 h.so h.b0 x b8 l s u3 hg v3 wax0;rcases step53 k (21) with a3|a3;exact p16 Q5 19 x u5 h.so g0x0 h.b0 a3 ie s um j d wax2 a9 cm n wax0;exact p17 Q2 22 a3 s l b8 g0x0 uv cm v1 b6 j d wax2 a9 u5 n wax0;rcases step53 r (22) with m|m;rcases splitGap53 y8 (by decide) (10) with s|s;exact vd9 Qb 3 s v0 l u3 h.b0 hg h.so v3 x wax0;exact vd9 Qb 4 l x v0 h.so h.b0 hg s ie m wax0;exact p17 Q2 23 j l v4 h.so u5 la y6 h.b0 hg v1 un m d wax2 a9 av wax0
   ·obtain ⟨o,a1,a9,_⟩:=mixCell
    rcases h.vCases with j|⟨j,t,c2,c1,c7,d9⟩;rcases h.mains60 high with ⟨m,b6⟩|⟨m,b6,b8,b9⟩|⟨m,b6,b8,b9⟩|⟨m,b6,b8,b9,c3⟩|⟨m,b6,b8,b9,c3⟩;exact p17 Q2 24 b6 u9 v3 j lm g0x0 ie v4 u5 cm av wax1 wax2 a9 l wax0;rcases step53 p (53) with s|s;exact p17 Q2 25 b9 x v3 b6 u3 l g0x0 cm m ut wax1 wax2 a9 s n wax0;rcases step53 e (0) with a3|a3;exact p17 Q2 26 b9 v1 b6 a3 v0 l g0x0 cm ie m ut wax1 wax2 a9 n wax0;rcases step53 k (26) with a5|a5;exact p17 Q2 27 a5 lm u9 l a3 g0x0 av s cm m v3 wax1 wax2 a9 n wax0;exact p17 Q2 28 b9 j b8 a5 v0 l g0x0 cm a3 m ut wax1 wax2 a9 n wax0;exact p17 Q2 29 b9 l cm v0 g0x0 u3 b6 lm m ut wax1 wax2 a9 j n wax0;exact p17 Q2 30 b9 x b6 l ie g0x0 lm cm v5 m ut wax1 wax2 a9 n wax0;exact p17 Q2 31 b9 x cm v5 l g0x0 ie b6 lm m ut wax1 wax2 a9 n wax0;rcases h.mains60 high with ⟨m,b6⟩|⟨m,b6,b8,b9⟩|⟨m,b6,b8,b9⟩|⟨m,b6,b8,b9,c3⟩|⟨m,b6,b8,b9,c3⟩;exact vd1 Q7 1 m c7;exact p17 Q4 0 b9 j u9 v3 l g0x0 cm u3 uv c7 wax1 wax2 a9 t n wax0;exact vd6 Q8 6 u9 v1 j u3 b8 t;exact vd6 Q8 7 j ie b6 u9 t;exact vd6 Q8 8 j b6 ie u9 t
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,t⟩|⟨j,t,c2,c1⟩|⟨j,t,c2,c1⟩|⟨j,t,c2,c1,c7⟩|⟨j,t,c2,c1,c7⟩;exact p17 Q4 1 t u9 v3 w3 ie g0x0 lm cm x v4 av d y7 a1 l wax0;exact p17 Q4 2 c1 x u3 l lm t g0x0 cm j ut d y7 a1 u9 n wax0;exact p17 Q4 3 c1 v3 cm high.w5 u9 g0x0 u3 v1 j ut d y7 a1 l n wax0;exact p17 Q4 4 c1 x cm l ie t g0x0 v5 lm j ut d y7 a1 n wax0;exact p17 Q4 5 c1 cm v5 t l g0x0 x lm j ut d y7 a1 ie n wax0
    ·obtain ⟨o,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,t⟩|⟨j,t,c2,c1⟩|⟨j,t,c2,c1⟩|⟨j,t,c2,c1,c7⟩|⟨j,t,c2,c1,c7⟩;exact p17 Q4 6 t av v3 u9 ie g0x0 cm l lm v4 un d wax1 a1 w3 ge8;exact p17 Q4 7 c1 l u9 t lm x g0x0 cm u3 j ut d wax1 a1 n ge8;exact p17 Q4 8 c1 u3 cm high.w5 v3 g0x0 u9 v1 j ut d wax1 a1 l n ge8;exact p17 Q4 9 c1 lm v5 l ie t g0x0 x cm j ut d wax1 a1 n ge8;exact p17 Q4 10 c1 x cm t v5 g0x0 l lm j ut d wax1 a1 ie n ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with o|⟨o,a1⟩|o;exact p17 Q4 11 x l la g0x1 v0 o h.b0 v5 h.so u5 av v4 d y y2 n g0x0;exact p17 Q4 12 h.so v0 av g0x1 l la h.b0 u5 g0x0 v5 v4 x a1 y y2 n o;rcases h.vCases with j|⟨j,t,c2,c1,c7,d9⟩;rcases h.fix with m|⟨m,b6,b8⟩;rcases h.mains60 high with ⟨s,b2⟩|⟨s,b2,b4,b1⟩|⟨s,b2,b4,b1⟩|⟨s,b2,b4,b1,d6⟩|⟨s,b2,b4,b1,d6⟩;exact vd1 Q7 1 s m;rcases splitGap53 y8 (by decide) (20) with a3|a3;exact vd6 Q8 9 u3 v3 v0 a3 g0x0 lm x;rcases step53 r (42) with a5|a5;exact vd5 Qg 0 l b2 v0 a3 a5 g0x0;rcases step53 e (0) with b5|b5;rcases splitGap53 y8 (by decide) (21) with b7|b7;exact vd2 Qd 1 a5 b7 b5;exact p17 Q4 13 b1 l g0x0 g0x1 b7 v1 b5 ie m ut d y y2 b2 n o;rcases step53 k (45) with b7|b7;exact p17 Q4 14 l a5 g0x1 v3 b5 b7 g0x0 b4 u5 m ut d y y2 n o;exact p17 Q4 15 b1 l v0 g0x1 v1 g0x0 j b7 a5 m ut d y y2 n b4;rcases step53 i (0) with a3|a3;rcases step53 k (45) with a5|a5;exact vd8 Qa 4 l g0x0 lm a3 j b2 a5 o;exact p17 Q4 16 b1 g0x1 g0x0 v0 a5 j u3 lm m ut d y y2 v1 n l;exact vd3 Q3 22 a3 j u3 b2;exact p17 Q4 17 b1 x g0x0 v5 ie lm g0x1 l m ut d y y2 b2 n o;exact p17 Q4 18 b1 g0x1 l g0x0 lm x ie b2 v5 m ut d y y2 n o;rcases h.cash67 with s|⟨s,b2⟩;exact vd1 Q7 1 m s;exact p17 Q4 19 b8 g0x1 v4 ie l j g0x0 b2 lm u9 av d y y2 v1 o;rcases h.mains60 high with ⟨m,b6⟩|⟨m,b6,b8,b9⟩|⟨m,b6,b8,b9⟩|⟨m,b6,b8,b9,c3⟩|⟨m,b6,b8,b9,c3⟩;exact vd1 Q7 1 m c7;exact p17 Q4 20 b9 j g0x1 u9 l v3 g0x0 u3 uv c7 d y y2 t n o;exact vd6 Q8 10 b8 u9 j u3 v1 t;exact vd6 Q8 8 j b6 ie u9 t;exact vd6 Q8 11 ie b6 j u9 t
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with o|⟨o,a1,a9⟩|o;exact p17 Q4 21 x g0x1 la o v0 l h.b0 v5 h.so u5 av v4 d y y2 n g0x0;rcases splitGap53 h.modT (by decide) (0) with j|j;rcases h.vCases with m|⟨m,b6,b8,b9,c3,d4⟩;rcases h.uCases with s|⟨s,b2,b4,b1,d6⟩;exact p17 Q4 22 u5 g0x1 h.so x s l la h.b0 v5 g0x0 av j a1 y y2 n o;exact p17 Q4 23 g0x1 v1 b4 l h.so u5 m g0x0 h.b0 um j a1 y y2 u3 n o;exact p17 Q4 24 av g0x0 v1 u5 uv l u9 u3 cm m j a1 y y2 n o;exact p17 Q4 25 j g0x1 x av la l u9 h.b0 v4 g0x0 un u5 a1 y y2 v5 o;exact p17 Q4 26 o g0x0 u5 lm l ie w3 cm u9 av v4 d y y2 u3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases splitGap53 h.modT (by decide) (0) with o|o;exact p17 Q4 27 av l v1 u9 g0x1 lm h.b0 u3 h.so u5 o d y y2 uv n g0x0;exact p17 Q4 28 av l la o u9 g0x1 lm h.b0 v1 h.so u5 v4 un d y y2 g0x0
