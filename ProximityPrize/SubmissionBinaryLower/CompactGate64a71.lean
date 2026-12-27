import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex428a0n0R
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x4fd1139b2a22060e8f4b07
def w1:_I:=0xd3c58e2bcb9bc82
def w2:_I:=0x78e421173e713ca
def w3:_I:=0xef28458a3776138
def w4:_I:=0x52c9c60ccca2c38
def w5:_I:=0x3cbf3486f213b
def w6:_I:=24417714
def w7:_I:=0x135832777e2e96e14
def w8:_I:=5997789
def w9:_I:=10577748
def wa:_I:=7925220
def wb:_I:=0x769eee1bf6246f8adaaf7
def wc:_I:=0x35f2f79342667f4a3daea3
def wd:_I:=0x1a9b06890e0b575a2fc3ad
def we:_I:=92300800
def wf:_I:=0xef733ad17e66122bade115
def wg:_I:=0x70f67645b7d4
def wh:_I:=520028178567196
def wi:_I:=37235037978033
def wj:_I:=525828218016420
def wk:_I:=8139238
def wl:_I:=1999263
def wm:_I:=3525916
def wn:_I:=2641740
def wo:_I:=138451200
def wp:_I:=0x20c20c0bbfe14cac0089
def wq:_I:=0x2348ce3f6cf15e3d5334000
def wr:_I:=0x17b6d5dd9f8545a7a5800
def ws:_I:=587182646959143
def wt:_I:=0x2c524941cdf3f991713c000
def wu:_I:=93484544
def wv:_I:=0x814fc94dff92000
def ww:_I:=0xca0caa89df542000
def wx:_I:=0x12ba2455eb59356840a7
def wy:_I:=0xc5155a37fb27a50585e
def wz:_I:=0x163dcca53e26d4ea0900e5
def wA:_I:=0xa1d8e6b9c7337ddeb90be9
def wB:_I:=0x25c27fc095cb61a8d86b
def wC:_I:=6229424303822848
def wD:_I:=18460160
def wE:_I:=0x58ae37c91f054
def wF:_I:=46150400
def wG:_I:=0x4cf56459906600
def wH:_I:=0x382e6d01c20ba038c1f5
def wI:_I:=0x71477f41c16224fa8941
def wJ:_I:=0x24f400ea7f176ef1091a
def wK:_I:=0x624624233fa3e604019b
def wL:_I:=493636650
def wM:_I:=0x20a62f43814c68ce2e98276646e47c
def wN:_I:=0x804435a2b9f22f3fc38f1fa6eca1b
def wO:_I:=0x7a174dcdf51774a711a763c17e9
def wP:_I:=0x259e0bd97d9ec1764918dc36d1c4c1
def wQ:_I:=0x6603737e85321e03d12aaa2
def wR:_I:=0x5762d248b97e9a00
def wS:_I:=0xcd390b9981100
def wT:_I:=7817424307238400
def wU:_I:=372611545638780
def wV:_I:=0x65985fa2b913
def wW:_I:=0x59ab6c47177ec
def wX:_I:=0x46919c7ed9e2bc7aa668000
def wY:_I:=164545550
def wZ:_I:=0x16e45e969df465df534f62b447bb
def w00:_I:=0x301149066ab198338dbf8
def w01:_I:=0x61f28dca83e53a6a8bc87632d4ad74
def w02:_I:=0x180cca0e82dd68dbf4aad5ef4c5e51
def w03:_I:=0x70da238c78dc4462db4a94a4754e43
def w04:_I:=0x2d29fdc1d32078a06a8000
def w05:_I:=0xf0c35275abe8f72ffb80
def w06:_I:=0x1320a5a7b8f965a0b737ffe6
def w07:_I:=0x6421e57455475
def w08:_I:=0x267ab22cc83300
def w09:_I:=0x63170538593e00
def w0a:_I:=0x366c76b7bd182ed077d703d79108000
def w0b:_I:=11076096
def w0c:_I:=276902400
def w0d:_I:=0x1416c6153584370a5d00
def w0e:_I:=7220636526060032
def w0f:_I:=0xd3b4d57c8da8356ff338000
def w0g:_I:=938090916868608
def w0h:_I:=0x17388492a96d4e003321b68bc30000
def w0i:_I:=0x24484f2528bac9e04fe4ad3a60b0000
def w0j:_I:=3692032
def w0k:_I:=0x1f639581239e960031500
def w0l:_I:=0x69da6abe46d41ab7f99c000
def w0m:_I:=0x16aac6345bb53b5e
def w0n:_I:=0x2cd78d09ea6623a8
def w0o:_I:=0xf85d522665e84a8
def w0p:_I:=0x27b50aa8362d3586
def w0q:_I:=0xb63d9d94d63b1
def w0r:_I:=0x2d249f76103bae58ff280
def w0s:_I:=1846016
def w0t:_I:=0x32fa641797e11c00
def w0u:_I:=0x9033db134014c89aa93e8
def w0v:_I:=0x1554acb67f342ad8bfc39c82e4f4800
def w0w:_I:=0x5e2ac0836adbc20093f00
def w0x:_I:=0x877df945796169e13f8000
def w0y:_I:=0xc28d95569de38c00
def w0z:_I:=0x3c44523fa08ca51f1700
def w0A:_I:=0x37bd5b3b080748750c195b38bfa59e0
def w0B:_I:=0x12242792945d64f027f2569d3058000
def w0C:_I:=0x3a0897667a8bc4a3c
def w0D:_I:=-0x8d28e1bb0e849
def w0E:_I:=0x45ea6330c1d200
def w0F:_I:=-32307591
def w0G:_I:=0x25e25ff9d9dfc6000
def w0H:_I:=0x5351b7ccaca200
def w0I:_I:=0x72a9d84125d58600
def w0J:_I:=-0x41686117550cb87e
def w0K:_I:=0x1e186a4eb57d1ee5ff700
def w0L:_I:=0x6146caab4ef1c600
def w0M:_I:=0xa73811b11815d95f244c11aa3ef0da0
def w0N:_I:=0x6cd8ed6f7a305da0efae07af2210000
def w0O:_I:=0x9ac193bbf174b70a
def w0P:_I:=0x1bdead9d8403a43a860cad9c5fd2cf0
def w0Q:_I:=0x58dfb2fc73e00
def w0R:_I:=621019242731300
def w0S:_I:=0xa9534a0f3475
def w0T:_I:=0x957309cbd1d34
def w0U:_I:=0x45a98db7fc47ea00996523a3490000
def w0V:_I:=0x741a96dd4f228600ffa890bacf0000
def w0W:_I:=246818325
def w0X:_I:=312696972289536
def w0Y:_I:=0x93cd07a48908c
def w0Z:_I:=-0x146ea5597d6e4ed3392c078
def w10:_I:=0x18f156207d2aa1e48cc7723
def w11:_I:=0x40a7e4a6ffc9000
def w12:_I:=0x2868eee85fdda000
def w13:_I:=55380480
def w14:_I:=0x10576059c8e0068d31980
def w15:_I:=0x5a493eec20775cb1fe500
def w16:_I:=0xa6e3291738cc3
def w17:_I:=0x4021d39ff85500
def w18:_I:=0x1694fee0e9903c50354000
def w19:_I:=109577216
def w1a:_I:=0x2cd7059fe46f00
def w1b:_I:=0x8e32b7fa5300
def w1c:_I:=0x13c0f9940f3ed51755afeb17b806c00
def w1d:_I:=0x5ab4c5dce5d2f8b0c7bbb111f1b8000
def w1e:_I:=0x99052d3dc7cb2d05b9bfff3
def w1f:_I:=82272775
def w1g:_I:=0x4819ed89a00a644d549f4
def w1h:_I:=0xf81379b974e553ddbb00
def w1i:_I:=0xe1d1f4c91fa25b22148000
def w1j:_I:=0xb8a99cf408706000
def w1k:_I:=0x3106210d5aa013a794c80
def w1l:_I:=0xba3b24479bb40
def w1m:_I:=0x48b46ebcb50f382adf2c000
def w1n:_I:=0x3301b9bf42990f01e895551
def w1o:_I:=0x2c4341bd91b000
def w1p:_I:=0x25e52126a39c3a077da241b4e85ec00
def w1q:_I:=0x1066f9577ed21a2120ec0000
def w1r:_I:=609185280
def w1s:_I:=0xa0b630a9ac21b852e80
def w1t:_I:=-0xa28b29d4c9c8dd266677
def w1u:_I:=0x6471de6a0b951333d100
def w1v:_I:=0x16ccd0f52665ba11ed900
def w1w:_I:=0x116b2c82728246a493c7ec81bbe3c160
def w1x:_I:=0xa33eec51867e0c06e8f8c4ff62766c
def w1y:_I:=0x262748505c97547435844f2c778d
def w1z:_I:=0xbc163b3f7419c74f6d7c4d1218d7c5
def w1A:_I:=302817024
def w1B:_I:=164365824
def w1C:_I:=0x98ef2c46c7a35400
def w1D:_I:=0x2781f3281e7daa2eab5fd62f700d800
def w1E:_I:=-0xa3b8597f37b67b87d64ad72cdcc584
def w1F:_I:=0x281550c2da1baec3ed1cb9e429f287
def w1G:_I:=0x539c08d88c0aecaf922608d51f786d0
def w1H:_I:=0x47a3059dc778fa52c2ca000
def w1I:_I:=0x12e54535c4195b10de314000
def w1J:_I:=0x2114415b762248597e00c000
def w1K:_I:=0xa159014050f72b4dc1a4000
def w1L:_I:=422216192
def w1M:_I:=0x3afb8b7b8d54d7c00
def w1N:_I:=0x183ef5be9feb6000
def w1O:_I:=0x1f46bede42d2a3400
def w1P:_I:=8211848748297216
def w1Q:_I:=0xb9c424954b6a7001990db45e18000
def w1R:_I:=0x79ad3fbd3b63aa0ed646e564aa04000
def w1S:_I:=0xcc8813a60c121b731ec0000
def w1T:_I:=410999296
def w1U:_I:=0x60b8fc5576e8f2664
def w1V:_I:=0x25c74a57438362f2
def w1W:_I:=0x4abc95bb3154e618
def w1X:_I:=0x19df0de3fff2dd18
def w1Y:_I:=0x422dbc6dafa0ae8a
def w1Z:_I:=5343353414329895
def w20:_I:=0x2560757a484b1c000
def w21:_I:=0x1808a4833558cc19c6dfc
def w22:_I:=0x8dc4d761a40fc0
def w23:_I:=0xaf90a1207e4b8f4ccc998fe64bd600
def w24:_I:=0x522b4c951ce5ffe02ae70f3539f6800
def w25:_I:=0x2d60efc6a67a8d5010a4800
def w26:_I:=0x245a375e5a879c156f96000
def w27:_I:=0x1fe11417899fa961315d552a
def w28:_I:=0x2511aa68bceb62db6456d3
def w29:_I:=0x10dbed5e04c007c7334692f
def w2a:_I:=0x850720ad4638b4c2eed261
def w2b:_I:=17276416
def w2c:_I:=692256000
def w2d:_I:=0x4ce83b2a9720a800
def w2e:_I:=0x229fcd6dc19512000
def w2f:_I:=0x123d46001ecd55200
def w2g:_I:=-0x1e7a17d7e5d5a97733365
def w2h:_I:=0xef257354c2500
def w2i:_I:=0x8add87aa750e00
def w2j:_I:=0x4abbb40a7cb900
def w2k:_I:=0xb06c073d20b6d732a004000
def w2l:_I:=0xd6e910d9566aeef8485e000
def w2m:_I:=0x6d0ea61b0f96d4404ec2000
def w2n:_I:=328731648
def w2o:_I:=27690240
def w2p:_I:=-96922773
def w2q:_I:=296546304
def w2r:_I:=0x15b7cc19d6586e000
def w2s:_I:=966697080269312
def w2t:_I:=0xa90168691b1000
def w2u:_I:=-0x3d4bf00c784aec79ab84168
def w2v:_I:=0x160d80e7a416dae654008000
def w2w:_I:=0x137e8bda45caedf5a6b99800
def w2x:_I:=0x2e097ec4aa14df800
def w2y:_I:=0xc453ecc3f7a1862d9c00
def w2z:_I:=0x318b829c2c9f00
def w2A:_I:=9356394026718208
def w2B:_I:=80700364979297280
def w2C:_I:=0xb5698bb9cba5f1618f776223e370000
def w2D:_I:=0x5fa33c469cdefc239417ff7e
def w2E:_I:=0x6f34ff3a36c228922d0479
def w2F:_I:=0x3293c81a0e40175599d3b8d
def w2G:_I:=0x8822cf53f36fa7f031ed800
def w2H:_I:=0x2a575de5b5ee711663d8000
def w2I:_I:=0x1e40b03c0f2e581e944ec000
def w2J:_I:=201878016
def w2K:_I:=501975552
def w2L:_I:=923008
def w2M:_I:=217970688
def w2N:_I:=844432384
def w2O:_I:=889638912
def w2P:_I:=0x1b4ee1b6b9f790200
def w2Q:_I:=0x3f23f54b15ca4a000
def w2R:_I:=0xa16dc084ff072da8eed00
def w2S:_I:=0x26cb926e1e9200
def w2T:_I:=-0x2c1cc68a74896d
def w2U:_I:=0x50c5eae9db494
def w2V:_I:=0x633bb74098b27b
def w2W:_I:=-0x1eb290c7da723729782e0858696508c
def w2X:_I:=0x383d8b2d748e8218defb800
def w2Y:_I:=0x30bfd49f4773e4270e24000
def w2Z:_I:=0x648fd46f42827baa5037800
def w30:_I:=0x4ad40261777fe5ada656569
def w31:_I:=0x856e906ab350c653d5d4000
def w32:_I:=114452992
def w33:_I:=225213952
def w34:_I:=186969088
def w35:_I:=46742272
def w36:_I:=5538048
def w37:_I:=230752000
def w38:_I:=0xd60b49c4e7e7d800
def w39:_I:=0x62bd8d1f5b472400
def w3a:_I:=0xf587f96e35c4a800
def w3b:_I:=0x1553326919a78e400
def w3c:_I:=0x1062876da2c7bce00
def w3d:_I:=-0xc4392345ff26297a
def w3e:_I:=0x20edfee378ef637477800
def w3f:_I:=0x2f6dabbb3f0a8b4f4b000
def w3g:_I:=0x720014c9bffca259a3d00
def w3h:_I:=0x24cfbc64be6e49288d400
def w3i:_I:=0x349e8b845c1f757e8ff00
def w3j:_I:=0x36accacc18ecf656b9b
def w3k:_I:=0x1590fd671772a80a14404
def w3l:_I:=0x5f9184a3f1f400
def w3m:_I:=469045458434304
def w3n:_I:=0x6b31554c91ae40
def w3o:_I:=0x7685d9785b78fe8c021f828e5028800
def w3p:_I:=0x9711f74978f6650aff094214ca1d800
def w3q:_I:=0x20eb1e3617ae2ade665ccafb2e38200
def w3r:_I:=0x71af6373ead4ae1678e6c51eb91c400
def w3s:_I:=0x3b42ecbc2dbc7f46010fc1472814400
def w3t:_I:=0x8bda862edaad2964c1e31f11351d000
def w3u:_I:=0x117b50c5db55a52c983c63e226a3a000
def w3v:_I:=-0x19461833add0a4845f901e0
def w3w:_I:=-55389724
def w3x:_I:=107209728
def w3y:_I:=343358976
def w3z:_I:=72656896
def w3A:_I:=130404864
def w3B:_I:=54788608
def w3C:_I:=2468183250
def w3D:_I:=29988945
def w3E:_I:=52888740
def w3F:_I:=39626100
def w3G:_I:=822727750
def w3H:_I:=40696190
def w3I:_I:=9996315
def w3J:_I:=17629580
def w3K:_I:=13208700
def w3L:_I:=5199979
def w3M:_I:=0x1222af50064bad732c
def w3N:_I:=0x7155df05ca8a28d6
def w3O:_I:=0x4d9d29abffd89748
def w3P:_I:=0xc68935490ee20b9e
def w3Q:_I:=0x38f3413e82f275
def w3R:_I:=0xe6b8b17fc561f800
def w3S:_I:=0x793accb91f98e000
def w3T:_I:=0x7dbfdcd6c17582
def w3U:_I:=0x4d503da2ece782c00
def w3V:_I:=0x5dd43c9ac877e9c00
def w3W:_I:=0xe40029937ff944b347a00
def w3X:_I:=0x4b3d09c4c5b8cd3efe980
def w3Y:_I:=0x7051c2139bce00
def w3Z:_I:=8786095109109312
def w40:_I:=87254728333079040
def w41:_I:=0x2ba1813ae4f200
def w42:_I:=0xdfd078627cea0e
def w43:_I:=0x4f83a636e91a00
def w44:_I:=0x1f71e852601f1a0b4261160234e8800
def w45:_I:=0x7275d8f115c5fd5ca08ced8566a7
def w46:_I:=-0x33299bf7c169069a72f7633e04fdb94
def w47:_I:=0x1abb22ac3142f0c523b9b611ea511700
def w48:_I:=0xcd2b85da25ea657fcf39a9492dfcf00
def w49:_I:=0x18fea04c7499596e8b6ac418162d800
def w4a:_I:=0x7506b7fe830331bc5068000
def w4b:_I:=0x2ce59b0747b32368309a33f
def w4c:_I:=0x10180aa8a9ffae2d2eac000
def w4d:_I:=0x16b8629af894c18d65bdc000
def w4e:_I:=0x334927a249d816570f1e98
def w4f:_I:=0x1e5b3c098ade88e4997e1800
def w4g:_I:=0x1a7c896b83e18cd5fd064000
def w4h:_I:=0x10dd68a338d45f91a929556b
def w4i:_I:=35736576
def w4j:_I:=204245504
def w4k:_I:=36920320
def w4l:_I:=203061760
def w4m:_I:=122088570
def w4n:_I:=207937536
def w4o:_I:=406123520
def w4p:_I:=718762496
def w4q:_I:=79035997
def w4r:_I:=0xe035c13193feb248
def w4s:_I:=0x351e51294e5bdc00
def w4t:_I:=0x11229f8ffe73c3400
def w4u:_I:=0x3ccc3eab11571bc00
def w4v:_I:=0x1f6ff735b05d608
def w4w:_I:=0xe70ce198d5269400
def w4x:_I:=0x2bb67f5e98b545cce
def w4y:_I:=0x7d38bc074ca99f8a
def w4z:_I:=0x62c9fcaa6ace2a5d66800
def w4A:_I:=0x38a4d4c11874a91c1d000
def w4B:_I:=0x9279e868673f9f5dcd400
def w4C:_I:=0xf0566d201577f901c4bd8
def w4D:_I:=0x5da2b5ad98be0b094343
def w4E:_I:=0xbccc7ec2ecf8e84c3a17
def w4F:_I:=0x3d96ac317e7c6391b9d6
def w4G:_I:=0xa3ca3c3abf667f5c02ad
def w4H:_I:=0x9cf1eb85b218ee00f6900
def w4I:_I:=0xdab32b3063b3d95ae6c
def w4J:_I:=0x550fb46dc8d640
def w4K:_I:=335115341802297
def w4L:_I:=0x351c139263be0e
def w4M:_I:=0x339a402f5c2e04e5b7b28f50f5d800
def w4N:_I:=0x344185875786d3edbb57c58533ab4420
def w4O:_I:=0x1e9bcc4f4937a2414baea4efe276344
def w4P:_I:=0x783ff2488e530c4bc7562dac7dd795
def w4Q:_I:=0x23442b1be5c4d55ee4874e7364a874f
def w4R:_I:=0x2203ca32d62f1d424ae66266baa50000
def w4S:_I:=0x22d4c6dbfe23f5004cb291d1a48000
def w4T:_I:=0x7a56bc81223407d73d4cbfbc4f05380
def w4U:_I:=0x7f519c0d2f77dda04664000
def w4V:_I:=0x42b965efba747ebe1b02af
def w4W:_I:=0x56a9a72783e26aa7d514000
def w4X:_I:=0xb4a7f7074c81e281aa000
def w4Y:_I:=0x43befca2bcb0b4f09fc000
def w4Z:_I:=0x7cb6aea271d52976bfe53af
def w50:_I:=0xda1d4c361f2da8809d84000
def w51:_I:=0xdcfef7354c92d1851ef0800
def w52:_I:=0x3114e25f8f36c801695dda8
def w53:_I:=-0x1066f9577ed21a2120ec0000
def w54:_I:=0x4ebdf9b723cc48bb9f84000
def w55:_I:=0x14ade5fb8ebd7e2dc7c64000
def w56:_I:=0x3067dd2f4a45a0014d7a8000
def w57:_I:=0x1208701d335e971c6188c000
def w58:_I:=0xf1da715ea9430c0b936000d
def w59:_I:=0x2e5badf570984bd4afc55800
def w5a:_I:=158616576
def w5b:_I:=227059968
def w5c:_I:=17993367
def w5d:_I:=8046336
def w5e:_I:=101530880
def w5f:_I:=92892672
def w5g:_I:=547886080
def w5h:_I:=461504000
def w5i:_I:=20799916
def w5j:_I:=260288256
def w5k:_I:=284004864
def w5l:_I:=493689344
def w5m:_I:=1162990080
def w5n:_I:=441860096
def w5o:_I:=311721451
def w5p:_I:=1218370560
def w5q:_I:=83084586
def w5r:_I:=0x1baa38baa96f7bc00
def w5s:_I:=0x16efa760baf8b2c00
def w5t:_I:=0x59ca596e72abe000
def w5u:_I:=0x68c33be82b37ac00
def w5v:_I:=0x3f24d2d854f77400
def w5w:_I:=0x176a012d7db290400
def w5x:_I:=0x20e9d9b51e6d0c00
def w5y:_I:=0x2053f2537fe4800
def w5z:_I:=0xc541bdd5501b8c00
def w5A:_I:=0xe9c10a17875e9400
def w5B:_I:=0x481d4e7607e81400
def w5C:_I:=0xb4127d813d457800
def w5D:_I:=0x9495cdd7ef68a800
def w5E:_I:=0x1504e5f207a1498f6
def w5F:_I:=0x2b526a4ca7f73bc00
def w5G:_I:=0x157fd88c371809200
def w5H:_I:=0x9a688c33cf6c7c00
def w5I:_I:=0x1e80910c1b5a5bc00
def w5J:_I:=0x3e8d7dbc85a546800
def w5K:_I:=0x23d513945bd2b9e00
def w5L:_I:=0x559404894a293c9eed980
def w5M:_I:=0xef3d81c97c78e4b21900
def w5N:_I:=0x505b1854d610dc29740
def w5O:_I:=0x89b6eaa75f81e80149500
def w5P:_I:=0x7a80d2880a5370050c000
def w5Q:_I:=0x1f026f372e9caa7bb7600
def w5R:_I:=0xa08236f91d45fa1ffd00
def w5S:_I:=0x17497c4807536bbaf80ca
def w5T:_I:=0xe8b2b13a1a600
def w5U:_I:=0x854f8c7aadd00
def w5V:_I:=4690454584343040
def w5W:_I:=5240628846826899
def w5X:_I:=0x2b219be26872db
def w5Y:_I:=0x5dc702a7941224
def w5Z:_I:=0x4bca424d4738740efb448369d0bd800
def w60:_I:=0x1101e5196b178ea1257331335d528000
def w61:_I:=0x5ce2124aa5b53800cc86da2f0c000
def w62:_I:=0x8c5ba84a21481da4e586da148b1bf50
def w63:_I:=0x2a9a9a3a2bafb3c72d37bd8b16ba00
def w64:_I:=0x9a50cbec171b7f1875a04a2c3539d00
def w65:_I:=0x85673e28ef2768c80aeccd271662000
def w66:_I:=0x3261670284ef889cd77458112a8a800
def w67:_I:=0x256a32aa468d0ae231fb8c6d22c7310
def w68:_I:=0x11db28fcb7377c12907cda6ac52a118
def w69:_I:=0x111691eed963dd81c62000
def w6a:_I:=0x132040add7cd2e81a65e800
def w6b:_I:=0x35942e0edd4209a938cd800
def w6c:_I:=0x19320893f626cb0fcadd800
def w6d:_I:=0x103ff18a6d26a1625a0c000
def w6e:_I:=0x422882b6ec4490b2fc018000
def w6f:_I:=-0x1327bb03e59769e605994708
def w6g:_I:=0x152baef2daf7388b31ec000
def w6h:_I:=0x357c1c2823e04a0ff10a000
def w6i:_I:=0x10b9674628ebae5c8fa5d800
def w6j:_I:=0xaddf8072ff44ca018890000
def w6k:_I:=0x173d9fdb21278171e63c000d
def w6l:_I:=0xcd249e892760595c3c7a60
def w6m:_I:=0x1add221b2acd5ddf090bc000
def w6n:_I:=0xa8b8a1885dab864a9cf2800
def w6o:_I:=0x222d23ddb2c7bb038c4000
def w6p:_I:=0x3f73e436c27b82651608b800
def w6q:_I:=0x2204d70c9a7b23672b974000
def w6r:_I:=0x42f8aaaae34acdf904508000
def w6s:_I:=623812608
def w6t:_I:=235247104
def w6u:_I:=148865024
def w6v:_I:=391214592
def w6w:_I:=51829248
def w6x:_I:=515700736
def w6y:_I:=436843520
def w6z:_I:=597614059
def w6A:_I:=605634048
def w6B:_I:=1985411072
def w6C:_I:=1060515328
def w6D:_I:=2435557376
def w6E:_I:=433068509
def w6F:_I:=16358891
def w6G:_I:=-0x63fdc8bbd4bc61f8
def w6H:_I:=0x3ddfbe3864329f82
def w6I:_I:=0x24289a3363aad7400
def w6J:_I:=0x30a36555a778e300
def w6K:_I:=0x22c61b2badc78000
def w6L:_I:=0x51eca5242de6b0600
def w6M:_I:=0xa876dcb036d3000
def w6N:_I:=0x72152c4d0366d200
def w6O:_I:=0xc1f7adf4ff5b000
def w6P:_I:=-0x14709e574a93f9a76
def w6Q:_I:=0x35cf402c5502648da4f00
def w6R:_I:=0x6b9e8058aa04c91b49e00
def w6S:_I:=0x96aacd9f115f9ccdb980
def w6T:_I:=0x4fbf2b43297da190b300
def w6U:_I:=-0x32cb7d127f0ec51c00053
def w6V:_I:=0xbdb6aeecfc2a2d3d2c00
def w6W:_I:=0x142db8109fe0e5b51dda00
def w6X:_I:=0x46463f9e117a1647e0b00
def w6Y:_I:=0x3df07171fc3edffc4809
def w6Z:_I:=7980880210271424
def w70:_I:=0x2fc8c251f8fa00
def w71:_I:=0xc62e0a70b27c00
def w72:_I:=26058081024128
def w73:_I:=0x3b3fcca84d400
def w74:_I:=0xbd98f54dc40
def w75:_I:=521161620482560
def w76:_I:=0x24f19408dc2800
def w77:_I:=0x67246ac9a4b040
def w78:_I:=0x87c760d03831c0
def w79:_I:=0x4e052e5358b680
def w7a:_I:=0xbe9fe795a635c
def w7b:_I:=0x31e1ff612172f4
def w7c:_I:=0x3925b5cb881ab
def w7d:_I:=0x32706ce7fd374c
def w7e:_I:=0x8acfd88709697d
def w7f:_I:=355243919895845
def w7g:_I:=-0x63170538593e00
def w7h:_I:=0xae27e24bf6b3c9017f7cd918368000
def w7i:_I:=0xa7b4d70cab508ae6b75b200bc4d800
def w7j:_I:=-0x997cd3e7443b13cf58e629ba0ef92bc
def w7k:_I:=0x62c4dfe44c3a2974ac6f97769821c00
def w7l:_I:=0x14e3792e76015a0c92ece5a58d01d00
def w7m:_I:=0x1bcc1dce3fe576317a3610c0fe5374
def w7n:_I:=0xd5dc771ad7de3726662683d35a23800
def w7o:_I:=0x4a01f0ebfd310dc1a44364c22506800
def w7p:_I:=0x1f2f7257f9f1add62a7dc735fb8f9900
def w7q:_I:=0x118609203c7c71e7be38ead6e7f13a00
def w7r:_I:=0x41d89542dd7c1ba31d9fba4f1016800
def w7s:_I:=0x1a345977f5c4c335f260d196f8ad86c
def w7t:_I:=0x3dbfede7b7b655a69b5eb7366aa6d0
def w7u:_I:=0xa35c12d29c9a7404ba962636d8466d0
def w7v:_I:=0xaeba689de471643491b800
def w7w:_I:=0x6873c63dcb9c8f9c0efc00
def w7x:_I:=0x422d3258d8556f311e3c400
def w7y:_I:=0x82379273d57e62b203b4800
def w7z:_I:=0x158c4b28616a35ff5ba5ea3
def w7A:_I:=0x3961f0f72aec30e225a7ffb2
def w7B:_I:=0x27b1e8075a8f8a04fd9a8000
def w7C:_I:=0x1e58ab42d559a799c2b23bb
def w7D:_I:=0xd0bb62da463e7da04e6000
def w7E:_I:=0x174e8130b623b43b6ab0000
def w7F:_I:=0x3054846d11554617581a000
def w7G:_I:=0xd9a59790d5b8cee11b64000
def w7H:_I:=0x1c3a3e9923f44b644290000
def w7I:_I:=0x5a53fb83a640f140d5000
def w7J:_I:=0xf5dfd629f9ad1a455df4000
def w7K:_I:=0x488c87daf1e844f5b3cc000
def w7L:_I:=0x2a2f7703f2c77de13878000
def w7M:_I:=0x9f656475b01e4ee5f6d2a9d2
def w7N:_I:=0x3721c2431a39233fd2014000
def w7O:_I:=0xb958540bb098ee48f5b21f
def w7P:_I:=0x544ba2d617c026e40060deb
def w7Q:_I:=0x29923a3625f1b87ceaa1be5
def w7R:_I:=0x6e4384863472467fa4028000
def w7S:_I:=-0x1fece25bd3fc5b2a0954cbb8
def w7T:_I:=-0x66293abf73278a201ddc258
def w7U:_I:=0x58a492839be7f322e278000
def w7V:_I:=0x1e0a15f2cba5a65a5088c000
def w7W:_I:=0x8f460b3b8ef1f4a58594000
def w7X:_I:=0x1bf0cf730089582c8392c00
def w7Y:_I:=0x85cb3a31475d72e47d2ec00
def w7Z:_I:=0x8a9e41316090a9cefef6000
def w80:_I:=0x329839e9aa7d1eb4fb7c0041
def w81:_I:=0x8337cabbf690d1090760000
def w82:_I:=0x534f77ac43ac925647b3e98
def w83:_I:=0x21a9d5e7d4975075654d4000
def w84:_I:=0x207d93c11efce1eec08aa800
def w85:_I:=0x1cb96cf093b016a629422800
def w86:_I:=0x67a34df22e395d900f5c168
def w87:_I:=0xca30c19d6e852422fc80f0
def w88:_I:=0x24cfa9c7ab6916010f0663e0
def w89:_I:=0xc4d3b019f1d9398d8b10000
def w8a:_I:=1480909950
def w8b:_I:=1015308800
def w8c:_I:=1031401472
def w8d:_I:=1034811904
def w8e:_I:=1299205527
def w8f:_I:=-422216192
def w8g:_I:=1165357568
def w8h:_I:=0x3a37f00248302600
def w8i:_I:=0x8855a55455b36600
def w8j:_I:=0xbd6bdfe1415ede000
def w8k:_I:=0x3c9d665c8fcc7000
def w8l:_I:=0x2bd431e46961bbc00
def w8m:_I:=0x50d1ddd0bfbb4000
def w8n:_I:=72795996022580224
def w8o:_I:=0x131de588d8f46a800
def w8p:_I:=0x1715339e810e0c000
def w8q:_I:=0x545a719b9e2326000
def w8r:_I:=0x537488219372b4400
def w8s:_I:=0x1d044bb33d45e251e
def w8t:_I:=0xe005554562cb9686
def w8u:_I:=0x5d0e0ec8a0ffa2400
def w8v:_I:=0x93587ac947126400
def w8w:_I:=0x3b223ac07c212ac00
def w8x:_I:=0x8cec244136c8d6000
def w8y:_I:=0x338e8df4ea279cc00
def w8z:_I:=0x2e99c4fb87ad56ae2
def w8A:_I:=0x75af5646bf71ac000
def w8B:_I:=0x31fee45dea5e30fc
def w8C:_I:=0x5dea8d05797f37a78
def w8D:_I:=0x6e583b92a40850c00
def w8E:_I:=0x22871f137f8fa7a00
def w8F:_I:=0x6a43d7eca3cbda000
def w8G:_I:=0xa8d1f0c73ef696000
def w8H:_I:=0x6b7f3abd13782da00
def w8I:_I:=0x4b72a342d90b696380f00
def w8J:_I:=0x4b46c895e08200e88aa80
def w8K:_I:=0xa9ee7e43495dfb5457000
def w8L:_I:=0x4292690e80f2170a58d00
def w8M:_I:=0x7c3032e94c8ca9d2b400
def w8N:_I:=0x39000a64dffe512cd1e80
def w8O:_I:=0x2d10347604067eb054e388
def w8P:_I:=0xe1b71d4e512a67bcfbc80
def w8Q:_I:=0x118e82108ca3a211bc9c9
def w8R:_I:=0x236657c48c6eab8e4ae45
def w8S:_I:=0xb8c404947b752ab52d82
def w8T:_I:=0x1eb5eb4b03e337e140807
def w8U:_I:=0x1d6d5c291164aca02e3b00
def w8V:_I:=0x5fe20e59ec0c72f9cb00
def w8W:_I:=0x2a8c2f9181b139415cb00
def w8X:_I:=0x6ccf3500a2e7b82a5ee00
def w8Y:_I:=0xc8e3bcd4172a2667a200
def w8Z:_I:=0x282d8c2a6b086e14ba0
def w90:_I:=0x795d70cde45a5a90d9000
def w91:_I:=0x244511aae0f7e80e1fa00
def w92:_I:=0x9be63c09dfeee065f300c
def w93:_I:=0xb4927dd840eeb963fca00
def w94:_I:=0x1136dd54ebf03d00292a00
def w95:_I:=0x264e0890bdb40f4fc9400
def w96:_I:=0x26c7ea6d87a86eef6b400
def w97:_I:=0x6646d795293c38074f77
def w98:_I:=0x1e23dffd76018a5e77000
def w99:_I:=0xa9b51467de08a07daa700
def w9a:_I:=0x15dc3418bd4beb1aa16b00
def w9b:_I:=0x7fd97bc96f90bbda4fd00
def w9c:_I:=0x7406a6684b300f9d9980c
def w9d:_I:=0xf7c1c5c7f0fb7ff12024
def w9e:_I:=0x123dc1b19a0b500bc9a00
def w9f:_I:=0xcc4ad8594915a6fedc00
def w9g:_I:=0x5b3343d49996e847b640
def w9h:_I:=0x23917e7abaf71481db500
def w9i:_I:=0x2db2ac690d80bde465400
def w9j:_I:=0x8f5a46f5eaee00
def w9k:_I:=0x9774970a235e40
def w9l:_I:=0x36d3c37ac78e00
def w9m:_I:=0xf9f5276605e600
def w9n:_I:=0x3f8aa28737674
def w9o:_I:=4680253607104764
def w9p:_I:=4732453962147780
def w9q:_I:=710719728501632
def w9r:_I:=0x2c598d9de5d000
def w9s:_I:=0x615b714b27d40
def w9t:_I:=0x377583fd744c00
def w9u:_I:=0xcb216d25b4660
def w9v:_I:=7643668096014016
def w9w:_I:=558525569670495
def w9x:_I:=6310659066312576
def w9y:_I:=0x385311116ff81d
def w9z:_I:=0x2eddf763211b200
def w9A:_I:=0xb00c6991e9a400
def w9B:_I:=0x86f0c566090a0e
def w9C:_I:=7449922816358619
def w9D:_I:=-0x6421e57455475
def w9E:_I:=0x9e35d513c3418
def w9F:_I:=0x68925d7d35492
def w9G:_I:=0x4a794bf342564c
def w9H:_I:=6972833470500736
def w9I:_I:=8309537018091632
def w9J:_I:=8756357473828028
def w9K:_I:=0xb356d88e2efd8
def w9L:_I:=-0xbe770a87a24fd61b5a8919c8371610
def w9M:_I:=0x29462037f551368ba64241bc1202a00
def w9N:_I:=0x82a0c0863f82f4bab0026f9a476fd00
def w9O:_I:=0x1468ac84e6e9118e2cf0a170d6630000
def w9P:_I:=0x125d7a95f8bafaf3fa35962987e085c
def w9Q:_I:=0x48265e2b88983a93de0081cde51af3
def w9R:_I:=0x44ad1bc3d9dd319df9ee281cd731
def w9S:_I:=0x1528e6aa56a94cd2891dfbded5feac9
def w9T:_I:=0x3b760a432f29094bccf0ff2b7cd600
def w9U:_I:=0x6b87feb67b4972ca9f2a0bcebc7d800
def w9V:_I:=0x4afbe0e55dcc0c4ba2404c484288800
def w9W:_I:=0xe8352dba9e450c01ff5121759e0000
def w9X:_I:=0x2e71092552da9c0066436d1786000
def w9Y:_I:=0x7a0b5192252dc38abf1f1de6165d800
def w9Z:_I:=0x23d7ff9229187b98dfb8ae9a3ed4800
def wa0:_I:=0x15c4fc497ed679202fef9b2306d0000
def wa1:_I:=0x5717de8c3c8b6136e2e79e88ab72c6e0
def wa2:_I:=0x1c587dd507d1edb73e6aa7559b898000
def wa3:_I:=0x3303a9d97a0763c228cdbd8fcec501c
def wa4:_I:=0xc86a93ce428a69d3a18fa174d1bca3
def wa5:_I:=0xbec46991cef4a6450b958bde55c1
def wa6:_I:=0x3ac6f283d4480e48d236d815a7c36d9
def wa7:_I:=0x38b0fbaa0fa3db6e7cd54eab37130000
def wa8:_I:=-0xffd00bd6c70d21043ed4f03618f49e4
def wa9:_I:=0x11fd7a4943981e2ed79b8420d6ff4700
def waa:_I:=0x193876d05954df66c768d0356a041e00
def wab:_I:=0xa1d8afa940b1b205e8ac95ebbf12b80
def wac:_I:=0x96d3c0e050f2d770a1b0ae661831f0
def wad:_I:=0x6f307738ff95d8c5e8d84303f94dd0
def wae:_I:=0x11bc65878f76e1adb7ebf4017ed17380
def waf:_I:=0x6bc08ee9b90e2603fdcc452f66fb4a0
def wag:_I:=0x3e9accee748561646605de3ef6f7200
def wah:_I:=0x1eb290c7da723729782e0858696508c
def wai:_I:=0x117d2f05c86d90188d5f367e7abc584
def waj:_I:=0x68d165dfd7130cd7c983465be2b61b0
def wak:_I:=0x87d74cf7e5c31d931711800
def wal:_I:=0x1b2b853bbf265d0a8ab8000
def wam:_I:=0xad9967610384cfa8995c000
def wan:_I:=0x261b6e1b8a2365c759dc000
def wao:_I:=0x11a4671fb678af1ea99a000
def wap:_I:=0x2805395a2e7f71b4b7d28000
def waq:_I:=0x32bb866cfeb6894b74896000
def war:_I:=0x5ff93b3be0a50054e250000
def was:_I:=0xdf6f7f77fdd5e7b077a8000
def wat:_I:=0x2ce4d4e041c0eae225514000
def wau:_I:=0x376289e4227a273d17c5a800
def wav:_I:=0xeef5eeb29e6911279c44000
def waw:_I:=0x7c3379d504994bb924e000
def wax:_I:=-0xf8d02cec085f72d39ba4438
def way:_I:=0x10728e905153afb335d75800
def waz:_I:=0xfad7f8057ad3ecfe01ea000
def waA:_I:=0x4d3e90a4774f1d55688e000
def waB:_I:=-0x7ac3e596f6b6330b0301168
def waC:_I:=0x118d34fbff774c0a377e000
def waD:_I:=0xc55bdbdd56f3a2ee10e0000
def waE:_I:=0x5b81711f101f88361744000
def waF:_I:=0x73e15b6eb3d97a499e56000
def waG:_I:=0x442927d0e9be44a831394000
def waH:_I:=0x2abbef7445e3953f137600
def waI:_I:=0x816cd4afbf868cf629800
def waJ:_I:=0x1a3f533d0beec2e9352c000
def waK:_I:=0x28e6c62210b94149434d4000
def waL:_I:=0x67f83f36c98f9fc8ce88800
def waM:_I:=0x1d30c269ca73ed89789c8000
def waN:_I:=0x4c30c438808d543446af88
def waO:_I:=0x23e58531c49d0816c7a59800
def waP:_I:=0x4e31c7932c4c5409c11c000
def waQ:_I:=0xa834ce5f2708c15599bc800
def waR:_I:=0x3d69ef4c40471a02c48c000
def waS:_I:=0x31f788fa085808a57e8c000
def waT:_I:=0xb5434726e07c53491b9c000
def waU:_I:=0xe45062e552118e74ca8000
def waV:_I:=-0x1e0a15f2cba5a65a5088c000
def waW:_I:=0x3283d911bace99e44575800d
def waX:_I:=0x12c4226b59a6e86a4c29800
def waY:_I:=0x34ed355f236a0d5bfcce000
def waZ:_I:=0x1ddebdd653cd2224f3888000
def wb0:_I:=0x321a4f433ff0b6f526878000
def wb1:_I:=0x1af588fb55b18a5e9cab4000
def wb2:_I:=0x5be208e1d853df339d928000
def wb3:_I:=0x49f122dabce910e9f0760075
def wb4:_I:=0xeb395f6646a475f13e005800
def wb5:_I:=0xac25d2e580c492a670f7ff16
def wb6:_I:=0x107c617ea6f4d6b85cf9e0000
def wb7:_I:=0x7715b8160fae9e0ef8cf8000
def wb8:_I:=0x3931befec587ce24ed95e000
def wb9:_I:=0x86b0d115d7196a3891ce9bd
def wba:_I:=0xc82c31cf2f5d7c3a51080d
def wbb:_I:=0x5b0a01c8800cf6cd4816b31
def wbc:_I:=0x1749a6d7f0dcbe32b6ea000
def wbd:_I:=0x64c6c67415dc9059f65c000
def wbe:_I:=0x10087c9589a0b0e97ee000d
def wbf:_I:=0x3d4bf00c784aec79ab84168
def wbg:_I:=0x4e1db5520d834000
def wbh:_I:=0x97c58c008d34dc00
def wbi:_I:=0x2885f1150bd22000
def wbj:_I:=0x1c82024cf2bd6ce00
def wbk:_I:=0x9605dace72259200
def wbl:_I:=0x65f4c82f2fc23800
def wbm:_I:=0x131c4eb5864e4100
def wbn:_I:=0x2d0302cd66833b500
def wbo:_I:=0x36941e2a84edc0500
def wbp:_I:=0x64b03094b9246400
def wbq:_I:=0xba0188641a13cf00
def wbr:_I:=0x2e97f3dcd2a222f00
def wbs:_I:=0x2d552a3c41003e900
def wbt:_I:=0xc446d6764d4e0d00
def wbu:_I:=0x522a709199d1f00
def wbv:_I:=-0x1145eb7b651d6117a
def wbw:_I:=0x2526917ab242c9800
def wbx:_I:=0x2b9b4e32efd3bbc00
def wby:_I:=0xf194be5fd164ee00
def wbz:_I:=-0x187be624bd49be87a
def wbA:_I:=0xe9951b4161ad00
def wbB:_I:=0x320e92f2e9ae300
def wbC:_I:=0x3aa895097b7f2400
def wbD:_I:=0xefd7b918090ac00
def wbE:_I:=0x332efdcadf377600
def wbF:_I:=0x1f6cdd9113a19aa00
def wbG:_I:=0xf0a562370d9ddc00
def wbH:_I:=0x1220428c6bb416e00
def wbI:_I:=0xf698abfa0b63c00
def wbJ:_I:=0x2d33db9cef163400
def wbK:_I:=0x17c9ea0148c4cc00
def wbL:_I:=0x2eb289f42aeb9c00
def wbM:_I:=0x1e39cedab528cbbff4
def wbN:_I:=0xbce473b45190eeba
def wbO:_I:=0x175aeeca7f6a87e78
def wbP:_I:=0x815b4573ffbe5178
def wbQ:_I:=0x14ae4ae246e2368b2
def wbR:_I:=0x5eeac212da3ec3
def wbS:_I:=0x13bb3ca776cf372000
def wbT:_I:=0x2f0721c1175533200
def wbU:_I:=0x3afb8b7b8d54d7c0
def wbV:_I:=78410483488155008
def wbW:_I:=0x1020c823c8a532fe80
def wbX:_I:=-0x3cfacd6c548dad3e2
def wbY:_I:=0x2a66c77e5242200
def wbZ:_I:=0x5a093ec09ea2bc00
def wc0:_I:=0xf9eb03414750d400
def wc1:_I:=0x1915b8130d31ec000
def wc2:_I:=0xa239a3031dff0c00
def wc3:_I:=0xa919257087959400
def wc4:_I:=0x205cb6135637f0c00
def wc5:_I:=87110077712078848
def wc6:_I:=0x29296b58b521587e
def wc7:_I:=0x7ac3fcb71ae25400
def wc8:_I:=-0x537488219372b4400
def wc9:_I:=0x89e4c48fe99f862e2
def wca:_I:=-0x2e097ec4aa14df800
def wcb:_I:=0x13a92e7e84719d400
def wcc:_I:=0x83237e1bca1fd166a
def wcd:_I:=-0xf8652daaf8cf27ca55dc
def wce:_I:=0x1cb6b1fd3c18158cbfadb
def wcf:_I:=0x7861a93ad5f47b97fdc0
def wcg:_I:=0x2965664dc42ee3463c00
def wch:_I:=-0x986277377d2c4f54000f9
def wci:_I:=0x6ecb37fd7ca0cc056000
def wcj:_I:=0x81f81a782f482b2a9b80
def wck:_I:=0x15f8e8a732889c3355b80
def wcl:_I:=0xbfc41cb3d818e5f3960
def wcm:_I:=0x263cad69c848fb3aaf20
def wcn:_I:=0x2e5ee7bf308087f739080
def wco:_I:=0xc20c04bbe7dd36109900
def wcp:_I:=0x2c5f4ccfe806076c1c000
def wcq:_I:=0x12d559b3e22bf399b7300
def wcr:_I:=0xb289a105e12a3412b600
def wcs:_I:=0x1e22291fd046528f8b80
def wct:_I:=0x7eb24a08965c800f46c0
def wcu:_I:=0x3c30d49d6afa3dcbfee00
def wcv:_I:=0x53e7aa7b0a7f8373a4600
def wcw:_I:=0x502365571076b921b2f00
def wcx:_I:=0x1912b8c9681c112368300
def wcy:_I:=0x1a39aea04635cc88f1200
def wcz:_I:=0x61dc1a4f113b3799bbc00
def wcA:_I:=0x1a768a753e880b1ce00
def wcB:_I:=0x53197ff6a88fecded804
def wcC:_I:=0x38c95d9a13e564367b2e5
def wcD:_I:=0x1480cc0c8958dc6085a2
def wcE:_I:=0x7dcb1a8d0ff8b784313a
def wcF:_I:=0xd6ecd16023c40e566d90e
def wcG:_I:=0x135b23739ed3a5fed682d
def wcH:_I:=0xacec324fccdb482f823f3
def wcI:_I:=0x5012d9e21b38cff1733af
def wcJ:_I:=-0xd124bafa6a924
def wcK:_I:=0x5ecc7aa6e200
def wcL:_I:=7214534735239328
def wcM:_I:=6992962048594284
def wcN:_I:=0x669c85ccc0880
def wcO:_I:=0xcb8a6e6387800
def wcP:_I:=5284643822632287
def wcQ:_I:=0x69d5e6da14800
def wcR:_I:=0x636324bf6c900
def wcS:_I:=5472197015066880
def wcT:_I:=6253939445790720
def wcU:_I:=0xc2b6e2964fa8
def wcV:_I:=567651689385816
def wcW:_I:=0x2afc31a2a26f20
def wcX:_I:=0xbe79036ef5ae0
def wcY:_I:=0x5055526dff460
def wcZ:_I:=5807398359936416
def wd0:_I:=0x7ce3b92b81ca0
def wd1:_I:=0x985d5ecc1b1a0
def wd2:_I:=0xb05aa7f3a5c00
def wd3:_I:=0x3a327b5660a840
def wd4:_I:=8807739704387145
def wd5:_I:=0x69e70ee15c56c
def wd6:_I:=7800422678507940
def wd7:_I:=7887423270246300
def wd8:_I:=0xb10d06f646c00
def wd9:_I:=4682103277156404
def wda:_I:=9981787971297280
def wdb:_I:=0x48232e10ab1e00
def wdc:_I:=0x29de22004a0b5a
def wdd:_I:=986833919691430
def wde:_I:=4983014717210458
def wdf:_I:=0x582f17dac178c0
def wdg:_I:=6282545609191424
def wdh:_I:=0xa0fb6679512acd
def wdi:_I:=0x2d15524b3b7f40
def wdj:_I:=0x920db6fca868c0
def wdk:_I:=0x334e42e6604400
def wdl:_I:=0x5c224fefdeca00
def wdm:_I:=0x43e1e89561de00
def wdn:_I:=0xe9a46cba1c511
def wdo:_I:=0x600df38199844c
def wdp:_I:=0xa42d487b431a6
def wdq:_I:=0xc1cf62841d8fc
def wdr:_I:=0x573138dbe0ea3
def wds:_I:=0xc7aafb7769fd44
def wdt:_I:=0xa774f3fe0f1504
def wdu:_I:=0x59c8f513287700
def wdv:_I:=869426939823820
def wdw:_I:=0xed0e347bafd7
def wdx:_I:=0xdaffa364e7ac8c
def wdy:_I:=0x7c6c60fb08a00
def wdz:_I:=0x77ba9ea412221
def wdA:_I:=0xd13aa7508c27c
def wdB:_I:=0x7e69a1df3e4e6c
def wdC:_I:=0x68a06275150300
def wdD:_I:=0xa9f2683264a7fa
def wdE:_I:=0xb683df9bd9157f16416a5816ff06000
def wdF:_I:=0xbbd066cb5d90242d32119abce4e5600
def wdG:_I:=0x61312cc1dc44d3b3425be60b6b34000
def wdH:_I:=0x2aa9596cfe6855b17f873905c9e9000
def wdI:_I:=0x5a4d76c5a10b838e23cf4912541400
def wdJ:_I:=0xe1c2227b52e1cde7372f68692c5800
def wdK:_I:=0x2b19a8fffe0aa3f8efb337a5ebc4800
def wdL:_I:=0x17c8fefeee6e1d290a2f4b2e5599400
def wdM:_I:=0x48909e4a517593c09fc95a74c160000
def wdN:_I:=0x76ec14865e52129799e1fe56f9ac0
def wdO:_I:=0x329e8a2641ac21d706362877f7e540
def wdP:_I:=0x2d92c0bfa819335427ea55192c31700
def wdQ:_I:=0x40dea5497ce11d191fa2d2c8f294800
def wdR:_I:=0x485c20c1c5ef85815d347144602600
def wdS:_I:=0x8f8e04b345bb92106921243605e6600
def wdT:_I:=0xa0a31aa5cebd9714ae901945a323a00
def wdU:_I:=0x5992499df302d1377963197edb89400
def wdV:_I:=0xe271429fd09d965b812702968a90d1e0
def wdW:_I:=0x933e5ad36e4ed0f2333dc71ea2c100
def wdX:_I:=0x49b2e0c37abb6a0fa2487fde94658000
def wdY:_I:=0x84a320023d4669c59d4a200f800037c
def wdZ:_I:=0x2091519e51367dff30a7570962150db
def we0:_I:=0x1effeac14b3af49e6b7b805421229
def we1:_I:=0x98d210238e54f1f088f4fe9eb42f501
def we2:_I:=0x9365c186f576d41f4490ffbd28cb0000
def we3:_I:=-0x2991ceb94d25555d7d6900a2640e2684
def we4:_I:=0x6d159dad54fda189fce8a6b8b14800
def we5:_I:=0x53da6b8655a845735bad9005e26c00
def we6:_I:=0x2509d3f59c95cf8bc0a9d8cc790ca800
def we7:_I:=0x36dd325a27779cc7ffeffcf7f7b2e00
def we8:_I:=0x1ec7e4035251da9e009a1eaf3b2e00
def we9:_I:=0x130696894f216b62151e060f5f618880
def wea:_I:=0x159af88cce767ecacf822a2b2081b280
def web:_I:=0x3c656c56947f043b3e4cbbd4fd0f500
def wec:_I:=0xb8480cabafe90b733c4cc3a3a0fb200
def wed:_I:=0x26bf10247e462558e61ce56bb734800
def wee:_I:=0x7839b77410ccd52ed314c9fbedd4000
def wef:_I:=0x21b3d203742256ae9e97688c7f4d800
def weg:_I:=0x397e5bc43f515a7b37e8850384af500
def weh:_I:=0x89d703865d0e6f72d609568c1afb200
def wei:_I:=0x23275a4c9eb92b8ea1c983f53b7d800
def wej:_I:=0x5da82e6eb75974b69f5e676f34696f4
def wek:_I:=0x1b363b5bde8c17683beb81ebc884000
def wel:_I:=0x6d5f59b145db3dc89ed52672a9d07200
def wem:_I:=0x73016b56529330c7d033226534da7b00
def wen:_I:=0x78753eea76efa54184f4092c6ed4c00
def weo:_I:=0x35f33d9cb925db8f4ff9c2b897495400
def wep:_I:=0x1f357f35ae17b71d6e0a21f7fe9022b0
def weq:_I:=0xbcc68f26916eaec9d5ad75b04efaa800
def wer:_I:=0x5e0f89f39d8c4a45846ac9efc3677aa0
def wes:_I:=0x93051d5130baa53eb81348e91eb49800
def wet:_I:=0x3d3a058eb4bb34aa86d1e45283290000
def weu:_I:=0x108dcc68c2c9802f33ea2d698fec1800
def wev:_I:=0x37186fc1ea30f0dbeea0c27c97a1914
def wew:_I:=0xd8731a8299c8afbb9a018569af50d9
def wex:_I:=0xce07534b8d9794d9edca78568593
def wey:_I:=0x3f7ab3ff03fbe6779b59f39c81fc05b
def wez:_I:=0xbf9245b9f5c5c381a5d6220108c000
def weA:_I:=0x34af330fb346a3662341c207cf5e00
def weB:_I:=0x121b08b389714a8a6448738dd597000
def weC:_I:=0x19997220f8abdc1c7d752ed90cf7a700
def weD:_I:=0x27e004fd0847c3aa94380eb0dc67000
def weE:_I:=0x753e72beaca5d2b974e4f2a6272000
def weF:_I:=0x5d16e998e73d56d60688bfd6181f800
def weG:_I:=0x135bb078a0d6aca073efa070b24b4d14
def weH:_I:=0xa6c8b2d57f60c528dd446485f5f4b8
def weI:_I:=0xc7cd5c1e53246bd4987ac2622468bcc
def weJ:_I:=0x1cae8e126ada93209dee584d1a9bc8c
def weK:_I:=0xfe19281cb6cf63b39581705379563a0
def weL:_I:=0x22f6a18bb6ab4a593078c7c44d47400
def weM:_I:=-0x2f2ed0bfe650c6c78a3c168
def weN:_I:=0x1f7e1e0446d4ed1c1cfcc000
def weO:_I:=0x1930acb833682f2a95c3800
def weP:_I:=0x8101050d39d0dbbe38ec000
def weQ:_I:=0x3629c412a99527e320fc000
def weR:_I:=0x2dc77395236b976e7a0e000
def weS:_I:=0xa9219d4432ff5789ce50000
def weT:_I:=0x3f473285ec2b3cd1d4b4000
def weU:_I:=0x57a71cd58fe52ee55bc6000
def weV:_I:=0x10543b954bdcf463d22d80
def weW:_I:=0x2948b760dd67dd57c46f800
def weX:_I:=0x81ff8c5369350b12d06000
def weY:_I:=0x223765207f5b206536d2000
def weZ:_I:=0xaca74df7b25efa797efc00
def wf0:_I:=0x102020a1a73a1b77c71d800
def wf1:_I:=0x58e8258e54e1db2e6f62f800
def wf2:_I:=0x50b8e5133bd1d136ace800
def wf3:_I:=0x285c72899de8e89b567400
def wf4:_I:=0x2e574aa5af591fec33ed6800
def wf5:_I:=0x3b3e03f3f4899517a1504000
def wf6:_I:=0xb8087dc15e49239f2972e000
def wf7:_I:=0x472af850031ff2d27b505000
def wf8:_I:=0x19030d2e76cd1fb18c4a00
def wf9:_I:=0x1b15043c5936c15472964000
def wfa:_I:=0xe2e4aee14064c2905336800
def wfb:_I:=0x204041434e7436ef8e3b000
def wfc:_I:=0x3088cfc1e7d274dc4f9000
def wfd:_I:=0x1545115930edd9f42ce924000
def wfe:_I:=0x1283613c3c6afe97626914000
def wff:_I:=0x7199ed06dae7c7c2fcb4c000
def wfg:_I:=0x8769152dbe11c6a63cef4000
def wfh:_I:=0x6df828583a061ee33fc4000
def wfi:_I:=0x1308dcb4ffcabcdaf928000
def wfj:_I:=0x2b66046a8e7504d50340800
def wfk:_I:=0x163a5577b37dcc49d154800
def wfl:_I:=0x142e3944cef4744dab3a000
def wfm:_I:=0x1624ad1b01cdb6b7c461b7000
def wfn:_I:=0xaaa61645b423dbd15d0e8000
def wfo:_I:=0x145afe3118e261c2084622800
def wfp:_I:=0x1de302d61105aecb1e477fd76
def wfq:_I:=0x179e9683351fb1d515bd90000
def wfr:_I:=0xea4457cc3a6f6e07c6cc000
def wfs:_I:=0x17b8c5ed8c0dfab183ee1c000
def wft:_I:=0x4b9514d710656c4378c5000
def wfu:_I:=0x176240be7557f7c643fafb0d
def wfv:_I:=0x22c08fc2311cacadae1165d
def wfw:_I:=0xfce2e882474074ac01229c1
def wfx:_I:=0xc3aa9cb0851a1833f6dac000
def wfy:_I:=0x14aca8d929d56d37eec078000
def wfz:_I:=-0x5978352dfb48ad25d67c4328
def wfA:_I:=0x15a6b4a2f0b2630353edc400
def wfB:_I:=0xcf382fc53d14db5c362f000
def wfC:_I:=0x1581f2a50f98e30abef78400
def wfD:_I:=0x1b8e5a43bdfa4f78995d2800
def wfE:_I:=0x2cd91be2b3e34f468690000
def wfF:_I:=0x1998d48b94f426165f7c5800
def wfG:_I:=0x64c6c67415dc9059f65c00
def wfH:_I:=0xbc8e3b2d9aab7469b3e8000
def wfI:_I:=-0x63a21a980469e95f4f0ca58
def wfJ:_I:=0xf703e4d709c68670be417
def wfK:_I:=0x130c310e2023550d11abe20
def wfL:_I:=0x1a6a55fdc2b3fc3f3bc44000
def wfM:_I:=-0x24d8e01eeaea0712fa6f168
def wfN:_I:=0x66876b991857310aa4c000
def wfO:_I:=0xc52739914ddfc8508562800
def wfP:_I:=0x142b20280a1ee569b8348000
def wfQ:_I:=0xd7eb5bfca786b0bad18c000
def wfR:_I:=0xbf6c5c525d838352534078
def wfS:_I:=0x7440970edeaa6fe64c81eeb
def wfT:_I:=0x2cc5e3829cab9c73b9be4000
def wfU:_I:=0x403197989581d3c1efbd800
def wfV:_I:=-0x919317e1dab0f4c562c6e00
def wfW:_I:=0x1923f51bd0a09eea940de00
def wfX:_I:=0x3247ea37a1413dd5281bc00
def wfY:_I:=0x727981d036c3119717d9400
def wfZ:_I:=0x786f22c60a1055daceb9000
def wg0:_I:=0xf024760472c8da88dcf86af
def wg1:_I:=0xc14dcbeb2fb212755253e00
def wg2:_I:=0x22ded4f50a8ceab9f819388
def wg3:_I:=-0x651860ceb74292117e4078
def wg4:_I:=0xd17d85c004709ead5e2c000
def wg5:_I:=0x1672a9614430485e03367000
def wg6:_I:=0x1c0e8b3d3f322fff1784e800
def wg7:_I:=0x6b2f9936da5c6f0fcfb8000
def wg8:_I:=0x968bd328e92011b20422aaf
def wg9:_I:=0xd9cd7e7298dfc21646c4000
def wga:_I:=0x32b6f54fa4063011ec7f6000
def wgb:_I:=0x1a4bf04d74d8cb1262397800
def wgc:_I:=-0x67a34df22e395d900f5c168
def wgd:_I:=0x2ea7086c4191e587ad2ecca8
def wge:_I:=0x5486d4e9a8b5eef79c50000
def wgf:_I:=0x5b3f1966c08948729d5c000
def wgg:_I:=0xd9f565545c06b54b7224000
def wgh:_I:=0x33c3e14c0de0ac2dc0fd800
def wgi:_I:=0xaf9e076ea61844350e4c000
def wgj:_I:=0x1a4f71f6163ed7e0b9b0140
def wgk:_I:=-0x1a4f71f6163ed7e0b9b0140
def wgl:_I:=0x5ab746086cc459db96b7ec0
def wgm:_I:=0x20b896ea5f79daab9b93e70
def wgn:_I:=0xd40f92e5ccb45ed37d0940
def wgo:_I:=0x2b2f1265bb1af0255d1c000
def wgp:_I:=0x639e7258dad4f774de43c0
def wgq:_I:=0x25e9244d84b8f6c68f582d0
def wgr:_I:=0x79ffadb87a5953dfe4b9a97
def wgs:_I:=0x1124fa0ac102427c6073ad0
def wgt:_I:=0x2332508450ccd0de91ff8e7
def wgu:_I:=0x5b4009f239afbaba33e6134
def wgv:_I:=0x45d60151e806304f974efb0
def wgw:_I:=0x3ec72b02473d2c0062a00
def wgx:_I:=0x3ce5e3df1d1662bedfa80
def wgy:_I:=0x12e3f7ed8a59c11809480
def wgz:_I:=0x2d59494c372448e78100
def wgA:_I:=0x5edb57767e15169e9600
def wgB:_I:=0x1ae7a0162a813246d2780
def wgC:_I:=0x82bb02ce470034698cc0
def wgD:_I:=0x13386e217d77f8946690c0
def wgE:_I:=0xf07873dde9bed3c22c7c0
def wgF:_I:=0x2bfb901f7fda6c1037800
def wgG:_I:=0x58512f03a72e434b8a740
def wgH:_I:=0x1b09b9139c03e59cffbbb8
def wgI:_I:=0x159ba43edc2b8224093740
def wgJ:_I:=0x1486f941ce973abe29b7c0
def wgK:_I:=0x11a80418a40934601bbd00
def wgL:_I:=0x5e936d81ba82faaa017c0
def wgM:_I:=0xa88b47054622e0aa45df
def wgN:_I:=0x153d67dc544266eef9bc3
def wgO:_I:=0x6edc02bf7d464cd31b4e
def wgP:_I:=0x126d26c69beebb20c04d1
def wgQ:_I:=0x3211f3f09aa5baf3b840
def wgR:_I:=-0x7ae55aab0ab1f9b8e312f
def wgS:_I:=0x470745258e3435fa4c500
def wgT:_I:=0x2e59247b61215c1a3e600
def wgU:_I:=-0x3cd1740b5eec401b69765
def wgV:_I:=0x35f3beacd5fea98f75200
def wgW:_I:=0x76dca988dde834b9ec00
def wgX:_I:=0x486327bab203691abad80
def wgY:_I:=0x3d61894563dd2cdb13e00
def wgZ:_I:=0xedb95311bbd06973d800
def wh0:_I:=0x4dc27d40541f1df76a580
def wh1:_I:=0x75a98d035df8526baa000
def wh2:_I:=0x9762b3da4b13a4588eb00
def wh3:_I:=0x54d9067d307f0a5956d00
def wh4:_I:=0xc34638aa11717a516fd9f8
def wh5:_I:=0x3d2197efe0a626c32edb80
def wh6:_I:=0x4c14339d0c1a68f786a67
def wh7:_I:=0x996626fe608a3cbdef32b
def wh8:_I:=0x320a6be836c510e666fde
def wh9:_I:=0x851450efbb83477ac22c9
def wha:_I:=0x7f848f5ca0b44160c85500
def whb:_I:=-0x2945559f073c0026c00437
def whc:_I:=0x7a2279f876d3dfd540c0
def whd:_I:=0x15a87184bb75ae83cf300
def whe:_I:=0x44a0cd676501ae2e2f200
def whf:_I:=0x177c2df154c5ffd52ff80
def whg:_I:=0x1ef619ffa0a9c6fac0c00
def whh:_I:=0x2c3ace4f6709c26a4bd0
def whi:_I:=0x27df95a194bed0c85980
def whj:_I:=0x7494c180ce23e49ce900
def whk:_I:=0xa289f7deb1db681d2b00
def whl:_I:=0x446d5aa3f9d0a1d492a00
def whm:_I:=0x188d6a1bc18bab8ad4c0
def whn:_I:=0x8850ba6fa4843e1ed13c0
def who:_I:=0x594bf040ebaa704b6c0
def whp:_I:=0x2ca5f82075d53825b60
def whq:_I:=0x11536e44ab458369932200
def whr:_I:=0x704c2c632c1c608d51180
def whs:_I:=0x17f883967b031cbe72c0
def wht:_I:=0xb80eadf7b8276dcac2400
def whu:_I:=0x9c3dc4b3a154ee41ec0
def whv:_I:=0x66a28da4776cef023eb00
def whw:_I:=0x2ab8e3c91e1d392606880
def whx:_I:=-0xa19cbe018788ddb831f7
def why:_I:=0x146ca263deac76f10ae200
def whz:_I:=0x44db7553afc0f400a4a80
def whA:_I:=0xbb1be8fc94e8fd2ffc900
def whB:_I:=0x645ea9ecc6f7352de0200
def whC:_I:=0x9a2dea191bf999bb85100
def whD:_I:=0x147a86838b7dd29bfbdf00
def whE:_I:=-0xf856f26c86070c738237
def whF:_I:=0x6da8cd94b028c94839360
def whG:_I:=0x228b0d7e8febff5270088
def whH:_I:=0x2f9c52621bf6b7ee18c25
def whI:_I:=0x24d15c4f247d048deb500
def whJ:_I:=0x1b96a32c7d0f7edbf462d
def whK:_I:=0xce9eefade00b728fcbc14
def whL:_I:=-0xa365131ef563b78857100
def whM:_I:=0x5cc51ec6877bc2db45300
def whN:_I:=0x2496e05076cb6e8040ffc
def whO:_I:=0xb7a68b5f3e629b34cbfc
def whP:_I:=0x4d8fd4db0f50ddded6800
def whQ:_I:=0x1e0eab7d9ab3eb3c73600
def whR:_I:=0x6c1772db48911b12dd49
def whS:_I:=0x6423e7e1354b75e77080
def whT:_I:=0x18831086ad5009d3ca640
def whU:_I:=0xbd26db037505f55402f80
def whV:_I:=0xfd3d397d16daaa6c66b00
def whW:_I:=0xaa601f893b07cf389de00
def whX:_I:=0x2bf7ef4a32d66cef5ab080
def whY:_I:=0x283ac3a25cf82b4eca386c
def whZ:_I:=0x7f31030318d5c03aa50280
def wi0:_I:=0x511d2b3ad40bb0d6ff3328
def wi1:_I:=0x80548b34492bdbbbda4a00
def wi2:_I:=0x34f80c49ec1b9d20533700
def wi3:_I:=0x3e08d4935db8a4edf213c0
def wi4:_I:=0x1f9a1d50fd268a1fed19d
def wi5:_I:=0x3fb83794fcc734cced349
def wi6:_I:=0x14c94083e77d2e67951ea
def wi7:_I:=0x37477453d3cc316240e73
def wi8:_I:=0x9635dbd1cff130db28c0
def wi9:_I:=0xe9d1e414ff0e573da300
def wia:_I:=0x856005aaf3794409d200
def wib:_I:=-0x314f718bc8019d10ea665
def wic:_I:=0xa28b29d4c9c8dd266677
def wid:_I:=0x314f718bc8019d10ea665
def wie:_I:=0x243bcb36a4e4bca5f1b24
def wif:_I:=0x490c6c419a4cc4f5a3b69f72b897800
def wig:_I:=0x39945444a5362fc50c4bd0278ed8500
def wih:_I:=0x147136c3397370504f06d27a82adb00
def wii:_I:=0x59413d93bb3c23d0c48995a93588000
def wij:_I:=0x1397afdbbef439d02b247205ec88000
def wik:_I:=0x24af1896de6c03e92e3c89eddb5f043
def wil:_I:=0x91213c94a2eb27813f92b4e982c000
def wim:_I:=0x13fa5f1c13c3c051a4426eea47d07400
def win:_I:=0xf5b301925f32323476a7b81df8a4600
def wio:_I:=0x315819b7a80845c06ca7a3e8fe60000
def wip:_I:=0x7c72f5b3ac0e6ea98dbdd48c7458c00
def wiq:_I:=0x1f5a8351348418c1d6ce434febcd28e0
def wir:_I:=0x16dc521d5ccec3608b845f90f7f51400
def wis:_I:=0x158633501af42bdb54ff6ffeff564600
def wit:_I:=0x846e6346164c01799f516b4c7f60c00
def wiu:_I:=0x3fdb6c9351ec96808c9cb600584000
def wiv:_I:=-0x7d78f0ea62e3c59cb20a8f72247f1a4
def wiw:_I:=0x7dc773b48862864b9664e56291d3c00
def wix:_I:=0x24863620cd26627ad1db4fb95c4bc00
def wiy:_I:=0x71eed9c80d33a59641c44467bdf2e00
def wiz:_I:=-0x3d35652c63bda80c27f5cfd1eefc68c
def wiA:_I:=0x3e9bc4436eb1a0ed14b92f3ecf93500
def wiB:_I:=0x242e1060e2f7c2c0ae9a38a2301300
def wiC:_I:=0x3f5e0803f83e3b836cbcdc7d04c7800
def wiD:_I:=0x2850549007ea11f204640d50fe42800
def wiE:_I:=0x51db0fe4d0d3fd3477cf02538ce1700
def wiF:_I:=0x381b0f2f459e7e516c9af4f72a43f00
def wiG:_I:=0x66a5d3210af009f9598907be052080
def wiH:_I:=0x3655eaca749eb26bc305386aafb2a0
def wiI:_I:=0x10875591197bf4c8fa34c222a8a9400
def wiJ:_I:=0x7dbca13d2fb0466153e6fda86fe00
def wiK:_I:=0x26b429b0c56788b0276f1d38128800
def wiL:_I:=0x750ca394a3e9edb8de23cd9556d8e00
def wiM:_I:=0xc1810409d8dd8351d7e2043d8b7800
def wiN:_I:=0x5805fddd50214c389e39a966a318e00
def wiO:_I:=0x81bd4a92f9c23a323f45a591e52900
def wiP:_I:=0x2dd3b1c9b38ebeaf7eaa173b1a551500
def wiQ:_I:=0x2c6a97b8fcf18ecf40373386515700
def wiR:_I:=0x16354bdc7e78c767a01b99c328ab80
def wiS:_I:=0x5e1c09542e208abe7732af3e48f3e400
def wiT:_I:=0x6b272ccae1db2c3608f3a2fef4edc600
def wiU:_I:=0x2356a986406863736a3f4bb3da149e00
def wiV:_I:=0x4f480daee98c0c6511415439fbc80
def wiW:_I:=0x3518ca93b8f8823a2ec03319c7c380
def wiX:_I:=0xbd79a5c1320d2225742b488889d9c00
def wiY:_I:=0x1037a9525f38474647e8b4b23ca5200
def wiZ:_I:=0xadbe0a977010dc26a6e6e04c236d2800
def wj0:_I:=0xb2969ffccdc29f04b9960fa8ed8c4a00
def wj1:_I:=0x3dbb0beeafa459e8ebc5beaa1f151800
def wj2:_I:=0x4358180ffcf0a034f68806f340630800
def wj3:_I:=0xf63f201a928ed4f004d0f579d9700
def wj4:_I:=0x332538b2b8f7b022d0b2fec28048310
def wj5:_I:=0x19cd2017ae170272dbd947a87aec00
def wj6:_I:=0x1a2b22baefd87b4e48fc59f27c00c00
def wj7:_I:=0x2378cb0f1eedc35b6fd7e802fda2e700
def wj8:_I:=0x7bd260a7dff3a3a2f2c6c5343607e00
def wj9:_I:=0x50979972acf0aa1ec0d35dca0d08c00
def wja:_I:=0x9acec08e148a0eb12717adf2e18800
def wjb:_I:=0x2a0171adc3f832b6f70cc7a828829680
def wjc:_I:=-0x1c3a601cc74936980ccc6d357b60864
def wjd:_I:=0x25b4f038143cb5dc286c2b99860c7c
def wje:_I:=0x5e0ecbc73b6e91873ce5b38993c584
def wjf:_I:=0x93fd1e655ed4b988b7d522fc3ad7700
def wjg:_I:=0x45ed43176d5694b260f18f889a8e800
def wjh:_I:=0x107ace6d6baa0cd07b4a9e4456b24e00
def wji:_I:=0xc4190385294f6619f1a0354d4ac1930
def wjj:_I:=0x8e90b8ebb165041b6933cb0a3705d00
def wjk:_I:=0x296a64ac81db2ed448f674c66f7bdc0
def wjl:_I:=0x28762bea502c6c817a2b257aefc4ae0
def wjm:_I:=0x1bbba504a0ee892140ab7bafba426900
def wjn:_I:=0xa40543ec598e3f4a86f17cd939ec900
def wjo:_I:=0x185abdbc1b370fdef45b590671c06980
def wjp:_I:=0xf0155679f558775c3f3323025ead030
def wjq:_I:=-0xa1d8afa940b1b205e8ac95ebbf12b80
def wjr:_I:=-0x10343a699ad8df181ba19fa0586145e0
def wjs:_I:=0x12440e4d14694be7374482c4d5504f20
def wjt:_I:=0x877145f1cd9a4ddec75334d1500c7e0
def wju:_I:=0x1b2eb445acf10f653e20deb35ecb04f0
def wjv:_I:=0x2cf2b2f680eb54f8b6a7b56250e89c4
def wjw:_I:=-0x8bda862edaad2964c1e31f11351d000
def wjx:_I:=0x30b57b78366e1fbde8b6b20ce380d300
def wjy:_I:=-0x227848b6af422aff52e622652db19500
def wjz:_I:=0x3fb6d0dfd5c3a733aca9e43d096ba330
def wjA:_I:=0x6526f46ea59be6f96f8780035344800
def wjB:_I:=0x2a6200792de7f4faa601bfb3b9b2cf0
def wjC:_I:=0xd5b5ac1da1f537a66179b8505f2cf0
def wjD:_I:=0x50b7c44bf24f2b0027b4f3cc7dc6800
def wjE:_I:=0x28f57b7149147f0eae91f1982c3d800
def wjF:_I:=0x7cc8e15e0f969a5ce82a9825a14c7c
def wjG:_I:=0x7fb6d926a3d92d0119396c00b08000
def wjH:_I:=0x687e5493fa6bdf00e617b574ed8000
def wjI:_I:=0x1ea143877d5cf5c0e2fc272a488d3470
def wjJ:_I:=0x2f2adc7b902ea710e391a1034f5cc00
def wjK:_I:=0xe819e04f25895d7130089e7ef901c00
def wjL:_I:=0xb93fc9b7272300f3d21c25a33ff470
def wjM:_I:=0x2b20c26fbc8ccbb97abc250da34f4400
def wjN:_I:=0x66bb1566cdf8ac2e88950dcc3aa80b00
def wjO:_I:=0x1550e2a5bc07e0a436ab44f5c2b54c00
def wjP:_I:=0xb1c8c63489357dd2032f43d5783cc00
def wjQ:_I:=0x1a1fc2f0cd002f1a1e1352967877cb00
def wjR:_I:=0x247d3cf9563ea05e21cb969108738800
def wjS:_I:=-0x5c17b2578f56a57c688a19093c2f1a4
def wjT:_I:=-0x117d2f05c86d90188d5f367e7abc584
def wjU:_I:=0x1786ad2bf28ab50d6161fae566d7d4ec
def wjV:_I:=0xaaa565b3f9a156c5fe1ce41727a400
def wjW:_I:=0x15379d394ec1f42a6bff28f6c7190b40
def wjX:_I:=0x1dde49189c25f71719b543fecd3f9c0
def wjY:_I:=0x138a85f99cb817f56f2e4d26a05499c0
def wjZ:_I:=0x3da50146871e3ccac427a9d3e337000
def wk0:_I:=0xa32a078a16843d401c876258a2d5000
def wk1:_I:=0x9249053860ecc047720783fc701d380
def wk2:_I:=0x17f248b73eb8b87034bac4402118000
def wk3:_I:=0xc56066dea0211701b29e8fa3f98000
def wk4:_I:=0x167d2c2c0da20c6c3f34dfb42a95970
def wk5:_I:=0x720290c7eae614226ef4f99b4b988b0
def wk6:_I:=0x7efd15020e8dc29117a05e4c5268000
def wk7:_I:=0x1694108aa44000d21e882f16dedd520
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem QB:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r76,ra,r1o],[1,2,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r2,rgP,r5y],[2,1,1]⟩,⟨[r1o,r76,ra],[1,1,2]⟩,⟨[r24,rfu,rbm],[1,1,1]⟩]
theorem QT:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rm3,rhQ],[-1,1]⟩,⟨[r0s,r9e],[1,-1]⟩,⟨[r0s,rdO],[1,1]⟩,⟨[raY,r0s],[-1,1]⟩,⟨[raY,r9e],[1,-1]⟩,⟨[raY,rdO],[1,1]⟩,⟨[r0s,rdP],[1,1]⟩,⟨[raZ,rdP],[1,1]⟩,⟨[r0s,rb0],[1,1]⟩,⟨[raZ,rb0],[1,1]⟩,⟨[r9e,rb0],[1,1]⟩,⟨[r0s,rb1],[1,1]⟩,⟨[raZ,rb1],[1,1]⟩,⟨[r9e,rb1],[1,1]⟩]
theorem Qj:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r75,r4D,r5q,rs3,rc4,rdq,rs4],[10,-6,-6,10,2,12,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q0a:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r1o,ra,rgQ,rfz,rgR,r47,rgS,roJ],[22,2,17,62,1,-62,2,-4]⟩,⟨[r2,r27,rfA,rs5,rfB,rk4,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r44,r47,r0w,rhX,rhT,rc5,rs6,rj],[-1,-5,-1,1,2,1,3,3]⟩]
theorem Q01:WidePrice73.allOkay73 7 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rk0],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rk1,rdq],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rk2,r3,r6o,r6w,r6x,rhR],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2,r4D,r48,r3,r1r,rbo,rs7,rdq,roA],[8,-4,24,56,4,8,20,8,-1]⟩,⟨[r2,r4D,r48,r3,r1r,rdq,rs7,rbo,roA],[8,-4,24,56,4,8,20,8,-1]⟩,⟨[r2,rs8,r6g,r1r,rs9,r3,rkf,rsa,rsb],[14,10,6,6,-6,2,12,2,1]⟩,⟨[rsc,rkg,r1r,roK,r3,rkf,rsd,r7,rse],[10,6,6,-6,2,12,2,14,1]⟩,⟨[rb2,rU,roB,r54,rc1,roC,rcE,roD],[4,6,8,14,6,12,12,-3]⟩]
theorem QD:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[ry2,r7,ry3,ry4,rap,rjY,ry5,ry6,r2O,ry7],[6,14,-6,6,6,12,16,2,2,1]⟩,⟨[r44,rbp,rhT,r9M,r3,rsf,rsg,r8,rkh,roL],[-6,2,12,6,2,6,16,14,6,1]⟩,⟨[r9N,rey,rez,r1,rsh,ra3,r43,rsi,rsj,rsk],[1,25,42,42,50,15,20,2,5,-10]⟩]
theorem Q09:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r1b,r0],[1,w3v,w69,wt,w1H,wQ,w2X,w04,wq,w7v,w0,wb,wc,wd,wX]⟩,⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w3v,w7w,wt,w7x,wQ,w2X,w04,wX,w7y,w0,wb,wc,wd,wq]⟩,⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r4E,r0],[1,w3v,w69,wt,w1H,wQ,w2X,w04,wq,w7v,w0,wb,wc,wd,wX]⟩,⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r4E],[1,w3v,w7w,wt,w7x,wQ,w2X,w04,wX,w7y,wq,w0,wb,wc,wd]⟩,⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,ry,r7,ro,rh,r8F,r1b,r0],[1,w3v,w69,wt,w1H,wQ,w2X,w04,wq,w7v,w0,wb,wc,wd,wX]⟩,⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r8F,r1b],[1,w3v,w7w,wt,w7x,wQ,w2X,w04,wX,w7y,wq,w0,wb,wc,wd]⟩,⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,ry,r7,ro,rh,r8F,r4E,r0],[1,w3v,w69,wt,w1H,wQ,w2X,w04,wq,w7v,w0,wb,wc,wd,wX]⟩,⟨[r3Q,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r8F,r4E],[1,w3v,w7w,wt,w7x,wQ,w2X,w04,wX,w7y,wq,w0,wb,wc,wd]⟩,⟨[r3Q,ru,rc,r1,ri,re,r0d,rb,r1e,r1m,r36,r8F,rk,r1u,r0,r0P],[3,w1I,w2Y,w06,w4U,wak,wal,wam,w04,wf,wz,wA,w1I,w0,wan,weM]⟩,⟨[r3Q,ru,rc,r1,ri,re,r0d,rb,r1e,r1m,r36,r8F,rk,r4E,r0,r0P],[3,w1I,w2Y,w06,w4U,wak,wal,wam,w04,wf,wz,wA,w1I,w0,wan,weM]⟩,⟨[r3Q,r1e,ru,rc,r1,ri,re,r0d,rb,r1m,rrR,r7A,rk,r4K,r0,rdQ],[3,w04,w1I,w2Y,w06,w4U,wak,wal,wam,wf,wz,wA,w1I,w0,wan,0x2f2ed0bfe650c6c78a3c168]⟩,⟨[r3Q,r0b,rk,r0n,r1,r2,r5,ri,rb,r1m,r1V,r2c,r0J,r4K,r0,raq],[1,w6a,w4a,w1m,wQ,w2Z,w04,w6b,wq,w0,wb,wc,w6c,wd,wq,w7z]⟩,⟨[r3Q,rk,r0n,r1,r2,r5,ri,rb,r0b,r1m,r1V,r2c,r0J,r4E,r0,raq],[1,w4a,w1m,wQ,w2Z,w04,w6b,wq,w6a,w0,wb,wc,w6c,wd,wq,w7z]⟩,⟨[r3Q,rk,r0n,r1,r2,r5,ri,rb,r0b,r1m,r1V,r8F,r0J,r4K,r0,raq],[1,w4a,w1m,wQ,w2Z,w04,w6b,wq,w6a,w0,wb,wc,w6c,wd,wq,w7z]⟩,⟨[r3Q,rk,r0n,r1,r2,r5,ri,rb,r0b,r1m,r1V,r8F,r0J,r4E,r0,raq],[1,w4a,w1m,wQ,w2Z,w04,w6b,wq,w6a,w0,wb,wc,w6c,wd,wq,w7z]⟩,⟨[r3Q,r0b,rk,r0n,r1,r2,r5,ri,rb,r1m,r1V,rrS,r0J,rrT,r0,r9J],[1,w6a,w4a,w1m,wQ,w2Z,w04,w6b,wq,w0,wb,wc,w6c,wd,wq,0x122d1baf2d43ce0ab7cb000]⟩]
theorem Qs:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r3Q,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r1m,r36,r2f,r1u,r20,r0P],[9,wao,wap,waq,war,was,w7A,wat,wau,w7B,wav,w4b,w4V,w7C,wf,waw,wax]⟩,⟨[r3Q,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r1m,r36,r2f,r2,r1u,r0,r0P],[3,w04,w1I,w1I,w2Y,way,w06,w1I,waz,waA,wf,wz,wA,w4U,w0,w0f,waB]⟩,⟨[r3Q,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[1,w18,0x5b5fe8daafdb883383a6c00,0xea4728efe3d6f9170fc400,0x213cb20c886806412d19800,wQ,0x408082869ce86ddf1c76000,0xfa1e83d0a4033cef7ae400,wq,0x6e0b62f8aaa7d83c2821800,w0,wb,wc,w25,wd,wX,w0Z]⟩,⟨[r3Q,r1x,r6,re,r1,ru,r8,r3,r4,r9,r1m,r36,r2f,rn,r1u,r0,r0P],[1,w18,0x65ec2303e50647cca86e000,w25,wQ,0x1b14e20954ca93f1907e000,w6d,0x377707843be5d28afe6e000,w1H,w26,w0,wb,wc,w1i,wd,wX,w0Z]⟩,⟨[r3Q,r7K,rg,re,r1,rc,rn,r1a,r4,r6,r1m,r36,r2f,r3,r1u,r0,r0P],[15,0xe9bda2397fb87d0e4a1000,0x33c193cac2490ad66ffdc000,0x1848101dbe187ab5f1d0f800,w2D,0x3bf55dcdd603a7bf509b8000,weN,0x68fd4cf42fbb0ba4d4b000,w1J,weN,w30,w2E,w2F,0x156f175adc95203fdfd14000,w10,w6e,w6f]⟩,⟨[r3Q,r3u,r9,r7,rc,r4,r1,r6,r3,r0S,r1m,r36,r2f,re,r1u,r0,r0P],[1,w18,w7D,wt,w7E,w7F,wQ,w4W,0x3f830cd890e5a9a195c4000,w6g,w0,wb,wc,w25,wd,wX,w0Z]⟩,⟨[r3Q,r1k,re,r7,rg,r1,r3,r6,rc,r4,r1m,r36,r2f,rn,r1u,r0,r0P],[3,w4X,w2G,0xaf4e39ab1fca5dcab78c000,w2Y,w06,0x8d2338fdb3c578f54cd0000,w7G,w31,w0l,wf,wz,wA,w7H,w0,w0f,w2u]⟩,⟨[r3Q,r1y,re,rn,r6,r7,r1,r3,rg,r4,r1m,r36,r2f,rc,r1u,r0,r0P],[3,w7I,w2G,w1i,w7J,0xe7c2b6dd67b2f4933cac000,w06,0xa95d7796d7b9c4598f60000,w2Y,w0l,wf,wz,wA,w31,w0,w0f,w2u]⟩,⟨[r3Q,r00,r8,r3,r6,r1,rc,r2,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[1,w18,0x3efbb99624a25fc2460fc00,0x8753426c4349df4fb4400,w4c,wQ,0x5e6770f1fc49ba9560cc400,weO,wq,0x741a732743843cffe26c800,w0,wb,wc,w2H,wd,wX,w0Z]⟩,⟨[r3Q,r1x,r6,r3,r8,r1,r9,rn,r4,r7,r1m,r36,r2f,re,r1u,r0,r0P],[1,w18,weP,0x528be98d90b0667c8eec000,w6d,wQ,w26,w1i,w1H,weQ,w0,wb,wc,w25,wd,wX,w0Z]⟩,⟨[r3Q,rn,r1a,r6,r1,rc,re,r3,r4,r9,r1m,r36,r2f,r8,r1u,r0,r0P],[1,w1i,w18,w7K,wQ,0xf427bdc6123dd24d35a000,w25,0xd1fa99e85f761749a96000,0x386089c166551d2def70000,0x1517bb81f963bef09c3c000,w0,wb,wc,0x1d37b4472ff70fa1c942000,wd,wX,w0Z]⟩,⟨[r3Q,r3u,r6,r00,r1,rc,r8,r3,r4,r7,r1m,r36,r2f,re,r1u,r0,r0P],[1,w4X,w7K,w4X,wQ,w26,0x163d1811c88d76634e4e000,0x1eb01d4d5adc96f8ae80000,wq,0x1c1257b760cd582f1730000,w0,wb,wc,0x1f43d07a1480679def5c800,wd,wX,w0Z]⟩,⟨[r3Q,r1k,r6,r3,re,r1,rc,rn,r4,r9,r1m,r36,r2f,r8,r1u,r0,r0P],[3,w4X,w7G,w6h,w2G,w06,weR,w7H,weS,weT,wf,wz,wA,weU,w0,w0f,w2u]⟩,⟨[r3Q,r1y,r6,rn,r3,r1,rc,re,r4,r9,r1m,r36,r2f,r8,r1u,r0,r0P],[3,w7I,w7J,w1i,w6h,w06,waC,w2G,waD,waE,wf,wz,wA,waF,w0,w0f,w2u]⟩,⟨[r3Q,r00,r2N,r6,rx,r1,rr,rj,r4,r9,r1m,r36,r2f,r2,r1u,r0,r0P],[1,w18,w2H,w4c,w1m,wQ,0xbccee1e3f893752ac198800,w6g,w1H,w26,w0,wb,wc,weO,wd,wX,w0Z]⟩,⟨[r3Q,r00,r0j,rk,r6,r1,r2,re,r4,r9,r1m,r36,r2f,r0r,r1u,r0,r0P],[1,w18,0x9d632a8820ec1a57a6dc000,0x5de01daf900670b61118000,w4c,wQ,0xd5ff8e9c2bfba455575c000,0x5eeec434688d0474b080800,w1H,w26,w0,wb,wc,w2H,wd,wX,w0Z]⟩,⟨[r3Q,r2y,re,rc,r0S,r1,r6,r4,r9,r1m,r36,r2f,r7,r1u,r0,r0P],[1,w18,w25,w7E,w6g,wQ,w4W,w7F,w7D,w0,wb,wc,wt,wd,wX,w0Z]⟩,⟨[r3Q,r02,r4,r3,rc,r1,rg,r1v,r6,r8,r1m,r36,r2f,rK,r1u,r0,r0P],[1,0x640c34b9db347ec631280,wq,0x38a8e013a10ad1f67230a80,0x2698d481daa3412fa0f3700,wQ,0x47d3a4700374a3462bae00,weV,0x521b4c561b10405151e1400,0x4468fc95df787ad2da61900,w0,wb,wc,0x297875b763ea805c52b8f00,wd,wX,w0Z]⟩,⟨[r3Q,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r1m,r36,r2f,r6,r1u,r0,r0P],[1,w1i,w18,w25,weQ,wQ,0x7fecd954372af3cc9f90800,w6d,w1H,w26,w0,wb,wc,weP,wd,wX,w0Z]⟩,⟨[r3Q,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[1,0xa137849ae29ac776f1b00,weW,0xc8186973b668fd8c62500,0x23d02181d934a81ca2e8400,wQ,0x3263633a0aee482cfb2e000,0x4536c439c8e18b6acb08c00,wq,0x41b919b6dcb3deaab6e5800,w0,wb,wc,0x1dbf07899c3a598118f6400,wd,wX,w0Z]⟩,⟨[r3Q,r1a,r6,r8,r3,r1,rn,rc,r4,r7,r1m,r36,r2f,re,r1u,r0,r0P],[1,w18,w7K,weX,weY,wQ,w1i,w26,wq,w7L,w0,wb,wc,w25,wd,wX,w0Z]⟩,⟨[r3Q,r02,r1p,r3,r8,r1,r6,re,rr,r4,r9,r1m,r36,r2f,r1u,r0,r0P],[11,w4Y,0xb4a7f7074c81e281aa0000,0xd1617bc6fdb61d68b4b8000,0x1e94011873c282c88bab4000,0x46225f66fb9274a29fcd54f6,0x38ef2d0ccf4cc241fc404000,0x1c8d2efa37155a15a5339800,0x983c0e0cef61171e7914000,0x314013dc79232c18e5eae000,0x18fe0610de3d3b4ebcb72000,0x36dfbd7aacf7642a028394d,0x518d43b339390caf76589d,0x25170a353da677830a68101,0x124a947e39a7cc0e00d686f,0x30841b9735cbe19452678000,-0xe0c11ad863bd631374e4528]⟩,⟨[r3Q,r1w,r8,r3,r6,r1,rc,r02,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[25,0x4150ee552f73d18f48b600,0x5490e1340f7429c8fbde3c00,0x2c33305c5aac0c9612d28000,0x3b674be8b23d3d79f1400000,w7M,0x713fe538f19576360eebe400,weZ,w7N,0x70e5dd6b084324a921230800,w4Z,w7O,w7P,0x4028ed9ab727c7045b0b3000,w7Q,w7R,w7S]⟩,⟨[r3Q,r1k,r8,r3,re,r1,r6,rn,rc,r4,r9,r1m,r36,r2f,r1u,r0,r0P],[3,w4X,weU,w6h,w2G,w06,w7G,w7H,weR,weS,weT,wf,wz,wA,w0,w0f,w2u]⟩,⟨[r3Q,r1t,r8,r02,r3,r1,rc,r6,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[13,weV,0x2e03f2504b1e6c98d4489c00,0x619e266c4df79b64da1e00,0x161dd2c840b8209a03e6e200,0x52e2cdd6cc38b86319f2aa3a,0x383c7f6ef3374146c4f71c00,0x218b14feb3e463d74f9a9800,0x1cab279388841c91d39a4000,0x356664e4935224eab49a7800,0x40d9dfee123ba4ebd46cf5b,0x60612176b7fd9aa0d1ae8b,0x2bd56927a5f3476c521de47,0x210e95512c37e6bf1d007c00,0x159df54f5b6936f946cefc9,0x39564f2711083923a7348000,-0x1099e658b5e9a00b9e73c618]⟩,⟨[r3Q,r1y,r8,rn,r3,r1,r6,re,rc,r4,r9,r1m,r36,r2f,r1u,r0,r0P],[3,w7I,waF,w1i,w6h,w06,w7J,w2G,waC,waD,waE,wf,wz,wA,w0,w0f,w2u]⟩,⟨[r3Q,r02,r2,rc,r0w,r1,r0j,r1v,rg,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[15,wf0,0x33510fb5d0ea2832d32cc800,wf1,0x23ad2e8aceb2526833bda800,w2D,0x720bade38b6c75798a964800,wf2,0x6da7234bc00571b4ad8cb000,w1J,w30,w2E,w2F,0x53c7dc1b0478bb8306549000,w10,w6e,w6f]⟩,⟨[r3Q,r02,r1K,r3,rk,r1,r0j,r2,ri,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[5,0x488c87daf1e844f5b3cc00,wf3,0xfeac5398da2f4fc5b717c00,wf4,w27,0x3e653ce6b4dfc743c4115000,wf5,w4d,w2k,w10,w28,w29,0x183f86edcbc3aea2d9904800,w2a,w2v,w7T]⟩,⟨[r3Q,r02,r1p,rk,r0j,r1,r2,re,ri,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[15,wf0,wf2,wf1,wf6,w2D,0xb1ba0bdbdd9cbf46e3f0c000,0x321dba62b92984962c654000,waG,w1J,w30,w2E,w2F,wf7,w10,w6e,w6f]⟩,⟨[r3Q,r1w,r0j,rk,re,r1,r2,r02,ri,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[15,0x142e3944cef4744dab3a00,wf6,0x59b1f3cb04f767b978133c00,0x3153ec260913f80b23b4fc00,w2D,0xb0266f627d71a630d2903800,0xd9a59790d5b8cee11b6400,waG,w1J,w30,w2E,w2F,wf7,w10,w6e,w6f]⟩,⟨[r3Q,r1t,r02,rk,r1,r2,re,r0r,ri,r4,r1m,r36,r2f,r0j,r1u,r0,r0P],[65,wf3,0x3d77f58a7e6b4691577d000,0x189255bc7a5ff888ce43a3000,0x19e6e0531fd1b99ef81bd5322,0x3022633636afc923331134000,0xd1496ea241871671bed41800,0x139a63d99f8c4c52efaf32000,0x1275d01de9f8dd42e2aa2c000,0x8f57c5e1aa948ed922034000,0x144415fa65b2a389b2620cc7,0x1e1e5a75197f405241868b7,0xdb2b0dc63dc0651d9a95763,0x327fcdec46f06ec44d2200000,0x6c15ca8cc90e12de620aeed,0x11eaf8bc355291db244068000,-0x53017fbb8d90203a1842de78]⟩,⟨[r3Q,r09,r4,r3,rc,r1,r1v,r6,r8,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[3,wf8,w0l,0x947c00e6f5082ea6c202600,0x7f83ebb35799ea6a1c9d000,w06,waH,0xe6affcc546f08d24fdf5800,0xe0c5580deb39b13b44be800,0x24ea8b3090062c539bb6000,wf,wz,wA,w2G,w0,w0f,w2u]⟩]
theorem Q1:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r3Q,r09,r1K,r3,r8,r1,rc,r6,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[3,wf8,waH,0x445b9fecf1fd76d07d85200,0xc60fe2653f8b73f3d894c00,w06,0xcfa44cad5aa4a240611a400,0x7bda2622983798074d4e800,w0l,0xc52b4d24961b9c0024b0800,wf,wz,wA,w2G,w0,w0f,w2u]⟩,⟨[r3Q,r1a,r3,r8,rn,r1,rc,r6,r4,r7,r1m,r36,r2f,re,r1u,r0,r0P],[1,w18,weY,weX,w1i,wQ,w26,w7K,wq,w7L,w0,wb,wc,w25,wd,wX,w0Z]⟩,⟨[r3Q,r09,r1p,rc,r8,r1,r6,re,r4,r9,r1m,r36,r2f,r3,r1u,r0,r0P],[5,0x21df7e515e585a784fe000,0x4f097c133178d318ba6000,0x5bacecf0bd0953d7a5a000,0xd8a821e2c9b60aa394b2000,w27,wf9,wfa,0x160744d45d98c4e605398000,0xb0084608b8d5772db394000,w10,w28,w29,0x6f7cf5d17841e1c9f118000,w2a,w2v,w7T]⟩,⟨[r3Q,r1w,r6,r3,r8,r1,rc,r09,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[19,waH,0x2dafab0df1758f2f4bbf3000,0x1d017fe216f908d511926800,0x4b0f9ae853b16b9242e05400,0x792419263e2b83a48862aa06,0x5587b7b9b4019d37be9f9c00,weZ,0x29e674eb515e9fe8d2cdc000,0x54b92bf3510127bc943af800,0x5ec84748420867314a29185,0x8cdcbac1344b4474e3b055,0x401085feded9b728293f619,0x35e31cbbe5b187cf13c35800,0x1f9817c2c0ad77bb18b85d7,0x53cce9d6a2bd3fd1a59b8000,-0x1843645a44f2fd9ad3e448e8]⟩,⟨[r3Q,r1k,re,rr,r8,r1,r6,rn,r4,r9,r1m,r36,r2f,r3,r1u,r0,r0P],[3,w4X,w2G,0x5b8ee72a46d72edcf41c000,w31,w06,w7G,w7H,w2l,w2m,wf,wz,wA,0x7b4a8930074b2a176fc000,w0,w0f,w2u]⟩,⟨[r3Q,r1t,r3,r09,r8,r1,rc,r6,r4,rg,r1m,r36,r2f,rK,r1u,r0,r0P],[5,0x5577dee88bc72a7e26ec0,0x7427d458f6f4f5cc1a36b00,0x30cf133626fbcdb26d0f00,0x14a1a795369e86bebbe4d400,w27,0x15a11d520ec67b915f72bc00,0xce6b94e4530752b6d62d800,w2k,0x1489d80924f835955927b800,w10,w28,w29,wfa,w2a,w2v,w7T]⟩,⟨[r3Q,r1y,rc,rn,r8,r1,r6,re,r4,r9,r1m,r36,r2f,r3,r1u,r0,r0P],[3,w7I,waC,w1i,waF,w06,w7J,w2G,waD,waE,wf,wz,wA,w6h,w0,w0f,w2u]⟩,⟨[r3Q,r09,r2,rg,r3,r1,r0r,r1v,r0j,r4,rc,r1m,r36,r2f,r1u,r0,r0P],[25,wfb,0x4816fefda62b2c1b8f5cb800,0xeb7f257792da10be39da4800,0xb40d6ba71f75a8841a19400,w7M,0x8efe75a40a4aa8e8a95dc000,wfc,0xb1249d054a520665d5f07c00,w7N,0xae8c893f36e0ec409b478400,w4Z,w7O,w7P,w7Q,w7R,w7S]⟩,⟨[r3Q,r09,r1K,rk,r0j,r1,r2,r3,ri,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[5,0x60bb5fce97e05bf2451000,0x102d9a95f7f0d19ec53000,wf4,0x44103783cfc5eca6f61d4000,w27,wf5,0xd8e3222c26dbabdb141d800,w4d,w2k,w10,w28,w29,wf9,w2a,w2v,w7T]⟩,⟨[r3Q,r09,r1p,rk,r0j,r1,r2,re,ri,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[25,wfb,wfc,0xa34bb284c4e991b859a5f000,wfd,w7M,wfe,0x4468c2b7a7d40de4a9fd1800,wff,w7N,w4Z,w7O,w7P,wfg,w7Q,w7R,w7S]⟩,⟨[r3Q,r1w,re,rk,r0j,r1,r2,r09,ri,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[15,waI,0x294c5e7222f8986947796800,0x61b9817eeb12c75b544ed000,0xcaed1677b7f2f5947af00000,w2D,0xb11843d201ed5716b03ce000,0x122321f6bc7a113d6cf3000,waG,w1J,w30,w2E,w2F,0x509d44ab2ff4dbcd240ee000,w10,w6e,w6f]⟩,⟨[r3Q,r1t,rk,r09,r0j,r1,r2,re,ri,r4,r1m,r36,r2f,r0r,r1u,r0,r0P],[25,0x61119f83cfa4e9b89f200,0xa3c5088c29ad1fdc806cd800,0x1ebbfac53f35a348abbe800,wfd,w7M,wfe,0x43ef6cb043107fc083363000,wff,w7N,w4Z,w7O,w7P,wfg,w7Q,w7R,w7S]⟩,⟨[r3Q,ru,r7,r12,r8,r1,r6,re,rb,rc,r14,r1m,r36,r2f,r4E,r20,r0P],[9,wap,waq,war,was,w7A,wat,wau,w7B,wav,wao,w4b,w4V,w7C,wf,waw,wax]⟩,⟨[r3Q,rn,rk,rc,re,r1,r1H,r4,r9,r1e,r1m,r36,r2f,r2,r4E,r0,r0P],[3,w1I,w1I,w2Y,way,w06,w1I,waz,waA,w04,wf,wz,wA,w4U,w0,w0f,waB]⟩,⟨[r3Q,r6,r7,re,r1,ru,r8,r4,r9,r2x,r1m,r36,r2f,rn,r4E,r0,r0P],[1,wfh,w4c,w25,wQ,wfi,w6d,w1H,w26,w18,w0,wb,wc,w1i,wd,wX,w0Z]⟩,⟨[r3Q,rc,rk,r6,r1,r2,r4,rg,r3,r00,r1m,r36,r2f,rn,r4E,r0,r0P],[1,w1m,wfj,w4c,wQ,waJ,wq,w1m,wfk,w18,w0,wb,wc,w2H,wd,wX,w0Z]⟩,⟨[r3Q,re,rc,r0S,r1,r6,r4,r9,r2y,r1m,r36,r2f,r7,r4E,r0,r0P],[1,w25,w7E,w6g,wQ,w4W,w7F,w7D,w18,w0,wb,wc,wt,wd,wX,w0Z]⟩,⟨[r3Q,r1e,rk,rc,re,r1,rn,ri,r2,r02,r1m,r36,r2f,r4,r4E,r0,r0P],[75,wfl,wfm,wfn,wfo,wfp,wfq,wfr,wfs,wft,wfu,wfv,wfw,wfx,w4Z,wfy,wfz]⟩,⟨[r3Q,r1e,rk,rc,re,r1,rn,rg,r2,r09,r1m,r36,r2f,r4,r4E,r0,r0P],[5,waI,wfA,wfB,wfC,w27,wfD,wfE,wfF,wfG,w10,w28,w29,wfH,w2a,w2v,wfI]⟩,⟨[r3Q,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r1m,rbn,r7A,r4K,r20,r5f],[9,wao,wap,waq,war,was,w7A,wat,wau,w7B,wav,w4b,w4V,w7C,wf,waw,wax]⟩,⟨[r3Q,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r1m,rbn,r7A,r2,r4K,r0,r5f],[3,w04,w1I,w1I,w2Y,way,w06,w1I,waz,waA,wf,wz,wA,w4U,w0,w0f,waB]⟩,⟨[r3Q,r2x,r6,r7,re,r1,ru,r8,r4,r9,r1m,rbn,r7A,rn,r4K,r0,r5f],[1,w18,wfh,w4c,w25,wQ,wfi,w6d,w1H,w26,w0,wb,wc,w1i,wd,wX,w0Z]⟩,⟨[r3Q,r00,rc,rk,r6,r1,r2,r4,rg,r3,r1m,rbn,r7A,rn,r4K,r0,r5f],[1,w18,w1m,wfj,w4c,wQ,waJ,wq,w1m,wfk,w0,wb,wc,w2H,wd,wX,w0Z]⟩,⟨[r3Q,r2y,re,rc,r0S,r1,r6,r4,r9,r1m,rbn,r7A,r7,r4K,r0,r5f],[1,w18,w25,w7E,w6g,wQ,w4W,w7F,w7D,w0,wb,wc,wt,wd,wX,w0Z]⟩,⟨[r3Q,r02,r1e,rk,rc,re,r1,rn,ri,r2,r1m,rbn,r7A,r4,r4K,r0,r5f],[75,wft,wfl,wfm,wfn,wfo,wfp,wfq,wfr,wfs,wfu,wfv,wfw,wfx,w4Z,wfy,wfz]⟩,⟨[r3Q,r09,r1e,rk,rc,re,r1,rn,rg,r2,r1m,rbn,r7A,r4,r4K,r0,r5f],[5,wfG,waI,wfA,wfB,wfC,w27,wfD,wfE,wfF,w10,w28,w29,wfH,w2a,w2v,wfI]⟩,⟨[r3H,r2,r1c,rf,rj,r1,r0b,r5,rb,r0x,rfw,r6J,ri,r3Y,r0,r1h],[1,0xb025ee2b24f6dcd9b0d0000,w1m,0xc09cd1ba657792ebb100800,w7U,wQ,wt,w04,wq,w0,wb,wc,0x1c62257ae71b3e996df0000,wd,wq,0x5e6723ba27856153d5c2aaf]⟩,⟨[r3H,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,r0x,rfw,r4k,r3,r3Y,r0,r1h],[3,wt,wfJ,w6i,w6j,w06,wt,w1q,w0x,w50,w0l,wf,wz,wA,wt,w0,w0l,w6k]⟩,⟨[r3H,rd,r0P,r2,r1,ra,rf,r1c,r5,ri,rb,r0x,r9K,r4k,r3,r3Y,r0,r1h],[3,wt,w4e,w6j,w06,wt,w6i,w1q,w0x,w50,w0l,wf,wz,wA,wt,w0,w0l,w6k]⟩,⟨[r3H,r5,rd,rf,r8w,r1,ra,r3,r0U,r2,rb,rh,rm4,r4k,r0d,r3Y,r0,rm5],[3,w0x,wt,w4f,w1q,w1e,wt,w7U,w1e,waK,w0l,wf,wz,wA,w50,w0,w0l,wfJ]⟩,⟨[r3H,r2z,rq,r3,rr,r1,r8,r0b,r5,ry,rc2,r0U,rcF,rdr,r1n,r0,rar],[1,0xd875461281f091da99f000,wfK,waL,w51,w1n,0x1076e38f4080b6120030800,0x1ecaf4e0a5d4f073c79d000,w04,wq,wd,w1n,wc,w0,w2X,wX,wb]⟩,⟨[r3H,rd,rq,ri,r1,ra,r2,rf,r5,r0w,ry,rc2,r0U,rcF,rdr,r0Z,r0,rar],[3,wt,w6l,w6m,w1e,wt,w7V,w2w,w0x,-0x30ce649ae35df732581f4000,w0l,w0,w1e,wA,wf,w1q,w0f,wz]⟩]
theorem Q7:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r3H,r2z,rq,r3,rN,r2,r1,rf,r5,rb,r1n,rc2,r0U,rcF,rdr,r0Z,rar],[1,wt,wfK,waJ,wq,0x84e50e08449921205bf6000,w1n,0x4db8ebf9bda0dcdf995c800,w04,wX,w69,wd,w1n,wc,w0,w1H,wb]⟩,⟨[r3H,r5,r7,rd,rU,rmc,rfD,r1,ra,rf,r0U,ry,r0x,r7A,r4K,r1X,r0,r8l],[3,w0x,waM,w1S,w6m,w7V,wfL,w1e,w1S,w2w,w1e,w0l,wf,wz,wA,w0,w0f,wfM]⟩,⟨[r3H,r5,rfD,r2,ry,r8l,r1,rmd,rr,r0U,rU,r0x,r7A,r4K,r1X,r0,rf],[1,w04,w1m,w1S,wq,waN,w1n,wt,w4a,w1n,w7W,w0,wb,wc,wd,wX,waL]⟩,⟨[r3H,r0U,rsl,ri,r0I,r2,r1,ra,r8l,rd,r3,ry,r0x,r7A,r4K,r5,r1X,r0],[3,w1e,w1q,w4f,w7X,w6n,w1e,wt,w4e,wt,w2w,w7Y,wf,wz,wA,w0x,w0,w0f]⟩,⟨[r3H,rN,rb,rd,rU,rmc,rfD,r1,ra,rf,r0U,r5,r0x,r7A,r4K,r1X,r7,r8l],[3,w0l,w0f,w1S,wfN,w7V,wfL,w1e,w1S,w2w,w1e,w0x,wf,wz,wA,w0,waM,wfM]⟩,⟨[r3H,rN,rfD,r2,rU,r8l,r1,rmd,rr,r0U,rb,r0x,r7A,r4K,r1X,r5,rf],[1,wq,w1m,w1S,w6o,waN,w1n,wt,w4a,w1n,wX,w0,wb,wc,wd,w04,waL]⟩,⟨[r3H,r3,ry8,r0U,rd,r2,r1,r0I,ri,ra,ry,rh,r2f,r1u,r5,r3Y,r0,r8R],[3,waO,w1q,w1e,wt,w6n,w1e,w7X,w4f,wt,w7Y,wf,wz,wA,w0x,w0,w0f,w4e]⟩,⟨[r3H,rk6,rb,ra,rd,r1,ry9,rN,rU,r7,r0U,r5,rh,r2f,r1u,rf,r3Y,r8R],[1,0xd352afee159fe1f9de22000,wX,w7Z,w7Z,w1n,0x173887a5253be03db8ba6000,wq,w6o,0x288c4fcb514df57798992000,w1n,w04,w0,wb,wc,0x13b4aef24df2f81c2acaa800,wd,-0x1de48408d01b55307b52878]⟩,⟨[r3H,rk6,r3,rb,r1,rr,r5,rU,rN,r2,r0U,rh,r2f,r1u,rya,r3Y,r8R],[1,w1m,0xb0acadf37e9ed7f3adb4800,wX,w1n,w51,w04,w6o,wq,w2Z,w1n,w0,wb,wc,wt,wd,waN]⟩,⟨[r3H,rU,r1,rf,ra,rki,r5,r3,r2,rd,ry,r0x,r8F,r4E,r0U,r5l,r0,r9t],[3,w6m,w1e,w4f,wt,w1q,w0x,w7U,waK,wt,w0l,wf,wz,wA,w1e,w0,w0f,w4e]⟩,⟨[r3H,r2,rd,rsm,r1,ra,r5,r0U,ri,r0I,ry,r0x,r8F,r4E,rsn,r5l,r0,r9t],[3,w6n,wt,waO,w1e,wt,w0x,w1e,w4f,w7X,w7Y,wf,wz,wA,w2w,w0,w0f,w4e]⟩,⟨[r3H,rso,r0I,r3,r1,ra,r0U,rd,r2,ri,ry,r0x,r8F,r4E,r5,r5l,r0,r9t],[3,w1q,w7X,waO,w1e,wt,w1e,wt,w6n,w4f,w7Y,wf,wz,wA,w0x,w0,w0f,w4e]⟩,⟨[r3H,rb,r1,rf,ra,rki,r5,rU,rN,r3,r2,r0x,r8F,r4E,rd,r5l,r0U,r9t],[3,w0f,w1e,w4f,wt,w1q,w0x,wfN,w0l,w7U,waK,wf,wz,wA,wt,w0,w1e,w4e]⟩]
theorem Qz:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r3H,r2i,r1O,rf,rd,rX,r1,ra,r3,r2,r5,rp,rb,r0x,rfw,r6J,r3Y,r0,r1h],[15,0x4bd0ef29b51fd91339d5000,0x3134ec067c764e6362c40000,w6p,w2I,w4g,w2D,w2I,w6q,w6r,w2H,w4d,w1J,w30,w2E,w2F,w10,w1J,w80]⟩,⟨[r3H,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,r0x,rfw,r4k,r3Y,r0,r1h],[5,w1K,0x2a21926bebcaa578468d92f,wfO,wfP,wfQ,w27,w1K,w1q,w1q,w1i,w2k,w4g,w10,w28,w29,w2a,w2k,w4h]⟩,⟨[r3H,rd,r0P,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,r0x,r9K,r4k,r3Y,r0,r1h],[5,w1K,w52,wfO,wfP,wfQ,w27,w1K,w1q,w1q,w1i,w2k,w4g,w10,w28,w29,w2a,w2k,w4h]⟩,⟨[r3H,r1q,r0q,rf,r8w,r1,ri,r0U,r2,rp,rb,r0x,rm4,r4k,r0d,r3Y,r0,rdQ],[1,waP,w04,waQ,waR,w1n,waS,w1n,waT,w04,wq,w0,wb,wc,waU,wd,wq,0xd5aa28f79baa583c5c415d]⟩,⟨[r3H,r1q,r0q,rf,ri,r8w,r1,rb,r0U,rp,r2,r0x,r3m,r4k,r0d,r3Y,r0,rk7],[1,waP,w04,waQ,waS,waR,w1n,wq,w1n,w04,waT,w0,wb,wc,waU,wd,wq,wfR]⟩,⟨[r3H,r1q,r0q,rf,ri,r8w,r1,rp,r0U,r2,rb,r0x,r9K,r4k,r0d,r3Y,r0,r7b],[1,waP,w04,waQ,waS,waR,w1n,w04,w1n,waT,wq,w0,wb,wc,waU,wd,wq,wfR]⟩,⟨[r3H,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rk8,rm6,r4K,r3,r3Y,rdR,r0,r1h],[3,wt,w6l,w6j,w81,w06,wt,w6i,w0x,w50,w0l,wfS,wz,wA,wt,w0,wf,w0l,w6k]⟩,⟨[r3H,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rgO,rm7,r1h,r4E,r3,r1X,r0,rdS],[3,wt,w6l,w6j,w81,w06,wt,w6i,w0x,w50,w0l,wz,w81,w6k,wA,wt,w0,w0l,wf]⟩,⟨[r3H,rd,rq,r2,rhU,r1,ra,rf,r5,ri,rb,r1h,rT,r4E,r3,r1X,rdR,r0,rar],[3,wt,w6l,w6j,wfS,w06,wt,w6i,w0x,w50,w0l,w6k,w81,wA,wt,w0,wf,w0l,wz]⟩,⟨[r3H,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r1h,rm,r5,rh,rrU,r4k,r1X,r0,r5f],[3,0x10d4eaf3ea4ba83ab2a6a000,0x21bc095595c4e10c268f4000,w0l,w1m,w2w,w1S,w06,w1S,w7Z,0x10da0329e637496ee028400d,-0xd352afee159fe1f9de22000,w0x,wf,wz,wA,w0,w0l,w82]⟩,⟨[r3H,rf,rm,rme,rX,rd,r1,ra,r5,r1h,r7,rp,ry,r0x,r7A,r4K,r1X,r0,r8l],[3,w2w,waV,w83,0x1515b53f12b6870ff82f8000,w1S,w06,w1S,w0x,waW,0x2625231d83630cd3d0f5c000,w7W,w0l,wf,wz,wA,w0,w0f,w82]⟩,⟨[r3H,r0w,rd,r5,rU,r2,r8l,r1,ra,r28,r1h,rm,ry,r0x,r7A,r4K,r1X,r0,rf],[5,-0x3c426d08b4ccb4897488000,w1K,w1i,wfT,w83,w52,w27,w1K,w53,w4h,w53,w2k,w10,w28,w29,w2a,w2v,w84]⟩,⟨[r3H,r5,rd,rsp,r0d,rf,r1,ra,r8l,r3w,r1h,rm,ry,r0x,r7A,r4K,r7,r1X,r0],[3,w0x,w1S,w83,w6m,w2w,w06,w1S,w82,w7V,waW,waV,w0l,wf,wz,wA,waM,w0,w0f]⟩,⟨[r3H,rN,rm,rb,rX,rd,r1,ra,r5,r1h,r7,rp,rf,r0x,r7A,r4K,r1X,rme,r8l],[3,w0l,waV,w0f,0x1de7e8ceedf2de9f4cfc8000,w1S,w06,w1S,w0x,waW,0x1d52ef8da826b5447c28c000,w6o,w2w,wf,wz,wA,w0,w83,w82]⟩,⟨[r3H,r2,rd,r0d,rr,r8l,r1,ra,rN,r3w,r1h,rm,r5,r0x,r7A,r4K,rb,r1X,r3],[5,waX,w1K,0xaae1b3547de6a711bd4000,w85,w52,w27,w1K,w2k,w1q,w4h,w53,w1i,w10,w28,w29,w2v,w2a,w84]⟩,⟨[r3H,rj,rm,r1E,ra,roF,r1,rp,r5,r1h,rsq,ry,rg,rh,r2f,r1u,r3Y,r0,r8R],[1,wfU,wfV,wfW,wfX,wfY,wQ,wfZ,w04,wg0,wg1,wq,0xda075d168f3f0ceae697000,w0,wb,wc,wd,wX,wg2]⟩,⟨[r3H,rk6,rm,r3G,rf,r3Z,r5,ry,r2,r0U,r3,rh,r2f,r1u,rU,r3Y,r0,r8R],[1,w1K,wt,wt,w51,0x25a2d8c4594ee420f9e2aaf,w04,wq,0x1418ecba48f154d2f6f28000,wQ,wt,w0,wb,wc,w7W,wd,wX,wg3]⟩,⟨[r3H,ry,rf,r2,rd,r8R,r1,ra,rm,r1h,r5,rU,r9s,rh,r2f,r1u,r3,r3Y,r0],[5,w2k,w85,0x1de5af17494a852cce04c000,w1K,w52,w27,w1K,w53,w4h,w1i,wfT,w1q,w10,w28,w29,0x3c426d08b4ccb4897488000,w2a,w2v]⟩,⟨[r3H,r0q,rj,r8S,rd,re,r1,ra,rm,r1h,rU,ry,rh,r2f,r1u,r7,r3Y,r0,r8R],[1,w04,0x1be4e8a761775e8358adf800,0x1148cb4c47f1bc7c43008000,wg4,0x3e50aeef55a6ba8c3894800,wQ,wg4,-0x111ba14e861e9c03a2960000,0x1f0727011813a71726a2aaaf,w7W,wq,w0,wb,wc,0x192bb19f59bba9bf8624c000,wd,wX,0x5cc7fd1adc60172189e1f88]⟩,⟨[r3H,ryb,roE,r7,r3w,ri,r1,r5,rd,r1h,rm,ry,rh,r2f,r1u,ra,r3Y,r0,r8R],[3,w2w,0x125249b390307f6f01f70000,0xa9148dcfd127580a74c8800,w6n,w6m,w06,w0x,w2Z,0xb86c15d2f38bdf8f802500d,-0xa8b8a1885dab864a9cf2800,w0l,wf,wz,wA,w2Z,w0,w0f,0x1f535810dee4c271e06fa98]⟩,⟨[r3H,rj,rm,r1E,ra,roF,rN,r1,rp,r5,r1h,rb,rg,rh,r2f,r1u,r3Y,rsq,r8R],[1,wfU,wfV,wfW,wfX,wfY,wq,wQ,wfZ,w04,wg0,wX,wg5,w0,wb,wc,wd,wg1,wg2]⟩,⟨[r3H,rd,rm,rN,r3w,r5,r1,ri,r3,r63,r1h,r2,rh,r2f,r1u,rb,r3Y,ra,r8R],[5,w1K,w53,w2k,w1q,w1i,w27,w85,w84,wg6,w4h,waX,w10,w28,w29,w2v,w2a,w1K,w52]⟩,⟨[r3H,rmf,rm,r5,rd,r1E,r1,ra,rr,rmg,r1h,rp,ry,r0x,r8F,r4E,r5l,r0,r9t],[1,0x6d063da6eb1c3db5dbfa000,-0x33ffc775fcc4e9d2b06bc00,w04,0x1bdd9730767408db31fd800,0x43dc3b777c998462e8fc00,wQ,0x24591e9f660739678f1d000,0x2ccf87d70ea0fb731adf800,0x6c3602ee4159380efd18400,0x34fdd52cb6f0c4a378422af,0x2fc203be84fb518c81dc000,wq,w0,wb,wc,wd,wX,0x9bc27670baaa76f9862988]⟩,⟨[r3H,rmf,rm,r5,rX,r1E,r1,ra,rr,rmg,rN,rp,rb,r0x,r8F,r4E,r5l,r1h,r9t],[3,0x1ee444417880cee44bfdf000,-0x5d4cc234ebc9a98ae0c8e00,w0x,0xfbe10a39ebb511aebdb400,0x4b6bdf5371e1dcbfbc29a00,w06,0x96d7bea6e3c3b97f7853400,wg5,0x183549cf7ce90bc1a27c3200,w0l,w6o,w0f,wf,wz,wA,w0,0x2194572c0fc8261007d1c0d,0x12c15d82f69472fc9668b98]⟩,⟨[r3H,rm,rd,r1h,r3w,rN,r1,r3,r63,ri,r2,ra,r0x,r8F,r4E,rb,r5l,r5,r9t],[5,w53,w1K,w4h,w1q,w2k,w27,w84,wg6,w85,waX,w1K,w10,w28,w29,w2v,w2a,w1i,w52]⟩,⟨[r3H,r1C,rp,r3,rH,rE,r3Z,rf,r0U,rm,rb,r2,rh,r3m,r1M,r1X,r0q,r59],[27,waY,waZ,wb0,wb1,wb2,wb3,wb4,wb5,wb6,wb7,wb8,wb9,wba,wbb,w4b,wbc,-0x2ea7086c4191e587ad2ecca8]⟩,⟨[r3H,rm,rmh,roH,re,rsr,r3Z,r0U,roM,r4O,r4,r9,rh,r3m,r1M,r1X,r0,r59],[1,wg7,0x13e5771a47e487de86df8800,0xaa0ce92be6c4e48e2e34000,0x71cf5dfe723662754f38800,0x1f23b79980db425231cdc800,0xa35d78ae721fcf1db6daaaf,wQ,w04,wg7,w1H,w26,w0,wb,wc,wd,wX,-0x30d4c057e5256244a371078]⟩,⟨[r3H,r13,rmh,r2,rp,rj,r1h,r1,rdU,rm,r4,rg,rh,r3m,r1M,r1X,r0,r59],[1,w18,0x18d83be47080ab643a145000,weW,w51,0x1258b7f103e7b167ad2bc800,0x16ac1f612329848a412bbaaf,wQ,0x133a89e5cd0753c2cf404800,-0xcee1d7e8ba98abd2fda8800,wq,0x24e4876e330a93c647da5800,w0,wb,wc,wd,wX,0x387b823db6af003803d5188]⟩,⟨[r3H,r13,rf,r3,r2,rm,r3Z,r0U,rdV,r4,r9,rh,r3m,r1M,r3G,r1X,r0,r59],[1,w18,w51,wbd,0x10647ae9629faaedce360000,wbd,wg8,wQ,wg9,w1H,w26,w0,wb,wc,w4W,wd,wX,w0Z]⟩,⟨[r3H,rgT,rf,rr,rss,rdV,rm,r3Z,r1Q,r0U,r4,r9,rh,r3m,r1M,r1X,r0,r59],[31,w7Z,0xa908bf8a0c9eee2561da3800,0x103253f6d37bd87cc8a17c000,0xbdbb26bb381269e72f94000,0x8c7bd925f024a187466a8000,0x10386fcd4e666631854128000,0x1a43aa1c73bc4391cf583ab31,0xace414160a0bf8f6f4b8c000,0xc5a6afc522111a276542a99e,0x8acbdae1b27a650059676000,0x466ecb46cf66be698832a000,0x9aa515fca1a1ebbc35a15d9,0xe5d3ed562ce6981d07b3e9,0x6886bfad50a6969fd7825bd,0x338c5ca98b35f93ebc8b1f3,0x88ba1f35c6274d2da2698000,-0x62e0dc77e48b79d17da38e88]⟩,⟨[r3H,r1Q,rm,rr,r3,r1,r9s,rst,r2,r4,r9,rh,r3m,r1M,r0U,r1X,r0,r59],[1,0x35c855c01afd0e6f408c000,-0x9760c7e4d0914ddcf50000,w51,0x322fe976ae9291598dfc800,0x45edd2bbdcab38bd8735551,0x3f3e623e6806234d0fdc000,w04,w2Z,w1H,w26,w0,wb,wc,0x2015a0c2a886e54649f5551,wd,wX,wg3]⟩,⟨[r3H,rgU,rr,r1Q,rm,r0U,r3Z,r2,r8S,r4,r9,rh,r3m,r1M,rdV,r1X,r0,r59],[3,w4Y,wga,0x11670ea15a07e2c8b2ac2800,0xac55d8a0fbc211122376000,w06,0xbfa684042fb8f51e8d2c00d,wgb,0x3fc3b38eeecdaa62a374800,w2l,w2m,wf,wz,wA,0x1076d0b25f924664f9572000,w0,w0f,w2u]⟩]
theorem Q8:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r3H,r13,rf,r0w,rm,r3Z,r2,r0U,rdV,ri,r4,rh,r3m,r1M,r28,r1X,r0,r59],[1,w18,0x141c5bda9626f61df154c800,-0xad7b3530caebc884d588000,wbd,wg8,0x16b0e750a3fd73f36d9bc000,wQ,wg9,w1m,wq,w0,wb,wc,w4W,wd,wX,w0Z]⟩,⟨[r3H,r29,rm,r8S,r1h,r1,rdU,r40,rr,r4,r9,rh,r3m,r1M,r2,r1X,r0,r59],[3,w4Y,-0x5b173284fd62553d71fc000,w2Y,0x1d2937cc32f97d752a3800d,w06,0x20eda164bf248cc9f2ae4000,0xf03deefa759c63b9550800,wga,w2l,w2m,wf,wz,wA,wgb,w0,w0f,0x466a9586844746ae1f34e98]⟩,⟨[r3H,r0K,r7,r3,rm,rE,r3Z,r0L,r0U,r4,r9,rh,r3m,r1M,rf,r1X,r0,r59],[3,w0x,w54,w55,w56,w57,w58,w31,w06,w2l,w2m,wf,wz,wA,w59,w0,w0f,wgc]⟩,⟨[r3H,r0K,r3,r0U,r0L,rm,r3Z,r7,rE,r4,r9,rh,r3m,r1M,rf,r1X,r0,r59],[3,w0x,w55,w06,w31,w56,w58,w54,w57,w2l,w2m,wf,wz,wA,w59,w0,w0f,wgc]⟩,⟨[r3H,r1C,rp,r3,rH,rf,r3Z,rE,r0U,rm,rb,r2,r0x,r8m,r4k,r3Y,r0q,r7b],[27,waY,waZ,wb0,wb1,wb4,wb3,wb2,wb5,wb6,wb7,wb8,wb9,wba,wbb,w4b,wbc,wgd]⟩,⟨[r3H,r13,rm,r7,r1Q,r3,r3Z,r0U,rf,r4,r9,r0x,r8m,r4k,rH,r3Y,r0,r7b],[3,w4Y,wge,wgf,w7L,wgg,wbe,w06,wgh,w2l,w2m,wf,wz,wA,wgi,w0,w0f,wbf]⟩,⟨[r3H,r29,r0U,rX,rE,r3Z,r2,r40,rr,r4,r9,r0x,r8m,r4k,rm,r3Y,r0,r7b],[9,0xcb3cf5e836121ed1df4000,w7A,0x491fbeeeeb2dd63a9536000,0x1c5ba575d071af66495ae000,0x301975c09ce212bc7ca0027,0x6a0a996e492a0c399be8800,0x125c9632c87536d226373800,0x9e8cc476e7c137156d0f8000,0x284bb328c0340cce8d91a000,0x1472bf2512ec47cc0ec46000,w4b,w4V,w7C,0x489092d770857b9b0004c000,wf,w7B,0xb7e3d02568e0c56d028c438]⟩,⟨[r3H,r0K,r7,r3,rm,rE,r3Z,r0L,r0U,r4,r9,r0x,r8m,r4k,rf,r3Y,r0,r7b],[3,w0x,w54,w55,w56,w57,w58,w31,w06,w2l,w2m,wf,wz,wA,w59,w0,w0f,w86]⟩,⟨[r3H,r0K,r7,r0U,r0L,r3,r3Z,rm,rE,r4,r9,r0x,r8m,r4k,rf,r3Y,r0,r7b],[3,w0x,w54,w06,w31,w55,w58,w56,w57,w2l,w2m,wf,wz,wA,w59,w0,w0f,w86]⟩,⟨[r3H,r1C,rp,r3,rH,rf,r3Z,r0U,rm,rE,rb,r2,r0x,r9K,r4k,r3Y,r0q,rc3],[27,waY,waZ,wb0,wb1,wb4,wb3,wb5,wb6,wb2,wb7,wb8,wb9,wba,wbb,w4b,wbc,wgd]⟩,⟨[r3H,r13,rm,rf,r1Q,r3,r3Z,r0U,r7,rH,r4,r9,r0x,r9K,r4k,r3Y,r0,rc3],[3,w4Y,wge,wgh,w7L,wgg,wbe,w06,wgf,wgi,w2l,w2m,wf,wz,wA,w0,w0f,wbf]⟩,⟨[r3H,r29,rf,r0U,r5u,r2,r3Z,rH,rj,r4,r9,r0x,r9K,r4k,rm,r3Y,r0,rc3],[3,w4Y,0x12aefe94f767d0603eba1800,w06,0x3f6f1967af5230070014000,0xa2cd19fb830d5e13b9b4000,wbe,0x702eee06f6c6142e0e38000,0x1d86707292e38af50f40000,w2l,w2m,wf,wz,wA,-0x2a575de5b5ee711663d8000,w0,w0f,wbf]⟩,⟨[r3H,r0K,rE,r3,rm,r0L,r3Z,r7,r0U,r4,r9,r0x,r9K,r4k,rf,r3Y,r0,rc3],[3,w0x,w57,w55,w56,w31,w58,w54,w06,w2l,w2m,wf,wz,wA,w59,w0,w0f,w86]⟩,⟨[r3H,r0K,r7,r0U,r0L,r3,r3Z,rm,rE,r4,r9,r0x,r9K,r4k,rf,r3Y,r0,rc3],[3,w0x,w54,w06,w31,w55,w58,w56,w57,w2l,w2m,wf,wz,wA,w59,w0,w0f,w86]⟩,⟨[r3H,rp,rm,r3,r0f,rH,rf,ra,r2,rd,r5,rb,rg,r0x,r2f,r1u,r1X,r0,rk9],[1,wgj,wgk,wgl,-0x6603737e85321e03d12aaa2,wgm,wgn,w87,wgo,w87,w04,wq,wgp,w0,wb,wc,wd,wq,-0x67a09dab6f16bec35bf57d1]⟩,⟨[r3H,rp,r1Y,r3,rH,rf,rm,ra,r2,rd,r5,rb,rg,r0x,r2f,r1u,r1X,r0,rka],[3,0x4eee55e242bc87a22d103c0,wQ,0x11025d219464d0d92c427c40,0x6229c4bf1e6d9002d2bbb50,0x27c2eb8b1661d1c7a771bc0,-0x4eee55e242bc87a22d103c0,wgq,0x818d37313150d0701754000,wgq,w0x,w0l,0x12adb570a907ee65e9acb40,wf,wz,wA,w0,w0l,-0xd0de6583c8121e4642b5cd1]⟩,⟨[r3H,rp,rm,r3,rH,rkb,rf,ra,r2,rd,r5,rb,rg,r0x,r2f,r1u,r1X,r0,rkc],[1,wgj,wgk,wgl,wgm,wQ,wgn,w87,wgo,w87,w04,wq,wgp,w0,wb,wc,wd,wq,0x19d2a2ce9e4a0bf8acad2f]⟩]
theorem Qq:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r3H,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rkd,rm6,r4K,r3Y,rcG,r0,r1h],[15,w88,w6q,w2I,w4g,w89,w2D,w2I,w6p,w6r,w2H,w4d,w1J,wgr,w2E,w2F,w10,w30,w1J,w80]⟩,⟨[r3H,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rgO,rke,r1h,r4E,r1X,r0,rdS],[15,w88,w6q,w2I,w4g,w89,w2D,w2I,w6p,w6r,w2H,w4d,w1J,w2E,w89,w80,w2F,w10,w1J,w30]⟩,⟨[r3H,rq,r3,rd,rX,rm9,r1,ra,rf,r2,r5,rp,rb,r1h,r10,r4E,r1X,rcG,r0,rar],[15,w88,w6q,w2I,w4g,wgr,w2D,w2I,w6p,w6r,w2H,w4d,w1J,w80,w89,w2F,w10,w30,w1J,w2E]⟩,⟨[r3H,rq,rx,rd,r0b,r10,r1,ra,rf,r2,r5,rp,rb,rc2,r0U,rcF,r8,rcG,r0,rar],[1,0x15db7bea29a99414550af6c,0x1c7e8aecb471a6472ac68a4,wgs,0xcd7a0085575b39ff3b3bac,w0,0x5aea438cd7aa1209303ad89,wgs,0x8476ca237e01460ff94f0a4,0xa8c0106a280746a53477c88,w04,0x13f444e6ca888183a3d2c1c,wq,wd,0xb192ff1ad880bfaa0efd19,wc,0x1572540d2c8ed158cd339f4,w0,wq,wb]⟩]
theorem Q02:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r3H,rd,rq,r2,rT,rf,ra,r0U,r5,ri,rb,rma,r0Z,rrY,rdR,r1I,r1n,rrZ,r0,r9L],[3,wt,w6l,0x12af71b3d03d87d6d312d46a,wgt,w2w,wt,w06,w0x,0xc405fe3e3fa3b3abd8572c,w0l,wA,0x50c55188369fb9da376146a,wz,wf,w4V,0x66ee76291d99b6a2efff46a,w0,w0l,0x1367cc8caf99b902f887ee4b]⟩]
theorem Q0p:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r3H,rq,r3,rd,rX,r10,r2,ra,rf,r0U,r5,rp,rb,rs0,rh,rmb,rcG,r6b,rhV,r0,r9L],[15,w88,w6q,w2I,w4g,0xaff9c03f0794d1f2229f295,w6r,w2I,w6p,w2D,w2H,w4d,w1J,w2F,0x1d2568c6b4266b75e9ee,w2E,0x4ad2300aeb14a346eef7b7b,0x14d9efdaea44679b6870d6b,w10,w1J,0x923b7630475c1ad88f93ffbf]⟩,⟨[r3H,r0U,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rs1,r5,r8,rhW,rs2,r0g,rhV,r0,r9L],[3,w06,0x6aadcb4969ed87e7491bcc8,w4V,0x4414d3548e240b4f68d239c,wgt,wgu,wgu,0x56a06e8a12c48ddebd8c4d0,0xe1484f1a49ea517bae0d330,0xf4e081d36d1404743fa1236,w0l,wz,w0x,0x1373a547db284c6e7e0d49e,wf,wA,w1m,w0,w0l,0x1c3460adc3cced3a9d07d1e7]⟩,⟨[r3H,r0U,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rma,r5,rhW,r8,rmb,r0g,rhV,r0,r9L],[3,w06,0x3fd9ba08c69a73120fed9c0,0x143b1cd738e66fbbd7217d2,0x3d6b97399276c0f930cf10,0x1322ca0c138da90e9c8e3c4,wgv,wgv,0xf84c08cc1e64344b2fec0,0x136f0719b90907b262069940,0x16aa7b1452e387dbe9ce028c,w0l,wA,w0x,wf,0x5e66c378f8f9b0e3a21e1ec,wz,w1m,w0,w0l,0x18307f0fb47d23469fab7d5b]⟩]
theorem Q08:WidePrice73.allOkay73 21 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem QJ:WidePrice73.allOkay73 1 C16=true:=by decide +kernel
abbrev C17:_L:=[⟨[r2,rgP,r5y],[2,1,1]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem Q0i:WidePrice73.allOkay73 2 C17=true:=by decide +kernel
abbrev C18:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rhY,reA],[-1,1]⟩,⟨[r0s,r7C],[1,-1]⟩,⟨[r0s,rbq],[1,1]⟩,⟨[r8T,r0s],[-1,1]⟩,⟨[r8T,r7C],[1,-1]⟩,⟨[r8T,rbq],[1,1]⟩,⟨[r0s,rbr],[1,1]⟩,⟨[r8U,rbr],[1,1]⟩,⟨[r0s,r8V],[1,1]⟩,⟨[r8U,r8V],[1,1]⟩,⟨[r7C,r8V],[1,1]⟩,⟨[r0s,r8W],[1,1]⟩,⟨[r8U,r8W],[1,1]⟩,⟨[r7C,r8W],[1,1]⟩]
theorem Qm:WidePrice73.allOkay73 3 C18=true:=by decide +kernel
abbrev C19:_L:=[⟨[reB,rkj,rdW,rkk,rfE,rkl],[4,8,-4,4,8,1]⟩]
theorem Q0s:WidePrice73.allOkay73 5 C19=true:=by decide +kernel
abbrev C20:_L:=[⟨[r75,r4D,r5q,rmi,rc4,r8G,rmj],[10,-6,-6,10,2,12,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q0j:WidePrice73.allOkay73 6 C20=true:=by decide +kernel
abbrev C21:_L:=[⟨[r1o,rgV,rfF,rgW,r5q,rg,rgX,rgY],[22,17,62,1,-62,2,2,-4]⟩]
theorem Q0q:WidePrice73.allOkay73 7 C21=true:=by decide +kernel
abbrev C22:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rgZ],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rh0,r8G],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rh1,r3,r6o,r6w,r6x,r9u],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2m,r9g,r27,r2,r3,roN,r7,roO,roP],[2,-6,6,14,6,10,2,12,1]⟩,⟨[r44,ra4,r7,roQ,r3,ras,rkm,rg,roR],[-6,6,6,10,2,12,2,14,1]⟩]
theorem QU:WidePrice73.allOkay73 8 C22=true:=by decide +kernel
abbrev C23:_L:=[⟨[rmk,rhZ,rml,rmm,rc6,ra,r1r,rmn,rfG,ri0],[16,2,-6,6,6,14,2,1,12,6]⟩,⟨[r5m,ra,r7L,r0d,r3,rc7,r7,r9u,rcH,rcI],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[r2,r4D,rfH,r8G,r1r,reC,rdX,reD,r2O,rfI],[14,-6,6,12,6,2,16,6,2,1]⟩,⟨[r44,r9v,rg,rkn,rko,r1,r9M,rkp,ras,rkq],[-4,24,56,20,8,8,4,24,8,-1]⟩,⟨[r44,r54,rg,rmo,r3,rmp,r9M,rdY,ras,rmq],[-6,10,2,10,14,2,6,6,12,1]⟩,⟨[r5m,r7L,r0d,r3,rc7,r7,r9u,rcH,ra,rcI],[6,2,10,6,-6,2,12,10,14,1]⟩,⟨[r2,r4D,rfH,r8G,r1r,rdX,reD,r2O,reC,rfI],[14,-6,6,12,6,16,6,2,2,1]⟩]
theorem QK:WidePrice73.allOkay73 9 C23=true:=by decide +kernel
abbrev C24:_L:=[⟨[r3C,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1b,r0],[1,w3w,wu,w19,wY,w32,w0j,wF,w2b,wk,wl,wm,wn,we]⟩,⟨[r3C,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w3w,wu,w19,wY,w32,w0j,we,w2J,wk,wl,wm,wn,wF]⟩,⟨[r3C,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1S,r0],[1,w3w,wu,w19,wY,w32,w0j,wF,w2b,wk,wl,wm,wn,we]⟩,⟨[r3C,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1S],[1,w3w,wu,w19,wY,w32,w0j,we,w2J,wF,wk,wl,wm,wn]⟩,⟨[r3C,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,r4Z,r1b,r0],[1,w3w,wu,w19,wY,w32,w0j,wF,w2b,wk,wl,wm,wn,we]⟩,⟨[r3C,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r4Z,r1b],[1,w3w,wu,w19,wY,w32,w0j,we,w2J,wF,wk,wl,wm,wn]⟩,⟨[r3C,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,r4Z,r1S,r0],[1,w3w,wu,w19,wY,w32,w0j,wF,w2b,wk,wl,wm,wn,we]⟩,⟨[r3C,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r4Z,r1S],[1,w3w,wu,w19,wY,w32,w0j,we,w2J,wF,wk,wl,wm,wn]⟩,⟨[r3C,ru,rc,r1,r6,re,r0d,rb,r1e,r0h,r15,r4Z,rk,r0a,r0,rO],[3,w33,w3x,wL,276761600,w33,w5a,w5b,w0j,w6,w8,w9,w33,wa,49842432,-78462613]⟩,⟨[r3C,ru,rc,r1,r6,re,r0d,rb,r1e,r0h,r15,r4Z,rk,r1S,r0,rO],[3,w33,w3x,wL,276761600,w33,w5a,w5b,w0j,w6,w8,w9,w33,wa,49842432,-78462613]⟩,⟨[r3C,r1e,ru,rc,r1,r6,re,r0d,rb,r0h,roS,r5N,rk,r3N,r0,rbs],[3,w0j,w33,w3x,wL,276761600,w33,w5a,w5b,w6,w8,w9,w33,wa,49842432,78462613]⟩,⟨[r3C,rk,r0n,r1,r2,r0J,r5,ri,rb,r0h,r1V,r11,r0b,r3N,r0,r8H],[3,w1r,w2n,wL,w6s,w34,w0b,w6t,wo,w6,w8,w9,wu,wa,wo,92760660]⟩,⟨[r3C,rk,r0n,r1,r2,r0J,r5,ri,rb,r0h,r1V,r11,r0b,r1S,r0,r8H],[3,w1r,w2n,wL,w6s,w34,w0b,w6t,wo,w6,w8,w9,wu,wa,wo,92760660]⟩,⟨[r3C,rk,r0n,r1,r2,r0J,r5,ri,rb,r0h,r1V,r4Z,r0b,r3N,r0,r8H],[3,w1r,w2n,wL,w6s,w34,w0b,w6t,wo,w6,w8,w9,wu,wa,wo,92760660]⟩,⟨[r3C,rk,r0n,r1,r2,r0J,r5,ri,rb,r0h,r1V,r4Z,r0b,r1S,r0,r8H],[3,w1r,w2n,wL,w6s,w34,w0b,w6t,wo,w6,w8,w9,wu,wa,wo,92760660]⟩,⟨[r3C,rk,r0n,r1,r2,r0J,r5,ri,rb,r0h,r1V,roT,r0b,roU,r0,rc8],[3,w1r,w2n,wL,w6s,w34,w0b,w6t,wo,w6,w8,w9,wu,wa,wo,82182912]⟩]
theorem Qt:WidePrice73.allOkay73 16 C24=true:=by decide +kernel
abbrev C25:_L:=[⟨[r3C,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r15,r0O,r0a,r20,rO],[9,23075200,772346496,539959680,125529088,357415296,w8a,1324305280,791017856,830707200,377721472,73253142,w5c,31733244,23775660,10153088,-375685055]⟩,⟨[r3C,r1e,rn,rk,rc,re,r1,r1H,ri,r2,r0h,r15,r0O,r4,r0a,r0,rO],[3,w0j,w2K,w2K,w3x,w3y,wL,w2K,w5a,394906624,w6,w8,w9,w5b,wa,w0c,-203956501]⟩,⟨[r3C,r2x,rc,r3,r6,r1,ru,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[1,w0s,w3z,w2o,w6u,wY,w13,wF,w4i,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r1x,r6,re,r1,rc,r8,r3,r4,r9,r0h,r15,r0O,rn,r0a,r0,rO],[1,w0s,w4j,wD,wY,w5d,w2o,w5e,w5f,w35,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r8,r6,re,r1,rn,rg,r1a,rc,r4,r0h,r15,r0O,r3,r0a,r0,rO],[1,9230080,w3A,wD,wY,wD,w2b,w0s,63426816,wF,wk,wl,wm,wF,wn,we,w0F]⟩,⟨[r3C,r3u,r9,rc,r0S,r1,r6,r3,r4,r0h,r15,r0O,re,r0a,r0,rO],[1,w0s,9821952,44966656,w2o,wY,w6u,83070720,55972352,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r1k,re,r6,rg,r1,r3,r7,rc,r4,r0h,r15,r0O,rn,r0a,r0,rO],[3,w2L,w13,w6v,w3x,wL,184601600,w13,w2M,wo,w6,w8,w9,w4k,wa,w0c,w2p]⟩,⟨[r3C,r1y,re,r6,rn,r1,r3,r7,rg,r4,r0h,r15,r0O,rc,r0a,r0,rO],[3,461504,w13,428134912,wD,wL,221521920,129221120,w3x,wo,w6,w8,w9,w2M,wa,w0c,w2p]⟩,⟨[r3C,r8,r3,r6,r1,rc,r1v,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[1,17868288,148273152,w4j,wY,w3B,w0s,wF,75024384,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r1x,r6,r3,r8,r1,rn,rc,r4,r9,r0h,r15,r0O,re,r0a,r0,rO],[1,w0s,w4j,w5e,w2o,wY,wD,w5d,w5f,w35,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r1K,r3,r8,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[1,w0s,w13,w4k,wY,w3z,w3A,wF,w4i,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,rn,r1a,r6,r1,rc,re,r3,r4,rg,r0h,r15,r0O,r8,r0a,r0,rO],[1,wD,w0s,w3A,wY,63426816,wD,wF,wF,w2b,wk,wl,wm,9230080,wn,we,w0F]⟩,⟨[r3C,r00,r1p,r6,r1,rc,r8,r3,r4,rg,r0h,r15,r0O,r0a,r0,rO],[1,w2L,w2L,w3A,wY,w3z,wD,50765440,wF,w4i,wk,wl,wm,wn,we,w0F]⟩,⟨[r3C,r1w,r8,r3,r6,r1,rc,r00,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[13,w0j,369203200,747636480,1621422592,2139092150,1018380288,w0s,599955200,612256768,105810094,25990419,45836908,w4l,34342620,1199910400,-419998683]⟩,⟨[r3C,r1k,r6,r3,re,r1,rc,rn,r4,rg,r0h,r15,r0O,r8,r0a,r0,rO],[3,w2L,w6v,156911360,w13,wL,190280448,w4k,wo,w6w,w6,w8,w9,w2o,wa,w0c,w2p]⟩,⟨[r3C,r1t,r8,r00,r3,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[7,w2L,221521920,w0s,378433280,1151818850,508598272,912834048,323052800,250156032,56974666,13994841,24681412,we,18492180,646105600,-226153137]⟩,⟨[r3C,r1y,r6,rn,r3,r1,rc,re,r4,r9,r0h,r15,r0O,r8,r0a,r0,rO],[3,461504,428134912,wD,156911360,wL,153360128,w13,149456896,11005696,w6,w8,w9,64610560,wa,w0c,w2p]⟩,⟨[r3C,r01,r6,r3,rc,r1,r2N,r1v,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,w4k,612736512,313822720,33369088,wL,we,w36,214067456,75616256,w6,w8,w9,wa,w0c,w2p]⟩,⟨[r3C,rx,r3,r7B,r2N,r6,r1,rr,r2,r4,r9,r0h,r15,r0O,r0a,r0,rO],[1,w19,wD,w0s,w13,56564224,wY,292995072,73840640,100939008,w3B,wk,wl,wm,wn,we,w0F]⟩,⟨[r3C,r00,r1p,r6,r3,r1,rg,rc,r4,r8,r0h,r15,r0O,r0a,r0,rO],[1,w2L,w2L,w3A,50765440,wY,w4i,w3z,wF,wD,wk,wl,wm,wn,we,w0F]⟩,⟨[r3C,r1w,r2N,r6,r8,rx,r1,rr,r00,r4,r9,r0h,r15,r0O,r0a,r0,rO],[13,w0j,w4l,1621422592,710716160,270743808,2139092150,2036760576,w0s,1312207104,712251904,105810094,25990419,45836908,34342620,1199910400,-419998683]⟩,⟨[r3C,r1t,r2N,rx,r6,r8,r1,rr,r0S,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,461504,w13,33369088,w6v,166141440,wL,435941376,wD,w1A,w1B,w6,w8,w9,wa,w0c,w2p]⟩,⟨[r3C,r00,r0j,rk,r6,r1,r2,re,r4,r9,r0h,r15,r0O,r0r,r0a,r0,rO],[1,w0s,220338176,137267456,56564224,wY,366835712,155727616,100939008,w3B,wk,wl,wm,w13,wn,we,w0F]⟩,⟨[r3C,r2y,r9,rk,rc,r6,r1,r0S,r3,r4,r0h,r15,r0O,r0a,r0,rO],[1,w0s,9821952,wD,44966656,w6u,wY,w2o,wD,55972352,wk,wl,wm,wn,we,w0F]⟩,⟨[r3C,r4,r3,rc,r1,ru,r1v,r6,r8,r0h,r15,r0O,rK,r0a,r0,rO],[1,wF,110760960,w3B,wY,37512192,w0s,166733312,17868288,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,rn,r1x,r8,rc,r1,r3,re,r4,r9,r0h,r15,r0O,r6,r0a,r0,rO],[1,wD,w0s,w2o,w5d,wY,w5e,wD,w5f,w35,wk,wl,wm,w4j,wn,we,w0F]⟩,⟨[r3C,r1K,r6,r3,r1,r8,rc,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[1,w0s,w3A,w13,wY,w4k,w3z,wF,w4i,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r1a,r6,rn,r3,r1,r8,rc,r4,rg,r0h,r15,r0O,re,r0a,r0,rO],[1,w0s,w3A,wD,wF,wY,9230080,63426816,wF,w2b,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,r0h,r15,r0O,r0a,r0,rO],[11,w36,14768128,114552064,147681280,1810001050,1582134784,799225856,1155407872,1110329088,602674688,89531618,21991893,38785076,29059140,w8b,-355383501]⟩,⟨[r3C,r1w,r8,r3,r6,r1,rc,r02,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[25,7384064,738406400,1486042880,3112440320,4113638750,1964103680,w0s,1153760000,1188776960,203480950,49981575,88147900,443043840,66043500,2307520000,-807689775]⟩,⟨[r3C,r1k,re,rx,r8,r1,r6,rn,rr,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,w2L,w13,33369088,184601600,wL,w6v,w4k,380560896,w1A,w1B,w6,w8,w9,wa,w0c,w2p]⟩,⟨[r3C,r1t,r8,r02,r3,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[13,w0s,443043840,w0s,747636480,2139092150,944539648,1695263232,599955200,464575488,105810094,25990419,45836908,221521920,34342620,1199910400,-419998683]⟩]
theorem Q2:WidePrice73.allOkay73 17 C25=true:=by decide +kernel
abbrev C26:_L:=[⟨[r3C,r1y,re,rn,r3,r1,r6,r8,rr,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,461504,w13,wD,3551232,wL,428134912,w2M,306720256,w1A,w1B,w6,w8,w9,wa,w0c,w2p]⟩,⟨[r3C,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,25530688,2042455040,514453120,2810295360,w3C,2364468160,2159552,3976932480,w2c,w4m,w3D,w3E,2064050560,w3F,1384512000,-484613865]⟩,⟨[r3C,r02,r1K,r3,rk,r1,r0j,r2,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[5,8150304,1079776,540567520,1482731520,w3G,1688928640,2134755840,w5g,w37,w3H,w3I,w3J,662822080,w3K,w5h,-161537955]⟩,⟨[r3C,r02,r1p,rk,r0j,r1,r2,re,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,25530688,2159552,2810295360,5045190400,w3C,6404267520,1637899200,1643658240,w2c,w4m,w3D,w3E,1977668480,w3F,1384512000,-484613865]⟩,⟨[r3C,r1w,r0j,rk,re,r1,r2,r02,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,539888,5045190400,2815694240,1632500320,w3C,6393469760,24450912,1643658240,w2c,w4m,w3D,w3E,1977668480,w3F,1384512000,-484613865]⟩,⟨[r3C,r1t,r02,rk,r1,r2,re,r0r,ri,r4,r0h,r15,r0O,r0j,r0a,r0,rO],[65,1079776,107033728,12231935360,10695460750,27751825920,7043574400,8605889280,7122519040,2999776000,529050470,129952095,229184540,21934476800,171713100,5999552000,-2099993415]⟩,⟨[r3C,r1v,r3,r6,rc,r1,r4,ru,r8,r0h,r15,r0O,rK,r0a,r0,rO],[1,w0s,110760960,166733312,w3B,wY,wF,37512192,17868288,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,rn,r1x,r3,r1,r8,re,rc,r4,r9,r0h,r15,r0O,r6,r0a,r0,rO],[1,wD,w0s,w5e,wY,w2o,wD,w5d,w5f,w35,wk,wl,wm,w4j,wn,we,w0F]⟩,⟨[r3C,r1a,r3,rn,r8,r1,rc,r6,r4,rg,r0h,r15,r0O,re,r0a,r0,rO],[1,w0s,wF,wD,9230080,wY,63426816,w3A,wF,w2b,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r09,r1p,rr,re,r1,r6,r8,r4,r9,r0h,r15,r0O,r3,r0a,r0,rO],[5,2769024,6461056,449666560,we,w3G,744325120,363284480,504695040,273943040,w3H,w3I,w3J,65914240,w3K,w5h,-161537955]⟩,⟨[r3C,r1w,r6,r3,r8,r1,rc,r09,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[19,w36,2366931456,1116839680,590725120,3126365450,1491241984,w0s,876857600,900516864,154645522,37985997,66992404,350743040,50193060,1753715200,-613844229]⟩,⟨[r3C,r1k,r8,rr,re,r1,r6,rn,r4,r9,r0h,r15,r0O,rx,r0a,r0,rO],[3,w2L,184601600,380560896,w13,wL,w6v,w4k,w1A,w1B,w6,w8,w9,33369088,wa,w0c,w2p]⟩,⟨[r3C,r1t,r3,r09,r8,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[5,692256,281517440,w2L,184601600,w3G,363284480,652024320,w37,178682880,w3H,w3I,w3J,we,w3K,w5h,-161537955]⟩,⟨[r3C,r1y,rr,rn,re,r1,r6,r8,r4,r9,r0h,r15,r0O,r3,r0a,r0,rO],[3,461504,306720256,wD,w13,wL,428134912,w2M,w1A,w1B,w6,w8,w9,3551232,wa,w0c,w2p]⟩,⟨[r3C,r09,r6,r9,r0j,re,r1,r2,r4,rk,r0h,r15,r0O,r0r,r0a,r0,rO],[1,w0s,19643904,w3B,331099136,192647936,wY,477596672,100939008,174187776,wk,wl,wm,129221120,wn,we,w0F]⟩,⟨[r3C,ru,r7,r12,r8,r1,r6,re,rb,rc,r14,r0h,r15,r0O,r1S,r20,rO],[9,772346496,539959680,125529088,357415296,w8a,1324305280,791017856,830707200,377721472,23075200,73253142,w5c,31733244,23775660,10153088,-375685055]⟩,⟨[r3C,rn,rk,rc,re,r1,r1H,ri,r2,r1e,r0h,r15,r0O,r4,r1S,r0,rO],[3,w2K,w2K,w3x,w3y,wL,w2K,w5a,394906624,w0j,w6,w8,w9,w5b,wa,w0c,-203956501]⟩,⟨[r3C,r6,r3,re,r1,rc,r8,r4,r9,r2x,r0h,r15,r0O,rn,r1S,r0,rO],[1,w4j,wD,wD,wY,w5d,w2o,w5f,w35,w0s,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,rc,rk,r6,r1,r2,r4,rg,r3,r00,r0h,r15,r0O,rn,r1S,r0,rO],[1,w19,73840640,56564224,wY,we,wF,w19,wF,w0s,wk,wl,wm,w13,wn,we,w0F]⟩,⟨[r3C,r9,rk,rc,r6,r1,r0S,r3,r4,r2y,r0h,r15,r0O,r1S,r0,rO],[1,9821952,wD,44966656,w6u,wY,w2o,wD,55972352,w0s,wk,wl,wm,wn,we,w0F]⟩,⟨[r3C,r1e,rk,rc,re,r1,rn,rg,r4,r02,r0h,r15,r0O,r2,r1S,r0,rO],[75,8638208,9412041600,5190120960,10666980480,12340916250,10039511040,2058292224,3668596992,125493888,610442850,149944725,264443700,19025160704,198130500,6922560000,-2379878285]⟩,⟨[r3C,r6,rk,rc,re,r1,rn,rg,r4,r09,r0h,r15,r0O,r2,r1S,r0,rO],[1,19643904,w5e,w3z,119991040,wY,129221120,w4i,wF,w0s,wk,wl,wm,w4l,wn,we,w0F]⟩,⟨[r3C,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r8X,r5N,r3N,r20,r3V],[9,23075200,772346496,539959680,125529088,357415296,w8a,1324305280,791017856,830707200,377721472,73253142,w5c,31733244,23775660,10153088,-375685055]⟩,⟨[r3C,r1e,rn,rk,rc,re,r1,r1H,ri,r2,r0h,r8X,r5N,r4,r3N,r0,r3V],[3,w0j,w2K,w2K,w3x,w3y,wL,w2K,w5a,394906624,w6,w8,w9,w5b,wa,w0c,-203956501]⟩,⟨[r3C,r2x,r6,r3,re,r1,rc,r8,r4,r9,r0h,r8X,r5N,rn,r3N,r0,r3V],[1,w0s,w4j,wD,wD,wY,w5d,w2o,w5f,w35,wk,wl,wm,wD,wn,we,w0F]⟩,⟨[r3C,r00,rc,rk,r6,r1,r2,r4,rg,r3,r0h,r8X,r5N,rn,r3N,r0,r3V],[1,w0s,w19,73840640,56564224,wY,we,wF,w19,wF,wk,wl,wm,w13,wn,we,w0F]⟩,⟨[r3C,r2y,r9,rk,rc,r6,r1,r0S,r3,r4,r0h,r8X,r5N,r3N,r0,r3V],[1,w0s,9821952,wD,44966656,w6u,wY,w2o,wD,55972352,wk,wl,wm,wn,we,w0F]⟩,⟨[r3C,r02,r1e,rk,rc,re,r1,rn,rg,r4,r0h,r8X,r5N,r2,r3N,r0,r3V],[75,125493888,8638208,9412041600,5190120960,10666980480,12340916250,10039511040,2058292224,3668596992,610442850,149944725,264443700,19025160704,198130500,6922560000,-2379878285]⟩,⟨[r3C,r09,r6,rk,rc,re,r1,rn,rg,r4,r0h,r8X,r5N,r2,r3N,r0,r3V],[1,w0s,19643904,w5e,w3z,119991040,wY,129221120,w4i,wF,wk,wl,wm,w4l,wn,we,w0F]⟩,⟨[r3R,r2,r1c,rf,rj,r1,r0b,r5,rb,rR,rcJ,r77,ri,r2d,r0,r0V],[1,394906624,w19,390030848,w34,wY,wu,w0j,wF,wk,wl,wm,16092672,wn,wF,136881657]⟩,⟨[r3R,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,rR,rcJ,r2u,r3,r2d,r0,r0V],[3,wu,12793388,w6x,w6y,wL,wu,w1L,w0b,w2n,wo,w6,w8,w9,wu,wa,wo,w6z]⟩,⟨[r3R,rd,rO,r2,r1,ra,rf,r1c,r5,ri,rb,rR,r7Y,r2u,r3,r2d,r0,r0V],[3,wu,w3L,w6y,wL,wu,w6x,w1L,w0b,w2n,wo,w6,w8,w9,wu,wa,wo,w6z]⟩]
theorem Q9:WidePrice73.allOkay73 17 C26=true:=by decide +kernel
abbrev C27:_L:=[⟨[r3R,r5,rd,rf,r78,r1,ra,r3,r05,r2,rb,rh,ri1,r2u,r0d,r2d,r0,ri2],[3,w0b,wu,w2N,w1L,w0W,wu,w34,w0W,1187791360,wo,w6,w8,w9,w2n,wa,wo,12793388]⟩,⟨[r3R,rd,rq,r2,r1,ra,r3,rf,r5,r1n,ry,r9O,r05,ra5,rbt,r0Z,r0,r8x],[3,wu,w5i,646176000,w0W,wu,3551232,w6A,w0b,w1A,wo,wa,w0W,w9,w6,119399168,w0c,w8]⟩,⟨[r3R,rq,r5F,r3,rN,r2,r1,rf,r5,rb,r1n,r9O,r05,ra5,rbt,r0Z,r8x],[3,w5i,w35,89933312,wo,836696320,w0W,519251968,w0b,w0c,25914624,wa,w0W,w9,w6,349559296,w8]⟩,⟨[r3R,rdZ,rU,rd,r2,r05,r1,ra,r6i,r5,r3,ry,rR,r5N,r3N,r1f,r0,rf],[3,w1L,w6A,wu,1187791360,w0W,w0W,wu,w3L,w0b,w34,wo,w6,w8,w9,wa,w0c,w2N]⟩,⟨[r3R,r05,ri,r0I,ri3,r5,r1,ra,r6i,rd,r2,ry,rR,r5N,r3N,rmr,r1f,r0],[3,w0W,w2N,119399168,w8c,w0b,w0W,wu,w3L,wu,w3y,257850368,w6,w8,w9,w1r,wa,w0c]⟩,⟨[r3R,r3,rms,r05,r0I,r2,r1,ra,r6i,ri,rd,ry,rR,r5N,r3N,r5,r1f,r0],[3,w8c,w1L,w0W,119399168,w3y,w0W,wu,w3L,w2N,wu,257850368,w6,w8,w9,w0b,wa,w0c]⟩,⟨[r3R,rN,rd,r2,rb,r1,ra,r6i,r5,r3,rdZ,rR,r5N,r3N,rU,r1f,r05,rf],[3,wo,wu,1187791360,w0c,w0W,wu,w3L,w0b,w34,w1L,w6,w8,w9,w6w,wa,w0W,w2N]⟩,⟨[r3R,ra,r7,rU,rmt,rfJ,r1,rf,r05,rd,r5,ry,rh,r0O,r0a,r2d,r0,r7o],[3,w1T,w8d,w6A,952544256,739730944,w0W,w1r,w0W,w1T,w0b,wo,w6,w8,w9,wa,w0c,-74178709]⟩,⟨[r3R,r3,rfJ,r2,rmu,rU,r1,rr,r05,r5,ry,rh,r0O,r0a,r2d,r0,r7o],[1,w4l,w19,w4n,wu,w2J,w1f,w4o,w1f,w0j,wF,wk,wl,wm,wn,we,9523705]⟩,⟨[r3R,roV,r3,r0I,rd,r1,ra,r2,r05,ri,ry,rh,r0O,r0a,r5,r2d,r0,r7o],[3,w1L,w1r,119399168,wu,w0W,wu,w3y,w0W,w2N,257850368,w6,w8,w9,w0b,wa,w0c,w3L]⟩,⟨[r3R,ra,rb,rU,rmt,rfJ,r1,rf,r05,rd,rN,r5,rh,r0O,r0a,r2d,r7,r7o],[3,w1T,w0c,w6w,952544256,739730944,w0W,w1r,w0W,w1T,wo,w0b,w6,w8,w9,wa,w8d,-74178709]⟩,⟨[r3R,rb,rfJ,r2,rmu,rU,r1,rr,r05,rN,r5,rh,r0O,r0a,r2d,r3,r7o],[1,we,w19,w4n,wu,w2b,w1f,w4o,w1f,wF,w0j,wk,wl,wm,wn,w4l,9523705]⟩,⟨[r3R,r2,r5,rU,r05,r1,ra,rr,re0,re1,rd,ry,rR,r4Z,r1S,r2k,r0,r4c],[3,w3y,w0b,w6A,w0W,w0W,wu,w2N,w1r,w8c,wu,wo,w6,w8,w9,wa,w0c,w3L]⟩,⟨[r3R,r9w,r05,rU,r5,r1,ra,r6Z,rd,rf,ry,rR,r4Z,r1S,r7,r2k,r0,r4c],[1,687380224,w1f,w2J,w0j,w1f,w5j,369865472,w5j,572927232,wF,wk,wl,wm,1207956736,wn,we,-55548359]⟩,⟨[r3R,r05,r6Z,r5,r2,r1,rr,r3,rU,ry,rR,r4Z,r1S,r8o,r2k,r0,r4c],[1,w1f,w19,w0j,w4n,w1f,w4o,312638976,w2J,wF,wk,wl,wm,wu,wn,we,9523705]⟩,⟨[r3R,r9w,r05,r7,r8p,r1,rd,ra,r6Z,ri,r5,ry,rR,r4Z,r1S,r2k,r0,r4c],[1,w32,w1f,73004544,381951488,w1f,69312512,69312512,178889728,w2J,w0j,wF,wk,wl,wm,wn,we,-7804423]⟩,⟨[r3R,r2,r5,rd,rb,r1,ra,rr,re0,rN,rU,re1,rR,r4Z,r1S,r2k,r05,r4c],[3,w3y,w0b,wu,w0c,w0W,wu,w2N,w1r,wo,w6w,w8c,w6,w8,w9,wa,w0W,w3L]⟩,⟨[r3R,r9w,rb,rU,r5,r1,ra,r6Z,rd,rN,rf,rR,r4Z,r1S,r7,r2k,r05,r4c],[1,687380224,we,w2b,w0j,w1f,w5j,369865472,w5j,wF,572927232,wk,wl,wm,1207956736,wn,w1f,-55548359]⟩,⟨[r3R,r05,r6Z,r5,r2,r1,rr,rb,rN,rU,r3,rR,r4Z,r1S,r8o,r2k,r4c],[1,w1f,w19,w0j,w4n,w1f,w4o,we,wF,w2b,312638976,wk,wl,wm,wu,wn,9523705]⟩]
theorem Qp:WidePrice73.allOkay73 17 C27=true:=by decide +kernel
abbrev C28:_L:=[⟨[r3R,r2i,r1O,rf,rd,rX,r1,ra,r3,r2,r5,rp,rb,rR,rcJ,r77,r2d,r0,r0V],[15,94252416,1266648576,w6B,w2O,w4p,w3C,w2O,w6C,w6D,w13,w5g,w2c,w4m,w3D,w3E,w3F,w2c,w8e]⟩,⟨[r3R,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rR,rcJ,r2u,r2d,r0,r0V],[5,w2q,49047052,w1L,593092608,572264960,w3G,w2q,w1L,w1L,wD,w37,w4p,w3H,w3I,w3J,w3K,w37,w6E]⟩,⟨[r3R,rd,rO,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rR,r7Y,r2u,r2d,r0,r0V],[5,w2q,w4q,w1L,593092608,572264960,w3G,w2q,w1L,w1L,wD,w37,w4p,w3H,w3I,w3J,w3K,w37,w6E]⟩,⟨[r3R,r1q,r0q,rf,r78,r1,rp,r05,r2,ri,rb,rR,ri1,r2u,rj,r2d,r0,rbs],[1,137788928,w0j,303930368,94809088,w1f,w0j,w1f,397414912,98501120,wF,wk,wl,wm,2367488,wn,wF,27229284]⟩,⟨[r3R,r1q,r0q,rf,rp,r78,r1,rb,r05,ri,r2,rR,r1U,r2u,rj,r2d,r0,rh2],[1,137788928,w0j,303930368,w0j,94809088,w1f,wF,w1f,98501120,397414912,wk,wl,wm,2367488,wn,wF,21231495]⟩,⟨[r3R,r1q,r0q,rf,rp,r78,r1,ri,r05,r2,rb,rR,r7Y,r2u,rj,r2d,r0,r5G],[1,137788928,w0j,303930368,w0j,94809088,w1f,98501120,w1f,397414912,wF,wk,wl,wm,2367488,wn,wF,21231495]⟩,⟨[r3R,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh3,ri4,r3N,r3,r2d,rcK,r0,r0V],[3,wu,w5i,w6y,211108096,wL,wu,w6x,w0b,w2n,wo,186690382,w8,w9,wu,wa,w6,wo,w6z]⟩,⟨[r3R,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,re2,rkr,r0V,r1S,r3,r1f,r0,rb4],[3,wu,w5i,w6y,211108096,wL,wu,w6x,w0b,w2n,wo,w8,211108096,w6z,w9,wu,wa,wo,w6]⟩,⟨[r3R,rd,rq,r2,rks,r1,ra,rf,r5,ri,rb,r0V,rT,r1S,r3,r1f,rcK,r0,r8x],[3,wu,w5i,w6y,186690382,wL,wu,w6x,w0b,w2n,wo,w6z,211108096,w9,wu,wa,w6,wo,w8]⟩,⟨[r3R,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0V,rm,r5,rh,roW,r2u,r1f,r0,r3V],[3,582678784,1144389120,wo,w19,w1r,w1T,wL,w1T,w5j,492912619,-369865472,w0b,w6,w8,w9,wa,wo,163957355]⟩,⟨[r3R,rfK,r5,ry,rp,re,r1,ra,r6i,r1E,r0V,rm,rd,rR,r5N,r3N,r1f,r0,ri5],[1,254548224,w0j,wF,67292672,55812608,wY,122241024,21529849,51486464,155285497,-118779136,19268096,wk,wl,wm,wn,we,197321728]⟩,⟨[r3R,rN,r5,rg,rb,re,r1,ra,r6i,r1E,r0V,rm,rfK,rR,r5N,r3N,r1f,rp,ri5],[1,wF,w0j,126797312,we,75080704,wY,141509120,21529849,70754560,155285497,-118779136,273816320,wk,wl,wm,wn,48024576,216589824]⟩,⟨[r3R,r3,rd,rm,r3w,rN,r1,ra,r6i,r0V,r63,ri,rR,r5N,r3N,rb,r1f,r5,r2],[5,w8b,w2q,w8f,w1L,w37,w3G,w2q,w4q,w6E,758050304,w2N,w3H,w3I,w3J,w5h,w3K,wD,150048768]⟩,⟨[r3R,ra,rm,r7,rX,rd,r1,rf,r5,r0V,rmv,rp,ry,rh,r0O,r0a,r2d,r0,r7o],[3,w1T,-952544256,1236689920,750666240,w1T,wL,w1r,w0b,1658270187,w8g,w2J,wo,w6,w8,w9,wa,w0c,163957355]⟩,⟨[r3R,rf,rd,r2,rU,r28,r5,r1,ra,r0w,r0V,rm,ry,rh,r0O,r0a,r2d,r0,r7o],[5,w8b,w2q,w8g,1009390080,w8f,wD,w3G,w2q,-170876416,w6E,w8f,w37,w3H,w3I,w3J,w3K,w5h,w4q]⟩,⟨[r3R,rf,rd,r0d,r3w,r7,r1,ra,r5,r0V,roX,rm,ry,rh,r0O,r0a,r2d,r0,r7o],[3,w1r,w1T,w6A,952544256,w8d,wL,w1T,w0b,1658270187,w8g,-952544256,wo,w6,w8,w9,wa,w0c,163957355]⟩,⟨[r3R,ra,rm,r7,rX,rd,r1,rN,r5,r0V,rb,rp,rf,rh,r0O,r0a,r2d,rmv,r7o],[3,w1T,-952544256,1052088320,935267840,w1T,wL,wo,w0b,1658270187,w0c,w2b,w1r,w6,w8,w9,wa,w8g,163957355]⟩,⟨[r3R,rd,rN,r0d,r3w,r1,ra,rr,r2,r0V,rm,r5,rh,r0O,r0a,rb,r2d,r3,r7o],[5,w2q,w37,86382080,w1L,w3G,w2q,w2N,150048768,w6E,w8f,wD,w3H,w3I,w3J,w5h,w3K,w8b,w4q]⟩,⟨[r3R,rm,r0q,ri,r6Z,r2,r1z,r0w,rf,r05,ry,rR,r4Z,r1S,r28,r2k,r0,r4c],[1,137788928,w0j,w2J,370386944,670625280,193305081,-372895232,577140736,wY,wF,wk,wl,wm,134096896,wn,we,-21231495]⟩,⟨[r3R,r1C,rkt,r8o,rm,r2,r05,r1,rku,rr,ri,r4c,rR,r4Z,r1S,rb,r2k,ry],[1,w0j,294178816,w2q,wD,w4n,119193095,45352455,221521920,292854272,113269248,23368825,wk,wl,wm,we,wn,20306176]⟩,⟨[r3R,r1C,r2,rm,rkv,rf,r1,r3,r05,ri,rb,rR,r4Z,r1S,r8o,r2k,ry,r4c],[1,w0j,500791808,wD,w3z,292854272,45352455,1324544,119193095,113269248,we,wk,wl,wm,w2q,wn,20306176,23368825]⟩,⟨[r3R,rm,rf,rN,ra,r7,r9w,r1,rd,r3w,r0d,r5,rR,r4Z,r1S,rb,r2k,r0V,r4c],[3,-369865472,w1r,wo,w1T,w8d,582678784,wL,w1T,369865472,w6w,w0b,w6,w8,w9,w0c,wa,492912619,18287659]⟩,⟨[r3R,rm,rN,r8o,r3w,r1,rr,r2,r0V,r0d,r5,rR,r4Z,r1S,rb,r2k,r3,r4c],[1,-54788608,wF,148273152,w3B,wY,w4o,w4n,27304441,w2b,w0j,wk,wl,wm,we,wn,w4l,23220857]⟩,⟨[r3R,r1C,rp,r3,rH,rE,r1z,rf,r05,rm,rb,r2,rh,r1U,r0D,r1f,r0q,r4S],[27,69225600,755442944,669947392,694524416,2242487040,1505897795,7431794432,4442729850,6348605440,2492121600,4679885184,219759426,53980101,95199732,71326980,30459264,-1127055165]⟩,⟨[r3R,r13,rp,re,r1Q,rE,r1,r0V,rj,r4,rg,rh,r1U,r0D,ri6,r1f,r0,r4S],[3,w36,1083470592,134899968,w2K,175371520,wL,454667755,1164413696,wo,2921680128,w6,w8,w9,1446994944,wa,w0c,w2p]⟩,⟨[r3R,r13,rf,rr,rmw,rm,r1z,r1Q,r05,r4,r9,rh,r1U,r0D,rds,r1f,r0,r4S],[31,w5j,4486043136,8103785984,w4o,7956216832,13361977639,5353334272,5100912050,3129109248,1698446848,252316378,61977153,109303396,3544462848,81893940,2861324800,-3032152921]⟩,⟨[r3R,rm,r3,rr,rds,r1z,r05,rmx,r2,r4,r9,rh,r1U,r0D,r1Q,r1f,r0,r4S],[1,w35,312638976,w4o,156319488,11211769,wY,w0j,w4n,100939008,w3B,wk,wl,wm,w35,wn,we,-13847431]⟩,⟨[r3R,r13,r2,rH,r0w,rm,r1z,rf,r05,ri,r4,rh,r1U,r0D,r28,r1f,r0,r4S],[3,w36,630012928,370386944,-1201094144,131588608,w6F,w1r,wL,w2n,wo,w6,w8,w9,76208128,wa,w0c,w2p]⟩,⟨[r3R,r29,r05,rX,rE,r1z,r2,r40,rr,r4,r9,rh,r1U,r0D,rm,r1f,r0,r4S],[9,16614144,w8a,160814592,721721856,49076673,929518592,628237312,4615631872,908451072,493097472,73253142,w5c,31733244,1838209536,23775660,830707200,-290768319]⟩,⟨[r3R,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rh,r1U,r0D,rf,r1f,r0,r4S],[3,w0b,w5k,w5l,w5m,w5n,w5o,w2M,wL,w1A,w1B,w6,w8,w9,w5p,wa,w0c,-152303253]⟩,⟨[r3R,r0K,r3,r05,r0L,rm,r1z,r2,rE,r4,r9,rh,r1U,r0D,rf,r1f,r0,r4S],[3,w0b,w5l,wL,w2M,w5m,w5o,w5k,w5n,w1A,w1B,w6,w8,w9,w5p,wa,w0c,-152303253]⟩,⟨[r3R,r1C,rp,r3,rH,rf,r1z,rE,r05,rm,rb,r2,rR,r7p,r2u,r2d,r0q,r5G],[27,69225600,755442944,669947392,694524416,7431794432,1505897795,2242487040,4442729850,6348605440,2492121600,4679885184,219759426,53980101,95199732,71326980,30459264,1127055165]⟩]
theorem Qa:WidePrice73.allOkay73 18 C28=true:=by decide +kernel
abbrev C29:_L:=[⟨[r3R,r13,rm,r2,r1Q,r3,r1z,r05,rf,r4,r9,rR,r7p,r2u,rH,r2d,r0,r5G],[3,w36,131588608,138691072,76208128,491321856,w6F,wL,41655296,w1A,w1B,w6,w8,w9,294178816,wa,w0c,96922773]⟩,⟨[r3R,r29,r2,r05,r5u,rH,r1z,rf,rE,r4,r9,rR,r7p,r2u,rm,r2d,r0,r5G],[3,w36,519251968,wL,81415040,188624768,w6F,574632448,24139008,w1A,w1B,w6,w8,w9,17036544,wa,w0c,96922773]⟩,⟨[r3R,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rR,r7p,r2u,rf,r2d,r0,r5G],[3,w0b,w5k,w5l,w5m,w5n,w5o,w2M,wL,w1A,w1B,w6,w8,w9,w5p,wa,w0c,152303253]⟩,⟨[r3R,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r7p,r2u,rf,r2d,r0,r5G],[3,w0b,w5k,wL,w2M,w5l,w5o,w5m,w5n,w1A,w1B,w6,w8,w9,w5p,wa,w0c,152303253]⟩,⟨[r3R,r1C,rp,r3,rH,rf,r1z,r05,rm,rE,rb,r2,rR,r7Y,r2u,r2d,r0q,r8y],[27,69225600,755442944,669947392,694524416,7431794432,1505897795,4442729850,6348605440,2242487040,2492121600,4679885184,219759426,53980101,95199732,71326980,30459264,1127055165]⟩,⟨[r3R,r13,rm,rf,r1Q,r3,r1z,r05,r2,rH,r4,r9,rR,r7Y,r2u,r2d,r0,r8y],[3,w36,131588608,41655296,76208128,491321856,w6F,wL,138691072,294178816,w1A,w1B,w6,w8,w9,wa,w0c,96922773]⟩,⟨[r3R,r29,rf,r05,r5u,r2,r1z,rH,rE,r4,r9,rR,r7Y,r2u,rm,r2d,r0,r8y],[3,w36,574632448,wL,81415040,519251968,w6F,188624768,24139008,w1A,w1B,w6,w8,w9,17036544,wa,w0c,96922773]⟩,⟨[r3R,r0K,rE,r3,rm,r0L,r1z,r2,r05,r4,r9,rR,r7Y,r2u,rf,r2d,r0,r8y],[3,w0b,w5n,w5l,w5m,w2M,w5o,w5k,wL,w1A,w1B,w6,w8,w9,w5p,wa,w0c,152303253]⟩,⟨[r3R,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r7Y,r2u,rf,r2d,r0,r8y],[3,w0b,w5k,wL,w2M,w5l,w5o,w5m,w5n,w1A,w1B,w6,w8,w9,w5p,wa,w0c,152303253]⟩,⟨[r3R,rp,rm,r3,r0f,r2,rE,ra,rf,rd,r5,rb,rg,rR,r0O,r0a,r1f,r0,r89],[3,205908117,31199874,8097178,-493636650,817574958,w4q,w5q,680124099,w5q,w0b,wo,288992703,w6,w8,w9,wa,wo,-500562565]⟩,⟨[r3R,rp,r1Y,r3,r2,rE,rm,ra,rf,rd,r5,rb,rg,rR,r0O,r0a,r1f,r0,rbu],[3,205908117,wY,8097178,817574958,w4q,31199874,w5q,680124099,w5q,w0b,wo,288992703,w6,w8,w9,wa,wo,-336017015]⟩,⟨[r3R,rp,rm,r3,r2,re3,rE,ra,rf,rd,r5,rb,rg,rR,r0O,r0a,r1f,r0,re4],[3,205908117,31199874,8097178,817574958,wL,w4q,w5q,680124099,w5q,w0b,wo,288992703,w6,w8,w9,wa,wo,6925915]⟩]
theorem QA:WidePrice73.allOkay73 18 C29=true:=by decide +kernel
abbrev C30:_L:=[⟨[r3R,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh4,ri4,r3N,r2d,r9h,r0,r0V],[15,948431964,w6C,w2O,w4p,316662144,w3C,w2O,w6B,w6D,w13,w5g,w2c,194573574,w3D,w3E,w3F,w4m,w2c,w8e]⟩,⟨[r3R,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,re2,rh5,r0V,r1S,r1f,r0,rb4],[15,948431964,w6C,w2O,w4p,316662144,w3C,w2O,w6B,w6D,w13,w5g,w2c,w3D,316662144,w8e,w3E,w3F,w2c,w4m]⟩,⟨[r3R,rq,r3,rd,rX,reE,r1,ra,rf,r2,r5,rp,rb,r0V,r10,r1S,r1f,r9h,r0,r8x],[15,948431964,w6C,w2O,w4p,194573574,w3C,w2O,w6B,w6D,w13,w5g,w2c,w8e,316662144,w3E,w3F,w4m,w2c,w3D]⟩,⟨[r3R,rq,rx,rd,r0b,r10,r1,ra,rf,r2,r5,rp,rb,r9O,r05,ra5,r8,r9h,r0,r8x],[3,97820180,54973880,114135136,35719080,w6,442160037,114135136,664159160,909847280,w0b,97670856,wo,wa,51476613,w9,192551192,w6,wo,w8]⟩]
theorem Q03:WidePrice73.allOkay73 19 C30=true:=by decide +kernel
abbrev C31:_L:=[⟨[r3R,rd,rq,r2,rT,rf,ra,r3,r05,r5,rb,r8Y,r0Z,ra6,rcK,r1I,r1n,r9x,r0,r5O],[3,wu,w5i,634857954,45573210,582997956,wu,26187324,wL,w0b,wo,w9,130717214,w8,w6,w5c,w1B,wa,wo,501084633]⟩]
theorem Q0r:WidePrice73.allOkay73 20 C31=true:=by decide +kernel
abbrev C32:_L:=[⟨[r3R,rq,r3,rd,rX,r10,r2,ra,rf,r05,r5,rp,rb,rkw,rh,rfL,r9h,r6b,re5,r0,r5O],[15,948431964,w6C,w2O,w4p,226695309,w6D,w2O,w6B,w3C,w13,w5g,w2c,w3E,1170741,w3D,120917829,89966835,w3F,w2c,3767388777]⟩,⟨[r3R,r05,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,roY,r5,r8,reF,rmy,r0g,re5,r0,r5O],[3,wL,142328476,w5c,72715624,45573210,154248824,154248824,117387232,491798048,616877450,wo,w8,w0b,82408058,w6,w9,w19,wa,wo,683377473]⟩,⟨[r3R,r05,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r8Y,r5,reF,r8,rfL,r0g,re5,r0,r5O],[3,wL,133896132,21155496,60067108,42411081,150032652,150032652,100522544,508662736,640066396,wo,w9,w0b,w6,97164660,w8,w19,wa,wo,670728957]⟩]
theorem Q0b:WidePrice73.allOkay73 21 C32=true:=by decide +kernel
abbrev C33:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem QE:WidePrice73.allOkay73 1 C33=true:=by decide +kernel
abbrev C34:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r76,ra,r1o],[1,2,1]⟩,⟨[r24,rfu,rbm],[1,1,1]⟩]
theorem Q0d:WidePrice73.allOkay73 2 C34=true:=by decide +kernel
abbrev C35:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rm3,rhQ],[-1,1]⟩,⟨[rat,rhQ],[1,1]⟩,⟨[r0s,r9e],[1,-1]⟩,⟨[r0s,rdO],[1,1]⟩,⟨[raY,r0s],[-1,1]⟩,⟨[raY,r9e],[1,-1]⟩,⟨[raY,rdO],[1,1]⟩,⟨[r0s,rdP],[1,1]⟩,⟨[raZ,rdP],[1,1]⟩,⟨[r0s,rb0],[1,1]⟩,⟨[raZ,rb0],[1,1]⟩,⟨[r9e,rb0],[1,1]⟩,⟨[r0s,rb1],[1,1]⟩,⟨[raZ,rb1],[1,1]⟩,⟨[r9e,rb1],[1,1]⟩,⟨[rsu,rmz],[1,-1]⟩,⟨[rmz,rsv],[1,1]⟩]
theorem Qi:WidePrice73.allOkay73 3 C35=true:=by decide +kernel
abbrev C36:_L:=[⟨[r6j,rsw,rg,rb5,rsx],[4,4,4,4,1]⟩,⟨[r6j,r1r,rsy,rc9,rsz],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,ryc,rsA],[4,4,4,4,1]⟩,⟨[r75,r4D,r5q,rs3,rc4,rdq,rs4],[10,-6,-6,10,2,12,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem QV:WidePrice73.allOkay73 6 C36=true:=by decide +kernel
abbrev C37:_L:=[⟨[r1o,ra,rgQ,rfz,rgR,r47,rgS,roJ],[22,2,17,62,1,-62,2,-4]⟩,⟨[r2,r27,rfA,rs5,rfB,rk4,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r44,r47,r0w,rhX,rhT,rc5,rs6,rj],[-1,-5,-1,1,2,1,3,3]⟩]
theorem Q0c:WidePrice73.allOkay73 7 C37=true:=by decide +kernel
abbrev C38:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rk0],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rk1,rdq],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rk2,r3,r6o,r6w,r6x,rhR],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2,rs8,r6g,r1r,rs9,r3,rkf,rsa,rsb],[14,10,6,6,-6,2,12,2,1]⟩,⟨[rsc,rkg,r1r,roK,r3,rkf,rsd,r7,rse],[10,6,6,-6,2,12,2,14,1]⟩,⟨[rb2,rU,roB,r54,rc1,roC,rcE,roD],[4,6,8,14,6,12,12,-3]⟩]
theorem QL:WidePrice73.allOkay73 8 C38=true:=by decide +kernel
abbrev C39:_L:=[⟨[r44,rbp,r9M,ryd,r3,r8,rc5,rhT,r7q,roL],[-6,2,6,10,2,14,6,12,10,1]⟩,⟨[r44,rbp,rhT,r9M,r3,rsf,rsg,r8,rkh,roL],[-6,2,12,6,2,6,16,14,6,1]⟩,⟨[r9N,rey,rez,r1,rsh,ra3,r43,rsi,rsj,rsk],[1,25,42,42,50,15,20,2,5,-10]⟩]
theorem Q0e:WidePrice73.allOkay73 9 C39=true:=by decide +kernel
abbrev C40:_L:=[⟨[r37,r0F,rx,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r1b,r2P,r0],[1,w6G,0x9e3f86295732c00,w1C,w1j,w7,w38,wv,wR,0x60a7ef3f6579f400,w2,w3,w4,w1,w5,ww]⟩,⟨[r37,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,r2P,rN],[1,w6G,w8h,w1C,w8i,w7,w38,wv,ww,0x1337165d4592e4c00,w2,w3,w4,w1,w5,w0I]⟩,⟨[r37,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rh,rF,r1b,r5l,r0,r1h],[1,w6G,w8h,w1C,w8i,w7,w38,wv,wR,wbg,w3,w4,w1,w5,w0I,w2]⟩,⟨[r37,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rh,rF,r4E,r2P,r0,r1h],[1,w6G,w8h,w1C,w8i,w7,w38,wv,wR,wbg,w3,w4,w1,w5,w0I,w2]⟩,⟨[r37,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rh,rF,r4E,r5l,r0,r1h],[1,w6G,w8h,w1C,w8i,w7,w38,wv,wR,wbg,w3,w4,w1,w5,w0I,w2]⟩,⟨[r37,r1h,ru,rc,r1,ri,re,r0d,rb,r1e,r0x,r2c,r4E,rk,r1X,r0,r0P],[3,w0m,w1M,w39,w0C,w5r,wbh,wbi,wbj,wv,w0n,w0o,w0p,w1M,w0q,wbk,-0x9bd0345d9f48897a]⟩,⟨[r37,r1h,ru,rc,r1,ri,re,r0d,rb,r1e,r0x,r2c,r4E,rk,r5l,r0,r0P],[3,w0m,w1M,w39,w0C,w5r,wbh,wbi,wbj,wv,w0n,w0o,w0p,w1M,w0q,wbk,-0x9bd0345d9f48897a]⟩,⟨[r37,r1e,ru,rc,r1,ri,re,r0d,rb,ro,r0x,r2c,r4k,rk,r1X,r0,rdQ],[3,wv,w1M,w39,w0C,w5r,wbh,wbi,wbj,w0m,w0n,w0o,w0p,w1M,w0q,wbk,0x9bd0345d9f48897a]⟩,⟨[r37,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,r0x,r4t,r1u,r0J,r1X,r0,raq],[1,w2r,w0y,w7,w5s,w5t,wv,w5u,wR,w2,w3,w4,w1,w5v,w5,w0I,w6H]⟩,⟨[r37,r1h,rk,r0n,r1,r2,r0b,r5,ri,rb,r0x,r4t,r1u,r0J,r5l,r0,raq],[1,w2,w2r,w0y,w7,w5s,w5t,wv,w5u,wR,w3,w4,w1,w5v,w5,w0I,w6H]⟩,⟨[r37,r1h,rk,r0n,r1,r2,r0b,r5,ri,rb,r0x,r4t,r4E,r0J,r1X,r0,raq],[1,w2,w2r,w0y,w7,w5s,w5t,wv,w5u,wR,w3,w4,w1,w5v,w5,w0I,w6H]⟩,⟨[r37,r1h,rk,r0n,r1,r2,r0b,r5,ri,rb,r0x,r2c,r4E,r0J,r5l,r0,raq],[1,w2,w2r,w0y,w7,w5s,w5t,wv,w5u,wR,w3,w4,w1,w5v,w5,w0I,w6H]⟩,⟨[r37,rj,r1h,r9,r1,r2,r2z,r5,r4,rr,r0n,r0x,r2c,r6J,rbv,r0,roZ],[1,w2r,w2,w0L,w7,0x137db46e4a044c00,w1C,wv,w1j,w6I,w0y,w3,w4,w1,w5,ww,w6J]⟩,⟨[r37,rd,r6a,r1h,rr,r1,ra,rcL,rk,r5,r4,r9,r0x,r2c,r6J,rbv,r0,rkx],[1,0x81fa68949dcba000,0xed000d7711bf8c00,w2,0x23ab3d3199a74000,w7,0x81fa68949dcba000,0x14487fdeb3baf2c00,0x16f4c3b229d7b400,wv,w1j,w0L,w3,w4,w1,w5,ww,0x207e9a252772e800]⟩,⟨[r37,rr,rk,r1h,r2,r1,r7X,r5,r4,r9,rcL,r0x,r2c,r6J,rbv,r0],[1,0x1a99a76ef730a2000,w1C,w2,0x207e9a252772e8000,w7,w1C,wv,w1j,w0L,w0y,w3,w4,w1,w5,ww]⟩,⟨[r37,rr,rj,r1h,r1,r2,rN,r5,rb,r0n,r0x,r2c,r6J,r2z,rbv,rg,roZ],[1,w6I,w2r,w2,w7,0x137db46e4a044c00,w0I,wv,ww,w0y,w3,w4,w1,w1C,w5,w6K,w6J]⟩,⟨[r37,rN,rg,r1h,rr,r1,ra,rd,r2,r5,rb,rcL,r0x,r2c,r6J,rj,rbv,rkx],[1,w0I,w6K,w2,w5w,w7,w0t,w0t,w38,wv,ww,w3a,w3,w4,w1,wbl,w5,0xcbe9905e5f84700]⟩,⟨[r37,r2O,rk,r1h,r2,r1,ra,rd,r5,ri,r4,r0x,r2c,r6J,r0w,rbv,r0,r9J],[1,0x1704bf62550a6fc00,w2r,w2,0xc13c153cfcc7bc00,w7,0xadbe60ceb2c37000,0xadbe60ceb2c37000,wv,w0y,wR,w3,w4,w1,-0x2927a36f893cab800,w5,ww,w6J]⟩,⟨[r37,ri,rk,r1h,r2,r1,r0J,ri7,r5,r0w,r4,r0x,r2c,r6J,rbv,r0,r9J],[1,w0y,w2r,w2,0x231880b624d6eb800,w7,w1C,w0y,wv,-0x1cfeca1a1f5e72c00,wR,w3,w4,w1,w5,ww,w6J]⟩,⟨[r37,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,r0x,r2c,r6J,r0J,rbv,r0,rsB],[1,w2r,w0y,w7,w5s,w5t,wv,w5u,wR,w2,w3,w4,w1,w5v,w5,w0I,w6J]⟩,⟨[r37,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,r0x,r2c,r4K,r0J,r9J,r0,rc2],[1,w2r,w0y,w7,w5s,w5t,wv,w5u,wR,w2,w3,w4,w1,w5v,w6H,w0I,w5]⟩]
theorem Qn:WidePrice73.allOkay73 17 C40=true:=by decide +kernel
abbrev C41:_L:=[⟨[r37,r1C,ru,r7,r8Z,r8,r1,r6,re,rb,rc,ro,r0x,r2c,r1M,r1X,r0q,r0P],[3,wbm,wbn,wbo,wbp,wbq,w0C,wbr,wbs,w0G,wbt,w0m,w0n,w0o,w0p,w0q,wbu,wbv]⟩,⟨[r37,r1e,r22,rk,rc,re,r1,rau,r4,r9,ro,r0x,r2c,r1M,r2,r1X,r0,r0P],[3,wv,w1M,w1M,w39,wbw,w0C,w1M,wbx,wby,w0m,w0n,w0o,w0p,w5r,w0q,w0G,wbz]⟩,⟨[r37,rca,rc,r3,r6,r1,ru,r6Q,r4,rg,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,w11,0xa87aa9e9310cd800,0x265765a479c4a00,0xa133169a4c278200,w7,0xc5b262dc836a8a00,0x123fa6211ba18400,wR,0x8e67be7bc4362400,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,rcM,r6,re,r1,ru,r8,r3,r4,r9,ro,r0x,r2c,r1M,r22,r1X,r0,r0P],[1,w11,0x12339a2ee31a40600,w2d,w7,0x682b22cad5310e00,w5x,0x91c98bdaab714600,w1j,w0L,w2,w3,w4,w1,w12,w5,ww,w0J]⟩,⟨[r37,rmA,rg,re,r1,rc,r22,rbw,r4,r6,ro,r0x,r2c,r1M,r3,r1X,r0,r0P],[15,0x305606cbc9e03d00,0x97b24d174536d3c00,0xbae2ef9315651400,w3M,0xa70b848c3c9e13800,0x624de878963812400,0xc475f90c5ec3300,w6L,0x624de878963812400,w3N,w4r,w3O,w3P,0x353b976ed14705c00,w3Q,w8j,-0x3d51db05dfbbecf62]⟩,⟨[r37,ri8,r9,r7,rc,r4,r1,r6,r3,r6Q,ro,r0x,r2c,r1M,re,r1X,r0,r0P],[1,w11,0x2c2879820095ea00,w1C,w4s,0x838b4bcaba148400,w7,w4t,0xb5d83315af655000,w8k,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,rav,re,r7,rg,r1,r3,r6,rc,r4,ro,r0x,r2c,r1M,r22,r1X,r0,r0P],[3,w5y,w3R,0x24408518d7682dc00,w39,w0C,0x194195513bea84000,w8l,w3b,w3c,w0m,w0n,w0o,w0p,w8m,w0q,w0G,w3d]⟩,⟨[r37,raw,re,r22,r6,r7,r1,r3,rg,r4,ro,r0x,r2c,r1M,rc,r1X,r0,r0P],[3,w8n,w3R,w12,0x30e14fc1755d6fc00,0x2e5ac0d2ef5f95c00,w0C,0x1e4eb32e47e638000,w39,w3c,w0m,w0n,w0o,w0p,w3b,w0q,w0G,w3d]⟩,⟨[r37,r64,r8,r3,r6,r1,rc,rax,r4,r7,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,wbA,0x5973855efdbc9600,0xe92dab01e2e2a100,0x142662d34984f0400,w7,w0L,wbB,wR,0xc63e14d9efba6400,w2,w3,w4,w1,wbC,w5,ww,w0J]⟩,⟨[r37,rcM,r6,r3,r8,r1,r22,r7,r4,r9,ro,r0x,r2c,r1M,re,r1X,r0,r0P],[1,w11,0x18b64c5b906d51400,0xf9f4aea580a25400,w5x,w7,w12,0xd0564595aa621c00,w1j,w0L,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,r64,ray,r3,r8,r1,rc,r6,r4,r7,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,wbA,wbB,0x2d7703f2f6956d00,0x9805bd0ea1d65200,w7,w0L,w5z,wR,w6M,w2,w3,w4,w1,wbC,w5,ww,w0J]⟩,⟨[r37,r22,rbw,r6,r1,rc,re,r3,r4,r9,ro,r0x,r2c,r1M,r8,r1X,r0,r0P],[1,w12,w11,w5A,w7,0x110fa9ee4a67d200,w2d,0x188ebf218bd86600,0xa799f305be088e00,0x503720bd0489f400,w2,w3,w4,w1,0x60ac0d9793c07a00,w5,ww,w0J]⟩,⟨[r37,r64,raz,r6,r1,rc,r8,r3,r4,r9,ro,r0x,r2c,r1M,re,r1X,r0,r0P],[1,w5y,w5y,w5A,w7,0x254421627a56a200,0x74e0850bc3af4a00,0x22a8fadba3cfce00,0x93657b918e19be00,0x3c02a948d49b2400,w2,w3,w4,w1,0x247f4c4237430800,w5,ww,w0J]⟩,⟨[r37,raA,r8,r3,r6,r1,rc,r64,r4,rg,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[13,0x641d25e5d35c600,0x741043c56e1daae00,0x239889372aa641e00,0x987323475c932a400,0xfb7a9011685da9704,0x5294c706ab434ce00,wbD,0x47004adb16b6dd200,0x71684b6f63db8000,0x62395ae2e2bc0142,0xc250b8804d0fefd8,0x4343f0ea66443ed8,0xac108383956e929a,0x2bbfd59cba15b1800,0x315b5aada4afff,0xa42a4a9005745a000,-0x3524cee2f51a55e66]⟩,⟨[r37,rav,r6,r3,re,r1,rc,r22,r4,r9,ro,r0x,r2c,r1M,r8,r1X,r0,r0P],[3,w5y,w8l,w6N,w3R,w0C,wbE,w8m,wbF,wbG,w0m,w0n,w0o,w0p,wbH,w0q,w0G,w3d]⟩,⟨[r37,raB,r8,r64,r3,r1,rc,r6,r4,r7,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,0x39353a3a2fa280,0x8f156bf58a64ee00,97952809613324800,0x2b3aefacb0b91400,w7,w0L,w5z,wR,w6M,w2,w3,w4,w1,0x31b843f0640dc000,w5,ww,w0J]⟩,⟨[r37,raw,r6,r22,r3,r1,r7,re,r4,r9,ro,r0x,r2c,r1M,r8,r1X,r0,r0P],[3,w8n,0x30e14fc1755d6fc00,w12,0x8fb80c52e3ea9c00,w0C,0x3b45c00bc1079400,w3R,w2e,w2f,w0m,w0n,w0o,w0p,w3b,w0q,w0G,w3d]⟩,⟨[r37,r64,r0j,rk,r6,r1,r2,re,r4,r9,ro,r0x,r2c,r1M,r28,r1X,r0,r0P],[1,w11,0x1b5032ec8dd154c00,0xff2afbb32daffc00,w5B,w7,0x22f7375a97310c400,0xb3240a96fd2d5000,w1j,w0L,w2,w3,w4,w1,w3S,w5,ww,w0J]⟩,⟨[r37,r64,rmB,r6,rc,r1,r2,r4,rg,rj,ro,r0x,r2c,r1M,rk,r1X,r0,r0P],[1,w11,w3S,w5B,w0y,w7,0xaa584afc3749ac00,wR,w0y,wbI,w2,w3,w4,w1,wbJ,w5,ww,w0J]⟩,⟨[r37,rcb,re,r7,r6,r1,r6Q,rk,r4,r9,ro,r0x,r2c,r1M,r8,r1X,r0,r0P],[1,w11,wbK,wbL,w4t,w7,w8k,w4s,w1j,w0L,w2,w3,w4,w1,w4s,w5,ww,w0J]⟩,⟨[r37,r5P,r4,r3,rc,r1,ru,rax,r6,r8,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,0x74ca8da0b0d680,wR,0x9f26250271038480,w0L,w7,0x70cec705cc965500,0x395b3bccf4bb980,0xe3d70c4fe75a3300,0x5973855efdbc9600,w2,w3,w4,w1,0x485851a250384700,w5,ww,w0J]⟩,⟨[r37,r22,rcM,rk,r7,r1,r3,r8,r4,r9,ro,r0x,r2c,r1M,r6,r1X,r0,r0P],[1,w12,w11,w2d,0xd0564595aa621c00,w7,0x146dce9d017c2fc00,w5x,w1j,w0L,w2,w3,w4,w1,0x18b64c5b906d51400,w5,ww,w0J]⟩,⟨[r37,ray,r6,rmC,r3,r1,r8,rc,r4,r7,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,wbB,w5z,wbA,0x4446939c591f5200,w7,0x9805bd0ea1d65200,w0L,wR,w6M,w2,w3,w4,w1,wbC,w5,ww,w0J]⟩,⟨[r37,rbw,r6,r8,r3,r1,r22,rc,r4,r7,ro,r0x,r2c,r1M,re,r1X,r0,r0P],[1,w11,w5A,0x1074ecda8f368600,0x68c5dfde90625a00,w7,w12,w0L,wR,0xa06e417a0913e800,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,r5P,raz,r3,re,r1,r6,r8,r7,r4,r9,ro,r0x,r2c,r1M,r1X,r0,r0P],[11,w6O,0x2053f2537fe48000,0x2ed394f2dfd9f2c00,0x2d4bfbe1b5ece5800,0xd4ca2b226c007badc,0xb4e92e645cffd5c00,0x4e310e2c08bbb4400,0x95fb875279551400,0x7ef49be7c5cd42000,0x42e0ab55c64638200,0x531cd6bffaedd9ae,0xa46bafcf06212d68,0x38eab828ccafe668,0x9197d1be1bfb1996,0x29c3741cc66d89,0x8ae8b53ec989d6000,-0x2cf7c2c00a78bed6a]⟩,⟨[r37,raA,r8,r3,r6,r1,rc,r5P,r4,rg,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[25,0xe56cef33d2ee600,0xed9cdb9b458915600,0x5cf4ea7a642c35600,0x1224a35ed40b06b400,wbM,0xa1b151951d2717600,wbD,0x888a6891a1d5d0a00,0x136569d2e39aa4000,wbN,wbO,wbP,wbQ,0x6ecc6f379bc89b000,wbR,wbS,-0x663317b474e3e044e]⟩,⟨[r37,rav,r8,r3,re,r1,r6,r22,rc,r4,r9,ro,r0x,r2c,r1M,r1X,r0,r0P],[3,w5y,wbH,w6N,w3R,w0C,w8l,w8m,wbE,wbF,wbG,w0m,w0n,w0o,w0p,w0q,w0G,w3d]⟩,⟨[r37,raB,r8,r5P,r3,r1,rc,r6,r4,r7,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[13,0x395b3bccf4bb980,0x7e73646d539918600,0x983fcedf8469e00,0x31915e133ab86b800,0xfb7a9011685da9704,0x4f0984ab302470e00,0xa0456a3d511661c00,0x47004adb16b6dd200,0x88e0934f2c8b7000,0x62395ae2e2bc0142,0xc250b8804d0fefd8,0x4343f0ea66443ed8,0xac108383956e929a,0x388a31fddf9e65c00,0x315b5aada4afff,0xa42a4a9005745a000,-0x3524cee2f51a55e66]⟩,⟨[r37,raw,r8,r22,r3,r1,r6,re,ru,r4,r9,ro,r0x,r2c,r1M,r1X,r0,r0P],[3,w8n,w3b,w12,w6N,w0C,wbT,w3R,0x1da2e005e083ca00,w2e,w2f,w0m,w0n,w0o,w0p,w0q,w0G,w3d]⟩,⟨[r37,r5P,r2,rc,r0w,r1,r0j,rax,rg,r4,ro,r0x,r2c,r1M,r28,r1X,r0,r0P],[5,0x1079883d0af38b80,0x46f7e15c857cc7000,0x5bc8d661c8bcd4580,0x1e301424f16a1300,w1U,0x6c81255a7a3336680,0x3baef3724fb4480,0x7ac56e1880228cf00,w2P,w1V,w1W,w1X,w1Y,0x54b47eb3addec4500,w1Z,w2Q,w6P]⟩,⟨[r37,r5P,ray,r3,rk,r1,r0j,r2,ri,r4,ro,r0x,r2c,r1M,r28,r1X,r0,r0P],[5,0xe9c10a17875e940,0x59866d2b778e6c0,0x1a764dd23eec7c0c0,0x77fec455e0ff18800,w1U,0xbca1d02fef5ed4b00,0xb5a34fa88a07b4400,w4u,w2P,w1V,w1W,w1X,w1Y,0x4c8b936b0cf91e780,w1Z,w2Q,w6P]⟩,⟨[r37,r5P,raz,rk,r0j,r1,r2,re,ri,r4,ro,r0x,r2c,r1M,r28,r1X,r0,r0P],[5,0x1079883d0af38b80,0x3baef3724fb4480,0x5bc8d661c8bcd4580,0xba4cfaad7841c9e00,w1U,0xb5a34fa88a07b4400,0x1c35edf4184244280,w4u,w2P,w1V,w1W,w1X,w1Y,0x4b6128a9d16a99100,w1Z,w2Q,w6P]⟩]
theorem Q3:WidePrice73.allOkay73 18 C41=true:=by decide +kernel
abbrev C42:_L:=[⟨[r37,raA,r0j,rk,re,r1,r2,r5P,ri,r4,ro,r0x,r2c,r1M,r28,r1X,r0,r0P],[5,0xeebbcdc93ed120,0xba4cfaad7841c9e00,0x5c5e0bc26684170c0,0x1ba0b8937a7b01740,w1U,0xb478e4e74e792ed80,0xe9c10a17875e940,w4u,w2P,w1V,w1W,w1X,w1Y,0x4b6128a9d16a99100,w1Z,w2Q,w6P]⟩,⟨[r37,raB,r5P,rk,r1,r2,r3,r28,ri,r4,ro,r0x,r2c,r1M,r0j,r1X,r0,r0P],[65,0x59866d2b778e6c0,0xc3853f05d575bf00,0x617eff85c6cf43e800,0x4e964d05709d44f314,0x9394b0b8f026427400,0x15d40d412be03a4f00,0x3df973c2bf5fafbe00,0x3165f2eafe16c68c00,0x163017647719251a00,0x1eb1ec66e6dac064a,0x3cb939a81814faf38,0x15053b493ff553a38,0x35c529191eb28dd02,0x98d3911e7c279ac800,0xf6c8c564376ffb,0x334d374d01b45c2000,-0x109b80a6ec983ad7fe]⟩,⟨[r37,r6B,r4,r3,rc,r1,rax,r6,r8,ru,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,0x9bb8bcd6411e00,wR,0x96c8f8ddef042800,w0L,w7,0x36ec58d99bb7200,0xe251be77cfb76800,0x659df41fbad2ee00,0x6c3edd7d85adf400,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,r6B,ray,r3,r8,r1,rc,r6,r4,r7,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,0x9bb8bcd6411e00,0x36ec58d99bb7200,0x3511892b6cc36400,0xaa45632fbd77d600,w7,w0L,w5z,wR,w6M,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,rbw,r3,r8,r22,r1,rc,r6,r4,r7,ro,r0x,r2c,r1M,re,r1X,r0,r0P],[1,w11,0x68c5dfde90625a00,0x1074ecda8f368600,w12,w7,w0L,w5A,wR,0xa06e417a0913e800,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,r6B,raz,ru,r8,r1,r6,re,r4,r9,ro,r0x,r2c,r1M,r3,r1X,r0,r0P],[5,0x60fbd6fa7fad800,0xe24ba0487f3f800,0x74be58e26b4d0600,0x238aa959d56c97c00,w1U,0x4e613841d18dffe00,0x1808927d4f3a34800,0x39b5010c42a31e000,0x1e661f5588ab8de00,w1V,w1W,w1X,w1Y,0xfe1ec41af2ca4600,w1Z,w2Q,w6P]⟩,⟨[r37,raA,r6,r3,r8,r1,rc,r6B,r4,rg,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[19,0xa4c50a8cd325600,0xdd5eac9a4ea1cac00,0x4046b9d8c7693ba00,0xc3936a263a8837200,0x16f8bbede5d7532b7c,0x7a230c4de43532200,wbD,0x67c559b65c4656e00,0xd3df744ecec2e000,0x8f8ee74b9a2677fe,0x11bffd29421dc3728,0x624f9b2f33014828,0xfb7a98d401c8fda6,0x5b53c6429376c7800,0x48230e603f7761,0xefef0a83b933e6000,-0x4dabf34bb4ff1b15a]⟩,⟨[r37,rav,re,rc,r8,r1,r6,r22,r4,r9,ro,r0x,r2c,r1M,r3,r1X,r0,r0P],[3,w5y,w3R,wbE,wbH,w0C,w8l,w8m,wbF,wbG,w0m,w0n,w0o,w0p,w6N,w0q,w0G,w3d]⟩,⟨[r37,raB,r3,r6B,r8,r1,rc,r6,r4,r7,ro,r0x,r2c,r1M,r3G,r1X,r0,r0P],[1,0x41e86a9ebadbc0,0x36c8ebf239a11d00,0xf3994aff3a4300,0xaa45632fbd77d600,w7,w0L,w5z,wR,w6M,w2,w3,w4,w1,w2d,w5,ww,w0J]⟩,⟨[r37,raw,ru,r22,r8,r1,r6,re,r4,r9,ro,r0x,r2c,r1M,r3,r1X,r0,r0P],[3,w8n,0x1da2e005e083ca00,w12,w3b,w0C,wbT,w3R,w2e,w2f,w0m,w0n,w0o,w0p,w6N,w0q,w0G,w3d]⟩,⟨[r37,r6B,r1e,rk,r0j,re,r1,r2,r4,r9,ro,r0x,r2c,r1M,r28,r1X,r0,r0P],[15,wbU,wbV,0x1335659ecf303ee940,0x26caeaeed51d6a8c00,0xeb0aaf15e3feae2c0,w3M,0x2d10ce3f19dfca8600,0xaf2954be0afed8500,0x5b9ad4b8daa08fb00,w3N,w4r,w3O,w3P,wbW,w3Q,w8j,wbX]⟩,⟨[r37,r1h,ru,r7,r8Z,r8,r1,r6,re,rb,rc,r1C,r0x,r2c,r1M,r5l,r0q,r0P],[3,w0m,wbn,wbo,wbp,wbq,w0C,wbr,wbs,w0G,wbt,wbm,w0n,w0o,w0p,w0q,wbu,wbv]⟩,⟨[r37,r1h,r22,rk,rc,re,r1,rau,r4,r9,r1e,r0x,r2c,r1M,r2,r5l,r0,r0P],[3,w0m,w1M,w1M,w39,wbw,w0C,w1M,wbx,wby,wv,w0n,w0o,w0p,w5r,w0q,w0G,wbz]⟩,⟨[r37,r1h,r6,r7,re,r1,ru,r8,r4,r9,rca,r0x,r2c,r1M,r22,r5l,r0,r0P],[1,w2,0x147484a2935981000,w5B,w2d,w7,0x441c7b8fd13d0400,w5x,w1j,w0L,w11,w3,w4,w1,w12,w5,ww,w0J]⟩,⟨[r37,r1h,rc,rk,r6,r1,r2,r4,rg,rj,r64,r0x,r2c,r1M,r22,r5l,r0,r0P],[1,w2,w0y,wbJ,w5B,w7,0x311d7e4317b0cc00,wR,w0y,wbI,w11,w3,w4,w1,w3S,w5,ww,w0J]⟩,⟨[r37,r1h,re,r7,r6,r1,r6Q,rk,r4,r9,rcb,r0x,r2c,r1M,r8,r5l,r0,r0P],[1,w2,wbK,wbL,w4t,w7,w8k,w4s,w1j,w0L,w11,w3,w4,w1,w4s,w5,ww,w0J]⟩,⟨[r37,r1h,r1e,rk,rc,r4,r1,r22,ri,r3,r5P,r0x,r2c,r1M,r2,r5l,r0,r0P],[25,wbN,0xeebbcdc93ed1200,0x24cc90807f609ad000,0x95bb4ca395c275000,0x9eec03dc7fb96ba00,wbM,0x18937a1e258e049000,0xfb76db59a206e400,0xdc24e043c2b768900,0x4ea4b9fa11c67500,wbO,wbP,wbQ,0x1a1fca0ce97c147400,wbR,wbS,-0x61896caf86a9caa4e]⟩,⟨[r37,r1h,r1e,rk,rc,r4,r1,r22,rg,r3,r6B,r0x,r2c,r1M,r2,r5l,r0,r0P],[15,w3N,wbV,0x14d35b41a5ca20ae00,0x6895aa743d3048f00,0x538e8005305e48a00,w3M,wbW,0x19f5ab76c51f72800,0x827504a1a6ce653c0,wbU,w4r,w3O,w3P,0xfdd50ccc9948e6980,w3Q,w8j,wbX]⟩,⟨[r37,r1C,ru,r7,r8Z,r8,r1,r6,re,rb,rc,ro,r0x,r2c,r4k,r1X,r0q,r5f],[3,wbm,wbn,wbo,wbp,wbq,w0C,wbr,wbs,w0G,wbt,w0m,w0n,w0o,w0p,w0q,wbu,wbv]⟩,⟨[r37,r1e,r22,rk,rc,re,r1,rau,r4,r9,ro,r0x,r2c,r4k,r2,r1X,r0,r5f],[3,wv,w1M,w1M,w39,wbw,w0C,w1M,wbx,wby,w0m,w0n,w0o,w0p,w5r,w0q,w0G,wbz]⟩,⟨[r37,rca,r6,r7,re,r1,ru,r8,r4,r9,ro,r0x,r2c,r4k,r22,r1X,r0,r5f],[1,w11,0x147484a2935981000,w5B,w2d,w7,0x441c7b8fd13d0400,w5x,w1j,w0L,w2,w3,w4,w1,w12,w5,ww,w0J]⟩,⟨[r37,r64,rc,rk,r6,r1,r2,r4,rg,rj,ro,r0x,r2c,r4k,r22,r1X,r0,r5f],[1,w11,w0y,wbJ,w5B,w7,0x311d7e4317b0cc00,wR,w0y,wbI,w2,w3,w4,w1,w3S,w5,ww,w0J]⟩,⟨[r37,rcb,re,r7,r6,r1,r6Q,rk,r4,r9,ro,r0x,r2c,r4k,r8,r1X,r0,r5f],[1,w11,wbK,wbL,w4t,w7,w8k,w4s,w1j,w0L,w2,w3,w4,w1,w4s,w5,ww,w0J]⟩,⟨[r37,r5P,r1e,rk,rc,r4,r1,r22,ri,r3,ro,r0x,r2c,r4k,r2,r1X,r0,r5f],[25,0x4ea4b9fa11c67500,0xeebbcdc93ed1200,0x24cc90807f609ad000,0x95bb4ca395c275000,0x9eec03dc7fb96ba00,wbM,0x18937a1e258e049000,0xfb76db59a206e400,0xdc24e043c2b768900,wbN,wbO,wbP,wbQ,0x1a1fca0ce97c147400,wbR,wbS,-0x61896caf86a9caa4e]⟩,⟨[r37,r6B,r1e,rk,rc,r4,r1,r22,rg,r3,ro,r0x,r2c,r4k,r2,r1X,r0,r5f],[15,wbU,wbV,0x14d35b41a5ca20ae00,0x6895aa743d3048f00,0x538e8005305e48a00,w3M,wbW,0x19f5ab76c51f72800,0x827504a1a6ce653c0,w3N,w4r,w3O,w3P,0xfdd50ccc9948e6980,w3Q,w8j,wbX]⟩,⟨[r37,rk,r2,rd,r1h,r1,ra,r6Q,r0q,r4,r9,rcN,r0x,r2c,r6J,rj,rbv,r0,r9J],[3,0x30044cef112a98c00,0x188125af98dc35400,0xf1d606ac6757b400,w0m,w0C,0xf1d606ac6757b400,0x30900db33012b9800,w1N,w2e,w2f,0x5f9c2c0a7626bd000,w0n,w0o,w0p,0xf9f280287dffb400,w0q,w0G,0x1542a66cdb6b58f00]⟩,⟨[r37,r64,rk,rd,r1h,r1,ra,r6Q,r2,r4,r9,rcN,r0x,r2c,r6J,rj,rbv,r0,r9J],[3,w6O,0x3c23c7ce612048c00,0xc1581b2f2780f400,w0m,w0C,0xc1581b2f2780f400,0x30900db33012b9800,0x3cdf964d88bd45400,w2e,w2f,0x77db21c916121d000,w0n,w0o,w0p,0x139c61958ec3a400,w0q,w0G,0x1542a66cdb6b58f00]⟩,⟨[r37,rj,rr,rd,r1h,r1,ra,r5P,r6Q,r4,r9,rcN,r0x,r2c,r6J,rk,rbv,r0,r9J],[3,0x3685af9b4faff1800,0x2b31adc7decc4f400,w5A,w0m,w0C,w5A,w6O,0x23ef430a921d77800,w2e,w2f,0x847bec71b4075f000,w0n,w0o,w0p,0x6d7de4c6a5c91800,w0q,w0G,0x19ae208e45e796700]⟩,⟨[r37,rj,r2,rd,r1h,r1,ra,r6B,r6Q,r4,r9,rcN,r0x,r2c,r6J,rk,rbv,r0,r9J],[1,0x724bf2f2d9e58c00,0x88141c0bc491dc00,0x5b6352fff7bebc00,w2,w7,0x5b6352fff7bebc00,w11,0xcd1f0a85d5e70800,w1j,w0L,0x2b51c9d664add7000,w3,w4,w1,0xd4fc57365bb28400,w5,ww,0x8c5416df7cd04500]⟩,⟨[r37,rj,r6c,rcL,r1h,r2,r1,r8k,rb,rp,rr,r0x,r2c,r6J,r63,rbv,r0,r9J],[1,w4t,wv,w5x,w2,0x750f72ca683a5800,w7,0x27dda5f2b4606d400,0x77b6c49c39631a00,w12,0x21a20b44ddacfd400,w3,w4,w1,0x77f153341709400,w5,0x5255e5eda5f10600,w12]⟩,⟨[r4x,r2,r1c,rf,rj,r1,r0b,r5,rb,rh,r4t,r1u,ri9,ri,r6R,r0,r1h],[1,0x22c68ee94ae718800,w0y,0x218eb3a26646d3c00,w8o,w7,w1C,wv,wR,w2,w3,w4,w1,0x299e690fd6403800,w5,w0I,0xea5996f14a5260f6]⟩,⟨[r4x,rd,r2i,rf,r2,r1,ra,r1c,r5,ri,rb,rh,r4t,r1u,r55,r3,r6R,r0,r1h],[1,w0t,w3T,w5C,w5D,w7,w0t,w3a,wv,w0y,wR,w2,w3,w4,w1,w0t,w5,w0I,w5E]⟩]
theorem Q4:WidePrice73.allOkay73 18 C42=true:=by decide +kernel
abbrev C43:_L:=[⟨[r4x,rd,r0P,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r4t,r1u,r55,r3,r6R,r0,r1h],[1,w0t,w3T,w5D,w7,w0t,w5C,w3a,wv,w0y,wR,w2,w3,w4,w1,w0t,w5,w0I,w5E]⟩,⟨[r4x,r5,rd,r1c,rf,r2,r1,ra,r1h,ri,rb,rh,rF,r1u,r55,r3,r6R,r0,r5f],[1,wv,w0t,w3a,w5C,w5D,w7,w0t,w5E,w0y,wR,w2,w3,w4,w1,w0t,w5,w0I,w3T]⟩,⟨[r4x,rq,r5F,r3,rr,r1,r8,r2,r5,ry,rh,rp0,rdt,r90,rcO,r1n,r0U,r0],[1,w4v,0x197d320bcbf08e00,w4w,w6I,w0O,0x23612a6e6163ba00,0x1d61acd0df777800,wv,wR,w2,w4,w5,w1,w3,w1j,w0O,ww]⟩,⟨[r4x,rd,rq,ri,r1,ra,r2,rf,r5,r0w,ry,rh,rp0,rdt,r90,rcO,r0Z,r0U,r0],[1,w0t,w4v,w8p,w0O,w0t,0x1bd182b5dbd0e6c00,w4w,wv,-0x2cccffb857667a000,wR,w2,w4,w5,w1,w3,w3a,w0O,ww]⟩,⟨[r4x,rq,r5F,r3,rN,r2,r1,rf,r5,rb,rg,rh,rp0,rdt,r90,rcO,r0Z,r0U],[1,w4v,0x197d320bcbf08e00,0x5c98cd276e215400,w0I,0x1607f5e364eed1800,w0O,0x8a74147167054000,wv,ww,w6K,w2,w4,w5,w1,w3,0xdc0ac76269d41a00,w0O]⟩,⟨[r4x,r5,r7,rd,rU,rmc,rfD,r1,ra,rf,r0U,ry,rh,r4t,r1u,r6d,r8l,r0,reG],[3,w1N,w8q,w20,0x453f9adb832a24000,w8r,0x49db017a85e5c6400,w8s,w20,w5F,w8s,w3c,w0m,w0n,w0o,w0p,-0x6dcccb40eaff3a7a,w0G,w0q]⟩,⟨[r4x,r5,rfD,r2,ry,r8l,r1,rmd,rr,r0U,rU,rh,r4t,r1u,r6d,rf,r0,reG],[1,wv,w0y,w20,wR,w1,w0O,w1C,w2r,w0O,w8p,w2,w3,w4,w1,w4w,ww,w5]⟩,⟨[r4x,r0U,rsl,ri,r0I,r2,r1,ra,r8l,rd,r3,ry,rh,r4t,r1u,r6d,r5,r0,reG],[1,w0O,w3a,w5w,wbY,w38,w0O,w0t,w3T,w0t,w4w,wbZ,w2,w3,w4,w1,wv,ww,w5]⟩,⟨[r4x,rN,rb,rd,rg,rmc,rfD,r1,ra,rf,r0U,r5,rh,r4t,r1u,r6d,r8l,r7,reG],[3,w5G,w0G,w20,0x6852518309568000,w8r,0x49db017a85e5c6400,w8s,w20,w5F,w8s,w1N,w0m,w0n,w0o,w0p,-0x6dcccb40eaff3a7a,w8q,w0q]⟩,⟨[r4x,rN,rfD,r2,rmd,r8l,r1,rg,rr,r0U,rb,rh,r4t,r1u,r6d,rf,r5,reG],[1,w0I,w0y,w20,w1C,w1,w0O,w6K,w2r,w0O,ww,w2,w3,w4,w1,w4w,wv,w5]⟩,⟨[r4x,r0U,r1,rf,ra,rki,r5,r3,r2,rd,ry,rh,r4t,r1b,r5l,rU,ria,r0,r9t],[1,w0O,w0O,w5w,w0t,w3a,wv,wbl,0x24cab5c9cc310dc00,w0t,wR,w2,w3,w4,w1,w8p,w5,ww,w3T]⟩,⟨[r4x,r2,rd,rsm,r1,ra,r5,r0U,ri,r0I,ry,rh,r4t,r1b,r5l,rsn,ria,r0,r9t],[1,w38,w0t,0x1dc94db070aeb3c00,w0O,w0t,wv,w0O,w5w,wbY,wbZ,w2,w3,w4,w1,w4w,w5,ww,w3T]⟩,⟨[r4x,rso,r0I,r3,r1,ra,r0U,rd,r2,ri,ry,rh,r4t,r1b,r5l,r5,ria,r0,r9t],[1,w3a,wbY,0x1dc94db070aeb3c00,w0O,w0t,w0O,w0t,w38,w5w,wbZ,w2,w3,w4,w1,wv,w5,ww,w3T]⟩,⟨[r4x,rb,r1,rf,ra,rki,r5,rg,rN,r3,r2,rh,r4t,r1b,r5l,rd,ria,r0U,r9t],[1,ww,w0O,w5w,w0t,w3a,wv,w6K,w0I,wbl,0x24cab5c9cc310dc00,w2,w3,w4,w1,w0t,w5,w0O,w3T]⟩]
theorem Qx:WidePrice73.allOkay73 18 C43=true:=by decide +kernel
abbrev C44:_L:=[⟨[r37,r4,rp1,r1h,rr,r1,ra,rd,r2,r5,rau,r9,rcL,r0x,r2c,r6J,rp2,rbv,r0,rkx],[5,0x39b5010c42a31e000,w8o,w1V,0x8e8f37ef406d5f400,w1U,w1C,w1C,0x56016c96616cde000,w12,w8o,0x1e661f5588ab8de00,0x6c96fc812fba26000,w1W,w1X,w1Y,w8o,w1Z,w2Q,0xbf2af758798c2900]⟩,⟨[r4x,r2i,r6C,rf,rd,r2,r1,ra,r3,r0g,r5,rb,rg,rh,r4t,r1u,ri9,r6R,r0,r1h],[5,0x3b0aff999d08f100,w2x,w5H,w1O,w5I,w1U,w1O,w5J,w2x,w12,w2P,w3U,w1V,w1W,w1X,w1Y,w1Z,w5K,w4x]⟩,⟨[r4x,rd,r2i,rf,r3,r2,r1,ra,r0g,r6C,r5,rb,rg,rh,r4t,r1u,r55,r6R,r0,r1h],[5,w1O,w4y,w5H,w5J,w5I,w1U,w1O,w2x,w2x,w12,w2P,w3U,w1V,w1W,w1X,w1Y,w1Z,w5K,w4x]⟩,⟨[r4x,rd,r0P,rf,r3,r2,r1,ra,r0g,r6C,r5,rb,rg,rh,r4t,r1u,r55,r6R,r0,r1h],[5,w1O,w4y,w5H,w5J,w5I,w1U,w1O,w2x,w2x,w12,w2P,w3U,w1V,w1W,w1X,w1Y,w1Z,w5K,w4x]⟩,⟨[r4x,r5,rd,r6C,r0g,rf,r2,r1,ra,r3,r1h,ry,rg,rh,rF,r1u,r55,r6R,r0,r5f],[5,w12,w1O,w2x,w2x,w5H,w5I,w1U,w1O,w5J,w4x,w2P,0x16b27a3578f862800,w1V,w1W,w1X,w1Y,w1Z,w2Q,w4y]⟩,⟨[r4x,rN,rd,r6C,rb,rf,r2,r1,ra,r3,r1h,rg,r5,rh,rF,r1u,r55,r6R,r0g,r5f],[5,w5K,w1O,w2x,w2Q,w5H,w5I,w1U,w1O,w5J,w4x,0x94fa64cba48cf6800,w12,w1V,w1W,w1X,w1Y,w1Z,w2x,w4y]⟩,⟨[r4x,r1q,r7Z,rf,r8w,r1,ri,r0U,r2,r0g,rb,rh,r4t,r1u,r55,r0d,r6R,r0,rdQ],[1,wc0,wv,wc1,wc2,w0O,wc3,w0O,wc4,wv,wR,w2,w3,w4,w1,wc5,w5,w0I,wc6]⟩,⟨[r4x,r1q,r7Z,rf,ri,r8w,r1,rb,r0U,r0g,r2,rh,r4t,r1u,r55,r0d,r6R,r0,rk7],[1,wc0,wv,wc1,wc3,wc2,w0O,wR,w0O,wv,wc4,w2,w3,w4,w1,wc5,w5,w0I,wc6]⟩,⟨[r4x,r1q,r7Z,rf,ri,r8w,r1,r0g,r0U,r2,rb,rh,r4t,r1u,r55,r0d,r6R,r0,r7b],[1,wc0,wv,wc1,wc3,wc2,w0O,wv,w0O,wc4,wR,w2,w3,w4,w1,wc5,w5,w0I,wc6]⟩,⟨[r4x,rd,rq,r2,r1I,r1,ra,rf,r5,ri,rb,rh,rkd,rmD,r3Y,r3,r1h,rib,r0,rdt],[1,w0t,w4v,w5D,wc7,w7,w0t,w5C,wv,w0y,wR,w2,0x6bd1785e776af2c8,w4,w1,w0t,w5E,w3,w0I,w5]⟩,⟨[r4x,rd,rq,r2,r1I,r1,ra,rf,r5,ri,rb,rh,rke,rdt,r5l,r3,r1h,rp3,r0,rgO],[1,w0t,w4v,w5D,wc7,w7,w0t,w5C,wv,w0y,wR,w2,0x759760564e1827c8,w5,w1,w0t,w5E,w4,w0I,w3]⟩,⟨[r4x,rd,rq,r2,rm9,r1,ra,rf,r5,ri,rb,rh,rdt,r1I,rp3,r5l,r3,r1h,rib,r0],[1,w0t,w4v,w5D,0x66a4dbfdaaa0c690,w7,w0t,w5C,wv,w0y,wR,w2,w5,wc7,w4,w1,w0t,w5E,w3,w0I]⟩,⟨[r4x,r5W,r7,rb,r0g,rf,rd,r1,ra,r2g,r1h,r1s,r5,rh,rF,r1u,r55,r6R,r0,r5f],[3,0x2e870764507fd1200,0x60834af108015ec00,w3c,w0y,w5F,w20,w0C,w20,0x18c4a767d914aa600,0x2cd6b5c7489fe3ee2,-0x24ed80bd42f2e3200,w1N,w0m,w0n,w0o,w0p,w0q,w5G,w8t]⟩,⟨[r4x,rf,r1s,rme,r2g,rd,r1,ra,r5,r1h,r7,r0g,ry,rh,r4t,r1u,r6d,r8l,r0,reG],[3,w5F,wc8,w8u,0x3c5f54831264a8400,w20,w0C,w20,w1N,wc9,0x6b6fa53a1f3132000,w8p,w3c,w0m,w0n,w0o,w0p,w8t,w0G,w0q]⟩,⟨[r4x,r0w,rd,r5,rU,r2,r8l,r1,ra,r91,r1h,r1s,ry,rh,r4t,r1u,r6d,rf,r0,reG],[5,-0x1083fef7db9067000,w1O,w12,0x736a021885463c000,w8u,w4y,w1U,w1O,wca,w4x,wca,w2P,w1V,w1W,w1X,w1Y,0x4834067fc29c0e400,w2Q,w1Z]⟩,⟨[r4x,r5,rd,rsp,r0d,rf,r1,ra,r8l,ric,r1h,r1s,ry,rh,r4t,r1u,r6d,r7,r0,reG],[3,w1N,w20,w8u,0x453f9adb832a24000,w5F,w0C,w20,w8t,w8r,wc9,wc8,w3c,w0m,w0n,w0o,w0p,w8q,w0G,w0q]⟩,⟨[r4x,rN,r1s,rb,r2g,rd,r1,ra,r5,r1h,r7,rg,rf,rh,r4t,r1u,r6d,r8l,rme,reG],[3,w5G,wc8,w0G,w8r,w20,w0C,w20,w1N,wc9,w8q,0x6852518309568000,w5F,w0m,w0n,w0o,w0p,w8t,w8u,w0q]⟩,⟨[r4x,ra,r1s,rd,r3,r2,r1,rf,r5,rdt,r0g,rb,rg,rh,rF,rmD,r1X,r1h,r0,r8R],[5,w1O,wca,w1O,w5J,w5I,w1U,w5H,w12,w1Z,w2x,w2P,w3U,w1V,w1W,w1X,w1Y,w4x,w5K,w4y]⟩,⟨[r4x,rmf,r1s,r5,rU,r8a,r1,ra,rr,rmg,r1h,r0g,ry,rh,r4t,r1b,r5l,ria,r0,r9t],[1,0x16c7e597152c59c00,-0x7a4cac41fc050d00,wv,0x115a90daae079fa00,0x5bbe9d82ebe2cb00,w7,0xb77d3b05d7c59600,0xb5011e6b7b000600,0x142cb7f1bc1095f00,0x59d7c4c8069562f6,0x1e8e0ebf10224200,wR,w2,w3,w4,w1,w5,ww,0x14dfdc9280c24d02]⟩,⟨[r4x,r8a,r1s,rmf,rb,r0g,r1,ra,re,r1h,rN,rg,r5,rh,r4t,r1b,r5l,ria,rmg,r9t],[5,0x22539a2c458edfa00,-0x373010aeb24994a00,0x5b475825fa7dc0000,w2Q,0x14dc76826cbab5000,w1U,0x44a734588b1dbf400,0x16a023cd6f6000c00,0x3e03a332a91eb00ce,w5K,0x49734c04ec7e77000,w12,w1V,w1W,w1X,w1Y,w1Z,0x6a87a0ac082aede00,0x959f9677628b828a]⟩,⟨[r4x,rcc,r0g,r3,rH,r4u,r3Z,rf,r0U,r1s,rb,r2,rh,rF,r1u,r6d,r6R,r7Z,r59],[9,0x3954ec2092eac300,0x1888dacec9a9c1a00,0x24ed76444b6b56c00,0x169bdc2b600ed6000,0x628a4e94a7eb48600,0x62b816a9ca1f0c0a6,0xd2752052371c77a00,0xae19c6336fa34deb4,0x121f71a0b10ceea400,0x71a71fed8d9f52000,0x44cdcfea8d28cd100,0x4400529d131fb21a,0x8686a71dbf326af8,0x2e917f67331b8df8,0x771f1ff8a287a092,9618036145793811,0xf67f51b4cd75d00,-0x33d1c2722f582346e]⟩,⟨[r4x,r1s,rmh,roH,re,rsr,r3Z,r0U,roM,raC,r4,r9,rh,rF,r1u,r6d,r6R,r0,r59],[1,0x13b2c086b4e12e000,0x35d64f26f714c5400,0x1dd68e48fd4826c00,0x1075d9acaec9a9400,0x55b1e90315d42c000,0x1db967d1aaab108f6,w7,wv,0x13b2c086b4e12e000,w1j,w0L,w2,w3,w4,w1,w5,ww,-0x9059ab52ea4fb37e]⟩,⟨[r4x,r7r,rmh,r2,r0g,rj,r1h,r1,rdU,r1s,r4,rg,rh,rF,r1u,r6d,r6R,r0,r59],[1,w11,0x413578ee697329c00,w5z,w6I,0x32c4aad4dc20c0800,0x3997fd4dfc42af0f6,w7,0x354b39c3621e9a800,-0x21a20b44ddacfd400,wR,0x6050f544c1224d000,w2,w3,w4,w1,w5,ww,0x93c485f6336db182]⟩,⟨[r4x,r7r,rf,r3,r2,r1s,r3Z,r0U,rdV,r4,r9,rh,rF,r1u,r6d,rsC,r6R,r0,r59],[1,w11,w6I,wcb,0x307cb610b8ac90000,wcb,0x1da643c149cbef0f6,w7,0x2960fa985aca0b400,w1j,w0L,w2,w3,w4,w1,w4t,w5,ww,w0J]⟩,⟨[r4x,rye,rf,rr,rss,rdV,r1s,r3Z,raD,r0U,r4,r9,rh,rF,r1u,r6d,r6R,r0,r59],[31,0x18c4a767d914aa600,0x1493e3252f9464e800,0x317ac79e61869c2400,0x21e0a56f4036a6c00,0x19142bf3525e7c4c00,0x2ff5c0c08c46adcc00,0x4d2e109d5650396dca,0x207ad81fa499c35000,0x257ae1c7847a44546c,0x165c8a018d059ba000,0xbc7928abe8f46fa00,0xea3a001d08fb6576,0x1cf5e06bbcb74c5c8,0xa066efb8cc7b5ac8,0x19a4ec374da7dd3be,0x75b275c5750625,0x187788a6b20b2fe000,-0x1281d774975d9e7342]⟩,⟨[r4x,raD,r1s,rr,r3,r1,ryf,rst,r2,r4,r9,rh,rF,r1u,r6d,r0U,r6R,r0,r59],[3,w1O,-0x299e690fd6403800,0x6c79ce9a2b0085c00,0xc0bab6e652498800,0x223818d5380de951e,0x21e0a56f4036a6c00,w1N,0x44cef62230ea18400,w2e,w2f,w0m,w0n,w0o,w0p,0x17d07e91427ddb51e,w0q,w0G,-0x4afe568cdf8d497a]⟩,⟨[r4x,ryg,rr,raD,r1s,r0U,r3Z,r2,rsD,r4,r9,rh,rF,r1u,r6d,rdV,r6R,r0,r59],[3,w6O,0x8206582c163573c00,0x2f4078e9e8e292e00,0x21479c238fa732e00,w0C,0x258aec93e208836e2,0x501566bbd56f06400,0x6652ffac741d2000,w2e,w2f,w0m,w0n,w0o,w0p,wbT,w0q,w0G,w3d]⟩,⟨[r4x,r7r,rf,r0w,r1s,r3Z,r2,r0U,rdV,ri,r4,rh,rF,r1u,r6d,r91,r6R,r0,r59],[1,w11,0x37d1c8b1e81c74800,-0x1fd207d3ee4fd6000,wcb,0x1da643c149cbef0f6,0x4425e48f3d1e2d400,w7,0x2960fa985aca0b400,w0y,wR,w2,w3,w4,w1,w4t,w5,ww,w0J]⟩,⟨[r4x,rcP,r1s,rsD,r0U,r1,rdU,r40,rr,r4,r9,rh,rF,r1u,r6d,r2,r6R,r0,r59],[3,w6O,-0xdbf859d87ae00400,w39,0x18540782de9e1d1e,0x388356ee4ca1e2d1e,0x5e0e43822eaa66400,0x395728d18d5fc00,0x8206582c163573c00,w2e,w2f,w0m,w0n,w0o,w0p,0x501566bbd56f06400,w0q,w0G,0xb3ffeac2bb836f86]⟩,⟨[r4x,r8q,r7,r3,r1s,r4u,r3Z,r8r,r0U,r4,r9,rh,rF,r1u,r6d,rf,r6R,r0,r59],[3,w1N,w8v,w8w,w8x,w8y,w8z,w3b,w0C,w2e,w2f,w0m,w0n,w0o,w0p,w8A,w0q,w0G,-0x13d73efff1ebf097a]⟩,⟨[r4x,r8q,r3,r0U,r8r,r1s,r3Z,r7,r4u,r4,r9,rh,rF,r1u,r6d,rf,r6R,r0,r59],[3,w1N,w8w,w0C,w3b,w8x,w8z,w8v,w8y,w2e,w2f,w0m,w0n,w0o,w0p,w8A,w0q,w0G,-0x13d73efff1ebf097a]⟩,⟨[r4x,rcc,r0g,r3,rH,rf,r3Z,r4u,r0U,r1s,rb,r2,rh,r4t,r1u,r55,r6R,r7Z,r7b],[9,0x3954ec2092eac300,0x1888dacec9a9c1a00,0x24ed76444b6b56c00,0x169bdc2b600ed6000,0xd2752052371c77a00,0x62b816a9ca1f0c0a6,0x628a4e94a7eb48600,0xae19c6336fa34deb4,0x121f71a0b10ceea400,0x71a71fed8d9f52000,0x44cdcfea8d28cd100,0x4400529d131fb21a,0x8686a71dbf326af8,0x2e917f67331b8df8,0x771f1ff8a287a092,9618036145793811,0xf67f51b4cd75d00,0x33d1c2722f582346e]⟩]
theorem Qb:WidePrice73.allOkay73 19 C44=true:=by decide +kernel
abbrev C45:_L:=[⟨[r4x,r7r,r1s,r2,raD,r3,r3Z,r0U,r7,r4,r9,rh,r4t,r1u,r55,rH,r6R,r0,r7b],[1,w11,0x5de304bbb8399800,0x1e0bf07c19974800,0x357a15d3585bf800,0xb192cbc57cca9c00,0x210475bb7efe78f6,w7,0x5a4d922e9f639c00,w1j,w0L,w2,w3,w4,w1,0xa735cd5936844400,w5,ww,0x41686117550cb87e]⟩,⟨[r4x,rcP,r2,r0U,r5u,rH,r3Z,rf,rj,r4,r9,rh,r4t,r1u,r55,r1s,r6R,r0,r7b],[1,w11,0xb633f7bfb9656c00,w7,0x4325f9d20c0b9c00,0x640fd3872a78a800,0x210475bb7efe78f6,0x1031c32ea50861400,0x3767194ee2bec800,w1j,w0L,w2,w3,w4,w1,-0x2868eee85fdda000,w5,ww,0x41686117550cb87e]⟩,⟨[r4x,r8q,r7,r3,r1s,r4u,r3Z,r8r,r0U,r4,r9,rh,r4t,r1u,r55,rf,r6R,r0,r7b],[3,w1N,w8v,w8w,w8x,w8y,w8z,w3b,w0C,w2e,w2f,w0m,w0n,w0o,w0p,w8A,w0q,w0G,0x13d73efff1ebf097a]⟩,⟨[r4x,r8q,r7,r0U,r8r,r3,r3Z,r1s,r4u,r4,r9,rh,r4t,r1u,r55,rf,r6R,r0,r7b],[3,w1N,w8v,w0C,w3b,w8w,w8z,w8x,w8y,w2e,w2f,w0m,w0n,w0o,w0p,w8A,w0q,w0G,0x13d73efff1ebf097a]⟩,⟨[r4x,rc3,r7Z,r4u,rb,r2,r0g,r1,rf,r0U,rH,r3,r1s,rh,r4t,r1u,r55,r6R,r0],[3,0x7b7c420a1f64097a,w1N,0x101ffffd62749f400,w3c,0x18210a3987727dc00,w0y,0x120e1fab781ba951e,0x3bcd0ace699f1a000,0x27fa77bb02701b51e,0x920fa9d95e0ccc00,0x1294ed78acb77000,0x25bb15fea77e5b000,w0m,w0n,w0o,w0p,w0q,w5G]⟩,⟨[r4x,r0g,r1s,r3,r0f,r2,r4u,ra,rf,rd,r5,rb,rg,rh,r4t,r1u,r1X,r6R,r0,rk9],[1,0x7a463cda4420de7e,0x2f27f2d0888c10c,0x1082a0b6f6f5f79c,-0x135832777e2e96e14,0x15c0ce1cef0dacb14,0x29bd94026ee3352e,w8B,0x10047d4e44d13d192,w8B,wv,wR,0xac4521382e7f0f7a,w2,w3,w4,w1,w5,w0I,-0x13bd2e56b9bf009aa]⟩,⟨[r4x,r0g,r1Y,r3,r2,r4u,r1s,ra,rf,rd,r5,rb,rg,rh,r4t,r1u,r1X,r6R,r0,rka],[3,0x16ed2b68ecc629b7a,w7,0x3187e224e4e1e6d4,0x41426a56cd290613c,w4y,0x8d77d87199a4324,0x95fcad19bf1a92f4,0x300d77eace73b74b6,0x95fcad19bf1a92f4,w1N,w3c,0x204cf63a88b7d2e6e,w0m,w0n,w0o,w0p,w0q,w5G,-0x27df588caf0e6aeea]⟩,⟨[r4x,r0g,r1s,r3,r2,rkb,r4u,ra,rf,rd,r5,rb,rg,rh,r4t,r1u,r1X,r6R,r0,rkc],[1,0x7a463cda4420de7e,0x2f27f2d0888c10c,0x1082a0b6f6f5f79c,0x15c0ce1cef0dacb14,w7,0x29bd94026ee3352e,w8B,0x10047d4e44d13d192,w8B,wv,wR,0xac4521382e7f0f7a,w2,w3,w4,w1,w5,w0I,0x64fbdf3b9069b96]⟩]
theorem QG:WidePrice73.allOkay73 19 C45=true:=by decide +kernel
abbrev C46:_L:=[⟨[r4x,rq,r3,rd,r2g,r1D,r1,ra,rf,r2,r5,r0g,rb,rh,ryh,rmD,r3Y,r1h,rid,r0,rdt],[15,w8C,w8D,w3V,w3U,w8E,w3M,w3V,w8F,w8G,w3S,w4u,w6L,w3N,0x1483c300664fbc7b8,w3O,w3P,wcc,w4r,w8H,w3Q]⟩,⟨[r4x,rq,r3,rd,r2g,r1D,r1,ra,rf,r2,r5,r0g,rb,rh,ryi,rdt,r5l,r1h,rp4,r0,rgO],[15,w8C,w8D,w3V,w3U,w8E,w3M,w3V,w8F,w8G,w3S,w4u,w6L,w3N,0x1dad4c78bf921e2b8,w3Q,w3P,wcc,w3O,w8H,w4r]⟩,⟨[r4x,rq,r3,rd,r2g,ryj,r1,ra,rf,r2,r5,r0g,rb,rh,rdt,r1D,rp4,r5l,r1h,rid,r0],[15,w8C,w8D,w3V,w3U,0xfa9f065a65233070,w3M,w3V,w8F,w8G,w3S,w4u,w6L,w3N,w3Q,w8E,w3O,w3P,wcc,w4r,w8H]⟩,⟨[r4x,rq,r3,rd,r2g,r1D,r1,ra,rf,r2,r5,r0g,rb,rh,r8,rdt,r90,rp4,r1h,rid,r0],[3,0xa6de0425931ded98,0x55c60d308ff51300,0xe96baf2c88a989c0,0x2ee7f35aa52f1540,0x3c5d622c50c4a850,w0C,0xe96baf2c88a989c0,0x25f609799ef7ea900,0x3f00cec3764238fc0,w1N,w0y,w3c,w0m,0x14e295dcddc2eeb40,w0q,w0p,w0o,0x12a6562eb1c71d62,w0n,w5G]⟩,⟨[r4x,rd,rq,r2,r1I,rf,ra,r0U,r5,ri,rb,rh,rp5,r0Z,rp3,rib,r1n,ryk,r0,r9L],[1,w0t,w4v,0x106fdc321d27eca8c,0x2e97d27ee9b50674,w4w,w0t,w7,wv,0x10b80eda6f9862e8,wR,w2,w1,0x3f6d91324b35068c,w4,w3,0x58eac33e1725948c,w5,w0I,0x15520ddb79848d0da]⟩]
theorem QW:WidePrice73.allOkay73 20 C46=true:=by decide +kernel
abbrev C47:_L:=[⟨[r4x,rq,r3,rd,r2g,r1D,r2,ra,rf,r0U,r5,r0g,rb,rh,rp6,rmD,rF,rid,ryl,r0,r9L],[15,w8C,w8D,w3V,w3U,w8E,w8G,w3V,w8F,w3M,w3S,w4u,w6L,w3N,w3P,w3O,0x44d63a8bb8c84f84,0x9b5f86a5db3662c4,w3Q,w8H,0x1a54e731c2edaa8996]⟩]
theorem Q0t:WidePrice73.allOkay73 21 C47=true:=by decide +kernel
abbrev C48:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem QH:WidePrice73.allOkay73 1 C48=true:=by decide +kernel
abbrev C49:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r5X,rsE,rh6],[1,1,4]⟩,⟨[r5X,rsF,rh6],[1,1,4]⟩,⟨[r5X,rsG,rh6],[1,1,4]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem QY:WidePrice73.allOkay73 2 C49=true:=by decide +kernel
abbrev C50:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rhY,reA],[-1,1]⟩,⟨[rat,reA],[1,1]⟩,⟨[r0s,r7C],[1,-1]⟩,⟨[r0s,rbq],[1,1]⟩,⟨[r8T,r0s],[-1,1]⟩,⟨[r8T,r7C],[1,-1]⟩,⟨[r8T,rbq],[1,1]⟩,⟨[r0s,rbr],[1,1]⟩,⟨[r8U,rbr],[1,1]⟩,⟨[r0s,r8V],[1,1]⟩,⟨[r8U,r8V],[1,1]⟩,⟨[r7C,r8V],[1,1]⟩,⟨[r0s,r8W],[1,1]⟩,⟨[r8U,r8W],[1,1]⟩,⟨[r7C,r8W],[1,1]⟩,⟨[rp7,rie],[1,-1]⟩,⟨[rie,rp8],[1,1]⟩]
theorem Qo:WidePrice73.allOkay73 3 C50=true:=by decide +kernel
abbrev C51:_L:=[⟨[r92,r93,rh7,rp9,rpa],[-4,4,4,4,1]⟩,⟨[reB,rkj,rdW,rkk,rfE,rkl],[4,8,-4,4,8,1]⟩]
theorem Q0k:WidePrice73.allOkay73 5 C51=true:=by decide +kernel
abbrev C52:_L:=[⟨[r6j,rpb,rg,rb5,rpc],[4,4,4,4,1]⟩,⟨[r6j,r1r,rpd,rc9,rpe],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,rpf,rpg],[4,4,4,4,1]⟩,⟨[r75,r4D,r5q,rmi,rc4,r8G,rmj],[10,-6,-6,10,2,12,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem QX:WidePrice73.allOkay73 6 C52=true:=by decide +kernel
abbrev C53:_L:=[⟨[r1o,rgV,rfF,rgW,r5q,rg,rgX,rgY],[22,17,62,1,-62,2,2,-4]⟩]
theorem Q0u:WidePrice73.allOkay73 7 C53=true:=by decide +kernel
abbrev C54:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rgZ],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rh0,r8G],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rh1,r3,r6o,r6w,r6x,r9u],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2m,r9g,r27,r2,r3,roN,r7,roO,roP],[2,-6,6,14,6,10,2,12,1]⟩,⟨[r44,ra4,r7,roQ,r3,ras,rkm,roR,rg],[-6,6,6,10,2,12,2,1,14]⟩]
theorem QP:WidePrice73.allOkay73 8 C54=true:=by decide +kernel
abbrev C55:_L:=[⟨[rmk,rhZ,rml,rmm,rc6,ra,r1r,rmn,rfG,ri0],[16,2,-6,6,6,14,2,1,12,6]⟩,⟨[r5m,ra,r7L,r0d,r3,rc7,r7,r9u,rcH,rcI],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[r2,r4D,rfH,r8G,r1r,reC,rdX,reD,r2O,rfI],[14,-6,6,12,6,2,16,6,2,1]⟩,⟨[r44,r9v,rg,rkn,rko,r1,r9M,rkp,ras,rkq],[-4,24,56,20,8,8,4,24,8,-1]⟩,⟨[r44,r54,rg,rmo,r3,rmp,r9M,rdY,ras,rmq],[-6,10,2,10,14,2,6,6,12,1]⟩,⟨[r5m,r7L,r0d,r3,rc7,r7,r9u,rcH,ra,rcI],[6,2,10,6,-6,2,12,10,14,1]⟩,⟨[r2,r4D,rfH,r8G,r1r,rdX,reD,r2O,reC,rfI],[14,-6,6,12,6,16,6,2,2,1]⟩]
theorem QM:WidePrice73.allOkay73 9 C55=true:=by decide +kernel
abbrev C56:_L:=[⟨[r4h,r0F,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1b,r0],[1,wcd,wr,w0K,w00,w3e,w0d,w05,wx,wB,wy,wp,w0k]⟩,⟨[r4h,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,wcd,wr,w0K,w00,w3e,w0d,w0k,wgw,wx,wB,wy,wp,w14]⟩,⟨[r4h,r0F,r6,rc,r1,r2,r5,rb,rg,rh,rF,r1S,r0,r0V],[1,wcd,wr,w0K,w00,w3e,w0d,w05,w0K,wB,wy,wp,w14,wx]⟩,⟨[r4h,r0V,ru,rc,r1,r6,re,r0d,rb,r1e,rR,r11,r1S,rk,r0,rO],[3,wH,w5L,w5M,w0u,wgx,w5L,w8I,w8J,w0d,wI,wJ,wK,w5L,wgy,-0x1832f9f1451c5843f6265]⟩,⟨[r4h,r1e,ru,rc,r1,r6,re,r0d,rb,ro,rR,r11,r2u,rk,r0,rbs],[3,w0d,w5L,w5M,w0u,wgx,w5L,w8I,w8J,wH,wI,wJ,wK,w5L,wgy,0x1832f9f1451c5843f6265]⟩,⟨[r4h,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,rR,r25,r0a,r0b,r0,r8H],[3,w2R,w15,w0u,w8K,w3f,w0z,w8L,w0r,wH,wI,wJ,wK,wr,w1k,wce]⟩,⟨[r4h,r0V,rk,r0n,r1,r2,r0J,r5,ri,rb,rR,r11,r1S,r0b,r0,r8H],[3,wH,w2R,w15,w0u,w8K,w3f,w0z,w8L,w0r,wI,wJ,wK,wr,w1k,wce]⟩,⟨[r4h,rj,r0V,r9,r1,r2,r2z,r5,r4,rr,r0n,rR,r11,r77,r0,rif],[1,w6Q,wx,w05,w00,wgz,wr,w0d,w0K,w6R,w0K,wB,wy,wp,w0k,wcf]⟩,⟨[r4h,r4,r0V,rr,r1,ra,rd,r2,r5,r9,rdu,rR,r11,r77,rj,r0,rig],[3,w15,wH,w3W,w0u,wr,wr,w4z,w0z,w0r,w3g,wI,wJ,wK,w3f,w0w,wgA]⟩,⟨[r4h,rr,rj,r0V,r1,r2,rN,r5,rb,r0n,rR,r11,r77,r2z,rg,rif],[1,w6R,w6Q,wx,w00,wgz,w14,w0d,w0k,w0K,wB,wy,wp,wr,wcg,wcf]⟩,⟨[r4h,rN,rg,r0V,rr,r1,ra,rd,r2,r5,rb,rdu,rR,r11,r77,rj,rig],[3,w1k,w8M,wH,w3W,w0u,wr,wr,w4z,w0z,w0w,w3g,wI,wJ,wK,w3f,wgA]⟩,⟨[r4h,r2O,r9,rk,r0V,r2,r1,ra,rd,r5,r0w,r4,rR,r11,r77,r0,rc8],[1,w8N,w05,w6Q,wx,0x1dbd34aaedf376d54a880,w00,wgB,wgB,w0d,-0x35cf402c5502648da4f00,w0K,wB,wy,wp,w0k,wcf]⟩,⟨[r4h,rk,r9,r0V,r2,r1,r0w,r5,r4,rky,rR,r11,r77,r0,r0J],[1,wr,w05,wx,w4A,w00,0x2479febfcb74f82459600,w0d,w0K,w0K,wB,wy,wp,w0k,wr]⟩,⟨[r4h,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,rR,r11,r77,r0b,r0,rph],[3,w2R,w15,w0u,w8K,w3f,w0z,w8L,w0r,wH,wI,wJ,wK,wr,w1k,0x16924fbb081dd72c7f940]⟩,⟨[r4h,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,rR,r11,r3N,r0b,rc8,r0],[3,w2R,w15,w0u,w8K,w3f,w0z,w8L,w0r,wH,wI,wJ,wK,wr,wce,w1k]⟩]
theorem Qu:WidePrice73.allOkay73 16 C56=true:=by decide +kernel
abbrev C57:_L:=[⟨[r4h,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,ro,rR,r11,r0D,r20,rO],[9,wgC,wgD,wgE,wgF,wgG,wgH,wgI,wgJ,wgK,wgL,wgM,wgN,wgO,wgP,wgQ,wgR]⟩,⟨[r4h,r1e,rn,rk,rc,re,r1,r1H,ri,r2,ro,rR,r11,r0D,r4,r0,rO],[3,w0d,w4B,w4B,w5M,wgS,w0u,w4B,w8I,wgT,wH,wI,wJ,wK,w8J,w0w,wgU]⟩,⟨[r4h,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[1,w1s,0x1a875fd9e22ba746f0580,w6S,0x218efe3913900e79f1a80,w00,0x15d46a26b18c573185880,0x2ff1072cf606397ce580,w05,0x16f655650eda2fa7e1400,wx,wB,wy,wp,w2y,w0k,w1t]⟩,⟨[r4h,r1x,r6,re,r1,ru,r8,r3,r4,r9,ro,rR,r11,r0D,rn,r0,rO],[1,w1s,wgV,w2y,w00,wgW,w6T,0x1f881401a49adb0201800,w0K,w05,wx,wB,wy,wp,w1u,w0k,w1t]⟩,⟨[r4h,r7K,r6,re,r1,r4,rn,r1a,rc,rg,ro,rR,r11,r0D,r3,r0,rO],[15,0x3114fb30fde8618b6700,0x1a5579508b3c1a4f758e00,0x7ab473fa7ac4f3dc81800,w8O,w8P,0x9b84fa80a83e3beed4b00,0x6595d26e13773b425280,0x14472f39309ffc56710700,0xc577ac8971aabb5429500,w8Q,w8R,w8S,w8T,0xdd26078d0330cc137b100,w8U,wch]⟩,⟨[r4h,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,ro,rR,r11,r0D,re,r0,rO],[1,w1s,wci,w8V,wcj,w6S,w00,w8W,0x1c40068dd341ed6692c80,wck,wx,wB,wy,wp,w2y,w0k,w1t]⟩,⟨[r4h,r1k,re,r6,rg,r1,r3,r7,rc,r4,ro,rR,r11,r0D,rn,r0,rO],[3,w5N,w3h,w8X,w5M,w0u,wgw,w3h,w3i,w0r,wH,wI,wJ,wK,w8Y,w0w,w2g]⟩,⟨[r4h,r1y,re,rn,r6,r1,r3,r7,rg,r4,ro,rR,r11,r0D,rc,r0,rO],[3,w8Z,w3h,w1u,w90,w0u,0x4b5566cf88afce66dcc00,0x3dec33ff41538df581800,w5M,w0r,wH,wI,wJ,wK,w3i,w0w,w2g]⟩,⟨[r4h,r00,r8,r3,r6,r1,rc,r1v,r4,r7,ro,rR,r11,r0D,rK,r0,rO],[5,wcl,wgX,0xb067a0c3f1937c7b2f9a0,0xf6fa6562bfca186b44800,w4C,w3X,wcm,w3X,0x3a8a83cf7e92a3c2b9e80,w4D,w4E,w4F,w4G,wcn,w4H,w6U]⟩,⟨[r4h,r1x,r6,r3,r8,r1,rn,r7,r4,r9,ro,rR,r11,r0D,re,r0,rO],[1,w1s,wgY,0x26f5de9a32795e4da0400,w6T,w00,w1u,wgZ,w0K,w05,wx,wB,wy,wp,w2y,w0k,w1t]⟩,⟨[r4h,r00,r1K,r3,r8,r1,rc,r6,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[5,wcl,wcm,0x4b7099b5dac1538bca4a0,wh0,w4C,wh1,wh2,w3X,wh3,w4D,w4E,w4F,w4G,wcn,w4H,w6U]⟩,⟨[r4h,rn,r1a,r6,r1,rc,re,r3,r4,r9,ro,rR,r11,r0D,r8,r0,rO],[1,w1u,w1s,w91,w00,0xb678f1b544d704e18700,w2y,0xcb2ba4dc26ee7684a500,0x12b0db33612fae97e7000,0x3a4a60c06711f24e7480,wx,wB,wy,wp,0x6229f661fbd0c316ce00,w0k,w1t]⟩,⟨[r4h,r00,r1p,r6,r1,rc,r8,r3,r4,r7,ro,rR,r11,r0D,re,r0,rO],[1,w5N,w5N,w91,w00,w05,0x8c51740ba053e3fc2a80,0xec598e020b1b24062540,w05,0x1022e316c28ed1691800,wx,wB,wy,wp,w8V,w0k,w1t]⟩,⟨[r4h,r1w,r8,r3,r6,r1,rc,r00,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[65,0x4c795ad39091f6755e40,0x3637cd1f79682d77455c00,0x3f890b0cf4795a9a049f00,0x7506b708d5b48e46c89200,wh4,0x65933dab43a52a38a57d00,wco,wh5,0x50e34b76c5fe06eaed4300,wh6,wh7,wh8,wh9,0x22b05ebf13c2bad848a800,wha,whb]⟩,⟨[r4h,r1k,r6,r3,re,r1,rc,rn,r4,r9,ro,rR,r11,r0D,r8,r0,rO],[3,w5N,w8X,wcp,w3h,w0u,0x2236ad51fce850ea49500,w8Y,0x3812919a238f0bc7b5000,0xaedf22413535d6eb5d80,wH,wI,wJ,wK,0x1267de325f37249446a00,w0w,w2g]⟩,⟨[r4h,r1t,r8,r00,r3,r1,rc,r6,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[35,0x131e56b4e4247d9d5790,0x1f08593fe127e97ba8d800,whc,0x204213dc7ecb27a50314c0,0x6925cfbe09647cf0c612e8,0x337a2db1791ca40f1a6000,0x423b2eaf80d897e6be6d00,0x20eab4461680d9cb8f6280,0x251ef2d6c537948715fb00,0x28f72f7bf2d324d40d6d5,0x5299777547ace5a1596a1,0x1af1eb55a7566b8fc14da,0x47a87a59b3bcd7b8412bb,0x114cc7d7619287db934500,0x44a9d70a7deae8206bdf00,-0x163906b81796763c400245]⟩,⟨[r4h,r1y,r6,rn,r3,r1,rc,re,r4,r9,ro,rR,r11,r0D,r8,r0,rO],[3,w8Z,w90,w1u,wcp,w0u,whd,w3h,whe,whf,wH,wI,wJ,wK,whg,w0w,w2g]⟩,⟨[r4h,r00,r2N,r6,rx,r1,rr,rj,r4,r9,ro,rR,r11,r0D,r2,r0,rO],[1,w1s,wcq,wcr,w0K,w00,0x554d4c37eddf8298f3200,w6S,w0K,w05,wx,wB,wy,wp,0x131e56b4e4247d9d57900,w0k,w1t]⟩,⟨[r4h,r00,r0j,rk,r6,r1,r2,re,r4,r9,ro,rR,r11,r0D,r0r,r0,rO],[1,w1s,0x43c31db679d506196dd00,0x27831728a69318b2db080,wcr,w00,0x686ba2ecd20400364ab00,0x2dca350f474c69e618180,w0K,w05,wx,wB,wy,wp,wcq,w0k,w1t]⟩,⟨[r4h,r2y,re,rc,r6,r1,r0S,r4,r9,ro,rR,r11,r0D,r7,r0,rO],[1,w1s,w2y,wcj,w8W,w00,w6S,wck,wci,wx,wB,wy,wp,w8V,w0k,w1t]⟩,⟨[r4h,r02,r4,r3,rc,r1,ru,r1v,r6,r8,ro,rR,r11,r0D,rK,r0,rO],[5,0x5fe20e59ec0c72f9cb0,w3X,0xa7bbeff18400d74d7d430,w3X,w4C,0x2881bf9648f2c75aa2be0,whh,0xdd73f80a83b94307a97a0,wgX,w4D,w4E,w4F,w4G,0x399b656dba29fd707ed20,w4H,w6U]⟩,⟨[r4h,rn,r1x,rk,r7,r1,r3,r8,r4,r9,ro,rR,r11,r0D,r6,r0,rO],[1,w1u,w1s,w2y,wgZ,w00,0x333b1d6671f376b07a000,w6T,w0K,w05,wx,wB,wy,wp,wgY,w0k,w1t]⟩,⟨[r4h,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[5,wcm,wh2,wcl,w0w,w4C,wh0,wh1,w3X,wh3,w4D,w4E,w4F,w4G,wcn,w4H,w6U]⟩,⟨[r4h,r1a,r6,r8,r3,r1,rn,rc,r4,r7,ro,rR,r11,r0D,re,r0,rO],[1,w1s,w91,whi,w14,w00,w1u,w05,w05,whj,wx,wB,wy,wp,w2y,w0k,w1t]⟩,⟨[r4h,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,ro,rR,r11,r0D,r0,rO],[11,wcs,0x505b1854d610dc297400,0x75d048881761d9ed94280,0x74245912d81318a5a4100,0x210be234695a18a37173a8,0x1c130b18cb071823544600,0xc0efff8ffc73597aba700,0xa949c7a3153e871bffd00,0x14b0c9161cc6053e1f9d00,0xa58648b0e63029f0fce80,0xcdff8fb11cd54b7ac72d,0x19f5b7d466fbd32414c99,0x877eae067cab4173cc0a,0x1685684813eae4b6405e3,0x159476c8c87d072021e700,-0x6fbfacc24aba180a6671d]⟩,⟨[r4h,r1w,r8,r3,r6,r1,rc,r02,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[125,0xb0eb393d9c2709a92f40,0x73ed435df94153ea0e9400,0x8e0200cfcd85d19a7fe700,0xdeb7d88c451ba409274200,0x177870a82218b7512c36818,0xc5ab4cce13070d89715100,wco,0x758f5f4374f0c0b26dcd80,0xa037db153c2c99ae070700,0x924e3bdf3ea8f13e7918b,0x126ff86109244eaf71ac3f,0x603b6d0d55a25b93b25e6,0xffebfe1bcb1026ffc42e5,0x5848826c58db3a679f3200,0xf53a0000e646f3e1814100,-0x4f5df36ce68713fbc0081b]⟩,⟨[r4h,r1k,r8,r3,re,r1,r6,rn,rr,r4,r9,ro,rR,r11,r0D,r0,rO],[3,w5N,w3i,whk,w3h,w0u,w8X,w8Y,whl,w15,w0r,wH,wI,wJ,wK,w0w,w2g]⟩,⟨[r4h,r1t,r8,r02,r3,r1,rc,r6,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[65,whh,0x41cf870f45884f75139e00,whc,0x477e8ebdeb51632540b8c0,wh4,0x5f99c292bc59c2f77a2000,0x7b0032215cfff587f3ef00,wh5,0x44f05545b7673868968900,wh6,wh7,wh8,wh9,0x2d13f65a0d3bbc53401480,wha,whb]⟩,⟨[r4h,r1y,r8,rn,r3,r1,r6,re,rc,r4,r9,ro,rR,r11,r0D,r0,rO],[3,w8Z,whg,w1u,wcp,w0u,w90,w3h,whd,whe,whf,wH,wI,wJ,wK,w0w,w2g]⟩,⟨[r4h,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,ro,rR,r11,r0D,r0r,r0,rO],[3,whm,0x68c8afd9eb78042751b00,0x3933faefc76f2fda1f980,whn,w0u,0xa1d3f62a470feacc0e340,who,0xb65835f328911f8ba4280,w0r,wH,wI,wJ,wK,0x7e4009ed50ef021919f80,w0w,w2g]⟩,⟨[r4h,r02,r1K,r3,rk,r1,r0j,r2,ri,r4,ro,rR,r11,r0D,r0r,r0,rO],[1,0x74103889364c802d320,whp,0x1f369a0c1b63c0bcf2ce0,0x4d861609f487aa354a700,w00,0x5d914939bf2ef4feb6c80,0x6bcd06cf36becb13cd600,w0K,w05,wx,wB,wy,wp,0x26038d5c25923c3f98bc0,w0k,w1t]⟩,⟨[r4h,r02,r1p,rk,r0j,r1,r2,re,ri,r4,ro,rR,r11,r0D,r0r,r0,rO],[3,whm,who,whn,whq,w0u,0x14367146da43c613b68200,0x604187ae3912c0810e140,w15,w0r,wH,wI,wJ,wK,whr,w0w,w2g]⟩]
theorem Q5:WidePrice73.allOkay73 17 C57=true:=by decide +kernel
abbrev C58:_L:=[⟨[r4h,r1w,r0j,rk,re,r1,r2,r02,ri,r4,ro,rR,r11,r0D,r0r,r0,rO],[3,0x1652fc103aea9c12db0,whq,0x892ff84846d168378dca0,0x5f6249d596c5966851860,w0u,0x141a898bc5fa20d09ef040,0x15c30a99ba2e58087960,w15,w0r,wH,wI,wJ,wK,whr,w0w,w2g]⟩,⟨[r4h,r1t,r02,rk,r1,r2,re,r0r,ri,r4,ro,rR,r11,r0D,r0j,r0,rO],[13,whp,0x61178d71837b7ba71400,0x2576b925a1feb5cd23d900,0x270e0b5536b04ba9e32b98,0x579695885c7b050016de00,0x198638c274af847e28a200,0x1ec6fb1fca3d2bb0948700,0x1873d65ff375a91adf8b00,0xc39eb2ff9bad48d6fc580,0xf373d85cf387b64b487b,0x1eae07cc79b53f592fd6f,0xa021594d7c1036147cc6,0x1a9da9c98be70e4bc06f5,0x4bce3c08c2c2dc88c55f00,0x1980e978ecf0d9e0281100,-0x841111fce3f333af3340b]⟩,⟨[r4h,r09,r4,r3,rc,r1,r1v,r6,r8,ru,ro,rR,r11,r0D,rK,r0,rO],[15,whs,w8P,0x1e29a3ebf3a4bd934cd2c0,w8P,w8O,wct,0x2949d139007f34c993a800,0xf7201bac2fce1f3e3ff80,0x6e48c114512ee096a2700,w8Q,w8R,w8S,w8T,wht,w8U,wch]⟩,⟨[r4h,r09,r1K,r3,r8,r1,rc,r6,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[15,whs,wct,0xf50bf3ef205e691828840,0x116396e7b23032fcb56300,w8O,0x160fca70a19e8f742fe000,0x1c6281b8ee13aed09ac100,w8P,0xfe8b1377917d1f0c04700,w8Q,w8R,w8S,w8T,wht,w8U,wch]⟩,⟨[r4h,r1a,r3,r8,rn,r1,rc,r6,r4,r7,ro,rR,r11,r0D,re,r0,rO],[1,w1s,w14,whi,w1u,w00,w05,w91,w05,whj,wx,wB,wy,wp,w2y,w0k,w1t]⟩,⟨[r4h,r09,r1p,rr,r8,r1,r6,re,r4,r9,ro,rR,r11,r0D,r3,r0,rO],[5,0xf11148fe8232947c5c0,0x2327daa51da7605222c0,0x33446c0f03c9370c91c00,0x57b2e88744346e7d9a900,w4C,0xd4bcedd788761e46cf700,0x3d5a39fd3d6279ee40c00,0x967a13898b719a7dfd300,w3X,w4D,w4E,w4F,w4G,0x3a428eaad4a03169b1240,w4H,w6U]⟩,⟨[r4h,r1w,r6,r3,r8,r1,rc,r09,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[95,wct,0xa9df47ca8d681927f7ea00,0x66c585ee60ff961a424300,0x643b789d677208e9f5ec00,0x11d66a196197e77b219a108,0x959f453cab561be10b6700,wco,0x59587b99aacb73bace5480,0x788d93460115504c7a2500,0x6f3137be2561ad1affdf9,0xe032d687796793da84fb5,0x4922ec7ac633b63d0cae2,0xc2802785c349b73d432d7,0x48db24dcb8e4f0caece400,0xba5f47aec37d9aa124cb00,-0x3c51a485f6e18a11400629]⟩,⟨[r4h,r1k,re,rr,r8,r1,r6,rn,r4,r9,ro,rR,r11,r0D,r3,r0,rO],[3,w5N,w3h,whl,w3i,w0u,w8X,w8Y,w15,w0r,wH,wI,wJ,wK,whk,w0w,w2g]⟩,⟨[r4h,r1t,r3,r09,r8,r1,rc,r6,r4,rg,ro,rR,r11,r0D,rK,r0,rO],[25,0xfd6494112cb9001e8d8,0x19f028a69a8722b290f360,0x3d113cfc3b69efeaa060,0x1cfb50d77e5054fa83a500,0x4b1b021a06b57dd08d7b38,0x24c4fc110d5d99c1a52000,0x2f4ed8343776235bac9700,0x1783130d7dc9c023af8f80,0x1a83d2071f27b33beb2100,0x1d42d8c63fbb6372e504f,0x3affe79cea0dc897d2273,0x133f15cf7786df1d8a12e,0x332f32d25bd007ccc0d61,0x132c321f232ec61a743c00,0x310b9999c7a7ca604d0d00,-0xfdf9715c7b49d98c0019f]⟩,⟨[r4h,r1y,rr,rn,r8,r1,r6,re,r4,r9,ro,rR,r11,r0D,r3,r0,rO],[3,w8Z,0x2b50e30976eb5d079e600,w1u,w3i,w0u,w90,w3h,w15,w0r,wH,wI,wJ,wK,0x16b6db4b2c9058e84cd00,w0w,w2g]⟩,⟨[r4h,r09,r1e,r9,r0j,re,r1,r2,r4,rk,ro,rR,r11,r0D,r0r,r0,rO],[1,whu,0x2faf2a407333160a80,0xf1e16d732e9c29b43a80,whv,0x38dc7503d7290d34ee8c0,w00,0x88d341eaf9a5843b10700,0x1e71d2bdee551eaf53200,0x32c20b54d2dbbbe65b540,wx,wB,wy,wp,whw,w0k,whx]⟩,⟨[r4h,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,ro,rR,r11,r2u,r20,r3V],[9,wgC,wgD,wgE,wgF,wgG,wgH,wgI,wgJ,wgK,wgL,wgM,wgN,wgO,wgP,wgQ,wgR]⟩,⟨[r4h,r1e,rn,rk,rc,re,r1,r1H,ri,r2,ro,rR,r11,r2u,r4,r0,r3V],[3,w0d,w4B,w4B,w5M,wgS,w0u,w4B,w8I,wgT,wH,wI,wJ,wK,w8J,w0w,wgU]⟩,⟨[r4h,r2x,r6,r3,re,r1,ru,r8,r4,r9,ro,rR,r11,r2u,rn,r0,r3V],[1,w1s,wgV,0x3480d73d158ed9b6eb80,w2y,w00,wgW,w6T,w0K,w05,wx,wB,wy,wp,w1u,w0k,w1t]⟩,⟨[r4h,r00,rc,rk,r6,r1,r2,r4,rg,r3,ro,rR,r11,r2u,rn,r0,r3V],[1,w1s,w0K,0x191c779a82e544ccf4400,wcr,w00,0x1965749b84ddced094a00,w05,w0K,0xfb1cac091cf4b0018a80,wx,wB,wy,wp,wcq,w0k,w1t]⟩,⟨[r4h,r2y,re,rc,r6,r1,r0S,r4,r9,ro,rR,r11,r2u,r7,r0,r3V],[1,w1s,w2y,wcj,w8W,w00,w6S,wck,wci,wx,wB,wy,wp,w8V,w0k,w1t]⟩,⟨[r4h,r02,r1e,rk,rc,r4,r1,rn,ri,r3,ro,rR,r11,r2u,r2,r0,r3V],[15,0x752e5386b8ffb2b17100,0x1652fc103aea9c12db00,0x47a1d0d8927c3041138500,0xdd3d20f75e2566d575100,0x103339766a98a51d944480,w8O,0x249e7a1a19cfe7d7735000,0x19b235ba1239f6dd31b00,0x254d3e601a4946e7176a00,w8Q,w8R,w8S,w8T,0x376005e19193a723744200,w8U,-0x916888726ac2fe8e1b9f9]⟩,⟨[r4h,r09,r1e,rk,rc,re,r1,rn,rg,r4,ro,rR,r11,r2u,r2,r0,r3V],[1,whu,0x2faf2a407333160a80,0x2191454297a93f3029b40,0x1130c6123b327cb631a00,0x27abaef19bf6907ebcec0,w00,whw,0x4255e7610917435dbf00,0xf53bbe6bb6b5c140f780,wx,wB,wy,wp,0x3bb8d1fd652351a8a6a80,w0k,whx]⟩,⟨[r4h,rj,r3n,rdu,r0V,r2,r1,r8k,rb,r01,rr,rR,r11,r77,r63,r0,rc8],[1,w8W,w0d,w6T,wx,0x11dcea5390cc3a2cb1c00,w00,0x630c3cad2835140e82400,0x1411e6aca81f9d3596f80,w1u,0x65576272094b77e80cd00,wB,wy,wp,0x14b2b326e21771a31e00,0xb51aed47b7ef8ca9a580,w1u]⟩,⟨[r4F,r2,r1c,rf,rj,r1,r0b,r5,rb,rh,r25,r0a,rfN,ri,r0,r0V],[1,0x6812807c577f346b68000,w0K,0x653cebe7940cefdceff00,w3f,w00,wr,w0d,w05,wx,wB,wy,wp,0x661947115f7d93e59f00,w14,0x2428301a35a171b238004]⟩,⟨[r4F,rd,r2i,rf,r2,r1,ra,r1c,r5,ri,rb,rh,r25,r0a,r3o,r3,r0,r0V],[3,wr,w3j,w5O,w5P,w0u,wr,w3g,w0z,w15,w0r,wH,wI,wJ,wK,wr,w1k,w92]⟩,⟨[r4F,rd,rO,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r25,r0a,r3o,r3,r0,r0V],[3,wr,w3j,w5P,w0u,wr,w5O,w3g,w0z,w15,w0r,wH,wI,wJ,wK,wr,w1k,w92]⟩,⟨[r4F,r5,rd,r1c,rf,r2,r1,ra,r0V,ri,rb,rh,rF,r0a,r3o,r3,r0,r3V],[3,w0z,wr,w3g,w5O,w5P,w0u,wr,w92,w15,w0r,wH,wI,wJ,wK,wr,w1k,w3j]⟩,⟨[r4F,rq,r5F,r3,rr,r1,r8,r2,r5,ry,rh,rbx,r8I,raE,r1n,r05,r0],[3,w4I,w6V,w2R,w6W,w1g,w6V,0x880bdbe4a56cdab68300,w0z,w0r,wH,wJ,wK,wI,w15,w1g,w0w]⟩,⟨[r4F,rd,rq,ri,r1,ra,r2,rf,r5,r0w,ry,rh,rbx,r8I,raE,r0Z,r05,r0],[3,wr,w4I,w93,w1g,wr,0x10437bd2f69d5580655500,w2R,w0z,-0x156003e5d3ff5e70ceb700,w0r,wH,wJ,wK,wI,w3g,w1g,w0w]⟩,⟨[r4F,rq,r5F,r3,rN,r2,r1,rg,rf,r5,rb,rh,rbx,r8I,raE,r0Z,r05],[3,w4I,w6V,0x2adb9330e16cd162b3500,w1k,0xd95c29fe886886a3a2000,w1g,w8M,0x76922d541d9a5c463b800,w0z,w0w,wH,wJ,wK,wI,0x6624a9daf039ff85d1100,w1g]⟩,⟨[r4F,rdZ,rU,rd,r2,r05,r1,ra,r6i,r5,r3,ry,rh,r25,r0a,r5Q,rf,r0],[3,w3g,w93,wr,why,w1g,w1g,wr,w3j,w0z,w3f,w0r,wH,wI,wJ,wK,w3W,w0w]⟩,⟨[r4F,r05,ri,r0I,ri3,r5,r1,ra,r6i,rd,r2,ry,rh,r25,r0a,r5Q,rmr,r0],[3,w1g,w3W,wr,w94,w0z,w1g,wr,w3j,wr,w4z,whz,wH,wI,wJ,wK,w2R,w0w]⟩,⟨[r4F,r3,rms,r05,r0I,r2,r1,ra,r6i,ri,rd,ry,rh,r25,r0a,r5Q,r5,r0],[3,w94,w3g,w1g,wr,w4z,w1g,wr,w3j,w3W,wr,whz,wH,wI,wJ,wK,w0z,w0w]⟩,⟨[r4F,rN,rg,r2,rb,r1,ra,r6i,r5,r3,rdZ,rh,r25,r0a,r5Q,rd,rf,r05],[3,w1k,w8M,why,w0w,w1g,wr,w3j,w0z,w3f,w3g,wH,wI,wJ,wK,wr,w3W,w1g]⟩,⟨[r4F,r2,r5,rU,r05,r1,ra,rr,re0,re1,rd,ry,rh,r25,r1b,r2k,r0,r4c],[3,w4z,w0z,w93,w1g,w1g,wr,w3W,w2R,w94,wr,w0r,wH,wI,wJ,wK,w0w,w3j]⟩,⟨[r4F,r9w,r05,rU,r5,r1,ra,r6Z,rd,rf,ry,rh,r25,r1b,r2k,r7,r0,r4c],[1,whA,w21,wcu,w0d,w21,w6X,whB,w6X,whC,w05,wx,wB,wy,wp,whD,w0k,whE]⟩]
theorem Qc:WidePrice73.allOkay73 17 C58=true:=by decide +kernel
abbrev C59:_L:=[⟨[r4F,r05,r6Z,r5,r2,r1,rr,r3,rU,ry,rh,r25,r1b,r2k,r8o,r0,r4c],[1,w21,w0K,w0d,w4A,w21,w6R,wcv,wcu,w05,wx,wB,wy,wp,wr,w0k,wp]⟩,⟨[r4F,r9w,r05,r7,r8p,r1,rd,ra,r6Z,ri,r5,ry,rh,r25,r1b,r2k,r0,r4c],[3,w4z,w1g,0x544a4fd2a4b3028293000,0x1345bd43237f333770a200,w1g,w4A,w4A,0x92ee13ad38ec05ce1b500,w93,w0z,w0r,wH,wI,wJ,wK,w0w,-0x804d2ee1222ebe6c7265]⟩,⟨[r4F,r2,r5,rd,rb,r1,ra,rr,re0,rN,rg,re1,rh,r25,r1b,r2k,r05,r4c],[3,w4z,w0z,wr,w0w,w1g,wr,w3W,w2R,w1k,w8M,w94,wH,wI,wJ,wK,w1g,w3j]⟩,⟨[r4F,r9w,rb,rg,r5,r1,ra,r6Z,rd,rN,rf,rh,r25,r1b,r2k,r7,r05,r4c],[1,whA,w0k,wcg,w0d,w21,w6X,whB,w6X,w14,whC,wx,wB,wy,wp,whD,w21,whE]⟩,⟨[r4F,r05,r6Z,rg,r5,r2,r1,rr,rb,rN,r3,rh,r25,r1b,r2k,r8o,r4c],[1,w21,w0K,wcg,w0d,w4A,w21,w6R,w0k,w14,wcv,wx,wB,wy,wp,wr,wp]⟩]
theorem Q00:WidePrice73.allOkay73 17 C59=true:=by decide +kernel
abbrev C60:_L:=[⟨[r4F,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rh,r25,r0a,rfN,r0,r0V],[1,0x1d2e65663c5d93504780,w1v,w1v,w1h,w3e,w00,w1h,w5Q,w1v,w0d,w05,w95,wx,wB,wy,wp,w14,w3k]⟩,⟨[r4F,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r25,r0a,r3o,r0,r0V],[1,w1h,w6Y,w1v,w5Q,w3e,w00,w1h,w1v,w1v,w0d,w05,w95,wx,wB,wy,wp,w14,w3k]⟩,⟨[r4F,rd,rO,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r25,r0a,r3o,r0,r0V],[1,w1h,w6Y,w1v,w5Q,w3e,w00,w1h,w1v,w1v,w0d,w05,w95,wx,wB,wy,wp,w14,w3k]⟩,⟨[r4F,r5,rd,r1O,rp,rf,r2,r1,ra,r3,r0V,ry,rg,rh,rF,r0a,r3o,r0,r3V],[1,w0d,w1h,w1v,w1v,w1v,w3e,w00,w1h,w5Q,w3k,w05,0x8359e420836f069c9d00,wx,wB,wy,wp,w0k,w6Y]⟩,⟨[r4F,rN,rd,r1O,rb,rf,r2,r1,ra,r3,r0V,rg,r5,rh,rF,r0a,r3o,rp,r3V],[1,w14,w1h,w1v,w0k,w1v,w3e,w00,w1h,w5Q,w3k,0x46fcc9444f741c6a2c700,w0d,wx,wB,wy,wp,w1v,w6Y]⟩,⟨[r4F,r1q,r0q,rf,r78,r1,ri,r05,r2,rp,rb,rh,r25,r0a,r3o,r0d,r0,rbs],[1,w96,w0d,wcw,wcx,w21,wcy,w21,wcz,w0d,w05,wx,wB,wy,wp,wcA,w14,w97]⟩,⟨[r4F,r1q,r0q,rf,ri,r78,r1,rb,r05,rp,r2,rh,r25,r0a,r3o,r0d,r0,rh2],[1,w96,w0d,wcw,wcy,wcx,w21,w05,w21,w0d,wcz,wx,wB,wy,wp,wcA,w14,w97]⟩,⟨[r4F,r1q,r0q,rf,ri,r78,r1,rp,r05,r2,rb,rh,r25,r0a,r3o,r0d,r0,r5G],[1,w96,w0d,wcw,wcy,wcx,w21,w0d,w21,wcz,w05,wx,wB,wy,wp,wcA,w14,w97]⟩,⟨[r4F,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh,rh3,reH,r2d,reI,r3,r0,r0V],[3,wr,w4I,w5P,w8N,w0u,wr,w5O,w0z,w15,w0r,wH,0x31eb9270c3e82edd2953f,wJ,wK,wI,wr,w1k,w92]⟩,⟨[r4F,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh,reI,r05,r2k,r3,rpi,r0,rcd],[3,wr,w4I,w5P,w8N,whF,wr,w5O,w0z,w15,w0r,wH,wI,whG,wK,wr,wJ,w1k,whH]⟩,⟨[r4F,rd,rq,r2,rcd,r1,ra,rf,r5,ri,rb,rh,r05,rT,rpi,r2k,r3,reI,r0],[3,wr,w4I,w5P,whH,whF,wr,w5O,w0z,w15,w0r,wH,whG,w8N,wJ,wK,wr,wI,w1k]⟩,⟨[r4F,rd,rq,r2,rT,rf,ra,r05,r5,ri,rb,rh,rkz,r0Z,rpi,reI,r1n,r0,r5O],[3,wr,w4I,0xaf9d80cbf5f99f7060aef,0x15ac7c872bfc15ff39591,w2R,wr,w0u,w0z,0x7c6b841e8b04382fa722,w0r,wH,wK,0x1d65d8664c20e9c3af2ef,wJ,wI,0x294143551be38c9781eef,w1k,0x9ecbdfa64ffabc4a3a038]⟩,⟨[r4F,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0V,rm,r5,rh,rF,r0a,r3o,r0,r3V],[1,0x35485bc0e0f4b64827100,0x677e547fcec60d4c08200,w05,w5R,w6Q,whI,w00,whI,0x176cbfdf5b28b217f5900,0x2ae1221aa4a1575a23e04,-0x2174e34eecfd11b9f5600,w0d,wx,wB,wy,wp,w14,0xe871970e65b45a7cc509]⟩,⟨[r4F,rfK,r5,ry,rp,re,r1,ra,r6i,r1E,r0V,rm,rd,rh,r25,r0a,r5Q,ri5,r0],[5,0x14c1ff1a0ec23f1f891a00,w1u,w3X,0x6451625bb24bbc53fe200,0x3dd2c970dbcec1765a800,w4C,0x9d10c63ef4175723df200,whJ,0x3f13b0c34317fb3458f00,whK,whL,0x1ee964b86de760bb2d400,w4D,w4E,w4F,w4G,0xf9ccf4683dcd795566e00,w4H]⟩,⟨[r4F,rN,r5,rg,rb,re,r1,ra,r6i,r1E,r0V,rm,rfK,rh,r25,r0a,r5Q,ri5,rp],[5,0x51b4e1c0ec6020c1f7f80,w1u,0xdd27a8e21a7bb9d065600,w4H,0x5cbc2e2949b6223187c00,w4C,0xbbfa2af761feb7df0c600,whJ,0x5dfd157bb0ff5bef86300,whK,whL,0x16b0956595a0b52b3bee00,w4D,w4E,w4F,w4G,0x118b65920abb4da1094200,0x4567fda344645b98d0e00]⟩,⟨[r4F,ra,rm,rd,r3,r2,r1,rf,r5,r0V,rp,rb,rg,rh,rF,reH,r1f,r0,r7o],[1,w1h,-0x16ccd0f52665ba11ed900,w1h,w5Q,w3e,w00,w1v,w0d,w3k,w1v,w05,w95,wx,wB,wy,wp,w14,w6Y]⟩,⟨[r4F,rm,r0q,ri,r6Z,r2,r1z,r0w,rf,r05,ry,rh,r25,r1b,r2k,r28,r0,r4c],[1,w96,w0d,wcu,whv,0xaf6bef2a208c157892400,0x35873057d9f811c50fa04,-0x6e458e76e0bd0bb13e700,0x9db33a321fc7970089700,w00,w05,wx,wB,wy,wp,0x25867e0c34502b7ec5700,w0k,-0x6646d795293c38074f77]⟩,⟨[r4F,r1C,rkt,r8o,rm,r2,r05,r1,rku,rr,ri,r4c,rh,r25,r1b,r2k,rb,ry],[1,w0d,0x4da08c9469c6324067500,whM,w1u,w4A,whN,whO,0x3c165e12f5bbb5c0e2000,whP,whQ,whR,wx,wB,wy,wp,w0k,whS]⟩,⟨[r4F,r1C,r2,rm,rkv,rf,r1,r3,r05,ri,rb,rh,r25,r1b,r2k,r8o,ry,r4c],[1,w0d,0x8634a99c27c586faf3800,w1u,0x118a2e81740a7c7f85500,whP,whO,0x10b7b95a75546190d00,whN,whQ,w0k,wx,wB,wy,wp,whM,whS,whR]⟩,⟨[r4F,r1C,rp,r3,rH,rE,r1z,rf,r05,rm,rb,r2,rh,rF,r0a,r5Q,r0q,r4S],[27,whT,whU,whV,whW,whX,whY,whZ,wi0,wi1,wi2,wi3,wi4,wi5,wi6,wi7,wi8,-0x170b010012015ed2aa938d]⟩,⟨[r4F,r13,rp,re,r1Q,rE,r1,r0V,rj,r4,rg,rh,rF,r0a,r5Q,ri6,r0,r4S],[3,wcs,0x1217fcabb070fa87275700,0x215bb64ef6feb2df68300,w4B,0x296582df948c0728fb000,w0u,0x5d7c1df4b225b8569760c,0x1438dc68d1e6ca69471200,w0r,0x30a362144f4b79ca562000,wH,wI,wJ,wK,0x17be721894ac03c088db00,w0w,w2g]⟩,⟨[r4F,r13,rf,rr,rmw,rm,r1z,r1Q,r05,r4,r9,rh,rF,r0a,r5Q,rds,r0,r4S],[31,w6X,0x4ab90ac8ce7e72d6359e00,0x85ca0de2faead2cea98400,0x65a05f730b4401ebad300,0x84c6e295add7de4ab76700,0xdafd066d2453b1237d7c7c,0x58dafad2e2eb905dcaf900,0x5d217d7c6eb816e3e2a308,0x3a4f4df87fa26bdd9ee900,0x1d27a6fc3fd135eecf7480,0x2448a66677fcd779fd439,0x4928d785223a0d37234f5,0x17dd95ecc769ccfbab362,0x3f77f756c3c4848d41097,0x3b527945ccb56061910600,0x3cd0f1aa350342a05f8b00,-0x3370f7e4b7f493614c8769]⟩,⟨[r4F,rm,r3,rr,rds,r1,r05,rmx,r2,r4,r9,rh,rF,r0a,r5Q,r1Q,r0,r4S],[1,w6V,wcv,w6R,0x29f3d53d853fc1b9d2300,0x51cea595d38672215fc,0x2fbf7a60d4de11c16c5fc,w0d,w4A,w0K,w05,wx,wB,wy,wp,w6V,w0k,-0x3e194b6abe33c9f29577]⟩,⟨[r4F,r13,r2,rH,r0w,rm,r1z,rf,r05,ri,r4,rh,rF,r0a,r5Q,r28,r0,r4S],[1,w1s,0x31e001bac4bfe06b68500,0x22362f36d279a500bf900,-0x7121e6fdaa614e5b58c00,wi9,wcB,w6Q,w00,w0K,w05,wx,wB,wy,wp,wia,w0k,w1t]⟩,⟨[r4F,r29,r05,rX,rE,r1z,r2,r40,rr,r4,r9,rh,rF,r0a,r5Q,rm,r0,r4S],[3,wcs,w0u,0x779ec0e4be3c72590c80,0x4626a0861de26b1ad6880,0xf94c7fe3f9afc69c880c,0x3be053b4add4769a7d080,0x3414fe13dc1343744d880,0x19c9b32859e7985f999880,w15,w0r,wH,wI,wJ,wK,0xb8249bd02b9786913ba00,w0w,w2g]⟩,⟨[r4F,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rh,rF,r0a,r5Q,rf,r0,r4S],[3,w0z,w98,w99,w9a,w9b,w9c,w3i,w0u,w15,w0r,wH,wI,wJ,wK,w6W,w0w,wib]⟩,⟨[r4F,r0K,r3,r05,r0L,rm,r1z,r2,rE,r4,r9,rh,rF,r0a,r5Q,rf,r0,r4S],[3,w0z,w99,w0u,w3i,w9a,w9c,w98,w9b,w15,w0r,wH,wI,wJ,wK,w6W,w0w,wib]⟩,⟨[r4F,r1C,rp,r3,rH,rf,r1z,rE,r05,rm,rb,r2,rh,r25,r0a,r3o,r0q,r5G],[27,whT,whU,whV,whW,whZ,whY,whX,wi0,wi1,wi2,wi3,wi4,wi5,wi6,wi7,wi8,0x170b010012015ed2aa938d]⟩,⟨[r4F,r13,rm,r2,r1Q,r3,r1z,r05,rf,r4,r9,rh,r25,r0a,r3o,rH,r0,r5G],[1,w1s,wi9,0x88486d13bf1963920a00,wia,0x295b7ae988ce4a3247b00,wcB,w00,0x41dc4e81cfc861ac0200,w0K,w05,wx,wB,wy,wp,0x19e02edc234210c022700,w0k,wic]⟩,⟨[r4F,r29,r2,r05,r5u,rH,r1z,rf,rj,r4,r9,rh,r25,r0a,r3o,rm,r0,r5G],[1,w1s,0x2e2f3a3900497d6c8f000,w00,0xa721e13f8551b538ba00,0xf6e10c82aecf56c96d00,wcB,0x3a7479053fc395cf68c00,0x8dd744b7cfc3f67a0d00,w0K,w05,wx,wB,wy,wp,-0x6471de6a0b951333d100,w0k,wic]⟩,⟨[r4F,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rh,r25,r0a,r3o,rf,r0,r5G],[3,w0z,w98,w99,w9a,w9b,w9c,w3i,w0u,w15,w0r,wH,wI,wJ,wK,w6W,w0w,wid]⟩,⟨[r4F,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rh,r25,r0a,r3o,rf,r0,r5G],[3,w0z,w98,w0u,w3i,w99,w9c,w9a,w9b,w15,w0r,wH,wI,wJ,wK,w6W,w0w,wid]⟩]
theorem Qd:WidePrice73.allOkay73 18 C60=true:=by decide +kernel
abbrev C61:_L:=[⟨[r4F,r8y,r0q,rE,rb,r2,rp,r1,rf,r05,rH,r3,rm,rh,r25,r0a,r3o,r0],[1,w97,w0d,0xd587244f3aae62005b00,w05,0x25ab45b1a640f9cdbce00,w5R,0xee52e15cafb383c6f7fc,0x438132356ba1067679500,0x212c1af09fb65ff71e3fc,0x7854aaceb23d8c0b4300,0xe7ec9d306487a7d7200,0x1f429fc09c84962eb7100,wx,wB,wy,wp,w14]⟩,⟨[r4F,rp,rm,r3,r0f,r2,rE,ra,rf,rd,r5,rb,rg,rh,r25,r0a,r1f,r0,r89],[3,wcC,wcD,wcE,-0x9033db134014c89aa93e8,wcF,wcG,w5S,wcH,w5S,w0z,w0r,wcI,wH,wI,wJ,wK,w1k,-0x92f661d68a2de0bc9df64]⟩,⟨[r4F,rp,r1Y,r3,r2,rE,rm,ra,rf,rd,r5,rb,rg,rh,r25,r0a,r1f,r0,rbu],[3,wcC,w00,wcE,wcF,wcG,wcD,w5S,wcH,w5S,w0z,w0r,wcI,wH,wI,wJ,wK,w1k,-0x62e518d01f7c48891036c]⟩,⟨[r4F,rp,rm,r3,r2,re3,rE,ra,rf,rd,r5,rb,rg,rh,r25,r0a,r1f,r0,re4],[3,wcC,wcD,wcE,wcF,w0u,wcG,w5S,wcH,w5S,w0z,w0r,wcI,wH,wI,wJ,wK,w1k,0x2c286c34a191821f4b7c]⟩]
theorem Q04:WidePrice73.allOkay73 18 C61=true:=by decide +kernel
abbrev C62:_L:=[⟨[r4F,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh,rh4,reH,r2d,rce,r0,r0V],[1,w9d,w9e,w1h,w9f,w9g,w00,w1h,w9h,w9i,w0d,w5R,w05,wx,0x3570c41403cb869eddd5,wy,wp,wB,w14,w3k]⟩,⟨[r4F,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh,rh5,r0V,r2k,rfO,r0,re2],[1,w9d,w9e,w1h,w9f,w9g,w00,w1h,w9h,w9i,w0d,w5R,w05,wx,0x4ee1ee3119e46df75de2,w3k,wp,wy,w14,wB]⟩,⟨[r4F,rq,r3,rd,rX,reE,r1,ra,rf,r2,r5,rp,rb,rh,r0V,r10,rfO,r2k,rce,r0],[1,w9d,w9e,w1h,w9f,0x291f6e7084190c4e8577,w00,w1h,w9h,w9i,w0d,w5R,w05,wx,w3k,w9g,wy,wp,wB,w14]⟩,⟨[r4F,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh,r8,r0V,r8I,rfO,rce,r0],[3,0x19e49ddd3b22a1d5f34b4,0xd99d6a44a08e3d4d7690,wie,0x77675bc5aa14614e526c,0x963b802c407993eb925b,w0u,wie,0x93d3e9e0b4fe49d417670,0xd10f06800fae0f3699504,w0z,w0K,w0r,wH,0x33674a0ca51f4f6226d4c,0x303d28c803265a8748e4,wK,wJ,wI,w1k]⟩,⟨[r4F,rq,r3,rd,rX,r10,r2,ra,rf,r05,r5,rp,rb,rh,rmE,reH,rF,rce,r0,r5O],[1,w9d,w9e,w1h,w9f,w9g,w9i,w1h,w9h,w00,w0d,w5R,w05,wx,wp,wy,0xc1354037bf712b9233d,0x19af2bbd19d44eefb52e,w14,0x45a2466d8224403da1ffc]⟩]
theorem QZ:WidePrice73.allOkay73 19 C62=true:=by decide +kernel
abbrev C63:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem QC:WidePrice73.allOkay73 1 C63=true:=by decide +kernel
abbrev C64:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r76,r1o,ra],[1,1,2]⟩]
theorem Q0f:WidePrice73.allOkay73 2 C64=true:=by decide +kernel
abbrev C65:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rsH,rpj],[-1,1]⟩,⟨[rat,rpj],[1,1]⟩,⟨[r0s,r9i],[1,-1]⟩,⟨[r0s,rih],[1,1]⟩,⟨[reJ,r0s],[-1,1]⟩,⟨[reJ,r9i],[1,-1]⟩,⟨[reJ,rih],[1,1]⟩,⟨[r0s,rfP],[1,1]⟩,⟨[rdv,rfP],[1,1]⟩,⟨[r0s,reK],[1,1]⟩,⟨[rdv,reK],[1,1]⟩,⟨[r9i,reK],[1,1]⟩,⟨[r0s,raF],[1,1]⟩,⟨[rdv,raF],[1,1]⟩,⟨[r9i,raF],[1,1]⟩,⟨[rym,re6],[1,-1]⟩,⟨[re6,ryn],[1,1]⟩]
theorem Qk:WidePrice73.allOkay73 3 C65=true:=by decide +kernel
abbrev C66:_L:=[⟨[r92,r93,rh7,ryo,ryp],[-4,4,4,4,1]⟩]
theorem Q0v:WidePrice73.allOkay73 5 C66=true:=by decide +kernel
abbrev C67:_L:=[⟨[r6j,ryq,rg,rb5,ryr],[4,4,4,4,1]⟩,⟨[r6j,r1r,rys,rc9,ryt],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,ryu,ryv],[4,4,4,4,1]⟩,⟨[r75,r4D,r5q,rc4,r94,rfQ,rii],[10,-6,-6,2,12,10,1]⟩,⟨[r2,r95,rpk,r54,rpl,r3B],[1,-3,1,2,1,1]⟩,⟨[r92,ryw,ryx,ryy,r3B],[-5,1,1,1,1]⟩,⟨[ryz,ryA,r3B,ryB,r5q],[1,1,-5,1,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem QI:WidePrice73.allOkay73 6 C67=true:=by decide +kernel
abbrev C68:_L:=[⟨[r2,r27,rfA,rsI,rfB,rfR,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r92,r27,ryC,ryD,rkA,ryE,rpm,r43],[-5,1,3,-1,2,1,-1,3]⟩]
theorem Q0m:WidePrice73.allOkay73 7 C68=true:=by decide +kernel
abbrev C69:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,rkB],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rij,r94],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rik,r3,r6o,r6w,r6x,rcQ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r5m,ra,r7L,ril,r3,rim,r7,rcQ,rin],[6,14,2,10,6,-6,2,12,1]⟩,⟨[r5m,ra,r7L,rg,r8Q,rfR,r7,rio,reL],[6,14,2,6,-6,12,2,10,1]⟩,⟨[rb2,rsJ,rip,r54,rsK,r9f,rcE,rsL],[4,12,8,14,6,6,12,-3]⟩]
theorem QQ:WidePrice73.allOkay73 8 C69=true:=by decide +kernel
abbrev C70:_L:=[⟨[r75,r4D,rsM,rcf,rg,r2O,r94,rfQ,ra7,rsN],[10,-6,2,6,14,2,12,10,6,1]⟩,⟨[r2,r4D,rfv,rcf,rkC,riq,rkD,rg,r94,rkE],[2,-6,2,6,6,16,6,14,12,1]⟩,⟨[r9N,rey,rez,r1,rsO,ra3,r43,rsP,rmF,rsQ],[1,25,42,42,50,15,20,2,5,-10]⟩]
theorem Q0g:WidePrice73.allOkay73 9 C70=true:=by decide +kernel
abbrev C71:_L:=[⟨[r3I,r0F,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1b,r0],[1,wcJ,wC,w0e,ws,w6Z,w0X,wS,wg,wh,wi,wj,wT]⟩,⟨[r3I,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,wcJ,wC,w0e,ws,w6Z,w0X,wT,0x378bcfddc86c00,wg,wh,wi,wj,w2h]⟩,⟨[r3I,r0F,r6,rc,r1,r2,r5,rb,rg,rh,rF,r2o,r0,r1l],[1,wcJ,wC,w0e,ws,w6Z,w0X,wS,w0e,wh,wi,wj,w2h,wg]⟩,⟨[r3I,r1e,ru,rk,rc,r1,r6,re,r0d,rb,ro,r0c,r6K,r3S,r0,r8b],[1,wcK,wcL,wcL,w2s,ws,5268829014374240,wcL,6538030254679552,6111894041346304,wg,wh,wi,wj,0x60f2bb5a6f500,0x6f88fb66e7e49]⟩,⟨[r3I,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,r0c,r1T,r1j,r0b,r0,rb6],[3,w9j,wG,w07,w9k,w1o,w0g,w9l,w08,wU,wE,wV,wW,wC,w1a,wcM]⟩,⟨[r3I,r1l,rk,r0n,r1,r2,r0J,r5,ri,rb,r0c,r1T,r2o,r0b,r0,rb6],[3,wU,w9j,wG,w07,w9k,w1o,w0g,w9l,w08,wE,wV,wW,wC,w1a,wcM]⟩,⟨[r3I,rj,r1l,r9,r1,r2,r2z,r5,r4,rr,r0n,r0c,r1T,r9P,r0,rsR],[1,w70,wg,wS,ws,760243684211392,wC,w0X,w0e,w3l,w0e,wh,wi,wj,wT,wcN]⟩,⟨[r3I,rd,r6a,r1l,rr,r1,ra,rir,rk,r5,r4,r9,r0c,r1T,r9P,r0,rpn],[1,5109932204479280,9100372309614992,wg,5340900742505072,ws,5109932204479280,0x2bce96410ff530,0x3fa2c10e904d0,w0X,w0e,wS,wh,wi,wj,wT,0x489dd3377f4cc]⟩,⟨[r3I,rr,rk,r1l,r2,r1,r7X,r5,r4,r9,rir,r0c,r1T,r9P,r0],[1,0x496fe3c5291c00,wC,wg,0x489dd3377f4cc0,ws,wC,w0X,w0e,wS,w0e,wh,wi,wj,wT]⟩,⟨[r3I,rr,rj,r1l,r1,r2,rN,r5,rb,r0n,r0c,r1T,r9P,r2z,rg,rsR],[1,w3l,w70,wg,ws,760243684211392,w2h,w0X,wT,w0e,wh,wi,wj,wC,0x43d8cf7682800,wcN]⟩,⟨[r3I,rN,rg,r1l,rr,r1,ra,rd,r2,r5,rb,rir,r0c,r1T,r9P,rj,rpn],[3,w1a,wcO,wU,w71,w07,wC,wC,w4J,w0g,w0H,w09,wE,wV,wW,w1o,0x5886837b23600]⟩,⟨[r3I,r2O,r9,rk,r1l,r2,r1,ra,rd,r5,r0w,r4,r0c,r1T,r9P,r0,rdw],[1,w2z,wS,w70,wg,7485274099152832,ws,6725030414941440,6725030414941440,w0X,-0x2fc8c251f8fa00,w0e,wh,wi,wj,wT,wcN]⟩,⟨[r3I,rk,r9,r1l,r2,r1,r0w,r5,r4,rsS,r0c,r1T,r9P,r0,r0J],[1,wC,wS,wg,0x327c3258b674c0,ws,w1P,w0X,w0e,w0e,wh,wi,wj,wT,wC]⟩,⟨[r3I,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,r0c,r1T,r9P,r0b,r0,ryF],[3,w9j,wG,w07,w9k,w1o,w0g,w9l,w08,wU,wE,wV,wW,wC,w1a,5415477394545024]⟩,⟨[r3I,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,r0c,r1T,r5g,r0b,rdw,r0],[3,w9j,wG,w07,w9k,w1o,w0g,w9l,w08,wU,wE,wV,wW,wC,wcM,w1a]⟩]
theorem Qv:WidePrice73.allOkay73 16 C71=true:=by decide +kernel
abbrev C72:_L:=[⟨[r3I,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,ro,r0c,r0m,r2n,r0,rZ],[1,0x1ab9d390eab4a40,9839742566852864,wS,0x9665481eb98200,ws,wS,0x1e8398c1a3c5540,w0X,w0e,wS,wg,wh,wi,wj,w2h,-8140459270065225]⟩,⟨[r3I,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,ro,r0c,r0m,r2n,r20,rZ],[9,0x7792b9aa61280,80502703751457408,0xde01a1861f69c0,0x27e43f5a322000,0x490571d732b580,wcP,87846963373174144,84946207759378880,w9m,0x4e123c811a3c80,w9n,w9o,w4K,w9p,w9q,-0x6d31a8ff9b3c91]⟩,⟨[r3I,r0t,rn,rk,rc,re,r1,r1H,rg,r4,ro,r0c,r0m,r2n,r2,r0,rZ],[1,wcK,w2S,8835232406235648,w5T,9877555647200768,ws,w9r,w2s,wS,wg,wh,wi,wj,0x2bbb85d8a670c0,wT,-5082986922373705]⟩,⟨[r3I,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[1,w1b,6662755699220960,w5U,8350789992109600,ws,5546817549695136,856362965352096,wS,6104874872381888,wg,wh,wi,wj,w1l,wT,w0D]⟩,⟨[r3I,r1x,r6,re,r1,ru,r8,r3,r4,r9,ro,r0c,r0m,r2n,rn,r0,rZ],[1,w1b,0x2f84e45f835a60,w1l,ws,0x7f09f9df0f1a0,w2s,7742803772610144,w0e,wS,wg,wh,wi,wj,w0Q,wT,w0D]⟩,⟨[r3I,r7K,r6,re,r1,rg,rn,r1a,rc,r4,ro,r0c,r0m,r2n,r3,r0,rZ],[5,0xf84edb0a24f0,0x7f67a1fe1ede80,0x26cc523995c580,w16,0x37f859bdf59780,0x2f2c110baf18c0,508724864711184,0x5c1e007ef320c0,w17,w0R,w0Y,w0S,w0T,0x3feb8eafe1bf40,w2i,w2T]⟩,⟨[r3I,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,ro,r0c,r0m,r2n,re,r0,rZ],[1,w1b,wcQ,w9s,wcR,w5U,ws,w2S,7035681876514560,wcS,wg,wh,wi,wj,w1l,wT,w0D]⟩,⟨[r3I,r1k,re,rg,r1,r3,r7,r6,rc,r4,ro,r0c,r0m,r2n,rn,r0,rZ],[1,w72,w1l,w2s,ws,5211616204825600,w1l,w2A,w5T,wS,wg,wh,wi,wj,w73,wT,w0D]⟩,⟨[r3I,r1y,re,rn,r6,r1,r3,r7,rg,r4,ro,r0c,r0m,r2n,rc,r0,rZ],[1,w74,w1l,w75,w76,ws,wcT,5360857274082112,w2s,wS,wg,wh,wi,wj,w5T,wT,w0D]⟩,⟨[r3I,r00,r8,r3,r6,r1,rc,r1v,r4,r7,ro,r0c,r0m,r2n,rK,r0,rZ],[5,wcU,0x456f2a9128cd80,0x924bd7007117f8,0xd8726d244c9780,w16,w17,wcV,w17,0x2afb642ac5e220,w0R,w0Y,w0S,w0T,wcW,w2i,w2T]⟩,⟨[r3I,r00,r1K,r3,r8,r1,rc,r6,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[5,wcU,wcV,0x404ddbabfeda98,0x46c2199186a520,w16,w77,w78,w17,w79,w0R,w0Y,w0S,w0T,wcW,w2i,w2T]⟩,⟨[r3I,r00,r1p,r3,r8,r1,rc,r6,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[5,497916586030932,283825844692908,0x3b432ae6bd943c,0x3297567c818bb0,w16,w77,w78,w17,w79,w0R,w0Y,w0S,w0T,6422722240140720,w2i,w2T]⟩,⟨[r3I,r1w,r8,r3,r6,r1,rc,r00,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[65,0x4088d6a9a9eb0,0x31edab9e5b7ca00,0x362344c5b78bfe0,0x69474de3ec62100,0x87989162de25e7,0x58d847891715900,wcX,0x341b7bf1f9c5100,0x4979972e3aa1000,8073250155506900,0x78169635af571c,0x8993ac2c5a9f1,0x796d77f59a7ba4,0x20678ff183571c0,0x70d3fe3a7f1b600,-0x23d761507eafa89]⟩,⟨[r3I,r1t,r8,r00,r3,r1,rc,r6,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[5,40546549241844,0x40ff0666f2e700,295183839821712,0x3edd16e159eb10,w16,w77,w78,w17,w79,w0R,w0Y,w0S,w0T,0x25391e780eb100,w2i,w2T]⟩,⟨[r3I,r1x,r7,r8,r3,r1,r6,rn,r4,r9,ro,r0c,r0m,r2n,re,r0,rZ],[1,w1b,0xfe13f3be1e340,w2s,9977696949864448,ws,w9t,w0Q,w0e,wS,wg,wh,wi,wj,w1l,wT,w0D]⟩,⟨[r3I,rn,r1a,r8,re,r1,rc,r6,r4,r9,ro,r0c,r0m,r2n,r3,r0,rZ],[1,w0Q,w1b,0x5d1d9223cdda0,w1l,ws,0x8b951f164c860,w2A,4765075118971296,0x41a3ec83348a0,wg,wh,wi,wj,0xad8186d18dc60,wT,w0D]⟩,⟨[r3I,r3u,r3,r00,r1,rc,r8,r6,r4,r7,ro,r0c,r0m,r2n,re,r0,rZ],[1,78174243072384,0xd8ed8695a5580,78174243072384,ws,wS,0x7459589d0d300,w2A,wS,746028850434880,wg,wh,wi,wj,w9s,wT,w0D]⟩,⟨[r3I,r1k,r6,re,r1,rc,rn,r3,r4,r9,ro,r0c,r0m,r2n,r8,r0,rZ],[1,w72,w2A,w1l,ws,0x8b951f164c860,w73,w9u,4765075118971296,0x41a3ec83348a0,wg,wh,wi,wj,0x5d1d9223cdda0,wT,w0D]⟩,⟨[r3I,r1y,r3,rn,r6,r1,rc,re,r4,r9,ro,r0c,r0m,r2n,r8,r0,rZ],[1,w74,w9u,w75,w76,ws,wcY,w1l,wcZ,wd0,wg,wh,wi,wj,wd1,wT,w0D]⟩,⟨[r3I,r00,r2N,rj,r6,r1,rr,r2,r4,r9,ro,r0c,r0m,r2n,rx,r0,rZ],[1,w1b,w5V,w5U,wd2,ws,0x49862fa57d3c00,4541213515086528,w0e,wS,wg,wh,wi,wj,w0e,wT,w0D]⟩,⟨[r3I,r00,r0j,rk,r6,r1,r2,re,ri,r4,ro,r0c,r0m,r2n,r0r,r0,rZ],[1,w1b,0x3afb0491db9600,9565863818231552,wd2,ws,0x400143dcb794c0,0xde2f3f7721b00,w0e,wS,wg,wh,wi,wj,w5V,wT,w0D]⟩,⟨[r3I,r2y,re,rc,r6,r1,r0S,r4,r9,ro,r0c,r0m,r2n,r7,r0,rZ],[1,w1b,w1l,wcR,w2S,ws,w5U,wcS,wcQ,wg,wh,wi,wj,w9s,wT,w0D]⟩,⟨[r3I,r02,rc,r9,r3,r1,r1v,r8,r4,r6,ro,r0c,r0m,r2n,rK,r0,rZ],[5,0x615b714b27d4,8791051867699480,9260539447450600,0x91b8ca4233b574,w16,674697060054828,0x665593ed5a6968,0x61083cfc29f0e8,0xe7a8b6d80ad0a0,w0R,w0Y,w0S,w0T,0x3664e8e97119f8,w2i,w2T]⟩,⟨[r3I,rn,r1x,r7,rk,r1,r3,r8,r4,r9,ro,r0c,r0m,r2n,r6,r0,rZ],[1,w0Q,w1b,0xfe13f3be1e340,w1l,ws,0x2f165bded94340,w2s,w0e,wS,wg,wh,wi,wj,w9t,wT,w0D]⟩,⟨[r3I,r1K,r8,r7B,r3,r1,rc,r6,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[5,wcV,0x46c2199186a520,wcU,w0H,w16,w77,w78,w17,w79,w0R,w0Y,w0S,w0T,wcW,w2i,w2T]⟩,⟨[r3I,r1a,rn,r8,r3,r1,rc,r6,r4,r7,ro,r0c,r0m,r2n,re,r0,rZ],[1,w1b,w0Q,483348540134656,w2h,ws,wS,w2A,wS,0x8347d90669140,wg,wh,wi,wj,w1l,wT,w0D]⟩,⟨[r3I,r02,r1p,r3,rr,r1,r6,r8,r4,r9,ro,r0c,r0m,r2n,re,r0,rZ],[11,w3m,0x47195bfd29800,0x72f937e5145b00,0x77b749518b1240,6459009116550573,0x19a15592bfa8c00,0x9ffad9d7f22200,79427001786660352,0x8d1737f988bb00,0x4da9714fee61c,5720309964239156,409585417758363,5784110398180620,0x6f5eb761e551c0,85991667379622400,-0x610c1b3099fb23]⟩,⟨[r3I,r1w,r8,r3,r6,r1,rc,r02,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[125,0x996889a61dcb0,0x6b767c169615d00,0x7b92089af212fe0,0xc82b5c845d79e00,73397830869892875,0xad25119c0ba7400,wcX,0x6434daa9f404d00,0x91e06de42f44e00,0x372857c00ac284,0xe6f05bf1161dac,4654379747254125,0xe983bf4e77da14,0x537e2694a16e180,0xd8fa23fa56e5e00,-0x44ecf6385616ba5]⟩,⟨[r3I,r1k,rr,r3,re,r1,r6,rn,r4,r9,ro,r0c,r0m,r2n,r8,r0,rZ],[1,w72,4911122814177472,0x3f8c4e0f67e00,w1l,ws,w2A,w73,w0e,wS,wg,wh,wi,wj,w5T,wT,w0D]⟩,⟨[r3I,r1t,r8,r3,r6,r1,rc,r02,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[65,674697060054828,0x3cacb8070418680,0x3e381bed349a570,0x6e51fea92da86c0,0x87989162de25e7,0x53cd96c3d5cf340,0x75746e7697cf0,0x341b7bf1f9c5100,0x3f6435a3b814480,8073250155506900,0x78169635af571c,0x8993ac2c5a9f1,0x796d77f59a7ba4,0x2ab277e58c9a9e0,0x70d3fe3a7f1b600,-0x23d761507eafa89]⟩,⟨[r3I,r1y,rc,r3,re,r1,r6,rn,r4,r9,ro,r0c,r0m,r2n,r8,r0,rZ],[1,w74,wcY,w9u,w1l,ws,w76,w75,wcZ,wd0,wg,wh,wi,wj,wd1,wT,w0D]⟩,⟨[r3I,rn,r4,r2,rx,r9,r1,rr,r1v,r8,r65,ro,r0c,r0m,r2n,r0,rZ],[1,w0Q,w0e,0x2bd1d1b8fa90c0,5632636522644480,wS,ws,0x6aad7b03807000,w1b,0x26e1de4e72b200,w9t,wg,wh,wi,wj,wT,w0D]⟩]
theorem Q0:WidePrice73.allOkay73 17 C72=true:=by decide +kernel
abbrev C73:_L:=[⟨[r3I,rx,r1K,r3,rn,r1,r65,r2,rr,r4,r9,ro,r0c,r0m,r2n,r0,rZ],[1,w70,w1b,w5V,w0Q,ws,w2A,6080183234566336,w3l,w0e,wS,wg,wh,wi,wj,wT,w0D]⟩,⟨[r3I,rx,r1p,r3,r65,r1,r01,r2,rr,r4,rg,ro,r0c,r0m,r2n,r0,rZ],[1,0x24accbf26a7e00,w1b,w5V,w9t,ws,w5V,w9v,0x4ee793149c3a00,wS,6850727226969088,wg,wh,wi,wj,wT,w0D]⟩,⟨[r3I,r1w,r3,r2,r65,r1,rn,rx,rr,r4,r9,ro,r0c,r0m,r2n,r0,rZ],[1,w72,5211616204825600,6080183234566336,w2A,ws,w73,w70,w3l,w0e,wS,wg,wh,wi,wj,wT,w0D]⟩,⟨[r3I,r1t,r3,r2,r65,r1,rn,rx,rr,r4,r9,ro,r0c,r0m,r2n,r0,rZ],[1,w74,wcT,7122506475531456,w76,ws,w75,0x337cbf1c7dce00,w3l,w0e,wS,wg,wh,wi,wj,wT,w0D]⟩,⟨[r3I,r02,r0t,rk,re,r1,r2,r0j,ri,r4,ro,r0c,r0m,r2n,r0r,r0,rZ],[75,9362522812210176,0x599211ff14e00,0xd3d8375541cec00,0x73e2799f4ab9a00,0x9c74f685c53f6d,0x1bc867d9bdcc4c40,0x1864ce1f05cdfe00,0x783f6ccbf19f600,0x3c1fb665f8cfb00,9315288640969500,0x8a90372a407834,0x9ebe156e412db,0x8c1bd92f14b60c,0xa11044022b92e00,0x822faf2fcdbd200,-0x279b1fc7d1d8763]⟩,⟨[r3I,r09,r6,r9,r8,r1,r1v,rc,r4,r3,ro,r0c,r0m,r2n,rK,r0,rZ],[5,0x81cf41b98a70,0xe2969e46cb6840,8190085740760480,0x6cac32a2e9abe0,w16,639015269831824,9861505574389600,0x5d3aaa8f3a62a0,0x8abfe87a7c85f0,w0R,w0Y,w0S,w0T,wd3,w2i,w2T]⟩,⟨[r3I,r09,r1K,r8,r3,r1,rc,r6,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[5,0x81cf41b98a70,639015269831824,0x55f8634544de40,0x46a47a618e1d10,w16,w77,w78,w17,w79,w0R,w0Y,w0S,w0T,wd3,w2i,w2T]⟩,⟨[r3I,r09,r1p,r3,rc,r1,r6,re,r4,r9,ro,r0c,r0m,r2n,r8,r0,rZ],[5,0xd54c13f77c80,547219701506688,0x4845ea7cc3d760,0xfd8b1c813b3e0,w16,0xc1f9dc2698da00,wd3,0x706af577dcf620,0x304921d7e4a120,w0R,w0Y,w0S,w0T,0x38df259a148a20,w2i,w2T]⟩,⟨[r3I,r1w,r6,r3,r8,r1,rc,r09,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[95,0x6cf8b027e3db0,0x98b9553424edf80,0x58daa6b054cf7e0,0x5d93881f23fad00,0xc62dc0cb937279,0x82feac92915e680,wcX,0x4c282b4df6e4f00,0x6dad028934f2f00,0x29eb75e3df37ac,0xaf83791362ba64,0xc912e7f20e4af,0xb1789ba2092adc,0x451bf27692c7cc0,0xa4e7111a6b00a00,-0x34622bc46a63317]⟩,⟨[r3I,r1k,re,r3,rr,r1,r6,rn,r4,r9,ro,r0c,r0m,r2n,r8,r0,rZ],[1,w72,w1l,0x3f8c4e0f67e00,4911122814177472,ws,w2A,w73,w0e,wS,wg,wh,wi,wj,w5T,wT,w0D]⟩,⟨[r3I,r1t,r6,r3,r8,r1,rc,r09,r4,rg,ro,r0c,r0m,r2n,rK,r0,rZ],[25,0xd9f1604fc7b6,0x2a6e4e41118f8c0,0x166e357bf2fc4b8,0x1add9f05a585740,0x3426fcd741bfcf,0x203b615f0377140,0x3aba373b4be78,90257956575750400,0x18619e7a0bb9080,0xb08118ccef3b4,0x2e3012636ad2bc,930875949450825,0x2eb3f30fb19204,81905269803796800,0x2b653a654494600,-0xdc8fe0b446af21]⟩,⟨[r3I,r1y,re,r8,rc,r1,r6,rn,r4,r9,ro,r0c,r0m,r2n,r3,r0,rZ],[1,w74,w1l,wd1,wcY,ws,w76,w75,wcZ,wd0,wg,wh,wi,wj,w9u,wT,w0D]⟩,⟨[r3I,r09,r0t,rk,re,r1,r2,r0j,ri,r4,ro,r0c,r0m,r2n,r0r,r0,rZ],[15,0x850ca8d9b1700,3064392745984,0x2a3217e9d5a9f00,0x1759a513e00af00,wd4,0x5afbe55c2c86b40,0x56602af0e0dd600,0x180caf5bfd1fe00,0xc0657adfe8ff00,wd5,wd6,w9w,wd7,0x245ed9473ca8e00,0x1a09896ff5f2a00,-0x84486433290847]⟩,⟨[r3I,r14,ru,r7,r12,r8,r1,r6,re,rb,ro,r0c,r0m,r2n,rc,r0t,rZ],[27,w9x,0x35f0f23a798c680,0x2cc84cf35698340,0x95f97e0a038a00,0x9e76d58ebdcc80,w9y,0x3a33c406975c180,0x3c5f7e0a6655140,w9z,w7a,w7b,w7c,w7d,0xea36b5834eb580,w9q,-95049002036282291]⟩,⟨[r3I,r1l,ru,rk,r12,r20,r1,r6,re,rc,rb,r1e,r0c,r0m,r2o,r0,rZ],[15,wd5,92690199173725984,0xfae8782f4126e0,0x8b5dd2c12a640,0x8b5dd2c12a640,wd4,0xf8d769cbd3b260,75527869755192160,0xd04da3a66f2680,72064319856155904,746231079612736,wd6,w9w,wd7,0xa09279055d8d00,-0x5cf344cb0b3347]⟩,⟨[r3I,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,ro,r0c,r6D,r3S,r20,r50],[9,0x7792b9aa61280,80502703751457408,0xde01a1861f69c0,0x27e43f5a322000,0x490571d732b580,wcP,87846963373174144,84946207759378880,w9m,0x4e123c811a3c80,w9n,w9o,w4K,w9p,w9q,-0x6d31a8ff9b3c91]⟩,⟨[r3I,r14,ru,r7,r12,r8,r1,r6,re,rb,ro,r0c,r6D,r3S,rc,r0t,r50],[27,w9x,0x35f0f23a798c680,0x2cc84cf35698340,0x95f97e0a038a00,0x9e76d58ebdcc80,w9y,0x3a33c406975c180,0x3c5f7e0a6655140,w9z,w7a,w7b,w7c,w7d,0xea36b5834eb580,w9q,-95049002036282291]⟩,⟨[r3I,r0t,rn,rk,rc,re,r1,r1H,rg,r4,ro,r0c,r6D,r3S,r2,r0,r50],[1,wcK,w2S,8835232406235648,w5T,9877555647200768,ws,w9r,w2s,wS,wg,wh,wi,wj,0x2bbb85d8a670c0,wT,-5082986922373705]⟩,⟨[r3I,r2x,r6,r3,re,r1,ru,rn,r4,r9,ro,r0c,r6D,r3S,r8,r0,r50],[1,w1b,0x2f84e45f835a60,707121896095584,w1l,ws,0x7f09f9df0f1a0,w0Q,w0e,wS,wg,wh,wi,wj,w2s,wT,w0D]⟩,⟨[r3I,r00,rc,rk,r6,r1,r2,re,rg,r4,ro,r0c,r6D,r3S,rn,r0,r50],[1,w1b,w0e,w5U,wd2,ws,6104698376534208,0xde2f3f7721b00,w0e,wS,wg,wh,wi,wj,w5V,wT,w0D]⟩,⟨[r3I,r2y,re,rc,r6,r1,r0S,r4,r9,ro,r0c,r6D,r3S,r7,r0,r50],[1,w1b,w1l,wcR,w2S,ws,w5U,wcS,wcQ,wg,wh,wi,wj,w9s,wT,w0D]⟩,⟨[r3I,r02,r0t,rk,r2,r1,rc,re,rg,r4,ro,r0c,r6D,r3S,rn,r0,r50],[75,9362522812210176,0x599211ff14e00,0x8fabdd693c14a00,0x10b5cf28d975d040,0x9c74f685c53f6d,0x442c59ec05ba200,0xa7f58c7f369ee00,72502281020198400,0x3c1fb665f8cfb00,9315288640969500,0x8a90372a407834,0x9ebe156e412db,0x8c1bd92f14b60c,0xa11044022b92e00,0x822faf2fcdbd200,-0x279b1fc7d1d8763]⟩,⟨[r3I,r09,r0t,rk,r2,r1,rc,re,rg,r4,ro,r0c,r6D,r3S,rn,r0,r50],[15,0x850ca8d9b1700,3064392745984,0x1c8f9f876e1e500,0x3364caac1de6740,wd4,0xda27862678ba00,0x21c3dc0d759f300,0x3384168d1f7600,0xc0657adfe8ff00,wd5,wd6,w9w,wd7,0x245ed9473ca8e00,0x1a09896ff5f2a00,-0x84486433290847]⟩,⟨[r3I,rk,r2,rd,r1l,r1,ra,r0S,r20,rr,r4,r9,r9j,r0c,r1T,r9P,r0,rdw],[3,0x8c0516a60cfc00,0x551addf96c1e40,9669090999007744,wU,w07,9669090999007744,0x68a50068207c00,w0g,0x947848c98f800,wG,w08,0xcdf4d080630600,wE,wV,wW,w0H,0x2d6699306c3880]⟩,⟨[r3I,r00,rk,rd,r1l,r1,ra,r0S,rj,r4,r9,r9j,r0c,r1T,r9P,rr,r0,rdw],[3,w3m,447723207769536,7792909165270528,wU,w07,7792909165270528,0x68a50068207c00,0x856e1a7f7e5340,wG,w08,72981001239930368,wE,wV,wW,0xae5eea02d3c640,w0H,0x2d6699306c3880]⟩,⟨[r3I,rj,rr,rd,r1l,r1,ra,r02,r0S,r4,r9,r9j,r0c,r1T,r9P,rk,r0,rdw],[3,0x74c428f0289940,0x877d0bb4611440,w2A,wU,w07,w2A,w3m,0x4cdf18793c4600,wG,w08,80798425547168768,wE,wV,wW,5138177792112576,w0H,0x371f10c408e500]⟩,⟨[r3I,rj,r2,rd,r1l,r1,ra,r09,r0S,r4,r9,r9j,r0c,r1T,r9P,rk,r0,rdw],[3,984105770843392,0x609b2d65ee6240,w2S,wU,w07,w2S,w3m,0x526d13a9038400,wG,w08,79234940685721088,wE,wV,wW,0x838644335b9400,w0H,0x38828f8ffab480]⟩,⟨[r3I,rj,r3n,rir,r1l,r2,r1,r8k,rb,r01,rr,r0c,r1T,r9P,r63,r0,rdw],[1,w2S,w0X,w2s,wg,0xf05d03a75d4c0,ws,0x58c9671c1fc000,4861106152188160,w0Q,0x5a0389742ab600,wh,wi,wj,596787781178368,0xa80c175798d00,w0Q]⟩,⟨[r3J,r2,r1c,rf,r2z,r1,rj,r5,rb,rh,r4N,rcR,rsT,ri,r0,r1l],[1,0x489dd3377f4cc0,w0e,w0E,wC,ws,w1o,w0X,wS,wg,wh,wi,wj,w0e,w2h,8871075687950463]⟩,⟨[r3J,rd,r2i,rf,r2,re,r1,ra,r1c,r5,ri,rb,rh,r4N,rcR,r96,r0,r1l],[3,wC,20128578093548,wG,w3n,w1o,w07,wC,w09,w0g,wG,w08,wU,wE,wV,wW,w1a,w7e]⟩,⟨[r3J,rd,rZ,re,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r4N,r7s,r96,r0,r1l],[3,wC,w7f,w1o,w3n,w07,wC,wG,w09,w0g,wG,w08,wU,wE,wV,wW,w1a,w7e]⟩,⟨[r3J,r5,rd,r1c,rf,r2,r1,ra,r1l,re,ri,rb,rh,rF,rdx,r96,r0,r50],[3,w0g,wC,w09,wG,w3n,w07,wC,w7e,w1o,wG,w08,wU,wE,wV,wW,w1a,20128578093548]⟩]
theorem Q6:WidePrice73.allOkay73 17 C73=true:=by decide +kernel
abbrev C74:_L:=[⟨[r3J,rq,r5F,r3,rr,r18,r8,r2,r5,ry,rh,rmG,rpo,r1n,r0k,r0,r7M],[3,w2U,wd8,wG,w2B,w4L,wd8,0x81a5014387040,w0g,w08,wU,wW,wE,wG,w07,w0H,wV]⟩,⟨[r3J,rq,r5F,r3,rN,rr,r18,r2,r5,rb,rg,rh,rmG,rpo,r8,r0k,r7M],[3,w2U,wd8,wG,w1a,w2B,w4L,w4J,w0g,w0H,wcO,wU,wW,wE,0x580634c8f4d200,w07,wV]⟩,⟨[r3J,rd,rq,r18,ra,r2,rf,r5,ri,r4,rh,rmG,rpo,r0Z,r0w,r0k,r0,r7M],[3,wC,w2U,w4L,wC,0xa20518c7593c40,wG,w0g,wG,w08,wU,wW,wE,w09,-0x99eac8b320cc00,w07,w0H,wV]⟩,⟨[r3J,r3,rcg,r0k,rU,rr,r18,ra,r5,r2,ry,rh,r4N,r2o,r8c,rd,r0,r6e],[3,w9A,w09,w07,0x99eac8b320cc00,w71,w4L,wC,w0g,w4J,w08,wU,wE,wV,wW,wC,w0H,w7f]⟩,⟨[r3J,r5,r0I,rd,ris,r18,ri,r0k,r2,ra,ry,rh,r4N,r2o,r8c,rit,r0,r6e],[3,w0g,wC,wC,w9A,w4L,w71,w07,w4J,wC,0x3c9c530b910b00,wU,wE,wV,wW,wG,w0H,w7f]⟩,⟨[r3J,riu,r0I,ri,r0k,r18,r2,r3,rd,ra,ry,rh,r4N,r2o,r8c,r5,r0,r6e],[3,w09,wC,w71,w07,w4L,w4J,w9A,wC,wC,0x3c9c530b910b00,wU,wE,wV,wW,w0g,w0H,w7f]⟩,⟨[r3J,r3,rcg,rN,rr,r18,ra,rb,rg,r5,r2,r0k,rh,r4N,r2o,r8c,rd,r6e],[3,w9A,w09,w1a,w71,w4L,wC,w0H,wcO,w0g,w4J,w07,wU,wE,wV,wW,wC,w7f]⟩]
theorem QN:WidePrice73.allOkay73 17 C74=true:=by decide +kernel
abbrev C75:_L:=[⟨[r3I,r4,rkF,r1l,rr,r1,ra,rd,r2,r5,r1H,r9,rir,r0c,r1T,r9P,rkG,r0,rpn],[5,0x8043a73ff0aa00,w1o,w0R,0x1855113b8966400,w16,wC,wC,0xba08191f35bfc0,w0Q,w1o,w17,0xeeebcb99dce200,w0Y,w0S,w0T,w1o,w2i,7786780379778560]⟩,⟨[r3J,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rh,r4N,rcR,rsT,r0,r1l],[5,0x74b2881e5db00,w09,w09,w0E,w22,w16,w0E,w1P,w09,w0Q,w17,w2t,w0R,w0Y,w0S,w0T,w2j,w2V]⟩,⟨[r3J,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r4N,rcR,r96,r0,r1l],[5,w0E,wd9,w09,w1P,w22,w16,w0E,w09,w09,w0Q,w17,w2t,w0R,w0Y,w0S,w0T,w2j,w2V]⟩,⟨[r3J,rd,rZ,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r4N,r7s,r96,r0,r1l],[5,w0E,w5W,w09,w1P,w22,w16,w0E,w09,w09,w0Q,w17,w2t,w0R,w0Y,w0S,w0T,w2j,w2V]⟩,⟨[r3J,r5,rd,r1O,rf,r3,r2,r1,ra,rp,r1l,ry,rg,rh,rF,rdx,r96,r0,r50],[5,w0Q,w0E,w09,w09,w1P,w22,w16,w0E,w09,w2V,w17,0x28bdc1292a6600,w0R,w0Y,w0S,w0T,w2i,wd9]⟩,⟨[r3J,rN,rd,r1O,rf,r3,r2,r1,ra,rb,r1l,rg,r5,rh,rF,rdx,r96,rp,r50],[5,w2j,w0E,w09,w09,w1P,w22,w16,w0E,w2i,w2V,89641879457792512,w0Q,w0R,w0Y,w0S,w0T,w09,wd9]⟩,⟨[r3J,r1q,r0q,rf,rj,r8z,r33,rp,r0k,r2,ri,rb,rh,r4N,rdx,r96,r0,r8b],[1,wda,w0X,wdb,wdc,wdd,wde,w0X,ws,wdf,wdg,wS,wg,wh,wi,wj,w2h,0x5e2f62b75af5c]⟩,⟨[r3J,r1q,r0q,rf,rp,rj,r8z,r33,rb,r0k,ri,r2,rh,r4N,r5g,r96,r0,riv],[1,wda,w0X,wdb,w0X,wdc,wdd,wde,wS,ws,wdg,wdf,wg,wh,wi,wj,w2h,0x57d5dcbd2f649]⟩,⟨[r3J,r1q,r0q,rf,rp,rj,r8z,r33,ri,r0k,r2,rb,rh,r4N,r7s,r96,r0,r66],[1,wda,w0X,wdb,w0X,wdc,wdd,wde,wdg,ws,wdf,wS,wg,wh,wi,wj,w2h,0x57d5dcbd2f649]⟩,⟨[r3J,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rh,riw,reM,r6L,rh8,r0,r1l],[3,wC,w2U,w1o,w3n,w2z,w07,wC,wG,w0g,wG,w08,wU,0x2c009f1f9aaeac,wV,wW,wE,w1a,w7e]⟩,⟨[r3J,rd,r97,re,r2,rq,r1,ra,r5,ri,rb,rh,rf,reM,r6L,riw,rT,r0,r1l],[3,wC,wE,w1o,w3n,w2U,w07,wC,w0g,wG,w08,wU,wG,wV,wW,w2z,w2z,w1a,wdh]⟩,⟨[r3J,rd,rq,re,r2,r1,ra,rf,r5,ri,rb,rh,reN,rix,r1l,r8c,rT,r0,rh9],[3,wC,w2U,w1o,w3n,w07,wC,wG,w0g,wG,w08,wU,wV,w2z,w7e,wW,w2z,w1a,wE]⟩,⟨[r3J,rd,re,r2,rq,r1,ra,rf,r5,ri,rb,rh,reN,rix,r1l,r8c,r97,rT,r0],[3,wC,w1o,w3n,w2U,w07,wC,wG,w0g,wG,w08,wU,wV,w2z,wdh,wW,wE,w2z,w1a]⟩,⟨[r3J,rd,rq,re,r2,rsU,r18,ra,rf,r5,ri,rb,rh,r0k,rT,r8c,rh8,r0,r7M],[3,wC,w2U,w1o,w3n,0x2c009f1f9aaeac,8708706008825022,wC,wG,w0g,wG,w08,wU,w07,w2z,wW,wE,w1a,wV]⟩,⟨[r3J,rd,re,r2,riy,r1,ra,rf,r5,ri,rb,rh,r1l,rq,r8c,r97,rT,r0,r7M],[3,wC,w1o,w3n,w2z,w07,wC,wG,w0g,wG,w08,wU,wdh,w2U,wW,wE,w2z,w1a,wV]⟩,⟨[r3J,r5W,rp,rg,rb,rf,rd,r1,ra,r7,r1l,rm,r5,rh,rF,rmH,r96,r0,r50],[1,8019374966609056,7182141769722400,0x32e53a9f8b5c60,wS,w0e,7143647013384768,ws,7143647013384768,0x391e2b3ab02120,8794086175275199,-7182141769722400,w0X,wg,wh,wi,wj,w2h,0x96bfb0b676ed7]⟩,⟨[r3J,rf,rm,rd,r3,r2,r1,ra,rp,r1l,r5,rb,rg,rh,r4N,r3S,rdy,r0,r5R],[5,w09,w7g,w0E,w1P,w22,w16,w0E,w09,w2V,w0Q,w17,w2t,w0R,w0Y,w0S,w0T,w2j,w5W]⟩,⟨[r3J,rf,rm,ra,rd,r3,r2,r1,rp,r5,r1l,rb,rg,rh,rF,r2n,r34,r0,r9y],[5,w09,w7g,w0E,w0E,w1P,w22,w16,w09,w0Q,w2V,w17,w2t,w0R,w0Y,w0S,w0T,w2j,w5W]⟩,⟨[r3J,rcS,rm,r5,rU,r1E,r1,ra,rr,rcT,r1l,rp,ry,rh,r4N,r2o,r8c,r0,r6e],[1,wdi,-0xfbb84e3bfff90,w0X,0x29f8d9fda91ce0,0xc9f0c962d9d30,ws,7105152257047136,0x29f8d9fda91ce0,0x26462e095dbf30,0xbacf92447a39f,875727953224288,wS,wg,wh,wi,wj,wT,856465320256591]⟩,⟨[r3J,rm,rcg,r28,r2,r18,rf,r0k,r5,ry,rh,r4N,r2o,r8c,rU,r0,r6e],[1,wC,w0E,wC,wdj,0x3df74843b2ef5a,w3l,ws,w0X,wS,wg,wh,wi,wj,wdk,wT,-919822744005193]⟩,⟨[r3J,rcS,rm,r5,rX,r1E,r1,ra,rr,rcT,rN,rg,rb,rh,r4N,r2o,r8c,r1l,r6e],[1,wdi,-0xfbb84e3bfff90,w0X,875727953224288,0xc9f0c962d9d30,ws,7105152257047136,wdi,0x26462e095dbf30,w2h,0x43d8cf7682800,wT,wg,wh,wi,wj,0xbacf92447a39f,856465320256591]⟩,⟨[r3J,r1C,rr,r3,r0q,rX,rE,r18,rf,r0k,rb,rp,rh,rF,r5g,rdy,rm,r7N],[27,w9x,0x583df5c22e83ac0,0x2018154f09f5ec0,0x7932ffedb4a80,0x467f0c823ef200,0x2c98937e15d7100,0x69b2190fc827a7e,0x3f4552825680840,w9y,w9z,0x9c247902347900,w7a,w7b,w7c,w7d,0x7f1a4e02e3b4800,-92206123122275763]⟩,⟨[r3J,rm,reO,rsV,re,rdz,r18,r0k,rmI,r4O,r4,r9,rh,rF,r5g,rdy,r0,r7N],[3,wdj,0x17110d252e13780,0xe1b68b5cf64980,0x8ca6d6ef2d7340,0x25013eda91a0640,97169896499351438,w07,w0g,wdj,wG,w08,wU,wE,wV,wW,w0H,-0x423b5b9afa913b]⟩,⟨[r3J,r13,reO,r2,rp,rj,r1l,r1,rmJ,rm,r4,rg,rh,rF,r5g,rdy,r0,r7N],[1,w1b,0xb097de34424200,w9v,w3l,0x96f0bcc1122000,0xa03d02451d107f,ws,0x865d1712108600,-0x5a0389742ab600,wS,73479728453237248,wg,wh,wi,wj,wT,6971692531530039]⟩,⟨[r3J,r13,r3,r2,r9Q,r18,r0k,rm,rf,r4,r9,rh,rF,r5g,rdy,r3G,r0,r7N],[1,w1b,wcT,0x7ab964cd96cac0,wdl,0x6a6721c1ecdf5a,ws,w9r,w3l,w0e,wS,wg,wh,wi,wj,w2S,wT,w0D]⟩,⟨[r3J,rgT,r1Q,r3,rr,rm,r9Q,r18,r0k,r4,r9,rh,rF,r5g,rdy,r2,r0,r7N],[1,w1b,5459939444082944,0x28324c86d1c800,w3l,7023424305530624,9553606247247616,0x439b8f53ce4d5a,ws,w0e,wS,wg,wh,wi,wj,w9v,wT,w0D]⟩,⟨[r3J,rgU,r0k,r1Q,rm,r9Q,r18,rr,r8S,r4,r9,rh,rF,r5g,rdy,r2,r0,r7N],[3,w3m,w07,0x6263a82bffa300,0x4adb4d34839500,0x65d2dce012cd00,0xcad2adfb6ae80e,92014668308521984,0x6de6968265400,wG,w08,wU,wE,wV,wW,0xa1dc398a921440,w0H,-7449922816358619]⟩,⟨[r3J,r29,r0k,r8S,rj,r2,r1,rmJ,rr,r4,r9,rh,rF,r5g,rdy,rm,r0,r7N],[1,w1b,509833480735617,w2s,w2s,0x383e3650e822c0,77349166223526,wdm,0x6e1cafb7939a00,w0e,wS,wg,wh,wi,wj,-0x8fd2fe3da6800,wT,0x825ec09a78f37]⟩,⟨[r3J,r0K,rE,r2,rm,r0L,r18,r0k,rf,r3,r4,r9,rh,rF,r5g,rdy,r0,r7N],[3,w0g,w3Y,w3Z,w40,w41,w42,w07,w2B,w43,wG,w08,wU,wE,wV,wW,w0H,-0x2b219be26872db]⟩,⟨[r3J,r0K,r0k,r3,r0L,rf,rm,r18,r2,rE,r4,r9,rh,rF,r5g,rdy,r0,r7N],[3,w0g,w07,w43,w41,w2B,w40,w42,w3Z,w3Y,wG,w08,wU,wE,wV,wW,w0H,-0x2b219be26872db]⟩,⟨[r3J,r13,rm,r0w,r9Q,r18,r2,r0k,rf,ri,r4,rh,rF,r5g,rdy,r28,r0,r7N],[1,w1b,w9r,-0x2fdf0e324d1a00,wdl,0x6a6721c1ecdf5a,0x90f1518cb3c2c0,ws,0x75c971630eec00,w0e,wS,wg,wh,wi,wj,w2S,wT,w0D]⟩,⟨[r3J,r1C,rp,rH,rf,r18,rE,r0k,rm,rb,r2,rh,r4N,r7c,r96,ri,r0q,r66],[243,0xc9c7994f83f380,0x3e8639171480300,0x81eb8406d8d8000,0x31952e458f7bdf00,0x3b742e18e0964e6e,0x150676d6b5823900,0x1faeb999cefb905,0x3f6013a132880800,0x1a5cdb27c29f4200,0x120d8bfc759a54c0,0x6b39f2442d7e3c,0x1c0f1fa6a2d0a94,9048114228662019,0x1c5f3d427e6f1ac,0x4beae0ee7b0ba00,0x442caff5b59e80,0xb843cd2f55f634b]⟩]
theorem Qe:WidePrice73.allOkay73 18 C75=true:=by decide +kernel
abbrev C76:_L:=[⟨[r3J,r13,rm,r2,r1Q,r3,r18,r0k,rf,r4,r9,rh,r4N,r7c,r96,rH,r0,r66],[3,w3m,0x28ea58e9d2a600,8095306794863168,6826212085001216,0x25881168c51600,w9B,w07,0xf2ceb964e6400,wG,w08,wU,wE,wV,wW,wdm,w0H,w9C]⟩,⟨[r3J,r29,r0k,rX,rE,r18,r2,r40,rr,r4,r9,rh,r4N,r7c,r96,rm,r0,r66],[9,0x4ffc877cceb00,wcP,0xf746d2a563d00,0xbc314c95cf5d00,0x194d250321b1e2a,7278482239219648,0x4908b7a37e9d00,0x409220ac3028d00,0xe6e02d0cb13200,0x73701686589900,w9n,w9o,w4K,w9p,0x1f321a3e916ac00,w9m,0x4f66fef9382a91]⟩,⟨[r3J,r0K,r2,r0k,rm,r0L,r18,r3,rE,r4,r9,rh,r4N,r7c,r96,rf,r0,r66],[3,w0g,w3Z,w07,w40,w41,w42,w43,w3Y,wG,w08,wU,wE,wV,wW,w2B,w0H,w5X]⟩,⟨[r3J,r0K,r3,r0k,r0L,rm,r18,r2,rE,r4,r9,rh,r4N,r7c,r96,rf,r0,r66],[3,w0g,w43,w07,w41,w40,w42,w3Z,w3Y,wG,w08,wU,wE,wV,wW,w2B,w0H,w5X]⟩,⟨[r3J,r1C,rp,rH,rf,r18,r0k,rm,rE,rb,r2,rh,r4N,r7s,r96,ri,r0q,r80],[243,0xc9c7994f83f380,0x3e8639171480300,0x81eb8406d8d8000,0x31952e458f7bdf00,0x3b742e18e0964e6e,0x1faeb999cefb905,0x3f6013a132880800,0x150676d6b5823900,0x1a5cdb27c29f4200,0x120d8bfc759a54c0,0x6b39f2442d7e3c,0x1c0f1fa6a2d0a94,9048114228662019,0x1c5f3d427e6f1ac,0x4beae0ee7b0ba00,0x442caff5b59e80,0xb843cd2f55f634b]⟩,⟨[r3J,r13,rm,rf,r1Q,r3,r18,r0k,r2,rH,r4,r9,rh,r4N,r7s,r96,r0,r80],[3,w3m,0x28ea58e9d2a600,0xf2ceb964e6400,6826212085001216,0x25881168c51600,w9B,w07,8095306794863168,wdm,wG,w08,wU,wE,wV,wW,w0H,w9C]⟩,⟨[r3J,r29,rf,r0k,r5u,r2,r18,rH,rj,ri,r4,rh,r4N,r7s,r96,rm,r0,r80],[3,w3m,0x56b3ff4dba3200,w07,8103560626843648,0x33c8e8804d0040,w9B,0x2717c358cdae00,5297544604701696,wG,w08,wU,wE,wV,wW,-4690454584343040,w0H,w9C]⟩,⟨[r3J,r0K,rE,r3,rm,r0L,r18,r2,r0k,r4,r9,rh,r4N,r7s,r96,rf,r0,r80],[3,w0g,w3Y,w43,w40,w41,w42,w3Z,w07,wG,w08,wU,wE,wV,wW,w2B,w0H,w5X]⟩,⟨[r3J,r0K,r2,r0k,r0L,r3,r18,rm,rE,r4,r9,rh,r4N,r7s,r96,rf,r0,r80],[3,w0g,w3Z,w07,w41,w43,w42,w40,w3Y,wG,w08,wU,wE,wV,wW,w2B,w0H,w5X]⟩,⟨[r3J,rp,rm,r3,r0f,r2,rmK,ra,rf,rd,r5,rb,rg,rh,r4N,r2n,r34,r0,r7O],[5,w09,w7g,w1P,-0xa6e3291738cc3,w22,w5W,w0E,w09,w0E,w0Q,w17,w2t,w0R,w0Y,w0S,w0T,w2j,-0x6da9e9d20c3f3e]⟩,⟨[r3J,rd,r2,rp,r0f,rm,r3,ra,r5,r7O,rf,rb,rg,rh,rF,r2n,r34,r0,rmL],[5,w0E,w22,w09,-0xa6e3291738cc3,w7g,w1P,w0E,w0Q,-0x6da9e9d20c3f3e,w09,w17,w2t,w0R,w0Y,w0S,w0T,w2j,w5W]⟩,⟨[r3J,r1C,r0f,r0q,rr,rE,rH,rf,rb,r3,r7O,rp,rh,r4N,r2n,r34,rm,ra8],[27,w9x,-0x385311116ff81d,0x7932ffedb4a80,0x3966604932f9cc0,0x2830a2b5f1e7f00,0x8cfe19047de400,0x3add61ba3291640,w9z,0x2018154f09f5ec0,0x69b2190fc827a7e,0x9c247902347900,w7a,w7b,w7c,w7d,0x764a6c729bd6400,92206123122275763]⟩,⟨[r3J,r13,rr,r3,r0f,rE,rm,r1Q,r7O,rX,r4,r9,rh,r4N,r2n,r34,r0,ra8],[3,w3m,w2B,0x424ab4e6a02040,w9D,w9v,0x5f3a193d1c5380,0x25d28f9c951c80,w9B,0x28ba086bbd0740,wG,w08,wU,wE,wV,wW,w0H,w9C]⟩,⟨[r3J,r29,r0f,r7O,rX,rm,r2,r40,rE,r4,r9,rh,r4N,r2n,r34,rr,r0,ra8],[9,0x4ffc877cceb00,-5284643822632287,0x194d250321b1e2a,0xf746d2a563d00,0x1f321a3e916ac00,7278482239219648,0x4908b7a37e9d00,0xbc314c95cf5d00,0xe6e02d0cb13200,0x73701686589900,w9n,w9o,w4K,w9p,0x409220ac3028d00,w9m,0x4f66fef9382a91]⟩,⟨[r3J,r0K,rE,r2,rm,rf,r0L,r0f,r7O,r3,r4,r9,rh,r4N,r2n,r34,r0,ra8],[3,w0g,w3Y,w3Z,w40,w2B,w41,w9D,w42,w43,wG,w08,wU,wE,wV,wW,w0H,w5X]⟩,⟨[r3J,r0K,r0f,r7O,r3,rm,r2,rf,r0L,rE,r4,r9,rh,r4N,r2n,r34,r0,ra8],[3,w0g,w9D,w42,w43,w40,w3Z,w2B,w41,w3Y,wG,w08,wU,wE,wV,wW,w0H,w5X]⟩,⟨[r3J,ra8,r0q,r2,r0f,rm,rf,r7O,rH,ri,r4,rh,r4N,r2n,r34,r28,r0,r0w],[3,4635650065752795,w0g,0x244c0217d29e40,w9D,0xe40d66ae31600,0x504a94a96e5800,0x519dc06829ea0e,wdl,wG,w08,wU,wE,wV,wW,0xaeba61b052400,w0H,-0xef14aad6a40a00]⟩,⟨[r3J,rp,r1Y,r3,rkH,r2,rm,ra,rf,rd,r5,rb,rg,rh,r4N,r2n,r34,r0,r7d],[5,w09,978637744931905,w1P,w5W,w22,w7g,w0E,w09,w0E,w0Q,w17,w2t,w0R,w0Y,w0S,w0T,w2j,-0x6a2fd8f6e5bafd]⟩,⟨[r3J,r5,r1Y,r2,rp,r3,rm,rH,ra,rf,r7d,ry,rd,rh,rF,r2n,r34,r0,riz],[3,w0g,ws,w4J,wdk,w0e,-0x334e42e6604400,0xa2f704a4a9980,0x23d691bd7abb80,wdk,-0x2f6a681d45adcb,w08,0x23d691bd7abb80,wU,wE,wV,wW,w0H,0x81d901b005ee5]⟩,⟨[r3J,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,rF,r2n,r34,rf,r7d],[1,w2h,0xb2035f07b40d,w6Z,w9E,0xfc3c421f3ede8,-0x9e35d513c3418,0xc698ca88b0e62,w9F,wT,w9F,9543369736635464,w0X,wg,wh,wi,wj,w9E,-387787183322313]⟩,⟨[r3J,rkI,r7d,r2,rE,rf,rm,r0q,r0k,rH,rp,rb,rh,r4N,r2n,r34,ri,r0],[27,0x9438e47f3ff9b3,0x2de8bc3a9793a7e,91950039314174016,73442940246970880,0x3d78b31018f6a00,0x28a1f77db586a00,8442818251817472,w9y,86514940721526272,0xa2a32019800e00,97478593101810432,w7a,w7b,w7c,w7d,0xccb726d9936c00,0x1938f329f07e700]⟩,⟨[r3J,rp,rm,r3,rH,reP,rf,ra,r2,rd,r5,rb,rg,rh,r4N,r2n,r34,r0,r0k],[1,w9E,-0x9e35d513c3418,0xfc3c421f3ede8,0xc698ca88b0e62,583514732308694,w9E,w9F,w6Z,w9F,w0X,wS,0x402f680847a48,wg,wh,wi,wj,w2h,3667914650449]⟩]
theorem Ql:WidePrice73.allOkay73 18 C76=true:=by decide +kernel
abbrev C77:_L:=[⟨[r3J,rq,r3,rd,r2,r10,r1,ra,rf,rp,r5,rb,rg,rh,rpp,reM,r6L,rmM,r0,r1l],[5,w9G,w1P,w0E,w22,w9H,w16,w0E,w09,w09,w0Q,w17,w2t,w0R,0xf88f0d3cdbef4,w0S,w0T,w0Y,w2j,w2V]⟩,⟨[r3J,rq,r3,rd,r2,r1,ra,rf,rp,r5,rb,rg,rh,reN,rpq,r1l,r8c,r10,r0,rh9],[5,w9G,w1P,w0E,w22,w16,w0E,w09,w09,w0Q,w17,w2t,w0R,w0S,w9H,w2V,w0T,w9H,w2j,w0Y]⟩,⟨[r3J,rq,r3,rd,r2,riy,r1,ra,rf,r0g,r5,rb,rg,rh,r1l,raG,r8c,rh8,r0,r7M],[5,w9G,w1P,w0E,w22,0xf88f0d3cdbef4,w16,w0E,w09,w09,w0Q,w17,w2t,w0R,w2V,w9H,w0T,w0Y,w2j,w0S]⟩,⟨[r3J,rq,rx,rd,r2,r10,r18,ra,rf,rp,r5,rb,r3M,rh,r0Z,r0k,rmG,rmM,r0,r7M],[3,5581201108120948,0x2c571be48f82a0,w9I,0xb830a6b9a0fd90,wE,0x8c4f7add43b6e,w9I,0x83bf3ac0d90ab0,6240338142806352,w0g,w08,0xa72ba82b92210,wU,0x759ece7ee5720,w07,wW,wE,w1a,wV]⟩]
theorem Q05:WidePrice73.allOkay73 19 C77=true:=by decide +kernel
abbrev C78:_L:=[⟨[r3J,r0k,rq,r3,r10,rd,ra,rX,rf,r0Z,rb,rh,rmN,r2,rmM,r5,riA,rp,r5Y,r0,r5H],[3,w07,6474842019593740,0x3e96acd63ec38,0x6bbac9b7a1b8d,w9J,w9J,360162983955508,0x490bf98c2c79c8,8946729415780004,w08,wU,wW,0x6cc2207a470224,wE,w0g,wV,w0e,w9K,w1a,0x2d97076cf8ddba]⟩,⟨[r3J,rd,rq,r2,rT,rf,ra,r0k,r5,r1n,rb,rh,ryG,r0Z,rpr,rh8,r5Y,ri,r1I,r0,r5H],[3,wC,w2U,0x69994c7633fddb,wE,wG,wC,w07,w0g,5780785603487643,w08,wU,wW,0x2aab38e733ff9b,wV,wE,w4K,0x23e23448ba16ca,w9K,w1a,5251632590778246]⟩]
theorem Q0l:WidePrice73.allOkay73 20 C78=true:=by decide +kernel
abbrev C79:_L:=[⟨[r3J,rq,r3,rd,r2,r10,rp,ra,rf,r0k,r5,rb,rg,rh,rmN,rkJ,rF,rmM,rb7,r6b,r0,r5H],[5,w9G,w1P,w0E,w22,0x41b66366e77b9,w09,w0E,w09,w16,w0Q,w17,w2t,w0R,w0T,w0S,0x5216a43da18d3,0x41b66366e77b9,w9w,5258282180164200,w2j,0x6da9e9d20c3f3e]⟩,⟨[r3J,r0k,rq,rT,r3,r1D,rd,ra,rg,rf,rb,rh,reQ,r2,r5,rkK,rh8,ryH,r0g,r5r,r0,r5H],[7,wdn,wdo,wdp,wdq,wdr,w5Y,w5Y,wds,wdt,wdu,wdv,wdw,wdx,wdy,wdr,wdz,wdA,wdB,7361595052229880,wdC,wdD]⟩,⟨[r3J,r0k,rq,rT,r3,r1D,rd,ra,r2g,rf,r0Z,rb,rh,rsW,r2,rkK,r5,rkJ,r0g,r5r,r0,r5H],[3,w07,6474842019593740,w9K,0x3e96acd63ec38,wE,w9J,w9J,360162983955508,0x490bf98c2c79c8,8946729415780004,w08,wU,wW,0x6cc2207a470224,wE,w0g,wV,w0e,w4K,w1a,0x2d97076cf8ddba]⟩,⟨[r3J,r0k,rq,r1n,rT,r1D,rd,ra,ri,rf,r0Z,rb,rh,rsW,r2,r5,rkJ,r7e,r0g,rkK,r0,r5H],[3,w07,5581201108120948,0x3e8ed92b5569f,w9K,wE,w9I,w9I,739831156995282,wG,9410069014474511,w08,wU,wW,0x6f242ff2c5ee2f,w0g,wV,w4K,6240338142806352,wE,w1a,0x28d3e2f15830d6]⟩,⟨[r3J,r0k,rq,rT,r3,r1D,rd,ra,rg,rf,rb,rh,r5,r2,rkK,rkJ,rmN,r5r,r0g,rh8,r0,r5H],[7,wdn,wdo,wdp,wdq,8113561957860374,w5Y,w5Y,wds,wdt,wdu,wdv,wdy,wdx,751966905630494,wdw,wdA,781935797538693,wdB,wdp,wdC,wdD]⟩,⟨[r3J,r0k,rq,rT,r3,r1D,rd,ra,rg,rf,rb,rh,rkJ,r2,r5,rkK,rh8,rmN,r0g,r7e,r0,r5H],[7,wdn,wdo,wdz,wdq,8895497755399067,w5Y,w5Y,wds,wdt,wdu,wdv,wdw,wdx,wdy,wdr,wdz,wdA,wdB,781935797538693,wdC,wdD]⟩]
theorem QR:WidePrice73.allOkay73 21 C79=true:=by decide +kernel
abbrev C80:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rbC,rsX],[1,1]⟩,⟨[ryI,rsX],[1,1]⟩,⟨[rbC,r2],[1,1]⟩]
theorem Qw:WidePrice73.allOkay73 1 C80=true:=by decide +kernel
abbrev C81:_L:=[⟨[r5X,rsE,rh6],[1,1,4]⟩,⟨[r5X,rsF,rh6],[1,1,4]⟩,⟨[rfu,rps,rpt],[1,1,1]⟩,⟨[r5X,rsG,rh6],[1,1,4]⟩]
theorem Q07:WidePrice73.allOkay73 2 C81=true:=by decide +kernel
abbrev C82:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[r0s,r7C],[1,-1]⟩,⟨[r0s,rbq],[1,1]⟩,⟨[r8T,r0s],[-1,1]⟩,⟨[r8T,r7C],[1,-1]⟩,⟨[r8T,rbq],[1,1]⟩,⟨[r0s,rbr],[1,1]⟩,⟨[r8U,rbr],[1,1]⟩,⟨[r0s,r8V],[1,1]⟩,⟨[r8U,r8V],[1,1]⟩,⟨[r7C,r8V],[1,1]⟩,⟨[r0s,r8W],[1,1]⟩,⟨[r8U,r8W],[1,1]⟩,⟨[r7C,r8W],[1,1]⟩]
theorem Qr:WidePrice73.allOkay73 3 C82=true:=by decide +kernel
abbrev C83:_L:=[⟨[reB,rkj,rdW,rkk,rfE,rkl],[4,8,-4,4,8,1]⟩]
theorem Q0w:WidePrice73.allOkay73 5 C83=true:=by decide +kernel
abbrev C84:_L:=[⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q0x:WidePrice73.allOkay73 6 C84=true:=by decide +kernel
abbrev C85:_L:=[⟨[r1o,rgV,rfF,rgW,r5q,rg,rgX,rgY],[22,17,62,1,-62,2,2,-4]⟩]
theorem Q0n:WidePrice73.allOkay73 7 C85=true:=by decide +kernel
abbrev C86:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rgZ],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rh0,r8G],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rh1,r3,r6o,r6w,r6x,r9u],[14,1,6,1,2,5,2,-1,2]⟩]
theorem Q06:WidePrice73.allOkay73 8 C86=true:=by decide +kernel
abbrev C87:_L:=[⟨[rmk,rhZ,rml,rmm,rc6,ra,r1r,rmn,rfG,ri0],[16,2,-6,6,6,14,2,1,12,6]⟩,⟨[r44,r9v,rg,rkn,rko,r1,r9M,rkp,ras,rkq],[-4,24,56,20,8,8,4,24,8,-1]⟩]
theorem Q0o:WidePrice73.allOkay73 9 C87=true:=by decide +kernel
abbrev C88:_L:=[⟨[r4q,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1b,r0],[1,w9L,w0v,w1D,w0A,w9M,w0h,w0B,w4M,wM,wN,wO,wP,w0i]⟩,⟨[r4q,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w9L,w0v,w1D,w0A,w9M,w0h,w0i,w5Z,wM,wN,wO,wP,w0B]⟩,⟨[r4q,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1S,r0],[1,w9L,w0v,w1D,w0A,w9M,w0h,w0B,w4M,wM,wN,wO,wP,w0i]⟩,⟨[r4q,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1S],[1,w9L,w0v,w1D,w0A,w9M,w0h,w0i,w5Z,w0B,wM,wN,wO,wP]⟩,⟨[r4q,ru,rc,r1,ri,re,r6,rb,r1e,r0h,r4G,r1U,r1S,rk,r0,rO],[3,w9N,w44,w0M,wif,wig,wih,wii,w0h,w01,w02,wZ,w03,w9N,wij,-0x1770e75a05800ec968337f4cbc7508c]⟩,⟨[r4q,r1e,ru,rc,r1,ri,re,r6,rb,r0h,r4G,r7Y,r2u,rk,r0,rbs],[3,w0h,w9N,w44,w0M,wif,wig,wih,wii,w01,w02,wZ,w03,w9N,wij,0x1770e75a05800ec968337f4cbc7508c]⟩,⟨[r4q,r0b,rk,r0n,r1,r2,r5,ri,rb,r0h,rR,r1T,r0a,r0J,r0,r8H],[3,w0v,wdE,w3o,w0M,wdF,w0U,wdG,w0a,w01,w02,wZ,w03,wdH,w0a,wik]⟩,⟨[r4q,rk,r0n,r1,r2,r5,ri,rb,r0b,r0h,r4G,r1T,r1S,r0J,r0,r8H],[3,wdE,w3o,w0M,wdF,w0U,wdG,w0a,w0v,w01,w02,wZ,w03,wdH,w0a,wik]⟩,⟨[r4q,r0b,rk,r0n,r1,r2,r5,ri,rb,r0h,r4G,r1T,r77,r0J,r0,rc8],[3,w0v,wdE,w3o,w0M,wdF,w0U,wdG,w0a,w01,w02,wZ,w03,wdH,w0a,0x1da1765e16de3fa30087e0a3940a200]⟩]
theorem QF:WidePrice73.allOkay73 16 C88=true:=by decide +kernel
abbrev C89:_L:=[⟨[r4q,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r4G,r1U,r0D,r20,rO],[9,wil,wim,win,wio,wip,wiq,wir,wis,w9O,wit,w9P,w9Q,w9R,w9S,wiu,wiv]⟩,⟨[r4q,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r4G,r1U,r0D,r2,r0,rO],[3,w0h,w3p,w3p,w44,w3p,w0M,w3p,wiw,wix,w01,w02,wZ,w03,wiy,w0N,wiz]⟩,⟨[r4q,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[1,w1Q,0x1e91b142c105324da6a15c0429e1900,w7h,0x25869809b19ecb19d47c9fb9d810700,w0A,0x17a0ac9b984fc16a8e57231c62b6b00,0x1dbb0521979484a5e6787f95be6b00,w0B,0x15a16f5d638cba6ca1e2e1d8e3b5a00,wM,wN,wO,wP,w23,w0i,w1E]⟩,⟨[r4q,r1x,r6,re,r1,ru,r8,r3,r4,r9,r0h,r4G,r1U,r0D,rn,r0,rO],[1,w1Q,wiA,w23,w0A,wiB,w7i,0x260d7389f9ba95c5f97a69c6db41500,w1p,w1c,wM,wN,wO,wP,w0V,w0i,w1E]⟩,⟨[r4q,r7K,r6,re,r1,r4,rn,r1a,rc,rg,r0h,r4G,r1U,r0D,r3,r0,rO],[15,0x2be428481f92e3d3332663f992f580,0x1abed94dc198004651bf24119bf0dc00,0x6dba64b44eef398fffdff9efef65c00,w4N,w60,0xa3b61fc9a1a7fa68ef9e04a719c2e00,0x8243ba03d720e52e4c56751ea38a80,0x1adc896d4fc73da422b317a61445d600,0x10af3ee502f8abbc84bc567faf7f0400,w4O,w4P,w45,w4Q,0x10fad95f447197c1acf1a1a156e7d200,w4R,w7j]⟩,⟨[r4q,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,r0h,r4G,r1U,r0D,re,r0,rO],[1,w1Q,wdI,w9T,wdJ,w7h,w0A,wdK,0x20a77a6e3e41b5b047e768b48a38000,wdL,wM,wN,wO,wP,w23,w0i,w1E]⟩,⟨[r4q,r1k,re,r6,rg,r1,r3,r7,rc,r4,r0h,r4G,r1U,r0D,rn,r0,rO],[3,w61,w3q,w9U,w44,w0M,wdM,w3q,w9V,w0a,w01,w02,wZ,w03,w9W,w0N,w2W]⟩,⟨[r4q,r1y,re,rn,r6,r7,r1,r3,rg,r4,r0h,r4G,r1U,r0D,rc,r0,rO],[3,w9X,w3q,w0V,w9Y,0x3df1c3ed6b76cc5ea646ef29e1f8200,w0M,0x5713f125fb59e480bfbe6c8c1b40000,w44,w0a,w01,w02,wZ,w03,w9V,w0N,w2W]⟩,⟨[r4q,r00,r8,r3,r6,r1,rc,r1v,r4,r7,r0h,r4G,r1U,r0D,rK,r0,rO],[5,wdN,wiC,0xf24540aed7be701abc4080db1785440,0x11f2f740572ebebae3e177e718ee0c00,w1w,w7k,wdO,w1d,0x64403c718342adaedde7fe430612700,w1x,w1F,w1y,w1z,wdP,w2C,w46]⟩,⟨[r4q,r1x,r6,r3,r8,r1,rn,r7,r4,r9,r0h,r4G,r1U,r0D,re,r0,rO],[1,w1Q,wdQ,wiD,w7i,w0A,w0V,wdR,w1p,w1c,wM,wN,wO,wP,w23,w0i,w1E]⟩,⟨[r4q,r00,r1K,r3,r8,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[5,wdN,wdO,0x613bdf6e5afa59d021a6f5d8a3ae340,wiE,w1w,wdS,wdT,w1d,wdU,w1x,w1F,w1y,w1z,wdP,w2C,w46]⟩,⟨[r4q,rn,r1a,r6,r1,rc,re,r3,r4,r9,r0h,r4G,r1U,r0D,r8,r0,rO],[1,w0V,w1Q,w9Z,w0A,0x13821b4370a6fcf42505f798e3ced00,w23,0x104877407ae41ca5c98acea3d471500,0x126305e332f53d13589c4a1c048ff00,0x3ede509e97d82330a9f37ed437f00,wM,wN,wO,wP,0x57c850903f25c7a6664cc7f325eb00,w0i,w1E]⟩,⟨[r4q,r00,r1p,r6,r1,rc,r8,r3,r4,rg,r0h,r4G,r1U,r0D,re,r0,rO],[1,w61,w61,w9Z,w0A,0x1722effa5b2011242d033c1eba46d00,0x91d59bfee6b70aa6e62110508d6b00,0x1218e19bf020a6bdcd8970e6bfad500,w0B,0x6c3eccc97c27819aea6a20e0480200,wM,wN,wO,wP,w9T,w0i,w1E]⟩,⟨[r4q,r1w,r8,r3,r6,r1,rc,r00,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[65,0x653d144c835843ae0c6c50efefca80,0x36a4d488f247e5cc3be38067c45d7000,0x51f7efa1e7c47ef4b4b4d41f0c83f900,0x7a9bc010bdb7257734dc9e35d5d12000,wdV,0x7c8c2967a2eb4bf6ee6363bea3870000,wdW,wdX,0x589866fc49f814904491715c8fd72800,wdY,wdZ,we0,we1,0x2112d9d0bb73070f93f229fb148a4200,we2,we3]⟩,⟨[r4q,r1k,r6,r3,re,r1,rc,rn,r4,r9,r0h,r4G,r1U,r0D,r8,r0,rO],[3,w61,w9U,wiF,w3q,w0M,0x3a8651ca51f4f6dc6f11e6caab6c700,w9W,0x372911a998dfb73a09d4de540dafd00,0xbc9af1dbc7886991fdda7c7ca7d00,w01,w02,wZ,w03,0x10758f1b0bd7156f332e657d971c100,w0N,w2W]⟩,⟨[r4q,r1t,r8,r00,r3,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[35,0x194f451320d610eb831b143bfbf2a0,0x1fdb74291e3b4c2227ee55db2e44b800,wiG,0x298d190d88852aa1db99fcc46fc4bc80,0x79ee3791218fee800a77778c233a49a0,0x3ece220e6e820fe72dfe7fd7a294ca00,0x46475ba88a72f2190c5f0b0e775f9600,0x27af1690a48c4ccd57621d77d9c08000,0x273000351a513b88451b5b27800c0c00,0x476b8763aad7254305ecd62fbb13cf4,0x118953553f6c1c75b7bc9153d25a1b1,0x10b12fa3288234f2d769e2a3744db,0x5249b9ebc2cb4732bfe661b7eade663,0xffbd188dc6993d004fa4a11a3f7b800,0x4f5e2d214918999aaec43aefb3810000,-0x1662343c649df2e3924c3b6b222f010c]⟩,⟨[r4q,r1y,r6,rn,r3,r1,rc,re,r4,r9,r0h,r4G,r1U,r0D,r8,r0,rO],[3,w9X,w9Y,w0V,wiF,w0M,0x2c02feeea810a61c4f1cd4b3518c700,w3q,0x45ac648542c407fa29c9f06b678fd00,0xf3fedcd85abd929b1f2ec93d687d00,w01,w02,wZ,w03,0x1ef8e1f6b5bb662f53237794f0fc100,w0N,w2W]⟩,⟨[r4q,r00,r2N,r6,rx,r1,rr,rj,r4,r9,r0h,r4G,r1U,r0D,r2,r0,rO],[1,w1Q,wa0,we4,w1D,w0A,0x6c0a8c0790c3f5dd96a9d08d93db000,w7h,w1p,w1c,wM,wN,wO,wP,0x194f451320d610eb831b143bfbf2a00,w0i,w1E]⟩,⟨[r4q,r00,r0j,rk,r6,r1,r2,re,r4,r9,r0h,r4G,r1U,r0D,r0r,r0,rO],[1,w1Q,0x530bebbb1c2a9c6f0b3f0c757dad800,0x3264714cdde8e6bec357a3c0f375800,we4,w0A,0x8559d11ab19a06c919c4e4c98fcda00,0x39a61abab2db0f1ed3522ccca065800,w1p,w1c,wM,wN,wO,wP,wa0,w0i,w1E]⟩,⟨[r4q,r2y,r9,rk,rc,r0S,r1,r6,r3,r4,r0h,r4G,r1U,r0D,r7,r0,rO],[1,w1Q,wdI,w23,wdJ,w7h,w0A,wdK,w23,wdL,wM,wN,wO,wP,w9T,w0i,w1E]⟩,⟨[r4q,r02,r4,r3,rc,r1,ru,r1v,r6,r8,r0h,r4G,r1U,r0D,rK,r0,rO],[5,0x3b760a432f29094bccf0ff2b7cd60,w1d,0xcceb7eaa853eea429654488bec4e060,w7k,w1w,0x3917f36ca12825ee50f83d089baa4c0,wiH,0xef61f23351222f33c524e947beb7e40,wiC,w1x,w1F,w1y,w1z,0x348a95f387a0026b09ee930044d2840,w2C,w46]⟩,⟨[r4q,rn,r1x,r8,r7,r1,r3,re,r4,r9,r0h,r4G,r1U,r0D,r6,r0,rO],[1,w0V,w1Q,w7i,wdR,w0A,wiD,w23,w1p,w1c,wM,wN,wO,wP,wdQ,w0i,w1E]⟩,⟨[r4q,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[5,wdO,wdT,wdN,w0N,w1w,wiE,wdS,w1d,wdU,w1x,w1F,w1y,w1z,wdP,w2C,w46]⟩,⟨[r4q,r1a,r6,r8,r3,r1,rn,rc,r4,r7,r0h,r4G,r1U,r0D,re,r0,rO],[1,w1Q,w9Z,we5,wiI,w0A,w0V,w1c,w0B,wiJ,wM,wN,wO,wP,w23,w0i,w1E]⟩,⟨[r4q,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,r0h,r4G,r1U,r0D,r0,rO],[11,w4S,0x5ce2124aa5b53800cc86da2f0c0000,0x54415f73aa3bf6d3195b12b8fc73800,0x62ee727cd7fd79649cb9f7cb4d53200,0x26522eb8958501d078516eb703c1dca0,0x1c45546b66b9e92921cc3c8fe1aa1800,0x112f0e3490296d7bffd966d08f3f4800,0x14ed8bd37de0db01a5eca518bcb95e00,0x1a0d86ca907b67e5265f8d2c5fc12400,0xd94ab95ca7b32800ae8f1a04e84a400,0x1672407e68e4880dc0089b1650bd154,0x582ee4dfdfd6807bd67265c2c2af29,0x53f0057d98802032dc2314950703,0x19dca825865d250152411765b03744b,0x18f1b6698c006aca36ed371822790000,-0x708ebd87764d74ed635373eed7c7cac]⟩,⟨[r4q,r1w,r8,r3,r6,r1,rc,r02,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[125,0xd957ab29d27ac9af0c14e1aabeca80,0x71eee1df243f005263c9d4beee7b9800,0xacacb57ecd9777a57c708530fe3bf900,0xea040043ce96a44ea3cf85db77ffd800,0x1b37758bd2eb8e6126e8618ab593de260,0xf148c0b76166abfb51356a35c01fc800,wdW,0x8dba75292719a494381544ac09af8000,0xadea45c55497966a078e1b18e4d61800,0xff12513f6224f2cacc04b3cf09d908c,0x3ea14e3074cb4112227ce274818af2f,0x3b9d60fd90ac73f5939ebbb57acc5,0x125e2bc932568476c1b12386c46d123d,0x4ff92f209b5bd0cf09e6917c40abf400,0x11b74ea524e334928702a8958135f0000,-0x4ff103b31e341a5153a28b10e7cc7174]⟩,⟨[r4q,r1k,re,rx,r8,r1,r6,rn,rr,r4,r9,r0h,r4G,r1U,r0D,r0,rO],[3,w61,w3q,wiK,wdM,w0M,w9U,w9W,wiL,w3r,w3s,w01,w02,wZ,w03,w0N,w2W]⟩,⟨[r4q,r1t,r8,r02,r3,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[65,wiH,0x420984b8dc4e32a145de15ae0f69cc00,wiG,0x56e77bfbfb6ea6fa3f77d54d68a0bc80,wdV,0x74a363d1a8a866ad556aed6be4cb2e00,0x828485a6b7fa0ac0cdd51488948cf200,wdX,0x48c6dbd0557249fd12a084b7125f8400,wdY,wdZ,we0,we1,0x28913ea9f5a3cefec273a33c0d0e1100,we2,we3]⟩,⟨[r4q,r1y,re,rn,r3,r1,r6,r8,rr,r4,r9,r0h,r4G,r1U,r0D,r0,rO],[3,w9X,w3q,w0V,wiM,w0M,w9Y,w9V,wiN,w3r,w3s,w01,w02,wZ,w03,w0N,w2W]⟩,⟨[r4q,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[15,wiO,0x250f3cb3fe494aa442c3a4ca0b4c4600,0x19e35c087452d1371c92989ea9146200,wiP,w4N,0x3ab15319d5da69878b958816a9af3300,wiQ,0x369d8f9dca87add33caa55a9bb9d8200,w60,w4O,w4P,w45,w4Q,0x2a47513b27ee21c3cc47ebc0d6ca3600,w4R,w7j]⟩,⟨[r4q,r02,r1K,r3,rk,r1,r0j,r2,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[5,0x23d7ff9229187b98dfb8ae9a3ed480,wiR,0x9f7ecdab95fef2bdd0ef856c98aa780,0x19ad87ee9907dff60d6834c0a21d0800,w1w,0x1ff2bbc07800a8c62fe6f26b2d606e00,0x23b7b998f5f3b96758513654fc4f4200,0xc589bfc8987452e958df2eed3043800,w1d,w1x,w1F,w1y,w1z,0xc1194d449c85e69d22aca91d3391b00,w2C,w46]⟩,⟨[r4q,r02,r1p,rk,r0j,r1,r2,re,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[15,wiO,wiQ,wiP,wiS,w4N,wiT,0x1f34e6021788e132a98e8706cc020300,we6,w60,w4O,w4P,w45,w4Q,wiU,w4R,w7j]⟩]
theorem Qf:WidePrice73.allOkay73 17 C89=true:=by decide +kernel
abbrev C90:_L:=[⟨[r4q,r1w,r0j,rk,re,r1,r2,r02,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[15,0xb1aa5ee3f3c63b3d00dcce19455c0,wiS,0x2e42bc4502071a9484caa13bea206e80,0x1ec5db86c910854da36dfd05fc36a980,w4N,0x6a4917d444ea746bfcb28efd55571300,0x6b87feb67b4972ca9f2a0bcebc7d80,we6,w60,w4O,w4P,w45,w4Q,wiU,w4R,w7j]⟩,⟨[r4q,r1t,r02,rk,r1,r2,re,r0r,ri,r4,r0h,r4G,r1U,r0D,r0j,r0,rO],[65,wiR,0x1e82d464894b70e2afc7c7798597600,0xcaebc090701e26956226735d900cda00,wdV,0x1d0546cc47d606a3f7c1fc250d0065a00,0x82e4268d554838e94c243a6aab6c8e00,0x9c0679d1223c13959feb35661a4fac00,0xa07febd2fbde835d98355620b736d800,wdX,wdY,wdZ,we0,we1,0x19d975ed8de27227c5638276e0eb83000,we2,we3]⟩,⟨[r4q,r09,r4,r3,rc,r1,r1v,r6,r8,ru,r0h,r4G,r1U,r0D,rK,r0,rO],[5,wiV,w1d,0xc8a95fee6033a49828a70645cf08080,w7k,w1w,wiW,0xee9bbe111bda5114c879c5f52dc2700,0x458fa915a27d2c7b5215f7118c73200,0x36c5570601508b915af6d310e8c9f00,w1x,w1F,w1y,w1z,we7,w2C,w46]⟩,⟨[r4q,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r0h,r4G,r1U,r0D,r6,r0,rO],[1,w0V,w1Q,w23,wdR,w0A,0x33495ea20fcecae6d12da64f62ffe00,w7i,w1p,w1c,wM,wN,wO,wP,wdQ,w0i,w1E]⟩,⟨[r4q,r09,r1K,r3,r8,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[5,wiV,wiW,0x651ae4196561b06b10fea6757879780,0x5b25817f503266a84fd4aa325862e00,w1w,wdS,wdT,w1d,wdU,w1x,w1F,w1y,w1z,we7,w2C,w46]⟩,⟨[r4q,r1a,r3,r8,rn,r1,rc,r6,r4,r7,r0h,r4G,r1U,r0D,re,r0,rO],[1,w1Q,wiI,we5,w0V,w0A,w1c,w9Z,w0B,wiJ,wM,wN,wO,wP,w23,w0i,w1E]⟩,⟨[r4q,r09,r1p,rr,re,r1,r6,r8,r4,r9,r0h,r4G,r1U,r0D,r3,r0,rO],[5,0x116a636dff11fa80265948e8d24000,0x28a2e800a87f4880597aff74954000,0x7a84725815104dc8d272518424b4200,we7,w1w,0xd7804cfff63533dcae80163d9ad6800,0x7cf9217e46febf28b915d4786ee3800,wiX,w7k,w1x,w1F,w1y,w1z,0x2bbd81bb4fff6b90ba6b1dd705e8800,w2C,w46]⟩,⟨[r4q,r1w,r6,r3,r8,r1,rc,r09,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[95,0x9f4a5fbb2ae986ae8c40994d574a80,0xb24fe02a4626e4e2ec561208a6e87c00,0x7f5252905aadfb4d1892aca8055ff900,0x5fcaba4c8fe19b623bd77e21be239800,0x14af44dae7fab3e36f7d68da0f1e75a20,0xb6ea750f8228fbf91fcc66fa31d36400,wdW,0x6bb6aaf650ea8751ed2ee2454f0a8000,0x83415660cf47d57d260fc63aba56a000,0xc1dab8a0cfb5ae4834a769ef44eca04,0x2f994fe76300df88a9921cbef1d0005,0x2d4ea5df6df3b449ff8d1e04cdf77,0xdf5a665b59de9cae52039b857d8039f,0x4126abcb0ede0a2d7fecfc6676246a00,0xd76d55eca1d50ea3da5dc48a9e150000,-0x3cc1693635acb7d76885c5d9a5ed4bfc]⟩,⟨[r4q,r1k,r8,rr,re,r1,r6,rn,r4,r9,r0h,r4G,r1U,r0D,rx,r0,rO],[3,w61,wdM,wiL,w3q,w0M,w9U,w9W,w3r,w3s,w01,w02,wZ,w03,wiK,w0N,w2W]⟩,⟨[r4q,r1t,r3,r09,r8,r1,rc,r6,r4,rg,r0h,r4G,r1U,r0D,rK,r0,rO],[25,0x13e94bf7655d30d5d1881329aae950,0x201d254260fcf46706c4748476195e40,0x3352e990857804fcacc483df029040,0x1c7bb877c90fc01498f2752fbb9ee600,wa1,0x2cdc617805ca9da520da5b50e1d7fe00,0x3232f853d09b3f36768d07e5c2fb2200,wa2,0x1bfdb7015bf0e16155eef7f7a49ae400,wa3,wa4,wa5,wa6,0x11251fbc2c5560fe7ffaff0d7d67e600,wa7,wa8]⟩,⟨[r4q,r1y,rr,rn,re,r1,r6,r8,r4,r9,r0h,r4G,r1U,r0D,r3,r0,rO],[3,w9X,wiN,w0V,w3q,w0M,w9Y,w9V,w3r,w3s,w01,w02,wZ,w03,wiM,w0N,w2W]⟩,⟨[r4q,r09,r2,r3,rc,r1,r4,r1v,r0j,rg,r0h,r4G,r1U,r0D,r0r,r0,rO],[25,wiY,0x370233f45578095f26a51cb1243a5200,0xc483e5a850cc582fe9cd7a8c4d26200,0x604328b3f79d0f65c36d68697d22ec00,wa1,wa2,we8,0x54b1bb543fbefbfdeb9d9713b8290400,0x82cb45793f95c4e29b151228db30c000,wa3,wa4,wa5,wa6,0x482753b081cd6a5da6a01bbea1a23800,wa7,wa8]⟩,⟨[r4q,r09,r1K,rk,r0j,r1,r2,r3,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[15,0x8f5ffe48a461ee637ee2ba68fb5200,we8,0x4d0897cbcb179fe228389e41e6571800,0x683ed327a9a3b74a6424202daedb1800,w4N,wiT,0x1a67ae9ae61c6971a953dff74c7d3600,we6,w60,w4O,w4P,w45,w4Q,0x28680e6ffe29f9b960b8042b8d083800,w4R,w7j]⟩,⟨[r4q,r09,r1p,rk,r0j,r1,r2,re,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[25,wiY,we8,0x53faea59729049e2c4d090c0b8508a00,wiZ,wa1,wj0,0x2c68bd4f8a9715eb7e38770272409e00,wj1,wa2,wa3,wa4,wa5,wa6,wj2,wa7,wa8]⟩,⟨[r4q,r1w,re,rk,r0j,r1,r2,r09,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[45,wj3,0x506adab8d38c6edf2801a518bdc76e00,0x96aeecaa8dba70c750a835acf53dda00,0x13654dba6ba7cc0cad46056235bf1b000,0x9cc4909606947bc93207508f9b01cc60,0x14041b778845a5217eed4e3ca06798600,0x1ae1ffad9ed25cb2a7ca82f3af1f600,0x6f1d7be0d5c16ea341fd8a656b25f800,0x3305af4c4146abe37059939a17f78000,0x5bd364eddba6e6c3e30beecfa7629cc,0x168bfd6d9aaf924e3560289057986bf,0x157618ad34151f815e1a6c89033f5,0x69cc8153b14e801cad95eb5a2df95ed,0x78045c67d946baa1f622074fcec8dc00,0x660b5e98828d57c6e0b327342fef0000,-0x1cc767bb5ccb13b6e0ab27d2e2ceb834]⟩,⟨[r4q,r1t,rk,r09,r0j,r1,r2,re,ri,r4,r0h,r4G,r1U,r0D,r0r,r0,rO],[25,0x3d8fc806a4a3b53c01343d5e765c0,0x5447de137ade16854fd2120d6e647d00,0xf416a3244a5b87157e3e3bcc2cbb00,wiZ,wa1,wj0,0x2c1bc99582494948f336f5b5bc2cab00,wj1,wa2,wa3,wa4,wa5,wa6,wj2,wa7,wa8]⟩,⟨[r4q,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r4G,r7p,r2u,r20,r3V],[9,wil,wim,win,wio,wip,wiq,wir,wis,w9O,wit,w9P,w9Q,w9R,w9S,wiu,wiv]⟩,⟨[r4q,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r4G,r7p,r2u,r2,r0,r3V],[3,w0h,w3p,w3p,w44,w3p,w0M,w3p,wiw,wix,w01,w02,wZ,w03,wiy,w0N,wiz]⟩,⟨[r4q,r2x,r6,r3,re,r1,ru,r8,r4,r9,r0h,r4G,r7p,r2u,rn,r0,r3V],[1,w1Q,wiA,0x565f91bbb78e015b19301125109500,w23,w0A,wiB,w7i,w1p,w1c,wM,wN,wO,wP,w0V,w0i,w1E]⟩,⟨[r4q,r00,rc,rk,r6,r1,r2,r4,rg,r3,r0h,r4G,r7p,r2u,rn,r0,r3V],[1,w1Q,w1D,0x1d06a5b753c8a1803fea242eb3c0000,we4,w0A,0x2090ee80f5c8394b93159d47a8e2a00,w0B,w1D,w0B,wM,wN,wO,wP,wa0,w0i,w1E]⟩,⟨[r4q,r2y,r9,rk,rc,r0S,r1,r6,r3,r4,r0h,r4G,r7p,r2u,r7,r0,r3V],[1,w1Q,wdI,w23,wdJ,w7h,w0A,wdK,w23,wdL,wM,wN,wO,wP,w9T,w0i,w1E]⟩,⟨[r4q,r02,r1e,rk,rc,r4,r1,rn,ri,r3,r0h,r4G,r7p,r2u,r2,r0,r3V],[75,0x25c47dd25e3d9942bfc250853287600,0xb1aa5ee3f3c63b3d00dcce19455c00,0x178d6fa884808d4a3ed10bda050732800,0x60579847abfd9845076a9709f1d48000,0x65b1726476505eb37354a953311d2000,0x105479ba4b5a223a4a8b6db9a025854a0,0xbcd6751bd733fe4dbecb9299fca4e000,0xd5efaf665f27f790866793a8d69800,0xc7cdecbe2e48163b0a31e42ff3989600,0x990afd8c6e162b467a6938af6c4f054,0x2593fbb6ac79f3d7ae4aee45e7535e9,0x23c4d3cb56cddf2cf22c0a39b0143,0xb054d78b7cd82ada76a48840f74a48b,0x112c0344df70b56afa59ce8a687d29e00,0xaa12f2fe2eeb924b767fec01a5390000,-0x2c7eae5dd18f97089ac39d03a65311ac]⟩,⟨[r4q,r09,r1e,rk,rc,r4,r1,rn,rg,r3,r0h,r4G,r7p,r2u,r2,r0,r3V],[15,0x9711f74978f6650aff094214ca1d80,wj3,0x46d06bea70b37f5d278c56f9bebdd400,0x15a0ffeb7b7cf80860ab100a5052f600,0x127343c992f364e08d7a6aa39418a800,w4N,0x294ee99e17135fa101bc8811af441100,0x57f7c89467635654ca8aa900c363000,0x265b8fc9a7b68fa7cac159c747517d80,w4O,w4P,w45,w4Q,0x36182c52d798f6c7a26f2221a16e2d00,w4R,-0x94ad9846bf5e49a6a8ce14eeadb9fbc]⟩,⟨[r41,r1c,rf,r0b,r1,r2,r3,r5,rb,rR,r11,rha,rfN,r0d,r0,r0V],[1,w1D,w1R,w0v,w0A,0x7b716ccd1237366bd12950f14bf9200,w7l,w0h,w0B,wM,wN,wO,wP,0x122d46719f497f55eb9c39ac8b19000,w0B,wj4]⟩,⟨[r41,rd,r2i,r3,r78,r1,ra,r2,rf,r5,rb,rR,r11,rha,r3o,r0d,r0,r05],[3,w0v,0x1b8770b27c0b98ffdc3c2298e17c43,wa9,w3t,w1G,w0v,waa,w3u,w0U,w0a,w01,w02,wZ,w03,w3o,w0a,w1G]⟩,⟨[r41,rd,rO,r3,r78,r1,ra,r2,rf,r5,rb,rR,r11,rdA,r3o,r0d,r0,r05],[3,w0v,w7m,wa9,w3t,w1G,w0v,waa,w3u,w0U,w0a,w01,w02,wZ,w03,w3o,w0a,w1G]⟩,⟨[r41,r5,rd,rf,r78,r1,ra,r3,r05,r2,rb,rh,r11,riB,r3o,r0d,r0,rbD],[1,w0h,0x285a6c9c064ca1d9b372e677c121f8,0x61d2ec3cfbcab5187b4c1a7a48fd608,0x2d7888082e63e76c421e88ea084f27e,w0P,0x5f694e00fe63d3d96beb2ba9841a7e,0x5da742cd337fa98f2b8dbdcd12871fc,w0P,0x8b190c74f11beba4218e5c365b00008,w0B,wM,wN,wO,wP,w1D,w0B,0x370ee164f81731ffb8784531c2f886]⟩,⟨[r41,rf,rq,rpu,rkL,r1,ra,r5,rb,rdu,r05,ri,rb4,r2k,rd,r7,r0,ra9],[1,we9,-0x70e980731d24da603331b4d5ed82190,wea,wN,w0P,w4T,w0h,w0B,wab,w0P,w1D,wM,wP,w4T,0x2c7990e045e00d59e1c2c50b1f836e80,w0B,wO]⟩,⟨[r41,r2z,rq,r3,r1,r2,rf,r5,r8,ry,rsY,r05,r8I,rmO,r1n,r0,ra9],[1,w0v,wac,w7l,w0P,0x7d0e3ece8d18a692fee6e56bd3a7e00,w1R,w0h,wj5,w0B,wN,w0P,wP,wM,w1p,w0i,wO]⟩,⟨[r41,r2z,rq,r3,rN,r1n,r1,r2,rf,r5,rb,rsY,r05,r8I,rmO,r8,ra9],[1,w0v,wac,w7l,w0B,wj5,w0P,0xa1568df3b5d370734ecb92a63457e00,w1R,w0h,w0i,wN,w0P,wP,wM,w1p,wO]⟩,⟨[r41,rf,rdZ,r2,r3,r05,r1,ra,r6i,r5,ry,rU,rR,r11,r2u,r2d,rd,r0],[3,w3u,w3t,waa,wa9,w1G,w1G,w0v,w7m,w0U,w0a,0xe35ec6e7d5a95c2cf1cd8a3d7238800,w01,w02,wZ,w03,w0v,w0N]⟩,⟨[r41,r05,ri,r0I,ri3,r5,r1,ra,r6i,rd,r2,ry,rR,r11,r2u,r2d,rmr,r0],[3,w1G,w3u,wj6,wj7,w0U,w1G,w0v,w7m,w0v,wj8,wj9,w01,w02,wZ,w03,w47,w0N]⟩]
theorem Qg:WidePrice73.allOkay73 17 C90=true:=by decide +kernel
abbrev C91:_L:=[⟨[r41,r3,rms,r05,r0I,r2,r1,ra,r6i,ri,rd,ry,rR,r11,r2u,r2d,r5,r0],[3,wj7,w3t,w1G,wj6,wj8,w1G,w0v,w7m,w3u,w0v,wj9,w01,w02,wZ,w03,w0U,w0N]⟩,⟨[r41,rN,rdZ,r2,r3,rb,r1,ra,r6i,r5,rU,rf,rR,r11,r2u,r2d,rd,r05],[3,w0a,w3t,waa,wa9,w0N,w1G,w0v,w7m,w0U,wja,w3u,w01,w02,wZ,w03,w0v,w1G]⟩,⟨[r41,r9w,rU,r5,rf,r1,ra,r6Z,rd,r05,ry,rR,rF,r1S,r2k,r7,r0,r4c],[1,wea,w5Z,w0h,we9,w0P,w4T,wab,w4T,w0P,w0B,wM,wN,wO,wP,wjb,w0i,wjc]⟩,⟨[r41,rf,r6Z,ry,r5,r3,r1,r05,r2,rU,rR,rF,r1S,r2k,r8o,r0,r4c],[1,w1R,w1D,w0B,w0h,web,w0P,w0P,wec,w5Z,wM,wN,wO,wP,w0v,w0i,wjd]⟩,⟨[r41,r9w,rU,r5,rf,r1,ra,r6Z,rd,rN,rb,rR,rF,r1S,r2k,r7,r05,r4c],[1,wea,w4M,w0h,we9,w0P,w4T,wab,w4T,w0B,w0i,wM,wN,wO,wP,wjb,w0P,wjc]⟩,⟨[r41,rf,rb,r6Z,rU,r5,r3,r1,rN,r2,r05,rR,rF,r1S,r2k,r8o,r4c],[1,w1R,w0i,w1D,w4M,w0h,web,w0P,w0B,wec,w0P,wM,wN,wO,wP,w0v,wjd]⟩]
theorem QS:WidePrice73.allOkay73 17 C91=true:=by decide +kernel
abbrev C92:_L:=[⟨[r41,r2i,r1O,rf,rd,rX,r1,ra,r3,r2,r5,rp,rb,rR,r11,rha,rfN,r0,r0V],[5,0xe6bce666f71ca6125bf03f6fec9a00,w3t,w7n,w24,w7o,w1w,w24,w7p,w7q,w0V,w7r,w1d,w1x,w1F,w1y,w1z,w1d,w62]⟩,⟨[r41,r1q,r0q,rf,r78,r1,r3,r05,r2,rp,rb,rR,r11,riB,r3o,r0d,r0,rbs],[1,wed,w0h,wee,wef,w0P,weg,w0P,weh,w0h,w0B,wM,wN,wO,wP,wei,w0B,0x5e25b025d20c85ed1c3902ec480d3f]⟩,⟨[r41,r1q,r0q,rf,r3,r78,r1,rb,r05,rp,r2,rR,r11,r3N,r3o,r0d,r0,rh2],[1,wed,w0h,wee,weg,wef,w0P,w0B,w0P,w0h,weh,wM,wN,wO,wP,wei,w0B,wje]⟩,⟨[r41,r1q,r0q,rf,r3,r78,r1,rp,r05,r2,rb,rR,r11,rdA,r3o,r0d,r0,r5G],[1,wed,w0h,wee,weg,wef,w0P,w0h,w0P,weh,w0B,wM,wN,wO,wP,wei,w0B,wje]⟩,⟨[r41,rd,rq,r3,rT,r1,ra,r2,rf,r5,rb,rh3,r25,rkM,r2d,rcK,r0d,r0,r0V],[3,w0v,wad,wjf,wjg,w0M,w0v,wjh,w3u,w0U,w0a,0x3fce1a3ac518410bb83508256d43a8c,w02,wZ,w03,w01,w3o,w0a,wji]⟩,⟨[r41,rd,rq,r3,rT,r1,ra,r2,rf,r5,rb,rkN,rkr,r0V,r2k,rmP,r0d,r0,rb4],[3,w0v,wad,wjf,wjg,w0M,w0v,wjh,w3u,w0U,w0a,wZ,0x446c76768528be24a1a6e229a5c89af,wji,w03,w02,w3o,w0a,w01]⟩,⟨[r41,rq,rf,rd,rkL,r1,ra,rcd,rpu,r5,r4,r9,r05,rT,rb4,r2k,r7,r0,ra9],[1,-0x1ffd289e7ccc015d3edb69e00df8bd0,wjj,wjk,wN,w0P,wjk,wjl,0x66ea814f065d61a41b1fc1d0697f140,w0h,w1p,w1c,w0P,wjl,wM,wP,0xba8d0be07d6e155db6c6b8bf4af1400,w0i,wO]⟩,⟨[r41,r0d,rq,re,rcd,rkL,r1,ra,r7,rd,r5,r05,rT,rb4,r2k,rb,rsZ,r0,ra9],[3,w3o,wad,wjm,wae,w02,w1G,w0v,wjn,w0v,w0U,w1G,wae,w01,w03,w0a,w47,w0a,wZ]⟩,⟨[r41,rq,re,rsZ,rkL,r1,ra,r7,r5,rcd,r0d,r05,rT,rb4,r2k,rd,rb,r0,ra9],[3,wad,wjm,w47,w02,w1G,w0v,wjn,w0U,wae,w3o,w1G,wae,w01,w03,w0v,w0a,w0a,wZ]⟩,⟨[r41,rt0,rq,r3,r4,rks,r1,r2,rf,r5,r9,r0V,rT,rmP,r2k,rcK,r0,ra9],[1,w0v,wac,w7l,w1p,0x1136526a34701c5b3302d981acabd69,w0A,0x90c61983916b614490eced7430eda00,w1R,w0h,w1c,wj4,w1c,wN,wP,wM,w0i,wO]⟩,⟨[r41,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0V,rm,r5,rh,r11,rt1,r3o,r0,r3V],[3,wjo,0x39ada761c182b4e53a10d2c44cf06b00,w0a,w1D,w47,w48,w0M,w48,w4T,wjp,wjq,w0U,w01,w02,wZ,w03,w0a,wej]⟩,⟨[r41,rd,rm,rfK,rf,rp,r1,ra,r5,r0V,rX,ry,r7,rR,r11,r2u,r2d,r0,r6i],[3,waf,wjr,wjs,wjt,w5Z,w0M,waf,w0U,wju,0xb779644c66557d72bed5769bb556de0,w0a,0x1153604ae46e05bd136f41ccabeab260,w01,w02,wZ,w03,w0N,wjv]⟩,⟨[r41,rN,rm,rfK,rf,rb,r1,ra,r5,r0V,rX,r7,rd,rR,r11,r2u,r2d,rp,r6i],[3,w0a,wjr,wjs,wjt,w0N,w0M,waf,w0U,wju,0x1000a0296b7cb11335e9ed11076b6de0,0xcca56663f56ac810972ac255fd4b260,waf,w01,w02,wZ,w03,w4M,wjv]⟩,⟨[r41,r3,rd,rm,r3w,rN,r1,ra,r6i,r0V,r63,ri,rR,r11,r2u,r2d,rb,r5,r2],[5,0x2c8d39c9a76f914890e02f733131d100,w24,wjw,w3t,w1d,w1w,w24,w7s,w62,0x10794d84ee88bf141ba5e71591d66800,w3u,w1x,w1F,w1y,w1z,w2C,w0V,0x42841ae8efe8e7557d68299b24f0200]⟩,⟨[r41,ra,rm,rd,r3,r2,r1,rf,r5,r0V,rp,rb,rg,rh,r25,r0D,r1f,r0,r7o],[5,w24,wjw,w24,0x23cf9166b9c4beb244c1fd821de00100,0xce5ea117ca9610ba3f4b48ac5a0d200,w1w,w3t,w0V,w62,w3t,w1d,0xde05d2c3f7932944ecca2e466f13800,w1x,w1F,w1y,w1z,w1d,w7s]⟩,⟨[r41,r7,rd,rdX,rX,rm,r1,ra,r5,r0V,rf,rp,ry,rR,rF,r1S,r2k,r0,r4c],[3,0x3bf22c54140e61833f0f1d97f2fb6b00,w48,wjx,0x1dbba491dacea3be6331da2e90a5bd00,wjy,w0M,w48,w0U,wjz,w47,w5Z,w0a,w01,w02,wZ,w03,w0N,wej]⟩,⟨[r41,re1,rm,re,re0,rp,r1,ra,r1E,r0V,r5,ry,rd,rR,rF,r1S,r2k,r0,r4c],[15,0x80744bc31b0e4d1db9494ec878ef2d00,-0x25d4b23885ff4f1a2b1d38501f062d00,0xd4871846fc0d6ccbbd6e9eedbeeac00,0x93cd2add560c5eaf2f385d98a1606800,0x17af34b82641a444ae856911113b3800,w4N,0x216c2ee1942867ec9c395842aa596c00,0xe257d805fbdaad57c97cf3f0dcaf500,0x3188a1ad603b343d788e8ddda436b7f0,wa0,w60,0x52133e0d4ad1241a309b9c48ec38200,w4O,w4P,w45,w4Q,w4R,0x6d91a491d94b328a93d42611f78a8c4]⟩,⟨[r41,rm,r8p,r5,ra,ri,r9w,r1,rd,r3w,r0d,ry,rR,rF,r1S,r2k,r0V,r0,r4c],[3,-0x5a90533367ff2ff83412b066a38fd00,w47,w0U,wag,0x729c8b7de015789aeabd3732222f800,0x21420d7477f473aabeb414cd9278100,w0M,wag,0x5a90533367ff2ff83412b066a38fd00,0x70c23b69f593e3920710530b5009000,w0a,w01,w02,wZ,w03,0x61849d8e43f37340d5ff57f827a7330,w0N,0xe0f4e9bc0a9d5be3b177cb6b448834]⟩,⟨[r41,r1C,rkt,r8o,rm,r2,r05,r1,rku,rr,ri,r4c,rR,rF,r1S,r2k,rb,ry],[1,w0h,0xaed102a5faf085ea0499182dfa23500,wjA,w0V,wag,wjB,wjC,0x95d2625986572c7b792e5415e3f5d00,wjD,wjE,wjF,wM,wN,wO,wP,w0i,wjG]⟩,⟨[r41,r1C,r2,rm,rkv,rf,r1,r3,r05,ri,rb,rR,rF,r1S,r2k,r8o,ry,r4c],[1,w0h,0x8f52913a66d48c648dbad20b74bda00,w0V,w49,wjD,wjC,0x5e193e5a08a15ae9dce424617c5cd00,wjB,wjE,w0i,wM,wN,wO,wP,wjA,wjG,wjF]⟩,⟨[r41,r7,rd,rb,rX,rm,r1,ra,r5,r0V,rN,rp,rf,rR,rF,r1S,r2k,rdX,r4c],[3,0x3769226f6ef70847351287f0a6e56b00,w48,w0N,0x2244ae767fe5fcfa6d2e6fd5dcbbbd00,wjy,w0M,w48,w0U,wjz,w0a,w4M,w47,w01,w02,wZ,w03,wjx,wej]⟩,⟨[r41,re1,rm,re,rb,rp,r1,ra,r1E,r0V,rN,rg,r5,rR,rF,r1S,r2k,re0,r4c],[5,0x2c872a8bfa93ca751ec6582f0290e500,-0xc9c3b682caa6fb363b4681ab5020f00,0x6233721c179f85a1fa036912390ba00,w2C,0x62f559d1b31860103d3e51980d29200,w1w,0xcd9cb9622f1d364bfc10602685efa00,0x66ce5cb1178e9b25fe08301342f7d00,0x1082e08f2013bc147d84d9f48c123d50,w1d,0x118bfd9664c7abea8ee5327fedaa7e00,w0V,w1x,w1F,w1y,w1z,0x32fa1f94b8e87afaf0c0b27465614e00,0x2485e185f31910d8dbf16205fd2e2ec]⟩,⟨[r41,rm,rf,rN,ra,r7,r9w,r1,rd,r3w,r0d,r5,rR,rF,r1S,r2k,rb,r0V,r4c],[3,wjq,w47,w0a,w48,0x3735882f3f9ada424f5ad56155ef9300,wjo,w0M,w48,wab,wja,w0U,w01,w02,wZ,w03,w0N,wjp,-0x3c2c881b582cac5320efcaa929836c]⟩,⟨[r41,rN,rm,r8o,r3w,ri,r1,r5,r0V,r63,r3,rR,rF,r1S,r2k,rb,r2,r4c],[1,w0B,-0x13c0f9940f3ed51755afeb17b806c00,0x2915a64a8e72fff01573879a9cfb400,w1c,w1R,w0A,w0h,0xba3458a9a7a05f425532893103ab10,0x76739bba45a0c9c07acbbc6f9aa6800,wjj,wM,wN,wO,wP,w0i,wag,0x74b8d68851380a397f2bd7f866277c]⟩,⟨[r41,r1C,r2,r3,rX,rE,r1z,rf,r05,rm,rb,rp,rh,r11,r3N,r5Q,r0q,r4S],[27,wek,wel,wem,wen,weo,wep,weq,wer,wes,wet,weu,wev,wew,wex,wey,wez,-0x1786ad2bf28ab50d6161fae566d7d4ec]⟩,⟨[r41,r13,r2,r1Q,r3,rm,r1,r05,rb4,r4,r9,r7,r11,r3N,r5Q,rH,r0,r4S],[3,w4S,weA,weB,weC,weD,w7t,w7u,w01,w3r,w3s,weE,w02,wZ,w03,weF,w0N,w2W]⟩,⟨[r41,rmO,r2,r1Q,r3,rm,r1,r05,r7,r4,r9,r13,r11,r3N,r5Q,rH,r0,r4S],[3,w01,weA,weB,weC,weD,w7t,w7u,weE,w3r,w3s,w4S,w02,wZ,w03,weF,w0N,w2W]⟩,⟨[r41,r29,r05,rX,rE,r1,r2,rb4,rr,r4,r9,r40,r11,r3N,r5Q,rm,r0,r4S],[9,wjH,wjI,wjJ,wjK,wjL,wjM,w9P,wjN,wjO,wjP,wjQ,w9Q,w9R,w9S,wjR,w9O,wjS]⟩,⟨[r41,rmO,r05,rX,rE,r1,r2,r40,rr,r4,r9,r29,r11,r3N,r5Q,rm,r0,r4S],[9,w9P,wjI,wjJ,wjK,wjL,wjM,wjQ,wjN,wjO,wjP,wjH,w9Q,w9R,w9S,wjR,w9O,wjS]⟩,⟨[r41,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rh,r11,r3N,r5Q,rf,r0,r4S],[1,w0h,w63,w64,w65,w66,w67,w49,w0A,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wjT]⟩,⟨[r41,r0K,r3,r05,r0L,rm,r1z,r2,rE,r4,r9,rh,r11,r3N,r5Q,rf,r0,r4S],[1,w0h,w64,w0A,w49,w65,w67,w63,w66,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wjT]⟩,⟨[r41,r1C,r2,r3,rX,rf,r1z,rE,r05,rm,rb,rp,rR,r11,rcU,r3o,r0q,r5G],[27,wek,wel,wem,wen,weq,wep,weo,wer,wes,wet,weu,wev,wew,wex,wey,wez,wjU]⟩]
theorem Qh:WidePrice73.allOkay73 18 C92=true:=by decide +kernel
abbrev C93:_L:=[⟨[r41,r13,rE,re,r1Q,rp,r1,r0V,rj,r4,rg,rR,r11,rcU,r3o,ri6,r0,r5G],[3,w4S,0x30187167c4cd502cf4c41d2775b3500,0x2fe7776d6bf62f7a758f7b7fcc04900,w3p,0x13d2047ca4634ceb20d4534ae3207700,w0M,0x6cc5bcc6872a540440ea6bc8b754d30,0x537a128455a1349947ea9ece06c1a00,w0a,0x340dafde677256d8a25b01b7c45edd00,w01,w02,wZ,w03,0x19832b765b5a72c0d7940daff5768e00,w0N,wah]⟩,⟨[r41,r13,r1Q,r2,r05,ryJ,r1z,rf,rm,r4,r9,rR,r11,rcU,r3o,rds,r0,r5G],[5,0xf195b15a51fc10ecf932ef53f43d40,0x117d0060ceadebafc0908c7a5f15cac0,0x11f3f4dcd58578cd21f5a1df5c3c6d80,w1w,0x16f10cbd754d59bd8f2bd4ded197a80,0x2d241c5b7282655fbab51d666f4e7dd0,0x260623eb228f2524a2f627af75214000,0x1aecd94e55e1c459024c89d3a6a02f40,wiX,w7k,w1x,w1F,w1y,w1z,0xaf5ea8249cd7f8bd2a684b6a30539c0,w2C,0xa5dedbab0bebc74e3ed28b981cf4014]⟩,⟨[r41,rm,r3,r2,rds,r1,r05,rf,r5G,r4,r9,rR,r11,rcU,r3o,r1Q,r0,ryK],[1,wjV,web,wec,0x322c49835e17bf9b0b41a470e287c00,0x68a00e704cf7961c64911197ade4f0,0x31335a540337cf1345d04a1f44c74f0,w1R,0x2f9dc2a1e893f586d6a246720dc584,w1p,w1c,wM,wN,wO,wP,wjV,w0i,w0h]⟩,⟨[r41,r29,r2,r05,r40,rH,r1,rf,rE,r4,r9,rR,r11,rcU,r3o,rm,r0,r5G],[3,w4S,wjW,w7u,wjX,w44,w7t,wjY,wjZ,w3r,w3s,w01,w02,wZ,w03,wk0,w0N,wah]⟩,⟨[r41,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rR,r11,rcU,r3o,rf,r0,r5G],[1,w0h,w63,w64,w65,w66,w67,w49,w0A,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai]⟩,⟨[r41,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r11,rcU,r3o,rf,r0,r5G],[1,w0h,w63,w0A,w49,w64,w67,w65,w66,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai]⟩,⟨[r41,r1C,r2,r3,rX,rf,r1z,r05,rm,rE,rb,rp,rR,r11,rdA,r3o,r0q,r8y],[27,wek,wel,wem,wen,weq,wep,wer,wes,weo,wet,weu,wev,wew,wex,wey,wez,wjU]⟩,⟨[r41,r13,rm,r7,r1Q,r3,r1,r05,r2,rH,r4,r9,rR,r11,rdA,r3o,r0,r8y],[3,w4S,weD,weE,weB,weC,w7t,w7u,weA,weF,w3r,w3s,w01,w02,wZ,w03,w0N,wah]⟩,⟨[r41,r29,rf,r05,r40,r2,r1,rH,rE,r4,r9,rR,r11,rdA,r3o,rm,r0,r8y],[3,w4S,wjY,w7u,wjX,wjW,w7t,w44,wjZ,w3r,w3s,w01,w02,wZ,w03,wk0,w0N,wah]⟩,⟨[r41,r0K,rE,r3,rm,r0L,r1z,r2,r05,r4,r9,rR,r11,rdA,r3o,rf,r0,r8y],[1,w0h,w66,w64,w65,w49,w67,w63,w0A,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai]⟩,⟨[r41,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r11,rdA,r3o,rf,r0,r8y],[1,w0h,w63,w0A,w49,w64,w67,w65,w66,w1p,w1c,wM,wN,wO,wP,w1R,w0i,wai]⟩,⟨[r41,r2,rm,r3,r0f,rX,rE,ra,rf,rd,r5,rp,rb,rR,r11,r0D,r1f,r0,r89],[3,weG,weH,weI,-0xa73811b11815d95f244c11aa3ef0da0,weJ,w7s,w68,weK,w68,w0U,w1D,w0a,w01,w02,wZ,w03,w0a,-0xa794585db331e0e24000c2a0436ff10]⟩,⟨[r41,r2,r1Y,r3,rX,rE,rm,ra,rf,rd,r5,rp,rb,rR,r11,r0D,r1f,r0,rbu],[3,weG,w0A,weI,weJ,w7s,weH,w68,weK,w68,w0U,w1D,w0a,w01,w02,wZ,w03,w0a,-0x6fd6fd22ab2a986d33e7676783ca530]⟩,⟨[r41,r2,rm,r3,rX,re3,rE,ra,rf,rd,r5,rp,rb,rR,r11,r0D,r1f,r0,re4],[3,weG,weH,weI,weJ,w0M,w7s,w68,weK,w68,w0U,w1D,w0a,w01,w02,wZ,w03,w0a,0x5c46ac9b1c07831bb4b0f6047f170]⟩]
theorem Qy:WidePrice73.allOkay73 18 C93=true:=by decide +kernel
abbrev C94:_L:=[⟨[r41,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh4,r25,rkM,r2d,r9h,r0,r0V],[5,waj,w7p,w24,w7o,weL,w1w,w24,w7n,w7q,w0V,w7r,w1d,0x18c2b2c69e436998c1e93b74571fd94,w1F,w1y,w1z,w1x,w1d,w62]⟩,⟨[r41,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rkN,rh5,r0V,r2k,rkO,r0,rb4],[5,waj,w7p,w24,w7o,weL,w1w,w24,w7n,w7q,w0V,w7r,w1d,w1y,0x20754c7f89098f6cf1a6fc260aa8179,w62,w1z,w1F,w1d,w1x]⟩,⟨[r41,rq,r3,rd,rX,reE,r1,ra,rf,r2,r5,rp,rb,r0V,r10,rkO,r2k,r9h,r0,ra9],[5,waj,w7p,w24,w7o,0x16415dba70a1aeac83176fd61480b0d,w1w,w24,w7n,w7q,w0V,w7r,w1d,w62,weL,w1F,w1z,w1x,w1d,w1y]⟩,⟨[r41,rt2,rq,rpu,r7,rkL,r1,ra,rdu,r6c,r0d,rb,r05,rf,rb4,r2k,rt3,rd,r0,ra9],[1,w0V,-0x6bd523730814f150280254e75ada190,0x14a7271cca838317cd69482e65023280,0x3020d8a26fa484c804882b4a026d1680,wN,w0P,wk1,0x9cc452a92ba1c8f5dd7d35fd2c6ab80,w0h,w49,wk2,w0P,0x13296b502b1f8f57156ab8a131060880,wM,wP,w0V,wk1,wk3,wO]⟩,⟨[r41,rb,rq,r3,r6c,rf,reE,r1,rp,r2,r9h,r05,r1I,rkO,r2k,rt0,r0d,r0,ra9],[1,wk2,0x2673e1c558d7cef74a052f1515431f0,0x2366cc0a1fe5aaccb2e1f7bce6e1d00,w0h,0x726b964f667181aec64c5c58fd14000,0x2b2ff8e8a8bcb9b130dc76a52cbd69,0x30d5487f196db5975cf8119dd86dcf0,w0V,0xec34a3850c89c4655a41ac3a80bda00,wM,0x6e812bbee9992ddaf21499ae737cf0,we5,wN,wP,0x6c689ddc7a8e0f597f82090f0034800,w4M,wk3,wO]⟩,⟨[r41,rq,r3,rd,r0b,r10,r1,ra,rf,r2,r5,rp,rb,r8,r05,r8I,rkO,r9h,r0,ra9],[3,0x244a5df4433c24ca7f3914078236b74,0xb71ef231da3ce8a855b702c9d99ebd4,wk4,0x1b0657959667041721c90974b75fac4,0x79ff57d906c2a34680734c22210bc5,0x909bb4c50f6c3e52d25faee62ffe4f8,wk4,0xf493389139f223a9e5e45e54cb72b2c,0x151e5c342d8351e7b388e50807937a18,w0U,0x1e7fd5f641b0a8d1a01cd3088842f14,w0a,0x500359b7e5b9b955011abc316a38348,0x169c5cec08a99b0c51ec62c40ef28a8,w03,w02,w01,w0a,wZ]⟩,⟨[r41,r2z,rq,r3,rT,rf,r2,r05,r5,r8,rb,rkz,r1n,rmP,rt4,rcK,r1I,r0,r5O],[1,w0v,wac,w7l,0x73e68a50a8290eaebd02d1ce593819,w1R,0x80b2b88b399d2b20934e77e2e24fe58,w0A,w0h,0x5414bbe2765f4b4c22526f19656c58,w0B,wP,w1c,wN,wO,wM,wZ,w0B,0x38de094953b564ffad2235e8a332c40]⟩]
theorem QO:WidePrice73.allOkay73 19 C94=true:=by decide +kernel
abbrev C95:_L:=[⟨[r41,rq,r3,rd,rX,r10,r2,ra,rf,r05,r5,rp,rb,rmE,r25,rmQ,rkO,r9h,r6b,r0,r5O],[5,waj,w7p,w24,w7o,0x22ef7a2e2799edf95aaebef574f0d59,w7q,w24,w7n,w1w,w0V,w7r,w1d,w1z,0x148910b0cf2e69d4062229b06f0b24,w1y,0x138c40120aed44efe6fa9033bae763,w1x,w45,w1d,0x1a30e7071496c87ee2205a23049580b0]⟩,⟨[r41,r05,rq,r3,rT,r2g,r1D,rd,ra,r2,rf,rb,rt5,r5,rmP,reF,rt6,rpv,r0g,r0,r5O],[7,0x1862d7e9d3832fb3354b17e8d3d87520,0x90b10cf47ec93a98e64df7eeff176f0,0x2b671cac2821c53f9502dcc62b98e5c0,0x291221619e5cd3a80c445360de1648,0x6487c1fca9ca83627ea606ceeffaa10,0x302dbe569191441e83a1694f6806884,wk5,wk5,0x18a94e7b092ce9ba90bfe5d5f89cfca0,0x12f8343af57a6c8c6903cc0e4c79a540,wk6,0x356a320a1b3a430917b93ba4a75f,0xa28ba002a1fd220165ebfdd2550000,0x2871e2cb800b24def0fd27adf0202b,0xe48b4ad88916dda3462913cbf03f64,0xfabf4abb14ecfccf491762b176692,0x1075252f26f574a3bffae057fbc6147,0x5c2f375d9c7a8d178fdf9e6eb01f800,wk6,0x24ec93a5b903ad377ca751e9a167d7d0]⟩,⟨[r41,r05,rq,rT,r0b,r1D,rd,ra,r2,rf,r3,rb,rkz,r5,reF,r8,rmQ,rt6,r0g,r0,r5O],[3,w0M,0x2444a4dc9d94a7b10764402ed524c88,0xe1b44718f1b888c5b6952948ea9c86,0x1ad2d5c0c3839e31eb4d96d6a1be478,0x7a4404f4ca9c80781e6d3a4a3de2f6,wk7,wk7,0x1353152577d994d32357176b87c598c4,0xf4267bcfee83dac60118a53ff31dfa8,0xb78baef325ab318c3a82bbdeb1f3758,w0a,w03,w0U,w01,0x33c15ea57c33ae095a9e6f56f2c0c64,wZ,w02,0x1e91013d32a7201e079b4e928f78bd8,w0a,0xc92b1d192dc74f1d0f01f04c7911098]⟩]
theorem Q0h:WidePrice73.allOkay73 20 C95=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex428a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG1024Psi73psiex428a0n0R
open ProximityPrize.SubmissionBinaryLower.WidePrice73
open ProximityPrize.SubmissionBinaryLower.GPrice73
section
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
theorem G1024Psi73psiex428a0n0R:JRulesB72 .e .psi 1024 ⟨1945148785525930519743920128,1945148785525930519743920128,-4274683545412152406372714496,488866521438179927699030496,1774750265561499110545915424,-2263616786999679038244945920,-368434622060549853027155488,0,1973227699079318184479861410,4274683545412152406372714496,54599959901249188697636864,-682499498765614858720460800,-986613849539659092239930705,0,96492476013399295443028743,0,8962735809921695888550647⟩ 65220448085372375591136931 32164158671133098481009581:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have y:=h.q.hL
  have u0:=h.q.hv.2
  have u1:=h.q.he.1
  have u2:=h.q.hi
  have u6:=h.q.hr
  have u8:=h.limit
  have v1:=h.q.hv.1
  have v6:=h.pay.pos
  have v8:=hz.hw
  have w1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v3 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c6,d4⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t,b2,b9⟩|⟨a7,t,b2,b9,d9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5,b6⟩|⟨a2,n,b5,b6,d0⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 0 l re erz ezr s u2 v6 j v1 m d4 b9 b6 x;exact p16 Qs 1 l re erz ezr s u2 v6 v3 un m d4 b9 b6 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 2 l re erz ezr s u2 v6 j v1 m d4 b9 d0 x;exact p16 Qs 3 l re erz ezr s u2 v6 v3 un j m d4 b9 d0
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5,b6⟩|⟨a2,n,b5,b6,d0⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 4 l re erz ezr s u2 v6 j v1 m d4 d9 b6 x;exact p16 Qs 5 l re erz ezr s u2 v6 v3 un j m d4 d9 b6;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 6 l re erz ezr s u2 v6 j v1 m d4 d9 d0 x;exact p16 Qs 7 l re erz ezr s u2 v6 v3 un j m d4 d9 d0
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t⟩|⟨a7,t,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩|⟨a2,n,b5⟩
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩
     ·exact p17 Q1 0 b3 v8 v1 az u6 s erz u0 v3 ezr y m t n w1 l
     ·exact p17 Q1 1 rb u8 ez ezr u0 s b3 j ut y m t u2 n x l
     ·rcases h.zero67plus with a8|a8|a8|a8|⟨a8,c0⟩|a8|a8|a8;exact vd1 QB 0 a8 j;exact vd3 Qj 0 b3 a8;exact p17 Q1 2 d ezr u1 erz s v8 b7 j un y m t a8 n x l;exact p17 Q1 3 a8 erz u0 s v8 u6 u1 j ut y m t u8 n x l;exact p17 Q1 4 a8 un u0 s ezr u8 c0 j erz y m t u1 n x l;exact p17 Q1 5 a8 ut v1 ezr j s erz u1 b7 y m t u0 n x l;exact p17 Q1 6 a8 u0 v1 un s u1 erz ezr j y m t u8 n x l;exact p17 Q1 7 a8 u0 u8 erz v1 s u1 un j y m t ezr n x l
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.zero66 with a6|a6|a6|a6;exact vd1 QB 0 a6 j;exact vd3 Qj 0 b3 a6;rcases h.zero67plus with o|o|o|o|⟨o,c1⟩|o|o|o;exact vd1 QB 0 o j;exact vd3 Qj 0 b3 o;exact p17 Q1 8 d u6 u1 erz s ezr u2 j un y m t o n x l;exact p17 Q1 9 o erz u1 u6 s ut u8 j v1 y m t u0 n x l;exact p17 Q1 10 u8 c1 erz s ezr u0 u1 j ut y m t u6 n x l;exact p17 Q1 11 o erz d s ezr u6 u1 j v1 y m t u0 n x l;exact p17 Q1 12 o erz u1 u0 s ezr u8 j ut y m t u6 n x l;exact p17 Q1 13 o erz u8 u1 s ezr u0 j ut y m t u6 n x l;exact p17 Q1 14 d a6 erz re s a8 h.q.he.2 j ut y m t u2 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       exact p17 Q1 15 d vr ez erz s u2 u0 j ut y m t c0 n x l
     ·exact p17 Q1 16 d u0 ezr b7 s erz j ut y m t v1 n x l
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd8 QD 0 h.so v8 u1 a6 u0 h.b0 az v1 l;exact vd1 QB 0 a6 j;rcases h.alignedZero73 j b3 with ⟨o,alignedPay⟩|⟨⟨o,c1⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q1 17 d j u1 ezr s un o erz u6 y m t b1 n x l;exact p17 Q1 18 u8 b1 ez v1 s u1 u6 j ut y m t erz n x l;rcases alignedPay with b1|⟨b1,c4⟩;exact p17 Q1 19 c1 erz o u1 s u6 ezr j un y m t b1 n x l;exact p17 Q1 20 c4 erz u6 u1 s u8 ezr j v1 y m t u0 n x l;exact p17 Q1 21 d o u1 u6 s erz u0 a8 j ut y m t n x l;rcases alignedPay with b1|b1;exact p17 Q1 22 o u6 u1 erz s ezr d j un y m t b1 n x l;exact p17 Q1 23 b1 u6 u1 u0 s erz u8 ezr j ut y m t n x l;rcases alignedPay with b1|b1;exact p17 Q1 24 o u6 d u1 s ezr erz j un y m t b1 n x l;exact p17 Q1 25 b1 u6 u8 u1 s erz u0 ezr j ut y m t n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd7 Q01 0 vw u1 vr u0 b7 a8 a6 l;exact vd1 QB 0 a6 j;rcases h.zero67 with o|o|o|⟨o,c1⟩|o|o|o;exact vd1 QB 0 o j;exact vd3 Qj 1 o b3;exact p17 Q1 26 d u2 ezr a8 s vr o un j y m t c0 n x l;exact p17 Q1 27 d c1 u1 ez s vr u2 uv j y m t c0 n x l;exact p17 Q1 28 d o ez vr s u2 u0 uv j y m t c0 n x l;exact p17 Q1 29 o vr ez u0 s u2 d uv j y m t c0 n x l;exact p17 Q1 30 o d ez s u2 u0 c0 uv j y m t vr n x l
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd8 QD 0 h.so v8 u1 a6 u0 h.b0 az v1 l;exact vd1 QB 0 a6 j;rcases h.alignedZero73 j b3 with ⟨o,alignedPay⟩|⟨⟨o,c1⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q1 31 d j u1 ezr s o erz u6 un y m t b1 n x l;exact p17 Q1 18 u8 b1 ez v1 s u1 u6 j ut y m t erz n x l;rcases alignedPay with b1|⟨b1,c4⟩;exact p17 Q7 0 d c1 u1 u6 s ezr erz j un y m t b1 n x l;exact p17 Q7 1 c4 u1 u6 u8 s ezr erz j v1 y m t u0 n x l;exact p17 Q7 2 d o ezr u6 s erz u0 j ut y m t u1 n x l;rcases alignedPay with b1|b1;exact p17 Q7 3 o erz u1 u6 s ezr d j un y m t b1 n x l;exact p17 Q7 4 b1 u0 a8 u6 s erz u8 j ut y m t u1 n x l;rcases alignedPay with b1|b1;exact p17 Q7 5 o u1 d u6 s ezr erz j un y m t b1 n x l;exact p17 Q7 6 b1 ezr u8 u6 s erz u0 j ut y m t u1 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd7 Q01 0 vw u1 vr u0 b7 a8 a6 l;exact vd1 QB 0 a6 j;rcases h.zero67 with o|o|o|⟨o,c1⟩|o|o|o;exact vd1 QB 0 o j;exact vd3 Qj 1 o b3;exact p17 Q7 7 d u2 un u1 s c0 o vr j ezr y m t n x l;exact p17 Q7 8 d c1 ez vr s u2 u1 uv j y m t c0 n x l;exact p17 Q7 9 d o ez vr s u2 u0 uv j y m t c0 n x l;exact p17 Q7 10 o u0 ez vr s u2 d uv j y m t c0 n x l;exact p17 Q7 11 o ez d vr s u2 u0 uv j y m t c0 n x l
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩;exact p17 Q7 12 v8 v1 az u6 s erz u0 v3 ezr b3 y m t b5 w1 l;exact p17 Q7 13 u8 ez ezr u0 s b3 j ut rb y m t u2 b5 x l;exact p17 Q7 14 erz v1 u0 s v8 u6 j ut d y m t u8 b5 x l;exact p17 Q7 15 ezr ez erz s u2 j un u1 d y m t u8 b5 x l;exact p17 Q7 16 u0 ezr b7 s erz j ut d y m t v1 b5 x l;exact p17 Q7 17 rb ez ezr u0 s u8 uv u2 d y m t j b5 x l;exact p17 Q7 18 rb ez ezr u0 s u8 un u2 d y m t j b5 x l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩|⟨a2,n,b5⟩;exact p16 Qs 8 v8 ezr s uv u0 um v3 rb y m b2 ez n x l;exact p16 Qs 9 v8 ezr s uv u0 um v3 rb y m b2 ez b5 x l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩;exact p17 Q7 19 b3 v8 v1 az u6 s erz u0 v3 ezr y m t n w1 l;exact p17 Q7 20 rb u8 ez ezr u0 s b3 j ut y m t u2 n x l;exact p17 Q7 21 d erz v1 u0 s v8 u6 j ut y m t u8 n x l;exact p17 Q7 22 d ezr ez erz s u2 j un u1 y m t u8 n x l;exact p17 Q7 23 d u0 ezr b7 s erz j ut y m t v1 n x l;exact p17 Q7 24 d rb ez ezr u0 s u8 uv u2 y m t j n x l;exact p17 Q7 25 d rb ez ezr u0 s u8 un u2 y m t j n x l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩
    ·exact p16 Qs 10 rb v8 ezr s uv u0 um v3 y m t ez n x l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t,b2⟩|⟨a7,t,b2⟩|⟨a7,t⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5⟩|⟨a2,n,b5⟩|⟨a2,n⟩;exact p16 Qs 11 uk ez kwz s u2 v6 uv v3 y m b2 kz b5 x l;exact p16 Qs 12 ez kwz s u2 v6 uv v3 uk y m b2 kz b5 x l;exact vd3 Qj 2 a7 a2
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5⟩|⟨a2,n,b5⟩|⟨a2,n⟩;exact p16 Qs 13 ez kwz s u2 v6 uv v3 uk y m b2 kz b5 x l;exact p16 Qs 14 ez kwz s u2 v6 uv v3 uk y m b2 kz b5 x l;exact vd3 Qj 2 a7 a2
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5⟩|⟨a2,n,b5⟩|⟨a2,n⟩;exact vd3 Qj 2 a2 a7;exact vd3 Qj 2 a2 a7;exact p16 Qs 15 uk ez kwz s u2 v6 uv v3 y m t kz n x a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hc
  have u0:=h.q.hL
  have u1:=h.pay.pos
  have u3:=h.q.he.1
  have u4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c6⟩|⟨m,s,c6⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Q7 26 o t ie h.q.he.2 d uk u1 y u0 s l uv jetCost x hg;exact p18 Q8 0 m t ie h.so h.q.ha d h.b0 u3 o u1 av y u0 s l jetCost x hg;rcases hf with t|t;exact p17 Q7 27 h.so j ie o d h.b0 t u1 uv y u0 s n u3 jetCost x hg;exact p18 Q8 1 h.so m ie u3 o d h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qj 3 m j;exact vd3 Qj 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 5 m j;rcases hf with t|t;exact p17 Q7 28 h.so m o d h.b0 ie t u1 uv y u0 s n u3 jetCost x hg;exact p18 Q8 2 h.so m ie u3 o d h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qj 6 m j;exact vd3 Qj 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 8 j m;exact vd3 Qj 9 l m;exact p17 Q7 29 u1 h.so ie her d h.b0 u3 cm o y l c6 n um jetCost x m;exact p18 Q8 3 hw u4 ie her d uv cm o av y u0 c6 l um jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 10 j m;exact vd3 Qj 11 l m;exact vd3 Qj 12 j m;exact p18 Q8 4 hw u4 ie uv her d y cm av o u0 c6 l um jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 13 j m;exact vd3 Qj 14 l m;exact vd3 Qj 15 j m;exact p18 Q8 5 hw u4 ie uv her d av cm o y u0 s l um jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.hi
  have d:=h.q.he.1
  have u0:=h.q.hc
  have u7:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨o,a1⟩:=mixCell
    obtain ⟨j,a5⟩:=jetCell
    rcases nu with l|l;exact p19 Q02 0 hk d h.so u7 l u0 h.b0 ie x s av n j wax1 a1 a5 lmu m hg;exact p18 Q8 6 h.so hk x l u0 h.b0 ie s uv n j wax1 a1 d a5 lmu m hg
   ·obtain ⟨o,a1,b2,b9⟩:=mixCell
    obtain ⟨j,a5,b5,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q02 1 hk d h.so u7 l u0 h.b0 ie x s av n wax3 j hg b9 b6 m wax1;exact p18 Q8 7 h.so hk x l u0 h.b0 ie s uv n wax3 j hg b9 d b6 m wax1
   ·obtain ⟨o,a1,b2,b9⟩:=mixCell
    obtain ⟨j,a5,b5,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q02 2 hk d h.so u7 j u0 h.b0 ie x s av n hg l b9 b6 lmu m wax3;exact p18 Q8 8 h.so hk x j u0 h.b0 ie s uv n hg l b9 d b6 lmu m wax3
   ·obtain ⟨o,a1,b2⟩:=mixCell
    obtain ⟨j,a5,b5⟩:=jetCell
    rcases nu with l|l
    ·exact p19 Q02 3 hk re h.so uk l u0 h.b0 ie x s av n b5 cm b2 h.q.hr lmu m wax2
    ·have a8:=l
     have a6:=l
     rcases splitGap53 h.modT (by decide) (0) with a4|a4
     ·rcases h.vCases with b1|⟨b1,c4,d6,e2,e9,g0⟩
      ·exact p17 Q7 30 h.q.hK hk d b1 u0 h.q.hr uk s a4 b5 cm b2 wax0 ur m wax2
      ·have vr:=hv b1
       exact p17 Q7 31 h.so hk uv u0 h.b0 x ie s b1 a4 b5 cm b2 wax0 rv m wax2
     ·exact p17 Qz 0 h.q.hK hk d a4 x u0 ie s n ur b5 cm b2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o;rcases nu with j|j;exact p21 Q08 0 hk d h.so u7 o x h.b0 ie cm s av n y2 hL y lmu2 j y3 m g0x0;exact p21 Q08 1 cm hk j u7 o h.so h.b0 d ie x n y s h.q.hr lmu2 y2 av y3 m g0x0;rcases nu with j|j;exact p21 Q08 2 cm hk o u7 j h.so h.b0 d ie x n y2 s lmu h.q.hr y av y3 m g0x0;exact p20 Q0p 0 h.so hk x o ie h.b0 cm s uv n y2 rv y lmu2 j ur y3 m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hi
  have d:=h.q.hc
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u5:=h.q.hv.1
  have u7:=h.q.he.1
  have v7:=h.q.ha
  have y0:=high.w2
  have y1:=h.q.hv.2
  have y4:=h.q.he.2
  have w3:=h.q.hp
  have w8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QD 1 hw m h.b0 y1 u5 h.so v7 wax0 hg
   ·exact vd8 QD 2 u5 v7 y1 wax0 h.b0 hw h.so m hg
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain ⟨a2,a5,b5⟩:=jetCell
    exact p18 Q8 9 hw u5 v0 av ie h.so d h.b0 v7 hg m u0 wax1 wax2 b2 b5 t wax0
   ·obtain ⟨a7,a1⟩:=mixCell
    obtain ⟨a2,a5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (921) with n|n;exact p18 Q8 10 ie m n v7 h.so d h.b0 u0 hg u5 av j u1 wax1 a1 a5 t wax0;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;rcases h.vCases with s|⟨s,c1,c8,d3,d7,e6⟩;rcases step53 k (563) with b1|b1;exact p17 Qz 1 u0 u5 h.so l b1 n d h.b0 ie cm j u1 wax1 a1 a5 t wax0;exact p17 Qz 2 u0 n o j wax0 d b1 s cm l u1 wax1 a1 a5 t ie;exact p18 Q8 11 s h.so u0 l o wax0 d h.b0 c1 hg m j u1 wax1 a1 a5 t ie;rcases step53 r (923) with s|s;exact p18 Q8 12 u0 h.so s um ie d h.b0 wax0 c5 hg m j u1 wax1 a1 u5 a5 t;exact p17 Qz 3 cm s uv c2 o d h.b0 wax0 h.so u7 j u1 wax1 a1 u0 a5 t;rcases step53 r (921) with n|n;exact p18 Q8 13 j m v0 v7 h.so d h.b0 u0 hg u5 av ie u1 wax1 a1 a5 n wax0;rcases h.vCases with l|⟨l,c2,c5,d1,d2,e3⟩;rcases h.uCases with s|⟨s,c1,c8,d3,d7⟩;rcases step53 k (563) with b1|b1;exact p17 Qz 4 j v0 h.so s b1 n d h.b0 ie cm u0 u1 wax1 a1 a5 u5 wax0;exact p17 Qz 5 j n o s wax0 d b1 l cm v0 u1 wax1 a1 a5 u0 ie;exact p18 Q8 14 o h.so um l wax0 d h.b0 j c8 hg m u0 u1 wax1 a1 v0 a5 u7;exact vd2 QT 0 j un d2
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    obtain ⟨a2,a5,b5,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 w3 (by decide) (409) with n|n;rcases step53 k (613) with l|l;exact vd8 QD 3 h.b0 m y1 u5 v7 h.so l hg wax0;exact p18 Q8 15 y4 m la h.b0 l d av u0 hg n j un wax1 wax3 b9 b6 t wax0;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;rcases h.highCash64 high with ⟨s,c1⟩|s|⟨s,c1,c8,d3⟩|⟨s,c1,c8,d3⟩;exact vd2 QT 1 s l j;exact p18 Q8 16 n m s ie g0x0 u0 j o cm u7 wax1 wax3 b9 l b6 t wax0;exact p18 Q8 17 j ie o h.so wax0 d h.b0 m hg u0 l c1 wax1 wax3 b9 u7 b6 t;exact p18 Q8 18 w8 y4 c8 h.so y1 d h.b0 m hg l j wax1 wax3 b9 u5 b6 t wax0;rcases splitGap53 w3 (by decide) (410) with s|s;rcases step53 r (820) with b1|b1;exact vd9 Q09 0 n u5 m ie c5 hg b1 h.so h.b0 wax0;exact p18 Q8 19 s b1 u5 c5 uv d u0 h.so hg m j wax1 wax3 b9 h.b0 b6 t wax0;exact p17 Qz 6 u7 s cm h.so o d c2 uv h.b0 j wax1 wax3 b9 u0 b6 t wax0;rcases splitGap53 w3 (by decide) (409) with n|n;rcases step53 k (613) with l|l;exact vd8 QD 4 h.b0 m y1 u5 v7 hg l h.so wax0;exact p18 Q8 20 y4 m la h.b0 l j d av u0 hg v0 un wax1 wax3 b9 b6 n wax0;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;rcases step53 k (614) with s|s;exact p17 Qz 7 n v0 h.b0 h.so d s j l u5 cm u0 wax1 wax3 b9 ie b6 wax0;rcases h.vCases with b1|⟨b1,c4,d6,e2,e9,g0⟩;exact p17 Qz 8 n u7 v0 d b1 u0 l j o cm wax1 wax3 b9 s b6 wax0;exact vd2 QT 2 un j e9;exact p18 Q8 21 h.so m j c5 u0 d uv u7 l hg o wax1 wax3 b9 v0 b6 h.b0 wax0
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain ⟨a2,a5,b5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 w3 (by decide) (358) with n|n;rcases step53 r (716) with l|l;exact vd8 QD 5 u5 l y1 v7 m h.b0 hg h.so wax0;rcases h.vCases with s|⟨s,c1,c8,d3,d7,e6⟩;exact p18 Q8 22 l m u0 h.so la d h.b0 s n hg av j u1 wax2 b2 b5 t wax0;exact vd6 Q0a 0 y4 m c1 n d3 hg wax0;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;exact p17 Qz 9 l d ie h.b0 n u0 u7 o h.so j u1 wax2 b2 cm b5 t wax0;rcases step53 r (718) with s|s;exact vd9 Q09 1 m h.so hg c5 h.b0 n s u5 ie wax0;rcases splitGap53 w3 (by decide) (359) with b1|b1;exact p17 Qz 10 o h.so s d h.b0 u0 cm uv c2 j u1 wax2 b2 b1 b5 t wax0;exact p17 Qz 11 b1 c2 u7 d h.b0 cm h.so o uv j u1 wax2 b2 u0 b5 t wax0;rcases splitGap53 w3 (by decide) (358) with n|n;rcases step53 r (716) with l|l;exact vd8 QD 6 l y1 v7 m h.b0 hg h.so u5 wax0;rcases h.vCases with s|⟨s,c1,c8,d3,d7,e6⟩;exact p18 Q8 23 l m u0 v7 la d h.b0 s n j av v0 u1 wax2 b2 b5 hg wax0;exact vd2 QT 3 d7 j un;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;exact p17 Qz 12 v0 d ie h.b0 n u0 l j u7 o u1 wax2 b2 h.so b5 cm wax0;exact p18 Q8 24 m h.so hg c5 j d u7 l uv o h.b0 u1 wax2 b2 v0 b5 u0 wax0
   ·obtain ⟨a7,a1,b2,_⟩:=mixCell
    obtain ⟨a2,a5,b5,_⟩:=jetCell
    rcases h.mains60 high with ⟨j,x⟩|⟨j,x,b7,b4⟩|⟨j,x,b7,b4⟩|⟨j,x,b7,b4,c9⟩|⟨j,x,b7,b4,c9⟩;exact p18 Q8 25 x av u7 y0 lm g0x0 ie cm m v0 o wax1 wax2 b2 b5 w8 wax0;rcases splitGap53 w3 (by decide) (341) with n|n;rcases step53 r (682) with l|l;exact vd7 Q01 1 u5 y1 x l lm hg m v7;rcases h.vCases with s|⟨s,c1,c8,d3,d7,e6⟩;rcases step53 p (3358) with b1|b1;exact vd9 Q09 2 b4 m y1 u5 g0x0 x y4 b1 n wax0;rcases step53 k (853) with b8|b8;exact p18 Q8 26 m n b8 y1 l g0x0 cm b1 b7 j ut wax1 wax2 b2 b5 t wax0;exact p18 Q8 27 b4 n o av y4 hg d b8 m j un wax1 wax2 b2 b5 t wax0;exact vd7 Q01 2 m s c1 y0 hg y1 n y4;rcases h.vCases with l|⟨l,c2,c5,d1,d2,e3⟩;rcases h.highCash64 high with ⟨s,c1⟩|s|⟨s,c1,c8,d3⟩|⟨s,c1,c8,d3⟩;exact vd1 QB 1 j s;exact p18 Q8 28 b4 ie u7 o m g0x0 cm n j ut wax1 wax2 b2 s b5 t wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with b1|b1;exact vd2 QT 4 c1 ay b1;rcases step53 p (3389) with b8|b8;exact p18 Q8 29 d3 ie l b8 n m g0x0 x cm j ut wax1 wax2 b2 b5 t wax0;exact p18 Q8 30 x m l u7 d c1 b8 o j ut wax1 wax2 b2 cm b5 t wax0;exact p18 Q8 31 d3 l x m cm g0x0 o c8 j ut wax1 wax2 b2 n b5 t wax0;exact p18 Qq 0 b4 ie l m g0x0 o cm n uv j wax1 wax2 b2 c2 b5 t wax0;rcases h.vCases with n|⟨n,c0,c7,c3,d5,e1⟩;rcases step53 k (853) with l|l;exact vd8 QD 7 lm n g0x0 y4 x l m wax0;exact p18 Qq 1 b4 m b7 hg d l x n j ut wax1 wax2 b2 o b5 t wax0;exact vd6 Q0a 1 o b7 y0 y4 n c0;exact p18 Qq 2 b4 u5 u7 m lm g0x0 x cm j ut wax1 wax2 b2 ie b5 t wax0;exact p18 Qq 3 b4 u7 cm x m g0x0 u5 lm j ut wax1 wax2 b2 ie b5 t wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a7,a1⟩:=mixCell
     obtain ⟨a2,a5⟩:=jetCell
     rcases h.mains60 high with ⟨j,x⟩|⟨j,x,b7,b4⟩|⟨j,x,b7,b4⟩|⟨j,x,b7,b4,c9⟩|⟨j,x,b7,b4,c9⟩;exact p18 Qq 4 x av u7 y0 ie g0x0 lm cm m v0 o u1 y7 a1 a5 w8 wax0;exact p18 Qq 5 b4 m u5 x u7 g0x0 cm ie j ut u1 y7 a1 y0 a5 t wax0;rcases h.vCases with n|⟨n,c0,c7,c3,d5,e1⟩;exact p18 Qq 6 b4 cm v7 lm g0x0 o x n j ut u1 y7 a1 m a5 t wax0;exact vd6 Q0a 1 o b7 y0 y4 n c0;exact p18 Qq 7 b4 u5 u7 m lm g0x0 x cm j ut u1 y7 a1 ie a5 t wax0;exact p18 Qq 8 b4 u5 cm x u7 g0x0 m lm j ut u1 y7 a1 ie a5 t wax0
    ·obtain ⟨a7,a1⟩:=mixCell
     obtain ⟨a2,a5⟩:=jetCell
     rcases h.mains60 high with ⟨j,x⟩|⟨j,x,b7,b4⟩|⟨j,x,b7,b4⟩|⟨j,x,b7,b4,c9⟩|⟨j,x,b7,b4,c9⟩;exact p18 Qq 9 x av u7 y0 ie g0x0 cm m lm v0 o u1 wax1 a1 a5 w8 ge8;exact p18 Qq 10 b4 m ie x u7 g0x0 cm u5 y0 j ut u1 wax1 a1 a5 t ge8;exact p18 Qq 11 b4 ie cm high.w5 o g0x0 y0 y4 j ut u1 wax1 a1 m a5 t ge8;exact p18 Qq 12 b4 lm u7 m x g0x0 u5 cm j ut u1 wax1 a1 ie a5 t ge8;exact p18 Qq 13 b4 u5 cm x u7 g0x0 m lm j ut u1 wax1 a1 ie a5 t ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qq 14 av m u7 g0x1 y0 ie h.b0 o h.so u0 v0 un u1 y y2 y3 t g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qq 15 av g0x1 u7 y0 ie m h.b0 o h.so u0 v0 un u1 y y2 y3 t g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qq 16 av m u7 y0 g0x1 ie h.b0 o h.so u0 v0 un u1 y y2 y3 t g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psiex1153a0n0R:JRulesB72 .e .psi 512 ⟨207937536,207937536,-406123520,55389724,147672036,-203061760,-38094820,0,164545550,406123520,3692032,-46150400,-82272775,0,8139238,0,1999263⟩ 3525916 2641740:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have y:=h.q.hL
  have u0:=h.q.he.1
  have u1:=h.q.hv.2
  have u2:=h.q.hr
  have u6:=h.q.hi
  have u8:=h.limit
  have v4:=h.pay.pos
  have v8:=hz.hw
  have y3:=h.q.hv.1
  have w1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v2 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c6,d4⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t,b2,b9⟩|⟨a7,t,b2,b9,d9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5,b6⟩|⟨a2,n,b5,b6,d0⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qt 0 l erz ezr s u6 v4 j un m d4 b9 b6 x;exact p16 Qt 1 l erz ezr s u6 v4 v2 un m d4 b9 b6 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qt 2 l erz ezr s u6 v4 j un m d4 b9 d0 x;exact p16 Qt 3 l erz ezr s u6 v4 v2 un j m d4 b9 d0
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5,b6⟩|⟨a2,n,b5,b6,d0⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qt 4 l erz ezr s u6 v4 j un m d4 d9 b6 x;exact p16 Qt 5 l erz ezr s u6 v4 v2 un j m d4 d9 b6;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qt 6 l erz ezr s u6 v4 j un m d4 d9 d0 x;exact p16 Qt 7 l erz ezr s u6 v4 v2 un j m d4 d9 d0
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t⟩|⟨a7,t,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩|⟨a2,n,b5⟩
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩
     ·exact p17 Q2 0 b3 v8 y3 az u2 s erz u1 v2 ezr y m t n w1 l
     ·exact p17 Q2 1 rb u8 ez ezr u1 s b3 uv u6 y m t j n x l
     ·rcases h.zero67plus with a8|a8|a8|a8|⟨a8,c0⟩|a8|a8|a8;exact vd1 QJ 0 a8 j;exact vd3 Qm 0 b3 a8;exact p17 Q2 2 d ezr u0 erz s v8 j un y m t a8 n x l;exact p17 Q2 3 a8 erz u1 s ezr u2 u0 j ut y m t u8 n x l;exact p17 Q2 4 u2 erz u1 s u8 un c0 ezr j y m t u0 n x l;exact p17 Q2 5 a8 ut ezr b7 s erz u0 j y m t u1 n x l;exact p17 Q2 6 a8 u1 erz un s u0 y3 ezr j y m t u8 n x l;exact p17 Q2 7 a8 u1 erz u8 s u0 y3 un j y m t ezr n x l
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.zero66 with a6|a6|a6|a6;exact vd1 QJ 0 a6 j;exact vd3 Qm 0 b3 a6;rcases h.alignedZero73 j b3 with ⟨o,alignedPay⟩|⟨⟨o,c1⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q2 8 u2 u0 erz s ezr o j y3 y m t b1 n x l;exact p17 Q2 9 b1 erz u0 u2 s u8 ezr j ut y m t u1 n x l;rcases alignedPay with b1|⟨b1,c4⟩;exact p17 Q2 10 c1 u0 u2 s ezr erz j un y m t b1 n x l;exact p17 Q2 11 u8 c4 erz s ezr u1 u0 j un y m t u2 n x l;exact p17 Q2 12 d o erz s ezr u2 u0 j un y m t n x l;rcases alignedPay with b1|b1;exact p17 Q2 13 o u2 u0 erz s ezr d j un y m t b1 n x l;exact p17 Q2 14 b1 erz u0 u1 s ezr u8 j un y m t u2 n x l;rcases alignedPay with b1|b1;exact p17 Q2 15 o u2 d u0 s ezr erz j un y m t b1 n x l;exact p17 Q2 16 b1 erz u8 u0 s ezr u1 j ut y m t u2 n x l;rcases h.zero67 with o|o|o|⟨o,c1⟩|o|o|o;exact vd1 QJ 0 o j;exact vd3 Qm 0 b3 o;exact p17 Q2 17 av erz u0 ezr s a6 o j ut y m t n x l;exact p17 Q2 18 re u0 o a6 erz s a8 u6 j ut y m t n x l;exact p17 Q2 19 d o erz u0 s un ezr j u2 y m t n x l;exact p17 Q2 20 o a6 erz u2 re s a8 d j ut y m t n x l;exact p17 Q2 21 o a6 re erz u2 s a8 b7 j ut y m t n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       exact p17 Q2 22 d vr ez erz s u6 u1 j ut y m t c0 n x l
     ·exact p17 Q2 23 d ut ez ezr erz s b7 u0 j y m t n x l
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd8 QU 0 h.so v8 u0 a6 u1 h.b0 az y3 l;exact vd1 QJ 0 a6 j;rcases h.alignedZero73 j b3 with ⟨o,alignedPay⟩|⟨⟨o,c1⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q2 24 j u0 ezr s v8 o erz u2 y m t b1 n x l;exact p17 Q2 25 u8 b1 u2 ezr s u0 u1 j ut y m t erz n x l;rcases alignedPay with b1|⟨b1,c4⟩;exact p17 Q2 26 c1 erz u0 s u2 ezr j un y m t b1 n x l;exact p17 Q2 27 c4 erz u8 u0 s u2 ezr j un y m t u1 n x l;exact p17 Q2 28 d o u0 u1 s erz u2 a8 j ut y m t n x l;rcases alignedPay with b1|b1;exact p17 Q2 29 o u2 u0 erz s ezr d j un y m t b1 n x l;exact p17 Q2 30 b1 u1 re u2 s erz u8 a8 j ut y m t n x l;rcases alignedPay with b1|b1;exact p17 Q2 31 o u2 d u0 s ezr erz j un y m t b1 n x l;exact p17 Q9 0 b1 u1 u8 u0 s erz u2 a8 j ut y m t n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd7 Q0q 0 vw vr u1 b7 a8 u0 a6 l;exact vd1 QJ 0 a6 j;rcases h.zero67 with o|o|o|⟨o,c1⟩|o|o|o;exact vd1 QJ 0 o j;exact vd3 Qm 1 o b3;exact p17 Q9 1 d u6 a8 ezr s vr o un j y m t c0 n x l;exact p17 Q9 2 d c1 u0 ez s vr u6 uv j y m t c0 n x l;exact p17 Q9 3 d o ez vr s u6 u1 uv j y m t c0 n x l;exact p17 Q9 4 o vr ez u1 s u6 d uv j y m t c0 n x l;exact p17 Q9 5 o d ez s u6 u1 c0 uv j y m t vr n x l
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.alignedZero73 j b3 with ⟨a6,alignedPay⟩|⟨⟨a6,c2⟩,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q9 6 a6 u0 erz ezr s j v8 u2 y m t o n x l;exact p17 Q9 7 u8 o u0 s u2 u1 ezr j ut y m t erz n x l;rcases alignedPay with o|⟨o,c1⟩;exact p17 Q2 10 c2 u0 u2 s ezr erz j un y m t o n x l;exact p17 Q9 8 c1 u0 u8 u2 s ezr erz j un y m t u1 n x l;exact p17 Q9 9 d a6 a8 u1 s erz u2 j ut y m t u0 n x l;rcases alignedPay with o|o;exact p17 Q9 10 a6 erz u0 u2 s ezr d j un y m t o n x l;exact p17 Q9 11 o u2 a8 u1 s erz u8 j ut y m t re n x l;rcases alignedPay with o|o;exact p17 Q9 12 a6 u0 d u2 s ezr erz j un y m t o n x l;exact p17 Q9 13 o a8 u8 u1 s erz u2 j ut y m t u0 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       exact p17 Q9 14 d erz ut vr u1 s u6 j ez y m t c0 n x l
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩;exact p17 Q9 15 v8 y3 az u2 s erz u1 v2 ezr b3 y m t b5 w1 l;exact p17 Q9 16 u8 ez ezr u1 s b3 uv u6 rb y m t j b5 x l;exact p17 Q9 17 erz u0 u1 s ezr u2 j ut d y m t u8 b5 x l;exact p17 Q9 18 ezr ez erz s u6 j un u0 d y m t u8 b5 x l;exact p17 Q9 19 ut ez ezr erz s b7 u0 j d y m t b5 x l;exact p17 Q9 20 rb ez ezr u1 s u8 un j d y m t u6 b5 x l;exact p17 Q9 21 erz ez ezr u1 s u8 un j d y m t u6 b5 x l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩|⟨a2,n,b5⟩;exact p16 Qt 8 v8 ezr s erz u1 um v2 rb y m b2 ez n x l;exact p16 Qt 9 v8 ezr s erz u1 um v2 rb y m b2 ez b5 x l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩|⟨j,b3,b7,d⟩;exact p17 Q9 22 b3 v8 y3 az u2 s erz u1 v2 ezr y m t n w1 l;exact p17 Q9 23 rb u8 ez ezr u1 s b3 uv u6 y m t j n x l;exact p17 Q9 24 d erz u0 u1 s ezr u2 j ut y m t u8 n x l;exact p17 Q9 25 d ezr ez erz s u6 j un u0 y m t u8 n x l;exact p17 Q9 26 d ut ez ezr erz s b7 u0 j y m t n x l;exact p17 Q9 27 d rb ez ezr u1 s u8 un j y m t u6 n x l;exact p17 Q9 28 d erz ez ezr u1 s u8 un j y m t u6 n x l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n⟩
    ·exact p16 Qt 10 rb v8 ezr s erz u1 um v2 y m t ez n x l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,t,b2⟩|⟨a7,t,b2⟩|⟨a7,t⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5⟩|⟨a2,n,b5⟩|⟨a2,n⟩;exact p16 Qt 11 ez kwz s u6 kz v4 uv v2 y m b2 uk b5 x l;exact p16 Qt 12 ez kwz s u6 kz v4 uv v2 y m b2 uk b5 x l;exact vd3 Qm 2 a7 a2
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5⟩|⟨a2,n,b5⟩|⟨a2,n⟩;exact p16 Qt 13 ez kwz s u6 kz v4 uv v2 y m b2 uk b5 x l;exact p16 Qt 14 ez kwz s u6 kz v4 uv v2 y m b2 uk b5 x l;exact vd3 Qm 2 a7 a2
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,n,b5⟩|⟨a2,n,b5⟩|⟨a2,n⟩;exact vd3 Qm 2 a2 a7;exact vd3 Qm 2 a2 a7;exact p16 Qt 15 ez kwz s u6 kz v4 uv v2 y m t uk n x a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hc
  have u0:=h.q.hL
  have u1:=h.pay.pos
  have u3:=h.q.he.1
  have u4:=h.q.he.2
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c6⟩|⟨m,s,c6⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Q9 29 o t ie u4 d uk u1 y u0 s l uv jetCost x hg;exact p18 Qa 0 m t ie h.so h.q.ha d h.b0 u3 o u1 av y u0 s l jetCost x hg;rcases hf with t|t;exact p17 Q9 30 h.so j ie o d h.b0 t u1 uv y u0 s n u3 jetCost x hg;exact p18 Qa 1 h.so m ie u3 o d h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qm 3 m j;exact vd3 Qm 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qm 5 m j;rcases hf with t|t;exact p17 Q9 31 h.so m o d h.b0 ie t u1 uv y u0 s n u3 jetCost x hg;exact p18 Qa 2 h.so m ie u3 o d h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qm 6 m j;exact vd3 Qm 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qm 8 j m;exact vd3 Qm 9 l m;exact p17 Qp 0 u1 h.so ie her d h.b0 u3 cm o y l c6 n um jetCost x m;exact p18 Qa 3 hw u5 ie her d av cm o uv y u0 c6 l u4 jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qm 10 j m;exact vd3 Qm 11 l m;exact vd3 Qm 12 j m;exact p18 Qa 4 hw u5 ie av her d y cm uv o u0 c6 l u4 jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qm 13 j m;exact vd3 Qm 14 l m;exact vd3 Qm 15 j m;exact p18 Qa 5 hw u5 ie av her d uv cm o y u0 s l u4 jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have o:=h.q.he.1
  have u0:=h.q.hc
  have u7:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d,a1⟩:=mixCell
    obtain ⟨j,a5⟩:=jetCell
    rcases nu with l|l;exact p19 Q03 0 hk o h.so u7 l u0 h.b0 ie s x av n j wax1 a1 a5 lmu m hg;exact p18 Qa 6 h.so hk s l u0 h.b0 ie x uv n j wax1 a1 o a5 lmu m hg
   ·obtain ⟨d,a1,b2,b9⟩:=mixCell
    obtain ⟨j,a5,b5,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q03 1 hk o h.so u7 l u0 h.b0 ie s x av n wax3 j hg b9 b6 m wax1;exact p18 Qa 7 h.so hk s l u0 h.b0 ie x uv n wax3 j hg b9 o b6 m wax1
   ·obtain ⟨d,a1,b2,b9⟩:=mixCell
    obtain ⟨j,a5,b5,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q03 2 hk o h.so u7 j u0 h.b0 ie s x av n hg l b9 b6 lmu m wax3;exact p18 Qa 8 h.so hk s j u0 h.b0 ie x uv n hg l b9 o b6 lmu m wax3
   ·obtain ⟨d,a1,b2⟩:=mixCell
    obtain ⟨j,a5,b5⟩:=jetCell
    rcases nu with l|l
    ·exact p19 Q03 3 hk re h.so uk l u0 h.b0 ie s x av n b5 cm b2 h.q.hr lmu m wax2
    ·have a8:=l
     have a6:=l
     rcases splitGap53 h.modT (by decide) (0) with a4|a4;exact p17 Qp 1 h.so hk s u0 h.b0 o ie x ur a4 b5 cm b2 wax0 rv m wax2;exact p17 Qp 2 hk h.q.hs o a4 s u0 ie x n ur b5 cm b2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d|d;rcases nu with j|j;exact p21 Q0b 0 hk o h.so u7 d s h.b0 ie cm x av n y2 hL y lmu2 j y3 m g0x0;exact p21 Q0b 1 cm hk j u7 d h.so h.b0 o ie s n y x h.q.hr lmu2 y2 av y3 m g0x0;rcases nu with j|j;exact p21 Q0b 2 cm hk d u7 j h.so h.b0 o ie s n y2 x lmu h.q.hr y av y3 m g0x0;exact p20 Q0r 0 h.so hk s d ie h.b0 o cm x n y2 rv y lmu2 j ur y3 m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hi
  have d:=h.q.hL
  have u1:=h.q.hc
  have u2:=h.pay.pos
  have u3:=h.q.he.1
  have v0:=h.q.hv.1
  have v5:=h.q.ha
  have v8:=h.q.hp
  have v9:=h.q.hv.2
  have y1:=high.w2
  have w3:=h.q.he.2
  have w8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have o : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u9 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QU 1 hw m h.b0 v9 v0 h.so v5 wax0 hg
   ·exact vd8 QU 2 v0 v5 v9 wax0 h.b0 hw h.so m hg
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain ⟨a2,a5,b5⟩:=jetCell
    exact p18 Qa 9 hw v0 u9 av ie h.so u1 h.b0 v5 hg m u2 wax1 wax2 b2 b5 o wax0
   ·obtain ⟨a7,a1⟩:=mixCell
    obtain ⟨a2,a5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 v8 (by decide) (230) with x|x;rcases step53 r (460) with l|l;exact vd8 QU 3 h.so m v9 v0 v5 l h.b0 hg wax0;exact p18 Qa 10 x u2 j av v9 u1 h.b0 wax0 la hg m h.so d wax1 a1 a5 o l;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;exact p17 Qp 3 x l h.so n cm u1 h.b0 wax0 u2 u3 j d wax1 a1 a5 o ie;rcases step53 r (462) with s|s;exact vd9 QK 0 s h.so m x c5 v0 h.b0 wax0 hg ie;rcases splitGap53 v8 (by decide) (231) with t|t;exact p17 Qp 4 cm uv c2 s u2 u1 h.b0 wax0 h.so n j d wax1 a1 t a5 o;exact p17 Qp 5 u3 t cm c2 n u1 h.b0 wax0 uv h.so j d wax1 a1 u2 a5 o;rcases splitGap53 v8 (by decide) (230) with x|x;rcases step53 r (460) with l|l;exact vd8 QU 4 m v9 v5 l h.b0 hg h.so v0 wax0;exact p18 Qa 11 j u2 un u9 v9 u1 h.b0 wax0 la hg m x d wax1 a1 a5 av l;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;exact p17 Qp 6 j h.so n u9 u1 h.b0 wax0 u2 u3 x d wax1 a1 l a5 cm ie;exact p18 Qa 12 u3 h.so m c5 j u1 h.b0 wax0 hg l uv d wax1 a1 u9 a5 u2 n
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    obtain ⟨a2,a5,b5,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (409) with x|x;exact p18 Qa 13 h.b0 m v0 v5 h.so u1 ie u2 hg x av j wax1 wax3 b9 b6 o wax0;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;rcases h.vCases with s|⟨s,c1,c8,d3,d7,e6⟩;rcases step53 k (307) with t|t;exact p17 Qp 7 h.b0 v0 l t x u1 ie cm h.so u2 j wax1 wax3 b9 b6 o wax0;exact p17 Qp 8 u3 x n t l u1 s cm u2 j wax1 wax3 b9 b6 o wax0;exact p18 Qa 14 ie h.so n l c1 u2 u1 h.b0 s hg m j wax1 wax3 b9 b6 o wax0;rcases step53 r (411) with s|s;exact p18 Qa 15 ie h.so um c5 v0 u1 h.b0 u2 hg s m j wax1 wax3 b9 b6 o wax0;exact p17 Qp 9 s u3 c2 h.so u1 h.b0 n cm uv j wax1 wax3 b9 u2 b6 o wax0;rcases step53 r (409) with x|x;exact p18 Qa 16 h.b0 m v0 v5 h.so u1 j u2 hg u9 av ie wax1 wax3 b9 b6 x wax0;rcases h.vCases with l|⟨l,c2,c5,d1,d2,e3⟩;rcases h.uCases with s|⟨s,c1,c8,d3,d7⟩;rcases step53 k (307) with t|t;exact p17 Qp 10 h.b0 u9 s t x u1 ie cm h.so j u2 wax1 wax3 b9 b6 v0 wax0;exact p17 Qp 11 u9 x n t s u1 l cm j u2 wax1 wax3 b9 b6 u3 wax0;exact p18 Qa 17 h.so j um c8 u1 h.b0 l n hg m u2 wax1 wax3 b9 u9 b6 u3 wax0;exact vd2 Q0i 0 un j d2
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain ⟨a2,a5,b5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (358) with x|x;rcases splitGap53 v8 (by decide) (178) with l|l;exact vd9 QK 1 v9 v0 h.so w3 v5 m h.b0 hg l wax0;exact vd9 QK 2 v0 m l hg v5 h.so x ie h.b0 wax0;rcases h.uCases with l|⟨l,c2,c5,d1,d2⟩;rcases h.vCases with s|⟨s,c1,c8,d3,d7,e6⟩;rcases splitGap53 v8 (by decide) (179) with t|t;exact p17 Qp 12 n u2 l cm u1 h.b0 s t x h.so j d wax2 b2 b5 o wax0;rcases step53 k (333) with b8|b8;exact p17 Qp 13 b8 cm l u2 u1 h.b0 t h.so ie j d wax2 b2 v0 b5 o wax0;exact p17 Qp 14 cm t u2 n u1 s u3 l j d wax2 b2 b8 b5 o wax0;rcases splitGap53 v8 (by decide) (179) with t|t;exact vd6 Q0j 0 w3 m c1 t d3 hg wax0;exact p18 Qa 18 m w8 uv t n g0x0 s ie cm j d wax2 b2 c1 b5 o wax0;rcases step53 k (333) with s|s;rcases step53 e (0) with t|t;exact vd9 QK 3 m t v0 s h.so h.b0 c5 ie hg wax0;rcases splitGap53 v8 (by decide) (179) with b8|b8;exact vd9 QK 4 m w3 h.b0 b8 v0 h.so c5 v9 hg wax0;exact p17 Qp 15 s cm v0 t u1 h.so h.b0 b8 uv u2 j d wax2 b2 b5 o wax0;rcases h.fix with t|⟨t,c4,d6⟩;exact vd1 QJ 0 c2 t;rcases step53 r (360) with b8|b8;exact vd5 Q0s 0 c5 b8 m s hg wax0;rcases splitGap53 v8 (by decide) (180) with e0|e0;exact p18 Qa 19 d6 b8 s m n cm u1 e0 c4 uv wax0 d wax2 b2 u9 b5 j;exact p18 Qa 20 d6 n m e0 ie u1 u3 cm uv u9 d wax2 b2 s b5 j wax0;rcases step53 r (358) with x|x;rcases splitGap53 v8 (by decide) (178) with l|l;exact vd9 QK 5 v9 h.so w3 v5 m h.b0 hg l v0 wax0;exact vd9 QK 6 v0 m l hg v5 x ie h.b0 h.so wax0;rcases h.vCases with l|⟨l,c2,c5,d1,d2,e3⟩;rcases h.uCases with s|⟨s,c1,c8,d3,d7⟩;rcases splitGap53 v8 (by decide) (179) with t|t;exact p17 Qp 16 n u2 h.so u9 u1 h.b0 l t j s x d wax2 b2 b5 cm wax0;rcases step53 k (333) with b8|b8;exact p17 Qp 17 b8 u9 s u2 u1 h.b0 t h.so j ie d wax2 b2 v0 b5 cm wax0;exact p17 Qp 18 cm t u2 n u1 l u9 j s u3 d wax2 b2 b8 b5 wax0;rcases step53 k (333) with t|t;exact p18 Qa 21 m ie j h.b0 v0 t u1 h.so c8 um u2 d wax2 b2 u9 b5 hg wax0;exact p18 Qa 22 m j t c8 u1 l n hg um u2 d wax2 b2 u9 b5 u3 wax0;exact vd2 Q0i 1 j un d2
   ·obtain ⟨a7,a1,b2,_⟩:=mixCell
    obtain ⟨a2,a5,b5,_⟩:=jetCell
    rcases h.mains60 high with ⟨j,b3⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4,c9⟩|⟨j,b3,b7,b4,c9⟩;exact p18 Qa 23 b3 av u3 y1 lm g0x0 ie cm m u9 n wax1 wax2 b2 b5 w8 wax0;rcases splitGap53 v8 (by decide) (170) with x|x;exact p18 Qa 24 b4 av v9 b3 lm u1 hg w3 j un wax1 wax2 b2 x b5 o wax0;rcases h.vCases with l|⟨l,c2,c5,d1,d2,e3⟩;rcases step53 p (1679) with s|s;exact p18 Qa 25 b4 ie l s m g0x0 b3 cm j ut wax1 wax2 b2 x b5 o wax0;exact p18 Qa 26 m u3 l x g0x0 cm s n j ut wax1 wax2 b2 b3 b5 o wax0;exact p18 Qa 27 b4 n y1 l m g0x0 ie cm uv j wax1 wax2 b2 c2 b5 o wax0;rcases h.vCases with x|⟨x,c0,c7,c3,d5,e1⟩;exact p18 Qa 28 b4 cm v5 lm g0x0 n b3 x j ut wax1 wax2 b2 m b5 o wax0;exact vd6 Q0j 1 n b7 y1 w3 x c0;exact p18 Qa 29 b4 n u3 m lm g0x0 b3 cm j ut wax1 wax2 b2 ie b5 o wax0;exact p18 Qa 30 b4 u3 cm b3 m g0x0 n lm j ut wax1 wax2 b2 ie b5 o wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a7,a1⟩:=mixCell
     obtain ⟨a2,a5⟩:=jetCell
     rcases h.mains60 high with ⟨j,b3⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4,c9⟩|⟨j,b3,b7,b4,c9⟩;exact p18 Qa 31 b3 av u3 y1 ie g0x0 lm cm m u9 n d y7 a1 a5 w8 wax0;exact p18 QA 0 b4 m n b3 u3 g0x0 cm ie j ut d y7 a1 y1 a5 o wax0;exact p18 QA 1 b4 n cm high.w5 y1 g0x0 ie lm j ut d y7 a1 m a5 o wax0;exact p18 QA 2 b4 n u3 m lm g0x0 b3 cm j ut d y7 a1 ie a5 o wax0;exact p18 QA 3 b4 n cm b3 u3 g0x0 m lm j ut d y7 a1 ie a5 o wax0
    ·obtain ⟨a7,a1⟩:=mixCell
     obtain ⟨a2,a5⟩:=jetCell
     rcases h.mains60 high with ⟨j,b3⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4,c9⟩|⟨j,b3,b7,b4,c9⟩;exact p18 QA 4 b3 av u3 y1 ie g0x0 cm m lm u9 n d wax1 a1 a5 w8 ge8;exact p18 QA 5 b4 m ie b3 u3 g0x0 cm n y1 j ut d wax1 a1 a5 o ge8;exact p18 QA 6 b4 ie cm high.w5 n g0x0 y1 lm j ut d wax1 a1 m a5 o ge8;exact p18 QA 7 b4 lm u3 m b3 g0x0 n cm j ut d wax1 a1 ie a5 o ge8;exact p18 QA 8 b4 n cm b3 u3 g0x0 m lm j ut d wax1 a1 ie a5 o ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 QA 9 av m u3 g0x1 n lm h.b0 ie h.so u2 u9 un d y y2 y3 o g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 QA 10 av g0x1 u3 n lm m h.b0 ie h.so u2 u9 un d y y2 y3 o g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 QA 11 av m u3 n g0x1 lm h.b0 ie h.so u2 u9 un d y y2 y3 o g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G1024Psi73psidx428a0n0R:JRulesB72 .d .psi 1024 ⟨26443577954621139968,26443577954621139968,-41688030879039714304,7205135687916216824,17833965222114262536,-25039100910030479360,-3814939807791378952,0,22302713175530368532,41688030879039714304,582367968180641792,-6296826438808934912,-11151356587765184266,544445247684809674,1077068777129468216,372844808731503672,0⟩ 953734951947844738 1068670682865979:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have u2:=h.q.he.1
  have u3:=h.q.hi
  have u4:=h.q.hv.2
  have u6:=h.q.hr
  have u8:=h.q.hv.1
  have v0:=h.limit
  have v5:=h.pay.pos
  have v7:=hz.hw
  have y1:=h.q.he.2
  have w4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 1024≤z∨4*(k-r+w)≤ -3*1024∨(4*(k-r+w)= -2*1024∧4*1024≤yJ∧-4*1024≤yW)∨(4*(k-r+w)= -1024∧2*1024≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m,a9,c6,d4⟩|⟨m,a9⟩|⟨m,a9⟩|⟨m,a9⟩|⟨m,a9⟩
  ·have mixZ:=pickZero73_0 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n,b2,b9⟩|⟨a7,n,b2,b9,d9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l,b5,b6⟩|⟨a2,l,b5,b6,d0⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p17 Qn 0 m re erz ezr s u3 v5 j u8 h.cz a9 c6 b9 b6 t;exact p17 Qn 1 m re erz ezr s u3 v5 v4 un h.cz a9 c6 b9 b6 j;exact p17 Qn 2 m re erz ezr s u3 v5 v4 un a9 c6 b9 d0 t b6
   ·have jetCostZ:=pickZero73_0 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l,b5,b6⟩|⟨a2,l,b5,b6,d0⟩;exact p17 Qn 3 m re erz ezr s u3 v5 v4 un a9 c6 d9 b6 t b9;exact p17 Qn 4 m re erz ezr s u3 v5 v4 un a9 c6 d9 d0 t b9
  ·have mixZ:=pickZero73_1 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩|⟨a7,n,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l⟩|⟨a2,l,b5⟩
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩
     ·exact p18 Q3 0 b3 v7 u8 az u6 s erz u4 v4 ezr h.cz x y n l w4 m
     ·exact p18 Q3 1 rb v0 ez ezr u4 s b3 j ut h.cz x y n u3 l t m
     ·rcases h.zero67plus with a8|a8|a8|a8|⟨a8,c0⟩|a8|a8|a8;exact vd1 QE 0 a8 j;exact vd3 Qi 0 b3 a8;exact p18 Q3 2 b4 ezr u2 erz s v7 b7 j un h.cz x y n a8 l t m;exact p18 Q3 3 a8 erz u4 s v7 u6 u2 j ut h.cz x y n v0 l t m;exact p18 Q3 4 a8 un u4 s ezr v0 c0 j erz h.cz x y n u2 l t m;exact p18 Q3 5 a8 ut u8 ezr j s erz u2 b7 h.cz x y n u4 l t m;exact p18 Q3 6 a8 u4 u8 un s u2 erz ezr j h.cz x y n v0 l t m;exact p18 Q3 7 a8 u4 v0 erz u8 s u2 un j h.cz x y n ezr l t m
     ·rcases h.zero66 with a8|a8|a8|a8
      ·exact vd1 QE 0 a8 j
      ·exact vd3 Qi 0 b3 a8
      ·rcases h.vCases with a6|⟨a6,c2,c5,d1,d2,e3⟩
       ·rcases h.alignedZero73 j b3 with ⟨d,alignedPay⟩|⟨⟨d,c1⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p18 Q3 8 b4 u6 u2 erz s ezr d j u8 h.cz x y n o l t m;exact p18 Q3 9 o erz u2 u6 s v0 u8 j ut h.cz x y n u4 l t m;rcases alignedPay with o|⟨o,c4⟩;exact p18 Q3 10 b4 c1 u2 u6 s ezr erz j u8 h.cz x y n o l t m;exact p18 Q3 11 v0 c4 erz s ezr u4 u2 j ut h.cz x y n u6 l t m;exact p18 Q3 12 b4 d erz s ezr u6 u2 j ut h.cz x y n u4 l t m;rcases alignedPay with o|o;exact p18 Q3 13 d u6 u2 erz s ezr b4 j un h.cz x y n o l t m;exact p18 Q3 14 o erz u2 u4 s ezr v0 j ut h.cz x y n u6 l t m;rcases alignedPay with o|o;exact p18 Q3 15 d u6 b4 u2 s ezr erz j u8 h.cz x y n o l t m;exact p18 Q3 16 o erz v0 u2 s u8 u4 j ut h.cz x y n u6 l t m
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
        exact p18 Q3 17 b4 vr ez erz s u3 u4 j ut h.cz x y n c2 l t m
      ·exact p18 Q3 18 b4 a8 erz ezr s u3 j un y1 h.cz x y n ez l t m
     ·exact p18 Q3 19 b4 u4 u8 erz s b7 ez j ut h.cz x y n u6 l t m
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd8 QL 0 h.so v7 u2 a6 u4 h.b0 az u8 m;exact vd1 QE 0 a6 j;rcases h.alignedZero73 j b3 with ⟨d,alignedPay⟩|⟨⟨d,c1⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p18 Q3 20 b4 j u2 ezr s v7 d erz u6 h.cz x y n o l t m;exact p18 Q3 21 v0 o ez u8 s u2 u6 j ut h.cz x y n erz l t m;rcases alignedPay with o|⟨o,c4⟩;exact p18 Q3 22 c1 erz d u2 s u6 ezr j u8 h.cz x y n o l t m;exact p18 Q3 23 c4 erz u6 u2 s v0 ezr j u8 h.cz x y n u4 l t m;exact p18 Q3 24 b4 d u2 u4 s erz u6 u8 j ut h.cz x y n l t m;rcases alignedPay with o|o;exact p18 Q3 25 d u6 u2 erz s ezr b4 j un h.cz x y n o l t m;exact p18 Q3 26 o u6 u2 u4 s erz v0 ezr j ut h.cz x y n l t m;rcases alignedPay with o|o;exact p18 Q3 27 d u6 b4 u2 s ezr erz j u8 h.cz x y n o l t m;exact p18 Q3 28 o u6 v0 u2 s erz u4 v7 j ut h.cz x y n l t m
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd7 Q0c 0 vw u2 vr u4 b7 a8 a6 m;exact vd1 QE 0 a6 j;rcases h.zero67 with d|d|d|⟨d,c1⟩|d|d|d;exact vd1 QE 0 d j;exact vd3 Qi 1 d b3;exact p18 Q3 29 b4 u3 ezr a8 s vr d un j h.cz x y n c0 l t m;exact p18 Q3 30 b4 c1 u2 ez s vr u3 uv j h.cz x y n c0 l t m;exact p18 Q3 31 b4 d ez vr s u3 u4 uv j h.cz x y n c0 l t m;exact p18 Q4 0 d vr ez u4 s u3 b4 uv j h.cz x y n c0 l t m;exact p18 Q4 1 d b4 ez s u3 u2 c0 uv j h.cz x y n vr l t m
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.noGPay with a6|⟨a6,c2⟩|a6;exact vd8 QL 0 h.so v7 u2 a6 u4 h.b0 az u8 m;exact vd1 QE 0 a6 j;rcases h.alignedZero73 j b3 with ⟨d,alignedPay⟩|⟨⟨d,c1⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p18 Q4 2 b4 j u2 ezr s d erz u6 v7 h.cz x y n o l t m;exact p18 Q3 21 v0 o ez u8 s u2 u6 j ut h.cz x y n erz l t m;rcases alignedPay with o|⟨o,c4⟩;exact p18 Q4 3 b4 c1 u2 u6 s ezr erz j u8 h.cz x y n o l t m;exact p18 Q4 4 c4 u2 u6 v0 s ezr erz j u8 h.cz x y n u4 l t m;exact p18 Q4 5 b4 d v7 u6 s erz u4 j ut h.cz x y n u2 l t m;rcases alignedPay with o|o;exact p18 Q4 6 d erz u2 u6 s ezr b4 j un h.cz x y n o l t m;exact p18 Q4 7 o u4 ezr u6 s erz v0 j ut h.cz x y n u2 l t m;rcases alignedPay with o|o;exact p18 Q4 8 d u2 b4 u6 s ezr erz j u8 h.cz x y n o l t m;exact p18 Q4 9 o v7 v0 u6 s erz u4 j ut h.cz x y n u2 l t m
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       exact p18 Q4 10 b4 rb ez vr u4 s u3 j ut h.cz x y n c0 l t m
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩;exact p18 Q4 11 l v7 u8 az u6 s erz u4 v4 ezr b3 x y n b5 w4 m;exact p18 Q4 12 l v0 ez ezr u4 s b3 j ut rb x y n u3 b5 t m;exact p18 Q4 13 l erz u8 u4 s v7 u6 j ut b4 x y n v0 b5 t m;exact p18 Q4 14 l ezr ez erz s u3 j un y1 b4 x y n v0 b5 t m;exact p18 Q4 15 l u4 u8 erz s b7 ez j ut b4 x y n u6 b5 t m;exact p18 Q4 16 l rb ez ezr j s v0 uv u2 b4 x y n u3 b5 t m;exact p18 Q4 17 l rb ez ezr j s v0 un u2 b4 x y n u3 b5 t m
   ·have jetCostZ:=pickZero73_1 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l⟩|⟨a2,l,b5⟩;exact p17 Qn 5 n v7 ezr s uv u4 um v4 rb x y b2 ez l t m;exact p17 Qn 6 n v7 ezr s uv u4 um v4 rb x y b2 ez b5 t m
  ·have mixZ:=pickZero73_2 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩
   ·have jetCostZ:=pickZero73_2 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l⟩
    ·rcases h.zeros60 with ⟨j,b3⟩|⟨j,b3⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩|⟨j,b3,b7,b4⟩;exact p18 Q4 18 b3 v7 u8 az u6 s erz u4 v4 ezr h.cz x y n l w4 m;exact p18 Q4 19 rb v0 ez ezr u4 s b3 j ut h.cz x y n u3 l t m;exact p18 Q4 20 b4 erz u8 u4 s v7 u6 j ut h.cz x y n v0 l t m;exact p18 Q4 21 b4 ezr ez erz s u3 j un y1 h.cz x y n v0 l t m;exact p18 Q4 22 b4 u4 u8 erz s b7 ez j ut h.cz x y n u6 l t m;exact p18 Q4 23 b4 rb ez ezr j s v0 uv u2 h.cz x y n u3 l t m;exact p18 Q4 24 b4 rb ez ezr j s v0 un u2 h.cz x y n u3 l t m
  ·have mixZ:=pickZero73_3 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩
   ·have jetCostZ:=pickZero73_3 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l⟩
    ·exact p17 Qn 7 rb v7 ezr s uv u4 um v4 h.cz x y n ez l t m
  ·have mixZ:=pickZero73_4 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n,b2⟩|⟨a7,n,b2⟩|⟨a7,n⟩
   ·have jetCostZ:=pickZero73_4 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l,b5⟩|⟨a2,l,b5⟩|⟨a2,l⟩;exact p17 Qn 8 ez kwz s u3 uk v5 uv v4 h.cz x n b2 kz b5 t m;exact p17 Qn 9 l ez kwz s u3 uk v5 uv v4 x n b2 kz b5 t m;exact vd3 Qi 2 a7 a2
   ·have jetCostZ:=pickZero73_4 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l,b5⟩|⟨a2,l,b5⟩|⟨a2,l⟩;exact p17 Qn 10 n ez kwz s u3 uk v5 uv v4 x l b2 kz b5 t m;exact p17 Qn 11 n ez kwz s u3 uk v5 uv v4 x y b2 kz b5 t m;exact vd3 Qi 2 a7 a2
   ·have jetCostZ:=pickZero73_4 (by decide) m jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a2,l,b5⟩|⟨a2,l,b5⟩|⟨a2,l⟩
    ·exact vd3 Qi 2 a2 a7
    ·exact vd3 Qi 2 a2 a7
    ·rcases cashZ with j|j|⟨j,b3,b7⟩|⟨j,b3⟩|j
     ·rcases h.vCases with a8|⟨a8,c0,c7,c3,d5,e1⟩
      ·rcases h.fix with a6|⟨a6,c2,c5⟩;rcases splitGap53 h.q.hp (by decide) (255) with d|d;exact vd6 QV 0 kwz d u8 ez a7;rcases splitMultiple53 hb0 (by decide) (-3) with o|o;exact p17 Qn 12 y1 j ut s u3 h.q.hK v5 a6 a8 kwz x y n l t o;rcases h.zeros60 with ⟨b8,d8⟩|⟨b8,d8⟩|⟨b8,d8,e7,e8⟩|⟨b8,d8,e7,e8⟩|⟨b8,d8,e7,e8⟩|⟨b8,d8,e7,e8⟩|⟨b8,d8,e7,e8⟩;exact vd1 QE 0 b8 a6;rcases splitGap53 (remAeps73 a) (by decide) (0) with e0|e0;exact p19 Qb 0 a6 ay j a8 s h.b0 h.so u3 v5 d8 ut d x y n e0 l t o;rcases step53 k (0) with e4|e4;exact p17 Qn 13 h.so e4 j a8 s h.b0 d ez v5 a6 ut x y n l t o;exact p17 Qn 14 a8 ez j u3 s e4 v5 a6 ut d x y n l t;exact p18 Q4 25 ez u3 h.so j s h.b0 e7 w4 a6 ut d8 x y n y1 l t a7;exact p18 Q4 26 e8 ez h.so j s h.b0 e7 u3 a6 ut d8 x y n y1 l t a7;exact p18 Q4 25 ez u3 h.so j s h.b0 e7 w4 a6 ut d8 x y n y1 l t a7;exact p18 Q4 27 y1 a8 h.so j s h.b0 e8 e7 a6 ut d8 x y n ez l t a7;exact p18 Q4 28 y1 u3 h.so j s h.b0 e8 e7 a6 ut d8 x y n ez l t a7;rcases h.uCases with d|⟨d,c1,c8,d3,d7⟩;rcases splitGap53 h.q.hp (by decide) (255) with o|o;exact vd6 QV 1 kwz u8 o ez a7;rcases splitGap53 h.modT (by decide) (0) with b8|b8;exact vd2 Q0d 0 a6 d b8;rcases splitMultiple53 hb0 (by decide) (-3) with e0|e0;exact p17 Qn 15 a8 y1 j s u3 b8 v5 v4 kwz x y n h.q.hK l un e0;exact p17 Qn 16 b8 un j a8 s h.b0 h.so u3 v5 v4 o x y n y1 l e0;rcases h.cash67 with o|⟨o,c4⟩;exact vd1 QE 0 a6 o;rcases splitGap53 h.q.hp (by decide) (255) with b8|b8;exact vd6 QV 2 kwz u8 ez b8 a7;exact p18 Q4 29 y1 c4 b8 j u3 s d7 v4 av a8 x y n d l t a7
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       rcases h.neg hz with a6|⟨a6,c2⟩;exact p17 Qn 17 a6 ez j u3 s h.b0 h.so v5 uv d5 x y n a8 l t a7;exact p17 Qn 18 uv ez j u3 s kz c2 v5 a8 d5 x y n l t a7
     ·exact p17 Qn 19 ez kwz s u3 uk v5 uv v4 h.cz x y n kz l t j
     ·exact p17 Qn 20 ez kwz s u3 uk v5 uv v4 h.cz x y b7 kz a7 t b3
     ·exact vd3 Qi 2 j a7
     ·exact vd3 Qi 3 j a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hi
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u2:=h.q.he.1
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,a9⟩|⟨m,a9⟩|⟨m,a9,c6⟩|⟨m,a9,c6⟩|⟨m,a9⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with s|s;exact p18 Q4 30 y s ie h.q.he.2 o uk u0 x h.cz u1 d l uv jetCost t hg;exact p19 Qb 1 m s ie h.so y o h.b0 u2 av u0 x un h.cz u1 d l jetCost t hg;rcases hf with s|s;exact p18 Q4 31 h.so m ie y o h.b0 s u0 uv x h.cz u1 d n u2 jetCost t hg;exact p19 Qb 2 h.so m ie u2 y o h.b0 av s u0 x un h.cz u1 d n jetCost t hg;exact vd3 Qi 4 m j;exact vd3 Qi 5 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qi 6 m j;rcases hf with s|s;exact p18 Qx 0 h.so m y o h.b0 ie s u0 uv x h.cz u1 d n u2 jetCost t hg;exact p19 Qb 3 h.so m ie u2 y o h.b0 av s u0 x un h.cz u1 d n jetCost t hg;exact vd3 Qi 7 m j;exact vd3 Qi 8 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qi 9 j m;exact vd3 Qi 10 l m;rcases hf with s|s;exact p18 Qx 1 u0 h.so s ie y o h.b0 hg uv x h.cz l d n u2 jetCost t j;rcases splitGap53 h.modT (by decide) (0) with a0|a0;exact p19 Qb 4 u0 h.so s av ie y o h.b0 u2 hg a0 un h.cz l d n jetCost t j;exact p19 Qb 5 a0 h.so s x ie y o h.b0 u2 hg un u0 h.cz l d n jetCost av j;exact p19 Qb 6 hw u6 ie her o uv cm y av x h.cz u1 d l um jetCost t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qi 11 j m;exact vd3 Qi 12 l m;exact vd3 Qi 13 j m;exact p19 Qb 7 hw u6 ie uv her o x cm av y h.cz u1 d l um jetCost t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qi 14 j m;exact vd3 Qi 15 l m;exact vd3 Qi 16 j m;exact p19 Qb 8 hw u6 ie uv her o av cm y x h.cz u1 d l um jetCost t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have s:=h.pay.pos
  have o:=h.q.he.1
  have d:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have l : 0 ≤ max (T-2) 0:=le_max_right _ _
  have m : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a7,a1⟩:=mixCell
    obtain ⟨x,a5⟩:=jetCell
    rcases nu with j|j;exact p20 QW 0 hk o h.so h.q.ha j d h.b0 ie n s av m h.cz x hX a1 hg lmu l a5;exact p19 Qb 9 h.so hk n j d h.b0 ie s uv m h.cz x hX a1 o hg lmu l a5
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    obtain ⟨x,a5,b5,b6⟩:=jetCell
    rcases nu with j|j;exact p20 QW 1 hk o h.so h.q.ha j d h.b0 ie n s av m h.cz x b6 b9 hg xmu l wax1;exact p19 Qb 10 h.so hk n j d h.b0 ie s uv m h.cz x b6 b9 o hg xmu l wax1
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    obtain ⟨x,a5,b5,b6⟩:=jetCell
    rcases nu with j|j;exact p20 QW 2 hk o h.so h.q.ha x d h.b0 ie n s av m h.cz b6 j xmu b9 hg lmu l;exact p19 Qb 11 h.so hk n x d h.b0 ie s uv m h.cz b6 j xmu b9 o hg lmu l
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain ⟨x,a5,b5⟩:=jetCell
    rcases nu with j|j
    ·exact p20 QW 3 hk o h.so h.q.ha j d h.b0 ie n s av m h.cz h.q.hr b5 b2 xmu hg lmu l
    ·have a8:=j
     have a6:=j
     rcases splitGap53 h.modT (by decide) (0) with a4|a4
     ·rcases h.vCases with b1|⟨b1,c4,d6,e2,e9,g0⟩
      ·exact p18 Qx 2 hk h.q.hs o b1 d h.q.hr n s a4 h.cz wax1 b5 b2 wax0 ur cm l
      ·have vr:=hv b1
       exact p18 Qx 3 h.so hk uv d h.b0 n ie s b1 a4 h.cz wax1 b5 b2 wax0 rv cm l
     ·exact p18 Qx 4 hk h.q.hs o a4 n d ie s m un h.cz wax1 b5 b2 wax0 rv cm
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with a7|a7;exact p21 Q0t 0 hk o h.so h.q.ha a7 n h.b0 ie cm s av m h.cz y2 hX hL lmu2 y3 l g0x0;exact p20 QW 4 h.so hk n a7 ie h.b0 cm s uv m h.cz y2 rv xmu2 lmu2 ur y3 l g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have x:=h.q.hX
  have u0:=h.q.hL
  have u1:=h.q.hi
  have u5:=h.q.hc
  have u6:=h.pay.pos
  have u8:=h.q.hv.1
  have u9:=h.q.he.1
  have v5:=h.q.hv.2
  have v8:=h.q.ha
  have y1:=h.q.he.2
  have y4:=high.w2
  have k1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*1024∨4*(k-r+w)=3*1024∧-3*1024≤yW∨4*1024≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QL 1 hw j h.b0 v5 u8 h.so v8 wax0 hg
   ·exact vd8 QL 2 u8 v8 v5 wax0 h.b0 hw h.so j hg
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain ⟨a2,a5,b5⟩:=jetCell
    exact p19 Qb 12 hw u8 v0 av ie h.so u5 h.b0 v8 hg j u6 h.cz wax1 x b2 b5 t wax0
   ·obtain ⟨a7,a1⟩:=mixCell
    obtain ⟨a2,a5⟩:=jetCell
    rcases fresh73 with l|⟨l,s⟩|l;exact vd3 Qi 17 l wax0;rcases splitGap53 h.modT (by decide) (0) with m|m;rcases step53 r (921) with n|n;exact p19 Qb 13 ie j n v8 h.so u5 h.b0 u6 hg u8 av m h.cz u0 x s wax0 t a5;rcases h.uCases with d|⟨d,c1,c8,d3,d7⟩;rcases h.vCases with o|⟨o,c4,d6,e2,e9,g0⟩;rcases step53 k (563) with b8|b8;exact p18 Qx 5 u6 u8 h.so d b8 n u5 h.b0 ie cm m h.cz u0 x s wax0 t a5;exact p18 Qx 6 u6 n u1 m wax0 u5 b8 o cm d h.cz u0 x s ie t a5;exact p19 Qb 14 o h.so u6 d u1 wax0 u5 h.b0 c4 hg j m h.cz u0 x s ie t a5;rcases step53 r (923) with o|o;exact p19 Qb 15 u6 h.so o um ie u5 h.b0 wax0 c8 hg j m h.cz u0 x s u8 t a5;exact p18 Qx 7 cm o uv c1 u1 u5 h.b0 wax0 h.so u9 m h.cz u0 x s u6 t a5;rcases step53 r (921) with n|n;exact p19 Qb 16 m j v0 v8 h.so u5 h.b0 u6 hg u8 un ie h.cz u0 x s wax0 n a5;rcases h.vCases with d|⟨d,c1,c8,d3,d7,e6⟩;rcases step53 k (563) with o|o;exact p18 Qx 8 m v0 h.so un o n u5 h.b0 ie cm u6 h.cz u0 x s wax0 u8 a5;exact p18 Qx 9 m n u1 o wax0 u5 un d cm v0 h.cz u0 x s ie u6 a5;exact vd2 Q0d 1 m un d7;exact vd3 Qi 18 wax0 l
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    obtain ⟨a2,a5,b5,b6⟩:=jetCell
    exact p19 Qb 17 h.b0 j h.so u9 u1 u5 ie u6 b6 av v0 un h.cz wax1 wax2 b9 hg t wax0
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    obtain ⟨a2,a5,b5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases splitGap53 h.q.hp (by decide) (358) with m|m;rcases step53 r (716) with n|n;exact vd8 QL 3 u8 n v5 v8 j h.b0 hg h.so wax0;rcases h.vCases with d|⟨d,c1,c8,d3,d7,e6⟩;rcases h.uCases with o|⟨o,c4,d6,e2,e9⟩;exact p19 Qb 18 n j u6 o la u5 h.b0 d m hg av l h.cz u0 wax1 b2 b5 t wax0;exact vd9 Q0e 0 j h.so d6 m h.b0 u8 v5 hg y1 wax0;exact vd6 QV 3 y1 j c1 m d3 hg wax0;rcases h.uCases with n|⟨n,c2,c5,d1,d2⟩;exact p18 Qx 10 cm u5 ie h.b0 m u6 u9 u1 h.so l h.cz u0 wax1 b2 n b5 t wax0;rcases step53 r (718) with d|d;exact vd9 Q0e 1 j h.so hg c5 h.b0 m d u8 ie wax0;rcases splitGap53 h.q.hp (by decide) (359) with o|o;exact p18 Qx 11 u1 h.so d u5 h.b0 u6 cm uv c2 l h.cz u0 wax1 b2 o b5 t wax0;exact p18 Qx 12 o c2 u9 u5 h.b0 cm h.so u1 uv l h.cz u0 wax1 b2 u6 b5 t wax0;rcases splitGap53 h.q.hp (by decide) (358) with m|m;rcases step53 r (716) with n|n;exact vd8 QL 4 n v5 v8 j h.b0 hg h.so u8 wax0;exact p19 Qb 19 la j n v0 av u5 h.b0 v5 hg l un u6 h.cz u0 wax1 b2 b5 m wax0;exact p18 Qx 13 v0 u5 ie h.b0 m u6 un l u9 u1 h.cz u0 wax1 b2 h.so b5 cm wax0
   ·obtain ⟨a7,a1,b2,_⟩:=mixCell
    obtain ⟨a2,a5,b5,_⟩:=jetCell
    rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b7,b4⟩|⟨l,s,b7,b4⟩|⟨l,s,b7,b4,c9⟩|⟨l,s,b7,b4,c9⟩;exact p19 Qb 20 s av u9 y4 lm g0x0 ie cm j v0 u1 h.cz wax1 x b2 b5 k1 wax0;rcases splitGap53 h.q.hp (by decide) (341) with m|m;rcases step53 r (682) with n|n;exact vd7 Q0c 1 u8 v5 s n lm hg j v8;rcases h.vCases with d|⟨d,c1,c8,d3,d7,e6⟩;rcases step53 p (3358) with o|o;exact vd9 Q0e 2 b4 j v5 u8 g0x0 s y1 o m wax0;rcases step53 k (853) with b8|b8;exact p19 Qb 21 j m b8 v5 n g0x0 cm o b7 l ut h.cz wax1 x b2 b5 t wax0;exact p19 Qb 22 b4 m u1 av y1 hg u5 b8 j l un h.cz wax1 x b2 b5 t wax0;exact vd7 Q0c 2 j d c1 y4 hg v5 m y1;rcases h.vCases with n|⟨n,c2,c5,d1,d2,e3⟩;rcases h.highCash64 high with ⟨d,c1⟩|d|⟨d,c1,c8,d3⟩|⟨d,c1,c8,d3⟩;exact vd1 QE 1 l d;exact p19 Qb 23 b4 ie u9 u1 j g0x0 cm m l ut h.cz wax1 x b2 d b5 t wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with o|o;exact vd2 Q0d 2 c1 ay o;rcases step53 p (3389) with b8|b8;exact p19 Qb 24 d3 ie n b8 m j g0x0 s cm l ut h.cz wax1 x b2 b5 t wax0;exact p19 Qb 25 s j n u9 u5 c1 b8 u1 l ut h.cz wax1 x b2 cm b5 t wax0;exact p19 Qb 26 d3 n s j cm g0x0 u1 c8 l ut h.cz wax1 x b2 m b5 t wax0;exact p19 Qb 27 b4 ie n j g0x0 u1 cm m uv l h.cz wax1 x b2 c2 b5 t wax0;rcases h.vCases with m|⟨m,c0,c7,c3,d5,e1⟩;rcases step53 k (853) with n|n;exact vd8 QL 5 lm m g0x0 y1 s n j wax0;exact p19 Qb 28 b4 j b7 cm u5 n s m l ut h.cz wax1 x b2 u1 b5 t wax0;exact vd6 QV 4 u1 b7 y4 y1 m c0;exact p19 Qb 29 b4 u8 u9 j lm g0x0 s cm l ut h.cz wax1 x b2 ie b5 t wax0;exact p19 Qb 30 b4 u9 cm s j g0x0 u8 lm l ut h.cz wax1 x b2 ie b5 t wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a7,a1⟩:=mixCell
     obtain ⟨a2,a5⟩:=jetCell
     rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b7,b4⟩|⟨l,s,b7,b4⟩|⟨l,s,b7,b4,c9⟩|⟨l,s,b7,b4,c9⟩;exact p19 Qb 31 s av u9 y4 ie g0x0 lm cm j v0 u1 h.cz u0 x a1 a5 k1 wax0;exact p19 QG 0 b4 j u1 s u9 g0x0 cm u8 l ut h.cz u0 x a1 y4 a5 t wax0;exact p19 QG 1 b4 u1 cm high.w5 y4 g0x0 ie y1 l ut h.cz u0 x a1 j a5 t wax0;exact p19 QG 2 b4 u8 u9 j lm g0x0 s cm l ut h.cz u0 x a1 ie a5 t wax0;exact p19 QG 3 b4 u8 cm s u9 g0x0 j lm l ut h.cz u0 x a1 ie a5 t wax0
    ·obtain ⟨a7,a1⟩:=mixCell
     obtain ⟨a2,a5⟩:=jetCell
     exact p19 QG 4 ge8 k1 lm v0 u1 av u5 ie cm y4 u9 j h.cz u0 x a1 a5 t
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p19 QG 5 av j u9 g0x1 u1 lm h.b0 ie h.so u6 v0 un h.cz u0 x y2 y3 t g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p19 QG 6 av g0x1 u9 u1 lm j h.b0 ie h.so u6 v0 un h.cz u0 x y2 y3 t g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p19 QG 7 av j u9 u1 g0x1 lm h.b0 ie h.so u6 v0 un h.cz u0 x y2 y3 t g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psidx379a0n0R:JRulesB72 .d .psi 512 ⟨4279889914084550028414976,4279889914084550028414976,-8131472760951527726947840,1173013299619163034768860,2892723080856600828705060,-4065736380475763863473920,-618781055201823494767140,0,3631879165400346510547960,8131472760951527726947840,94867431400450510445824,-1136971012827388666968960,-1815939582700173255273980,88436309346890356900007,178315433738815620569195,58168754980725176948830,0⟩ 154695263800455873691785 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have u1:=h.q.he.1
  have u2:=h.q.hv.2
  have u4:=h.q.hr
  have u5:=h.q.hi
  have u7:=h.limit
  have u9:=h.q.hv.1
  have v3:=h.pay.pos
  have v4:=hz.hw
  have y3:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 512≤z∨4*(k-r+w)≤ -3*512∨(4*(k-r+w)= -2*512∧4*512≤yJ∧-4*512≤yW)∨(4*(k-r+w)= -512∧2*512≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m,a9,c6,d4⟩|⟨m,a9⟩|⟨m,a9⟩|⟨m,a9⟩|⟨m,a9⟩
  ·have mixZ:=pickZero73_0 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l,b2,b9⟩|⟨a7,l,b2,b9,d9⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qu 0 m erz ezr n u5 v3 j h.cz a9 c6 b9 s;exact p16 Qu 1 m erz ezr n u5 v3 v1 un h.cz a9 c6 b9 j;exact p16 Qu 2 m erz ezr n u5 v3 v1 un a9 c6 d9 s b9
  ·have mixZ:=pickZero73_1 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l⟩|⟨a7,l,b2⟩
   ·rcases h.zeros60 with ⟨j,a5⟩|⟨j,a5⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩
    ·exact p17 Q5 0 a5 v4 u9 az u4 n erz u2 v1 ezr h.cz t x l h.pay.floor m
    ·exact p17 Q5 1 rb u7 ez ezr u2 n a5 uv u5 h.cz t x l j s m
    ·rcases h.zero67plus with d|d|d|d|⟨d,b3⟩|d|d|d;exact vd1 QH 0 d j;exact vd3 Qo 0 a5 d;exact p17 Q5 2 b6 ezr u1 erz n v4 b5 j un h.cz t x l d s m;exact p17 Q5 3 d erz u2 n v4 u4 u1 j ut h.cz t x l u7 s m;exact p17 Q5 4 d erz u2 n j u7 b3 ezr un h.cz t x l u1 s m;exact p17 Q5 5 d ut u9 ezr b5 n erz u1 j h.cz t x l u2 s m;exact p17 Q5 6 d u2 erz un n u1 u9 ezr j h.cz t x l u7 s m;exact p17 Q5 7 d u2 u7 erz n u1 u9 un j h.cz t x l ezr s m
    ·rcases h.vCases with d|⟨d,b3,b7,b4,c9,e5⟩
     ·rcases h.zero66 with a8|a8|a8|a8;exact vd1 QH 0 a8 j;exact vd3 Qo 0 a5 a8;rcases h.alignedZero73 j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;exact p17 Q5 8 b6 u4 u1 erz n ezr o j u9 h.cz t x l y s m;exact p17 Q5 9 y erz u1 u4 n u7 u9 j ut h.cz t x l u2 s m;rcases alignedPay with y|⟨y,c1⟩;exact p17 Q5 10 b6 c2 u1 u4 n ezr erz j un h.cz t x l y s m;exact p17 Q5 11 u7 c1 erz n ezr u2 u1 j ut h.cz t x l u4 s m;exact p17 Q5 12 b6 o erz n ezr u4 u1 j u9 h.cz t x l u2 s m;rcases alignedPay with y|y;exact p17 Q5 13 o u4 u1 erz n ezr b6 j un h.cz t x l y s m;exact p17 Q5 14 y erz u1 u2 n ezr u7 j ut h.cz t x l u4 s m;rcases alignedPay with y|y;exact p17 Q5 15 o u4 b6 u1 n ezr erz j un h.cz t x l y s m;exact p17 Q5 16 y erz u7 u1 n ezr u2 j ut h.cz t x l u4 s m;exact p17 Q5 17 b6 a8 erz re n d y3 j ut h.cz t x l u5 s m
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
      exact p17 Q5 18 b6 vr ez erz n u5 u2 j ut h.cz t x l b3 s m
    ·exact p17 Q5 19 b6 u2 ezr erz n b5 j ut h.cz t x l u9 s m
    ·rcases h.vCases with d|⟨d,b3,b7,b4,c9,e5⟩
     ·rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd8 QP 0 h.so v4 u1 a8 u2 h.b0 az u9 m;exact vd1 QH 0 a8 j;rcases h.alignedZero73 j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;exact p17 Q5 20 b6 j u1 ezr n v4 o erz u4 h.cz t x l y s m;exact p17 Q5 21 u7 y ez u9 n u1 u4 j ut h.cz t x l erz s m;rcases alignedPay with y|⟨y,c1⟩;exact p17 Q5 22 c2 erz o u1 n u4 ezr j un h.cz t x l y s m;exact p17 Q5 23 c1 erz u4 u1 n u7 ezr j u9 h.cz t x l u2 s m;exact p17 Q5 24 b6 o u1 u2 n erz u4 d j ut h.cz t x l s m;rcases alignedPay with y|y;exact p17 Q5 25 o u4 u1 erz n ezr b6 j un h.cz t x l y s m;exact p17 Q5 26 y u4 u1 u2 n erz u7 d j ut h.cz t x l s m;rcases alignedPay with y|y;exact p17 Q5 27 o u4 b6 u1 n ezr erz j un h.cz t x l y s m;exact p17 Q5 28 y u4 u7 u1 n erz u2 ezr j ut h.cz t x l s m
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
      rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd7 Q0u 0 vw vr u2 b5 d u1 a8 m;exact vd1 QH 0 a8 j;rcases h.zero67 with o|o|o|⟨o,c2⟩|o|o|o;exact vd1 QH 0 o j;exact vd3 Qo 1 o a5;exact p17 Q5 29 b6 u5 d ezr n vr o un j h.cz t x l b3 s m;exact p17 Q5 30 b6 c2 u1 ez n vr u5 uv j h.cz t x l b3 s m;exact p17 Q5 31 b6 o ez vr n u5 u2 uv j h.cz t x l b3 s m;exact p17 Qc 0 o vr ez u2 n u5 b6 uv j h.cz t x l b3 s m;exact p17 Qc 1 o b6 ez n u5 u2 b3 uv j h.cz t x l vr s m
    ·rcases h.vCases with d|⟨d,b3,b7,b4,c9,e5⟩
     ·rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd8 QP 0 h.so v4 u1 a8 u2 h.b0 az u9 m;exact vd1 QH 0 a8 j;rcases h.alignedZero73 j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;exact p17 Qc 2 b6 j u1 ezr n o erz u4 v4 h.cz t x l y s m;exact p17 Q5 21 u7 y ez u9 n u1 u4 j ut h.cz t x l erz s m;rcases alignedPay with y|⟨y,c1⟩;exact p17 Qc 3 b6 c2 u1 u4 n ezr erz j un h.cz t x l y s m;exact p17 Qc 4 c1 u1 u4 u7 n ezr erz j u9 h.cz t x l u2 s m;exact p17 Qc 5 b6 o d u4 n erz u2 j ut h.cz t x l u1 s m;rcases alignedPay with y|y;exact p17 Qc 6 o erz u1 u4 n ezr b6 j un h.cz t x l y s m;exact p17 Qc 7 y u2 d u4 n erz u7 j ut h.cz t x l u1 s m;rcases alignedPay with y|y;exact p17 Qc 8 o u1 b6 u4 n ezr erz j un h.cz t x l y s m;exact p17 Qc 9 y d u7 u4 n erz u2 j ut h.cz t x l u1 s m
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
      exact p17 Qc 10 b6 rb ut vr u2 n u5 j ez h.cz t x l b3 s m
   ·exact p16 Qu 3 l v4 ezr n erz u2 um v1 rb t x b2 ez s m
  ·have mixZ:=pickZero73_2 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l⟩
   ·rcases h.zeros60 with ⟨j,a5⟩|⟨j,a5⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩;exact p17 Qc 11 a5 v4 u9 az u4 n erz u2 v1 ezr h.cz t x l h.pay.floor m;exact p17 Qc 12 rb u7 ez ezr u2 n a5 uv u5 h.cz t x l j s m;exact p17 Qc 13 b6 erz u1 u2 n v4 u4 j ut h.cz t x l u7 s m;exact p17 Qc 14 b6 ezr ez erz n u5 j un u1 h.cz t x l u7 s m;exact p17 Qc 15 b6 u2 ezr erz n b5 j ut h.cz t x l u9 s m;exact p17 Qc 16 b6 rb ez ezr j n u7 uv u1 h.cz t x l u5 s m;exact p17 Qc 17 b6 rb ez ezr u2 n u7 un j h.cz t x l u5 s m
  ·have mixZ:=pickZero73_3 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l⟩
   ·exact p16 Qu 4 rb v4 ezr n erz u2 um v1 h.cz t x l ez s m
  ·have mixZ:=pickZero73_4 (by decide) m mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l,b2⟩|⟨a7,l,b2⟩|⟨a7,l⟩
   ·exact p16 Qu 5 ez kwz n u5 kz v3 uv v1 h.cz t l b2 uk s m
   ·exact p16 Qu 6 l ez kwz n u5 kz v3 uv v1 t x b2 uk s m
   ·rcases cashZ with j|j|⟨j,a5,b5⟩|⟨j,a5⟩|j
    ·rcases h.vCases with d|⟨d,b3,b7,b4,c9,e5⟩
     ·rcases h.fix with a8|⟨a8,c0,c7⟩;rcases splitGap53 h.q.hp (by decide) (127) with o|o;exact vd6 QX 0 kwz o u9 ez a7;rcases splitMultiple53 hb0 (by decide) (-3) with y|y;exact p16 Qu 7 y3 j ut n u5 h.q.hK v3 a8 d kwz t x l s y;exact p16 Qu 8 a8 j d n h.b0 h.so u5 v3 ut o t x l y3 s y;rcases h.uCases with o|⟨o,c2,c5,d1,d2⟩;rcases splitGap53 h.q.hp (by decide) (127) with y|y;exact vd6 QX 1 kwz u9 y ez a7;rcases splitGap53 h.modT (by decide) (0) with b1|b1;exact vd2 QY 0 a8 o b1;rcases splitMultiple53 hb0 (by decide) (-3) with b8|b8;exact p16 Qu 9 d y3 j n u5 b1 v3 v1 kwz t x l h.q.hK un b8;exact p16 Qu 10 b1 un j d n h.b0 h.so u5 v3 v1 y t x l y3 b8;rcases h.cash67 with y|⟨y,c1⟩;exact vd1 QH 0 a8 y;rcases splitGap53 h.q.hp (by decide) (127) with b1|b1;exact vd6 QX 2 kwz u9 ez b1 a7;exact p17 Qc 18 y3 c1 b1 j u5 n d2 v1 av d t x l o s a7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
      rcases h.neg hz with a8|⟨a8,c0⟩;exact p16 Qu 11 a8 ut ez j u5 n h.b0 h.so v3 d c9 t x l s a7;rcases splitGap53 h.q.hp (by decide) (128) with o|o;exact vd5 Q0k 0 d c0 ve o a7;exact p16 Qu 12 ez ut j u5 n d v3 c9 o t x l s kz
    ·exact p16 Qu 13 ez kwz n u5 kz v3 uv v1 h.cz t x l uk s j
    ·exact p16 Qu 14 ez kwz n u5 kz v3 uv v1 h.cz t x b5 uk a7 s
    ·exact vd3 Qo 2 j a7
    ·exact vd3 Qo 3 j a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hi
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u2:=h.q.he.1
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,a9⟩|⟨m,a9⟩|⟨m,a9,c6⟩|⟨m,a9,c6⟩|⟨m,a9⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with s|s;exact p17 Qc 19 y s ie h.q.he.2 o uk u0 x h.cz u1 d l uv t hg;exact p18 Qd 0 m s ie h.so y o h.b0 u2 av u0 x un h.cz u1 d l t hg;rcases hf with s|s;exact p17 Qc 20 h.so m ie y o h.b0 s u0 uv x h.cz u1 d n u2 t hg;exact p18 Qd 1 h.so m ie u2 y o h.b0 av s u0 x un h.cz u1 d n t hg;exact vd3 Qo 4 m j;exact vd3 Qo 5 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 6 m j;rcases hf with s|s;exact p17 Qc 21 h.so m y o h.b0 ie s u0 uv x h.cz u1 d n u2 t hg;exact p18 Qd 2 h.so m ie u2 y o h.b0 av s u0 x un h.cz u1 d n t hg;exact vd3 Qo 7 m j;exact vd3 Qo 8 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 9 j m;exact vd3 Qo 10 l m;rcases hf with s|s;exact p17 Qc 22 u0 h.so s ie y o h.b0 hg uv x h.cz l d n u2 t j;rcases splitGap53 h.modT (by decide) (0) with a0|a0;exact p18 Qd 3 u0 h.so s av ie y o h.b0 u2 hg a0 un h.cz l d n t j;exact p18 Qd 4 a0 h.so s x ie y o h.b0 u2 hg un u0 h.cz l d n av j;exact p18 Qd 5 hw u6 ie her o uv cm y av x h.cz u1 d l um t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 11 j m;exact vd3 Qo 12 l m;exact vd3 Qo 13 j m;exact p18 Qd 6 hw u6 ie uv her o x cm av y h.cz u1 d l um t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 14 j m;exact vd3 Qo 15 l m;exact vd3 Qo 16 j m;exact p18 Qd 7 hw u6 ie uv her o av cm y x h.cz u1 d l um t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hi
  have o:=h.pay.pos
  have d:=h.q.he.1
  have u0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨l,a1⟩:=mixCell
    rcases nu with j|j
    ·have n:=j
     exact p19 QZ 0 hk d h.so h.q.ha j u0 h.b0 ie x o av s h.cz l hX a1 lmu m hg
    ·rcases nearDiv53 nuq with n|⟨n,b3⟩
     ·have a8:=j
      exact p18 Qd 8 h.so hk x j u0 h.b0 ie o uv s h.cz l hX a1 lmu d m hg
     ·have a8:=j
      exact vd2 QY 1 b3 l hg
   ·obtain ⟨l,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have n:=j
     exact p19 QZ 1 hk d h.so h.q.ha j u0 h.b0 ie x o av s h.cz l hg b9 xmu m wax1
    ·rcases nearDiv53 nuq with n|⟨n,b3⟩
     ·exact p18 Qd 9 h.so hk x j u0 h.b0 ie o uv s h.cz lmu cm b9 d xmu m n
     ·have a8:=j
      exact vd2 QY 2 b3 l hg
   ·obtain ⟨l,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have n:=j
     exact p19 QZ 2 hk d h.so h.q.ha l u0 h.b0 ie x o av s h.cz hg j xmu b9 lmu m
    ·rcases nearDiv53 nuq with n|⟨n,b3⟩
     ·exact p18 Qd 10 h.so hk x n u0 h.b0 ie o uv s h.cz cm j xmu b9 d lmu m
     ·have a8:=j
      exact vd2 QY 3 b3 l hg
   ·obtain ⟨l,a1,b2⟩:=mixCell
    rcases nu with j|j
    ·exact p19 QZ 3 hk d h.so h.q.ha j u0 h.b0 ie x o av s h.cz h.q.hr hg b2 xmu lmu m
    ·have n:=j
     have a8:=j
     obtain ⟨a6,c2,c5⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a4|a4
     ·rcases h.vCases with b1|⟨b1,c4,d6,e2,e9,g0⟩
      ·exact p17 Qc 23 hk h.q.hs d b1 u0 h.q.hr x o a4 h.cz wax1 b2 wax0 ur cm m
      ·have vr:=hv b1
       exact p17 Qc 24 h.so hk uv u0 h.b0 x ie o b1 a4 h.cz wax1 b2 wax0 rv cm m
     ·exact p17 Qc 25 hk h.q.hs d a4 x u0 un ie o s h.cz wax1 b2 wax0 rv cm
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with l|l;exact p19 QZ 4 hk d h.so h.q.ha l x h.b0 ie cm o av s h.cz y2 hX hL lmu2 m g0x0;exact p18 Qd 11 h.so hk x l ie h.b0 cm o uv s h.cz y2 rv xmu2 lmu2 ur m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have o:=h.q.hi
  have d:=h.q.hL
  have u1:=h.q.hX
  have u2:=h.q.hc
  have u4:=h.q.he.1
  have u6:=h.pay.pos
  have u9:=h.q.hv.1
  have v1:=h.q.hp
  have v2:=h.q.hv.2
  have v3:=h.q.ha
  have v7:=h.q.he.2
  have v9:=high.w2
  have w1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*512∨4*(k-r+w)=3*512∧-3*512≤yW∨4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QP 1 hw l h.b0 v2 u9 h.so v3 wax0 hg
   ·exact vd8 QP 2 u9 v3 v2 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    exact p18 Qd 12 hw u9 u7 av ie h.so u2 h.b0 v3 hg l u6 h.cz wax1 u1 b2 x wax0
   ·obtain ⟨a7,a1⟩:=mixCell
    rcases fresh73 with j|⟨j,t⟩|j
    ·exact vd3 Qo 17 j wax0
    ·obtain ⟨a0,b3⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with n|n;rcases splitGap53 v1 (by decide) (230) with s|s;rcases step53 r (460) with m|m;exact vd8 QP 3 h.so l v2 u9 v3 m h.b0 hg wax0;exact p18 Qd 13 s u6 n av v2 u2 h.b0 wax0 la hg l h.so h.cz d u1 t m x;rcases h.uCases with m|⟨m,c1,c8,d3,d7⟩;exact p17 Qc 26 s m h.so o cm u2 h.b0 wax0 u6 u4 n h.cz d u1 t ie x;rcases step53 r (462) with b1|b1;exact vd9 QM 0 b1 h.so l s c8 u9 h.b0 wax0 hg ie;rcases splitGap53 v1 (by decide) (231) with b8|b8;exact p17 Qc 27 cm uv c1 b1 u6 u2 h.b0 wax0 h.so o n h.cz d u1 t b8 x;exact p17 Qc 28 u4 b8 cm c1 o u2 h.b0 wax0 uv h.so n h.cz d u1 t u6 x;rcases splitGap53 v1 (by decide) (230) with s|s;rcases step53 r (460) with m|m;exact vd8 QP 4 l v2 v3 m h.b0 hg h.so wax0 u9;exact p18 Qd 14 n u6 un u7 v2 u2 h.b0 wax0 la hg l s h.cz d u1 t m av;exact p17 Qc 29 n un o u7 u2 h.b0 wax0 u6 u4 s h.cz d u1 t h.so ie cm
    ·exact vd3 Qo 18 wax0 j
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    exact p18 Qd 15 h.b0 l h.so u4 o u2 ie u6 hg av u7 un h.cz wax1 wax2 b9 x wax0
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (358) with a0|a0;rcases splitGap53 v1 (by decide) (178) with n|n;exact vd9 QM 1 v2 u9 h.so v7 v3 l h.b0 hg n wax0;exact vd9 QM 2 u9 l n hg v3 h.so a0 ie h.b0 wax0;rcases h.uCases with n|⟨n,c0,c7,c3,d5⟩;rcases h.vCases with s|⟨s,c2,c5,d1,d2,e3⟩;rcases splitGap53 v1 (by decide) (179) with m|m;exact p17 Qc 30 o u6 n cm u2 h.b0 s m a0 h.so j h.cz d wax1 b2 x wax0;rcases step53 k (333) with b1|b1;exact p17 Qc 31 b1 cm n u6 u2 h.b0 m h.so ie j h.cz d wax1 b2 u9 x wax0;exact p17 Q00 0 cm m u6 o u2 s u4 n j h.cz d wax1 b2 b1 x wax0;rcases splitGap53 v1 (by decide) (179) with m|m;exact vd6 QX 3 v7 l c2 m d1 hg wax0;exact p18 Qd 16 l w1 uv m o g0x0 s ie cm j h.cz d wax1 b2 c2 x wax0;rcases step53 k (333) with s|s;rcases step53 e (0) with m|m;exact vd9 QM 3 l m u9 s h.so h.b0 c7 ie hg wax0;rcases splitGap53 v1 (by decide) (179) with b1|b1;exact vd9 QM 4 l v7 h.b0 b1 u9 h.so c7 v2 hg wax0;exact p17 Q00 1 s cm u9 m u2 h.so h.b0 b1 uv u6 j h.cz d wax1 b2 x wax0;rcases h.fix with m|⟨m,c1,c8⟩;exact vd1 QH 0 c0 m;rcases step53 r (360) with b1|b1;exact vd5 Q0k 1 c7 b1 l s hg wax0;rcases splitGap53 v1 (by decide) (180) with b8|b8;exact p18 Qd 17 c8 b1 s l o cm u2 b8 c1 uv wax0 h.cz d wax1 b2 u7 j;exact p18 Qd 18 c8 o l b8 ie u2 u4 cm uv u7 h.cz d wax1 b2 s j wax0;rcases step53 r (358) with a0|a0;rcases splitGap53 v1 (by decide) (178) with n|n;exact vd9 QM 5 v2 h.so v7 v3 l h.b0 hg n u9 wax0;exact vd9 QM 6 u9 l n hg v3 a0 ie h.b0 h.so wax0;rcases h.vCases with n|⟨n,c0,c7,c3,d5,e1⟩;rcases splitGap53 v1 (by decide) (179) with s|s;exact p17 Q00 2 o u6 h.so u7 u2 h.b0 n s j un a0 h.cz d wax1 b2 cm wax0;rcases step53 k (333) with m|m;exact p17 Q00 3 m u7 un u6 u2 h.b0 s h.so j ie h.cz d wax1 b2 u9 cm wax0;exact p17 Q00 4 cm s un u6 o u2 n u7 j u4 h.cz d wax1 b2 m wax0;exact vd2 QY 4 j un d5
   ·obtain ⟨a7,a1,b2,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,t⟩|⟨j,t,b5,b6⟩|⟨j,t,b5,b6⟩|⟨j,t,b5,b6,d0⟩|⟨j,t,b5,b6,d0⟩;exact p18 Qd 19 t av u4 v9 lm g0x0 ie cm l u7 o h.cz wax1 u1 b2 w1 wax0;rcases splitGap53 v1 (by decide) (170) with a0|a0;exact p18 Qd 20 b6 av v2 t lm u2 hg v7 j un h.cz wax1 u1 b2 a0 x wax0;rcases h.vCases with n|⟨n,c0,c7,c3,d5,e1⟩;rcases step53 p (1679) with s|s;exact p18 Qd 21 b6 ie n s l g0x0 t cm j ut h.cz wax1 u1 b2 a0 x wax0;exact p18 Qd 22 l u4 n a0 u2 cm s o j ut h.cz wax1 u1 b2 t x wax0;exact p18 Qd 23 b6 o v9 n l g0x0 ie cm uv j h.cz wax1 u1 b2 c0 x wax0;rcases h.vCases with a0|⟨a0,b3,b7,b4,c9,e5⟩;exact p18 Qd 24 b6 cm v3 lm g0x0 o t a0 j ut h.cz wax1 u1 b2 l x wax0;exact vd6 QX 4 o b5 v9 v7 a0 b3;exact p18 Qd 25 b6 o u4 l lm g0x0 t cm j ut h.cz wax1 u1 b2 ie x wax0;exact p18 Qd 26 b6 u4 cm t l g0x0 o lm j ut h.cz wax1 u1 b2 ie x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a7,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,t⟩|⟨j,t,b5,b6⟩|⟨j,t,b5,b6⟩|⟨j,t,b5,b6,d0⟩|⟨j,t,b5,b6,d0⟩;exact p18 Qd 27 t av u4 v9 ie g0x0 lm cm l u7 o h.cz d u1 a1 w1 wax0;exact p18 Qd 28 b6 l o t u4 g0x0 cm ie j ut h.cz d u1 a1 v9 x wax0;exact p18 Qd 29 b6 o cm high.w5 v9 g0x0 ie v7 j ut h.cz d u1 a1 l x wax0;exact p18 Qd 30 b6 o u4 l lm g0x0 t cm j ut h.cz d u1 a1 ie x wax0;exact p18 Qd 31 b6 o cm t u4 g0x0 l lm j ut h.cz d u1 a1 ie x wax0
    ·obtain ⟨a7,a1⟩:=mixCell
     exact p18 Q04 0 ge8 w1 lm u7 o av u2 ie cm v9 u4 l h.cz d u1 a1 x
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q04 1 av l u4 g0x1 o lm h.b0 ie h.so u6 u7 un h.cz d u1 y2 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q04 2 av g0x1 u4 o lm l h.b0 ie h.so u6 u7 un h.cz d u1 y2 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q04 3 av l u4 o g0x1 lm h.b0 ie h.so u6 u7 un h.cz d u1 y2 x g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G64Psi73psidx324a0n0sb:JRulesB72 .d .psi 64 ⟨14210304514094272,14210304514094272,-26900121659765760,3679290976020772,9770769853862108,-13450060829882880,-2550133327802076,0,587182646959143,20670697355942912,312696972289536,-3610318263030016,-5570197364169601,124203848546260,520028178567196,0,37235037978033⟩ 525828218016420 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have u0:=h.q.he.1
  have u1:=h.q.hv.2
  have u4:=h.q.hr
  have u5:=h.q.hi
  have u8:=h.limit
  have v1:=h.q.hv.1
  have v4:=h.pay.pos
  have v7:=hz.hw
  have y4:=h.q.he.2
  have w0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v3 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 64≤z∨4*(k-r+w)≤ -3*64∨(4*(k-r+w)= -2*64∧4*64≤yJ∧-4*64≤yW)∨(4*(k-r+w)= -64∧2*64≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,j,c6,d4⟩|⟨t,j⟩|⟨t,j⟩|⟨t,j⟩|⟨t,j⟩
  ·have mixZ:=pickZero73_0 (by decide) t mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l,b2,b9⟩|⟨a7,l,b2,b9,d9⟩;rcases splitGap53 h.modT (by decide) (0) with d|d;exact p16 Qv 0 t erz ezr n u5 v4 d h.cz j d4 b9 y;exact p16 Qv 1 t erz ezr n u5 v4 v3 un h.cz j d4 b9 d;exact p16 Qv 2 t erz ezr n u5 v4 v3 un j d4 d9 y b9
  ·have mixZ:=pickZero73_1 (by decide) t mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l⟩|⟨a7,l,b2⟩
   ·rcases h.noGPay with d|⟨d,a5⟩|d
    ·exact p17 Q0 0 v1 ez az v7 n d u1 v4 um v3 h.cz s j l y t
    ·exact p17 Q0 1 a5 v7 v1 az u4 n erz u1 v3 ezr h.cz s j l w0 t
    ·rcases h.fix with m|⟨m,b3,b7⟩
     ·rcases h.zeros60 with ⟨a8,c0⟩|⟨a8,c0⟩|⟨a8,c0,c7,c3⟩|⟨a8,c0,c7,c3⟩|⟨a8,c0,c7,c3⟩|⟨a8,c0,c7,c3⟩|⟨a8,c0,c7,c3⟩
      ·exact vd1 QC 0 a8 m
      ·exact p17 Q0 2 d u8 ez ezr u1 n c0 un m h.cz s j l u5 y t
      ·rcases h.zero67plus with o|o|o|o|⟨o,c2⟩|o|o|o;exact vd1 QC 0 o m;exact vd3 Qk 0 o c0;exact p17 Q0 3 c3 ezr u0 erz n v7 c7 m un h.cz s j l o y t;exact p17 Q0 4 o erz u1 n v7 u4 u0 m ut h.cz s j l u8 y t;exact p17 Q0 5 o erz u1 n un u8 c2 ezr m h.cz s j l u0 y t;exact p17 Q0 6 o ut v1 ezr c7 n erz u0 m h.cz s j l u1 y t;exact p17 Q0 7 o u1 un n u0 v1 erz ezr m h.cz s j l u8 y t;exact p17 Q0 8 o u1 u8 erz n u0 v1 un m h.cz s j l ezr y t
      ·rcases h.vCases with o|⟨o,c2,c5,d1,d2,e3⟩
       ·rcases h.zero66 with a4|a4|a4|a4;exact vd1 QC 0 a4 m;exact vd3 Qk 1 c0 a4;rcases h.zero67plus with x|x|x|x|⟨x,c4⟩|x|x|x;exact vd1 QC 0 x m;exact vd3 Qk 1 c0 x;rcases h.zero67 with b8|b8|b8|⟨b8,d8⟩|b8|b8|b8;exact vd1 QC 0 b8 m;exact vd3 Qk 0 b8 c0;exact p17 Q0 9 c3 u4 u0 erz n ezr b8 m v1 h.cz s j l x y t;exact p17 Q0 10 c3 d8 u0 u4 n ezr erz m un h.cz s j l x y t;exact p17 Q0 11 c3 b8 u0 u4 n ezr erz m un h.cz s j l x y t;exact p17 Q0 12 b8 u4 u0 erz n ezr c3 m un h.cz s j l x y t;exact p17 Q0 13 b8 u4 c3 u0 n ezr erz m un h.cz s j l x y t;exact p17 Q0 14 x v1 u4 u0 n erz u8 m ut h.cz s j l u1 y t;exact p17 Q0 15 u8 c4 u4 u1 n ezr erz m ut h.cz s j l u0 y t;exact p17 Q0 16 x u0 c3 n ezr u4 erz m v1 h.cz s j l u1 y t;exact p17 Q0 17 x erz u1 n ezr u8 u0 m ut h.cz s j l u4 y t;exact p17 Q0 18 x u0 u8 erz n ezr u1 m ut h.cz s j l u4 y t;exact p17 Q0 19 c3 a4 y4 erz n o u5 m ut h.cz s j l re y t
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
        exact p17 Q0 20 c3 vr ez erz n u5 u1 uv m h.cz s j l c2 y t
      ·exact p17 Q0 21 c3 u1 ezr erz n c7 m ut h.cz s j l v1 y t
      ·rcases h.vCases with o|⟨o,c2,c5,d1,d2,e3⟩
       ·rcases h.neg hz with a4|⟨a4,c1⟩;rcases h.alignedZero73 a8 c0 with ⟨x,alignedPay⟩|⟨⟨x,c4⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with b8|b8;exact p17 Q0 22 c3 ezr ut u0 n x u4 m erz h.cz s j l b8 y t;exact p17 Q0 23 u8 b8 v1 ez n u0 u4 m ut h.cz s j l erz y t;rcases alignedPay with b8|⟨b8,d8⟩;exact p17 Q0 24 c4 u4 x u0 n ezr erz m un h.cz s j l b8 y t;exact p17 Q0 25 d8 u8 u4 u0 n ezr erz m v1 h.cz s j l u1 y t;exact p17 Q0 26 c3 x u0 o n erz u4 m ut h.cz s j l u1 y t;rcases alignedPay with b8|b8;exact p17 Q0 27 x u4 u0 erz n ezr c3 m un h.cz s j l b8 y t;exact p17 Q0 28 b8 o u0 u1 n erz u8 m ut h.cz s j l u4 y t;rcases alignedPay with b8|b8;exact p17 Q0 29 x u4 u0 erz n ezr c3 m un h.cz s j l b8 y t;exact p17 Q0 30 b8 ezr u0 u1 n erz u8 m ut h.cz s j l u4 y t;rcases h.zero67 with x|x|x|⟨x,c4⟩|x|x|x;exact vd1 QC 1 m x;exact vd3 Qk 0 x c0;exact p17 Q0 31 u8 m u5 re ut n o x u4 a4 h.cz s j l y t;exact p17 Q6 0 re c4 u0 u8 n a4 u5 o m ut h.cz s j l y t;exact p17 Q6 1 re x u0 a4 n av u5 o m un h.cz s j l y t;exact p17 Q6 2 x u0 u5 a4 n u8 re o m ut h.cz s j l y t;exact p17 Q6 3 x u0 u5 a4 n u8 re o m ut h.cz s j l y t
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
        exact p17 Q6 4 c3 d ez u1 n u5 vr uv m h.cz s j l c2 y t
      ·rcases h.vCases with o|⟨o,c2,c5,d1,d2,e3⟩
       ·rcases h.alignedZero73 a8 c0 with ⟨a4,alignedPay⟩|⟨⟨a4,c1⟩,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩;rcases alignedPay with x|x;exact p17 Q6 5 c3 erz ut u4 n a4 ezr m u0 h.cz s j l x y t;exact p17 Q0 23 u8 x v1 ez n u0 u4 m ut h.cz s j l erz y t;rcases alignedPay with x|⟨x,c4⟩;exact p17 Q6 6 c3 c1 u4 u0 n ezr erz m un h.cz s j l x y t;exact p17 Q0 25 c4 u8 u4 u0 n ezr erz m v1 h.cz s j l u1 y t;exact p17 Q6 7 c3 a4 u0 ezr n erz u1 m ut h.cz s j l u4 y t;rcases alignedPay with x|x;exact p17 Q6 8 a4 erz u0 u4 n ezr c3 m un h.cz s j l x y t;exact p17 Q6 9 x u1 u0 o n erz u8 m ut h.cz s j l u4 y t;rcases alignedPay with x|x;exact p17 Q6 10 a4 erz u0 u4 n ezr c3 m un h.cz s j l x y t;exact p17 Q6 11 x u1 u4 ezr n erz u8 m ut h.cz s j l u0 y t
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
        exact p17 Q6 12 c3 d ez u1 n u5 vr uv m h.cz s j l c2 y t
     ·exact p17 Q6 13 b7 v7 v1 az u4 n erz u1 v3 h.cz s j l ezr d t
   ·exact p17 Q6 14 l v7 ez az w0 n erz u1 ezr v3 rb s j b2 y t
  ·have mixZ:=pickZero73_2 (by decide) t mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l⟩
   ·rcases h.noGPay with d|⟨d,a5⟩|d;exact vd8 QQ 0 v7 u0 az d h.b0 v1 u1 h.so t;exact p17 Q6 15 a5 v7 v1 az u4 n erz u1 v3 ezr h.cz s j l w0 t;rcases h.zeros60 with ⟨m,b3⟩|⟨m,b3⟩|⟨m,b3,b7,b4⟩|⟨m,b3,b7,b4⟩|⟨m,b3,b7,b4⟩|⟨m,b3,b7,b4⟩|⟨m,b3,b7,b4⟩;exact p17 Q6 16 b3 v7 v1 az u4 n erz u1 v3 h.cz s j l ezr d t;exact p17 Q6 17 d u8 ez ezr u1 n b3 un m h.cz s j l u5 y t;exact p17 Q6 18 b4 erz u0 u1 n v7 u8 m ut h.cz s j l u4 y t;exact p17 Q6 19 b4 ezr ez erz n u5 u1 un m h.cz s j l u8 y t;exact p17 Q6 20 b4 u1 ezr erz n b7 m ut h.cz s j l v1 y t;exact p17 Q6 21 b4 d ez u5 n ezr u1 un m h.cz s j l u8 y t;exact p17 Q6 22 b4 d ez u5 n ezr u1 un m h.cz s j l u8 y t
  ·have mixZ:=pickZero73_3 (by decide) t mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l⟩
   ·exact p16 Qv 3 rb v7 ez ezr n erz u1 um v3 h.cz s j l y t
  ·have mixZ:=pickZero73_4 (by decide) t mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,l,b2⟩|⟨a7,l,b2⟩|⟨a7,l⟩
   ·exact p16 Qv 4 ez kwz n u5 kz v4 uv v3 h.cz s j b2 uk y t
   ·exact p16 Qv 5 l ez kwz n u5 kz v4 uv v3 s j b2 uk y t
   ·rcases cashZ with d|d|⟨d,a5,b5⟩|⟨d,a5⟩|d
    ·rcases h.vCases with m|⟨m,b3,b7,b4,c9,e5⟩
     ·rcases h.fix with a8|⟨a8,c0,c7⟩;rcases splitGap53 h.q.hp (by decide) (15) with o|o;exact vd6 QI 0 kwz o v1 ez a7;rcases splitMultiple53 hb0 (by decide) (-3) with a4|a4;exact p16 Qv 6 y4 d ut n u5 h.q.hK v4 a8 m kwz s j l y a4;rcases h.zeros60 with ⟨x,c4⟩|⟨x,c4⟩|⟨x,c4,d6,e2⟩|⟨x,c4,d6,e2⟩|⟨x,c4,d6,e2⟩|⟨x,c4,d6,e2⟩|⟨x,c4,d6,e2⟩;exact vd1 QC 0 x a8;rcases splitGap53 (remAeps73 a) (by decide) (0) with b8|b8;exact p18 Qe 0 a8 ay d m n h.b0 h.so u5 v4 c4 ut o s j l b8 y a4;rcases step53 k (0) with e0|e0;exact p16 Qv 7 h.so e0 d m n h.b0 o ez v4 a8 ut s j l y a4;exact p16 Qv 8 m ez d u5 n e0 v4 a8 ut o s j l y;exact p17 Q6 23 ez u5 h.so d n h.b0 d6 w0 m a8 ut c4 s j l y a7;exact p17 Q6 24 e2 ez h.so d n h.b0 d6 y4 a8 ut c4 s j l m y a7;exact p17 Q6 23 ez u5 h.so d n h.b0 d6 w0 m a8 ut c4 s j l y a7;exact p17 Q6 25 y4 m h.so d n h.b0 e2 d6 a8 ut c4 s j l ez y a7;exact p17 Q6 26 y4 u5 h.so d n h.b0 e2 d6 a8 ut c4 s j l ez y a7;rcases h.uCases with o|⟨o,c2,c5,d1,d2⟩;rcases splitGap53 h.q.hp (by decide) (15) with a4|a4;exact vd6 QI 1 kwz v1 a4 ez a7;rcases splitGap53 h.modT (by decide) (0) with x|x;exact vd2 Q0f 0 a8 o x;rcases splitMultiple53 hb0 (by decide) (-3) with b8|b8;exact p16 Qv 9 m y4 d n u5 x v4 v3 kwz s j l h.q.hK un b8;exact p16 Qv 10 x un d m n h.b0 h.so u5 v4 v3 a4 s j l y4 b8;rcases h.cash67 with a4|⟨a4,c1⟩;exact vd1 QC 0 a8 a4;rcases splitGap53 h.q.hp (by decide) (15) with x|x;exact vd6 QI 2 kwz v1 ez x a7;exact p17 Q6 27 y4 c1 x d u5 n d2 v3 av m s j l o y a7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m
      rcases h.neg hz with a8|⟨a8,c0⟩;exact p16 Qv 11 a8 ut ez d u5 n h.b0 h.so v4 m c9 s j l y a7;rcases splitGap53 h.q.hp (by decide) (16) with o|o;exact vd5 Q0v 0 m c0 ve o a7;exact p16 Qv 12 ez ut d u5 n m v4 c9 o s j l y kz
    ·exact p16 Qv 13 ez kwz n u5 kz v4 uv v3 h.cz s j l uk y d
    ·exact p16 Qv 14 ez kwz n u5 kz v4 uv v3 h.cz s j b5 uk a7 y
    ·exact vd3 Qk 2 d a7
    ·exact vd3 Qk 3 d a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hc
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u3:=h.q.he.1
  have u5:=h.q.he.2
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,y⟩|⟨m,y⟩|⟨m,y,c6⟩|⟨m,y,c6⟩|⟨m,y⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with s|s;exact p17 Q6 28 o s ie h.q.hK d u5 u0 x h.cz u1 y l uv t hg;exact p18 Qe 1 m s ie h.so o d h.b0 u3 av u0 x un h.cz u1 y l t hg;rcases hf with s|s;exact p17 Q6 29 h.so m ie o h.q.hv.2 d h.b0 s u0 uv x h.cz u1 y n t hg;exact p18 Qe 2 h.so m ie u3 o d h.b0 av s u0 x un h.cz u1 y n t hg;exact vd3 Qk 4 m j;exact vd3 Qk 5 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 6 m j;rcases hf with s|s;exact p17 Q6 30 h.so m h.q.hv.2 o d h.b0 ie s u0 uv x h.cz u1 y n t hg;exact p18 Qe 3 h.so m ie u3 o d h.b0 av s u0 x un h.cz u1 y n t hg;exact vd3 Qk 7 m j;exact vd3 Qk 8 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 9 j m;exact vd3 Qk 10 l m;rcases hf with s|s;exact p17 Q6 31 u0 h.so s ie o d h.b0 hg h.q.hv.2 uv x h.cz l c6 n t j;rcases splitGap53 h.modT (by decide) (0) with a0|a0;exact p18 Qe 4 u0 h.so s ie u3 o d h.b0 av hg a0 un h.cz l c6 n t j;exact p18 Qe 5 a0 h.so s ie u3 o d h.b0 x hg un u0 h.cz l c6 n av j;exact p18 Qe 6 hw u6 ie u5 her gr av cm o uv x h.cz u1 c6 l t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 11 j m;exact vd3 Qk 12 l m;exact vd3 Qk 13 j m;exact p18 Qe 7 hw u6 ie av u5 her gr x cm uv o h.cz u1 c6 l t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 14 j m;exact vd3 Qk 15 l m;exact vd3 Qk 16 j m;exact p18 Qe 8 hw u6 ie av u5 her gr uv cm o x h.cz u1 y l t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hi
  have o:=h.pay.pos
  have d:=h.q.he.1
  have u3:=h.q.hc
  have u6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨n,a1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p19 Q05 0 hk d h.so x j u3 h.b0 ie av o s un h.cz n wax1 a1 lmu m hg
    ·rcases nearDiv53 nuq with l|⟨l,b3⟩
     ·have a8:=j
      exact p18 Qe 9 h.so hk u6 x j u3 h.b0 ie o uv s h.cz n wax1 a1 lmu m hg
     ·have a8:=j
      exact p18 Qe 10 h.so l u6 x hk u3 h.b0 o uv s h.cz ie wax1 a1 n a8 m hg
   ·obtain ⟨n,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p19 Q05 1 hk d h.so x u3 h.b0 ie av o s un h.cz wax3 n hg b9 l m wax1
    ·rcases nearDiv53 nuq with l|⟨l,b3⟩
     ·have a8:=j
      exact p18 Qe 11 h.so hk u6 x u3 h.b0 ie o uv s h.cz wax3 n hg b9 a8 m wax1
     ·have a8:=j
      exact p18 Qe 12 h.so u6 x hk u3 h.b0 ie o uv s h.cz wax3 n hg b9 l a8 m
   ·obtain ⟨n,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p19 Q05 2 hk d h.so x n u3 h.b0 ie av o s un h.cz hg j b9 lmu m wax3
    ·rcases nearDiv53 nuq with l|⟨l,b3⟩
     ·exact p18 Qe 13 h.so hk u6 x l g0x0 h.b0 ie o uv s h.cz cm j b9 lmu m wax3
     ·have a8:=j
      exact p18 Qe 14 h.so u6 x n u3 h.b0 ie o uv s h.cz hg hk b9 l a8 m wax3
   ·obtain ⟨n,a1,b2⟩:=mixCell
    rcases nu with j|j
    ·exact p19 Q05 3 hk re h.so x j g0x0 h.b0 ie av o s ue h.cz rv cm b2 lmu m wax2
    ·have l:=j
     have a8:=j
     obtain ⟨a6,c2,c5⟩:=jetCell
     rcases h.vCases with a4|⟨a4,c1,c8,d3,d7,e6⟩
     ·rcases splitGap53 h.modT (by decide) (0) with b1|b1;exact p17 QN 0 hk h.q.hs d a4 g0x0 h.q.hr x o b1 h.cz b2 wax0 ur cm m wax2;exact p17 QN 1 hk h.q.hs d b1 a4 g0x0 x o s un h.cz b2 wax0 h.q.hr cm wax2
     ·have vr:=hv a4
      exact p17 QN 2 h.so hk g0x0 h.b0 x ie o uv d7 h.cz b2 wax0 rv a4 cm m wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with n|n;rcases nu2 with j|j;rcases nu with l|l;exact p21 QR 0 hk d h.so x n av h.b0 ie cm o s un h.cz y2 y hL lmu3 l j m g0x0;exact p21 QR 1 cm hk l d n h.so h.b0 un ie s h.cz y x o lmu3 lmu y2 av j m g0x0;rcases nu with l|l;exact p21 QR 2 cm hk j d n h.so h.b0 h.q.ha ie rv s h.cz y2 x lmu3 o y av l m g0x0;exact p21 QR 3 cm hk ur j n h.so h.b0 uv ie rv s h.cz y2 x o y l av lmu3 m g0x0;rcases nu2 with j|j;rcases nu with l|l;exact p21 QR 4 cm hk n d j h.so h.b0 un ie s h.cz o x lmu2 y y2 l av lmu3 m g0x0;exact p21 QR 5 cm hk n d j h.so h.b0 un ie s h.cz y x o lmu2 lmu3 y2 av l m g0x0;rcases nu with l|l;exact p20 Q0l 0 cm hk d l h.so h.b0 h.q.ha ie rv s h.cz y2 x lmu o y av j m g0x0;exact p20 Q0l 1 h.so hk x n ie h.b0 cm o ur s h.cz y2 rv y lmu3 l uv j m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have s:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.he.1
  have u9:=h.pay.pos
  have v0:=high.w2
  have v3:=h.q.ha
  have v4:=h.q.he.2
  have v6:=h.q.hv.2
  have v7:=h.q.hv.1
  have y1:=h.q.hc
  have y5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*64∨4*(k-r+w)=3*64∧-3*64≤yW∨4*64≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QQ 1 hw l h.b0 v6 v7 h.so v3 wax0 hg
   ·exact vd8 QQ 2 v7 v3 v6 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    exact p18 Qe 15 hw av un u7 ie h.so y1 h.b0 v7 hg l u9 h.cz wax1 wax2 b2 n wax0
   ·obtain ⟨a7,a1⟩:=mixCell
    rcases fresh73 with j|⟨j,o⟩|j;exact vd3 Qk 17 j wax0;exact p18 Qe 16 ie l h.so u0 s y1 h.b0 av hg u9 u7 un h.cz d wax1 o n wax0;exact vd3 Qk 18 wax0 j
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    exact p18 Qe 17 ie l h.b0 h.so u0 s y1 av u9 hg u7 un h.cz wax1 wax3 b9 n wax0
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 h.q.hp (by decide) (22) with m|m;rcases step53 r (44) with x|x;exact vd8 QQ 3 v6 v7 h.so x v3 l h.b0 hg wax0;rcases h.vCases with a6|⟨a6,c2,c5,d1,d2,e3⟩;rcases h.uCases with a4|⟨a4,c1,c8,d3,d7⟩;exact p18 Qe 18 x l u9 a4 la y1 h.b0 a6 m hg av j h.cz d wax2 b2 n wax0;exact vd9 Q0g 0 v4 l h.so c8 v7 h.b0 hg m v6 wax0;exact vd6 QI 3 v4 l c2 d1 hg m wax0;rcases h.uCases with x|⟨x,c0,c7,c3,d5⟩;rcases h.vCases with a6|⟨a6,c2,c5,d1,d2,e3⟩;exact p17 QN 3 u0 m cm x a6 g0x0 h.b0 u9 s j h.cz d wax2 b2 h.so n wax0;exact p18 Qe 19 l m c2 s g0x0 ie cm u9 j h.cz d wax2 b2 x n wax0;rcases step53 r (46) with a6|a6;exact vd9 Q0g 1 h.b0 l h.so c7 ie a6 m v7 hg wax0;rcases splitGap53 h.q.hp (by decide) (23) with a4|a4;exact p17 QN 4 u9 c0 h.so a6 g0x0 uv cm s h.b0 j h.cz d wax2 b2 a4 n wax0;exact p17 QN 5 a4 c0 uv cm g0x0 s u0 h.so h.b0 j h.cz d wax2 b2 u9 n wax0;rcases splitGap53 h.q.hp (by decide) (22) with m|m;rcases step53 r (44) with x|x;exact vd8 QQ 4 v6 v7 h.so v3 l hg h.b0 x wax0;rcases h.vCases with a6|⟨a6,c2,c5,d1,d2,e3⟩;exact p18 Qe 20 x l u9 v3 la y1 h.b0 a6 m j un u7 h.cz d wax2 b2 hg wax0;exact vd2 Q0f 1 j d2 un;rcases h.vCases with x|⟨x,c0,c7,c3,d5,e1⟩;exact p17 QN 6 u0 m j x g0x0 h.b0 u7 un u9 s cm h.cz d wax2 b2 h.so wax0;exact vd2 Q0f 1 j d5 un
   ·obtain ⟨a7,a1,b2,_⟩:=mixCell
    rcases h.vCases with j|⟨j,o,b5,b6,d0,g2⟩;rcases h.mains60 high with ⟨m,t⟩|⟨m,t,b7,b4⟩|⟨m,t,b7,b4⟩|⟨m,t,b7,b4,c9⟩|⟨m,t,b7,b4,c9⟩;exact p18 Qe 21 t j u0 y5 v3 lm g0x0 ie cm u7 av h.cz wax1 wax2 b2 l wax0;rcases splitGap53 h.q.hp (by decide) (21) with x|x;rcases step53 r (42) with a6|a6;exact vd7 Q0m 0 v7 v6 t a6 lm hg l v3;rcases step53 p (158) with a4|a4;exact vd9 Q0g 2 b4 l v6 v7 g0x0 t v4 a4 x wax0;rcases step53 k (53) with b1|b1;exact p18 Qe 22 l x b1 v6 a6 g0x0 cm a4 b7 m ut h.cz wax1 wax2 b2 n wax0;exact p18 Qe 23 b4 x s av v4 hg y1 b1 l m un h.cz wax1 wax2 b2 n wax0;rcases h.highCash64 high with ⟨a6,c2⟩|a6|⟨a6,c2,c5,d1⟩|⟨a6,c2,c5,d1⟩;exact vd1 QC 0 a6 m;exact p18 Qe 24 b4 u0 s x g0x0 cm l ie m ut h.cz wax1 wax2 b2 a6 n wax0;exact p18 Qe 25 d1 t u0 j l x g0x0 cm m ut h.cz wax1 wax2 b2 s n wax0;exact p18 Qe 26 d1 cm t l x g0x0 j c5 m ut h.cz wax1 wax2 b2 s n wax0;rcases step53 k (53) with x|x;exact vd8 QQ 5 lm x g0x0 v4 t j l wax0;exact p18 Qe 27 b4 cm b7 v4 s y1 x j m ut h.cz wax1 wax2 b2 l n wax0;exact p18 Qe 28 b4 lm s l t g0x0 cm ie u0 m ut h.cz wax1 wax2 b2 n wax0;exact p18 Qe 29 b4 cm u0 t ie l g0x0 s lm m ut h.cz wax1 wax2 b2 n wax0;rcases h.mains60 high with ⟨m,t⟩|⟨m,t,b7,b4⟩|⟨m,t,b7,b4⟩|⟨m,t,b7,b4,c9⟩|⟨m,t,b7,b4,c9⟩;exact vd1 QC 0 m d0;rcases splitGap53 h.q.hp (by decide) (21) with x|x;exact vd7 Q0m 1 j v6 x l hg v0 o v4;exact p18 Qe 30 b4 l j x g0x0 s cm ie uv d0 h.cz wax1 wax2 b2 o n wax0;exact vd6 QI 4 s j b7 v4 v0 o;exact vd6 QI 5 j v0 ie t o;exact vd6 QI 6 t ie j v0 o
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a7,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,o⟩|⟨j,o,b5,b6⟩|⟨j,o,b5,b6⟩|⟨j,o,b5,b6,d0⟩|⟨j,o,b5,b6,d0⟩;exact p18 Qe 31 o av v0 ie g0x0 lm cm l u7 s h.cz d y7 a1 uv y5 wax0;exact p18 Ql 0 b6 l s o u0 g0x0 cm ie j ut h.cz d y7 a1 v0 n wax0;rcases h.vCases with m|⟨m,t,b7,b4,c9,e5⟩;exact p18 Ql 1 b6 cm v3 lm g0x0 s o m j ut h.cz d y7 a1 l n wax0;exact vd6 QI 7 s b5 v0 v4 m t;exact p18 Ql 2 b6 s cm l o g0x0 u0 lm j ut h.cz d y7 a1 ie n wax0;exact p18 Ql 3 b6 u0 cm o l g0x0 s lm j ut h.cz d y7 a1 ie n wax0
    ·obtain ⟨a7,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,o⟩|⟨j,o,b5,b6⟩|⟨j,o,b5,b6⟩|⟨j,o,b5,b6,d0⟩|⟨j,o,b5,b6,d0⟩;exact p18 Ql 4 o av v0 ie g0x0 cm l lm u7 s h.cz d wax1 a1 uv y5 ge8;exact p18 Ql 5 b6 l ie o u0 g0x0 cm s v0 j ut h.cz d wax1 a1 n ge8;exact p18 Ql 6 b6 ie cm high.w5 s g0x0 v0 v4 uv j h.cz d wax1 a1 l n ge8;exact p18 Ql 7 b6 lm u0 l o g0x0 s cm j ut h.cz d wax1 a1 ie n ge8;exact p18 Ql 8 b6 s cm o u0 g0x0 l lm j ut h.cz d wax1 a1 ie n ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a7|⟨a7,a1⟩|a7;exact p18 Ql 9 av l u0 g0x1 s a7 h.b0 ie h.so u9 u7 un h.cz d y y2 n g0x0;exact p18 Ql 10 h.so s av g0x1 l u0 h.b0 u9 g0x0 ie u7 un h.cz a1 y y2 n a7;rcases h.vCases with j|⟨j,o,b5,b6,d0,g2⟩;rcases h.mains60 high with ⟨m,t⟩|⟨m,t,b7,b4⟩|⟨m,t,b7,b4⟩|⟨m,t,b7,b4,c9⟩|⟨m,t,b7,b4,c9⟩;exact p18 Ql 11 t g0x1 y5 j lm v0 ie u7 u0 g0x0 av h.cz d y y2 l a7;exact p18 Ql 12 b4 j u0 g0x1 lm l t g0x0 v3 m ut h.cz d y y2 n a7;exact p18 Ql 13 b4 g0x1 g0x0 v3 l s t lm m ut h.cz d y y2 j n a7;exact p18 Ql 14 b4 lm s l ie t g0x1 g0x0 u0 m ut h.cz d y y2 n a7;exact p18 Ql 15 b4 g0x1 g0x0 u0 l s ie t lm m ut h.cz d y y2 n a7;exact p18 Ql 16 a7 y5 s g0x1 l ie g0x0 v0 uv d0 h.cz d y y2 o n j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a7|⟨a7,a1,b2⟩|a7;exact p18 Ql 17 av g0x1 u0 a7 s l h.b0 ie h.so u9 u7 un h.cz d y y2 n g0x0;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p18 Ql 18 u9 g0x1 s av u0 l v0 h.b0 ie g0x0 j h.so h.cz a1 y y2 n a7;exact p18 Ql 19 j g0x1 s av u0 l v0 h.b0 u7 h.so un u9 h.cz a1 y y2 ie g0x0;exact p18 Ql 20 a7 g0x0 s lm ie l y5 cm v0 av u7 h.cz d y y2 uv n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Ql 21 av l u0 v0 g0x1 ie h.b0 s h.so u9 u7 un h.cz d y y2 n cm
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psizx379a0n0R:JRulesB72 .z .psi 512 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ 195320543303065804423304852737737921 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have u1:=h.q.he.1
  have u2:=h.q.hv.2
  have u4:=h.q.hr
  have u7:=h.q.hi
  have u8:=h.limit
  have v1:=h.q.hv.1
  have v4:=hz.hw
  have v7:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v2 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c6,d4⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n,b2,b9⟩|⟨a7,n,b2,b9,d9⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 QF 0 l erz ezr s u7 v7 j un m c6 d4 b9 t;exact p16 QF 1 l erz ezr s u7 v7 v2 un m c6 d4 b9 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 QF 2 l erz ezr s u7 v7 j un m c6 d4 d9 t;exact p16 QF 3 l erz ezr s u7 v7 v2 un j m c6 d4 d9
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩|⟨a7,n,b2⟩
   ·rcases h.zeros60 with ⟨j,a5⟩|⟨j,a5⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩
    ·exact p17 Qf 0 a5 v4 v1 az u4 s erz u2 v2 ezr x y m n h.pay.floor l
    ·exact p17 Qf 1 rb u8 ez ezr u2 s a5 j ut x y m n u7 t l
    ·rcases h.zero67plus with a0|a0|a0|a0|⟨a0,b3⟩|a0|a0|a0;exact vd1 Qw 0 a0 j;exact vd3 Qr 0 a5 a0;exact p17 Qf 2 b6 ezr u1 erz s v4 b5 j un x y m n a0 t l;exact p17 Qf 3 a0 erz u2 s v4 u4 u1 j ut x y m n u8 t l;exact p17 Qf 4 a0 erz u2 s j u8 b3 ezr un x y m n u1 t l;exact p17 Qf 5 a0 ut v1 ezr b5 s erz u1 j x y m n u2 t l;exact p17 Qf 6 a0 u2 erz un s u1 v1 ezr j x y m n u8 t l;exact p17 Qf 7 a0 u2 u8 erz v1 s u1 un j x y m n ezr t l
    ·rcases h.vCases with a0|⟨a0,b3,b7,b4,c9,e5⟩
     ·rcases h.zero66 with a8|a8|a8|a8;exact vd1 Qw 0 a8 j;exact vd3 Qr 0 a5 a8;rcases h.alignedZero73 j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Qf 8 b6 u4 u1 erz s ezr o j v1 x y m n d t l;exact p17 Qf 9 d erz u1 u4 s u8 v1 j ut x y m n u2 t l;rcases alignedPay with d|⟨d,c1⟩;exact p17 Qf 10 b6 c2 u1 u4 s ezr erz j un x y m n d t l;exact p17 Qf 11 u8 c1 erz s ezr u2 u1 j ut x y m n u4 t l;exact p17 Qf 12 b6 o erz s ezr u4 u1 j un x y m n u2 t l;rcases alignedPay with d|d;exact p17 Qf 13 o u4 u1 erz s ezr b6 j un x y m n d t l;exact p17 Qf 14 d erz u1 u2 s ezr u8 j ut x y m n u4 t l;rcases alignedPay with d|d;exact p17 Qf 15 o u4 b6 u1 s ezr erz j un x y m n d t l;exact p17 Qf 16 d erz u8 u1 s ezr u2 j ut x y m n u4 t l;exact p17 Qf 17 b6 a8 erz re s a0 h.q.he.2 j ut x y m n u7 t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a0
      exact p17 Qf 18 b6 vr ez erz s u7 u2 j ut x y m n b3 t l
    ·exact p17 Qf 19 b6 ut ez ezr b5 s erz u1 j x y m n v1 t l
    ·rcases h.vCases with a0|⟨a0,b3,b7,b4,c9,e5⟩
     ·rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd8 Q06 0 h.so v4 u1 a8 u2 h.b0 az v1 l;exact vd1 Qw 0 a8 j;rcases h.alignedZero73 j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Qf 20 b6 j u1 ezr s v4 o erz u4 x y m n d t l;exact p17 Qf 21 u8 d u4 v1 s u1 u2 j ut x y m n erz t l;rcases alignedPay with d|⟨d,c1⟩;exact p17 Qf 22 c2 erz o u1 s u4 ezr j un x y m n d t l;exact p17 Qf 23 c1 erz u4 u1 s u8 ezr j v1 x y m n u2 t l;exact p17 Qf 24 b6 o u1 u2 s erz u4 a0 j ut x y m n t l;rcases alignedPay with d|d;exact p17 Qf 25 o u4 u1 erz s ezr b6 j un x y m n d t l;exact p17 Qf 26 d u2 re u4 s erz u8 a0 j ut x y m n t l;rcases alignedPay with d|d;exact p17 Qf 27 o u4 b6 u1 s ezr erz j un x y m n d t l;exact p17 Qf 28 d u2 u8 u1 s erz u4 a0 j ut x y m n t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a0
      rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd7 Q0n 0 vw vr u2 b5 a0 u1 a8 l;exact vd1 Qw 0 a8 j;rcases h.zero67 with o|o|o|⟨o,c2⟩|o|o|o;exact vd1 Qw 0 o j;exact vd3 Qr 1 o a5;exact p17 Qf 29 b6 u7 a0 ezr s vr o un j x y m n b3 t l;exact p17 Qf 30 b6 c2 u1 ez s vr u7 uv j x y m n b3 t l;exact p17 Qf 31 b6 o ez vr s u7 u2 uv j x y m n b3 t l;exact p17 Qg 0 o vr ez u2 s u7 b6 uv j x y m n b3 t l;exact p17 Qg 1 o b6 ez s u7 u2 b3 uv j x y m n vr t l
    ·rcases h.vCases with a0|⟨a0,b3,b7,b4,c9,e5⟩
     ·rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd8 Q06 0 h.so v4 u1 a8 u2 h.b0 az v1 l;exact vd1 Qw 0 a8 j;rcases h.alignedZero73 j a5 with ⟨o,alignedPay⟩|⟨⟨o,c2⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Qg 2 b6 j u1 ezr s o erz u4 v4 x y m n d t l;exact p17 Qg 3 u8 d ez v1 s u1 u4 j ut x y m n erz t l;rcases alignedPay with d|⟨d,c1⟩;exact p17 Qg 4 b6 c2 u1 u4 s ezr erz j un x y m n d t l;exact p17 Qg 5 c1 u1 u4 u8 s ezr erz j v1 x y m n u2 t l;exact p17 Qg 6 b6 o a0 u2 s erz u4 j ut x y m n u1 t l;rcases alignedPay with d|d;exact p17 Qg 7 o erz u1 u4 s ezr b6 j un x y m n d t l;exact p17 Qg 8 d u4 a0 u2 s erz u8 j ut x y m n re t l;rcases alignedPay with d|d;exact p17 Qg 9 o u1 b6 u4 s ezr erz j un x y m n d t l;exact p17 Qg 10 d a0 u8 u2 s erz u4 j ut x y m n u1 t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a0
      rcases h.noGPay with a8|⟨a8,c0⟩|a8;exact vd7 Q0n 0 vw vr u2 b5 a0 u1 a8 l;exact vd1 Qw 0 a8 j;rcases h.zero67 with o|o|o|⟨o,c2⟩|o|o|o;exact vd1 Qw 0 o j;exact vd3 Qr 1 o a5;exact p17 Qg 11 b6 u7 u1 ezr s j o vr un x y m n b3 t l;exact p17 Qg 12 b6 c2 ez vr s u7 u1 uv j x y m n b3 t l;exact p17 Qg 13 b6 o ez vr s u7 u2 uv j x y m n b3 t l;exact p17 Qg 14 o u2 ez vr s u7 b6 uv j x y m n b3 t l;exact p17 Qg 15 o ez b6 vr s u7 u2 uv j x y m n b3 t l
   ·exact p16 QF 4 v4 ezr s uv u2 erz v2 rb x y m b2 ez t l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩
   ·rcases h.zeros60 with ⟨j,a5⟩|⟨j,a5⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩|⟨j,a5,b5,b6⟩;exact p17 Qg 16 a5 v4 v1 az u4 s erz u2 v2 ezr x y m n h.pay.floor l;exact p17 Qg 17 rb u8 ez ezr u2 s a5 j ut x y m n u7 t l;exact p17 Qg 18 b6 erz u1 u2 s v4 u4 j ut x y m n u8 t l;exact p17 Qg 19 b6 ezr ez erz s u7 j un u1 x y m n u8 t l;exact p17 Qg 20 b6 ut ez ezr b5 s erz u1 j x y m n v1 t l;exact p17 Qg 21 b6 rb ez ezr j s u8 uv u1 x y m n u7 t l;exact p17 Qg 22 b6 rb ez ezr j s u8 un u1 x y m n u7 t l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n⟩
   ·exact p16 QF 5 rb v4 ezr s uv u2 erz v2 x y m n ez t l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a7,n,b2⟩|⟨a7,n,b2⟩|⟨a7,n⟩;exact p16 QF 6 uk ez kwz s u7 v7 uv v2 x n m b2 kz t l;exact p16 QF 7 ez kwz s u7 v7 uv v2 uk x y m b2 kz t l;exact p16 QF 8 uk ez kwz s u7 v7 uv v2 x y m n kz t a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hc
  have o:=h.q.hi
  have d:=h.q.he.1
  have u0:=h.q.hX
  have u1:=h.q.hL
  have u4:=h.pay.pos
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c6⟩|⟨m,s,c6⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with a2|a2;exact p17 Qg 23 a2 ie uk y o d u4 x u1 u0 s l um t hg;exact p18 Qh 0 m a2 ie h.so h.q.ha y h.b0 d o u4 av x u1 u0 s l t hg;exact p17 Qg 24 h.so m d her y h.b0 o ie u4 x u1 u0 s n um t cm;exact vd3 Qr 2 m j;exact vd3 Qr 3 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 4 m j;exact p17 Qg 25 h.so m d her y h.b0 o ie u4 x u1 u0 s n um t cm;exact vd3 Qr 5 m j;exact vd3 Qr 6 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 7 j m;exact vd3 Qr 8 l m;exact p17 Qg 26 u4 h.so ie her y h.b0 d cm o x l u0 c6 n um t ef;exact p18 Qh 1 hw u5 ie her y d cm o av x u1 u0 c6 l um t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 9 j m;exact vd3 Qr 10 l m;exact vd3 Qr 11 j m;exact p18 Qh 2 hw u5 ie d her y x cm av o u1 u0 c6 l um t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qr 12 j m;exact vd3 Qr 13 l m;exact vd3 Qr 14 j m;exact p18 Qh 3 hw u5 ie d her y av cm o x u1 u0 s l um t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.hc
  have d:=h.q.he.1
  have u0:=h.q.hi
  have v1:=h.q.hr
  have v2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=v1;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have l : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0∨(2*512≤L∧L<4*512)∨6*512≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨m,a1⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 QO 0 hk d h.so h.q.ha j x h.b0 ie u0 s av n m hX wax1 a1 lmu l hg
    ·rcases nearDiv53 nuq with o|⟨o,b3⟩
     ·have a8:=j
      exact p18 Qh 4 h.so hk d j x h.b0 u0 ie s n m hX wax1 a1 lmu um l hg
     ·have a8:=j
      exact vd2 Q07 0 b3 m hg
   ·obtain ⟨m,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 QO 1 hk d h.so h.q.ha j x h.b0 ie u0 s av n wax3 m hg b9 xmu l wax1
    ·rcases nearDiv53 nuq with o|⟨o,b3⟩
     ·have a8:=j
      exact p18 Qh 5 h.so hk d j x h.b0 u0 ie s n wax3 m hg b9 xmu um l wax1
     ·have a8:=j
      exact vd2 Q07 1 b3 m hg
   ·obtain ⟨m,a1,b2,b9⟩:=mixCell
    rcases nu with j|j
    ·have o:=j
     exact p19 QO 2 hk d h.so h.q.ha m x h.b0 ie u0 s av n hg j xmu b9 lmu l wax3
    ·rcases nearDiv53 nuq with o|⟨o,b3⟩
     ·have a8:=j
      have a6:=j
      rcases step53 k (85) with a4|a4;rcases h.fix with b1|⟨b1,c4,d6⟩;exact p18 Qh 6 hk ie h.so wax2 x h.b0 o a4 s b1 ut cm j wax1 b9 v2 l wax3;rcases h.cash67 with b8|⟨b8,d8⟩;exact vd1 Qw 0 b1 b8;rcases step53 a (5) with e0|e0;rcases splitGap53 h.q.hp (by decide) (127) with e4|e4;exact p18 Qh 7 um hk h.q.hv.2 o wax2 x h.b0 v2 h.so s cm j wax1 b9 n e4 l wax3;exact p17 Qg 27 ie hk a4 wax2 x h.b0 s n e4 cm uv wax1 b9 h.so v2 l wax3;rcases splitGap53 (remAeps73 a) (by decide) (2) with e4|e4;exact vd2 Q07 2 ay e0 e4;rcases splitGap53 h.q.hp (by decide) (127) with g1|g1;exact p18 Qh 8 hk h.q.hv.2 g1 wax2 x h.b0 v2 s o um cm j wax1 b9 h.so n l wax3;exact p19 QO 3 e4 hk a4 v2 wax2 x h.b0 g1 d8 um n cm ie wax1 b9 ya h.so l wax3;rcases h.fix with b1|⟨b1,c4,d6⟩;exact p18 Qh 9 a4 hk d b1 wax0 x u0 ie s ut hg j xmu b9 lmu l wax3;rcases h.cash67 with b8|⟨b8,d8⟩;exact vd1 Qw 0 b1 b8;exact p19 QO 4 n hk d d8 ie wax0 x av u0 lmu cm j xmu b9 a4 um l wax3
     ·have a8:=j
      exact vd2 Q07 3 b3 m hg
   ·obtain ⟨m,a1,b2⟩:=mixCell
    rcases nu with j|j
    ·exact p19 QO 5 hk d h.so uk j x h.b0 ie u0 s av n v1 cm b2 xmu lmu l wax2
    ·have o:=j
     have a8:=j
     rcases jlz with a6|⟨a6,c2⟩|a6;exact vd1 Qw 1 a6 wax0;exact vd1 Qw 2 c2 wax0;rcases splitGap53 h.modT (by decide) (0) with a4|a4;exact p17 Qg 28 h.q.hK hk d x u0 ie s v1 a4 wax1 cm b2 a6 ur l wax2;exact p17 Qg 29 h.q.hK hk d a4 ur x u0 ie s n wax1 cm b2 a6 v1 wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m|m;rcases nu with j|j;exact p20 Q0h 0 hk d h.so h.q.ha m u0 h.b0 ie cm s av n y2 hX y xmu2 lmu2 j l g0x0;exact p20 Q0h 1 cm hk d j h.q.ha m h.so h.b0 u0 ie n y s xmu lmu2 xmu2 y2 av l g0x0;rcases nu with j|j;exact p20 Q0h 2 cm hk m uk j h.so h.b0 u0 ie d n y2 s lmu v1 y xmu av l g0x0;exact p19 QO 6 h.q.hK hk d m ie u0 cm s v1 n y2 ur xmu2 y lmu2 j l g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hL
  have t:=h.q.hi
  have o:=h.q.hc
  have d:=h.q.hX
  have u5:=h.q.he.1
  have u6:=h.pay.pos
  have u9:=h.q.hv.1
  have v0:=h.q.ha
  have v5:=h.q.hp
  have v7:=high.w2
  have v8:=h.q.hv.2
  have w0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz : L<0∨(2*512≤L∧L<4*512)∨6*512≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q06 1 hw l h.b0 v8 u9 h.so v0 wax0 hg
   ·exact vd8 Q06 2 u9 v0 v8 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    exact p18 Qh 10 hw u9 u7 av ie h.so o h.b0 v0 hg l u6 wax1 d wax2 b2 x wax0
   ·obtain ⟨a7,a1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 v5 (by decide) (230) with s|s;exact p18 Qh 11 h.so l s ie av o h.b0 u6 hg v0 j u9 m d wax1 a1 x wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;exact p17 Qg 30 ie s t u5 cm o h.b0 wax0 u6 j a8 m d wax1 a1 h.so x;rcases step53 r (462) with a6|a6;exact vd9 Q0o 0 a6 h.so l s c7 u9 h.b0 wax0 hg ie;rcases splitGap53 v5 (by decide) (231) with a4|a4;exact p17 Qg 31 cm uv c0 a6 u6 o h.b0 wax0 h.so t j m d wax1 a1 a4 x;exact p17 QS 0 u5 a4 cm c0 t o h.b0 wax0 uv h.so j m d wax1 a1 u6 x;rcases splitGap53 v5 (by decide) (230) with s|s;exact p18 Qh 12 j l s ie u7 o h.b0 u6 hg v0 u9 h.so m d wax1 a1 av wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;exact p17 QS 1 j s t u5 u7 o h.b0 wax0 u6 a8 ie m d wax1 a1 h.so cm;exact p18 Qh 13 u5 h.so l c7 j o h.b0 wax0 hg a8 uv m d wax1 a1 u7 u6 t
   ·obtain ⟨a7,a1,b2,b9⟩:=mixCell
    exact p18 Qh 14 h.b0 l h.so u5 t o ie u6 hg av u7 un wax1 wax2 wax3 b9 x wax0
   ·obtain ⟨a7,a1,b2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (358) with s|s;exact p18 Qh 15 u9 h.so s v0 l o h.b0 u6 hg ie av j m wax1 wax2 b2 x wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;rcases splitGap53 v5 (by decide) (179) with a6|a6;exact p18 Qh 16 s l v8 a6 av o h.b0 la hg u6 j h.so m wax1 wax2 b2 x wax0;rcases step53 k (333) with a4|a4;exact p17 QS 2 a4 a8 u6 ie o h.b0 a6 h.so cm j m wax1 wax2 b2 u9 x wax0;exact p17 QS 3 ie a6 j u6 u5 o cm t a8 m wax1 wax2 b2 a4 x wax0;rcases step53 k (333) with a6|a6;rcases step53 e (0) with a4|a4;exact vd9 Q0o 1 l a4 u9 a6 h.so h.b0 c7 ie hg wax0;exact p18 Qh 17 l a4 u6 h.b0 uv a6 o h.so c7 um j m wax1 wax2 b2 hg x wax0;rcases h.fix with a4|⟨a4,c1,c8⟩;exact vd1 Qw 0 c0 a4;rcases step53 r (360) with b1|b1;exact vd5 Q0w 0 c7 b1 l a6 hg wax0;rcases splitGap53 v5 (by decide) (180) with b8|b8;exact p18 Qh 18 c8 b1 a6 l t cm o b8 c1 uv wax0 m wax1 wax2 b2 u7 j;exact p18 Qh 19 c8 t l b8 ie o u5 cm uv u7 m wax1 wax2 b2 a6 j wax0;rcases step53 r (358) with s|s;exact p18 Qh 20 u9 h.so u7 v0 l o h.b0 u6 hg j av ie m wax1 wax2 b2 s wax0;rcases h.uCases with a8|⟨a8,c0,c7,c3,d5⟩;rcases splitGap53 v5 (by decide) (179) with a6|a6;exact p18 Qh 21 s l v8 u7 av o h.b0 la hg j un u6 m wax1 wax2 b2 a6 wax0;rcases step53 k (333) with a4|a4;exact p17 QS 4 a4 a8 u6 ie o h.b0 a6 h.so j u7 m wax1 wax2 b2 u9 cm wax0;exact p17 QS 5 ie u7 a6 a8 u6 u5 o j t cm m wax1 wax2 b2 a4 wax0;rcases step53 k (333) with a6|a6;exact p18 Qh 22 l ie j h.b0 u9 a6 o h.so c7 um u6 m wax1 wax2 b2 u7 hg wax0;exact p18 Qh 23 j l a6 c7 uv o u6 hg a8 u5 m wax1 wax2 b2 u7 t wax0
   ·obtain ⟨a7,a1,b2,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6,d0⟩|⟨j,n,b5,b6,d0⟩;exact p18 Qh 24 n t u5 v0 lm g0x0 ie cm l u7 av wax1 d wax2 b2 w0 wax0;rcases jlz with s|⟨s,b3⟩|s;exact vd1 Qw 3 s wax1;exact p18 Qh 25 b6 t n u5 l o cm s j ut u9 d wax2 b2 v7 x wax0;exact p18 Qh 26 s t n u5 l o cm u9 j ut b6 d wax2 b2 v7 x wax0;rcases h.vCases with s|⟨s,b3,b7,b4,c9,e5⟩;rcases jlz with a8|⟨a8,c0⟩|a8;exact vd1 Qw 3 a8 wax1;exact p18 Qh 27 b6 cm v0 lm o t a8 s j ut n d wax2 b2 l x wax0;exact p18 Qh 28 a8 cm v0 lm o t n s j ut b6 d wax2 b2 l x wax0;exact vd6 Q0x 0 t b5 v7 h.q.he.2 s b3;exact p18 Qh 29 b6 t u5 l lm g0x0 n cm j ut wax1 d wax2 b2 ie x wax0;exact p18 Qh 30 b6 u5 cm n l g0x0 t lm j ut wax1 d wax2 b2 ie x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a7,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6,d0⟩|⟨j,n,b5,b6,d0⟩;exact p18 Qh 31 n t u5 v0 ie g0x0 lm cm l u7 av m d y7 a1 w0 wax0;rcases splitGap53 v5 (by decide) (170) with s|s;exact p18 Qy 0 b6 lm v8 n av o hg h.q.he.2 j un m d y7 a1 s x wax0;rcases step53 p (4239) with a8|a8;exact p18 Qy 1 b6 n t cm a8 g0x0 ie l j ut m d y7 a1 s x wax0;exact p18 Qy 2 l u5 t s o cm ie wax0 j ut m d y7 a1 n x a8;exact p18 Qy 3 b6 t cm n v7 o ie lm j ut m d y7 a1 l x wax0;exact p18 Qy 4 b6 t u5 l lm g0x0 n cm j ut m d y7 a1 ie x wax0;exact p18 Qy 5 b6 t cm n u5 g0x0 l lm j ut m d y7 a1 ie x wax0
    ·obtain ⟨a7,a1⟩:=mixCell
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6⟩|⟨j,n,b5,b6,d0⟩|⟨j,n,b5,b6,d0⟩;exact p18 Qy 6 n t u5 v0 ie g0x0 cm l lm u7 av m d wax1 a1 w0 ge8;exact p18 Qy 7 b6 l u9 n u5 o cm t v7 j ut m d wax1 a1 x ge8;exact p18 Qy 8 b6 ie cm n t o v7 lm j ut m d wax1 a1 l x ge8;exact p18 Qy 9 b6 lm u5 l n g0x0 t cm j ut m d wax1 a1 ie x ge8;exact p18 Qy 10 b6 t cm n u5 g0x0 l lm j ut m d wax1 a1 ie x ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qy 11 t l u5 g0x1 v0 lm h.b0 ie h.so u6 av u7 m d y y2 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qy 12 t g0x1 u5 v0 lm l h.b0 ie h.so u6 av u7 m d y y2 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qy 13 t l u5 v0 g0x1 lm h.b0 ie h.so u6 av u7 m d y y2 x g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
