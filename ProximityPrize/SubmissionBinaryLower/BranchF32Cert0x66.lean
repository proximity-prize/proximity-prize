import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.TLongNarrow68
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psidx199a0n0sb
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x1f6248faaf537e432ab64eec
def w1:_I:=0xb26a5b33530cdafaaa18c1c
def w2:_I:=0x3b5b653e0143c82a2f06056
def w3:_I:=0x18dcf32a0872f2952a642b64
def w4:_I:=0xb7076f427c4362e0ddf191b
def w5:_I:=0xa0e90b20f3e2848c1b553580
def w6:_I:=0x141d21641e7c5091836aa6b00
def w7:_I:=0xfa0747fda4000
def w8:_I:=0xcdf7187c1973dcdc4bf2300
def w9:_I:=0x2ee15d7f8ec000
def wa:_I:=0x26cd4acaba50abdbeee018
def wb:_I:=0xe1e317614a20
def wc:_I:=516510402951426
def wd:_I:=42318934697903
def we:_I:=0x92a535e96db0
def wf:_I:=0x5323b0ece452b07270692
def wg:_I:=0x16b97c072498c107fe22e8
def wh:_I:=0xd00168be626ecf1fa9d00
def wi:_I:=0x58da19325efca
def wj:_I:=0x227b9c1e24c21f272c643d
def wk:_I:=0x1dd17ef2d65acb1d10ec7dc00
def wl:_I:=0xc0307071ae587e995a87140
def wm:_I:=0x2711233fa1a000
def wn:_I:=0xd9c3ff336207aa63bc78b20
def wo:_I:=0xa9f42292fd9d4fad9b1d5380
def wp:_I:=0x5814a5945ab06
def wq:_I:=745096398233184
def wr:_I:=483714815248656
def ws:_I:=0x73776f35b70d
def wt:_I:=0x36f440dec12321a144109c10
def wu:_I:=4689299944623966
def wv:_I:=0x7df68cf21e82e4ec773d00
def ww:_I:=0x21916ed13ac4eba5d227000
def wx:_I:=0x4896aa6676028e213ed2e60
def wy:_I:=0x250ec11144c7cba1cd0495e2
def wz:_I:=0x122a9d565a04d8e930b8365f
def wA:_I:=0xa4dcc29c436964e3cc31d430
def wB:_I:=0x502cbfd877f090711019b5e68be03b2ac189ee40
def wC:_I:=0x6f2c4333ce5762e5670dc1a6
def wD:_I:=0x367fd8030e0e8abb9228a31d
def wE:_I:=0x2ef831a4e240339908b0b469
def wF:_I:=0xeec6b7547c1429502e4ef3ed84a9c215981fac20
def wG:_I:=0x17b405143a860960a505b3835cab1a89076ad840
def wH:_I:=0x6721d7cb39fc93ae939a50f3846d9686168a1b9
def wI:_I:=0x14add2db3f17fd439b6728900
def wJ:_I:=0x4d100e67a6f20d79f41c24dd2675c63c07160c0b
def wK:_I:=0x1efbe657559e484383f3c000
def wL:_I:=0x7e6ac5c138203203701e6811ee3b3830278f2c0
def wM:_I:=8797093744640000
def wN:_I:=0x753369bee4e000
def wO:_I:=0x157bcc0b06e46ddac3f000
def wP:_I:=0xf96b12c6acf81157513b6
def wQ:_I:=0x19b004cd37a6047dfc09619f0cd1ecbead075959
def wR:_I:=0x22609d43bdfedbe4dbde1afbd6cf322cb22e093
def wS:_I:=0xc7ffd036bcb3c80cce24a5a81c3739366d52d2d6
def wT:_I:=0xc805d3315000
def wU:_I:=0x7467e0602ef20393cca048
def wV:_I:=0x8ce894eea6c09acb1a121d3b
def wW:_I:=0x42aa9abce99142aeef618c8d5ebd13122470f0f2
def wX:_I:=0x306997e875c750e97e2cdc000
def wY:_I:=0x442c74156dca4317fa68b8
def wZ:_I:=0x270043a3b274c6d5efd700
def w00:_I:=0x4f9792717eb1631aba1a514f2c38960732b53960
def w01:_I:=439854687232000
def w02:_I:=-0xc33024b91d6e8
def w03:_I:=0x9f2f24e2fd62c6357434a29e58712c0e656a72c0
def w04:_I:=0x695c456f8dec5a05bac400
def w05:_I:=6597820308480000
def w06:_I:=0x5dc2baff1d8000
def w07:_I:=0x6772d45a6e465d75852cb7
def w08:_I:=0x131a23257a90f910a78b6fac99f919c4499c2240
def w09:_I:=0x5cf3b30600dad8ca8bdb4000
def w0a:_I:=0x1316ace697ab0d2a13d6e5800
def w0b:_I:=0x17b88f97390bbab3e32163200
def w0c:_I:=0x913cc7b96155f2bc7a8694000
def w0d:_I:=-0x8bbec2f83c65b1f44ad760b6
def w0e:_I:=0x7d03a3fed2000
def w0f:_I:=0x239bd603855000
def w0g:_I:=0x4b022f327e000
def w0h:_I:=0x4729aec5ab23301ba96429600
def w0i:_I:=0x64b44c73b04ec2f17675000
def w0j:_I:=0x65e0bb728dafdb037d9253988a85dec188960c0
def w0k:_I:=0x74ae0bd7b09a1057720296c0
def w0l:_I:=0x66fb8c3e0cb9ee6e25f9180
def w0m:_I:=0x179e3a6d65b88aec565b700
def w0n:_I:=0x4073642114ad49904bd000
def w0o:_I:=0x1dd8d6ea8f82852a05c9de7db0953842b303f5840
def w0p:_I:=6077943662772288
def w0q:_I:=0xabde605837236ed61f800
def w0r:_I:=0x1fd63a93cc46f471173dba1fab49d59c7aaee3c0
def w0s:_I:=0x9aeb7fb4ac17695193c2c000
def w0t:_I:=0x153e84525fb3a9f5b363aa700
def w0u:_I:=0x1afbaa7a41e62605767ac00
def w0v:_I:=0x7b7d69975bdccf5ca6b800
def w0w:_I:=0x18b108513cbb96359b0b78e00
def w0x:_I:=0x13c14d04ea9c50e11304c00
def w0y:_I:=0x10c7e6aa2f4e407b6946c00
def w0z:_I:=0x32f05db946d7ed81bec929cc4542ef60c44b060
def w0A:_I:=0x218fcd545e9c80f6d28d800
def w0B:_I:=0x6b6afc3722762545d3b000
def w0C:_I:=0xd32dd5d86b52355186c34900
def w0D:_I:=0x175dab01282d061bc4f3000
def w0E:_I:=0x292c5a04c035bd7a308665c17f2ad56971c774f40
def w0F:_I:=-0x365cb4b55d9ce42a068a9a62e81e3f6a7f010e26
def w0G:_I:=0x4a56e179890c3aba7f44f1600
def w0H:_I:=0xdb97356eabc947e102ccc95d50e472325ed26fc0
def w0I:_I:=0x6b62499d36f3ec4b2b2800
def w0J:_I:=-0xa1b8de3517f37eaddd8362
def w0K:_I:=0x318f40fbb0b2d1d1aa2df6400
def w0L:_I:=0x112c54459c5afa82654530c50
def w0M:_I:=0x16af154004e0cc6a63a1e7e0
def w0N:_I:=0xb949c55657e6fa290116ed6a
def w0O:_I:=0x5ad512afc2183c8df3990fdb
def w0P:_I:=0x9180903f342f6ad628a91ac00
def w0Q:_I:=0xb27f41e5e87340920f7660800
def w0R:_I:=0x3257b3fe8deac1723bd4400
def w0S:_I:=0x4a1318f3b632c2a0d1226aa00
def w0T:_I:=0x46520c3f562000
def w0U:_I:=-0xdf867a7b8a9a4f7dcea895fe
def w0V:_I:=0x82ec1d085d36998f5ac9b018
def w0W:_I:=0x3f206ed8aedfecdb83776100
def w0X:_I:=8213434520442624
def w0Y:_I:=0xcaa2b752351c8e385d8500
def w0Z:_I:=0x4fded4ed210f4eb99112800
def w10:_I:=0xf7df32baacf2421c1f9e000
def w11:_I:=0xead8f8386b4101fd2b73860d
def w12:_I:=0xe0b0e47199defb344139e2c00
def w13:_I:=0x6d323ee15d68680bcc06f1c00
def w14:_I:=0xfb58c1b5ee25d7f15fe42400
def w15:_I:=0xef55baaed3405007ca3bb2c0
def w16:_I:=0x40c7929af400c0
def w17:_I:=-0x249906e2b584b8
def w18:_I:=5768605816627200
def w19:_I:=0x769acdf41d3aa5836fa6efa00
def w1a:_I:=0x94adc2f312187574fe89e2c00
def w1b:_I:=0x47173713b60f84bfbcc311400
def w1c:_I:=0x405d37a6c7f43504d7bbaf00
def w1d:_I:=-0x127a0836df4b03ba64b0f6580
def w1e:_I:=0xac6a0c96b7ca9bc3ddf531
def w1f:_I:=0xc20275f5a3935b4baa6078
def w1g:_I:=0x19fb274a0759d723c320da
def w1h:_I:=0x719f6c23b6fbc527f6ae88
def w1i:_I:=0x410070bb7ec2a0b9e51100
def w1j:_I:=0x279235ac2a6158fd08500
def w1k:_I:=0x1f1276075163e90a8d632013b69280cf418ff1540
def w1l:_I:=0xcda51ca00421f054619789400
def w1m:_I:=0x11b26c70218aaae29327927f2
def w1n:_I:=0x333c4a835f9000
def w1o:_I:=0x9ba066a535d00
def w1p:_I:=0x172783cc613966e15f42800
def w1q:_I:=0x46190103788712534ed9000
def w1r:_I:=0x3c6749686ee934ea4846800
def w1s:_I:=0x14240f4a567626fd17b1000
def w1t:_I:=0x5de3fe74896ae52f8d6a800
def w1u:_I:=0x18c7a07dd85968e8d516fb200
def w1v:_I:=0x5a95730f518fadf66720dac00
def w1w:_I:=0x1ca69c1b3d5c14c2dd49d0680
def w1x:_I:=0x24b24310165a9b63784146480
def w1y:_I:=0x1b0724de88f70c4388974ffc80
def w1z:_I:=0x8ccae434d705917b068be640
def w1A:_I:=0x98cdeb3bf1eb19649c345780
def w1B:_I:=-0xb7076f427c4362e0ddf191b
def w1C:_I:=0x4e22467f434000
def w1D:_I:=0x4df175de160d856b49628e
def w1E:_I:=0x154de446b24f34f77e40b98
def w1F:_I:=0xc30152327c47e22daf3300
def w1G:_I:=0x5f82afbb64d4dd5345b92e5f01dd80d5700cab40
def w1H:_I:=0x28d4bfd9a2616ff2b356a160
def w1I:_I:=0x3a9011dc92e5fbb13f739a000
def w1J:_I:=0x1ebe3fb02adf519bc54793789
def w1K:_I:=0x204822e31848dd43c234b05c0
def w1L:_I:=0x1df7dd519ef328c81a92288b4
def w1M:_I:=0x54582421b730635482c9f41a4
def w1N:_I:=0x9f85a016a36629f15e602e72
def w1O:_I:=0x42d1cd80f6b4ebf0e1ed349cc
def w1P:_I:=0x324ad58982a16f093cd6604a
def w1Q:_I:=0x6402e998a800
def w1R:_I:=0x36b197bf7be000
def w1S:_I:=0xd2b88adf1bd8b40b758800
def w1T:_I:=0x20ecd5b2dc59dc21ca5d400
def w1U:_I:=0x62c68118950d94655f17c00
def w1V:_I:=0x50f2ff6ec5b272106370400
def w1W:_I:=0xcbb5c0b69e1e387f67fd800
def w1X:_I:=0x7bd6ebc97d0ee9c5d6eb000
def w1Y:_I:=0x104bdb04aa0dbf4e8e75761f
def w1Z:_I:=-0x8ce894eea6c09acb1a121d3b
def w20:_I:=0x5273668adb69cb47d74beb00
def w21:_I:=0x114c408e6c233b0c8060d7080
def w22:_I:=0x360e49bd11ee1887112e9ff900
def w23:_I:=0x3e81d1ff69000
def w24:_I:=0xa7d72a1625d89a3d1ac3000
def w25:_I:=0x2053e25c4275fd34b99df93
def w26:_I:=0x2460761e0eaba11e2ff2168
def w27:_I:=0x2ebb5602505a0c3789e6000
def w28:_I:=0x19782edca36bf6c0df6494e622a177b06225830
def w29:_I:=0xf20ff78a4ce4948f76e04c000
def w2a:_I:=0x593fa0f2f439a04907bb30400
def w2b:_I:=0x714d6c61fe68dfc912138d00
def w2c:_I:=0x29ff39179a8c000
def w2d:_I:=8355291385748992
def w2e:_I:=0x6852cde77ac494c355a90
def w2f:_I:=0x35b609452ff336329460800
def w2g:_I:=0x8b299eb8238faa88800
def w2h:_I:=0xfe83034d7764a6c16cf820
def w2i:_I:=0x3200a15d4dae8583d495000
def w2j:_I:=0xef69f2c8f38248e8e9570
def w2k:_I:=0x24d48d85bd38d6b372b4000
def w2l:_I:=0x14226dcd7a4dbc4e1817800
def w2m:_I:=0x1dc34b36e1c43919262278
def w2n:_I:=0x163d6e4ec791f4d80cd9cb5
def w2o:_I:=0x4df63aa6fe22770f4042000
def w2p:_I:=-0xa3161e2018d6ac7e139fcf28b85abe3f7d032a72
def w2q:_I:=0x4bfcf1065255482707000aa214edc81b2d2e0f40
def w2r:_I:=0xd687847da490aee9dc46d6673ab6bc317f8b1ea4
def w2s:_I:=0x13cbe145c756c7edf33f59400
def w2t:_I:=0x308030151165239cb8385e400
def w2u:_I:=0x3b63a3d1560457c9d9be0bc00
def w2v:_I:=-0x29e936f729fceee796bf9c1fa
def w2w:_I:=0x7b7529962fa9ef0c07395c600
def w2x:_I:=0x2939b3456db4e5a3eba5f580
def w2y:_I:=0xb2122fba03cb587e8d12102
def w2z:_I:=0x127a0836df4b03ba64b0f6580
def w2A:_I:=0x2a6a4c9e49e440
def w2B:_I:=0x3e81d1ff690000
def w2C:_I:=7282849780633600
def w2D:_I:=0xa1207a52b3b137e8bd8800
def w2E:_I:=0xa1b8de3517f37eaddd8362
def w2F:_I:=0x27829a09d538a1c22609800
def w2G:_I:=0x41d9ab65b8b3b84394ba800
def w2H:_I:=0x2881c8e17786672fabcf700
def w2I:_I:=0x3276b8f44af3cebdb139a26
def w2J:_I:=0x2e2f260247b4c6814188011fe7e8d91c1de013d80
def w2K:_I:=0x3fac7527988de8e22e7b743f5693ab38f55dc780
def w2L:_I:=0x24298e0738b6b4731f84ca63166cd1b6c5aed6100
def w2M:_I:=0x1877f9ed62d28b8030c9c1f99db0a6078401fadad
def w2N:_I:=0x2e79d983006d6c6545eda000
def w2O:_I:=0x2c08ae8a941c305f7825a9227
def w2P:_I:=0x3384fcd0d510ef872fcf924f0
def w2Q:_I:=0x440d3fc00ea2653f2ae5b7a0
def w2R:_I:=0x22bdd500307b4ee7b0344c83e
def w2S:_I:=0x1107f380f4648b5a9dacb2f91
def w2T:_I:=0xb759c8150b3f772bd47e0e7f8
def w2U:_I:=0xde5886679caec5cace1b834c
def w2V:_I:=0xba167b23ad96a59a52e1b573
def w2W:_I:=0x3d411196161c507a80eee9980
def w2X:_I:=0x85f53e1b4995903e03e83800
def w2Y:_I:=0x2a55220ea0995a85c413859f2
def w2Z:_I:=54981835904000
def w30:_I:=9456875775488000
def w31:_I:=0xeeca23b75f46ee
def w32:_I:=0x25f124ed577360
def w33:_I:=6933245685230736
def w34:_I:=0x4ee7d454e69356
def w35:_I:=0x677053a01ea65
def w36:_I:=0x68fe0ebb025e000
def w37:_I:=0x3a0ac11e242440
def w38:_I:=0x527d3383141000
def w39:_I:=0xe82d391d469a0
def w3a:_I:=0x88f6ca1c3e99a0
def w3b:_I:=7815499907706610
def w3c:_I:=0x4696f74e672a0
def w3d:_I:=806191358747760
def w3e:_I:=0x92cd13f741d0a
def w3f:_I:=0xc071b959866b
def w3g:_I:=0xc355b03e282000
def w3h:_I:=0x815e9102a2d000
def w3i:_I:=4647308193976886
def w3j:_I:=-0xd93787f7d5f565a0274d88
def w3k:_I:=-0x10d23da6c3a69a3f3b13362
def w3l:_I:=0x25fe825f69f55aaa9188f00
def w3m:_I:=-0x1e52a9a9f47da7c09988a26
def w3n:_I:=0x573b2147bffbe4aeced000
def w3o:_I:=0x7904463c9936b9ccd63300
def w3p:_I:=0xa7cf02a5d90e84d21cc3800
def w3q:_I:=0x194befd29dc7c3a51f131400
def w3r:_I:=0x7db40f3fa8c761972fb5b46
def w3s:_I:=0x6e450216e6bea31d2424700
def w3t:_I:=0x1738e8c49a01f3d6b825a000
def w3u:_I:=0x8945eccd3d86191d90fa800
def w3v:_I:=0x4e62bb0f39e02b4add34900
def w3w:_I:=0x13fed8f82fb78fc67df9df00
def w3x:_I:=0x135658761adf5bb0bbacef2da8d48c392439e52b
def w3y:_I:=0x10f321f4f419a4b179b8c12a48f9b3cd5a1a344c0
def w3z:_I:=-0x6df439e1e0261bc917671759c2347f52b0c62048
def w3A:_I:=-0x1126beb1b7a0b98b0eb9757f8
def w3B:_I:=0x2d62fe69ee6adbdae64a0e4000
def w3C:_I:=0x5f611a8525c4fc4eae3ae2dfd
def w3D:_I:=0x1fcb08d70c96fec4e4be4b9ff
def w3E:_I:=0x4a6bdb8c23ad1a5ea5341e800
def w3F:_I:=0x6b680ad23263bbd252b34f400
def w3G:_I:=0xd2d116281d2c58370f7ab1dfd
def w3H:_I:=0x926bf8e3fcdd341683f46d800
def w3I:_I:=0xb1f2f288fe6854206c2b2b000
def w3J:_I:=0x2109bcf3e57d4bc45265c84000
def w3K:_I:=0xc4b708c9430aacd415ed9e400
def w3L:_I:=0x16dbc95dcc943c188a33d71dfd
def w3M:_I:=0x1d8efc97efb46d1b105a3e1400
def w3N:_I:=0x4a1d8222898f97439a092bc4
def w3O:_I:=0x31e5206d9d0fbeb890ad7ad80
def w3P:_I:=0x12162ee413759642ff903c00
def w3Q:_I:=0x1ecb63061ed25b8bfd26efe80
def w3R:_I:=0x128a9c8e5a8f192f555c689f3
def w3S:_I:=0x295ba5b67e2ffa8736ce51200
def w3T:_I:=0xb653170bf6475bdd38fbd880
def w3U:_I:=659782030848000
def w3V:_I:=-0x3cff0b79d93288
def w3W:_I:=0xc08c2205a2da00
def w3X:_I:=0xdd756c7949bc0
def w3Y:_I:=0x5dc7a0ea19918
def w3Z:_I:=-7282849780633600
def w40:_I:=0x3ad3e3700d69952a1246300
def w41:_I:=0x2947a3edd45a4dec9cf9000
def w42:_I:=0x3a2a1fcafed6850eba51f0e
def w43:_I:=0x86ea5463497ebe1b5065c00
def w44:_I:=0x16f713d733d07b6c4577316
def w45:_I:=0x2d72f80e4931820ffc45d0
def w46:_I:=-0x7bd6ebc97d0ee9c5d6eb000
def w47:_I:=0x331b915bd4cc9a8bb137cb5
def w48:_I:=0x4d55e80bf8ec71ed500b30249597a72037764b040
def w49:_I:=0x14962d02601adebd184332e0bf956ab4b8e3ba7a0
def w4a:_I:=0x6dcb9ab755e4a3f0816664aea87239192f6937e0
def w4b:_I:=0x8fd93500107e79533e952a25e273e663b6e7b5c0
def w4c:_I:=-0x1b7d0e78780986f245d9c5d6708d1fd4ac318812
def w4d:_I:=0x31eae4feb94d5aa9f5a516c00
def w4e:_I:=0x1a94215085380c97acdb31800
def w4f:_I:=0xfabbd0c2b0db2c7d1db5c400
def w4g:_I:=0x7be6227539bf0c8c2972e7a00
def w4h:_I:=-0x45da06469b5038d75094aedf6
def w4i:_I:=0x163d069dc57aff08a4ef4cee00
def w4j:_I:=0x1956607f829781ea6b9000000
def w4k:_I:=0x1767c27680073a2ac6cb5cf400
def w4l:_I:=0x2128b112892b4c18139ba600a
def w4m:_I:=-0xb27f41e5e87340920f7660800
def w4n:_I:=0x15abdeb3f88aaa09838de5540
def w4o:_I:=0x28acd999f15631479a1776d40
def w4p:_I:=0x1129ecb5021efd125ba9840
def w4q:_I:=0x2ae8cfc4854d78ade527ca00
def w4r:_I:=0x894f65a810f7e892dd4c20
def w4s:_I:=0x157467e242a6bc56f293e500
def w4t:_I:=0x393252c4c6d50ee6455b7d87
def w4u:_I:=0x3c0f2323867ba78fec4a3640
def w4v:_I:=0x351c4acdef4128e640792a180
def w4w:_I:=0x37c13c8009f4046e5527bc8c
def w4x:_I:=0x9ceb6ce56ca1774fd58f8a9c
def w4y:_I:=0x128c8fa360652e8d2eb1e1ae
def w4z:_I:=0x7c50bfd22a3ebce9d3f4d8f4
def w4A:_I:=0x6491a6f4986d92d7911541700
def w4B:_I:=-0x2bab9ced92dfc79c57634e38e
def w4C:_I:=0x415a93212103f0b6bf9e828
def w4D:_I:=0x8a9f59d8553b37e682b58380
def w4E:_I:=0x60764f6b127321655301400
def w4F:_I:=-0x1951ed7656d2581d70a1f680
def w4G:_I:=0x4a2a72396a3c64bd5571a27cc
def w4H:_I:=0x2b3e7c4052490c65e0741d0d
def w4I:_I:=0x283a42c83cf8a12306d54d600
def w4J:_I:=0x49e25b5d651b1b792e780740
def w4K:_I:=0x5a1f6335da085fdb9782c8380
def w4L:_I:=0x42637c2e1e4cd910abc84bef3
def w4M:_I:=0x211979b2fc14bff576266b480
def w4N:_I:=0x67af14e9d55118f2d3cd8340
def w4O:_I:=0x4665f4de6ab319fd4bf547680
def w4P:_I:=0xc8963d09ad7000
def w4Q:_I:=0xbb8575fe3b000
def w4R:_I:=5624420796928000
def w4S:_I:=0x4a592ded48348
def w4T:_I:=0x668313c63e7400
def w4U:_I:=5231800516480288
def w4V:_I:=0x31881b4630f6a2
def w4W:_I:=0x2de6403ae47960
def w4X:_I:=0x2e5e3acead3000
def w4Y:_I:=0x3d7b8c9da5e000
def w4Z:_I:=0x38b75120bfd5e7d831d0000
def w50:_I:=0x6b50e4695fef7a55da1800
def w51:_I:=0x55ef302c1b91b76b0fc00
def w52:_I:=0xc58d02312a1b28cabe2f800
def w53:_I:=0xef9c7ec7632dec2cb337800
def w54:_I:=0x79855aa46693358f036e500
def w55:_I:=0x119abfb5d9c40af8ea83f800
def w56:_I:=0x114bae15e70086255f181a29beb3753415c44a240
def w57:_I:=0xa0597fb0efe120e220336bcd17c076558313dc80
def w58:_I:=0x12bc3f54723b9d85212e67f43dcc4ad5d205c5e00
def w59:_I:=0x13e5e49c5fac58c6ae869453cb0e2581ccad4e580
def w5a:_I:=-0x9ed28adcd672e72ad19cb2667716c0d4fbebb58
def w5b:_I:=0x2d0cf44322abdf71de99c08679a8d39c08a454cc
def w5c:_I:=0x207d232b9106e677cfb7d2c00
def w5d:_I:=0x50eadf5863b0a6279ec51800
def w5e:_I:=0x3cf31b995e74eab8fa9496800
def w5f:_I:=0x1d0c27f1e04463bf4bb484000
def w5g:_I:=0x7bef995d5679210e0fcf000
def w5h:_I:=-0xd18e12d3d1f0aa85f1be0c9e2
def w5i:_I:=0x29e936f729fceee796bf9c1fa
def w5j:_I:=0x46f55ee90a4152a6e274201fa
def w5k:_I:=0x56b254f55a138949dc85c62a0
def w5l:_I:=0x97ddf3aeea27b96a9b8d1780
def w5m:_I:=0xcd240a6a372af8c0c4a7d440
def w5n:_I:=0x34c990f9c857a8a4ae3032080
def w5o:_I:=0x1d317ec2b85de7fcc1f0e24c0
def w5p:_I:=0x2173f1199f92690effe4a454
def w5q:_I:=0x5e26daf00dfa7ac98022ecc4
def w5r:_I:=0x4a96d97e1958d7bf7f2c822c
def w5s:_I:=0x166c0f246a3902881ce86c680
def w5t:_I:=0x7d8923eabd4df90caad93bb0
def w5u:_I:=0x41df374bec6e023213d66a0c0
def w5v:_I:=0x31b9e65410e5e52a54c856c8
def w5w:_I:=9756825077579712
def w5x:_I:=0x66789506bf2000
def w5y:_I:=0x42dcbf0339d000
def w5z:_I:=4648593626562834
def w5A:_I:=0x4d21da5a432340
def w5B:_I:=0x67fd5796a77f40
def w5C:_I:=0x50d4584d2ac00
def w5D:_I:=4949375019436872
def w5E:_I:=0x8ca1142c1efc0
def w5F:_I:=0xb741994ca496a2
def w5G:_I:=0x249906e2b584b8
def w5H:_I:=0x23ac5fa3ac302e48b303b00
def w5I:_I:=0x163bc4150fc5ebd2f33e000
def w5J:_I:=0xb54093f4ed69523df4f800
def w5K:_I:=0xebbfb751737b0e6c04800
def w5L:_I:=0x275d0c0ba988e789e543100
def w5M:_I:=-0x3289c570977c179655390ea
def w5N:_I:=0xa1066284f12a8cf8c3f000
def w5O:_I:=0x2b4b9316b7af8dde76f3800
def w5P:_I:=0x3f6fa2610e25b4db8ea4800
def w5Q:_I:=0x35a87234aff7bd2aed0c00
def w5R:_I:=0x76172422fc9ab69dafc9300
def w5S:_I:=0x1f7857e427189ceb75049000
def w5T:_I:=0x770d2cdb8710e4649889e
def w5U:_I:=0x38409a7fbb56c3cd3ab7100
def w5V:_I:=-0x227b9c1e24c21f272c643d
def w5W:_I:=0x11394ee166dc5c9134196508
def w5X:_I:=0x2ec41385406e83405f3b22
def w5Y:_I:=0x8858e82adb94862ff4d170
def w5Z:_I:=0x23829877a7dc21521b28221f97e006d61265b53c0
def w60:_I:=0x2502a4189d78e290449e285e6a52a1ec4e9e825c0
def w61:_I:=0x1af8b9f00317b6bf9bbbf7e71a75bb32b24b72140
def w62:_I:=0xcbc176e51b5fb606fb24a731150bbd83112c18
def w63:_I:=0x1ef381427ca0954dbea3af2b0fdef5e641a14e8c0
def w64:_I:=0x1afd0c1d8e7ad082229af1a198d69a86f66d44940
def w65:_I:=0x37665513c0cbc5018563f5ebb05d989d50e8ffa7d
def w66:_I:=0x470530ef4fb842a43650443f2fc00dac24cb6a780
def w67:_I:=0x93ca133a7f0f480404e669ffb2e91d26c6003f80
def w68:_I:=0x6269ac1b5ad51002c0e1e79413670713522fa97f
def w69:_I:=-0x93ca133a7f0f480404e669ffb2e91d26c6003f80
def w6a:_I:=0x9ec14f68791a212880f329a79b7882bacb3c4080
def w6b:_I:=0xb269678fd2de7a923b34a52ea5715ae0fbe9d050
def w6c:_I:=0xb7791880da17138961ba9824bb9f10e1db31216c
def w6d:_I:=0x64c4137be17816da9921d8608320e0c50e80e44b
def w6e:_I:=0x1e05c38bc307d5d10cd31b6e94d3bfbb6208d7ef0
def w6f:_I:=0x2f711f2e72177567c642c6400
def w6g:_I:=0x31066c9f70dca392ea9fd1400
def w6h:_I:=0x4f60bfee870d9ceebb1a74000
def w6i:_I:=0x4fbc63f18fa825c7069194800
def w6j:_I:=0x16fb1fab2b7ac539fd52c4c00
def w6k:_I:=0x33d5da25122be8564114c400
def w6l:_I:=0xad4610e85acf77d453d46400
def w6m:_I:=0xe8613f8f02231dfa5da42000
def w6n:_I:=0x4ae5a17b334a53bc15bdf6400
def w6o:_I:=0xfccedff7c0b57b28bf10bc4c8
def w6p:_I:=0x6cd69ade54cddf33808fd1400
def w6q:_I:=0x95c0aefc2be80ffde0ef44400
def w6r:_I:=0x1cbe92e9bc8b30942e871c400
def w6s:_I:=0x261b07cda758e34c0f43e0800
def w6t:_I:=0x33acef5d84f2dfeeed64384
def w6u:_I:=0x2760d00c5eaf72ee5693c2e80
def w6v:_I:=0x37dcb9ee4c1398d1effa433cc0
def w6w:_I:=0x5b26be9bf8c42dfd7d5c8a7300
def w6x:_I:=0x3ee4ab9b81c6b17e407a1ddd40
def w6y:_I:=0x40fe2354285171a51b75314080
def w6z:_I:=0x44b15399a25a8a382ed861ad80
def w6A:_I:=0x1fa1d500a08ae3beaff0eb5ac0
def w6B:_I:=-0x191352d486936ad58a1b7ce712
def w6C:_I:=0x136e554791a28751e6b3cc640
def w6D:_I:=0x337dc61f065cf73712fc8c0
def w6E:_I:=0x21d0fc5f5f7727f6c2f6487c80
def w6F:_I:=0x54aea9df17592b71adc09c97c0
def w6G:_I:=0x1ce98e90556fbccd423969040
def w6H:_I:=0x6c287725ce8a03e5df42c16cc0
def w6I:_I:=-0x1b163c91bcd30c7db0d95a5f12
def w6J:_I:=0x2b914a261c9e1b33b79a2e040
def w6K:_I:=0x46cccacd5a920847a13046c0
def w6L:_I:=0x3248d37a4c36c96bc88aa0b80
def w6M:_I:=0x690416cfaab78d839c05a380
def w6N:_I:=0x1056a4c84840fc2dafe7a0a
def w6O:_I:=0xeae42e56508311d79a350380
def w6P:_I:=0xdc9373cd4baa8d7bcef70600
def w6Q:_I:=0xf65b1830f692dc5fe9377f40
def w6R:_I:=0x2cef144bdba61cb9b93466ef3
def w6S:_I:=0xcc1bfa9f0459e6f922930fb6
def w6T:_I:=-0x126973df6406ee4574058410d
def w6U:_I:=0x1e2bb2162dba78da451ffa080
def w6V:_I:=0xc92b56260a85bc24f3598128
def w6W:_I:=0x49e820db7d2c0ee992c3d960
def w6X:_I:=-4938044940671904
def w6Y:_I:=0x3b0c84c34cb000
def w6Z:_I:=0x99b4df8a1eb000
def w70:_I:=0xa9555409f8f000
def w71:_I:=0x640c86b6a3ad00
def w72:_I:=0xa4f14153048e040
def w73:_I:=0x30ba30b65a1fc0
def w74:_I:=0xcde56e0ae384dc0
def w75:_I:=-0x26e05c41e335878
def w76:_I:=0xabe5017e60c000
def w77:_I:=4712598874363488
def w78:_I:=9111145746683488
def w79:_I:=0x5efa52374ae740
def w7a:_I:=0xbb474e23936ec0
def w7b:_I:=9482288942239360
def w7c:_I:=0x2af9405f983000
def w7d:_I:=5498183590400000
def w7e:_I:=0xb72caad18d8bc0
def w7f:_I:=0xbb8575fe3b0000
def w7g:_I:=0x64307dc3a8b900
def w7h:_I:=0x365c61d024d000
def w7i:_I:=0xeff527916d40
def w7j:_I:=-0x4d9f23ce61b000
def w7k:_I:=0x75a9cc4db4cc0
def w7l:_I:=0x1b2fd1087773000
def w7m:_I:=97407674690076864
def w7n:_I:=86770422388266658
def w7o:_I:=0xbf83c68ed5840
def w7p:_I:=0x98cf3fc26a3000
def w7q:_I:=0x3c09b5a27ce4b8
def w7r:_I:=6599166692582496
def w7s:_I:=0x296df738b02f40
def w7t:_I:=0x146444a66cdef5b61b35000
def w7u:_I:=0x2c33f25f45a712b440d800
def w7v:_I:=0xf481afd3f51389297ceb00
def w7w:_I:=0x15c5e439670c2e4bbd3bc00
def w7x:_I:=0xbc9e91af79052ab1551c00
def w7y:_I:=0x2bfb59d61450706a450b800
def w7z:_I:=0x9cf8b1589f0ac4e34858e8
def w7A:_I:=0x81e2b944270ea99b64da800
def w7B:_I:=0x6707fa365e712049efee800
def w7C:_I:=0x3550499adb249c8065c5800
def w7D:_I:=0x9606c88e7d84d0987c8b800
def w7E:_I:=0x5f12b389a73b61c53e2800
def w7F:_I:=0x716ffcd93c49869e281000
def w7G:_I:=0x18c15942478f77a52f03900
def w7H:_I:=0xa0f9569e0fe73780c72400
def w7I:_I:=0xd6d5f86e44ec4a8ba76000
def w7J:_I:=0x2af798160dc8dbb587e00
def w7K:_I:=0x53e78152ec8742690e61c00
def w7L:_I:=0x2494e35345882b8a19b8800
def w7M:_I:=0x9ba24457ceaa238a4cc800
def w7N:_I:=0x6ccbc4a2de69a324129800
def w7O:_I:=0xd618885185af36248b2000
def w7P:_I:=0x142e44cf46418d9489db800
def w7Q:_I:=0x1d5e77d3e11d71878a96d00
def w7R:_I:=0x299c54cd43f2013f999500
def w7S:_I:=0x670315bfc9f7e03cf122000
def w7T:_I:=0x225c2072e92ac1d9b853700
def w7U:_I:=0x35e123ef196f50ad355c9f5
def w7V:_I:=0xc4d13c3a4fac85b17a4f500
def w7W:_I:=0xa4a02c7e4dc14ca8f3d2400
def w7X:_I:=0xc8090b68a75bc0cb50ba00
def w7Y:_I:=0x3ca0c4dcc31e0c87a53e258
def w7Z:_I:=0x81e7c47224c133b2cfa442
def w80:_I:=0x2381d1cb292ead9c7d168a8
def w81:_I:=0x1450233a979cd23a1795500
def w82:_I:=0x34733d26ebd3b033185cf000
def w83:_I:=0x2b64363d21edfb3e7d6f300
def w84:_I:=0x45e2d9ceb1937318e928800
def w85:_I:=0x1791c2dbefa5624c58f211d2
def w86:_I:=0x14a3d1f6ea2d26f64e7c800
def w87:_I:=0x12304d513b6e84c3321fc000
def w88:_I:=0x86a9f7142cd0de5403a7700
def w89:_I:=0x6101113248eaa08160cb800
def w8a:_I:=0x15fdc37247c88aec9ade900
def w8b:_I:=0x8712ec98e6f7f4e0e26400
def w8c:_I:=0x19ad8eab7b9b328fc0a3700
def w8d:_I:=0x5ce130d71dcb2f546130400
def w8e:_I:=0x2b84eb2940276e84b349c3
def w8f:_I:=0x2019281534f526678d6b963cfef1f51a174fba2e0
def w8g:_I:=0x1717930123da6340a0c4008ff3f46c8e0ef009ec0
def w8h:_I:=0x87990fa7a0cd258bcdc6095247cd9e6ad0d1a260
def w8i:_I:=0x9659d22394724517ad661d335e233ef1f07faa80
def w8j:_I:=0xbd632d28d496070b3b80b5fdd4aacf20621e7140
def w8k:_I:=0x827fdf9cb9b83d5659895fddf3ae2028155fe48f
def w8l:_I:=0x4e2efe1d5daea00a75248e1fe97d7755c065f7500
def w8m:_I:=0xb50041d5d71d79299d325fd3fe16c90fff890b6e
def w8n:_I:=0xf77fe6197d4b45a9433250dcda27a3f9244dd3a
def w8o:_I:=0x3c68108bae6681ab8e9826bef8734623f967fd00
def w8p:_I:=0x29d762c56822b2aaab28cdb4de5e29766d0721384
def w8q:_I:=0x432c88ea9c2bcfb81b9e6f7b145d0ca027fb4b8c
def w8r:_I:=0xd6a12cd221e436c4ee4dfdc221c56c79c694a1d5
def w8s:_I:=0x21e21cd3e9b5c69e3eb30000
def w8t:_I:=0x2fccc3317ab1fe4011b9e6c00
def w8u:_I:=0x2daea1643c16a1d62dceb6c00
def w8v:_I:=0x18f5727f5ca6ad54fad28b600
def w8w:_I:=0x1899ce7c540c247caf5b6ae00
def w8x:_I:=0xeb4bc500079312e875bc6ee2
def w8y:_I:=0x1a6b9becbf441d0614e3657b1
def w8z:_I:=0x1b3b6572c2401d8356f93bc000
def w8A:_I:=0x1ee9647d4ca3c2eab64957c90
def w8B:_I:=0x14d84c99b6b0628b0352944f2
def w8C:_I:=0xa37f88092a2ba032b679e957
def w8D:_I:=0xa740efc40d7ddf2de7425c00
def w8E:_I:=0x2bc005cb50a52445017042400
def w8F:_I:=0x3adda6e4b69f2edc5ca101c00
def w8G:_I:=0x135d6ff69582ed2a327858000
def w8H:_I:=0x3df7ccaeab3c908707e7800
def w8I:_I:=0x312eeee96bddb8474364d5c00
def w8J:_I:=0xf7df32baacf2421c1f9e0000
def w8K:_I:=0x8d4f0ffaa99a34f934f5a4000
def w8L:_I:=0x4963cd91a184509f1d9419e41
def w8M:_I:=0x2510605c492253b912e42ae200
def w8N:_I:=0x55dda55c0dc6e48bfa59f3d90
def w8O:_I:=0x716b6a401863fe13f2298760
def w8P:_I:=0x39e70daafb782e2cd0572a312
def w8Q:_I:=0x1c6295d6eca792ec5c1fd4f47
def w8R:_I:=0x4ba4fd5b38076e6cd52617c000
def w8S:_I:=-0x15d421f6108911c3492e76a5ce
def w8T:_I:=0x20bb0742174da663d6b26c06
def w8U:_I:=0x18189fae7ff6f73d2a44ce800
def w8V:_I:=0xcaac0411eba1192023308408
def w8W:_I:=0xcf3dd4cfa4fe71263dfd7cc00
def w8X:_I:=0x12301207e685ed5ac515235800
def w8Y:_I:=0x350e6bb45691814fb3e34dc00
def w8Z:_I:=0x25098c79db196150689135500
def w90:_I:=0x164abb570ef56c5e060a19a580
def w91:_I:=0x6965f163158aa68b9efb3b1280
def w92:_I:=0xdfe5e2742a6d56f50fb571900
def w93:_I:=0x4178cbfc00f613b66716510980
def w94:_I:=0xa510a90822dc30837637938de5
def w95:_I:=0x3063c01a38c94fa3c48b3bee80
def w96:_I:=0xbaa69d06a0bad8b86847dc0b00
def w97:_I:=0x51b2305846c0588a04ebb34000
def w98:_I:=0x6646c289ba25fda844b7eb680
def w99:_I:=0x5cbc2d77e5eb48c022dc075b0
def w9a:_I:=0x7a7e3f8ce7244fd81a03e420
def w9b:_I:=0x3e88e5cd241127a109f7bced6
def w9c:_I:=0x1ea7e981b7e82e098236dbc05
def w9d:_I:=0xf3f88398561b8a1861a1eb00
def w9e:_I:=0x39b7fdd17bb3adf4309fe7800
def w9f:_I:=0x2c9fd0797a1cd02483dd98200
def w9g:_I:=0x48cccc8ee0489ced2fa40df54
def w9h:_I:=-0x2ef831a4e240339908b0b469
def w9i:_I:=0x3e077e6139dce1de1ba091d1
def w9j:_I:=0x15d4553aa78532aa9d219b7f0
def w9k:_I:=0x14b1fa910dad287218264fe70
def w9l:_I:=0xfa7350d1c0e90ba504b82840
def w9m:_I:=-0x12d862d45d1c5f3bdcc6ec6d8
def w9n:_I:=0x44a7b2d4087bf4496ea6100
def w9o:_I:=0x7111d3695f90c86ae6c918a8
def w9p:_I:=0x5834e03f571dd5d5bc64ed44
def w9q:_I:=0x32527acf35e6becc60d7b5bc0
def w9r:_I:=0x72a2025e3f63e5ca4329c280
def w9s:_I:=0x28b8168a82d9deb3c5bd01380
def w9t:_I:=0x608bd37a2bee4f8743998680
def w9u:_I:=0xc117a6f457dc9f0e87330d00
def w9v:_I:=0x1fc7a04725ed6093fdb7de680
def w9w:_I:=0x387b4b558458cb83647d8bf55
def w9x:_I:=0x3b4ef2b314cd4f1152efaf2c0
def w9y:_I:=0x661a411a8786727dcf4d584700
def w9z:_I:=0x347256ab5c438b9692de0cc480
def w9A:_I:=0x370ed224d6a0f7935a7da3ca4
def w9B:_I:=0x9af54855c1ac3f6ba2e425ad4
def w9C:_I:=0x1251343e2263eac50482dba8a
def w9D:_I:=0x7ac2f09f89b78dc0814e963dc
def w9E:_I:=0x634fd4de5685cdce78de970500
def w9F:_I:=0x170191f049c43a7da0ed5de00
def w9G:_I:=0x5923d4dec2848c55569eacfb00
def w9H:_I:=0x5d105db1af812a58859a17e540
def w9I:_I:=0x8108b7c5fdcf7becb91855bd80
def w9J:_I:=0x780c44d5dfcb366b65063fc0
def w9K:_I:=0x31678fd9c3e44ccdef35bcde80
def w9L:_I:=0x4a5fbbf561530ef3e7338d90c0
def w9M:_I:=0x14dde79b7c71362ca741f3240
def w9N:_I:=0x67a1e93c147ad82b88178f1ec0
def w9O:_I:=-0x1a14c7b321b33ba99d7a6ba312
def w9P:_I:=0x68a1a861d14bb6a5348dcf8
def w9Q:_I:=0x19a4814d46e55f181894fa88
def w9R:_I:=0x1c49c28bc2d63ad66b85bae60
def w9S:_I:=0xa7220d0127113467891036fc0
def w9T:_I:=0x863757afbe1728370e6832300
def w9U:_I:=0x6ea7da1cc0f2e37e53483320
def w9V:_I:=0x7d419f7b9d6c9ca321be8bc0
def w9W:_I:=0x3eef0e97b2719fedfac2e40
def w9X:_I:=0x2409151550b097bcc0f953c0
def w9Y:_I:=0x3c57642c5b74f1b48a3ff4100
def w9Z:_I:=0x170d96c719a18a2159e1d3b80
def wa0:_I:=0xa1bb8af1bb8a5c50dd2a6f8
def wa1:_I:=0xb75d80ae558084df21d86900
def wa2:_I:=0x2cf1941533bf4f4265db9957e
def wa3:_I:=0x93094d9d33271c57dd7e5769c
def wa4:_I:=0xa5720496e3ebbb9ff23b8041a
def wa5:_I:=0xef18d06d3d735f81e38fd470d
def wa6:_I:=0x83f49deb413ead132886ef3
def wa7:_I:=0x300c1c1c6b961fa656a1c500
def wa8:_I:=0x2dc1dbd09f10d8b8377c646c
def wa9:_I:=0x11af2df171c192ecc12b95ee87
def waa:_I:=0x4cde59fd6f60f583b378e44d9
def wab:_I:=0x2c9a96ccd4c336beaa863070
def wac:_I:=0xed6d94f8050f20a8bc18158
def wad:_I:=0x6373cca821cbca54a990ad90
def wae:_I:=0x7732a83347676f01b5847780
def waf:_I:=0x8bbec2f83c65b1f44ad760b6
def wag:_I:=0x65206e60f79ff88afc99f7b6
def wah:_I:=0x200fa2c41a0edeebf47543ef3
def wai:_I:=0x22efb0be0f196c7d12b5d82d8
def waj:_I:=0xeecfecf5ff85df7ee01d112
def wak:_I:=0x501340ad165d7b426119afbd
def wal:_I:=0x4ed85cf932f57d4a3fb131d68
def wam:_I:=0xb753ee54e0e464765777455c
def wan:_I:=0x420475021147b0a7e8c53cb78
def wao:_I:=0x724405674c0d0617313cca26
def wap:_I:=0x69618863df5e0bf6a490d46a8
def waq:_I:=0x64203550c399a080731722de8
def war:_I:=0x2a5085dfc1ffde6903a37c320
def was:_I:=0x859eba4e25ad5c268ae046800
def wat:_I:=0x696bf9737f3b6dbef9bf5e4e
def wau:_I:=0x4e0e87e674559fcdaa6ad4c4
def wav:_I:=0x19f7fc4b208da7927492a25a
def waw:_I:=0x127397c75adcf29a1ebe43c50
def wax:_I:=0x5a1c1ab64b22b0a06139f500
def way:_I:=0xae0aa6263b24a21428bd2fbc
def waz:_I:=0x3191df6adf4de1e7f7e88db00
def waA:_I:=0x93375c8a9f7a8df201b289cbb
def waB:_I:=0x32653af1bcbc00
def waC:_I:=0xd2d0d9a1376f40
def waD:_I:=0x386e4718d33400
def waE:_I:=0x255473e64a4c00
def waF:_I:=5762918728349238
def waG:_I:=9896730462720000
def waH:_I:=7697457026560000
def waI:_I:=4978306944692288
def waJ:_I:=7540279455228992
def waK:_I:=0x1cdead46a8cac80
def waL:_I:=0x9fe5079bf4df340
def waM:_I:=0xebcb9d08b4a6680
def waN:_I:=0x2487aa232116d00
def waO:_I:=0x90ebac0f34ec040
def waP:_I:=9316970390347712
def waQ:_I:=0xc51b2c82f8c0dc0
def waR:_I:=-0x24ec4db1e7ed878
def waS:_I:=0xb1258e49e61000
def waT:_I:=0x91e4a54a319000
def waU:_I:=0x630dc68a222400
def waV:_I:=0x85497bb9d0f340
def waW:_I:=-0x4eee5be533c0b8
def waX:_I:=484833778326536
def waY:_I:=614802939753464
def waZ:_I:=0x4984367646d0a0
def wb0:_I:=6917642057998432
def wb1:_I:=8434394670263296
def wb2:_I:=0xa6e77ea669c00
def wb3:_I:=362699074376704
def wb4:_I:=0x4c49734877e040
def wb5:_I:=0x8466f0d9ff7f0
def wb6:_I:=0x45aed03d0d000
def wb7:_I:=0x3a99b4df727000
def wb8:_I:=98967304627200000
def wb9:_I:=0x7f0fbd26b9b20
def wba:_I:=0x527cee534db30
def wbb:_I:=380870412281127
def wbc:_I:=0x53881e679380c0
def wbd:_I:=0x6d632f7ef7c000
def wbe:_I:=0x26df6b06098e86
def wbf:_I:=0x44162ce8478b00
def wbg:_I:=0x399eaf51d1f500
def wbh:_I:=0xaf0518cb26000
def wbi:_I:=0x402847961ffd0
def wbj:_I:=0xcd85825a28f0e
def wbk:_I:=296232542885321
def wbl:_I:=0x46459de067cfc0
def wbm:_I:=0xc445cec55bf400
def wbn:_I:=0x436d22d0459c60
def wbo:_I:=0x8a1f16cab1c5e0
def wbp:_I:=0x6616eaad281c20
def wbq:_I:=0x4d27293a98f960
def wbr:_I:=-0x6f562997c8140
def wbs:_I:=0x4d9f23ce61b000
def wbt:_I:=8704816896490496
def wbu:_I:=0x5cbe8e9c6bc300
def wbv:_I:=0x54c63b3e367c00
def wbw:_I:=0x54722f5e0d8b36
def wbx:_I:=0x87e06a419adca
def wby:_I:=0x6a9a6ff8acebc0
def wbz:_I:=7477529682944000
def wbA:_I:=0x40af4881516800
def wbB:_I:=0x85b97e0673a000
def wbC:_I:=0x5a4d6dc3013000
def wbD:_I:=-0x58da19325efca
def wbE:_I:=0x677eda6882400
def wbF:_I:=0x45d98e7e02770
def wbG:_I:=-0x3d1dac0a21b779925b70826
def wbH:_I:=0x355bf93f06c236ae0332800
def wbI:_I:=0x2411e49d9af3fe7de89ed00
def wbJ:_I:=0xa13a92207637e2d8b72000
def wbK:_I:=0xbe6f7636254cd1e513aa0
def wbL:_I:=0x29ce86b82ee64584989d60
def wbM:_I:=0x3072240d75aeec0bb7b0480
def wbN:_I:=0xc48916c42d34b00eb89780
def wbO:_I:=0x6bb943a06a0a2615c07800
def wbP:_I:=0x1428f3c0eaef670a167d800
def wbQ:_I:=0xad53bb6ec380f43c076300
def wbR:_I:=0x2dac476b7487bd97805400
def wbS:_I:=0x345c1893f819528fda1b0200
def wbT:_I:=0x23085ec06fcb35fc89167100
def wbU:_I:=0x1c6b2ddf7eae88a3891a2300
def wbV:_I:=0x465aaeb298887c569372e00
def wbW:_I:=0x30a9db1906aed967c8a9500
def wbX:_I:=0x3bd5bb616878b823a8b53400
def wbY:_I:=0x89528b8bef079dac1b12c0
def wbZ:_I:=0x7667682cec844e02b5300
def wc0:_I:=0x1f3872e2bab227661cd59f80
def wc1:_I:=0x127ae841955a02fe8a471a80
def wc2:_I:=0x11261ca785e40a409ee02c40
def wc3:_I:=0x2d568cff3155b99d85bb080
def wc4:_I:=0x1ba2a491cc4d64897b5dbc0
def wc5:_I:=0x9606c88e7d84d0987c8b80
def wc6:_I:=0x2896d9e54c3495008f844800
def wc7:_I:=0x825de5eb25e72cf2b8b18
def wc8:_I:=0x3dbeb4cbadee67ae535c00
def wc9:_I:=0x36732c9bc617d92d5451800
def wca:_I:=0x9555605244bb835daeda000
def wcb:_I:=0x8c320206f10e24a69db2000
def wcc:_I:=0x27445cd4a664b9457236800
def wcd:_I:=0x1dc0d016f280269946b19da
def wce:_I:=0x23e6be10c50fb3ad4b3a000
def wcf:_I:=0xe9a8ae0b91c23d15b17e000
def wcg:_I:=0x1d98a697d311bb4b608c9000
def wch:_I:=0x9fbda9da421e9d732225000
def wci:_I:=-0x3276b8f44af3cebdb139a26
def wcj:_I:=0x1880486d43c43100de3ac00
def wck:_I:=0xd35f9d73895b4212e56580
def wcl:_I:=0x802594c3728a25b1a54880
def wcm:_I:=0x5b5292a1cd0ada1cbdf3080
def wcn:_I:=0x1135a9978c376b01363eb00
def wco:_I:=0x23fb34517e470fe682e6200
def wcp:_I:=0x65515ba91a8e471c2ec280
def wcq:_I:=0x1634c0882cd0c13b207d80
def wcr:_I:=0x839befbe2e1b2e2a674300
def wcs:_I:=0x1a7783880bf6a0bfdb03a80
def wct:_I:=-0x6772d45a6e465d75852cb7
def wcu:_I:=0x23a82230150a3c6146ec526
def wcv:_I:=0x2fb4bf86cc15e1aaacb96a8
def wcw:_I:=0x1da064ce6405217a1dceee0
def wcx:_I:=0x2c379482a219f25c5a0bfa0
def wcy:_I:=0x14995a153c61677003b08a0
def wcz:_I:=0xc591f2d249f11d7f43e80
def wcA:_I:=0x47591e3a7ea90729d1fa429
def wcB:_I:=0x20c69c15dce4e12d69205d8
def wcC:_I:=0x24c082ca2a81721db83f738
def wcD:_I:=0xd22485cc4c8e73161e4038
def wcE:_I:=0x30f3e91117df866dec94af1
def wcF:_I:=0x28165fec3bf84838880cdaf345f01d9560c4f720
def wcG:_I:=0x3834bdfd56b2d88f638b37dcb964e081761151a00
def wcH:_I:=0x89e9311a8bea376204994f7b8641b862a714e223
def wcI:_I:=0x1d3c040d539b21cfc7cf3ff59eef254ec3c5df8c0
def wcJ:_I:=0x15008ef44cca68ea676065012a57e3255b4aa7600
def wcK:_I:=0x46693558c4abf3a7aec6ebbdcde3dc05b4b9400
def wcL:_I:=0x57d7b7c9ee62b6e22ae97222c6dede0018cb4cc0
def wcM:_I:=0x8703e240a78df83577c6a4bae825f94741fced80
def wcN:_I:=0xb8fc99d3484b47d0c0944741f7cc916006d2dd40
def wcO:_I:=0x69650761c999e4b60679f5f2cb93fb58d41da3e0
def wcP:_I:=0xafaf6f93dcc56dc455d2e4458dbdbc0031969980
def wcQ:_I:=0x17e0abeed9353754d16e4b97c07760355c032ad00
def wcR:_I:=0x2e1f258fbd56bb0e52eaf06f51de8de03a0b7060
def wcS:_I:=0x73d4605ad74316c64c447a2ab460a96408afb120
def wcT:_I:=0xc118b4702bce5ab95bc2af817dce095b28cf280
def wcU:_I:=0x5979ea17e3766a7d7adb18e2f5ef108a96c63200
def wcV:_I:=0xec0f540b3ad0ecc713756311459f90886caaf640
def wcW:_I:=0x14c1a336f42f1285a9f0cbee83860dcd8b9b05d80
def wcX:_I:=0x5d537c1ac6dcff0a70bdcafab3b71ac32190b160
def wcY:_I:=0xe7b0ecc9fee13035697e9c48a952c463cfb30280
def wcZ:_I:=0xec17801f8b2bef6fe46b0b04863102242afe9680
def wd0:_I:=0x2075b2ab5cf83203315b348a12da91f8f7f2ecdc0
def wd1:_I:=0x14d5505b08fd64d6aace7bec2d9b15f5ab634b4ba
def wd2:_I:=0x80701802163e1675ec2ee81b40199fb96124bebd
def wd3:_I:=0x27815dcc618a0fa1130980859a72818f0c5cbdc0
def wd4:_I:=0xabe31252b5fa4b784b5686eb320bfadf7ae62df
def wd5:_I:=0x18df5dc377976ef85a283968bdd1aee23fd8a1ee0
def wd6:_I:=0x492c321fd62f97036422f2c180bf73a3144d586c0
def wd7:_I:=0x1e340845d73340d5c74c135f7c39a311fcb3fe80
def wd8:_I:=0x44151a1feedccb9ad201487220e522bb902e73b00
def wd9:_I:=0x1214c7039c5b5a398fc265318b3668db62d76b080
def wda:_I:=0x3285b8e549a17a48cdd75f2b2ebccba095570460
def wdb:_I:=0xdfc70440d164902b0be674a1c7d6e541f32e4ec0
def wdc:_I:=-0x4e2efe1d5daea00a75248e1fe97d7755c065f7500
def wdd:_I:=0x541f2c2ea9c399902c5f966a9d3d9872cd7488580
def wde:_I:=0x77660549ecbf7813ec9d0febb386d51095f4c697d
def wdf:_I:=0x17ac65a51a92c0e1677016bfba9559e40c43ce280
def wdg:_I:=0x845214d8e73a93a970b344f1e546a2e733bb6246
def wdh:_I:=-0x36fa1cf0f0130de48bb38bace11a3fa958631024
def wdi:_I:=0x2689edeba092bb0b248905899b340fb97f0dc82c
def wdj:_I:=0x10fe69b2568e3336f7d313e9b08dbeae7edc96d44
def wdk:_I:=0x19c7fd4d526281ec4c553dc1ac0ecbbf491d70b6
def wdl:_I:=0xced544d05d990ec22a99019561bf2e3828e2184a
def wdm:_I:=0xb15f091c09e6731b4f4d05785eef76833c5fb712
def wdn:_I:=0x1638de3ef885c0e4fa75d98474e9b1060c25a5a6
def wdo:_I:=0x58ea10f1c435122a469efe9ed4cb53808acb782b
def wdp:_I:=0x6af0695d70415eb802110d400
def wdq:_I:=0x75a38848ab909c80ef51c9600
def wdr:_I:=0x1b993f70b5c5563b8b34caa00
def wds:_I:=0xc5884289e5dcb1acd85bc700
def wdt:_I:=0x35f0529d5c2d7e34ab871a2e80
def wdu:_I:=0x19cd70ad5dbef4343266c8df80
def wdv:_I:=0x42cfc23399a0351130500dc00
def wdw:_I:=0x971fb4d07fb93d9320cb66d00
def wdx:_I:=0x4975e2b7c69b5366c2ff52580
def wdy:_I:=0x613482488b777d6be43edcb80
def wdz:_I:=0xa14a0fa1834fb8a97a3225f00
def wdA:_I:=0x5152d6881cb3d8b2cb35f900
def wdB:_I:=-0xac36b177106a0b9b41c163dee
def wdC:_I:=0xab1bbcf763b14bdcf05a50000
def wdD:_I:=0x357834aeb820af5c010886a00
def wdE:_I:=-0x53a3c623e043f46795e9526fa
def wdF:_I:=0x6e714f31d3dac3c0c701400
def wdG:_I:=0x103e9195c883733be7dbe9600
def wdH:_I:=0x143a5294f92aa2b1b4065a80
def wdI:_I:=0x393b6d455ce111f715db0580
def wdJ:_I:=0x49b27f22ad3c9c479f34cd200
def wdK:_I:=0xc358dc1aac6a02a80ee84a800
def wdL:_I:=0x5e4cf6c8244cc266ede74e000
def wdM:_I:=0xbed049add724d19db34ddcea9
def wdN:_I:=0x140319ed6040b54fd3a2d9e00
def wdO:_I:=0x605dc75657bfa67acab7a2b200
def wdP:_I:=0xdf404788f09eb89f24837a010
def wdQ:_I:=0x126e414403f6a61670f38c660
def wdR:_I:=0x968bf056276bab4150e2a0e62
def wdS:_I:=0x49cd1f2ecdb3b13355ec5ce1f
def wdT:_I:=0xc4acf9205e79b8b490963dc000
def wdU:_I:=-0x38c125195e312e2ef178ce157e
def wdV:_I:=0x63dbcc199fef3dc9538dd400
def wdW:_I:=0x199b2cb82f81e106c7b135400
def wdX:_I:=0x42024399c4915262163fd000
def wdY:_I:=0x1cb09430dfc746732bf18b800
def wdZ:_I:=0xbfec9a650fcdd896f5976b00
def we0:_I:=0x23a583e952ac3cdd5010c900
def we1:_I:=0x11d2c1f4a9561e6ea8086480
def we2:_I:=0xd050c0d8bece0baf2062de400
def we3:_I:=0x2e31a28bb16bbaa231c382400
def we4:_I:=0x2d3059373ba566741704800
def we5:_I:=0x11fb180c745dba89ddb7d52400
def we6:_I:=0x3f26d6ad8eced66a46e053000
def we7:_I:=0x7e177b347e0b04a63fec529ff
def we8:_I:=0xa053e8eceb440fbe472baa01
def we9:_I:=0x52db2c55e894502e7dc9a3800
def wea:_I:=0x4f42d3c63dcc57123eaa30713
def web:_I:=0x774148eeecfef82b4c0c3e400
def wec:_I:=0x1cabd5df9b6f4a34e4eb63800
def wed:_I:=0x204a41465313e22d1c5442b9ca
def wee:_I:=0x511f4849c2e6a7d2e19059c00
def wef:_I:=0x2b6212e1adfc08d9be2a35c00
def weg:_I:=0x4bdf360d3f02ef518de208800
def weh:_I:=0xfe1d5e75bef8787df3b787400
def wei:_I:=0x15bba4786ce2500907d24e000
def wej:_I:=-0x1d0c27f1e04463bf4bb484000
def wek:_I:=0xb44975f51377eccb88ca03000
def wel:_I:=0x12f64f0544a641decaff2be000
def wem:_I:=0x84a2c44a24ad30604e6e98028
def wen:_I:=0x90b177209bacb217fc81e00
def weo:_I:=0x23fcf87c1a957020285f921c0
def wep:_I:=0x1ba1f34a12221ec31c56e980
def weq:_I:=0x239ba2afa4205089495da300
def wer:_I:=0x16f8a38700d5cbe1e52919080
def wes:_I:=0xf9eec42f73c96d986ae7840
def wet:_I:=0x31588c0b0672f55ec86cce380
def weu:_I:=0x6d5a6198d70013d02a3ae40
def wev:_I:=0x13ee51d6b93c4b0375df034e0
def wew:_I:=0x1f245968ee58cc47845339820
def wex:_I:=0x1b30800952f4a552bdf7f0ba0
def wey:_I:=0x132e2166478df284dc847c3a0
def wez:_I:=0x292cd62918eff4f92942adbe0
def weA:_I:=0x8b84a44841fc9bf676acd1a0
def weB:_I:=0x4c7e78650ca1fe0ee8a5c9b4
def weC:_I:=0x3743e69424443d8638add300
def weD:_I:=0x2e70e2045acb7ae02d229da80
def weE:_I:=0x2ede3c65f3a27af3fd4cd88c0
def weF:_I:=0x76817c8dda86acd29e625f80
def weG:_I:=0x1f00ebe6ba089b0ad2631b060
def weH:_I:=0x15c8a5130e4f0d99dbcd17020
def weI:_I:=0x138ecdd3b752ce3c52046de0
def weJ:_I:=0xd83b2b55b21bee6f7348c680
def weK:_I:=0x3450d430e8a5db529a46e7c0
def weL:_I:=0x35e38fe2f312613f303a900
def weM:_I:=0x2e4708c2b47e9ec1d82b7300
def weN:_I:=0x18cb6f40224c3667a358c5a40
def weO:_I:=0xae1f644acb295295ae5751a9c0
def weP:_I:=0xa05481de2f09df843ceab06c0
def weQ:_I:=0x17c15f4da6ef3ce0fc721701c0
def weR:_I:=0x3448419e4d899ef318e91c5980
def weS:_I:=-0x3f2a6e6660849ddaeab5cce5aa
def weT:_I:=0x1c8c01ceb0996c62290ded0680
def weU:_I:=0xa2f5149a6518af194a2e09c0
def weV:_I:=0x8b7bbf27270a5e909fabffe80
def weW:_I:=0x4da22e44dc4ee7b4f8ca66ba0
def weX:_I:=0x2e78e33fe18d1c1b185a55fdb
def weY:_I:=0x30cc4c8cdd447824effc4c140
def weZ:_I:=0x2b26fcc75264f13b1462723380
def wf0:_I:=0x28db2bd35dec83a792f0a29580
def wf1:_I:=0x2d4d012808164399a5304931c
def wf2:_I:=0x7f7f487a684330f0dd84a09ec
def wf3:_I:=0xf1234b4be5235d2b5f0875d6
def wf4:_I:=0x65019bdac252f97dfc36f0464
def wf5:_I:=0x51b657a6bbd9074f25e1452b00
def wf6:_I:=-0x237b6f810755d22f0700af8e36
def wf7:_I:=0x476b3af812767f005f930550
def wf8:_I:=0x1ce98e90556fbccd42396904
def wf9:_I:=0x67651e483b77f2520903cad00
def wfa:_I:=0x45c11aebe0dd246e2309350
def wfb:_I:=0x1bd28a24a5ec483b89ad4430
def wfc:_I:=0x247663b36730251b53a0cf1c0
def wfd:_I:=0x8f0809e467023cee512f4c0
def wfe:_I:=0x2745de446d35e9bdb6fba5a00
def wff:_I:=0x1ad181dad3506b6caf38de40
def wfg:_I:=0x225164dc774ca28a299d4b51
def wfh:_I:=0x34820b67d55bc6c1ce02d1c0
def wfi:_I:=0xd56b1688c93e4b4de9580740
def wfj:_I:=0x104608a4c62e049a64b637dc0
def wfk:_I:=0x1106391537dc5d18fe10bef00
def wfl:_I:=0x3cd03d584a716bd87d6a45ca
def wfm:_I:=0xbb4b61f87274e61e9500a680
def wfn:_I:=0x2729b28de264b98154053f48
def wfo:_I:=0x66fb8c3e0cb9ee6e25f91800
def wfp:_I:=0x6bc3d31f89991a0e38db92a82
def wfq:_I:=0x2f0ca6da1ccf4e09a5a74b3
def wfr:_I:=0x693606e9e78baf8391d1c0c34
def wfs:_I:=0x5023117bd301cfe67dcd4b81a
def wft:_I:=0x5b83b7a13e21b1706ef8c8d8
def wfu:_I:=0x5074859079f142460daa9ac00
def wfv:_I:=0x59352d99a9866d7d550c60e0
def wfw:_I:=0xfb1247d57a9bf21955b27760
def wfx:_I:=0x1dadb29f00a1e415178302b0
def wfy:_I:=0xc6e79950439794a953215b20
def wfz:_I:=0xa0e90b20f3e2848c1b5535800
def wfA:_I:=0x293300ea2cb54498e2c5eac9c
def wfB:_I:=0x6f3fab561f5a971c002a73bb2
def wfC:_I:=0x1840325c676580c898d5700f2
def wfD:_I:=0xd6f8cf36473f5e1cbe813054
def wfE:_I:=0x11c9afef846a32ec8ab6661f3
def wfF:_I:=-0x60764f6b127321655301400
def wfG:_I:=0x99fc52aefb4e4305a933fda0
def wfH:_I:=-0xccc49f97a841e57c2552c8e0
def wfI:_I:=0x976e7bba7f628f9b943a5a60
def wfJ:_I:=0x16b08c16bb5147654bc30d180
def wfK:_I:=0x43132314d95d7832ff714780
def wfL:_I:=0x656eff557fce01d4e6ffeeb2
def wfM:_I:=0x23262f9075e460ace136f0da
def wfN:_I:=0x1a5a8d1bac987abe503378b40
def wfO:_I:=0x4505aaa9f7de7c1426e84b80
def wfP:_I:=0x7b17b75d846976c404727f80
def wfQ:_I:=0x101d2020b9ca2a6e83839fb00
def wfR:_I:=0xfa833ef73ad93946437d1780
def wfS:_I:=0x177aac6998ff6062c6a081ef3
def wfT:_I:=-0x4b618b5174717cef731bb1b6
def wfU:_I:=-0xcc1bfa9f0459e6f922930fb6
def wfV:_I:=0x1f8bae262ecda03ee14cbd000
def wfW:_I:=0x6b371f45a39c03a3d5764540
def wfX:_I:=0xb9543d9c157d912fa338efc0
def wfY:_I:=0x1ded0ace626f950443f38ba00
def wfZ:_I:=0x5a0b7d75db16a1186f313840
def wg0:_I:=0x8612672ac1dee18ece59f080
def wg1:_I:=0x11bf6327c153c24427daea100
def wg2:_I:=0x45c5ccc469f6bc11e8a6fe40
def wg3:_I:=0x25312ecc6eabafc24b42351c0
def wg4:_I:=0x15a49e77d19529bbacbb2c263
def wg5:_I:=0xbd614c8a0c9fc6928a662300
def wg6:_I:=0x96e0809c87e44d1bb68320de
def wg7:_I:=-0x376e18a49de10b2f2e12e3080
def wg8:_I:=0x269e549744c5b9694e3d6900
def wg9:_I:=-0x3685542ee998876d7b329aa0c
def wga:_I:=0x2805c7214c7f2f5dd5be6ef3
def wgb:_I:=0x689111975c0a662896e71700
def wgc:_I:=0x50d0224c89db9a856dca2080
def wgd:_I:=0x7ddddfcd194c908d779ba200
def wge:_I:=0xefb8b89317b39931598ed2c0
def wgf:_I:=0x4afbdd050559dbeb2eeb9f00
def wgg:_I:=-0xc729b6ae7cb34a8b74de0b6
def wgh:_I:=0x27807ed9f382399b8a20ca80
def wgi:_I:=0x96c316a2e8e2f9dee637636c
def wgj:_I:=0x2e7a3c4f22561b153f7ba904
def wgk:_I:=0x12183263eb6e06bd436c65598
def wgl:_I:=0x2a85d7e0cdd890a6680d8a74
def wgm:_I:=0x57c66bce90443a6933356548
def wgn:_I:=0xc2a64c8a310517137fd21610
def wgo:_I:=0x25f761a6f0315926b26682c8
def wgp:_I:=0xb6a34583161f8f29ea29a4d0
def wgq:_I:=0x24b3269a3caf4bcaca510c10
def wgr:_I:=0x75741e6d90e61e7e4ab867f8
def wgs:_I:=0x6dd63ea50e433fcbfc021168
def wgt:_I:=0x1bf12ddea1d3ebfc6d7d83d8
def wgu:_I:=0xd17d25d9b156091e0b939768
def wgv:_I:=0xc57a1ed29670813475eb2628
def wgw:_I:=0xaa40ca65bf87ce29b41e9828
def wgx:_I:=0xc3948fc46c6d92d5416c4698
def wgy:_I:=0x593f75c543838f00d6d85938
def wgz:_I:=0xaa0dafd93e40cf2c4e1dbfb8
def wgA:_I:=0xf259301d1727a00c9996509d
def wgB:_I:=0xd0d178bcc097437552a6196
def wgC:_I:=0x4de7f4e161a8f6b75db7e70e
def wgD:_I:=0x6dbea9f9d098829e4d29800
def wgE:_I:=0x7b2c0980b4e74747079f800
def wgF:_I:=0x4c4778a162a56cb50038e00
def wgG:_I:=0x34f3eb86ac66818cb4d3d00
def wgH:_I:=0x383936e1a9bafad8ff82d00
def wgI:_I:=0x8089a1079d45439abefd980
def wgJ:_I:=0x99270627e5d4d8e6b587f00
def wgK:_I:=0x7caecdec2cd6f722fa08e00
def wgL:_I:=0x8c162a3a75549e8f245737d
def wgM:_I:=0x1ffb99c979bf3c200a467d00
def wgN:_I:=0x442c1913602de5f55baf6c00
def wgO:_I:=0x1ac06da1530902db746bc400
def wgP:_I:=0x9da1ffd794e7ba2d7a6e618
def wgQ:_I:=0x151c0fec25f8fecd0e8ab12
def wgR:_I:=0x5c5187dd04ac9030786dce8
def wgS:_I:=0x34d05b9856fe22970a1dd00
def wgT:_I:=0x885ed231febffd51a5be7000
def wgU:_I:=-0x290ff06b7b14d32a253e5be2
def wgV:_I:=0x7d1f4a6fdf37e158d137c0
def wgW:_I:=0x2fc20269e010ac13c13ab0
def wgX:_I:=0x10c988270b76ab2a68e0400
def wgY:_I:=0x3180e5a15b6b2dd5a2ae500
def wgZ:_I:=-0xee6b04e161020ab05203092
def wh0:_I:=0x17cdeec6c4a99a3ca27540
def wh1:_I:=0xfbb683f8c595c73b2b25400
def wh2:_I:=0xbdf88bdd11cac554d7acb00
def wh3:_I:=-0x979d5051c67446c2ffab2be
def wh4:_I:=-0x954d4b48e5d5b13cf2213be
def wh5:_I:=0x626ab03e6d57cfa1d89bf00
def wh6:_I:=0x5f11ca97fe80be7e2964b00
def wh7:_I:=0xeacdf61d217c42023c4d00
def wh8:_I:=0x12cb499318a2817bdc54900
def wh9:_I:=-0x179bf9e68256456c3c4da26
def wha:_I:=0x10d23da6c3a69a3f3b13362
def whb:_I:=0x146787a0252fcb141a68000
def whc:_I:=0x27037f68da9c3f41bf7a800
def whd:_I:=0xaa25f3623f81b7889570000
def whe:_I:=0x1217fc79526fa31590e1088
def whf:_I:=0x64c627f8145b6762f146cb5
def whg:_I:=0x270285fbb3d37fdd6f19000
def whh:_I:=0x128bd48a3c563d16f6c9cb5
def whi:_I:=0x5f36c02d55170a814b7b4b
def whj:_I:=0x1d8897124d51ac5dcdd0800
def whk:_I:=0x38368e1663e2802fa5be300
def whl:_I:=0x61457a140346351d91b362
def whm:_I:=0x1236fd4a3e881c388f8e7e8
def whn:_I:=0x6b5ec4b83f4a8d3e89dad2a
def who:_I:=-0x5a471e751e7268cf045d800
def whp:_I:=-0xaa25f3623f81b7889570000
def whq:_I:=0x10b1c6e9281692ab1abffd2a
def whr:_I:=-0x17384c35c772cbd5184c1000
def whs:_I:=0x44e53b859b717244d065942
def wht:_I:=0x1453b1b5b04b16e0e6b6bd00
def whu:_I:=0x19142c2e7c839614a262d000
def whv:_I:=0x3880bab90f1f8e36313e298
def whw:_I:=0x9d05d93fe1f0ae6d9fea58
def whx:_I:=0x927fcbfc004fa833bfbda0
def why:_I:=0x977006b944f30977e87080
def whz:_I:=0x1653856db1c285c3f3545a0
def whA:_I:=0x197979c72670248b713380
def whB:_I:=0x475d53c52e00011df656e0
def whC:_I:=0x9b352b2ae942af6fbb8060
def whD:_I:=0xb853edf9a164bce905c42
def whE:_I:=0xe9d4619a42289041dc27aa
def whF:_I:=0x3d9aa4c4ff99a2ed7322adc
def whG:_I:=0xcae15c9909e5ff6e51439c
def whH:_I:=0x15db854a0edc6f1ecf84d78
def whI:_I:=0x11a714bfc65c32a35684a88
def whJ:_I:=0x15b18eeef7b2e23aa93c0f8
def whK:_I:=0x26ced3cf333420d21b60108
def whL:_I:=0x28cafcf95bd821b50af6da8
def whM:_I:=0x170a7dbf342c979d20b884
def whN:_I:=0x6570ae4c84f2ffb728a1ce
def whO:_I:=0xfcc0c88b0a8689c3c171b8
def whP:_I:=0x136769e7999a10690db0084
def whQ:_I:=0xa32bf3e56f6086d42bdb6a
def whR:_I:=-0x5a19e8864557bee3bd33810cf351a7381148a998
def whS:_I:=0xb380d5826fd0ffa87abfee6a0af4549cfe0d78a0
def whT:_I:=0x55f59e28a78c60caf1f37688b4e0f3f34b3e9a20
def whU:_I:=0x9cd2dd3be7635a3dfa9e8811a612f3ef3e15f80
def whV:_I:=0x1073f13f6290a7f81c6c2599b311d70e23c7c78a0
def whW:_I:=0x6cfe7d23abd2c0277078775fbbf763348fd4d4e0
def whX:_I:=0x340b081133f5fda577a2fa79a48cad0452e85f080
def whY:_I:=0x1f26c209b137ab6c0e832f04adaece041996372c0
def whZ:_I:=-0x2ed366ee92e8e2a30186b5041961ac0dd06b6d3d
def wi0:_I:=0x95e1faa391dcec2909733fa1ee6256ae902e2f00
def wi1:_I:=0x2df865b383f8bd20ac331a7e8215e820e25c4b61
def wi2:_I:=0x257ff70a4361b58266a6df0f854a5aba347f87882
def wi3:_I:=0x598a84bfae878f7e115d9b7911bfa8c8190be08c0
def wi4:_I:=0xe7302b36f4d6286ddc546e97736152b415422421
def wi5:_I:=0x471c0f3caf921c21ef111a8a16014f9b164088c0
def wi6:_I:=0x1182a037b05a39a49995265e37cf02494379ca10
def wi7:_I:=0x26e90fe76fb2526a04731db2fab16b4d604d077c0
def wi8:_I:=0xdedb9a0a95f0af17a2b016ddaf04d7475ac83a40
def wi9:_I:=0x9beac047133b5efed451551dfa50c6f96974a840
def wia:_I:=0x10804ab0df62a78ee19e41a7354c8ff1cc2c26c0
def wib:_I:=0x1a2324df513b39b4ff1a6c02f10328a7dfae540
def wic:_I:=0x6c29686960d0f0553174bdee7962068eb16e52a0
def wid:_I:=0x2fc157ddb26a6ea9a2dc972f80eec06ab80655a0
def wie:_I:=0x5139c4bf73c516b60a0bf80f5b48c891b0b01ea0
def wif:_I:=0x1cf61d993fdc2606ad2fd389152a588c79f660500
def wig:_I:=0x376c4fcf28dc951abdac536bbbed63400f47b420
def wih:_I:=0x67c2d513d486311ab6884f329c83c8ce5622bea0
def wii:_I:=0x47ec9a80083f3ca99f4a9512f139f331db73dae0
def wij:_I:=0x300416562c59e0105449cd3a80bfccaab7eaa7b40
def wik:_I:=0x362a9db97dc6062e227f4232dcf99f7ebd9bc3c4a
def wil:_I:=0x40ab26fc36f02085b735621053edf9e5d9333e9e0
def wim:_I:=0x14df03e6bd36e3a65cc79f513a6a905aec95f8985
def win:_I:=0x66b6c0acfd9a28a2cb18b48e91901da7202453c0
def wio:_I:=0x1bee7fc70a5f12a9f2a475ec9e8858c450c56777
def wip:_I:=0x81564df86de0410b6e6ac420a7dbf3cbb2667d3c0
def wiq:_I:=-0x2c2b52d35c0f796225509d705c9893868730db7ee
def wir:_I:=0x1d2aa3b2a62f8d2c88baad7dd972b857eff16969e
def wis:_I:=0x22d25011a76d9b5bb16b8392a358c1a3262f491a0
def wit:_I:=0xb3d0219c858a1f71e441ab5959bd7936bb33716f
def wiu:_I:=0x374eb684888e15e1810d4d87d839e895114ea340
def wiv:_I:=0xf0a44cda31f803420312bce2dfaa5f38df42405
def wiw:_I:=0x45a4a0234edb36b762d7072546b183464c5e92340
def wix:_I:=-0x17c88f0f58f4a3d262dca38b458d3bbe97907630a
def wiy:_I:=0x2011e656966039c6d33d7bf5d18ce477809d928
def wiz:_I:=0xac6b0af7f29e068db5ef96c52f9d56eb35a0cf00
def wiA:_I:=0xc40120334f33a7375c5e30114040e48eca399f60
def wiB:_I:=0x1451b09f726e3973068b4bcbb283288e98a305e0
def wiC:_I:=0x96eeff8a8db1726e036581cabdcae4157f545f60
def wiD:_I:=0xa9117c896227cd9834f56a322227a691c97b6b60
def wiE:_I:=0x98d1192bd487c8853c5b7d64cfc8ce224ce1120
def wiF:_I:=0x19782edca36bf6c0df6494e622a177b062258300
def wiG:_I:=0x257779265a6bdab5283e1aea138667782c4117b80
def wiH:_I:=0x9561f70f3eec9091948aba1d3e0ffccf71891340
def wiI:_I:=0x8c94d0642657121c9eb1dca58453814ebaf1eb40
def wiJ:_I:=0x6161180216e8960994119d9e388fb5eae7d8c6940
def wiK:_I:=0x31bebb86ef2eddf0b45072d17ba35dc47fb143dc0
def wiL:_I:=-0x10fcf878ad41074d220b503ee88973d147b0546be
def wiM:_I:=0x2ed366ee92e8e2a30186b5041961ac0dd06b6d3d
def wiN:_I:=0x15b72c14e4e23b0110be3f264a38331499de18fd3
def wiO:_I:=0x483ed00c1199a684bde985d535bd5638b35766480
def wiP:_I:=-0x83bbb69f9f9d0700375fd8aba7df1447020ed1d2
def wiQ:_I:=0xb53831a30b338502abc8743ce959d26bec37f700
def wiR:_I:=0x72588c249665547d94a95882ffea490c8614cd600
def wiS:_I:=0x575b800707ea83fb720e66e16713ae858fa788cc0
def wiT:_I:=0xbb4d9bba4ba38a8c061ad4106586b03741adb4f4
def wiU:_I:=0xc40f1e518bc774407233cb30604d480458751ebc
def wiV:_I:=0x439d5362071eb792f4ccb4192708e1fc04765140
def wiW:_I:=0x7536ab557a9427e5b331cc110083246c3718c900
def wiX:_I:=0x97f9e20ca4aa904e0e00154429db90365a5c1e80
def wiY:_I:=0x9c954c6e623474b3ae477498f3c4a23be7fa7740
def wiZ:_I:=0x138800cb5756fd3b28298c9b6ee156935516f1f80
def wj0:_I:=0x3f9f26f54ea513c9c9ded4993a94da59e74d0831
def wj1:_I:=0xc87d124931384ed05b4159b0b6eb586e15364d80
def wj2:_I:=0x188accc8ded60642392b27f9d79f5a46012f90dc0
def wj3:_I:=0x16eba49a52267a577e140686d9f3bebcf2c646cf
def wj4:_I:=0x2342918fe30beb195eff2ab64e2525a63564ebe6
def wj5:_I:=0x1fffd81b15f9d989339c8d0001949e39a285e3780
def wj6:_I:=0x115902b066a7548c7d36537de18439ac1ba2ca580
def wj7:_I:=0x36e5cd5baaf251f840b3325754391c8c97b49bf00
def wj8:_I:=0xc7bce41310faeafba899331082019a17bf54f910
def wj9:_I:=0x6ea58e411ee9e070ff55c99124cb480d75e26ddf
def wja:_I:=0x5a19e8864557bee3bd33810cf351a7381148a998
def wjb:_I:=0x9ed28adcd672e72ad19cb2667716c0d4fbebb58
def wjc:_I:=0x319957f373757052be6517f7d97a427032a277c0
def wjd:_I:=0xd767669c862dff96f9b31e18d9f1ff22ca7690c0
def wje:_I:=0x141f7bf87dcfe67dc5267c6a9a145bff8868c1680
def wjf:_I:=-0x7fff606c57e76624ce723400065278e68a178de0
def wjg:_I:=0x45640ac19a9d5231f4d94df78610e6b06e8b2960
def wjh:_I:=0x8ac81583353aa463e9b29bef0c21cd60dd1652c0
def wji:_I:=0x120fb403046669a12f7a61754d6f558e2cd5d9920
def wjj:_I:=0x3ad4467f0c854c4453f97b94ba39be92da5e463f
def wjk:_I:=0xc2b8b3f3bf8b9600b1fc6b88634098a32f36a4a
def wjl:_I:=0xb737d618f81ec62139aad2add5b5643367c96400
def wjm:_I:=0xa2f358258b0f7263e62099d27c6d00280083d800
def wjn:_I:=0x264ee8e23e822c1b96f756875c44df1d4f0514c80
def wjo:_I:=0x1205cf6276ff6085b572073c6be5ba809ec553a80
def wjp:_I:=0x13c6c2a8ee0d6ff2a225a9fdd660dafec16bac2ad
def wjq:_I:=0xe3e48d7320d9815e269cfd2144c57eae7645fd00
def wjr:_I:=0xb562ef23b6a755bfb3b5ea041cf23ea9cb9a2b40
def wjs:_I:=0x69c7b4afa923c14c1cfd8022ea6f70f2a02ec3b2
def wjt:_I:=0x2cfb38312a7291ae41522709a4c8931027bf9ccf6
def wju:_I:=0xa32cddb0fc544290419964fd004e809bb3b63614
def wjv:_I:=0x1ef98c29b07079512c6ccf71af25ed5fb68c1192c
def wjw:_I:=0x172e2df1243dfc4e11cf30597338dce040751cb8a
def wjx:_I:=-0x76a7cbc48e145291d147b5b275a157a221e2d13
def wjy:_I:=0xe3f6d312f6ffd87515001fe63ec95851878a2dc0
def wjz:_I:=0x5c9ca73d2277dd532b53b08ff9c1e74b2e4a025c
def wjA:_I:=0x616b44f6c4ccef9124e78ff1220670db63bdcd8e8
def wjB:_I:=0x6876f034f648d21314428ab7ea0a44e9728ddb4e0
def wjC:_I:=-0x203a7efbdf3b78527d83701fa
def wjD:_I:=0x25f0ca9af09776b858b28e400
def wjE:_I:=0x938cccbc439928d5ca2e81400
def wjF:_I:=0xa6ea3cb2d91c15fffca6d9400
def wjG:_I:=0x80368f8d2c059831b138f4200
def wjH:_I:=0xc7c0d823e01eeea68c8abb000
def wjI:_I:=0x1c9db6a2ae7088fb8aed82c0
def wjJ:_I:=0x64aafbff3eeb3a31e1ad5c3200
def wjK:_I:=0xc6d3af582d0b84d302077f00
def wjL:_I:=0x436b741e0acd20c790e23b800
def wjM:_I:=0x57e9ced696e3929ba85585c00
def wjN:_I:=0x3638d318d5d4fe7626ea9000
def wjO:_I:=0x4358968fd976634fefde32c0
def wjP:_I:=0x56a308742d67bbea29ea3200
def wjQ:_I:=0x17a1f76a9d6de800a915e0e00
def wjR:_I:=0x3ae26535faf72b1aa3a729c00
def wjS:_I:=0xafd39dad2dc7253750ab0b80
def wjT:_I:=0x388da1e1d45bf8c30cf91480
def wjU:_I:=0x1c46d0f0ea2dfc61867c8a40
def wjV:_I:=0xf7cc44ea737e191852e5cf400
def wjW:_I:=0x7cf1c4901853cf51db9acabe00
def wjX:_I:=0x2874a529f2554563680cb500
def wjY:_I:=0x173b2675fad3d25a47c58b6e00
def wjZ:_I:=0x128f23316ae15b6f140b63ac00
def wk0:_I:=0xf280f06956f9b20f9919d7400
def wk1:_I:=0x15fa73b5a5b8e4a6ea1561700
def wk2:_I:=0xe7228022b52c47b64c82ecbc00
def wk3:_I:=0x4a8963f0e1ace1a42e7c5e000
def wk4:_I:=0x28aa9e52a05fbed89d2fec000
def wk5:_I:=0xd606ae5b536b0f779d927c00
def wk6:_I:=0xb9e7660c01b5b19517b68000
def wk7:_I:=0xe17a2a9be4e571be51340c00
def wk8:_I:=0xe2368787516fe30c33e45200
def wk9:_I:=0xf0fd7d8b84d7c5a2e25d94d700
def wka:_I:=0x73071fe613e56335930e943000
def wkb:_I:=0x2722389a80e27a33622767a500
def wkc:_I:=0xdc2b68b4e48cf1dd58bc4dac3
def wkd:_I:=0x1010e63c8052a6c6979fd6b9000
def wke:_I:=0x8ad4255e892fd0547a8e673800
def wkf:_I:=0x66de794fe2657e01d047ee200
def wkg:_I:=0x3369472801087c151865e2500
def wkh:_I:=0x10198f0142954ada3ef0ddb8b0
def wki:_I:=0x154423ec0492bfa3bd67c9620
def wkj:_I:=0xadb52900f2688a8671057e936
def wkk:_I:=0x7ce9080260ef0051f5db494c00
def wkl:_I:=0x5527c184c5f6b8c5145f7edd5
def wkm:_I:=0xe2eef811a8164b467f72474000
def wkn:_I:=-0x3d11553c8d0405da9e87ee576a
def wko:_I:=0x2c2e792660e34aa220f78e7cc0
def wkp:_I:=0x1a38013a1da4cecc0889489500
def wkq:_I:=0x56ab595d3541906167cb48540
def wkr:_I:=0x383b25d3c12147b712af6f8780
def wks:_I:=0x17e8c8ccb55b11e304b0165a00
def wkt:_I:=0x523d470cdb1ef7651a7159800
def wku:_I:=0xcda51ca00421f05461978940
def wkv:_I:=0x1796f479868f0980e32d5d5480
def wkw:_I:=-0xcbfc36375d05c1035d3b6d362
def wkx:_I:=0x819b8978b13c98edca4355a
def wky:_I:=-0xde9610f667dfb05aaa8293f8
def wkz:_I:=0xc741c2454f2023ed77c97400
def wkA:_I:=0x13dc0d102a08aad414b31800
def wkB:_I:=0x1e2d22f5def553f55c639e400
def wkC:_I:=0x316210a279772c6b3616f1c00
def wkD:_I:=0x4f8f3398586c8060927a90000
def wkE:_I:=0x68c1b4684451b65371371c400
def wkF:_I:=0x8292c77589bf76b342cd55fe
def wkG:_I:=0x4ef1d4c9300309facaf812fd0
def wkH:_I:=0x3365a02e49bfebe66723b8408
def wkI:_I:=0xfd9972eb369acfa0d7100800
def wkJ:_I:=0x511080ae9bf28a2109f2cac00
def wkK:_I:=0x92021eba576c5a1a3fbe8dc00
def wkL:_I:=0x1aadf83d3916a47752ae46c00
def wkM:_I:=0x13ef18fc63ea0971c1a465200
def wkN:_I:=-0x1dfbcc02556351383400b1a00
def wkO:_I:=0x986c1f369d638d303d0f8200
def wkP:_I:=0x5addcd1c40cd6561d23d5302
def wkQ:_I:=0x27de31f8c7d412e38348ca400
def wkR:_I:=0x2d6fc68b658a1177504899000
def wkS:_I:=0x193d0c13500ba071f2b80c598
def wkT:_I:=0xbc92fecfe47604fa872165c00
def wkU:_I:=0xd8e34c635753f9d89baa4000
def wkV:_I:=0x180adc61747f5eb68dc744470
def wkW:_I:=0x1fc1ea8cd3a11e2e8b7c44a0
def wkX:_I:=0x103674778e176916c9b20192e
def wkY:_I:=0x7f2a4d5c7621ee6055097c99
def wkZ:_I:=0x152e3275b38733662733a04000
def wl0:_I:=0xf101dbd13e1ccd15d01800
def wl1:_I:=-0x449afac6de82e62c3ae5d5fe
def wl2:_I:=0xda647dc2bad0d017980de3800
def wl3:_I:=0x10949e886a30b3aa0a0aedd800
def wl4:_I:=0x4501b26fd9a76f862c9e67400
def wl5:_I:=0x6100602a22ca47397070bc800
def wl6:_I:=0x93ed1ece886e426030f7a1c00
def wl7:_I:=-0x46f55ee90a4152a6e274201fa
def wl8:_I:=0xe2bcdc83b904be94512127800
def wl9:_I:=0xee90ccd1a705e5116d2af4800
def wla:_I:=-0xead8f8386b4101fd2b73860d
def wlb:_I:=-0xc607579891f3874ba73546e05
def wlc:_I:=0x9d6f176115d709045d934900
def wld:_I:=0x1b737c33ddc1d5a21e98675b0
def wle:_I:=0xe84da6382368681cb5036ec0
def wlf:_I:=0xbc65ce76ad3a5f94130a61400
def wlg:_I:=0x274f50bf09f1e145066220638
def wlh:_I:=0x93252efc9fcad33316db03790
def wli:_I:=0x47220d7e18044d73d42b03790
def wlj:_I:=0x440de3a8c67d11d934e93ca38
def wlk:_I:=0x4d8bb574fa1428012a5edf470
def wll:_I:=0x1a81ebc39769abca2b89c17e8
def wlm:_I:=0xe3f644199188dc72f2cc2030
def wln:_I:=0xe263ac9697bb859ba6ef1790
def wlo:_I:=0x4ad90cbf1b7be9055b5f0dfb0
def wlp:_I:=0xc94bc17ce6ab6ba5ee8450
def wlq:_I:=0x278bf8a333d29b00a8325dda1
def wlr:_I:=0x183d367063b9975921932a4e8
def wls:_I:=0x635c026349370ce178fe0510
def wlt:_I:=0x2f3e1145475338d9fc655f9f0
def wlu:_I:=0x46e0cf6d8107c53f89ef85670
def wlv:_I:=0xff2ec3fffdc9d1bf6a5b3670
def wlw:_I:=0x404d20db2428e7c8bce70d90
def wlx:_I:=0x204470c052acae39378671f50
def wly:_I:=0x2424e8a6664a7c5719407b121
def wlz:_I:=0xe27ab68807c67e991dd8f888
def wlA:_I:=0xe8ad33ab3615a9c2fb5deb20
def wlB:_I:=0x1dd1fa1c8bfe363f5b427240
def wlC:_I:=0x43c5ef5a66be0cd87e27953e8
def wlD:_I:=0x17831485ea4a80afa26de77b8
def wlE:_I:=0x71fb220cc8c46e3979661018
def wlF:_I:=0x112420347dd0e711dff609cc0
def wlG:_I:=0x1504981a916eb52fc1b012e91
def wlH:_I:=0x2b8e8f2a86a3938561f0a4c40
def wlI:_I:=0x8111c3014ab2b8e4de19c7d4
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r1o,r24],[1,1]⟩,⟨[r24,r1o],[1,1]⟩]
theorem Qw:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r76,r1o,ra],[1,1,2]⟩]
theorem Q0a:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rgg,rvI],[-1,1]⟩,⟨[rgg,rvJ],[-1,1]⟩,⟨[rat,rvK],[1,1]⟩,⟨[rgg,rjr],[-1,1]⟩,⟨[rat,rjr],[1,1]⟩,⟨[r0s,r6z],[1,-1]⟩,⟨[r0s,ren],[1,1]⟩,⟨[ran,r0s],[-1,1]⟩,⟨[ran,r6z],[1,-1]⟩,⟨[ran,ren],[1,1]⟩,⟨[r0s,rcx],[1,1]⟩,⟨[r9V,rcx],[1,1]⟩,⟨[r0s,rbg],[1,1]⟩,⟨[r9V,rbg],[1,1]⟩,⟨[r6z,rbg],[1,1]⟩,⟨[r0s,r7x],[1,1]⟩,⟨[r9V,r7x],[1,1]⟩,⟨[r6z,r7x],[1,1]⟩,⟨[rvL,r9p],[1,-1]⟩,⟨[r9p,rvM],[1,1]⟩,⟨[r6h,r5y,rco,rqM],[2,1,3,1]⟩]
theorem Qh:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[rtx,rco,r6a,r6h,rty],[2,3,1,2,1]⟩]
theorem Q0e:WidePrice73.allOkay73 4 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[rl3,rAS,rAT,rgh,r54,rAU],[1,1,1,2,2,2]⟩,⟨[rgh,rvT,rrh,r7,rjF,rvU],[8,-4,4,4,8,1]⟩,⟨[r44,rrh,r7,r9q,rjF,rri],[-4,4,4,8,8,1]⟩,⟨[r44,rqN,r7,rqO,ro2,rjs],[-1,1,2,1,4,-2]⟩]
theorem QT:WidePrice73.allOkay73 5 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[ro3,r7,ro4,ro5,ro6],[4,4,4,4,1]⟩,⟨[r6j,rqT,rg,rb5,rvN],[4,4,4,4,1]⟩,⟨[rba,r7,r5q,r54,rbb,r3B],[1,1,-3,2,1,1]⟩,⟨[r92,rj2,ro7,rqX,r3B],[-5,1,1,1,1]⟩,⟨[r92,rqY,rqZ,rl4,r47],[-5,1,1,1,1]⟩,⟨[r75,rkg,r1r,rr0,rr1,rr2,r7],[5,3,3,6,-4,1,3]⟩]
theorem QH:WidePrice73.allOkay73 6 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r1o,ra,rlI,r3B,rdK,rlJ,ra4,rlK],[22,2,2,-62,17,1,62,-4]⟩,⟨[r2,rju,r3B,rdK,rr,rjv,ra4,rjw],[2,2,-62,17,22,1,62,-4]⟩,⟨[rAV,rtG,rAW,rAX,rAY,r3,rAZ,r6a],[-50,4,1,12,-1,37,75,29]⟩]
theorem Q02:WidePrice73.allOkay73 7 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r2m,rr3,rr4,r3,r5y,r7,r2,rr5,rdL],[8,-1,20,4,24,8,32,4,8]⟩,⟨[ran,rvV,r1r,r8,rg,rvW,rvX,rvY,rbU],[-1,20,4,8,32,4,24,8,8]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL],[14,5,6,1,2,2,1,-1,2]⟩,⟨[r2m,r9g,r2,r3,r7,rfn,rvZ,r27,rrj],[2,-6,14,6,2,12,10,6,1]⟩,⟨[r2m,r7,r27,rap,r8Q,rbU,r2,riF,rrj],[2,2,6,1,-1,2,14,5,1]⟩,⟨[r44,r8,r7,rg,r9q,rhS,rk3,rB0,rw0],[-6,14,6,2,12,6,2,10,1]⟩,⟨[r44,rjs,rr6,r9v,r9f,rr7,rr8,rr9],[36,24,12,28,4,4,36,9]⟩]
theorem QE:WidePrice73.allOkay73 8 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[rw1,r8f,r48,r3,r8,rw2,r2O,r4w,rw3,rw4],[10,-6,6,14,6,2,2,10,12,1]⟩,⟨[r44,r54,r7,rlz,r2O,r9q,ra7,rB1,rB2,rg],[-6,10,6,2,2,12,6,10,1,14]⟩,⟨[r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[r2m,r9g,r7,r7q,rg1,ro8,r2,rfn,r27,ro9],[2,-6,2,10,6,10,14,12,6,1]⟩,⟨[rlC,r7,rjE,r4w,rg,rdf,rlD,rdY,r3,rlE],[10,6,-6,10,2,12,2,6,14,1]⟩,⟨[rk5,rB3,rU,rr,rqp,rB4,rB5,r43,rB6,r9v],[1,40,20,30,20,40,20,40,2,2]⟩]
theorem QJ:WidePrice73.allOkay73 9 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r2U,ry,r0F,rx,r6,rc,r1,rl,r2,r5,r7,ro,rh,rF,r1b,r0],[1,w5,w9m,wen,w1w,wI,w4,wl,w4n,w8,0x2567cc56e2cbd392707308580,w1,w0,w2,w3,w6]⟩,⟨[r2U,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w9m,0x134497a29201967b5036060c0,w1w,0x1f9ecafcdb2137a632da4640,w4,wl,w4n,w8,w6,0x2d276715a2ccd90966245080,w1,w0,w2,w3,w5]⟩,⟨[r2U,rb,r0F,rx,r6,rc,r1,rl,r2,r5,r7,rh,rF,r0N,r0,r0H],[1,w5,w9m,wo,w1w,wo,w4,wl,w4n,w8,0x114aaaf2c44f8300ed0861a80,w0,w2,w3,w5,w1]⟩,⟨[r2U,r1e,ru,rk,rc,r1,rl,r7,r6,r0d,rb,ro,rS,r6t,r2j,r0,r9G],[1,w9n,weo,weo,w20,w4,wl,0x28c36c9096dbcd6780c79fc0,0x8c0f188d4c3b1e3ead92a0c0,0xe27f3e2f4ac400029a9f5d00,0x107e4975f009c72fa414e4d80,w1,w0,w2,w3,0x39ed7ee2e728961df55c1d80,0x764a5b15f9bef59d58437bb6]⟩,⟨[r2U,r0H,rd,r0J,r0n,rk,r1,ra,r2,r0b,r5,rb,rS,r1T,rB,r0,r6X],[1,w1,wep,weq,wer,w3O,w4,wes,wet,w0t,w8,w5,w0,w2,w3,w5,w9o]⟩,⟨[r2U,rd,ri,rcy,rk,r1,ra,r2,r5,rb,ro,rS,r1T,rB,r0b,r6X,r0],[1,0x6ab178b491171162241dfdc0,0xc992ed8fd8be8753cdf799c0,0x1be99bdda8c51b0bd5a58a4c0,0x15fb848ff44aa3acbb07f08c0,w4,0x5eae71ad763189788e758c80,0x2c6793b45e83a634d7f05cf40,w8,w5,w1,w0,w2,w3,0x8a555796227c180768430d40,0x16b63f2bc7c5c3b9032ef78,w5]⟩,⟨[r2U,r0H,rd,r0J,r0n,rk,r1,ra,r2,r0b,r5,rb,rS,r1T,r0N,r0,r6X],[1,w1,wep,weq,wer,w3O,w4,wes,wet,w0t,w8,w5,w0,w2,w3,w5,w9o]⟩,⟨[r2U,rj,r0H,r4,r1,rl,r2,r2z,r5,r9,rr,r0n,rS,r1T,r8j,r0,rw5],[1,w3O,w1,wI,w4,wl,weu,w1w,w8,wo,w2W,w0t,w0,w2,w3,w6,w9p]⟩,⟨[r2U,rd,r6a,r0H,r7,r1,ra,raR,rk,r5,r4,r9,rS,r1T,r8j,r0,rrk],[1,wev,wew,w1,wex,w4,wey,wez,weA,w8,wI,wo,w0,w2,w3,w6,weB]⟩,⟨[r2U,rk,r0H,r2,r1,rl,r7X,rr,r5,r4,r9,raR,rS,r1T,r8j,r0,r9r],[1,w1w,w1,0x4ef916ea7342d38f3e2186240,w4,wl,w1w,0x209a757ad8c03bb7a3a519300,w8,wI,wo,w0t,w0,w2,w3,w6,w6t]⟩,⟨[r2U,rN,rb,rj,r0H,r1,rl,r0b,r5,r2,rr,r0n,rS,r1T,r8j,r2z,rw5],[1,w5,w6,w3O,w1,w4,wl,w3P,w8,weu,w2W,w0t,w0,w2,w3,0x1b85392cfc24bb5ead50cca80,w9p]⟩,⟨[r2U,r6a,rU,r0H,rk,r1,ra,rN,rrk,r5,rb,rd,raR,rS,r1T,r8j,r7],[1,wew,w3P,w1,weA,w4,wey,w5,weB,w8,w6,wev,wez,w0,w2,w3,wex]⟩,⟨[r2U,rU,r0H,rj,r1,rl,r7X,rN,r5,r2,rb,raR,rS,r1T,r8j,rr,r9r],[1,w3P,w1,w1w,w4,wl,w1w,w5,w8,w9q,w6,w0t,w0,w2,w3,w2W,w6t]⟩,⟨[r2U,rN,rj,raR,r0H,r0d,r1,rl,r8k,r5,rr,rS,r1T,r8j,rb,r2,r9r],[1,w5,w1w,w0t,w1,w3P,w4,wl,w1w,w8,w2W,w0,w2,w3,w6,w4n,w6t]⟩,⟨[r2U,r9,rk,r0H,r2,r1,rl,r0J,r5,r4,r0w,raR,rS,r1T,r8j,r0,r9r],[1,wo,w1w,w1,w9q,w4,wl,w1w,w8,wI,-0x18b2c2bba1f7edce16ee87a00,w0t,w0,w2,w3,w6,w6t]⟩,⟨[r2U,rj,rk,r0n,r1,rl,r2,r0b,r5,rb,ro,rS,r1T,r8j,r0J,r0,rvP],[1,weC,weD,w0t,w4,wl,weE,w0t,w8,w5,w1,w0,w2,w3,weF,w5,w9p]⟩,⟨[r2U,rj,rk,r0n,r1,rl,r2,r0b,r5,rb,ro,rS,r1T,r3E,r0J,r9r,r0],[1,weC,weD,w0t,w4,wl,weE,w0t,w8,w5,w1,w0,w2,w3,weF,w9o,w5]⟩]
theorem Qr:WidePrice73.allOkay73 16 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r2U,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,ro,rS,rQ,r1i,r21,r0,rt],[1,0x916192364adef4532d67bfe700,0x4e8bbc88da6bd37b6df74b400,0x155dbcb366dc5cc3ecad835f00,0x8192b42d75a5c47bf9f8dbb080,w4,0x4dcb8c1868bd7afcd49cc42c0,0x187c0eba40ad58af75b85b0c80,w8,wI,wo,w1,w0,w2,w3,w3O,w6,-0xa32ab634e6e60e403872775d6]⟩,⟨[r2U,r2x,rc,r7,r6,r1,rl,ru,r0S,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[1,w0l,0x121a71421c84afe4d6e2da4a0,0x1a77b4d5de856305b7f8db480,0x1dc7c56e4a4b6d2b930cc3160,w4,wl,0x13bcbe486f81ddc3f17f00760,0x1a286a187452eda94d2373e0,w5,0xef65e31d955b5d3fa620a240,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r1x,r6,re,r1,rl,ru,r3,r8,r4,r9,ro,rS,rQ,r1i,rn,r0,rt],[1,w0l,weG,w0k,w4,wl,weH,weI,w20,wI,wo,w1,w0,w2,w3,w1c,w6,w0d]⟩,⟨[r2U,rn,re,r7,r1,rl,rc,r6,r1a,r4,r8,ro,rS,rQ,r1i,r3,r0,rt],[1,w1c,w0k,w4o,w4,wl,wo,w1x,w0l,w5,w2x,w1,w0,w2,w3,w5l,w6,w0d]⟩,⟨[r2U,r3u,re,r7,rc,r6,r1,rl,r3,r0S,r4,r9,ro,rS,rQ,r1i,r0,rt],[1,w0l,w0k,0x29ce3c88328d8aabca107a940,w9r,w9s,w4,wl,0x121a37a6e83caee95cacc9380,w9t,weJ,0x37522034be3969e357f39100,w1,w0,w2,w3,w6,w0d]⟩,⟨[r2U,r1k,r7,rc,rn,r1,rl,r3,r6,r4,rg,ro,rS,rQ,r1i,re,r0,rt],[1,w4p,0x2dd410029f0ccdfc178c35840,w0C,w4q,w4,wl,0xd68c0ed69a835b6579c6f200,w1x,w5,w20,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r1y,r7,rc,rn,r1,rl,r3,r6,r4,rg,ro,rS,rQ,r1i,re,r0,rt],[1,w4r,0x333129fb2fb67d11d4312ec40,w0C,w4s,w4,wl,0x10174de9b1fd0d4135eeebc00,w6u,w5,w20,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r00,r8,r7,r21,r1,rl,rc,r6,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[43,w21,w6v,w6w,w5m,w1J,w1K,w6x,w6y,w1y,w6z,w1L,w1M,w1N,w1O,w6A,w22,w6B]⟩,⟨[r2U,r1x,ru,rn,r8,r9,r1,rl,re,r6,r4,ro,rS,rQ,r1i,r3,r0,rt],[1,w0l,weH,w1c,w20,wo,w4,wl,w0k,weG,wI,w1,w0,w2,w3,weI,w6,w0d]⟩,⟨[r2U,r00,r6,r7,r8,r1,rl,rc,r21,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[43,w21,w6y,w6w,w6v,w1J,w1K,w6x,w5m,w1y,w6z,w1L,w1M,w1N,w1O,w6A,w22,w6B]⟩,⟨[r2U,rn,r1a,re,rx,r1,rl,r6,r7,r4,r9,ro,rS,rQ,r1i,r8,r0,rt],[1,w1c,w0l,w0k,w3P,w4,wl,w1x,w6C,wI,wo,w1,w0,w2,w3,w9u,w6,w0d]⟩,⟨[r2U,r00,r1p,rx,r8,r1,rl,r6,r7,r4,r9,ro,rS,rQ,r1i,re,r0,rt],[1,w6D,w6D,0x222d7ccdc572a384357f27c0,0xf15d90b16dd3c6d228ffd040,w4,wl,w1x,0xf6881cd25234401993811740,wI,wo,w1,w0,w2,w3,weK,w6,w0d]⟩,⟨[r2U,r6,r8,r7,r21,r1,rl,rc,r00,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[43,w6y,w6v,w6w,w5m,w1J,w1K,w6x,w21,w1y,w6z,w1L,w1M,w1N,w1O,w6A,w22,w6B]⟩,⟨[r2U,r1k,r3,r7,r8,r1,rl,r6,rn,r4,r9,ro,rS,rQ,r1i,re,r0,rt],[1,w4p,weL,w6C,w0C,w4,wl,w1x,w4q,wI,wo,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r6,r7,r00,r8,r1,rl,rc,r21,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[43,w6y,w6w,w21,w6v,w1J,w1K,w6x,w5m,w1y,w6z,w1L,w1M,w1N,w1O,w6A,w22,w6B]⟩,⟨[r2U,r1y,r3,rn,r8,r1,rl,r6,r7,r4,r9,ro,rS,rQ,r1i,re,r0,rt],[1,w4r,weM,w4s,w0C,w4,wl,w6u,weN,wI,wo,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r00,r2N,rk,r21,r1,rl,re,r0S,r4,r9,ro,rS,rQ,r1i,r6,r0,rt],[79,w9v,0xdb453e9d69782d9674279cf340,weO,weP,w9w,w9x,weQ,0x54da1d1af2a5db3c9e1ec37b80,w9y,w9z,w9A,w9B,w9C,w9D,weR,w9E,weS]⟩,⟨[r2U,r2y,re,rk,r7,r1,rl,r6,r0S,r4,r9,ro,rS,rQ,r1i,r8,r0,rt],[1,w0l,0x20c097971362a8d2ed8d440,w9r,0x1b79fc3c6aa10df281ab42440,w4,wl,w9s,w9t,wI,wo,w1,w0,w2,w3,w9r,w6,w0d]⟩,⟨[r2U,r02,r6,rx,rK,r1,rl,rc,rr,r21,r4,ro,rS,rQ,r1i,r8,r0,rt],[43,w21,w6E,0x40845be2fee7bdf65c8c2adec0,w6F,w1J,w1K,weT,0x27e4e2e73b4aef976279a8c280,w6G,w1y,w1L,w1M,w1N,w1O,w6H,w22,w6I]⟩,⟨[r2U,rn,r1x,r3,r7,r1,rl,r4,r8,r6,r9,ro,rS,rQ,r1i,re,r0,rt],[1,w1c,w0l,w9F,w6J,w4,wl,wI,w20,w5n,wo,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r02,rK,r21,r6,r7,r1,rl,rc,r4,rg,ro,rS,rQ,r1i,r8,r0,rt],[43,w21,w6F,w6G,w6E,w9G,w1J,w1K,w9H,w1y,w9I,w1L,w1M,w1N,w1O,w6H,w22,w6I]⟩,⟨[r2U,r6,re,rn,r3,r1,rl,rc,r1a,r4,r7,ro,rS,rQ,r1i,r8,r0,rt],[1,w1x,w0k,w1c,w5l,w4,wl,wo,w0l,w5,w4o,w1,w0,w2,w3,w2x,w6,w0d]⟩,⟨[r2U,r02,r1p,r7,ru,r1,rl,r6,re,r8,r4,r9,ro,rS,rQ,r1i,r0,rt],[11,0x134f2a4ba262dcb4a71eb480,0x337dc61f065cf73712fc8c00,0x9e27a4fc62cc3cdafb75800c0,0x35f0e12730d2ff5eeec663380,0x7dd51c7db56e53fa98961429,0x84214d4e27dcd7096e3cddc0,0x17de69c5d290bc869a7e579600,0x44262db503ec214b35ee96d40,0x912f8304c9c884a80ca642300,0xe3780f6bb607e1e7ad6ebe300,0x74d7d7c50e5c26c75aa429680,0x7aa91eb34918d68c54f10534,0x1593922c588966ce2d5d56424,0x28ced59aa0de999d005423b2,0x1117e72ce5cf06c68d24ddd4c,0xdd406f4d4f577640a59529900,-0x6013260aa985ea57f374127d2]⟩,⟨[r2U,r02,r6,r7,r8,r1,rl,rc,r21,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[43,w21,w6E,w9G,w6H,w1J,w1K,w9H,w6G,w1y,w9I,w1L,w1M,w1N,w1O,w6F,w22,w6I]⟩,⟨[r2U,r1k,ru,rk,r7,r1,rl,r6,rn,r8,r4,r9,ro,rS,rQ,r1i,r0,rt],[1,w4p,w9J,w0k,w6K,w4,wl,w5o,w4q,w0C,wI,wo,w1,w0,w2,w3,w6,w0d]⟩,⟨[r2U,r02,r6,r4,rg,r1,rl,r7,r21,rc,r8,ro,rS,rQ,r1i,rK,r0,rt],[43,w21,w6E,w1y,w9I,w1J,w1K,w9G,w6G,w9H,w6H,w1L,w1M,w1N,w1O,w6F,w22,w6I]⟩,⟨[r2U,r1y,ru,r7,r1,rl,r6,rn,r8,r4,r9,ro,rS,rQ,r1i,rk,r0,rt],[1,w4r,weU,w6K,w4,wl,w5o,w4s,w0C,wI,wo,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r02,rk,re,r21,r1,rl,r6,r2N,r0S,r4,r9,ro,rS,rQ,r1i,r0,rt],[79,w9v,weO,weQ,weP,w9w,w9x,weR,0xef2202c9e12c89f2f2ba87f440,0x2d2094c2033d2283a0f8ed7980,w9y,w9z,w9A,w9B,w9C,w9D,w9E,weS]⟩,⟨[r2U,r09,r6,rK,rr,r1,rl,r4,rx,r21,rc,ro,rS,rQ,r1i,r8,r0,rt],[43,w21,w9K,w9L,weV,w1J,w1K,w1y,0x316e82d7e80a818939fc2ddac0,w9M,weT,w1L,w1M,w1N,w1O,w9N,w22,w9O]⟩,⟨[r2U,rn,r1x,r9,r1,rl,r4,r8,r6,r7,r3,ro,rS,rQ,r1i,re,r0,rt],[1,w1c,w0l,wo,w4,wl,wI,w20,w5n,w6J,w9F,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r09,r6,r8,rx,r1,rl,rc,r21,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[43,w21,w9K,w9N,0x2d12a4deaed22e94b4fecddb80,w1J,w1K,0x20e7dfc7e9d1bf56ae0b4d05c0,w9M,w1y,weV,w1L,w1M,w1N,w1O,w9L,w22,w9O]⟩,⟨[r2U,r1a,r8,rn,r3,r1,rl,rc,re,r4,r7,ro,rS,rQ,r1i,r6,r0,rt],[1,w0l,w2x,w1c,w5l,w4,wl,wo,w0k,w5,w4o,w1,w0,w2,w3,w1x,w6,w0d]⟩]
theorem Q2:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r2U,r09,r1p,rk,r1,rl,r6,r7,r8,r4,r9,ro,rS,rQ,r1i,ru,r0,rt],[1,0x1ee5107903d161210b64540,0x48167bc508e88d4d1a94c40,w0k,w4,wl,0x1beb623149359b3465234d800,0x1e09389f75886f3c077dad40,w0C,wI,wo,w1,w0,w2,w3,0xcccb45939a4437f6099b3b80,w6,w0d]⟩,⟨[r2U,r09,r6,r7,r8,r1,rl,rc,r21,r4,rg,ro,rS,rQ,r1i,rK,r0,rt],[43,w21,w9K,0x5a2549bd5da45d2969fd9bb700,w9N,w1J,w1K,0x4dfa84a698a3edeb630a1ae140,w9M,w1y,0x62dd05afd015031273f85bb580,w1L,w1M,w1N,w1O,w9L,w22,w9O]⟩,⟨[r2U,rn,r1k,rk,r1,rl,r6,r7,r8,r4,r9,ro,rS,rQ,r1i,ru,r0,rt],[1,w4q,w4p,w0k,w4,wl,w5o,w6K,w0C,wI,wo,w1,w0,w2,w3,w9J,w6,w0d]⟩,⟨[r2U,rn,r1y,rk,r1,rl,r6,r7,r8,r4,r9,ro,rS,rQ,r1i,ru,r0,rt],[1,w4s,w4r,w0k,w4,wl,w5o,w6K,w0C,wI,wo,w1,w0,w2,w3,weU,w6,w0d]⟩,⟨[r2U,r09,rk,re,r21,r1,rl,r6,r2N,r0S,r4,r9,ro,rS,rQ,r1i,r0,rt],[79,w9v,0xa00b001e4f6be6fc9f264361c0,0x6a89c8559d25ecbb3243c85c0,0x88318cffa40e4ba26c044ecc0,w9w,w9x,0x43ded518b1f6c3ca452890bb80,0xe2d02b22f4e6cbcd056f9b7540,0x3024f35dd49c94ffdb15b9ad80,w9y,w9z,w9A,w9B,w9C,w9D,w9E,-0x3c260fca8f252b5eb09900b1aa]⟩,⟨[r2U,r0t,rn,rk,rc,r4,r1,rl,r1H,rg,rj,ro,rS,rQ,r1i,r2,r0,rt],[1,w9n,w9s,0x22db56db08b209d0501680780,w0C,w5,w4,wl,0x2cbdea04ef5922041338bc280,w20,0x7fa5b6e97e25cdb90187800,w1,w0,w2,w3,0x1384cf28b4a9e22a3dfee12c0,w6,-0x129420329b7237dada5266c56]⟩,⟨[r2U,r7K,r7,r6,r1,rl,rc,rn,r1a,r4,r8,ro,rS,rQ,r1i,re,r0,rt],[1,0x3cbf2e45f74316f7716ba30,0x10f22b869cbffc4ef1c96b280,0x1b3463d527b81fccce8874d00,w4,wl,wo,0x8c4c317e3d0811ba25823ac0,0x2a3c5df81576d776b48d750,w5,0x7528ad1ce2c8c259396c8140,w1,w0,w2,w3,0x28bf12003b8633a2243c0b00,w6,w0d]⟩,⟨[r2U,r1k,re,r8,r1,rl,r3,r6,r7,rc,r4,ro,rS,rQ,r1i,rn,r0,rt],[1,w4p,w0k,w2x,w4,wl,0xad525b912cce75c18e20fc80,w1x,w4o,wo,w5,w1,w0,w2,w3,w4q,w6,w0d]⟩,⟨[r2U,r1y,r4,rc,rn,re,r1,rl,r3,r6,r8,ro,rS,rQ,r1i,r7,r0,rt],[1,w4r,w5,wo,w4s,w0k,w4,wl,weJ,w6u,w2x,w1,w0,w2,w3,0x2e09f39281ffe05d56bc70140,w6,w0d]⟩,⟨[r2U,r00,r8,r3,r6,r1,rl,rc,r1v,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[5,w9P,0x2d948ca443b030d6da102d900,0x750d35479ce4552bba72c1268,0xe73d5042584ea223c684a9500,w4t,w4u,w4v,w9Q,w6L,0xe6603c9187f34cd16a96ddae0,w4w,w4x,w4y,w4z,w9R,w4A,w4B]⟩,⟨[r2U,r1x,r6,r8,rk,r1,rl,r3,r7,r4,r9,ro,rS,rQ,r1i,rn,r0,rt],[1,w0l,w5n,w20,w0k,w4,wl,0x1e4c72adc4cddb83180d874c0,w6J,wI,wo,w1,w0,w2,w3,w1c,w6,w0d]⟩,⟨[r2U,r00,r1K,r3,r8,r1,rl,rc,r6,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[5,w9P,w9Q,0x14e45065d30830915e4415a88,weW,w4t,w4u,w4v,w9S,w6L,w9T,w4w,w4x,w4y,w4z,w9R,w4A,w4B]⟩,⟨[r2U,rn,r1a,r6,rk,r1,rl,r3,r8,r7,r4,ro,rS,rQ,r1i,r9,r0,rt],[1,w1c,w0l,w1x,w0k,w4,wl,0x6297dcf39d247a1472725ac0,w0C,w6C,wI,w1,w0,w2,w3,wo,w6,w0d]⟩,⟨[r2U,r00,r1p,r3,r6,r1,rl,r7,re,rc,r4,ro,rS,rQ,r1i,r8,r0,rt],[1,w6D,w6D,0x87c6a5c5382aac29659e2bc0,w1x,w4,wl,0x24a7061f84d6edf74c9bbbe40,weK,wo,w5,w1,w0,w2,w3,0x6996eaec35a91aa8c361a480,w6,w0d]⟩,⟨[r2U,r1w,r8,r3,r6,r1,rl,rc,r00,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[65,0x3349029a8dcabe303129f510,0x3d12eb7de97630d52838cfe480,0xe7870b22f8a412cc230c521a0,0x83c9f65cdcaa23b85b85e58780,weX,weY,weZ,w9U,wf0,0x65098ed6a44b22f534061a7c80,wf1,wf2,wf3,wf4,0x14fb13f784c424605571044840,wf5,wf6]⟩,⟨[r2U,r1k,r6,r3,re,r1,rl,r9,rn,r7,r4,ro,rS,rQ,r1i,r8,r0,rt],[1,w4p,w1x,weL,w0k,w4,wl,wo,w4q,w6C,wI,w1,w0,w2,w3,w0C,w6,w0d]⟩,⟨[r2U,r1t,r3,r00,r8,r1,rl,rc,r6,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[35,0xcd240a6a372af8c0c4a7d44,0x8a3aca609f11a6420c2e09510,wf7,0x1ff61a2416d899f14aece95ec0,0x1906043616fd3684be5806eb1,0x1a469f5f8ad6194ef76077bc0,0x173c60ba18ac81e4bc35026a80,0x491ee5b0811786ed4bf7180e40,0x15ffdc858157f81f27bca65080,0x3ab8365ce32a2198164d95f500,0x18648a78045ac1f04541627d4,0x44a6ffa45f86a432ed6ecca44,0x81d7ed77a2c445dc46dd2bc2,0x366353ebf27b72a64cbb1eeac,0xa5f6b031bb3ce4fed1ede3200,0x2bffb90b02aff03e4f794ca100,-0x131b14a7f041e754663b7238e2]⟩,⟨[r2U,r1y,r3,rn,r6,r1,rl,r9,re,r7,r4,ro,rS,rQ,r1i,r8,r0,rt],[1,w4r,weM,w4s,w6u,w4,wl,wo,w0k,weN,wI,w1,w0,w2,w3,w0C,w6,w0d]⟩,⟨[r2U,r00,r2N,r7,r6,r1,rl,r2,r4,rj,rx,ro,rS,rQ,r1i,rc,r0,rt],[1,w0l,w9u,0x1335d09125275bfb71975e80,0x149af526645d8e2242525a880,w4,wl,w5m,w5,w9t,wo,w1,w0,w2,w3,wo,w6,w0d]⟩,⟨[r2U,r02,ru,r9,r3,r1,rl,r1v,r8,r4,r6,ro,rS,rQ,r1i,rK,r0,rt],[5,0x3450d430e8a5db529a46e7c,0x44354c588ffbed3622e693e78,w4v,0xd1a74955ae650e1c44c8e19c,w4t,w4u,wf8,0x62b0d77232f159bd1a8957a80,wf9,0xab34a5116cac9f328bb9299e8,w4w,w4x,w4y,w4z,0x226b3b697e19aa8a199a0a0e8,w4A,w4B]⟩,⟨[r2U,rn,r1x,r8,r7,r3,r1,rl,re,r6,r4,r9,ro,rS,rQ,r1i,r0,rt],[1,w1c,w0l,w20,w6J,w9F,w4,wl,w0k,w5n,wI,wo,w1,w0,w2,w3,w6,w0d]⟩,⟨[r2U,rK,r1K,r8,r7B,r6,r1,rl,rc,r4,r7,ro,rS,rQ,r1i,r3,r0,rt],[5,w9R,w9Q,weW,w9P,w9S,w4t,w4u,w4v,w6L,w9T,w4w,w4x,w4y,w4z,0x1f1c19d7607895678065eeec0,w4A,w4B]⟩,⟨[r2U,re,r1a,rn,r8,r6,r1,rl,rc,r4,r7,ro,rS,rQ,r1i,r3,r0,rt],[1,w0k,w0l,w1c,w2x,w1x,w4,wl,wo,w5,w4o,w1,w0,w2,w3,w5l,w6,w0d]⟩,⟨[r2U,r02,r1w,r3,r8,r1,rl,rc,r6,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[125,w9U,0x73a63a4155bef33508e5a410,0x25cd8413b7e4b13a627d3852a0,0x7d6e070f49f4ce5090e4ec1880,0x595ea15376ace747cc5ef422f,0x5dd7a6e7822135d0e133f4c40,0x52fc34e1c5d5cfe7c4bd51c580,0xfc1c37c4b257f6e1a177651880,0x4e91ca6f17159ab869589b1f80,0xbfa47fe8639e58d5bd1eecc880,0x571dee880f8d46ec650e169ac,0xf52fda2679bc4a6cbdb04893c,0x1cfba06f469e18bc98f5f09fe,0xc23e2bb86202072d5b2e92fd4,0x34a66d4331b1bd17c36a719c80,0x9d2394de2e2b3570d2b1363f00,-0x443c2533357da7e4488b2a38de]⟩,⟨[r2U,r02,r1t,r4,r7,r1,rl,r3,r6,rc,r8,ro,rS,rQ,r1i,rK,r0,rt],[65,wf7,wf8,wf0,0x6d0cf73eca72d0acbbb4a8c700,weX,weY,0x16d1da8351eddc7d21566f0390,0x87cbaa90efbdfa941f5d2cacc0,weZ,0x4023a7ecc717e8aeff42f778c0,wf1,wf2,wf3,wf4,0x1ad600b4131e7d303036ea11a0,wf5,wf6]⟩,⟨[r2U,r09,ru,r9,r3,r1,rl,r1v,r8,r4,r6,ro,rS,rQ,r1i,rK,r0,rt],[5,wfa,0x422a240ea6e572a4e8dfceda0,w4v,0x95b55632f92702cd9eacf810,w4t,w4u,wfb,0x6823ed8ca082a095b5460fcc0,wf9,0xaa86424e1efa76577861929a0,w4w,w4x,w4y,w4z,wfc,w4A,w4B]⟩,⟨[r2U,r09,r1K,r8,r3,r1,rl,rc,r6,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[5,wfa,wfb,0x55cecf6c80a8d1f9e0e57af00,0x184c3e365782fcd8befa08bf0,w4t,w4u,w4v,w9S,w6L,w9T,w4w,w4x,w4y,w4z,wfc,w4A,w4B]⟩,⟨[r2U,r1a,rn,r8,r3,r1,rl,rc,r6,r4,r7,ro,rS,rQ,r1i,re,r0,rt],[1,w0l,w1c,w2x,w5l,w4,wl,wo,w1x,w5,w4o,w1,w0,w2,w3,w0k,w6,w0d]⟩,⟨[r2U,r09,r1w,r3,r8,r1,rl,rc,r6,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[95,w9U,0x53779e6df1c4d8b29d07cc90,0x1a22fa62f3b779339256feba20,0x65e59650d8c87958bb1081fd00,0x43ebc249ac1d01b1725ca5105,0x4751f9ba2fb2d6fae898206c0,0x3f1198d48c1d60916c8fe1fc80,0xbff31710c7810d4cfe7ea55000,0x3bb67b213a810f2ffe249eda80,0x9257075f83f4bde5789283a280,0x423577d80bd1c543051f2fe64,0xba57915070ffbdaecd9a74994,0x1606ea9202782747a7733bfea,0x939fe3c9922a8055abb2c1a1c,0x2b4c96650a892c10734ef5f140,0x776cf64275021e5ffc493db500,-0x33dbca5a1e69bd09a7c5ece38a]⟩,⟨[r2U,r09,r1t,r3,r8,r1,rl,rc,r6,r4,r7,ro,rS,rQ,r1i,rK,r0,rt],[25,0x23b59d7c093b3f802fc982a8,0xa6ef3cdbe389b1653a0f992,0x7dd61ca56f7bdb8508653e628,0x1ad0a0d1e834c19e1647b66b00,0x11dfb9dd7e2294a7f5ac973a3,0x12c4bafb1a06a45cf9d730f40,0x1098d7605ac45cc7f425dd2780,0x343aa4105c3560605ad5112ec0,0xfb6c21637d11ef1aeab523980,0x29f14b66eb673c9134808faf00,0x116c62e8031c41627a9c6aebc,0x31099207b1f27548f2bcdb50c,0x5cbece30e1f9e8c1e9796866,0x26d93bf1ad339b09123c83cc4,0xb64ff28103f0b988a2240b8c0,0x1f6d842c6fa23de35d56a47300,-0xda5a10a3de5ee60db4f0871c6]⟩,⟨[r2U,r14,ru,rx,r12,rk,r1,rl,rb,rc,r5,r6,r7,ro,rS,rQ,r1i,rt],[1,wfd,0x24fe6d5ab5b540f43bbe80d80,w9V,0x2cb283176030b30a795ec7c0,0xbda039d8f99dc3e5779307c0,w4,wl,w6,w9V,w9W,0x1397c0af23c543b52d668c680,0x570a75534b5a6c2958f312c0,w1,w0,w2,w3,-0xa4c6918034d2e30465d94136]⟩,⟨[r2U,r0H,r8,rc,r6,r20,r1,rl,r01,rx,rb,r7,r5,rS,rQ,r0N,r0,rt],[43,w1L,0xc30ad453bcdffa559ffd0ff40,0x1a83e4edd14c6c7144b89f86a0,0x5d40aa902f4f7752d560cc1680,w4n,w1J,w1K,w4n,0xcf879bd55f5c22b527ff03220,w1y,0x4c44fda3e55459df91e9a1c700,0xceca268dfbbcc0f7d33c8bc0,w1M,w1N,w1O,w1y,-0xf5ede3d2da0653d68c7638412]⟩]
theorem Q3:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r2U,r7,rk,r12,ru,r1,rl,r21,re,r5,r0d,rb,ro,rS,r5T,r2j,r0,r4m],[1,0x175d32ca0faefcb9e8c62017c0,wfe,wo,0x86df31b71bde668f5e3c24980,w4,wl,wo,0x18bce5ff2a3d6325b565545740,w8,w0t,w5,w1,w0,w2,w3,w5,-0x19f49d0776fac1c4aa95658b6]⟩,⟨[r2U,r14,ru,rk,r12,r8,r1,rl,r6,r7,rb,rc,ro,rS,r5T,r2j,r20,r4m],[1,wfd,0x2a70c076fb826ee63c87b4340,0x166c2b110a92f21b5097ecc80,0x30a17400db57cd09590af600,0x7563bda8a71e68a562662f40,w4,wl,0x109ac424caf086027868f5f40,0xa08d5b3fe05413a24b2c0900,w6,w9V,w1,w0,w2,w3,w9W,-0xaca473532b21170225319db6]⟩,⟨[r2U,r0t,r8,rk,r12,ru,r1,rl,r6,r7,r4,r9,ro,rS,r5T,r2j,r0,r4m],[1,w9n,w0C,0x135c5b2cc0876af65f935a3c0,w1c,w9J,w4,wl,w5o,0x107e471c1b26ea756286353c0,wI,wo,w1,w0,w2,w3,w6,-0x764a5b15f9bef59d58437bb6]⟩,⟨[r2U,r14,ru,rk,r12,r8,r1,rl,r6,r7,rb,ro,rS,r5T,r2j,rc,r0t,r4m],[3,wff,0x85b688e05aa6d6f0e10ee7c40,0x492aea9158737d50414a0bb80,w9u,0x101c4a31669b0ca0b2f0e37c0,wfg,w9X,0x2b6c04f2f8b207c93dc316b40,0x17385b83628b563066aaf0c00,w9Y,w5p,w5q,w2y,w5r,0x177c4de72d845d5e9653ba340,w9W,-0x215a91d9f6dffad01ee459222]⟩,⟨[r2U,r2,rj,r0H,r1,ra,r0S,rd,r5,r4,r9,r9j,rS,r1T,r8j,rr,r0,r9r],[1,w5s,w3O,w1,w4,w1z,w3Q,w1A,w8,wI,wo,0x3d96c60c3da4b717fa4ddfd00,w0,w2,w3,w9Z,w6,0xd3626c57d2674405b100ace4]⟩,⟨[r2U,r00,rd,rk,r0H,r1,ra,r0S,rj,r4,r9,r9j,rS,r1T,r8j,r2,r0,r9r],[1,w0l,0xae42531e3491d5bb8ec83c80,0x11b07cce88f7db0b9d3cda780,w1,w4,0xa23f4c1719ac4dd1f91fcb40,0x2022a98442fcc7516c502e380,0x1e31b9e1ddd84204ccb2c2e80,wI,wo,0x4c56cd77cb775893c1138d400,w0,w2,w3,0x13317376589b19255a6eae000,w6,0xd8bf86506310f31b6da5a624]⟩,⟨[r2U,rj,rd,r0H,r1,ra,r02,r2,r0S,r4,r9,r9j,rS,r1T,r8j,rk,r0,r9r],[1,0x238ed3da6e81f11a8957bc280,0xc3b6bb0077389212815c2180,w1,w4,0xb7b3b3f95c530a28ebb3b040,w0l,0x9ce86035b7226bf504df9d00,0x196e490d8e28ac764081f6a80,wI,wo,0x530b2dee804b736eece1c4d00,w0,w2,w3,0xc5362d5f84e2bf5e097e1380,w6,0xfe4b3c1c57b4bcb3962876e4]⟩,⟨[r2U,rj,rd,r0S,r0H,r1,ra,r09,rk,r4,r9,r9j,rS,r1T,r8j,r2,r0,r9r],[1,0x28ebedd2ff2ba03045fcb5680,0xd92b22e2b9df4e6973f00680,0x1ac58f8bb253183bafab34f80,w1,w4,0xcd281bdb9ef9c67fde479540,w0l,0x6f648dd67a47ce023f2e7f80,wI,wo,0x51b3e7705c2107a97db886800,w0,w2,w3,0x6b98905e493459462d45a00,w6,0x103a85614e85e6bc952cd7024]⟩,⟨[r2U,r0I,raR,r0H,rr,r1,rl,r01,r14,rj,ry,r0b,rS,r1T,r8j,rk,r0,r9r],[1,0xd5ba10a4005a3c0e8826d3c0,w20,w1,0x1ea133128c308f70153450bc0,w4,wl,w1c,w8,0xe1e0b81656d60f9a77e234c0,0x25e59175090df191278ec7f40,0x4cec85d853533c867f1693a80,w0,w2,w3,0x1a9a0b091d6c7dba1e3eddec0,w6,0x4398069ca0436303c691f284]⟩,⟨[r2Z,r0b,r1c,rj,r2,rd,r1,ra,re,r5,rb,rh,r3X,rdj,rw6,r2z,r0,r0H],[1,w0t,0x160d380fd5c775756f193b510,w0a,0x3a6519b4d23eaf8e3fe7d72b0,0xceb3bd7613cb7fbbb590e10,w4,0xe834d04657301225b09cd0,0x3a0642a03dcd227b9218a6140,w8,w5,w1,w0,w2,w3,0x4fbfc907b6d084df6c573550,w5,0x18d8cc220e838e58a7f81c712]⟩,⟨[r2Z,rd,r6Y,rj,re,r1,ra,r1c,r5,ri,rb,rh,r3X,rdj,r88,r7,r0,r0H],[1,w1A,wa0,w0a,w2X,w4,w1z,w3Q,w8,w0t,w5,w1,w0,w2,w3,w6M,w5,w2Y]⟩,⟨[r2Z,rd,rt,re,rr,r1,ra,rj,r1c,r5,rb,rh,r3X,r6I,r88,r0d,r0,r0H],[1,w1A,w6N,w2X,w6O,w4,w1z,w0a,w3Q,w8,w5,w1,w0,w2,w3,w0t,w5,w2Y]⟩,⟨[r2Z,rd,rt,re,r9,r1,ra,rj,r1c,r5,ri,r4,rh,r3X,r6I,r88,r0,r0H],[1,w1A,w6N,w2X,wfh,w4,w1z,w0a,w3Q,w8,w6O,wfi,w1,w0,w2,w3,w6,w2Y]⟩,⟨[r2Z,r5,rd,r1c,rj,rr,r1,ra,r0H,re,rb,rh,rF,r9Z,r88,r0d,r0,raS],[1,w8,w1A,w3Q,w0a,w6O,w4,w1z,w2Y,w2X,w5,w1,w0,w2,w3,w0t,w5,wa0]⟩,⟨[r2Z,r5,rd,r1c,rj,r1,ra,r9,r0H,re,ri,r4,rh,rF,r9Z,r88,r0,raS],[1,w8,w1A,w3Q,w0a,w4,w1z,wfh,w2Y,w2X,w6O,wfi,w1,w0,w2,w3,w6,wa0]⟩,⟨[r2Z,r0b,rq,rr,r0Q,rl,r2z,r2,r5,ry,rh,roc,rrl,r8,r3M,r08,r0,r7n],[1,0x1644f8cfe684ed5d22f76ba00,0x9ce3946e03fb5870082e3fa8,w2W,w3R,wl,0x661a34b56d72765ba5264c80,0x29531cd60df9cdf6fb6ffd40,w8,w5,w1,w3,w0,0x227d76bc8089ccb9f8cc4f00,w0a,w4,w6,w2]⟩,⟨[r2Z,rq,r5F,r3,rN,rr,r0Q,rl,r2,r5,rb,r1n,rh,roc,rrl,rx,r08,r7n],[1,w4C,0x4c66f59df8f58cb24e1a2bc0,0x65d954e86fc48e4ac71e5cc0,w5,w2W,w3R,wl,0x151b2d3cd7eefd576b9163740,w8,w6,wen,w1,w3,w0,0x197442351ea7560ec048cb4c0,w4,w2]⟩,⟨[r2Z,rd,rq,r0Q,ra,r2,rj,r5,ri,r4,rh,roc,rrl,r0Z,r0w,r08,r0,r7n],[1,w1A,w4C,w3R,w1z,w5s,w0a,w8,w0t,w5,w1,w3,w0,w3Q,-0x3bc7b39783b6d6ec53cfb6880,w4,w6,w2]⟩,⟨[r2Z,ra,rd,ry,r08,rrm,r0Q,rj,r7,r5,rU,r5W,rh,rF,rjN,r88,r0,r4m],[1,wfj,wfk,w5,w4,0x2644bd679790070eb17469600,w3R,w0a,0x6d7d2bec95523e9775412280,w8,w3S,w5s,w1,w0,w2,w3,w6,wfl]⟩,⟨[r2Z,rf,r7,rod,ra,r0Q,rd,r5,r08,rfp,rU,ry,rh,r3X,r0N,r6f,r0,r5k],[1,0x1cc518c17fd776d6ec6c45d00,0x49f90c8248f68e899efb5fb80,0x333127e5ea10795f0954b2380,0x19dd10e54620818cb384f9cc0,w3R,0x1a9d4155b7ceda0b4cdf80e00,w8,w4,0x2fdbc5a81782840100432b500,w3S,w5,w1,w0,w2,w3,w6,-0x433c203b5e3c921131727396]⟩,⟨[r2Z,r2,rfp,rU,rcz,r0Q,ra,rr,r08,r5,rd,ry,rh,r3X,r0N,r6f,r0,r5k],[1,w5s,w0a,w3S,wfm,w3R,w1z,w9Z,w4,w8,w1A,w5,w1,w0,w2,w3,w6,w6N]⟩,⟨[r2Z,rN,r2,rfp,rd,rcz,r0Q,ra,rr,r08,r5,rU,rb,rh,r3X,r0N,r6f,r5k],[1,w5,w5s,w0a,w1A,wfm,w3R,w1z,w9Z,w4,w8,w3P,w6,w1,w0,w2,w3,w6N]⟩]
theorem Qj:WidePrice73.allOkay73 17 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r2U,r4,rkF,r0H,rr,r1,ra,rd,r2,r5,r1H,r9,raR,rS,r1T,r8j,rkG,r0,rrk],[1,wI,wa1,w1,0x265561804b6c3fde9cb3dc780,w4,0x4fabb9500fdaba85fb43c340,0x5baec0572ac0426f90ec3480,0x21e1e72f4f910ad60f05f2f80,w8,wa1,wo,w3O,w0,w2,w3,wa1,w6,0x6f5fa1771d21250c8650fe1c]⟩,⟨[r2Z,r2i,r1O,rj,rd,rX,r1,ra,r2,r7,r5,rp,rb,rh,r3X,rdj,rw6,r0,r0H],[1,0xe4cbf63d9f1c6ec29a113e4,w2z,w0a,w14,w3T,w4,w15,w0W,w4D,w8,w2b,w5,w1,w0,w2,w3,w5,w1m]⟩,⟨[r2Z,rd,r2i,rj,r7,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r3X,rdj,r88,r0,r0H],[1,w14,wfn,w0a,0x140f270e44b8293c3bbb15c00,w0W,w4,w15,w2z,w2z,w8,w5,0x222f94523e2d61397aaf38980,w1,w0,w2,w3,w5,w1m]⟩,⟨[r2Z,rt,rd,rj,rX,r6h,r1,ra,r7,r1O,r5,rp,ry,rh,r3X,r6I,r88,r0,r0H],[1,w1P,w14,w0a,0x4b0d0fa0a905ae2a7c185f80,w0W,w4,w15,0xf5e56143a27ce5993f98fc80,w2z,w8,w6P,w5,w1,w0,w2,w3,w6,w1m]⟩,⟨[r2Z,rlG,rt,rj,r2,r1,ra,rp,r1O,r5,ry,rr,rh,r3X,r6I,r88,rd,r0,r0H],[1,0x177414e234d1c66d46c79dd80,0x450e1971ace2da93dbdc782a,w0a,0x2016ecc9ca50201da6c099e00,w4,0x593b9b6d8134f3b2d20af3c0,w6P,w6P,w8,w5,0x162831bc1a5b08bbaa129ff80,w1,w0,w2,w3,0x653ea2749c1a7b9c67b36500,w6,0x850ca7c0c69f51d43a4868f2]⟩,⟨[r2Z,rp,rt,rd,rN,rX,r6h,r1,ra,r7,r1O,r5,rb,rj,rh,r3X,r6I,r88,r0H],[1,w4E,w1P,w14,w5,0x121991e774389098ff5df5180,w0W,w4,w15,0x1f59526d07f98a33c5d20a80,w2z,w8,w6,w0a,w1,w0,w2,w3,w1m]⟩,⟨[r2Z,rlG,rt,rj,rN,rX,rp,r1,rl,rr,r1O,r5,r2,rb,rh,r3X,r6I,r88,r0H],[1,wfe,0x51b5edc040662a0768d2e4ca,w0a,w5,0xa3ecbd9c4c761d9745ed3f80,w4E,w4,wl,0x3ce09b46ab09dd591b9be8580,wo,w8,w9q,w6,w1,w0,w2,w3,0x1fce054c2a84d637d29503f2]⟩,⟨[r2Z,rd,rt,rj,r2,r9,r1,ra,r28,r1O,r5,r0w,r4,rh,r3X,r6I,r88,r0,r0H],[1,w14,w1P,w0a,w0W,wo,w4,w15,w1d,w2z,w8,w4F,wI,w1,w0,w2,w3,w6,w1m]⟩,⟨[r2Z,r5,r7m,r1O,raS,rU,r2,rbD,ra,rr,r08,ry,rp,rh,rF,r9Z,r88,r0,rd],[8,wfo,wfp,w4G,wfq,0x6c5dd707b2caa601b61da189c,wfr,wa2,wfs,0x474bc679c4d3cfa98f7f99bcc,wft,wfu,w4G,wfv,wfw,wfx,wfy,wfz,wfA]⟩,⟨[r2Z,r08,r1O,rj,r3w,rsS,rd,ra,rr,r2,r0d,ry,rh,rF,r9Z,r88,r5,r0,r4m],[12,0x89459371dd328a28a6752d44,wfB,wa2,wfB,0xb81e86b9e8454eb6883728a82,0x97afa989aa8e856a1fe012de6,0x8ead644456625f7aefa1bdee6,0x804e2ce25f19b0158bb2a7a68,0x9dd10a5edb5187455abaa124e,0x1f04bc48dea3fbe5691abcd800,0x78aec858b6e9e369147fe8200,0x85cfc4667e49a43bff929150,0x1789b6bc037e9eb26008bb310,0x2c848bee80f2d61fa3448408,0x12a5b65f865635efdfcb208b0,0x9a79525d1316e5a538f5a400,0xf15d90b16dd3c6d228ffd0400,0xaf5d20b05c49cdb8afe6b653]⟩,⟨[r2Z,rN,r7m,r1O,raS,rX,r2,rbD,ra,rr,r08,rb,r5,rp,rh,rF,r9Z,r88,rd],[8,wfu,wfp,w4G,wfq,0x4726bfbe11a8cbb22ad9987cc,wfr,wa2,wfs,0x8e728637d67c9b5bba5932398,wft,wfz,wfo,0x303b27b5893990b2a980a000,wfv,wfw,wfx,wfy,wfA]⟩,⟨[r2Z,r9,rd,r1O,r5,r28,r2,r1,ra,r4m,r0H,r0w,r4,rh,rF,r9Z,r88,r0,rj],[1,wo,w14,w2z,w8,w1d,w0W,w4,w15,wfn,w1m,w4F,wI,w1,w0,w2,w3,w6,w0a]⟩,⟨[r2Z,r1q,r0q,rf,rj,r5,r33,rl,rp,r08,r2,ri,rb,rh,r3X,r9Z,r88,r0,r9G],[4,wa3,w4H,wa4,wa5,wa6,w4G,wa7,w4H,wa8,wa9,waa,w4I,wab,w5t,wac,wad,w4I,0x1b087b1b4f74ae2a9309b84fa]⟩,⟨[r2Z,r1q,r0q,rf,rp,rj,r5,r33,rl,rb,r08,ri,r2,rh,r3X,r3E,r88,r0,rgu],[4,wa3,w4H,wa4,w4H,wa5,wa6,w4G,wa7,w4I,wa8,waa,wa9,wab,w5t,wac,wad,w4I,wfC]⟩,⟨[r2Z,r1q,r0q,rf,rp,rj,r5,r33,rl,ri,r08,r2,rb,rh,r3X,r6I,r88,r0,r52],[4,wa3,w4H,wa4,w4H,wa5,wa6,w4G,wa7,waa,wa8,wa9,w4I,wab,w5t,wac,wad,w4I,wfC]⟩,⟨[r2Z,rd,rq,re,rT,r1,ra,rj,r5,ri,rb,rh,rhJ,rgA,r2K,rjO,r7,r0,r0H],[1,w1A,w4C,w2X,w6Q,w4,w1z,w0a,w8,w0t,w5,w1,wfD,w2,w3,w0,w6M,w5,w2Y]⟩,⟨[r2Z,rd,rq,re,r1,ra,rj,r5,ri,rb,rh,rgB,rhK,r0H,r6f,r7,rT,r0,reo],[1,w1A,w4C,w2X,w4,w1z,w0a,w8,w0t,w5,w1,w2,w6Q,w2Y,w3,w6M,w6Q,w5,w0]⟩,⟨[r2Z,rd,rq,re,rdh,r1,ra,rj,r5,ri,rb,rh,r0H,rT,r6f,rjO,r7,r0,r7n],[1,w1A,w4C,w2X,wfD,w4,w1z,w0a,w8,w0t,w5,w1,w2Y,w6Q,w3,w0,w6M,w5,w2]⟩,⟨[r2Z,rN,ra,rb,rp,r08,rrm,r0Q,rj,r7,r5,r5W,rh,rF,rjN,r88,rm,rd,r4m],[1,w5,wfj,w6,w4E,w4,0x2583d0c8c16b20cbe6ce66e00,wfE,w0a,0x738490e3467970adca713680,w8,0x160b98d4ff268f66b7956b280,w1,w0,w2,w3,wfF,wfk,wfl]⟩,⟨[r2Z,r5,r1E,rm,rr,rU,rrn,r1,ra,rd,r0H,rp,ry,rh,r3X,r2j,rdk,r69,r0],[1,w8,wfG,wfH,0x2d0af5696222784ef03ab9c0,0x1fd6174addc24c10ff888b040,wfI,w4,wfJ,wfK,wfL,0x32c84ce8acf3a2767c1ecb40,w5,w1,w0,w2,w3,wfM,w6]⟩,⟨[r2Z,rj,rd,rm,r5,r28,r2,r1,ra,r0w,r0H,rU,ry,rh,r3X,r2j,rdk,r69,r0],[1,w0a,w14,w1d,w8,w1d,w0W,w4,w15,w4F,w1m,w3S,w5,w1,w0,w2,w3,w1P,w6]⟩,⟨[r2Z,r5,rd,rm,r2,r3w,ra,r1,r69,rj,ri,r7,ry,rh,r3X,r2j,rdk,r0H,r0],[1,w8,w14,w1d,w0W,w2z,w15,w4,w1P,w0a,w3S,0x2af0c48de39d20090dd870880,w5,w1,w0,w2,w3,w1m,w6]⟩,⟨[r2Z,rN,r1E,rm,rr,rX,rrn,r1,ra,rb,rd,r0H,rp,r5,rh,r3X,r2j,rdk,r69],[1,w5,wfG,wfH,0x59cbdd5b5deee8af17297100,0x2cc0e7f1fbcc706026eeb740,wfI,w4,wfJ,w6,wfK,wfL,w4E,w8,w1,w0,w2,w3,wfM]⟩,⟨[r2Z,rp,rm,ra,rd,r1E,re,r1,rj,r5,r0H,rb,r7,rh,rF,r1i,r1g,r0,r86],[1,w2b,w1d,wfN,wfO,w3T,wae,w4,wfP,w8,w1m,w5,wfQ,w1,w0,w2,w3,w5,w1P]⟩,⟨[r2Z,rm,rd,r5,r28,r0w,r1,r2,ra,r0H,rj,rU,ry,rh,r3X,r0N,r6f,r0,r5k],[1,w1d,w14,w8,w1d,w4F,w4,w0W,w15,w1m,w0a,w3S,w5,w1,w0,w2,w3,w6,w1P]⟩,⟨[r2Z,rd,r8O,rm,r3w,r0Q,ra,ri,r5,r2,r7,ry,rh,r3X,r0N,r6f,r08,r0,r5k],[1,0xbe43653a6f35add12067ac00,w0a,-0x70606dfb77dfbd458c99fd80,0x70606dfb77dfbd458c99fd80,0x47e8eceeb932186a3c928ef3,0xb2405e33545025e78abf3ac0,w3S,w8,0xf660844b2bb06b3c41ecc900,0x1bab6d6f03e11580fdf952880,w5,w1,w0,w2,w3,w4,w6,0x13c0274bc32959f91d18244a]⟩,⟨[r2Z,rf,rm,rb,rod,ra,r0Q,rN,r5,r08,rfp,rp,rd,rh,r3X,r0N,r6f,r7,r5k],[1,0x1ba3b5d33ea01d72bc7342100,wfF,w6,0x31af4ea83dc6acd97408ad380,0x197c9a95db0e0e6b4e31f88c0,wfE,w5,w8,w4,0x2eba62b9d64b2a9cd04a27900,w4E,0x1a3ccb064cbc66e9e78c7fa00,w1,w0,w2,w3,0x47b646a5c687dbc13f0958380,-0x40386dc005a8f90606da6996]⟩,⟨[r2Z,rN,rm,r2,rd,r3w,r7,r1,ra,r5,r0H,r0d,rh,r3X,r0N,r6f,rb,rj,r5k],[1,w5,w1d,w0W,w14,w2z,0x1951ed7656d2581d70a1f680,w4,w15,w8,w1m,w3P,w1,w0,w2,w3,w6,w0a,w1P]⟩,⟨[r2Z,r1C,rH,re,rr,rE,r0Q,rl,rf,rb,r5,r08,rp,rh,rF,r3E,rdk,rm,r6n],[3,wff,wfR,0x2055fe17d5ec7ccfa7e98ec80,0x3ea56ae13f7f08cc19d407f80,0x3b61563b4f7d8fda10baf9bc0,0x9fd50b6b8b5f873d469f154d9,w9X,0xa7ec81bea8589edcbf80eb00,w9Y,0xbccd2bc71754dfc9f048ac0,wfg,wfR,w5p,w5q,w2y,w5r,0xaadd4756dcd43d8bc4bae1300,-0x1ee53b4809e78a90d318bc3a2]⟩,⟨[r2Z,r13,r7,re,r1Q,rj,rm,r0Q,rl,r08,r4,r9,rh,rF,r3E,rdk,rre,r0,r6n],[1,0x71d2a1332e05744a0681d540,0xbb355ac10ccb41fb6f4e30740,0xf8766c5722e79275f03d1a0c0,0x7908c52d99d32766d4bea0200,0x8c1f7214317e3490e89585a00,0xc02c69ed9696901518cfc5680,0x192e3706987bc395986fbf36f3,wl,w4,wI,wo,w1,w0,w2,w3,0xd6c5d0de9a73aac648448780,w6,-0x4bd9bd75140a807d3b42e0636]⟩,⟨[r2Z,r13,rp,rE,rr,rm,r0Q,r5y,r08,rob,r4O,r4,rg,rh,rF,r3E,rdk,r0,r6n],[269,0x2c1a8632d9c6ae1b6c3122e80,0xb28162af65e06b14ff26818080,0xd2fb81f9eff2a0a0926f582800,0x31c5bb8867adf079d2afb68a300,0x218fa9393a51039f7495509f080,0x21dc18758dcdbc8d8140e523557,0xc9f2e6277432fd07241ff0040,0xc052cfe8dc92cee64936d615f,0x80379854b33162dca36b36a00,0x36f8dc7572fc96596d8ecd2800,0xa914e0b1a045054738b8893780,0xb259176548a4a7cc2577e30680,0xbb79c1d4ee44821964bc0396c,0x20fa46af6a3abbac93e190edfc,0x3e5f096227543954536953a5e,0x1a202b832ae0c8e6bd8b419814,0x15229c163408a0a8e7171126f00,-0x6ac613445f776d18bf92cf8d3e]⟩,⟨[r2Z,rE,rl,re,rpQ,rX,rm,r0Q,r08,rob,rj,rp,r4,rh,rF,r3E,rdk,r0,r6n],[1,0xd174a16cf11f8949253e1e00,0x41f907cb3094f00b330447f80,0x362c3acff635c27defcdb0c80,0x4138d75abee6978c99a9c0e40,0x38a6b630ff346fe48909c680,w1w,wfS,w4,w8,0x5ff62cfc8991495818303a00,w2b,w5,w1,w0,w2,w3,w6,wfT]⟩]
theorem Q9:WidePrice73.allOkay73 18 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r2Z,r29,rm,r08,rX,r0Q,rl,rj,r40,rE,r4,r9,rh,rF,r3E,rdk,rr,r0,r6n],[1,w0l,w5n,w4,w2x,w6R,wl,0x1e300a2d80996e0b1c6b84f60,0x4ef3df8e8f277afdaed44620,0x13cbaa8d83e6136fbe2219700,wI,wo,w1,w0,w2,w3,0x4a3bf683d80d4ecaf6d3a3da0,w6,w0d]⟩,⟨[r2Z,r0K,r7,r0L,rm,rf,r0Q,rl,rE,r08,rj,r4,r9,rh,rF,r3E,rdk,r0,r6n],[1,w8,w4J,w0C,w4K,w5u,w4L,wl,w4M,w4,w4N,wI,wo,w1,w0,w2,w3,w6,wfU]⟩,⟨[r2Z,r0K,r7,r08,rj,rm,r0Q,rl,rf,r0L,rE,r4,r9,rh,rF,r3E,rdk,r0,r6n],[1,w8,w4J,w4,w4N,w4K,w4L,wl,w5u,w0C,w4M,wI,wo,w1,w0,w2,w3,w6,wfU]⟩,⟨[r2Z,r13,r0w,rH,r2,rm,r0Q,rl,r08,rj,ri,r4,rh,rF,r3E,rdk,r28,r0,r6n],[1,w0l,-0x562c2b5504cdda76b7a7b4d80,wfV,0x1e187a6d9029d6f6d501acc0,0xd323bdec08b81c531ebff280,w6R,wl,w4,w0a,w0t,w5,w1,w0,w2,w3,0x92c6864540c3e74e47044380,w6,w0d]⟩,⟨[r2Z,r1C,rH,re,r0q,rf,r0Q,rl,rE,r08,rb,rp,rh,r3X,r8v,r88,ri,rm,r52],[9,0x5074859079f142460daa9ac0,0x4397e97d8f6b3f8b4ba201200,0xb22223170dcbee97bcfbe6400,0x23667835545fe9f5dd0da040,0x1ec31cb5418eaabf959e96700,0x1f718c7bb850931b111e65568b,0x6c1b3f3ff211c73642ebfb40,0xaf345f901b30bde506167d900,0x66f42e9565e5e79e7cd7e1f3,0xb5062c85125ed51d9ebfdc300,0x22728d736b9179b6bf5954080,0x645bd34cdeb73b2cffadecfc,0x11a7490d029ef705c8068c64c,0x216368f2e0b62097ba736306,0xdfc48c7a4c0a873e7d858684,0x25922b10ce65c31347ea61200,0x20685627d6162234d95004f080,0x611c80dec8429cf134ebe8b66]⟩,⟨[r2Z,r13,r7,rj,rm,rE,r1Q,r0Q,rl,r08,r4,r9,rh,r3X,r8v,r88,rH,r0,r52],[1,w0l,0x620255afacb7ee4cf023b800,0x1135253fbea86fbaa686cab40,0x18402be9ed9a5da983ac5e2c0,0x586f80596876df228e02f820,0x3a5705ebd84d082bb9014b60,w6R,wl,w4,wI,wo,w1,w0,w2,w3,0x10d84dbc4439f3d7d3fc49460,w6,waf]⟩,⟨[r2Z,r29,re,r08,r5u,rH,r0Q,rl,rj,r9,ri,r4,rh,r3X,r8v,r88,rm,r0,r52],[1,w0l,w0k,w4,0x89c07ac9685628abfb3dd0c0,0xdc33e15443bff3f3d289bbc0,w6R,wl,0x11f5eb771c9d5555ca5e17280,0x724d26cfe49386e819ff1aa0,0x6f4df7863213918b023c71c0,0x1133631f0d8760b7435545020,w1,w0,w2,w3,-0x405d37a6c7f43504d7bbaf00,w6,waf]⟩,⟨[r2Z,r0K,r7,r08,rm,rf,r0L,r0Q,rl,rj,rE,r4,r9,rh,r3X,r8v,r88,r0,r52],[1,w8,w4J,w4,w4K,w5u,w0C,w4L,wl,w4N,w4M,wI,wo,w1,w0,w2,w3,w6,w6S]⟩,⟨[r2Z,r0K,r08,rj,r0L,rm,r0Q,rl,r7,rE,r4,r9,rh,r3X,r8v,r88,rf,r0,r52],[1,w8,w4,w4N,w0C,w4K,w4L,wl,w4J,w4M,wI,wo,w1,w0,w2,w3,w5u,w6,w6S]⟩,⟨[r2Z,r8u,r0q,rj,rE,rb,rm,r0Q,rl,rp,r08,rH,re,rh,r3X,r6I,r88,ri,r0],[1,wag,w8,wfW,wfX,w5,wfY,wah,wl,wfZ,w4,wg0,wg1,w1,w0,w2,w3,wg2,w5]⟩,⟨[r2Z,r7,rm,r1E,r0f,rX,rgx,ra,rj,rd,r5,rp,rb,rh,r3X,r1i,r1g,r0,r4Y],[1,w4D,w1d,w0W,w1B,wae,w1P,0x12e76298782203ce34db313c0,0xf24a5f90cbd0e5c5b9f6f700,0xbc3852dd3f45eb15dc6cc300,w8,w2b,w5,w1,w0,w2,w3,w5,w6T]⟩,⟨[r2Z,r1E,re,r7,r0f,rm,rd,ra,r5,r4Y,rj,rp,rb,rh,rF,r1i,r1g,r0,rgy],[1,w3T,wae,wfQ,w1B,w1d,wfO,wfN,w8,w6T,wfP,w2b,w5,w1,w0,w2,w3,w5,w1P]⟩,⟨[r2Z,r13,rm,rdz,r0f,r1Q,r4Y,r2,rl,r9f,rf,r4,r9,rh,r3X,r1i,r1g,r0,r87],[1,w0l,0x1861debfadec32aa305a3b8c0,0x218ee8a2c82212aefb4ab52c0,w1B,0x145c0b45416cef59e2de809c0,0x434e5a0db6677e83b610dfb73,0x5eae47631dec8e28cf8bc1640,wl,0x64b3c9c1ef344cfe77a44fb40,w2W,wI,wo,w1,w0,w2,w3,w6,waf]⟩,⟨[r2Z,rm,rdz,r0f,re,r8p,rrf,rl,r4Y,r4O,r5,r4,r9,rh,r3X,r1i,r1g,r0,r87],[1,wg3,0x3a6fb31ece5f59b7fea5df8c0,w1B,0x180fe2c9a770a0b835acb47c0,0x374bb0b245ac525a82ad84b80,0x2dbbc17d9ffb4ac1b93a99d00,wl,0x5cecfa2737e678b3ebe0d2d73,wg3,w8,wI,wo,w1,w0,w2,w3,w6,0x102509147f45ea7f6580618f6]⟩,⟨[r2Z,r13,rm,rX,r0f,r2,r4Y,rr,rl,rgz,rj,r4,r9,rh,r3X,r1i,r1g,r0,r4O],[1,w0l,0x18d00f4bb8308462baf61c38,0xaba0ad7d5b8e84af69fdb638,w1B,0x10eac528be56e32ca4f5d35e0,wg4,0x34ffd943f15fa339ac1b67610,wl,wai,0x2943c424e31b2a86a2fe1120,wI,wo,w1,w0,w2,w3,w6,0x841385224bcad40d4d382370]⟩,⟨[r2Z,r29,r0f,r4Y,rdT,rm,rgz,rl,rr,rj,rE,r4,r9,rh,r3X,r1i,r1g,r2,r0],[1,w0l,w1B,wg4,w2x,0x11d9e03bb93e3c279b7a59da8,wai,wl,0x454cb88aef1ad71b1be65f780,0x1b078b2ccaca807a91e055348,0x8266fa37edd99f0b7e57c0b8,wI,wo,w1,w0,w2,w3,0x191134cc3d347d1d5cdb4f698,w6]⟩,⟨[r2Z,r29,r0f,r4Y,rX,rB7,rm,rl,rr,r2,rgz,rp,r4,rh,r3X,r1i,r1g,r0,rj],[1,w0l,w1B,-0x2b8edea42557a5ca1270b435d,0x13f21358b38d8e2fd5499aaa8,0x30e69dd4f9319ba44f60e8450,-0x1f0cbd993ff35f7cb3e68e6a8,wl,0x3e37e1c4cf34491e8ac526a80,0x318483b6b9cd4aef848bc38c0,wai,w2b,w5,w1,w0,w2,w3,w6,0x232dfad049a81a6b49c5d1400]⟩,⟨[r2Z,rgz,r0f,r4Y,r2,rm,rB8,rl,rr,rj,rB9,r4,r9,rh,r3X,r1i,r1g,r0,rE],[1,0x12d862d45d1c5f3bdcc6ec6d8,w1B,0x273dc59f2fdc038277f61ce63,0x1345bd35f5f35f4facf127518,0x1f0cbd993ff35f7cb3e68e6a8,w8,wl,w2W,0x8bd185e2d049800828a0b5c8,w0t,wI,wo,w1,w0,w2,w3,w6,0xa5994886aa67529914cda238]⟩,⟨[r2Z,r0K,r7,r4Y,re,rf,rE,rl,r0f,rm,r4,r9,rh,r3X,r1i,r1g,r0L,r0,r87],[1,w8,w4J,w4L,w4N,0x3b6445fd4f18f0a2e69991d80,w4M,wl,w1B,w4K,wI,wo,w1,w0,w2,w3,w0C,w6,w6S]⟩,⟨[r2Z,r0K,r0f,rm,r4Y,rE,r7,rl,rf,r0L,rj,r4,r9,rh,r3X,r1i,r1g,r0,r87],[1,w8,w1B,w4K,w4L,w4M,w4J,wl,w5u,w0C,w4N,wI,wo,w1,w0,w2,w3,w6,w6S]⟩,⟨[r2Z,r1C,r0f,rb,rf,rm,rr,rl,r4Y,r6c,rE,rH,rp,rh,r3X,r1i,r1g,r0I,r87],[3,0x14dfdff1de0c51c614d9522c,-0x225164dc774ca28a299d4b51,w9Y,0x1bb4261965509ba8de8959080,0xd992b42b7344923e64d786680,0x5a10bbd53b7aa51d2a265cf00,w9X,0xc72a748a5ae68b320358e3cd9,0x11be74a566b967a3396416d4,0x48e6b25de6d3f936319ad8b80,w0C,w0C,w5p,w5q,w2y,w5r,0x24038fcba3e42f29f5277e18,0x26453efdd0d0db4eb67b92f22]⟩,⟨[r2Z,rm,r0w,r0f,r2,r28,rgx,ra,rd,r9,r5,r4,rj,rh,r3X,r1i,r1g,r0,r4Y],[1,w1d,w4F,w1B,w0W,w1d,w1P,w15,w14,wo,w8,wI,w0a,w1,w0,w2,w3,w6,w6T]⟩,⟨[r2Z,rd,rj,r5,r0f,rm,r28,r9,ra,r4Y,r2,r0w,r4,rh,rF,r1i,r1g,r0,rgy],[1,w14,w0a,w8,w1B,w1d,w1d,wo,w15,w6T,w0W,w4F,wI,w1,w0,w2,w3,w6,w1P]⟩,⟨[r2Z,r87,r0q,re,r0f,rm,rl,rj,r4Y,rH,ri,r4,rh,r3X,r1i,r1g,r28,r0,r0w],[1,wag,w8,0x62a1f4dfffbe9312da75b140,w1B,0x6c2831adfbfe2de4f8c6da80,wl,0x1248b5ce1b91994d378af3500,wah,wfV,w0t,w5,w1,w0,w2,w3,0x5f48c0263a66f0173407b780,w6,-0x5c564aa304c9c3a7e54f0fec0]⟩,⟨[r2Z,r7,r1Y,r1E,rjI,rX,rm,ra,rj,rd,r5,rp,rb,rh,r3X,r1i,r1g,r0,r5C],[3,0x19fde0d88ffb1a7b388208a80,w4,wg5,wg6,0x16597f899d6364d05208d6680,wg7,0x38b627c968660b6a9e9193b40,0x2d6df1eb26372b1512de4e500,0x234a8f897bdd1c14195464900,wg8,w0t,w6U,w5p,w5q,w2y,w5r,w6U,wg9]⟩,⟨[r2Z,r5,r5C,rE,rU,rr,rm,r1E,ra,rj,r08,rp,ry,rh,rF,r1i,r1g,r0,r9H],[1,w8,wga,wgb,0x154aac362901a923ecef68a80,0x1719467808b9bbe0b51308f00,wgc,wgd,wge,wgf,w4,0x6b0532ac70f70766df4f8280,w5,w1,w0,w2,w3,w6,wgg]⟩,⟨[r2Z,rN,r5C,rE,rr,rX,rm,r1E,ra,rb,r08,rp,r5,rh,rF,r1i,r1g,rj,r9H],[1,w5,wga,wgb,0x1d69235364b6b935bdb4ffd80,0x64fdcdb5bfcfd5508a1f6e80,wgc,wgd,wge,w6,w4,w4E,w8,w1,w0,w2,w3,wgf,wgg]⟩,⟨[r2Z,r1Y,r2,r3w,rm,rd,r5,r7,r5C,ra,rb,r0d,rh,rF,r1i,r1g,rj,r0,r9H],[3,w4,wg5,0x376e18a49de10b2f2e12e3080,wg7,0x2f20a4521ca7187d41fac6c00,wg8,0x4bf5c8630477085851e5e380,wg9,0x2ce01300c79c0f0175eb31840,w6U,0x3fbb8cf71f1afde11a2aff500,w5p,w5q,w2y,w5r,0x394406b3c701277e3b84b0800,w6U,wg6]⟩,⟨[r2Z,r9,r5C,r2,r5,rm,rH,rl,rj,r08,r0w,r4,rh,rF,r1i,r1g,r28,r0,r9H],[1,wo,wfS,0x1823e6a197c2cda33c2ff1fc0,w8,wgh,0x1a2e942d9e23f12924a7c3c00,wl,w0a,w4,-0x2b793f206273742a11b025680,wI,w1,w0,w2,w3,wgh,w6,wfT]⟩,⟨[r2Z,rjJ,r5C,ri,rE,rj,rm,r0q,rl,rp,r08,rH,rb,rh,r3X,r1i,r1g,re,r0],[1,wag,wah,wg2,wfX,wfW,wfY,w8,wl,wfZ,w4,wg0,w5,w1,w0,w2,w3,wg1,w5]⟩,⟨[r2Z,rp,rm,r1E,r2,rbi,rE,ra,rj,rd,r5,ry,rr,rh,r3X,r1i,r1g,r0,rer],[1,w6P,0x6207dcb1b185e9121f6dc3c,0x18c23a1726643f213f41ff36,0x58a90a4b0b1d1cc3810bc214,w4,0x53d20e8fd9b7b90f65654b26,0xa38249b2f461b1168fd0f162,0xc4d685c27a94da7098c70da4,0x7e00dc8bc27ebabda6f56436,w8,w5,0x9c714b08728e92b0a71a05d0,w1,w0,w2,w3,w6,waj]⟩,⟨[r2Z,rp,rm,r1E,rN,rH,rbi,rE,ra,rj,rr,r5,rb,rg,rh,r3X,r1i,r1g,rer],[1,0x393ac500d1ca34c40217ffa8,-0x448f26b653aadd6329dc6808,wgi,w5,0x4aafa4816ec33bf44bd34444,w4,wgj,wgk,0x6c2d7b776f77bdad17bb4b90,0x150b67cf3161fb9744abfb18,w8,w6,0x999a201e61e9080906b7c2f8,w1,w0,w2,w3,waj]⟩]
theorem Qa:WidePrice73.allOkay73 18 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r2Z,r1E,rm,rj,r2,rH,rbi,ra,r0w,r9,r5,r4,rh,r3X,r1i,r1g,rp,r0,rer],[1,wgi,-0xa1839f549857138da8d3ba10,0x9aa7b7c691cdd8c25736f494,wgj,0xa7a41d1fb36f721ecaca964c,w4,wgk,-0x1304c3e5abef8c1fd77b5a404,0x99d35588766f29277732d18a,w8,0x13abc60a96a51adb39288070a,w1,w0,w2,w3,0xac088b1af7419aec29c56a4,w6,waj]⟩]
theorem Q0f:WidePrice73.allOkay73 18 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r2Z,rq,r2,rd,rX,r10,r1,ra,rj,r7,r5,rp,rb,rh,rlL,rgA,r2K,rlM,r0,r0H],[1,w6V,w0W,w14,w3T,w6W,w4,w15,w0a,w4D,w8,w2b,w5,w1,wgl,w2,w3,w0,w5,w1m]⟩,⟨[r2Z,rq,r2,rd,rX,r1,ra,rj,r7,r5,rp,rb,rh,rgB,rlN,r0H,r6f,r10,r0,reo],[1,w6V,w0W,w14,w3T,w4,w15,w0a,w4D,w8,w2b,w5,w1,w2,w6W,w1m,w3,w6W,w5,w0]⟩,⟨[r2Z,rq,r2,rd,rX,roe,r1,ra,rj,r7,r5,rp,rb,rh,r0H,r10,r6f,rlM,r0,r7n],[1,w6V,w0W,w14,w3T,wgl,w4,w15,w0a,w4D,w8,w2b,w5,w1,w1m,w6W,w3,w0,w5,w2]⟩,⟨[r2Z,rq,r2,rd,r0Z,r10,r0Q,ra,rj,rg,r5,rp,rb,rh,rx,r08,roc,rlM,r0,r7n],[1,wgm,0xe937ce5be6422f7523ad8ad0,wgn,wgo,w0,0x2d9781102e55a0dc00141293,wgp,0x3be5e635b93e67728f7a9518,wgq,w8,w5t,w5,w1,0xf584e833c1726b2eadf3c2e8,w4,w3,w0,w5,w2]⟩]
theorem QU:WidePrice73.allOkay73 19 C16=true:=by decide +kernel
abbrev C17:_L:=[⟨[r2Z,r08,rq,rx,r7,r10,rd,ra,rg,rj,rb,rh,rof,rlM,r2,rlO,r5,rp,r5Y,r0,r4M],[1,w4,wgr,wgs,wgt,0x2a836bf64f9033cb13876fee,wgu,wgv,wgw,wgx,w5,w1,w3,w0,wgy,w2,w8,wgz,w5v,w5,wgA]⟩,⟨[r2Z,rd,rq,re,rT,rj,ra,r08,r5,r3M,rb,rh,rBa,r0Z,rlP,rjO,r5Y,ri,r1I,r0,r4M],[1,w1A,w4C,0x2059839c88d4939551035136,w0,0x62cafd1b0f384874ee83cdb6,w1z,w4,w8,0xce9fd14e6b788a2c4eea8a4a,w5,w1,w3,0x659bba7ec0c0fca8b2e4e6ca,w2,w0,w2y,0x854873d78fc2152ee7501cb6,w5v,w5,0x484b8043d8e6d0e04b7890e5]⟩]
theorem Q09:WidePrice73.allOkay73 20 C17=true:=by decide +kernel
abbrev C18:_L:=[⟨[r2Z,rq,r2,rd,rX,r10,r7,ra,rj,r08,r5,rp,rb,rh,rof,rlQ,rF,rlM,rb7,r6b,r0,r4M],[1,w6V,w0W,w14,w3T,wgB,w4D,w15,w0a,w4,w8,w2b,w5,w1,w3,w2,0x1255316ee34a0a0bd58bed56,wgB,w2y,w5v,w5,0x126973df6406ee4574058410d]⟩,⟨[r2Z,r08,rq,rT,r2g,r1D,rd,ra,r7,rj,rjO,rb,rh,rgC,r2,rlR,r5,rBb,r0g,r5r,r0,r4M],[7,wak,wal,wam,wan,wao,wap,waq,war,was,wat,w4O,wau,wav,waw,wao,wax,way,waz,0x15c154c4c76494428517a5f78,w4O,waA]⟩,⟨[r2Z,r08,rq,rx,rT,r7,r1D,rd,ra,rg,rj,rb,rh,rw7,rlR,r2,rlQ,r5,r0g,r5r,r0,r4M],[1,w4,wgr,wgs,w5v,wgt,w0,wgu,wgv,wgw,wgx,w5,w1,w3,w0,wgy,w2,w8,wgz,w2y,w5,wgA]⟩,⟨[r2Z,r08,rq,r2,rT,r0Z,r1D,rd,ra,rg,rj,rb,rh,rw7,rx,rlQ,r5,r7e,r0g,rlR,r0,r4M],[1,w4,wgm,0x6f81bbbc83fcfa10a87a9b3c,w5v,wgo,w0,wgn,wgp,wgq,0xb59bf8d51b839cd70aad84ac,w5,w1,w3,0x7bced5945f2d35ca32c0d354,w2,w8,w2y,w5t,w0,w5,0xc5d4a42e9634c9ecf651cc95]⟩,⟨[r2Z,r08,rq,rT,r2g,r1D,rd,ra,r7,rj,rjO,rb,rh,r2,rlR,rlQ,rof,r5r,r0g,r5,r0,r4M],[7,wak,wal,wam,wan,0x180715cd260ad538824ff4290,wap,waq,war,was,wam,w4O,wau,waw,0x245c1085ea640f5fd384e318,wav,way,wgC,waz,wax,w4O,waA]⟩,⟨[r2Z,r08,rq,rT,r2g,r1D,rd,ra,r7,rj,rjO,rb,rh,rlQ,r2,rlR,r5,rof,r0g,r7e,r0,r4M],[7,wak,wal,wat,wan,0x1ce5951b3c2564a3f82b7299e,wap,waq,war,was,wat,w4O,wau,wav,waw,wao,wax,way,waz,wgC,w4O,waA]⟩]
theorem QI:WidePrice73.allOkay73 21 C18=true:=by decide +kernel
abbrev C19:_L:=[⟨[r1o,r24],[1,1]⟩,⟨[r24,r1o],[1,1]⟩]
theorem Qm:WidePrice73.allOkay73 1 C19=true:=by decide +kernel
abbrev C20:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[r9V,rcx],[1,1]⟩,⟨[rdl,r6z],[1,-1]⟩,⟨[rdm,r6z],[1,-1]⟩,⟨[r6z,r9p],[1,-1]⟩,⟨[r6z,raT],[1,-1]⟩,⟨[r6z,raU],[1,-1]⟩,⟨[r6z,rdn],[1,-1]⟩,⟨[r6z,r7x],[1,1]⟩,⟨[rdl,r9p],[1,-1]⟩,⟨[rdm,r9p],[1,-1]⟩,⟨[r9p,raT],[1,-1]⟩,⟨[r9p,raU],[1,-1]⟩,⟨[r9p,rdn],[1,-1]⟩,⟨[r9p,r7x],[1,1]⟩,⟨[rdl,raT],[1,-1]⟩,⟨[rdm,raT],[1,-1]⟩,⟨[raT,raU],[1,-1]⟩,⟨[raT,rdn],[1,-1]⟩,⟨[raT,r7x],[1,1]⟩,⟨[rdl,raU],[1,-1]⟩,⟨[rdm,raU],[1,-1]⟩,⟨[raU,rdn],[1,-1]⟩,⟨[raU,r7x],[1,1]⟩,⟨[rdl,r7x],[1,1]⟩,⟨[rdm,r7x],[1,1]⟩,⟨[rdn,r7x],[1,1]⟩,⟨[rdl,rbW],[1,1]⟩,⟨[rdm,rbW],[1,1]⟩,⟨[r6z,rbW],[1,1]⟩,⟨[r9p,rbW],[1,1]⟩]
theorem Ql:WidePrice73.allOkay73 3 C20=true:=by decide +kernel
abbrev C22:_L:=[⟨[rc0,rBc,r5q,rw8,rdM,rBd],[2,6,-6,1,12,10]⟩,⟨[rc0,r4D,r5q,rdM,rnq,rw8],[2,-1,-1,2,5,1]⟩,⟨[rgh,rvT,rrh,r7,rjF,rvU],[8,-4,4,4,8,1]⟩]
theorem Q03:WidePrice73.allOkay73 5 C22=true:=by decide +kernel
abbrev C23:_L:=[⟨[r44,r0w,rw9,rBe,r9q,r0d,rBf],[-6,-6,2,10,12,10,1]⟩,⟨[rwa,r0w,rjE,rBg,r4w,rdf,rBh],[10,-6,-6,2,10,12,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q05:WidePrice73.allOkay73 6 C23=true:=by decide +kernel
abbrev C24:_L:=[⟨[r24,ra,rwb,rwc,rpm,r48,r6a,rwd],[17,2,2,1,-62,62,22,-4]⟩,⟨[r1o,ra,rlI,r3B,rdK,rlJ,ra4,rlK],[22,2,2,-62,17,1,62,-4]⟩,⟨[r2,rju,r3B,rdK,rr,rjv,ra4,rjw],[2,2,-62,17,22,1,62,-4]⟩]
theorem QM:WidePrice73.allOkay73 7 C24=true:=by decide +kernel
abbrev C25:_L:=[⟨[rro,r1r,rrp,rrq,r3,r2O,rrr,rrs,rrt],[1,1,1,4,2,51,43,2,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL],[14,5,6,1,2,2,1,-1,2]⟩,⟨[r2m,r9g,r2,r3,r7,rfn,rvZ,r27,rrj],[2,-6,14,6,2,12,10,6,1]⟩,⟨[r44,r8,r9M,rBi,r9q,ra7,rg,rBj,rw0],[-1,2,1,2,2,6,14,5,1]⟩]
theorem QN:WidePrice73.allOkay73 8 C25=true:=by decide +kernel
abbrev C26:_L:=[⟨[rw1,r8f,r48,r3,r8,rw2,r2O,r4w,rw3,rw4],[10,-6,6,14,6,2,2,10,12,1]⟩,⟨[r2,r4D,rBk,r1r,reD,reC,rBl,rdM,r2O,rBm],[14,-6,6,6,6,2,16,12,2,1]⟩,⟨[r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[rwa,rld,r7,rc6,rBn,r8,r4w,rwe,rnw,rBo],[10,2,14,6,-6,2,10,12,6,1]⟩,⟨[rlC,r7,rjE,r4w,rg,rdf,rlD,rdY,r3,rlE],[10,6,-6,10,2,12,2,6,14,1]⟩]
theorem QP:WidePrice73.allOkay73 9 C26=true:=by decide +kernel
abbrev C27:_L:=[⟨[r2e,r0F,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r1b,r0],[1,w6X,w0f,wM,wi,w5w,w01,w7,5860882664776704,wb,we,wc,wd,wm]⟩,⟨[r2e,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w6X,0xa69388aa6f200,w0f,5866652412251648,wi,w5w,w01,wm,0x394fd569f55c00,wb,we,wc,wd,w05]⟩,⟨[r2e,r0F,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r0N,r0],[1,w6X,w0f,wM,wi,w5w,w01,w7,5860882664776704,wb,we,wc,wd,wm]⟩,⟨[r2e,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r0N],[1,w6X,0xa69388aa6f200,w0f,5866652412251648,wi,w5w,w01,wm,0x394fd569f55c00,w05,wb,we,wc,wd]⟩,⟨[r2e,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,rS,r1T,ri,rB,r0,r6X],[3,waB,w06,w4P,wu,waC,waD,w0g,w9,wq,wr,wp,waE,ws,w0T,waF]⟩,⟨[r2e,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,r06,r1T,ri,r0N,r0,r6X],[3,waB,w06,w4P,wu,waC,waD,w0g,w9,wq,wr,wp,waE,ws,w0T,waF]⟩,⟨[r2e,r0b,rk,r0n,r1,r2,r5,ri,rb,rs,r06,r1T,r0J,rBp,r0,r9r],[3,waD,w4P,w06,wu,waC,w0g,waE,w9,wq,wr,wp,waB,ws,w0T,waF]⟩]
theorem QG:WidePrice73.allOkay73 16 C27=true:=by decide +kernel
abbrev C28:_L:=[⟨[r2e,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,r06,rQ,r21,rB,r0,rt],[1,0xbfe88d5d4706440,w5x,0x1cfae4c12c3e000,0xad58d8eaa99a040,wi,w5x,0x2128b0b15fdb000,w01,wM,w7,wb,we,wc,w5y,wd,wm,-0xdb82be543832e8]⟩,⟨[r2e,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[1,wT,0x244be66d709060,368468821851648,7872341305421216,wi,0x28bdb7eef5c220,0x6e3d0a4877020,w7,0x2956e3db2ca0c0,wb,we,wc,w0p,wd,wm,w02]⟩,⟨[r2e,r1x,r6,re,r1,ru,r3,r4,r9,rs,r06,rQ,rn,rB,r0,rt],[1,wT,0x3577d2f401fde0,w0p,wi,8168686599934496,7226227453185504,wM,w7,wb,we,wc,w0e,wd,wm,w02]⟩,⟨[r2e,rn,re,r7,r1,rc,r6,r1a,r4,rs,r06,rQ,r3,rB,r0,rt],[1,w0e,w0p,w2A,wi,w7,w1n,wT,w7,wb,we,wc,w05,wd,wm,w02]⟩,⟨[r2e,r3u,re,r7,rc,r6,r1,r3,r0S,r4,r9,rs,r06,rQ,rB,r0,rt],[1,wT,w0p,9739552891388992,w23,w6Y,wi,waG,w4Q,waH,w4Q,wb,we,wc,wd,wm,w02]⟩,⟨[r2e,r1k,r6,rc,rn,r1,r3,r7,r4,rs,r06,rQ,re,rB,r0,rt],[3,w1Q,w6Z,w9,w7,wu,w1C,0x7f3ee5daddacc0,w9,wq,wr,wp,w16,ws,wN,w17]⟩,⟨[r2e,r1y,r6,rc,rn,r1,r3,r7,r4,rs,r06,rQ,re,rB,r0,rt],[3,w2Z,w70,w9,w0e,wu,w06,0x9e7fceda922cc0,w9,wq,wr,wp,w16,ws,wN,w17]⟩,⟨[r2e,r00,r8,r4,r1,rc,r6,rg,r21,r7,rs,r06,rQ,rK,rB,r0,rt],[43,w30,0x685278cbd8e4dc0,w2c,w31,0x654b52bc826f340,0x42ce8bdad7f2d00,0x76983349cfc6680,4918423518027712,0x20c6ca669f5ac80,w32,w33,w34,0x3de74127fd78040,w35,w36,-0x22f83f21eca5878]⟩,⟨[r2e,r1x,ru,rn,r9,r1,re,r4,r6,rs,r06,rQ,r3,rB,r0,rt],[1,wT,8168686599934496,w0e,w7,wi,w0p,wM,0x3577d2f401fde0,wb,we,wc,7226227453185504,wd,wm,w02]⟩,⟨[r2e,rn,r1a,re,r3,r1,r7,r6,r4,r9,rs,r06,rQ,r8,rB,r0,rt],[1,w0e,wT,w0p,w0e,wi,0xb29639e956440,w1n,wM,w7,wb,we,wc,w7,wd,wm,w02]⟩,⟨[r2e,r3u,r3,r00,r8,r1,r7,r6,r4,r9,rs,r06,rQ,re,rB,r0,rt],[1,w1Q,0x5dc2baff1d800,w1Q,w05,wi,942459146748992,w1n,wM,w7,wb,we,wc,0xdc7a1490ee040,wd,wm,w02]⟩,⟨[r2e,r1k,r3,r6,r8,r1,r7,rn,r4,r9,rs,r06,rQ,re,rB,r0,rt],[3,w1Q,wM,w6Z,w9,wu,9425197748726976,w7,w06,w9,wq,wr,wp,w16,ws,wN,w17]⟩,⟨[r2e,r1y,r3,rn,r8,r1,r7,r6,r4,r9,rs,r06,rQ,re,rB,r0,rt],[3,w2Z,w9,w0e,w9,wu,0x40bd13db74acc0,w70,w06,w9,wq,wr,wp,w16,ws,wN,w17]⟩,⟨[r2e,r00,r2N,rk,r21,r1,re,r0S,r4,r9,rs,r06,rQ,r6,rB,r0,rt],[79,0x3db9cc2c37b000,0x15182a94e67c7540,0xe181b29c7a9d840,78231384555011008,0x1b6b4dc68b4ff56,0xc404a4d2c2dd3c0,0x77929d7ab530880,0x9a507e6e8b38000,0x4d283f37459c000,0x45b5143705dfe0,0x2d40fba308d950,0x90f750842a979e,0x43f73c3bb66ac00,0xbe09e70867f01,0xc0e49e0a2e06000,-0x5ef9bc48f61c918]⟩,⟨[r2e,r2y,re,rk,r7,r1,r6,r0S,r4,r9,rs,r06,rQ,r8,rB,r0,rt],[1,wT,waI,w23,waJ,wi,w6Y,w4Q,wM,w7,wb,we,wc,w23,wd,wm,w02]⟩,⟨[r2e,r02,r6,rx,rK,r1,rc,rr,r21,r4,rs,r06,rQ,r8,rB,r0,rt],[43,w30,w71,0x75e5ce845a53340,w72,w31,w2c,0xceecefc20bdba00,w73,w2c,w32,w33,w34,w74,w35,w36,w75]⟩,⟨[r2e,r1x,r3,r7,rn,r1,r4,r6,r9,rs,r06,rQ,re,rB,r0,rt],[1,wT,w1R,w37,w0e,wi,wM,w38,w7,wb,we,wc,w0p,wd,wm,w02]⟩,⟨[r2e,r02,rK,r21,r6,r7,r1,rc,r4,rg,rs,r06,rQ,r8,rB,r0,rt],[43,w30,w72,w73,w71,waK,w31,waL,w2c,waM,w32,w33,w34,w74,w35,w36,w75]⟩,⟨[r2e,r6,re,rn,r3,r1,rc,r1a,r4,r7,rs,r06,rQ,rB,r0,rt],[1,w1n,w0p,w0e,w05,wi,w7,wT,w7,w2A,wb,we,wc,wd,wm,w02]⟩,⟨[r2e,r02,r1p,r3,ru,r1,r6,re,r8,r4,r9,rs,r06,rQ,rB,r0,rt],[11,w3U,0x6402e998a8000,0x66b123563df8a0,0x702d1e87baf760,0x3d15f152a14dae,0x201ebe71cc938a0,0xd615c0230ca2c0,w76,96768031191040000,w76,0x9b4c2012e2f60,0x64d195107b690,5681614432465686,465508281676933,0x1adbc83bbf1e000,-0x8631193f443bf8]⟩,⟨[r2e,r02,r6,r7,r8,r1,rc,r21,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[43,w30,w71,waK,w74,w31,waL,w73,w2c,waM,w32,w33,w34,w72,w35,w36,w75]⟩,⟨[r2e,r1k,ru,r3,re,r1,r6,rn,r8,r4,r9,rs,r06,rQ,rB,r0,rt],[3,w1Q,w77,w39,w16,wu,w3a,w7,w9,w06,w9,wq,wr,wp,ws,wN,w17]⟩,⟨[r2e,r02,r6,r4,rg,r1,r7,r21,rc,r8,rs,r06,rQ,rK,rB,r0,rt],[43,w30,w71,w2c,waM,w31,waK,w73,waL,w74,w32,w33,w34,w72,w35,w36,w75]⟩,⟨[r2e,r1y,ru,re,r1,r6,rn,r8,r4,r9,rs,r06,rQ,r3,rB,r0,rt],[3,w2Z,w78,w16,wu,w3a,w0e,w9,w06,w9,wq,wr,wp,w39,ws,wN,w17]⟩,⟨[r2e,r09,r6,rK,rr,r1,r4,rx,r21,rc,rs,r06,rQ,r8,rB,r0,rt],[43,w30,waN,waO,0x925f2c529e23a00,w31,w2c,0x5898f414a11b340,waP,w2c,w32,w33,w34,waQ,w35,w36,waR]⟩,⟨[r2e,r1x,r9,rn,r1,r4,r6,r7,r3,rs,r06,rQ,re,rB,r0,rt],[1,wT,w7,w0e,wi,wM,w38,w37,w1R,wb,we,wc,w0p,wd,wm,w02]⟩,⟨[r2e,r09,r6,r8,rx,r1,rc,r21,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[43,w30,waN,waQ,0xf695deb5209640,w31,0x732ecf40e99dd00,waP,w2c,0x925f2c529e23a00,w32,w33,w34,waO,w35,w36,waR]⟩,⟨[r2e,r1a,rn,r3,r1,rc,re,r4,r7,rs,r06,rQ,r6,rB,r0,rt],[1,wT,w0e,w05,wi,w7,w0p,w7,w2A,wb,we,wc,w1n,wd,wm,w02]⟩,⟨[r2e,r09,r1p,r3,r1,r6,re,r8,r4,r9,rs,r06,rQ,ru,rB,r0,rt],[1,65978203084800,0x8c0413d5b800,0x74fae4d62f5e0,wi,0x2da798b414dde0,w0p,w7,wM,w7,wb,we,wc,0xd64ec0f37d220,wd,wm,w02]⟩,⟨[r2e,r09,r6,r7,r8,r1,rc,r21,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[43,w30,waN,0x1ed2bbd6a412c80,waQ,w31,0x82982d2c3ba7340,waP,w2c,0xb131e8294236680,w32,w33,w34,waO,w35,w36,waR]⟩,⟨[r2e,rn,r1k,r3,r1,r6,re,r8,r4,r9,rs,r06,rQ,ru,rB,r0,rt],[3,w7,w1Q,w39,wu,w3a,w16,w9,w06,w9,wq,wr,wp,w77,ws,wN,w17]⟩,⟨[r2e,rn,r1y,r3,r1,r6,re,r8,r4,r9,rs,r06,rQ,ru,rB,r0,rt],[3,w0e,w2Z,w39,wu,w3a,w16,w9,w06,w9,wq,wr,wp,w78,ws,wN,w17]⟩]
theorem Q0:WidePrice73.allOkay73 17 C28=true:=by decide +kernel
abbrev C29:_L:=[⟨[r2e,r09,rk,r6,r21,r1,rr,r2N,r0S,r4,r9,rs,r06,rQ,rB,r0,rt],[1,wT,0x30e4780d7aaed1,0xba754c97323f0,678214197669183,wi,0x28b3eb50c4c54f,0x49e65781853dc5,0xaceca672f6582,wM,w7,wb,we,wc,wd,wm,-4790213066666342]⟩,⟨[r2e,r0t,rn,rk,rc,re,r1,r1H,r4,rs,r06,rQ,r2,rB,r0,rt],[3,w01,waS,waT,w9,waU,wu,w4P,w9,wq,wr,wp,waV,ws,wN,waW]⟩,⟨[r2e,r7K,rg,re,r1,rc,rn,r1a,r4,r6,rs,r06,rQ,r3,rB,r0,rt],[5,994902193962416,0x8d6254ba4ba380,0x25461f4fc62f80,w3b,0x94d370dc6911c0,0x6dc24d9cc771c0,0x5f41681b1250,w1C,0x72cb1fd6922c80,w3c,w3d,w3e,0x2e823f61bf0e40,w3f,w3g,w3V]⟩,⟨[r2e,r1k,re,r1,r3,r6,r7,rc,r4,rs,r06,rQ,rn,rB,r0,rt],[3,w1Q,w16,wu,w1C,w6Z,0x7f3ee5daddacc0,w9,w9,wq,wr,wp,w7,ws,wN,w17]⟩,⟨[r2e,r1y,re,rc,rn,r1,r3,r6,r4,rs,r06,rQ,r7,rB,r0,rt],[3,w2Z,w16,w9,w0e,wu,w06,w70,w9,wq,wr,wp,0x9e7fceda922cc0,ws,wN,w17]⟩,⟨[r2e,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rs,r06,rQ,rK,rB,r0,rt],[5,waX,0x89cc4cda94c280,0x884b0527263018,77306339164917120,w3b,w1C,waY,w1C,0x615d8269cadfa0,w3c,w3d,w3e,waZ,w3f,w3g,w3V]⟩,⟨[r2e,r00,r1K,r3,r8,r1,rc,r6,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[5,waX,waY,6216050422294840,0xa4a3746b2b2aa0,w3b,w79,w7a,w1C,w7b,w3c,w3d,w3e,waZ,w3f,w3g,w3V]⟩,⟨[r2e,r00,r1p,r3,r8,r1,rc,r6,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[5,792235248203268,307401469876732,4679043072911180,0x8ecbdac6dc22f0,w3b,w79,w7a,w1C,w7b,w3c,w3d,w3e,0x33ac9cd1f7c8f0,w3f,w3g,w3V]⟩,⟨[r2e,r1w,r8,r3,r6,r1,rc,r00,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[65,0x45e51eda967f0,0x7d93f4f9756fc00,90030699586134880,0x92b40913d408100,0x168f6065ca1e24a,0x52a14936009dd00,wb0,0x3f7bd94766a4000,0x264adfdd33f3a00,0x395aa8efb3d220,0x253bf2b044d9b0,0x7746a038e57982,0x3900790b8fa88c0,0x9c5c6698bd36f,0x9eb59f32809a000,-0x318f395300790e8]⟩,⟨[r2e,r1t,r3,r00,r8,r1,rc,r6,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[5,43914495696676,5776905465328080,572662769719888,0x9e65dace824d00,w3b,w79,w7a,w1C,w7b,w3c,w3d,w3e,0x43469cd99df300,w3f,w3g,w3V]⟩,⟨[r2e,r1x,r7,r3,r1,r6,rn,r4,r9,rs,r06,rQ,re,rB,r0,rt],[1,wT,w37,w1R,wi,w38,w0e,wM,w7,wb,we,wc,w0p,wd,wm,w02]⟩,⟨[r2e,rn,r1a,r6,r3,r1,r7,re,r4,r9,rs,r06,rQ,r8,rB,r0,rt],[1,w0e,wT,w1n,w0e,wi,0xb29639e956440,w0p,wM,w7,wb,we,wc,w7,wd,wm,w02]⟩,⟨[r2e,r3u,r6,r3,r00,r1,r7,re,rc,r4,rs,r06,rQ,r8,rB,r0,rt],[1,w1Q,w1n,6048001949440000,w1Q,wi,9739552891388992,0xdc7a1490ee040,w7,w7,wb,we,wc,w0e,wd,wm,w02]⟩,⟨[r2e,r1k,r6,r3,re,r1,r7,rn,r4,r9,rs,r06,rQ,r8,rB,r0,rt],[3,w1Q,w6Z,wM,w16,wu,9425197748726976,w7,w06,w9,wq,wr,wp,w9,ws,wN,w17]⟩,⟨[r2e,r1y,r3,rn,r6,r1,r7,re,r4,r9,rs,r06,rQ,r8,rB,r0,rt],[3,w2Z,w9,w0e,w70,wu,0x40bd13db74acc0,w16,w06,w9,wq,wr,wp,w9,ws,wN,w17]⟩,⟨[r2e,r00,r0j,rk,r6,r1,r2,r9,ri,r4,rs,r06,rQ,r0r,rB,r0,rt],[1,wT,w1C,w7c,w4R,wi,0x3c7288163dcfc0,0xa4efbabe8a00,wb1,4579896409508352,wb,we,wc,w05,wd,wm,w02]⟩,⟨[r2e,r00,r2N,rk,r6,r1,r2,rj,rg,r4,rs,r06,rQ,rc,rB,r0,rt],[1,wT,w05,wb2,w4R,wi,7854634597891008,wb3,wM,w7,wb,we,wc,wM,wd,wm,w02]⟩,⟨[r2e,r02,rc,r9,r3,r1,r1v,r8,r4,r6,rs,r06,rQ,rK,rB,r0,rt],[5,0xdc7a1490ee04,0x39d36e161ebb8,0x4a850f9de15448,0x86fa7e5d63e324,w3b,857219828916732,0xd4515c787616c8,0x98a7561d249448,87003014731447840,w3c,w3d,w3e,0x635a84df42b518,w3f,w3g,w3V]⟩,⟨[r2e,r1x,rn,rk,r3,r1,r7,r6,r4,r9,rs,r06,rQ,rB,r0,rt],[1,wT,w0e,w0p,wb4,wi,w37,w38,wM,w7,wb,we,wc,wd,wm,w02]⟩,⟨[r2e,rK,r1K,r8,r7B,r6,r1,rc,r4,rg,rs,r06,rQ,r3,rB,r0,rt],[5,waZ,waY,0xa4a3746b2b2aa0,waX,w7a,w3b,w79,w1C,w7b,w3c,w3d,w3e,0x41254f09a22600,w3f,w3g,w3V]⟩,⟨[r2e,re,r1a,rn,r6,r1,rc,r4,r7,rs,r06,rQ,r3,rB,r0,rt],[1,w0p,wT,w0e,w1n,wi,w7,w7,w2A,wb,we,wc,w05,wd,wm,w02]⟩,⟨[r2e,r02,r1w,r3,r8,r1,rc,r6,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[125,wb0,0xc2e8c2d9687f0,0x4e9deb32dd66b60,0x1092091e2e94c300,0x2b627e4d98615a2,0xa3a14faf6133400,0x115653ade9a33200,0x7a158e26d914000,0x53178311103e800,0x6e4be26a8131a0,0x479aab52fa8ef0,0xe5606f3256d5fa,0x995629b5b8b5b80,5289866837237875,0x13135e3611eb2000,-0x5f4e81ee635ef48]⟩,⟨[r2e,r02,r1t,r4,rg,r1,r3,r6,rc,r8,rs,r06,rQ,rK,rB,r0,rt],[65,0xe3dd616c1b830,857219828916732,0x3f7bd94766a4000,0x1b5f130b0c6fc80,0x168f6065ca1e24a,0x264ac950c3240b0,0x9829ef7ce7c9fc0,0x4d2b62ccecdbe40,0x8ff502970723e80,0x395aa8efb3d220,0x253bf2b044d9b0,0x7746a038e57982,0x4ed2460e46ade60,0x9c5c6698bd36f,0x9eb59f32809a000,-0x318f395300790e8]⟩,⟨[r2e,r02,r0t,rk,re,r1,r2,r0j,ri,r4,rs,r06,rQ,r0r,rB,r0,rt],[3,564601842416640,63453458954240,0xbd6e2c6ffd6c00,0x37843f64564800,wu,98671368431317824,0x1690e6dde383000,w06,w9,wq,wr,wp,0x9d16882f54b800,ws,wN,-9984086719212728]⟩,⟨[r2e,r09,rc,r9,r3,r1,r1v,r8,r4,r6,rs,r06,rQ,rK,rB,r0,rt],[15,969667556653072,0x24adf30d21a7a0,0xc5b8e070a81860,0x1659140ad088690,0x534c779f390cd6,wb5,0x2a803ed6db0c120,0x1b01fb3ee71d860,0x37cd7448bb909c0,0xd3c4e5eb357e0,0x897ae28ad6d50,7747656044271390,91169154941584320,634784020468545,0x24a0110ba786000,-0xb6fd226d8b9798]⟩,⟨[r2e,r09,r1K,r8,r3,r1,rc,r6,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[15,969667556653072,wb5,0x2554396e57111c0,0x6d503d14497870,0x534c779f390cd6,80201636498159040,0x231d5ea6aba4c40,0xea66d37dc9c000,0x651046502deb80,0xd3c4e5eb357e0,0x897ae28ad6d50,7747656044271390,91169154941584320,634784020468545,0x24a0110ba786000,-0xb6fd226d8b9798]⟩,⟨[r2e,r1a,rn,r3,r1,rc,r6,r4,r7,rs,r06,rQ,re,rB,r0,rt],[1,wT,w0e,w05,wi,w7,w1n,w7,w2A,wb,we,wc,w0p,wd,wm,w02]⟩,⟨[r2e,r09,r1w,r3,r8,r1,rc,r6,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[95,wb0,wb5,0x314dc9274c64760,0xe212b63f1f76700,0x20f8ef59b13fbf6,0x7b214c72b0e8880,0xd40ca1f9371d980,0x5cc8b3b71fdc000,0x3cb131772219100,0x53d345ad1a81e0,0x366b4f019fb450,0xae5387b59e27be,0x8035a77d58417c0,0xe4870c1a4f9f1,0xe7f5c149cfa6000,-0x486edda0b1ec018]⟩,⟨[r2e,r09,r1t,r3,r8,r1,rc,r6,r4,rg,rs,r06,rQ,rK,rB,r0,rt],[25,0x71eeb0b60dc18,291155324698366,0xbd15c257d51758,0x3e370a62911c840,0x8ad4c75eb46aba,0x1dae39b14768440,0x3a86486b1e129c0,0x186ab607c504000,0xa87075304c8880,6209136651943200,0xe522243cbb630,0x2de0163d449132,0x21bd470609c0640,0x3c2389ebfa017,0x3d0ac7136c8a000,-85844616783199400]⟩,⟨[r2e,r09,r6,rk,re,r1,r2,r0j,ri,r4,rs,r06,rQ,r0r,rB,r0,rt],[1,wT,wb6,wb7,0xe56950a5d2c00,wi,0x6a0a06204f7bc0,0x7d03a3fed20000,wM,w7,wb,we,wc,w1R,wd,wm,w02]⟩,⟨[r2e,r14,ru,r3,r12,rk,r1,rb,rc,r5,r6,rg,rs,r06,rQ,rB,rt],[3,w23,0xfcb4f4920c7660,0x3581a5f36d1a60,w7d,0x82697be72240c0,wu,wN,w1R,wT,0x31743db6ab99a0,w1R,wq,wr,wp,ws,-0x34397b628fc4b8]⟩,⟨[r2e,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,r06,rQ,r21,r0N,r0,rt],[1,0xbfe88d5d4706440,w5x,0x1cfae4c12c3e000,0xad58d8eaa99a040,wi,w5x,0x2128b0b15fdb000,w01,wM,w7,wb,we,wc,w5y,wd,wm,-0xdb82be543832e8]⟩]
theorem Q6:WidePrice73.allOkay73 17 C29=true:=by decide +kernel
abbrev C30:_L:=[⟨[r2e,r6,r7,re,r1,ru,r4,r9,r2x,rs,r06,rQ,rn,r0N,r0,rt],[1,0x3ef4a1e3434000,5341006019068992,w0p,wi,w7d,wM,w7,wT,wb,we,wc,w0e,wd,wm,w02]⟩,⟨[r2e,r21,r7,r1,rc,r6,rk,r4,rg,r00,rs,r06,rQ,rn,r0N,r0,rt],[53,0x5c0f056c1efc0,0x7813b65fb691c0,82844299021690066,0x66cee5c42daa080,0x468167453818d00,0x22ddfc31fce22c0,0x33c381e782f4000,0x6616c7b9556c100,0x296934b9359000,0x2ec403d72458a0,8545628402726256,0x614176d3cecd6a,0x4d4933d5d84f040,0x7f7e8acb4f73b,0x8168c4c2c762000,-0x292115a52b55d88]⟩,⟨[r2e,re,rk,r7,r1,r6,r0S,r4,r9,r2y,rs,r06,rQ,r8,r0N,r0,rt],[1,waI,w23,waJ,wi,w6Y,w4Q,wM,w7,wT,wb,we,wc,w23,wd,wm,w02]⟩,⟨[r2e,r1v,r3,r7,rn,r1,r4,r6,r9,rs,r06,rQ,re,r0N,r0,rt],[1,wT,w1R,w37,w0e,wi,wM,w38,w7,wb,we,wc,w0p,wd,wm,w02]⟩,⟨[r2e,r6,re,rn,r3,r1,rc,r1K,r4,r7,rs,r06,rQ,r0N,r0,rt],[1,w1n,w0p,w0e,w05,wi,w7,wT,w7,w2A,wb,we,wc,wd,wm,w02]⟩,⟨[r2e,r1p,r3,ru,r1,r6,re,r8,r4,r9,r02,rs,r06,rQ,r0N,r0,rt],[11,0x6402e998a8000,0x66b123563df8a0,0x702d1e87baf760,0x3d15f152a14dae,0x201ebe71cc938a0,0xd615c0230ca2c0,w76,96768031191040000,w76,w3U,0x9b4c2012e2f60,0x64d195107b690,5681614432465686,465508281676933,0x1adbc83bbf1e000,-0x8631193f443bf8]⟩,⟨[r2e,r1w,r3,ru,r1,r6,re,r8,r4,r9,rn,rs,r06,rQ,r0N,r0,rt],[3,w1Q,w39,w77,wu,w3a,w16,w9,w06,w9,w7,wq,wr,wp,ws,wN,w17]⟩,⟨[r2e,r1t,r4,r3,r1,re,r8,r6,ru,rn,rs,r06,rQ,r9,r0N,r0,rt],[3,w2Z,w06,w39,wu,w16,w9,w3a,w78,w0e,wq,wr,wp,w9,ws,wN,w17]⟩,⟨[r2e,r1v,r4,rn,r1,r7,r6,r9,r3,rs,r06,rQ,re,r0N,r0,rt],[1,wT,wM,w0e,wi,w37,w38,w7,w1R,wb,we,wc,w0p,wd,wm,w02]⟩,⟨[r2e,r6,rn,r3,r1,rc,re,r4,r7,r1K,rs,r06,rQ,r0N,r0,rt],[1,w1n,w0e,w05,wi,w7,w0p,w7,w2A,wT,wb,we,wc,wd,wm,w02]⟩,⟨[r2e,r1p,r3,r1,r6,re,r8,r4,r9,r09,rs,r06,rQ,ru,r0N,r0,rt],[1,0x8c0413d5b800,0x74fae4d62f5e0,wi,0x2da798b414dde0,w0p,w7,wM,w7,65978203084800,wb,we,wc,0xd64ec0f37d220,wd,wm,w02]⟩,⟨[r2e,r1w,r3,r1,r6,re,r8,r4,r9,rn,rs,r06,rQ,ru,r0N,r0,rt],[3,w1Q,w39,wu,w3a,w16,w9,w06,w9,w7,wq,wr,wp,w77,ws,wN,w17]⟩,⟨[r2e,r1t,r3,r1,r6,re,r8,r4,r9,rn,rs,r06,rQ,ru,r0N,r0,rt],[3,w2Z,w39,wu,w3a,w16,w9,w06,w9,w0e,wq,wr,wp,w78,ws,wN,w17]⟩,⟨[r2e,rk,r6,r21,r1,rr,r2N,r0S,r4,r9,r09,rs,r06,rQ,r0N,r0,rt],[1,0x30e4780d7aaed1,0xba754c97323f0,678214197669183,wi,0x28b3eb50c4c54f,0x49e65781853dc5,0xaceca672f6582,wM,w7,wT,wb,we,wc,wd,wm,-4790213066666342]⟩,⟨[r2e,rn,rk,rc,re,r1,r1H,r4,r0t,rs,r06,rQ,r2,r0N,r0,rt],[3,waS,waT,w9,waU,wu,w4P,w9,w01,wq,wr,wp,waV,ws,wN,waW]⟩,⟨[r2e,r8,re,r6,r1,rr,r9f,r4,r9,r00,rs,r06,rQ,rn,r0N,r0,rt],[1,wM,0x5f7670921c040,w4R,wi,0x42f8e2e0addbc0,w7c,wM,w7,wT,wb,we,wc,w05,wd,wm,w02]⟩,⟨[r2e,r0j,rk,r6,r1,r2,r9,ri,r4,r00,rs,r06,rQ,r0r,r0N,r0,rt],[1,w1C,w7c,w4R,wi,0x3c7288163dcfc0,0xa4efbabe8a00,wb1,4579896409508352,wT,wb,we,wc,w05,wd,wm,w02]⟩,⟨[r2e,r2N,rk,r6,r1,r2,rj,rg,r4,r00,rs,r06,rQ,rc,r0N,r0,rt],[1,w05,wb2,w4R,wi,7854634597891008,wb3,wM,w7,wT,wb,we,wc,wM,wd,wm,w02]⟩,⟨[r2e,rk,rn,r3,r1,r1v,r6,r4,r9,rs,r06,rQ,r7,r0N,r0,rt],[1,w0p,w0e,wb4,wi,wT,w38,wM,w7,wb,we,wc,w37,wd,wm,w02]⟩,⟨[r2e,r1K,rn,r6,r1,rc,r4,r7,re,rs,r06,rQ,r3,r0N,r0,rt],[1,wT,w0e,w1n,wi,w7,w7,w2A,w0p,wb,we,wc,w05,wd,wm,w02]⟩,⟨[r2e,r0t,rk,re,r1,r2,r0j,ri,r4,r02,rs,r06,rQ,r0r,r0N,r0,rt],[3,63453458954240,0xbd6e2c6ffd6c00,0x37843f64564800,wu,98671368431317824,0x1690e6dde383000,w06,w9,564601842416640,wq,wr,wp,0x9d16882f54b800,ws,wN,-9984086719212728]⟩,⟨[r2e,rk,rn,r6,r1,r1v,r3,r4,r9,rs,r06,rQ,r7,r0N,r0,rt],[1,w0p,w0e,w38,wi,wT,wb4,wM,w7,wb,we,wc,w37,wd,wm,w02]⟩,⟨[r2e,r1K,rn,r3,r1,rc,r6,r4,r7,re,rs,r06,rQ,r0N,r0,rt],[1,wT,w0e,w05,wi,w7,w1n,w7,w2A,w0p,wb,we,wc,wd,wm,w02]⟩,⟨[r2e,r6,rk,re,r1,r2,r0j,ri,r4,r09,rs,r06,rQ,r0r,r0N,r0,rt],[1,wb6,wb7,0xe56950a5d2c00,wi,0x6a0a06204f7bc0,0x7d03a3fed20000,wM,w7,wT,wb,we,wc,w1R,wd,wm,w02]⟩,⟨[r2e,ru,r3,r12,rk,r1,rb,rc,r5,r6,rg,r14,rs,r06,rQ,r0N,rt],[3,0xfcb4f4920c7660,0x3581a5f36d1a60,w7d,0x82697be72240c0,wu,wN,w1R,wT,0x31743db6ab99a0,w1R,w23,wq,wr,wp,ws,-0x34397b628fc4b8]⟩,⟨[r2e,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rs,r06,r5T,rB,r0,r4m],[1,0x20c62bcaba08440,w1n,w7,0xbfe063020bd000,wi,w7,0x24a0d7f1966b040,w01,wM,w7,wb,we,wc,wd,w05,-0x23a3b10b5936e8]⟩,⟨[r2e,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,rs,r06,r5T,rB,r20,r4m],[3,w23,0xf9f8e02edfde60,0x5cec4d5d280e60,5718110934016000,7257602339328000,wu,0x3c008c59c551a0,0x4716290342a260,wN,waH,wq,wr,wp,ws,wT,-0x35c98708f264b8]⟩,⟨[r2e,r0t,rn,rk,rc,re,r1,r1H,r4,rs,r06,r5T,r2,rB,r0,r4m],[3,w01,waS,waT,w9,waU,wu,w4P,w9,wq,wr,wp,waV,ws,wN,waW]⟩,⟨[r2e,r2x,r6,r7,re,r1,ru,rn,r4,r9,rs,r06,r5T,rB,r0,r4m],[1,wT,0x3ef4a1e3434000,5341006019068992,w0p,wi,w7d,w0e,wM,w7,wb,we,wc,wd,wm,w02]⟩,⟨[r2e,r00,rc,rk,r6,r1,r2,rj,rg,r4,rs,r06,r5T,rn,rB,r0,r4m],[1,wT,wM,wb2,w4R,wi,0x47710e144dbc0,wb3,wM,w7,wb,we,wc,w05,wd,wm,w02]⟩,⟨[r2e,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rs,r06,r5T,r8,rB,r0,r4m],[1,wT,waI,waJ,w6Y,wi,w4Q,w23,wM,w7,wb,we,wc,w23,wd,wm,w02]⟩,⟨[r2e,r02,r0t,rk,r6,r1,rc,re,r4,rs,r06,r5T,rn,rB,r0,r4m],[345,0x85f17f2cc4f660,0x5a6991a0753bc0,0x1ae151592dad02e0,0x25c927bddbf91280,0x77bdebf4e20273a,0x150f3d004d204000,0x795459b7bfab420,0x150f3d004d204000,85686085796816160,0xc5a0a5a794d230,0x27914661a4bd3b2,0x248f483596ae7dc0,0x33dea6f5213ad7,0x34a61880c0d0a000,-0xeacae3fb54073e8]⟩]
theorem Q1:WidePrice73.allOkay73 17 C30=true:=by decide +kernel
abbrev C31:_L:=[⟨[r2e,r09,r6,rk,r2,r1,rc,re,r4,rs,r06,r5T,rn,rB,r0,r4m],[1,wT,wb6,w7c,0x33586e60d39bc0,wi,w7,wb1,w7,wb,we,wc,w1R,wd,wm,w02]⟩,⟨[r2e,r14,ru,rk,r12,r8,r1,r6,re,rb,rs,r06,r5T,rc,rB,r0t,r4m],[9,w4Q,0x2f74ae672ef5b20,80665818066930464,w0T,wb7,0x31faae2c556e1a,0xaaa15f270034e0,0xe032cc967a4720,wb8,wb9,wba,w5z,0x520a639f39d000,wbb,wT,-0xa47cac679c6e28]⟩,⟨[r2e,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,rs,r06,r6t,rB,r20,r9G],[3,w23,0xf9f8e02edfde60,0x5cec4d5d280e60,5718110934016000,7257602339328000,wu,0x3c008c59c551a0,0x4716290342a260,wN,waH,wq,wr,wp,ws,wT,0x35c98708f264b8]⟩,⟨[r2e,r0t,rk,r12,ru,r1,r6,re,rb,rs,r06,r6t,rc,rB,r0,r9G],[3,w01,0x5af83ecd2cc660,w05,0x62c8790d19e660,wu,0x36ec667d04c9a0,0x2c21600d1d5a60,w9,wq,wr,wp,w9,ws,w0T,8102080577823928]⟩,⟨[r3T,rd,rt,re,rr,r1,ra,rj,r1c,r5,rb,rS,rF,r6I,r0d,r1g,r0,r0H],[3,w0f,w4S,7143773670428864,0xaae4955960a340,wu,w0f,w0X,w3h,w0g,w9,wq,wr,wp,w06,ws,w0T,w3W]⟩,⟨[r3T,rd,rt,re,r2,r1,ra,rj,r1c,r5,ri,r4,rS,rF,r6I,r1g,r0,r0H],[3,w0f,w4S,w4T,w5A,wu,w0f,w0X,w3h,w0g,w06,w9,wq,wr,wp,ws,wN,w3W]⟩,⟨[r3T,rd,rt,re,r2,r33,rj,ra,r08,r5,ri,rb,rS,r23,r6I,r1g,r0,r4M],[3,w0f,w4S,w4T,0xce806b5ce5f340,w3h,w0X,w0f,wu,w0g,w06,w9,wq,wr,wp,ws,w0T,0x4fd675bc71d95e]⟩,⟨[r3T,r5,rd,r1c,rj,rr,r1,ra,r0H,re,rb,rh,r23,r9Z,r0d,r1g,r0,raS],[3,w0g,w0f,w3h,w0X,0xaae4955960a340,wu,w0f,w3W,7143773670428864,w9,wq,wr,wp,w06,ws,w0T,0xbde4c2cfc7dca]⟩,⟨[r3T,r5,rd,r1c,rj,r1,ra,r2,r0H,re,ri,r4,rh,r23,r9Z,r1g,r0,raS],[3,w0g,w0f,w3h,w0X,wu,w0f,w5A,w3W,w4T,w06,w9,wq,wr,wp,ws,wN,0xbde4c2cfc7dca]⟩,⟨[r3T,rd,rq,r3M,rr,r0Q,ra,r5F,rx,r5,ry,rfq,rcA,rbh,r1n,r08,r0,r7n],[3,645513373998976,w4U,5758387997638272,92755666993001984,w4V,645513373998976,4688727147624512,0x8b8da0fe61880,w0g,w9,wr,ws,wq,wbc,wu,wN,wp]⟩,⟨[r3T,r2z,rq,rx,rN,rr,r0Q,r2,r5,rb,rg,rfq,rcA,rbh,r8,r08,r7n],[1,w0f,5084922728576096,w1o,w05,0x70e70cf125bc00,w3i,w5w,w01,wm,w7,we,wd,wb,6059282237825792,wi,wc]⟩,⟨[r3T,rd,rq,r9,r0Q,ra,r2,rj,r5,r0w,r4,rfq,rcA,rbh,r0Z,r08,r0,r7n],[3,w0f,w4U,w9,w4V,w0f,w5B,w0X,w0g,-0x3e77533fe9ac00,w06,wr,ws,wq,w3h,wu,wN,wp]⟩,⟨[r3T,ra,rd,ry,r08,rrm,r0Q,rj,re,r5,rU,r5W,rh,r23,rjN,r1g,r0,r4m],[7,w7e,w7e,wbd,wbe,0x191f309cf7d0bc0,0x7392ea4e723f7a,wbf,wbg,wbh,0x1b58cbdfbdf0000,84516325044745024,0x62d35a3a906e0,wbi,wbj,wbk,76974570265600000,0x3ce2dd1745c588]⟩,⟨[r3T,r08,rr,rd,rU,rBq,rep,r0Q,ra,r5,rrn,ry,rS,r23,r2j,r69,r0,ra0],[3,wu,wbg,wbl,w7f,w5B,0x86da45a08b38c0,w4V,wbl,w0g,w0X,w9,wq,wr,wp,-0x404df18641ca8,wN,ws]⟩,⟨[r3T,r08,r3,ry,r5,r2,r0Q,ra,rr,r69,rU,rS,r23,r2j,rd,rdN,r0,ra0],[3,wu,w7g,w9,w0g,w5B,w4V,w0f,wbm,w4S,w7f,wq,wr,wp,w0f,w3h,wN,ws]⟩,⟨[r3T,r08,rjH,r2,ry,r5,r0Q,ra,ri,rd,r69,r0I,rS,r23,r2j,rj,r0,ra0],[3,wu,w3h,w5B,0x334189e31f3a00,w0g,w4V,w0f,wbm,w0f,w4S,0x4602c63907a00,wq,wr,wp,w0X,wN,ws]⟩,⟨[r3T,rf,r7,rod,ra,r0Q,rd,r5,r08,rfp,rU,ry,rS,rF,r0N,r6f,r0,r5k],[1,wbn,wbo,wbp,w4W,w3i,w4W,w01,wi,wbq,w2B,w7,wb,we,wc,wd,wm,wbr]⟩,⟨[r3T,r2,rfp,rU,rcz,r0Q,ra,rr,r08,r5,rd,ry,rS,rF,r0N,r6f,r0,r5k],[3,w5B,w0X,w7f,w7g,w4V,w0f,wbm,wu,w0g,w0f,w9,wq,wr,wp,ws,wN,w4S]⟩,⟨[r3T,r7,r5,rd,r0Q,ra,rdb,rf,r8O,r0d,ry,rS,rF,r0N,r08,r6f,r0,r5k],[1,wbo,w01,w4W,w3i,w4W,wbp,wbn,wbq,w2B,w7,wb,we,wc,wi,wd,wm,wbr]⟩,⟨[r3T,rf,rb,rod,ra,r0Q,rN,r5,r08,rfp,rg,rd,rS,rF,r0N,r6f,r7,r5k],[1,wbn,wm,wbp,w4W,w3i,w05,w01,wi,wbq,w7,w4W,wb,we,wc,wd,wbo,wbr]⟩]
theorem Qo:WidePrice73.allOkay73 17 C31=true:=by decide +kernel
abbrev C32:_L:=[⟨[r3T,r2,r1c,rj,r2z,r0q,r1,rp,re,r5,rb,rS,r23,rdj,ri,r1g,r0,r0H],[1,0x3079d5d950385a,7683891637798984,0x8bce9864a4f12,0x2f7930b3f1f728,0xfd1ce4090dee,wi,0xfd1ce4090dee,0x53a05db98357dc,0x92eec2599212,w7,wb,we,wc,7962192164509238,wd,w05,9157375100079760]⟩,⟨[r3T,r2i,r1O,rj,rd,r2,r1,ra,re,rp,r5,rb,rg,rS,r23,rdj,r1g,r0,r0H],[1,0x5b2fb55bee12,w2C,w1o,w18,w3X,wi,w18,w5C,w2C,w01,w7,w4X,wb,we,wc,wd,w05,w2d]⟩,⟨[r3T,rd,rt,rj,rX,r2,r1,ra,rp,r1O,r5,ry,rr,rS,rF,r6I,r1g,r0,r0H],[3,w4Y,w5D,w0X,0xf1d51cef8b000,7421925890838336,wu,w4Y,w2B,wbs,w0g,w9,8520263200191488,wq,wr,wp,ws,wN,0x590d479d209a00]⟩,⟨[r3T,rd,rt,rj,rN,rX,rg,r1,ra,rr,r1O,r5,r2,rb,rS,rF,r6I,r1g,r0H],[1,w18,w3Y,w1o,w05,w2C,w7,wi,w18,wbt,w2C,w01,w5E,wm,wb,we,wc,wd,w2d]⟩,⟨[r3T,rd,rt,rj,r2,r9,r1,ra,r28,r1O,r5,ri,r4,rS,rF,r6I,r1g,r0,r0H],[1,w18,w3Y,w1o,w5E,46138424074752,wi,w18,w3Z,w2C,w01,wbt,0xfca6af03ae200,wb,we,wc,wd,wm,w2d]⟩,⟨[r3T,r5,r7m,r1O,rbD,r1,r2,rd,ra,rr,r0H,ry,rp,rh,r23,r9Z,r1g,r0,raS],[3,w0g,6529187371330688,w2B,0x5fbd059096a80,wu,0x297b85973e7f40,0x30775b8c9bc200,0x36732be5a52c80,0x3a66a53d738200,0x3ad2a3ff2f3a00,w9,w2B,wq,wr,wp,ws,wN,688986774081418]⟩,⟨[r3T,rN,r7m,r1O,raS,rX,r2,rd,ra,rr,r0H,rb,r5,rg,rh,r23,r9Z,r1g,r1],[5,wN,0x30a22013a0d100,w7g,867603431950374,w7g,0x4920698cc3c5c0,wbu,wbu,0xc18906440da000,0x5a0f50dd422800,w3g,w0e,w1C,w3c,w3d,w3e,w3f,w3b]⟩,⟨[r3T,rj,r08,rf,r2,r28,rBr,rd,ra,r5,r1O,ri,r4,rh,r23,r9Z,r1g,r0,raS],[2,0x41c7d500ba99b8,0xb1b43264bdf94,0x2e53c82c13dfb8,0x6324a423c88d02,-4647308193976886,0x3aba8a68fc01a6,8231081177490962,8231081177490962,879709374464000,w3i,w2B,wM,496730932155456,322476543499104,0x3ab86e62e7204,84637869395806,w1C,0x52914d2faf0d3]⟩,⟨[r3T,r1q,r0q,rf,rj,r7m,r33,rp,r08,r2,ri,rb,rS,r23,r9Z,r1g,r0,r9G],[1,w7h,w01,wbv,wbw,wbx,w3i,w01,wi,wby,wbz,w7,wb,we,wc,wd,w05,0xd0429b1afa1ee]⟩,⟨[r3T,r1q,r0q,rf,rp,rj,r7m,r33,rb,r08,ri,r2,rS,r23,r3E,r1g,r0,rgu],[1,w7h,w01,wbv,w01,wbw,wbx,w3i,w7,wi,wbz,wby,wb,we,wc,wd,w05,0x782df5869f6e8]⟩,⟨[r3T,r1q,r0q,rf,rp,rj,r7m,r33,ri,r08,r2,rb,rS,r23,r6I,r1g,r0,r52],[1,w7h,w01,wbv,w01,wbw,wbx,w3i,wbz,wi,wby,w7,wb,we,wc,wd,w05,0x782df5869f6e8]⟩,⟨[r3T,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,rb,rhJ,r3X,rgA,r0H,r61,r0,rcA],[3,w0f,w4U,w4T,w5A,wbA,wu,w0f,w0X,w0g,w06,w9,0x3e099f3b2d89a0,wr,wp,w3W,wq,w0T,ws]⟩,⟨[r3T,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,rb,rgB,rhK,rcA,r0H,raV,r0,rao],[3,w0f,w4U,w4T,w5A,wbA,wu,w0f,w0X,w0g,w06,w9,wp,0x3ef758df951ef0,ws,w3W,wr,w0T,wq]⟩,⟨[r3T,rd,rq,re,r2,rdh,r1,ra,rj,r5,ri,rb,rcA,rT,raV,r0H,r61,r0,r7n],[3,w0f,w4U,w4T,w5A,0x3c51af99714090,wu,w0f,w0X,w0g,w06,w9,ws,wbA,wr,w3W,wq,w0T,wp]⟩,⟨[r3T,rN,rm,r5,rp,rr,rd,r1,ra,rg,r0H,rb,r1E,rj,rh,r23,rjN,r1g,r4m],[1,w05,w3Z,w01,4808874483687488,w3X,0xbb472f1cab040,wi,8242581113573312,0x42e16485f620c0,w2d,wm,w5E,w7i,wb,we,wc,wd,w3Y]⟩,⟨[r3T,r0H,rBs,req,r5,r1E,r1,ra,rr,rU,r69,rm,ry,rS,r23,r2j,rep,r0,ra0],[1,0xd12799afda5e0,0x790713516820,0x7d7610dc696f0,w01,4944948186706928,wi,9889896373413856,0x2aa16f10bdec40,w2B,0x4842d753c9d18,-4944948186706928,w7,wb,we,wc,6059282237825792,wm,wd]⟩,⟨[r3T,re,rm,rj,rd,r3w,r5,r1,roa,r69,r0H,ra,r0d,ry,rS,r23,r2j,r0,ra0],[7,wbg,-84516325044745024,wbf,w7e,84516325044745024,wbh,wbe,0xc69342e889dac0,0x3ce2dd1745c588,0x1be13f7638b1880,w7e,0x1b58cbdfbdf0000,wbd,0x62d35a3a906e0,wbi,wbj,76974570265600000,wbk]⟩,⟨[r3T,rN,rm,rr,r1E,rX,re,r1,ra,rg,r0H,r5,rb,rS,r23,r2j,r69,rd,ra0],[1,w05,w3Z,8440980686622400,w1o,4545038273819392,w7i,wi,8506417323441408,w7,w2d,w01,wm,wb,we,wc,w3Y,0xac47dca394300,wd]⟩,⟨[r3T,r9,rf,rm,r2,rdN,r0Q,r69,r5,ri,r4,rS,r23,r2j,r28,r08,r0,ra0],[1,0x58c35557d4380,wbu,w0f,0xa3042c7cd392c0,w5x,0x57ba5fc91af236,-0x462c80ba4b6e8,w01,5674022586677504,5960082451301248,wb,we,wc,w0f,wi,wm,wd]⟩,⟨[r3T,rr,rm,ra,r1E,rd,r2,r1,rj,r5,rcA,rp,ry,rh,r3X,r1i,r0H,r0,r86],[3,8520263200191488,w7j,0x4c98de6c9e9000,0xf1d51cef8b000,w4X,0xb40e1f94d1f40,wu,0xe10c170016700,w0g,ws,w2B,w9,wq,wr,wp,0x590d479d209a00,wN,w5D]⟩,⟨[r3T,rb,rm,ra,r1E,rX,rN,r1,rd,r5,rcA,rg,re,rh,r3X,r1i,r0H,rr,r86],[1,wm,w3Z,8506417323441408,w1o,4545038273819392,w05,wi,0xac47dca394300,w01,wd,w7,w7i,wb,we,wc,w2d,8440980686622400,w3Y]⟩,⟨[r3T,ra,rm,r9,rd,r28,r5,r1,rj,r2,rcA,ri,r4,rh,r3X,r1i,r0H,r0,r86],[1,w18,w3Z,46138424074752,w18,w3Z,w01,wi,w1o,w5E,wd,wbt,0xfca6af03ae200,wb,we,wc,w2d,wm,w3Y]⟩,⟨[r3T,rdc,r8O,rm,r3w,r1,rr,r08,r2,r0d,ry,rS,rF,r0N,r5,r6f,r0,r5k],[1,0x2e5f474e35e180,w1o,-0xac3714ab09180,0xac3714ab09180,0x5042ed350d0ca,0x70e70cf125bc00,0x8972bfd51f00,wbl,w2B,w7,wb,we,wc,w01,wd,wm,0x73509c7e8c178]⟩,⟨[r3T,rN,rm,r2,rr,rX,rBt,r1,ra,r5,rb,rg,r0H,rS,rF,r0N,r6f,r1E,r5k],[1,w05,-5767452625727104,8828546719570880,0x49fef347d84800,0xac3714ab09180,7576985774532480,wi,5475623013628416,w01,wm,w7,5324497075936000,wb,we,wc,wd,w1o,0x73509c7e8c178]⟩,⟨[r3T,r8O,r0q,rm,rf,r0w,r2,r0Q,r08,ri,r4,rS,rF,r0N,r28,r6f,r0,r5k],[1,wbB,w01,w7h,0x7d8f834282e300,-0x2be95f5111a700,0x9363b7fcf952c0,0x7d3b776259f236,wi,wM,w7,wb,we,wc,0x34cc5629c23000,wd,wm,-0x782df5869f6e8]⟩,⟨[r3T,r1C,rH,re,r0q,rf,r0Q,rE,r08,rb,rp,rS,r23,r8v,ri,r1g,rm,r52],[27,waG,93947686850578048,0x21d90c8dcba95c0,0x708346cbbd000,0x337e48db9cabdc0,0x9aa666add334bb2,0x387ade7e5826cc0,0x95f00a85004a4e,0x41eceb7b60be000,0x4834803dd83cc0,6705867584098656,0xf776caf9e9190,0x318b9d23730336,77582455314459072,0x40f32e8e36f75,0xb05aa8a7dc22980,0x1e415bf50858a78]⟩,⟨[r3T,r13,r7,rm,rj,r1Q,r0Q,r08,rf,r4,r9,rS,r23,r8v,rwf,r1g,r0,r52],[1,0x9cfc4004b0800,0xe4e97d3ac1c440,74054371730944000,0x20484f79c62fd40,0xa4fa6706282000,0x21eb2d1d43d3236,wi,96212258918989888,wM,w7,wb,we,wc,5083576344473600,wd,wm,0x6680700e9306e8]⟩,⟨[r3T,r2,r1Q,r9f,rX,rm,r0Q,r08,rf,r13,r4,r9,rS,r23,r8v,r1g,r0,r52],[3,0x1c3132282634340,wbB,0x1f59cb818deeb00,wbC,w5y,w5F,wu,95337720488997888,w3U,w06,w9,wq,wr,wp,ws,wN,w5G]⟩,⟨[r3T,rwg,rwh,rE,rH,rm,r8p,r0Q,rp,r08,r4,re,rS,r23,r8v,r1g,r0,r52],[3,w0g,0xff2d086bddb340,0x78aad8d2248bc0,wM,93097442517001024,0x5b7cc5932a74c0,0xe45bfaeb110e22,wM,wu,w9,0xb67099d4eab400,wq,wr,wp,ws,wN,0x4cf39a3de59188]⟩,⟨[r3T,rr,r4O,rwi,rX,rm,r0Q,r08,r8p,r13,r4,r9,rS,r23,r8v,r1g,r0,r52],[1,0x5e2cb853fd6420,5271422157477856,0x26c540177d4c30,4834984514898928,0x95d2a4e942bf0,9918730351454742,wi,7805032808141504,wT,wM,w7,wb,we,wc,wd,wm,705552626910172]⟩,⟨[r3T,rj,r0w,r08,rm,rH,re,r0Q,r13,ri,r4,rS,r23,r8v,r28,r1g,r0,r52],[3,w0X,-87625641938934976,wu,w5y,wbB,6011589882908864,w5F,w3U,w06,w9,wq,wr,wp,0x2b6c1043727000,ws,wN,w5G]⟩,⟨[r3T,r29,r08,rE,r0Q,rj,r40,rr,r4,r9,rS,r23,r8v,rm,r1g,r0,r52],[3,w3U,wu,wbC,w5F,0x81cebc63846820,9116915494158432,0x1a1fa4da079f460,w06,w9,wq,wr,wp,0xf7779a893c3000,ws,wN,w5G]⟩]
theorem Qb:WidePrice73.allOkay73 18 C32=true:=by decide +kernel
abbrev C33:_L:=[⟨[r3T,r0K,r7,r08,rm,rf,r0L,r0Q,r3,rE,r4,r9,rS,r23,r8v,r1g,r0,r52],[3,w0g,w7k,wu,w7l,w7m,w9,w7n,w7o,w7p,w06,w9,wq,wr,wp,ws,wN,w7q]⟩,⟨[r3T,r0K,r08,r3,r0L,rm,r0Q,r7,rE,r4,r9,rS,r23,r8v,rf,r1g,r0,r52],[3,w0g,wu,w7o,w9,w7l,w7n,w7k,w7p,w06,w9,wq,wr,wp,w7m,ws,wN,w7q]⟩,⟨[r3T,r1C,rp,re,rH,rf,r0Q,r08,rm,rE,rb,rS,r23,r6I,ri,r1g,r0q,r8u],[27,waG,0x4834803dd83cc0,0x21d90c8dcba95c0,93947686850578048,0x337e48db9cabdc0,0x9aa666add334bb2,0x95f00a85004a4e,0xb05aa8a7dc22980,0x387ade7e5826cc0,0x41eceb7b60be000,6705867584098656,0xf776caf9e9190,0x318b9d23730336,77582455314459072,0x40f32e8e36f75,0x708346cbbd000,0x1e415bf50858a78]⟩,⟨[r3T,r13,rm,r7,r1Q,rj,r4O,r0Q,r08,rH,r4,r9,rS,r23,r6I,r1g,r0,r8u],[3,w3U,w5y,9439132011723680,9116915494158432,0x27814ea0833820,0xb0846f5f86fa0,w5F,wu,wbC,w06,w9,wq,wr,wp,ws,wN,w5G]⟩,⟨[r3T,r29,rj,r08,r5u,re,r0Q,rH,r2,ri,r4,rS,r23,r6I,rm,r1g,r0,r8u],[3,w3U,9186834031994624,wu,0x2d26b6e1809800,0x6f38edcde01400,w5F,0x2d26b6e1809800,0x2e715b32ec1340,w06,w9,wq,wr,wp,-6597820308480000,ws,wN,w5G]⟩,⟨[r3T,r0K,rE,r3,rm,rf,r0L,r0Q,r7,r08,r4,r9,rS,r23,r6I,r1g,r0,r8u],[3,w0g,w7p,w7o,w7l,w7m,w9,w7n,w7k,wu,w06,w9,wq,wr,wp,ws,wN,w7q]⟩,⟨[r3T,r0K,r7,r08,r0L,r3,r0Q,rm,rE,r4,r9,rS,r23,r6I,rf,r1g,r0,r8u],[3,w0g,w7k,wu,w9,w7o,w7n,w7l,w7p,w06,w9,wq,wr,wp,w7m,ws,wN,w7q]⟩,⟨[r3T,rp,rm,r1E,r0f,rr,rgx,ra,rj,rd,r5,rb,rg,rS,r23,r1i,r1g,r0,r4Y],[1,4808874483687488,w3Z,w5E,wbD,w3X,w3Y,8242581113573312,w7i,0xbb472f1cab040,w01,w7,5629529706422464,wb,we,wc,wd,w05,-9918391367290314]⟩,⟨[r3T,r1E,re,rr,r0f,rm,rX,ra,r5,r4Y,rd,rp,rb,rh,r23,r1i,r1g,r0,rgy],[3,w0X,791508629604288,0x3ab62be670ec40,-4689299944623966,w7j,4838021076818176,0x5aa99fdc9ff700,w0g,-0x69b62c5692695e,9092382929438976,wM,w9,wq,wr,wp,ws,w0T,w5D]⟩,⟨[r3T,r5,r87,r2,rE,r0f,rm,rr,rg,r4Y,r3,rp,rb,rS,r23,r1i,r1g,r0],[1,w01,0x462c80ba4b6e8,5358278205259712,4807171513856000,wbD,w0f,0x614698714b7c00,w7,5464557477048886,0x75a126c21d300,w7,w7,wb,we,wc,wd,w05]⟩,⟨[r3T,r1E,rm,rj,r0f,rH,r2,ra,r0w,rp,r5,r4,rS,r23,r1i,r9,r1g,r0,r4Y],[1,0x8c59017496dd0,-0xa3e711dc6f7c0,0xf4765309ef30,wbD,5499305577152080,0xfa5c6a7d21a30,4938044940671904,-508454875528816,414382848575984,w01,8175519471776024,wb,we,wc,0xd6b22f61df118,wd,wm,-0x3fa2e797d9d4a]⟩,⟨[r3T,rp,r1Y,re,rjI,r2,rm,ra,rj,rd,r5,rb,rg,rS,r23,r1i,r1g,r0,r5C],[3,wbs,wi,0xf27d08e780400,w5D,0x29860456bdd340,w7j,w4Y,w0X,w4Y,w0g,w9,0x8b1ab06c079000,wq,wr,wp,ws,w0T,-0x64288ac36c7994]⟩,⟨[r3T,r5,r1Y,rE,rr,rU,rm,r1E,ra,r3,r5C,rp,ry,rh,r3X,r1i,r1g,r0,r9H],[9,0xe1068d977a000,wu,0x3a863eb8f57140,0x1dbb78559fa2140,87811425698217408,-6242298671442816,0x7237f42e317e80,0xe46fe85c62fd00,0x5533f92a38aac0,-0x7132712d9a68bc,wbc,0x8ca4187eac4000,wb9,wba,w5z,wbb,wb8,4964233499267352]⟩,⟨[r3T,r1Y,r2,r3w,rm,rd,r5,rr,r5C,ra,r0d,ry,rh,r3X,r1i,rj,r1g,r0,r9H],[3,wi,7421925890838336,wbs,w7j,w4Y,w0g,0x5cc6f45cd9b400,-0x64288ac36c7994,w4Y,w7f,w9,wq,wr,wp,w0X,ws,wN,w5D]⟩,⟨[r3T,rN,r1Y,rE,rr,rX,rm,r1E,ra,rb,r5C,rg,r5,rh,r3X,r1i,r1g,r3,r9H],[9,0xd2f624be026000,wu,0x3a863eb8f57140,0x22f3fa3c18da200,wbc,-6242298671442816,0x7237f42e317e80,0xe46fe85c62fd00,wb8,-0x7132712d9a68bc,0x8ca4187eac4000,0xe1068d977a000,wb9,wba,w5z,wbb,0x5533f92a38aac0,4964233499267352]⟩,⟨[r3T,r9,r5C,r2,r5,rm,rH,rj,r08,r0w,r4,rh,r3X,r1i,r28,r1g,r0,r9H],[1,w7,5464557477048886,0x241d6c337d6fc0,w01,408624641536000,9614343027712000,w1o,wi,-6678131947848704,wM,wb,we,wc,408624641536000,wd,wm,-0x462c80ba4b6e8]⟩,⟨[r3T,rjJ,r5C,ri,rE,rf,rm,r0q,r08,rH,rp,rb,rS,r23,r1i,rj,r1g,r0],[3,6342661828895928,0x6c3f6a1a2696a2,8986818385411008,0x2d47f08f5ac6c0,0x7184d0666b1780,0x77eb8888b05d80,w0g,wu,0x2b299ce7be1280,5801487616169664,w9,wq,wr,wp,0x5cbad022e287c0,ws,w0T]⟩,⟨[r3T,rp,rm,r1E,rH,rbi,rE,ra,r2,rd,r5,rb,rj,rS,r23,r1i,r1g,r0,r08],[3,wM,-6380388500361184,988035940283120,0x328c5f2f12e390,0xbee8b6c78d7de,0x40832b19e8bb0,8395103351290976,0x41b73480751960,6419031470724736,w0g,w9,6090484851972192,wq,wr,wp,ws,w0T,0x4ba594cf8f780]⟩]
theorem Qq:WidePrice73.allOkay73 18 C33=true:=by decide +kernel
abbrev C34:_L:=[⟨[r3T,rq,re,rd,r2,r10,r1,ra,rj,rp,r5,rb,rg,rlL,r3X,rgA,r0H,r7z,r0,rcA],[1,w7r,w5C,w18,w3X,wbE,wi,w18,w1o,w2C,w01,w7,w4X,0x5960a8f26d9e0,we,wc,w2d,wb,w05,wd]⟩,⟨[r3T,rq,re,rd,r2,r10,r1,ra,rj,rp,r5,rb,rg,rgB,rlN,rcA,r0H,rfr,r0,rao],[1,w7r,w5C,w18,w3X,wbE,wi,w18,w1o,w2C,w01,w7,w4X,wc,0x5e548709eb650,wd,w2d,we,w05,wb]⟩,⟨[r3T,rq,re,rd,r2,rdh,r1,ra,rj,r0g,r5,rb,rg,rcA,raG,raV,r0H,r61,r0,r7n],[1,w7r,w5C,w18,w3X,0x50365593d6c30,wi,w18,w1o,w2C,w01,w7,w4X,wd,wbE,we,w2d,wb,w05,wc]⟩,⟨[r3T,rq,rd,r2,r10,r0Q,ra,rj,rp,r5,rb,r3M,r0Z,rcA,rfr,ri,r08,r7z,r0,r7n],[3,8508630419098528,w7s,0x39bc1eb6cffa80,wbF,0xe9b54072fbb22,w7s,0x633dfea33000,4915244853927360,w0g,w9,8104316604180224,0x477915b8758cc0,ws,wr,0xc94bae044bfc0,wu,wq,w0T,wp]⟩,⟨[r3T,rd,rq,r2,rT,rj,ra,r08,r5,ri,rb,rlO,r0Z,raV,r61,r3M,rcB,r1I,r0,r4M],[3,w0f,w4U,0x25fe5834845594,wbF,0x4f203c4393e58,w0f,wu,w0g,0x4586ab845ca758,w9,wp,0x3f5f91a07fa654,wr,wq,6821436622690472,ws,w5z,w0T,9567694778248038]⟩]
theorem QO:WidePrice73.allOkay73 19 C34=true:=by decide +kernel
abbrev C35:_L:=[⟨[r3T,rq,re,rd,r2,r10,rp,ra,rj,r08,r5,rb,rg,rlP,r3X,rfr,r7z,rog,r6b,r0,r4M],[1,w7r,w5C,w18,w3X,0xf6a34d4278fa,w2C,w18,w1o,wi,w01,w7,w4X,wc,0x7de500083ed6,22815770226394,wb,wd,wp,w05,9918391367290314]⟩,⟨[r3T,r08,rq,r3M,rT,r1D,rd,ra,ri,rj,rru,rb,rgC,r2,r0Z,r5,r0g,rbX,rcC,r0,r4M],[3,wu,8508630419098528,0x6c5abdb403ae8,w5z,wbF,w7s,w7s,9739354903374808,6307242751679512,wr,w9,wp,0x2eb98a0444a474,0x3c768105ea36b4,w0g,4915244853927360,ws,wq,w0T,0x33742828144926]⟩,⟨[r3T,r08,rq,re,rT,r1D,rd,ra,rg,rj,r61,rb,raV,r2,rcC,rlP,r0g,rcB,r5,r0,r4M],[7,wbe,0xa02e31996ac7f0,0x3121f2a2a99368,0x4eaf20052745c,0x2bcdd08da03f7e,0x8d7e096fb764a8,0x8d7e096fb764a8,86376979125991912,wbf,0xe86d86f0748c,wbd,wbi,0x6ab94375b52af8,0x544c81cb89254,wbj,0xaf37423680fdf8,wbk,wbh,0xa414c73e73a000,0xfe87621fd98de6]⟩]
theorem Q04:WidePrice73.allOkay73 20 C35=true:=by decide +kernel
abbrev C36:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rmV,rmW],[1,1]⟩]
theorem Qy:WidePrice73.allOkay73 1 C36=true:=by decide +kernel
abbrev C37:_L:=[⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,r8e,rea],[1,4,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩]
theorem QW:WidePrice73.allOkay73 2 C37=true:=by decide +kernel
abbrev C38:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩]
theorem Q4:WidePrice73.allOkay73 3 C38=true:=by decide +kernel
abbrev C39:_L:=[⟨[r75,r95,riD,rch,rcV,rfS,riE],[10,-6,10,2,12,-6,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩]
theorem QX:WidePrice73.allOkay73 6 C39=true:=by decide +kernel
abbrev C40:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩,⟨[rkX,r4D,r48,r3,r1r,rkY,r2O,r7f,rkZ],[20,-4,24,56,4,8,8,8,-1]⟩]
theorem QK:WidePrice73.allOkay73 8 C40=true:=by decide +kernel
abbrev C41:_L:=[⟨[r1o,r4D,rnD,r1,r1r,r3,r0d,r7f,rnE,rnF],[8,-6,2,8,4,4,8,12,10,1]⟩,⟨[r5m,rck,reg,r7q,rfX,r3,rfY,r9z,ra,rfZ],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[r2,r4D,r48,r3,r1r,rbo,reU,r7f,r7q,reV],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,reY,r9z,reZ,rf0],[16,6,-6,2,6,14,2,12,6,1]⟩,⟨[r9N,r2O,rf7,ra3,riI,rf8,rl0,r43,riJ,rl1],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem QQ:WidePrice73.allOkay73 9 C41=true:=by decide +kernel
abbrev C42:_L:=[⟨[r3y,r0F,r3M,r7,r6,r2,r1,rl,rc,r5,ry,ro,rh,rF,r1b,r0],[1,w3j,w7t,w7u,w1p,w7v,wj,wv,w1S,wO,w04,wa,wf,wg,wh,ww]⟩,⟨[r3y,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w3j,w7w,w1p,w7x,wj,wv,w5H,wO,ww,w7y,wa,wf,wg,wh,w0u]⟩,⟨[r3y,r0F,r3M,r7,r6,r2,r1,rl,rc,r5,ry,ro,rh,rF,r0B,r0],[1,w3j,w7t,w7u,w1p,w7v,wj,wv,w1S,wO,w04,wa,wf,wg,wh,ww]⟩,⟨[r3y,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,rN,ro,rh,rF,r0B],[1,w3j,w7w,w1p,w7x,wj,wv,w5H,wO,ww,w7y,w0u,wa,wf,wg,wh]⟩,⟨[r3y,r0F,r3M,r7,r6,r2,r1,rl,rc,r5,ry,ro,rh,r19,r1b,r0],[1,w3j,w7t,w7u,w1p,w7v,wj,wv,w1S,wO,w04,wa,wf,wg,wh,ww]⟩,⟨[r3y,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,rN,ro,rh,r19,r1b],[1,w3j,w7w,w1p,w7x,wj,wv,w5H,wO,ww,w7y,w0u,wa,wf,wg,wh]⟩,⟨[r3y,r0F,r3M,r7,r6,r2,r1,rl,rc,r5,ry,ro,rh,r19,r0B,r0],[1,w3j,w7t,w7u,w1p,w7v,wj,wv,w1S,wO,w04,wa,wf,wg,wh,ww]⟩,⟨[r3y,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,rN,ro,rh,r19,r0B],[1,w3j,w7w,w1p,w7x,wj,wv,w5H,wO,ww,w7y,w0u,wa,wf,wg,wh]⟩,⟨[r3y,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rv,r1V,r0p,r0J,r0y,r0,r5I],[1,w4Z,w0A,wj,wv,w40,w5I,wO,w5J,w04,wa,wf,wg,w5K,wh,w0u,w7z]⟩,⟨[r3y,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rv,r1V,r0p,r0J,r0B,r0,r5I],[1,w4Z,w0A,wj,wv,w40,w5I,wO,w5J,w04,wa,wf,wg,w5K,wh,w0u,w7z]⟩,⟨[r3y,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rv,r1V,r19,r0J,r0y,r0,r5I],[1,w4Z,w0A,wj,wv,w40,w5I,wO,w5J,w04,wa,wf,wg,w5K,wh,w0u,w7z]⟩,⟨[r3y,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rv,r1V,r19,r0J,r0B,r0,r5I],[1,w4Z,w0A,wj,wv,w40,w5I,wO,w5J,w04,wa,wf,wg,w5K,wh,w0u,w7z]⟩,⟨[r3y,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rv,r1V,rci,r0J,rhe,r0,r8g],[1,w4Z,w0A,wj,wv,w40,w5I,wO,w5J,w04,wa,wf,wg,w5K,wh,w0u,0x863f35517a7203db4a3600]⟩]
theorem Qx:WidePrice73.allOkay73 16 C42=true:=by decide +kernel
abbrev C43:_L:=[⟨[r3y,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,rv,rL,rD,rA,rl,rz],[1,w2e,w2f,w0I,w2g,w2h,wj,ww,w2i,w2j,w2k,w0I,wa,wf,wg,wh,wv,w3k]⟩,⟨[r3y,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,rD,r0B,rl,rz],[1,w2f,w0I,w2g,w2h,wj,ww,w2i,w2j,w2k,w0I,w2e,wa,wf,wg,wh,wv,w3k]⟩,⟨[r3y,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,r19,rA,rl,rz],[1,w2f,w0I,w2g,w2h,wj,ww,w2i,w2j,w2k,w0I,w2e,wa,wf,wg,wh,wv,w3k]⟩,⟨[r3y,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,r19,r0B,rl,rz],[1,w2f,w0I,w2g,w2h,wj,ww,w2i,w2j,w2k,w0I,w2e,wa,wf,wg,wh,wv,w3k]⟩,⟨[r3y,r14,ru,r0I,r12,r01,r1,rl,r3n,r6,r7,r8,rv,rL,rD,rb,rA,rz],[1,w2e,w2f,w2h,w2g,w0I,wj,wv,w2j,w2i,w2k,w0I,wa,wf,wg,ww,wh,w3k]⟩,⟨[r3y,ru,r0I,r12,r01,r1,rl,r3n,r6,r7,r8,r14,rv,rL,rD,rb,r0B,rz],[1,w2f,w2h,w2g,w0I,wj,wv,w2j,w2i,w2k,w0I,w2e,wa,wf,wg,ww,wh,w3k]⟩,⟨[r3y,r0t,rn,rk,rc,r4,r1,rl,r1H,rg,rx,rv,rL,rD,r2,rA,r0,rz],[3,wO,w7A,w7B,w7C,w0x,w07,w0m,w7D,w7E,w7F,wU,wP,wY,w7G,wZ,w0i,wbG]⟩,⟨[r3y,rn,rk,rc,r4,r1,rl,r1H,rg,rx,r0t,rv,rL,rD,r2,r0B,r0,rz],[3,w7A,w7B,w7C,w0x,w07,w0m,w7D,w7E,w7F,wO,wU,wP,wY,w7G,wZ,w0i,wbG]⟩,⟨[r3y,r2x,rc,r7,r6,r1,rl,ru,r0S,r4,rg,rv,rL,rD,rK,rA,r0,rz],[1,w0q,0x1d0fa758040d5624d503780,0x1767b92877a2359a62c6800,0x184c51e702b4e0892e2f080,wj,wv,0x212fd4c85a466dc337d8280,0x2f9bdd8d8953347944ea80,w04,0x188f815ba97e2b52d779700,wa,wf,wg,w0Y,wh,ww,w0J]⟩,⟨[r3y,r1x,r6,re,r1,rl,ru,r8,r3,r4,r9,rv,rL,rD,rn,rA,r0,rz],[1,w0q,0x235306f03948376f0ee3180,w0Y,wj,wv,0x1c1c9b70d4dd7d6c7fc1680,w50,0xc2d24a0b4373b3caf3a180,w0D,w0y,wa,wf,wg,w0B,wh,ww,w0J]⟩,⟨[r3y,r7K,rg,r6,r1,rl,rc,rn,r1a,r4,r8,rv,rL,rD,r7,rA,r0,rz],[5,0x32a8add48d47238e176140,0x556c13a04fc1021e5c23c00,0x3842be0cfa7700cf4627600,w1e,w5L,0x7e9d8b231467c3783c73a00,0x60e4481aeb5dd8176f60900,0x30cd04703f3ef14d276c0,w1T,0x25617329ffb5d67fd93b700,w1f,w1g,w1h,0x10525156a5dc4912776b800,w1i,w24,w5M]⟩,⟨[r3y,r3u,re,r7,rc,r4,r1,rl,r6,r3,r0S,r9,rv,rL,rD,rA,r0,rz],[1,w0q,w0Y,0x317f44247f42c326a314d00,w5N,0xd4d44d8d91a5d4c38b4000,wj,wv,w5O,0x1e3616ef81b13a7ba389800,w2D,0x6b78081e03b97abdd07c00,wa,wf,wg,wh,ww,w0J]⟩,⟨[r3y,r1k,r8,r4,r1,rl,r3,r6,r7,rc,re,rv,rL,rD,rn,rA,r0,rz],[3,w51,w7H,w0x,w07,w0m,0x39134838948b63d397dbc00,wgD,0x9482b0e412418980e80af00,w0R,w3l,wU,wP,wY,w7I,wZ,w0i,w3m]⟩,⟨[r3y,r1y,r4,rn,r6,re,r1,rl,r3,r7,r8,rv,rL,rD,rc,rA,r0,rz],[3,w7J,w0x,w0B,wgE,w3l,w07,w0m,0x4680a7bf78da287c5251c00,0xaf5d6ff1dadf12d25cf6f00,w7H,wU,wP,wY,w0R,wZ,w0i,w3m]⟩,⟨[r3y,r6,r7,re,r1,rl,ru,rn,r4,r9,r2x,rv,rL,rD,r8,r0B,r0,rz],[1,wbH,wbI,w0Y,wj,wv,wbJ,w0B,w0D,w0y,w0q,wa,wf,wg,w50,wh,ww,w0J]⟩,⟨[r3y,r00,r8,r3,r6,r1,rl,rc,r1v,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wbK,wgF,0xc05bd4f229b85b3a1eb13e0,0x101ab56f45b1486b23311600,w1e,w5L,w7K,wbL,w1T,0x11975471edcb67bd43657080,w1f,w1g,w1h,wbM,w1i,w24,w5M]⟩,⟨[r3y,r1x,r6,rk,r8,r3,r1,rl,r7,r4,r9,rv,rL,rD,rn,rA,r0,rz],[1,w0q,w5P,w0Y,w50,wgG,wj,wv,wgH,w0D,w0y,wa,wf,wg,w0B,wh,ww,w0J]⟩,⟨[r3y,r00,r1K,r3,r8,r1,rl,rc,r6,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wbK,wbL,0x23955bbf79d8d688e263160,wgI,w1e,w5L,w7K,wgJ,w1T,wgK,w1f,w1g,w1h,wbM,w1i,w24,w5M]⟩,⟨[r3y,rn,r1a,r9,r8,r1,rl,r3,r6,r7,r4,rv,rL,rD,rk,rA,r0,rz],[1,w0B,w0q,w0y,w2l,wj,wv,0xcabccf1ff7a33928571d00,w7L,0xff1184cfcceacded020d00,w0D,wa,wf,wg,w0Y,wh,ww,w0J]⟩,⟨[r3y,r00,r1p,rx,r1,rl,r4,re,r6,r7,r9,rv,rL,rD,r8,rA,r0,rz],[1,w51,w51,0x1ac0a7400616de617b5400,wj,wv,w0D,0x5f37bb1b12a668f289d500,w7L,0x93a68898aa74a8a72e5d00,w0y,wa,wf,wg,0x192d131cec13b0bc5d9d400,wh,ww,w0J]⟩,⟨[r3y,r1w,r8,r3,r6,r1,rl,rc,r00,r4,r7,rv,rL,rD,rK,rA,r0,rz],[65,0x539d0d705dcc8b09313ac0,0x652bb04fcc1e497f5f41c000,0x18d42f63966bb18545092380,0x75e76ff3a368f55ebba5dc00,wgL,wgM,wgN,wbN,wgO,0x583d7d3655c6b312fb760800,wgP,wgQ,wgR,0x24189ac48bf4225b2952ef00,wgS,wgT,wgU]⟩,⟨[r3y,r1k,r6,re,r1,rl,r7,rn,r3,r4,r9,rv,rL,rD,r8,rA,r0,rz],[3,w51,wgD,w3l,w07,w0m,0x2fd348e6f66c069c7062700,w7I,wbO,w1q,w0R,wU,wP,wY,w1r,wZ,w0i,w3m]⟩,⟨[r3y,r1t,r8,r00,r3,r1,rl,rc,r6,r4,r7,rv,rL,rD,rK,rA,r0,rz],[35,0x14e7435c177322c24c4eb0,0x34f813ecf124502557a2a700,wgV,0xec04f822c645e804c1046c0,0x4b6e6581f068a425b11b457,0x1138b5451a2be54c544d5700,0x24b54894477b2d0df64ac400,0x430112b1748d1ee4ef6b7900,0xe679d7e4067504ec888cc00,0x368c7a17539e0c1f4d63e200,0x54e1139b779077f11a8a348,0xb5de13063374e1fa55e5f6,0x31b5bf4fa00e26417bec5b8,0x11edcd3f7fd289d6c470d400,0x1c703152077526515437700,0x496e2269b08ec37abbb55000,-0x161c466142464a51c548f666]⟩,⟨[r3y,r1y,r3,rn,r6,r1,rl,r9,re,r7,r4,rv,rL,rD,r8,rA,r0,rz],[3,w7J,wbP,w0B,wgE,w07,w0m,w0R,w3l,0x4aae07f4bf098fede54e700,w1q,wU,wP,wY,w1r,wZ,w0i,w3m]⟩,⟨[r3y,r00,r2N,rk,r6,r1,rl,r2,r4,rg,rx,rv,rL,rD,rc,rA,r0,rz],[1,w0q,w1s,w2D,w7M,wj,wv,0x1ef94b0142ae3640d827300,w04,w7N,w7O,wa,wf,wg,w7P,wh,ww,w0J]⟩,⟨[r3y,rc,rk,r6,r1,rl,r2,r4,rg,rx,r00,rv,rL,rD,rn,r0B,r0,rz],[1,w7P,w2D,w7M,wj,wv,wbQ,w04,w7N,w7O,w0q,wa,wf,wg,w1s,wh,ww,w0J]⟩,⟨[r3y,r2y,r4,rk,r8,r6,r1,rl,r0S,r7,r3,r9,rv,rL,rD,rA,r0,rz],[1,w0q,w0D,w0Y,w5N,w5O,wj,wv,w2D,w7Q,w7R,w0y,wa,wf,wg,wh,ww,w0J]⟩,⟨[r3y,r4,rk,r8,r6,r1,rl,r0S,r7,r3,r9,r2y,rv,rL,rD,r0B,r0,rz],[1,w0D,w0Y,w5N,w5O,wj,wv,w2D,w7Q,w7R,w0y,w0q,wa,wf,wg,wh,ww,w0J]⟩,⟨[r3y,r02,r4,rc,r3,r1,rl,ru,r1v,r8,r6,rv,rL,rD,rK,rA,r0,rz],[5,0x5f37bb1b12a668f289d50,w1T,w7K,0x48162a958c5edddc1f227d0,w1e,w5L,0x97e32b7c9a8abe3687527a0,wgW,wgF,0x78a8e0b3fb73c8e191482e0,w1f,w1g,w1h,0x3b9aabfaa1de6c5823d73e0,w1i,w24,w5M]⟩,⟨[r3y,rn,r1x,rk,r6,r7,r1,rl,r8,r4,r9,rv,rL,rD,r3,rA,r0,rz],[1,w0B,w0q,w0Y,w5P,wgH,wj,wv,w50,w0D,w0y,wa,wf,wg,wgG,wh,ww,w0J]⟩,⟨[r3y,r1K,r6,r7B,r3,r1,rl,r8,rc,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wbL,wgJ,wbK,0x362e3e4ac37d5708414eb00,w1e,w5L,wgI,w7K,w1T,wgK,w1f,w1g,w1h,wbM,w1i,w24,w5M]⟩,⟨[r3y,r1a,r6,r8,r3,r1,rl,rn,rc,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,w0q,w7L,w5Q,wgX,wj,wv,w0B,w0y,w04,wgY,wa,wf,wg,w0Y,wh,ww,w0J]⟩]
theorem Q7:WidePrice73.allOkay73 17 C43=true:=by decide +kernel
abbrev C44:_L:=[⟨[r3y,r02,r1p,r7,ru,r1,rl,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[11,0x2039b2108a56a4c825e800,0x55ef302c1b91b76b0fc000,0x28f26f4f065493f1b19bf00,0x6ed8447651466bf4fde6000,0x17b4fb54b945756aee84e9f,0x569980e674f9fd6291f9f00,0x15942fe393cce859d06df800,0xdd7ab7d44157175b0902800,0x10106590cb9ef43317671000,0xb896e950085cc54d860a400,0x1aad236b60177627343a108,0x392889a2dcf8d94ead4846,0xf9f8544e92904b57eb7ff8,0x772bcebe2e0d7ac9a89a700,0x8f00f802e3ac2e65c4bf00,0x1713fc2fd8676202007ad000,-0x6f2f18c480776717884a536]⟩,⟨[r3y,r1w,r8,r3,r6,r1,rl,rc,r02,r4,r7,rv,rL,rD,rK,rA,r0,rz],[125,0xbf0809a78042b04f04eac0,0xd0bb7102ae41bc7fdaa6e800,0x4176de1ba909b2cb76042780,0xe06058dd41175d224f421000,0x10d65b3ab7f2c93620acf1c9,0x3d8162d238e5e9c77638c900,0x8319ba11919357c42678bc00,wbN,0x33720de7784c67f4cc31b400,0xa4f7e03eda05769a4de93000,0x12f23d84fcf963ea63a36bb8,0x28986d63ab7c6027e0e354a,0xb18918f7cde9640e7170b48,0x5b44189f7a2ae290f2740600,0x6590b024f6101b2275ea900,0x1064031c29b2270ff79d0b000,-0x4ef7447fecb1e4dae52926da]⟩,⟨[r3y,r1k,re,ru,r8,r1,rl,r6,rn,r4,r9,rv,rL,rD,r7,rA,r0,rz],[3,w51,w3l,wbO,w1r,w07,w0m,w7S,w7I,w1q,w0R,wU,wP,wY,w7T,wZ,w0i,w3m]⟩,⟨[r3y,r1t,r8,r3,r6,r1,rl,rc,r02,r4,r7,rv,rL,rD,rK,rA,r0,rz],[65,wgW,0x6abff446623609a595553b00,0x2743d4b85d0bfc981ed2a8c0,0x7c6fb5006abcf03b737e7300,wgL,wgM,wgN,wgV,wgO,0x654e074fe46ea8cc6b273600,wgP,wgQ,wgR,0x2e9017a380c4114ed7929780,wgS,wgT,wgU]⟩,⟨[r3y,r1y,re,ru,r6,r1,rl,rn,r8,r4,r9,rv,rL,rD,r7,rA,r0,rz],[3,w7J,w3l,wbP,w7S,w07,w0m,w0B,w1r,w1q,w0R,wU,wP,wY,w7T,wZ,w0i,w3m]⟩,⟨[r3y,r0t,rk,r2,r1,rl,rc,r4,rg,rx,r02,rv,rL,rD,rn,r0B,r0,rz],[25,wbR,wbS,wbT,w7U,w7V,wbU,w7W,wbV,wbW,w7X,w7Y,w7Z,w80,wbX,w81,w82,wgZ]⟩,⟨[r3y,r09,r8,r4,r3,r1,rl,ru,r1v,r9,r6,rv,rL,rD,rK,rA,r0,rz],[15,wh0,0x1fe4e5855635a0e25f6e2700,0x15e7d05115aa35ba08a3d000,0xc3cd868dd41ad90841cab40,w25,w5R,0xc0ca768fdddaf31bfeab380,wbY,wh1,0x261f8f8c5a936a1c6659b780,w26,w1D,w1E,wh2,w1F,w5S,wh3]⟩,⟨[r3y,r09,r1K,r8,r3,r1,rl,rc,r6,r4,r7,rv,rL,rD,rK,rA,r0,rz],[15,wh0,wbY,0x1ae3f02cb888dcc01ed94a00,0x7d58f5c9b72f041a0614dc0,w25,w5R,wh1,0x1cb751277b17e8ab42097d00,w1U,0x1760c69c48684e568ee1aa00,w26,w1D,w1E,wh2,w1F,w5S,wh3]⟩,⟨[r3y,r1a,r3,r8,rn,r1,rl,rc,r6,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,w0q,wgX,w5Q,w0B,wj,wv,w0y,w7L,w04,wgY,wa,wf,wg,w0Y,wh,ww,w0J]⟩,⟨[r3y,r09,r1p,r7,ru,r1,rl,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[1,0x338f834daa243ad9d6400,0x784edd0a8cff33fc49400,0x7338a6ec9b10adff154500,0xb1576b28bb63353cca1400,wj,wv,0x20361c642bf95a8aaa52400,w2l,w0D,w0y,wa,wf,wg,w0Y,wh,ww,w0J]⟩,⟨[r3y,r1w,r6,r3,r8,r1,rl,rc,r09,r4,r7,rv,rL,rD,rK,rA,r0,rz],[95,wbY,0xab23e468724029408573f600,0x2d2586bf9fbab2285d86a580,0xaa4e467090b820c0c3602a00,0xccbdeef2fa4098f897932a3,0x2ebe7e4dd95292f3c03fa300,0x63a2e99278e09edcc1141400,wbN,0x27193dc465aab568204ebc00,0x7e9aaeba97e614d6a4af9c00,0xe662ec13b23efc69da528e8,0x1eda3ea7e8baaf7a77b702e,0x86ed506a694afa1f74ef418,0x4b32620781b598c6eab45b00,0x4d3085dea6871edcc004300,0xc74f81fa4cf137288fc79000,-0x3c039a75b3e35c028533c15e]⟩,⟨[r3y,r1k,r8,r7,ru,r1,rl,r6,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[3,w51,w1r,w7T,wbO,w07,w0m,w7S,w7I,w1q,w0R,wU,wP,wY,w3l,wZ,w0i,w3m]⟩,⟨[r3y,r1t,r6,r3,r8,r1,rl,rc,r09,r4,r7,rv,rL,rD,rK,rA,r0,rz],[25,0x112a51717de0f3b5836258,0x2fdc31ec77d283c818ba7b00,0xd81090ea25c16c61ab8bbe0,0x2cd13af5338ec540336a2600,w7U,w7V,0x1a385869e9ea44c0d47e8c00,0x3e8fa537ef9bf0ac689be0,w7W,0x26f6a059ce032d3aee22c600,w7Y,w7Z,w80,0x13c9e3e7072fc9e38121fd00,w81,w82,-0xfcb0db32f56c75efaa1d492]⟩,⟨[r3y,r1y,r8,re,ru,r1,rl,r6,rn,r4,r9,rv,rL,rD,r7,rA,r0,rz],[3,w7J,w1r,w3l,wbP,w07,w0m,w7S,w0B,w1q,w0R,wU,wP,wY,w7T,wZ,w0i,w3m]⟩,⟨[r3y,r0t,rk,r2,r1,rl,rc,r4,rg,rx,r09,rv,rL,rD,rn,r0B,r0,rz],[15,wbZ,wc0,wc1,w25,w5R,wc2,w1U,wc3,wc4,wc5,w26,w1D,w1E,wc6,w1F,w5S,wh4]⟩,⟨[r3y,r8,rk,r12,ru,r1,rl,r6,r7,rb,r0t,rv,rL,r19,rc,rA,r0,rz],[3,w7H,wh5,w1s,wh6,w07,w0m,wh7,wh8,w0x,wO,wU,wP,wY,w0R,wZ,w1V,wh9]⟩,⟨[r3y,r8,rk,r12,ru,r1,rl,r6,r7,rb,r0t,rv,rL,r19,rc,r0B,r0,rz],[3,w7H,wh5,w1s,wh6,w07,w0m,wh7,wh8,w0x,wO,wU,wP,wY,w0R,wZ,w1V,wh9]⟩,⟨[r3y,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,rv,r38,r0l,r0y,rl,r1L],[1,w2e,w2f,w0I,w2g,w2h,wj,ww,w2i,w2j,w2k,w0I,wa,wf,wg,wh,wv,w3k]⟩,⟨[r3y,r14,ru,rb,r12,r01,r1,rl,r3n,r6,r0I,r8,rv,r38,r0l,r7,r0y,r1L],[1,w2e,w2f,ww,w2g,w0I,wj,wv,w2j,w2i,w2h,w0I,wa,wf,wg,w2k,wh,w3k]⟩,⟨[r3y,r0t,rn,rk,rc,r4,r1,rl,r1H,rg,rx,rv,r38,r0l,r2,r0y,r0,r1L],[3,wO,w7A,w7B,w7C,w0x,w07,w0m,w7D,w7E,w7F,wU,wP,wY,w7G,wZ,w0i,wbG]⟩,⟨[r3y,r2x,r6,r7,re,r1,rl,ru,rn,r4,r9,rv,r38,r0l,r8,r0y,r0,r1L],[1,w0q,wbH,wbI,w0Y,wj,wv,wbJ,w0B,w0D,w0y,wa,wf,wg,w50,wh,ww,w0J]⟩,⟨[r3y,r00,rc,rk,r6,r1,rl,r2,r4,rg,rx,rv,r38,r0l,rn,r0y,r0,r1L],[1,w0q,w7P,w2D,w7M,wj,wv,wbQ,w04,w7N,w7O,wa,wf,wg,w1s,wh,ww,w0J]⟩,⟨[r3y,r2y,r4,rk,r8,r6,r1,rl,r0S,r7,r3,r9,rv,r38,r0l,r0y,r0,r1L],[1,w0q,w0D,w0Y,w5N,w5O,wj,wv,w2D,w7Q,w7R,w0y,wa,wf,wg,wh,ww,w0J]⟩,⟨[r3y,r02,r0t,rk,r2,r1,rl,rc,r4,rg,rx,rv,r38,r0l,rn,r0y,r0,r1L],[25,w7X,wbR,wbS,wbT,w7U,w7V,wbU,w7W,wbV,wbW,w7Y,w7Z,w80,wbX,w81,w82,wgZ]⟩,⟨[r3y,r09,r0t,rk,r2,r1,rl,rc,r4,rg,rx,rv,r38,r0l,rn,r0y,r0,r1L],[15,wc5,wbZ,wc0,wc1,w25,w5R,wc2,w1U,wc3,wc4,w26,w1D,w1E,wc6,w1F,w5S,wh4]⟩,⟨[r3y,r14,ru,r8,r12,r0I,r1,rl,rb,r3n,r7,r01,rv,r2V,r0l,r0y,r6,r1Z],[1,w2e,w2f,w0I,w2g,w2h,wj,wv,ww,w2j,w2k,w0I,wa,wf,wg,wh,w2i,wha]⟩,⟨[r3y,r14,ru,r0I,r12,r7,r1,rl,r3n,r6,r8,r01,rv,r2V,r0l,rb,r0y,r1Z],[1,w2e,w2f,w2h,w2g,w2k,wj,wv,w2j,w2i,w0I,w0I,wa,wf,wg,ww,wh,wha]⟩,⟨[r3y,r0t,rn,rk,rc,r4,r1,rl,r1H,rg,rx,rv,r2V,r0l,r2,r0y,r0,r1Z],[3,wO,w7A,w7B,w7C,w0x,w07,w0m,w7D,w7E,w7F,wU,wP,wY,w7G,wZ,w0i,0x3d1dac0a21b779925b70826]⟩,⟨[r3y,r2x,r6,r7,re,r1,rl,ru,rn,r4,r9,rv,r2V,r0l,r8,r0y,r0,r1Z],[1,w0q,wbH,wbI,w0Y,wj,wv,wbJ,w0B,w0D,w0y,wa,wf,wg,w50,wh,ww,w2E]⟩,⟨[r3y,r00,rc,rk,r6,r1,rl,r2,r4,rg,rx,rv,r2V,r0l,rn,r0y,r0,r1Z],[1,w0q,w7P,w2D,w7M,wj,wv,wbQ,w04,w7N,w7O,wa,wf,wg,w1s,wh,ww,w2E]⟩,⟨[r3y,r2y,r4,rk,r8,r6,r1,rl,r0S,r7,r3,r9,rv,r2V,r0l,r0y,r0,r1Z],[1,w0q,w0D,w0Y,w5N,w5O,wj,wv,w2D,w7Q,w7R,w0y,wa,wf,wg,wh,ww,w2E]⟩,⟨[r3y,r02,r0t,rk,r2,r1,rl,rc,r4,rg,rx,rv,r2V,r0l,rn,r0y,r0,r1Z],[25,w7X,wbR,wbS,wbT,w7U,w7V,wbU,w7W,wbV,wbW,w7Y,w7Z,w80,wbX,w81,w82,0xee6b04e161020ab05203092]⟩]
theorem Qc:WidePrice73.allOkay73 17 C44=true:=by decide +kernel
abbrev C45:_L:=[⟨[r3y,r09,r0t,rk,r2,r1,rl,rc,r4,rg,rx,rv,r2V,r0l,rn,r0y,r0,r1Z],[15,wc5,wbZ,wc0,wc1,w25,w5R,wc2,w1U,wc3,wc4,w26,w1D,w1E,wc6,w1F,w5S,0x954d4b48e5d5b13cf2213be]⟩,⟨[r3b,r2,r1c,rf,rj,r1,rl,r0b,r5,rb,rG,r7D,r6l,ri,r0G,r0,r0v],[1,0x3d97229601c406555653b00,w0A,0x3b7a9046b430590375dd800,0x2e4f0798c272cdc2be85000,wj,wv,w1p,wO,w04,wa,wf,wg,0xa684987fd631a15734b000,wh,w0u,0x2aba7298135aeb23257af0e]⟩,⟨[r3b,rd,r6Y,rf,r2,r1,rl,r1c,r5,ri,rb,rG,r7D,r17,r3,r0G,r0,r0v],[1,w0v,wc7,w3n,w3o,wj,w1j,w41,wO,w0A,w04,wa,wf,wg,w0v,wh,w0u,w42]⟩,⟨[r3b,rd,rz,r2,r1,rl,rf,r1c,r5,ri,rb,rG,r4P,r17,r3,r0G,r0,r0v],[1,w0v,w5T,w3o,wj,w1j,w3n,w41,wO,w0A,w04,wa,wf,wg,w0v,wh,w0u,w42]⟩,⟨[r3b,r5,rd,r1c,rf,r2,r1,rl,r0v,ri,rb,rh,r9k,r17,r3,r0G,r0,reb],[1,wO,w0v,w41,w3n,w3o,wj,w1j,w42,w0A,w04,wa,wf,wg,w0v,wh,w0u,wc7]⟩,⟨[r3b,r5,rd,r1c,rf,r2,r1,rl,r0v,ri,rb,rG,r9k,r17,r3,r0G,r0,r1Z],[1,wO,w0v,w41,w3n,w3o,wj,w1j,w42,w0A,w04,wa,wf,wg,w0v,wh,w0u,wc7]⟩,⟨[r3b,rd,rq,r2,r0z,rl,r3,rf,r5,r1n,ry,r7t,rY,r7P,r9l,r0Z,r0,r62],[1,w0v,w2m,0x173618cb7c02a4c2c7eab00,w2n,w1j,0x9fbfb1e6f7bdba0a7ea000,0x32f8d8f8241afa00f6e800,wO,w0D,w04,wh,wj,wg,wa,0x11e9f8ecac2d47d0d806000,ww,wf]⟩,⟨[r3b,rq,r5F,r3,rN,r2,r0z,rl,r7,r5,rb,rg,r7t,rY,r7P,r9l,r0Z,r62],[1,w2m,wc8,w1S,w0u,w5H,w2n,wv,0x4f4977381635bca865e000,wO,ww,whb,wh,wj,wg,wa,0x256bb8a1197b6771b7c3400,wf]⟩,⟨[r3b,rn0,rY,rd,r3,r0z,rl,r4l,ri,r2,r7,ry,rG,r0l,r0y,r5,r07,r0],[1,w41,wj,w0v,wc9,w2n,w1j,w5T,w27,w83,w0v,w04,wa,wf,wg,wO,wh,ww]⟩,⟨[r3b,r2,r5,rd,rU,rY,r0z,rl,rr,rg0,rf1,ry,rh,rD,rA,r0G,r0,r5s],[1,w83,wO,w0v,w27,wj,w2n,w1j,whc,w1S,wc9,w04,wa,wf,wg,wh,ww,w5T]⟩,⟨[r3b,rY,r8K,r5,rU,r2,r0z,rl,rr,r3,ry,rh,rD,rA,rd,r0G,r0,r5s],[1,wj,w41,wO,w27,w83,w2n,w1j,whc,wc9,w04,wa,wf,wg,w0v,wh,ww,w5T]⟩,⟨[r3b,rf,r5,r7,rcl,r0z,ra,rY,r7S,rd,rU,ry,rG,r19,r0B,r2R,r0,r42],[3,w2F,w0n,wca,whd,0x42b84aec56b5de88268d61f,w5U,w07,0xb48e3cea3ce4d19e08bb000,w0Z,wcb,w0x,wU,wP,wY,wZ,w0i,-0xcc8acc19d604748deaa626]⟩,⟨[r3b,r3,r2,r7S,rU,r0z,rl,rr,rY,r5,rcm,ry,rG,r19,r0B,r2R,r0,r42],[1,w1S,w40,w0A,w27,w2n,wv,w84,wj,wO,w1p,w04,wa,wf,wg,wh,ww,0x26502d338f68421d73369e]⟩,⟨[r3b,rkV,r7,rd,ri,r0z,rY,r2,r3,rl,ry,rG,r19,r0B,r5,r2R,r0,r42],[1,w41,w0v,w0v,w27,w2n,wj,w83,w1S,w1j,w04,wa,wf,wg,wO,wh,ww,w5T]⟩]
theorem Qu:WidePrice73.allOkay73 17 C45=true:=by decide +kernel
abbrev C46:_L:=[⟨[r3b,r2i,r1O,r3,rd,rX,r1,ra,r2,rp,r5,rb,r7,rG,r7D,r6l,r0G,r0,r0v],[15,0x20fa112544ffb4493462600,0x17384c35c772cbd5184c1000,w52,w53,w1W,w25,w54,w55,w3p,w1s,w1U,w2o,w26,w1D,w1E,w1F,w3q,w85]⟩,⟨[r3b,rd,r2i,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r7D,r17,r0G,r0,r0v],[5,w0Z,whe,w1t,w2G,w1t,w1e,w2H,w1X,w1X,w0B,w1T,w1W,w1f,w1g,w1h,w1i,w43,w3r]⟩,⟨[r3b,rd,rz,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r4P,r17,r0G,r0,r0v],[5,w0Z,w44,w1t,w2G,w1t,w1e,w2H,w1X,w1X,w0B,w1T,w1W,w1f,w1g,w1h,w1i,w43,w3r]⟩,⟨[r3b,r5,rd,r1O,rp,r7,r2,r1,ra,r3,r0v,rb,rg,rh,r9k,r17,r0G,r0,r1L],[5,w0B,w0Z,w1X,w1X,w1t,w1t,w1e,w2H,w2G,w3r,w1T,w1W,w1f,w1g,w1h,w1i,w43,whe]⟩,⟨[r3b,r0q,r1O,rp,rf,r2,r1q,rl,r67,rY,rj,rg,rb,rG,r9k,r17,r0G,r0,r1Z],[2,0x2af798160dc8dbb587e000,w2n,0x18ece7d0286e82936557cb5,0x72d8cbcd3ab8639e6cf934b,0x9540dc029ad66442da4394b,whf,0xfbed19e43d05c9d8ee7a00,0xbe6d805aaa2e150296f696,0x44f7383c49843e4e58c87a,0x49eb68ea4bbdde117c5acb5,0x7a71cc7bc1285cc8aec61f,w1S,0x4d9a959574a157b7ddc030,0xa64761d9c8a560e4e0d24,w45,0x1a002d17cc4dd9e3f53a00,0x35f754f483cc4c0aecf5800,0xe1b85680dc2b6c660d8e30]⟩,⟨[r3b,r1q,r0q,rf,rp,rj,r67,r33,rl,rb,rY,ri,r2,rG,r2Q,r17,r0G,r0,rbc],[1,wcc,wO,whg,wO,whh,whi,w2n,wv,w04,wj,whj,whk,wa,wf,wg,wh,w0u,whl]⟩,⟨[r3b,r1q,r0q,rf,rp,rj,r67,r33,rl,ri,rY,r2,rb,rG,r4P,r17,r0G,r0,r3W],[1,wcc,wO,whg,wO,whh,whi,w2n,wv,whj,wj,whk,w04,wa,wf,wg,wh,w0u,whl]⟩,⟨[r3b,rd,rq,r2,rT,r1,rl,rf,r5,ri,rb,rf2,rbF,r0y,r79,r3,r0G,r0,r0v],[1,w0v,w2m,w3o,w86,wj,w1j,w3n,wO,w0A,w04,whm,wf,wg,wa,w0v,wh,w0u,w42]⟩,⟨[r3b,rd,rq,r2,r1,rl,rf,r5,ri,rb,r9m,rf3,r0v,r0B,rT,r3,r07,r0,r9A],[1,w0v,w2m,w3o,wj,w1j,w3n,wO,w0A,w04,wf,w86,w42,wg,w86,w0v,wh,w0u,wa]⟩,⟨[r3b,rd,rq,r2,red,r1,rl,rf,r5,ri,rb,r0v,rT,r0B,r79,r3,r07,r0,r62],[1,w0v,w2m,w3o,whm,wj,w1j,w3n,wO,w0A,w04,w42,w86,wg,wa,w0v,wh,w0u,wf]⟩,⟨[r3b,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0v,rm,r5,rh,rhf,r17,r07,r0,r1L],[3,w0Z,0xb6e52da6a35804548167800,w0x,w0A,w2F,w0Z,w07,w5U,w4Z,whn,who,w0n,wU,wP,wY,wZ,w1V,wcd]⟩,⟨[r3b,rf,rm,r1E,rl,r6h,r1,rcj,re,r0v,r5,rp,ry,rG,r0l,r0y,r07,r0,r4l],[3,w27,-0x35f411facb7b76acedc2800,0x738bbf87b216a7563dc800,0x92cc27c6f75b6018ea2700,0x1281479e709d48dd1113b100,w07,0x65c069767dc36bf0dff4800,0x574ef18587809706183b800,0x22b8abc3995ca8fa5ca4d2a,w0n,w27,w0x,wU,wP,wY,wZ,w0i,0x12ddddfa3efa0f736813bda]⟩,⟨[r3b,r8A,rm,r2,r3G,r0z,rl,r4l,r5,rf,ry,r3,rG,r0l,r0y,rU,r07,r0,rY],[1,w0Z,w1p,0x80b6bd3ebefd0842fb6eb00,w1p,0x448c75e78a04c29acb5ecb5,wv,-0x364de1fdf57d596809d362,wO,w84,w04,w1p,wa,wf,wg,w27,wh,ww,wj]⟩,⟨[r3b,r4l,r9s,rd,rf,r1,ra,rm,r0v,r5,r2,ry,rG,r0l,r0y,r3,r07,r0,rU],[5,w44,w1X,w0Z,0x1df2ed54f3a404964980800,w1e,w2H,w46,w3r,w0B,w1X,w1T,w1f,w1g,w1h,wce,w1i,w24,wcf]⟩,⟨[r3b,r0v,rm,rn1,r3w,ri,r1,ra,r4l,rd,r2,r7,ry,rG,r0l,r0y,r5,r07,r0],[5,0xccb943535338a51b7bc8b46,-0xa35985d352478b87fcf4800,w2G,0xa35985d352478b87fcf4800,wcf,w1e,0x35ad518f6943f2706327f00,0x1d8cd82e2caf410ca123716,0x5d0a5d9b12ccd9fa486b000,0x3661646ab432436d6761000,0x10063e36e65146582455f800,w1T,w1f,w1g,w1h,w0B,w1i,w24]⟩,⟨[r3b,rN,rm,rb,rd,r3,r2,r1,ra,rg,r0v,r5,r7,rG,r0l,r0y,r07,rp,r4l],[5,w43,w46,w24,w0Z,w2G,w1t,w1e,w2H,wcg,w3r,w0B,w1t,w1f,w1g,w1h,w1i,w1X,w44]⟩,⟨[r3b,rm,r0q,r8K,ri,r2,r0z,rl,r0w,rf,rY,ry,rh,rD,rA,r28,r0G,r0,r5s],[1,wcc,wO,0x6ab993fae9acd80b05fe800,w27,0x8a70e1843be7aa7ba03b300,whf,wv,-0x6215559d2a9f43480a53800,0x793cd9698bd8aa296996000,wj,w04,wa,wf,wg,0x25eca013f5f67267c5f7800,wh,ww,-0x61457a140346351d91b362]⟩,⟨[r3b,rd,r7,r5,r0d,rbJ,rf,r1,r0v,ra,r3w,rm,ry,rh,rD,rA,r0G,r0,r5s],[3,w0Z,wca,w0n,wcb,w0Z,w2F,w07,whn,w5U,0x5a471e751e7268cf045d800,who,w0x,wU,wP,wY,wZ,w0i,0x9c91adbaa3c52eae26cfda]⟩,⟨[r3b,r3,rcW,r0I,r3w,ri,r1,rl,r5,r0v,rm,ry,rh,rD,rA,r2,r0G,r0,r5s],[1,w1S,0x27ef6a769087a75cc889400,0xb93c1e6309cb370afa1400,w0y,w84,wj,wv,wO,0x92aa543b4be6a2c52ed70e,-0x10c7e6aa2f4e407b6946c00,0x1229863d297b79110b4d800,wa,wf,wg,w40,wh,ww,0x696fc7dc4ca1440b18519e]⟩,⟨[r3b,ra,rm,rd,r3,r2,r1,rN,r5,r0v,rb,rg,r7,rh,rD,rA,r0G,rp,r5s],[5,w2H,w46,w0Z,w2G,w1t,w1e,w43,w0B,w3r,w24,wcg,w1t,w1f,w1g,w1h,w1i,w1X,w44]⟩,⟨[r3b,r7,rd,rcn,rX,rm,r1,ra,r5,r0v,rf,rp,ry,rG,r19,r0B,r2R,r0,r42],[3,0xc410b65495158f9538c0000,w0Z,wch,0x7b6a9d5fef27ab510b8a000,whp,w07,w5U,w0n,whq,w2F,w27,w0x,wU,wP,wY,wZ,w0i,wcd]⟩,⟨[r3b,rf,rm,r2,rd,r28,r5,r1,r0w,ra,r0v,rU,ry,rG,r19,r0B,r2R,r0,r42],[5,w2G,w46,wch,w0Z,w46,w0B,w1e,-0x23e6be10c50fb3ad4b3a000,w2H,w3r,wcf,w1T,w1f,w1g,w1h,w1i,w24,w44]⟩,⟨[r3b,rm,rd,r3w,r7,r1,rkW,rf,r0v,ra,r0d,ry,rG,r19,r0B,r5,r2R,r0,r42],[3,whp,w0Z,whd,wca,w07,wch,w2F,whq,w5U,wcb,w0x,wU,wP,wY,w0n,wZ,w0i,wcd]⟩,⟨[r3b,rd,r2,rb,r3,rm,r1,ra,r5,r0v,rN,rg,r7,rG,r19,r0B,r2R,rp,r42],[5,w0Z,w1t,w24,w2G,w46,w1e,w2H,w0B,w3r,w43,wcg,w1t,w1f,w1g,w1h,w1i,w1X,w44]⟩,⟨[r3b,r1C,rY,rm,rf,rb,r0z,rl,rE,r3,rH,r0I,rp,rh,r2Q,r1d,r07,r7,r2a],[3,w0n,w07,w87,w88,w0i,w1Y,w0m,w89,w8a,w2l,w8b,w2l,wU,wP,wY,wZ,w8c,wci]⟩,⟨[r3b,rp,r4O,rcX,rX,rm,r1,rl,r0v,ree,re,r4,r7,rh,r2Q,r1d,r07,r0,r2a],[3,w0A,0x1171f18d138668deed941000,0x255c0cbac4605bd9fd88b800,0x1c737d8e8ee846642c22d000,-0xd1a88d6c14ba594abb79800,w07,w0m,0x15a21a2a62bda6e35f812d2a,w0n,0x17dc2875248905c5f7baf700,w0x,0x1e4c8e00bcad911fa6c04700,wU,wP,wY,wZ,w0i,-0xa2e9a5f9e0780c381d7a26]⟩,⟨[r3b,r13,rm,r2,r4O,rf,r0z,rl,r1Q,rY,r4,r9,rh,r2Q,r1d,r6M,r07,r0,r2a],[1,w0q,0x1c5c794ecdff294398b4c00,0x491496f1d1cb176c46f9500,0x92538d4d1620ae2866e200,0x3cbda0f9e031683662ba600,0x4ef660ec6390475f3e434b5,wv,w7X,wj,w0D,w0y,wa,wf,wg,0x29c83758d625833d5391400,wh,ww,w0J]⟩,⟨[r3b,r29,rY,rX,rE,r0z,rl,rj,r40,rr,r4,r9,rh,r2Q,r1d,rm,r07,r0,r2a],[1,w0q,wj,w5Q,wcj,w47,wv,wck,wcl,wcm,w0D,w0y,wa,wf,wg,w5P,wh,ww,w0J]⟩,⟨[r3b,r0K,r7,rY,rm,rE,r0L,r0z,rl,r3,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[3,w0n,w3s,w07,w3t,w3u,w1r,w1Y,w0m,w3v,w1q,w0R,wU,wP,wY,w3w,wZ,w0i,wci]⟩,⟨[r3b,r0K,r3,r7,r0L,rm,r0z,rl,rY,rE,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[3,w0n,w3v,w3s,w1r,w3t,w1Y,w0m,w07,w3u,w1q,w0R,wU,wP,wY,w3w,wZ,w0i,wci]⟩,⟨[r3b,r1C,rY,rm,rf,rb,r0z,rl,rE,r3,rH,r0I,rp,rG,r6F,r17,r0G,r7,r3W],[3,w0n,w07,w87,w88,w0i,w1Y,w0m,w89,w8a,w2l,w8b,w2l,wU,wP,wY,wZ,w8c,w2I]⟩,⟨[r3b,r13,rm,r7,r1Q,rE,r3,r0z,rl,rY,r4,r9,rG,r6F,r17,rH,r0G,r0,r3W],[1,w0q,wcn,wco,wcp,wcq,wcr,w47,wv,wj,w0D,w0y,wa,wf,wg,wcs,wh,ww,w2E]⟩]
theorem Qd:WidePrice73.allOkay73 18 C46=true:=by decide +kernel
abbrev C47:_L:=[⟨[r3b,r29,rY,rX,rE,r0z,rl,rj,r40,rr,r4,r9,rG,r6F,r17,rm,r0G,r0,r3W],[1,w0q,wj,w5Q,wcj,w47,wv,wck,wcl,wcm,w0D,w0y,wa,wf,wg,w5P,wh,ww,w2E]⟩,⟨[r3b,r0K,r7,r3,rm,rE,r0z,rl,r0L,rY,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[3,w0n,w3s,w3v,w3t,w3u,w1Y,w0m,w1r,w07,w1q,w0R,wU,wP,wY,w3w,wZ,w0i,w2I]⟩,⟨[r3b,r0K,r7,rY,r0L,r3,r0z,rl,rm,rE,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[3,w0n,w3s,w07,w1r,w3v,w1Y,w0m,w3t,w3u,w1q,w0R,wU,wP,wY,w3w,wZ,w0i,w2I]⟩,⟨[r3b,r1C,rY,r0I,rf,rm,r0z,rl,rb,r3,rH,rE,rp,rG,r4P,r17,r0G,r7,r4T],[3,w0n,w07,w8b,w88,w87,w1Y,w0m,w0i,w8a,w2l,w89,w2l,wU,wP,wY,wZ,w8c,w2I]⟩,⟨[r3b,r13,rm,rH,r1Q,rE,r3,r0z,rl,rY,r7,r4,r9,rG,r4P,r17,r0G,r0,r4T],[1,w0q,wcn,wcs,wcp,wcq,wcr,w47,wv,wj,wco,w0D,w0y,wa,wf,wg,wh,ww,w2E]⟩,⟨[r3b,r29,rj,rY,rX,r0z,rl,rE,r40,rr,r4,r9,rG,r4P,r17,rm,r0G,r0,r4T],[1,w0q,wck,wj,w5Q,w47,wv,wcj,wcl,wcm,w0D,w0y,wa,wf,wg,w5P,wh,ww,w2E]⟩,⟨[r3b,r0K,rE,r3,rm,r0L,r0z,rl,r7,rY,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[3,w0n,w3u,w3v,w3t,w1r,w1Y,w0m,w3s,w07,w1q,w0R,wU,wP,wY,w3w,wZ,w0i,w2I]⟩,⟨[r3b,r0K,r7,rY,r0L,r3,r0z,rl,rm,rE,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[3,w0n,w3s,w07,w1r,w3v,w1Y,w0m,w3t,w3u,w1q,w0R,wU,wP,wY,w3w,wZ,w0i,w2I]⟩,⟨[r3b,rp,rm,r1E,r0f,r2,rfT,ra,r3,rd,r5,rb,r7,rG,rD,rA,r07,r0,r5a],[15,w3p,whr,w1W,-0x2053e25c4275fd34b99df93,w2o,whs,wht,whu,wce,w1s,w1U,w2o,w26,w1D,w1E,w1F,w3q,-0x19970101b3ccc21fa48bf165]⟩,⟨[r3b,rd,r2,rp,r0f,rm,r3,ra,r5,r5a,r7,rb,rg,rh,rD,rA,r07,r0,rfU],[5,w0Z,w1t,w1X,-0xac6a0c96b7ca9bc3ddf531,w46,w2G,w2H,w0B,-0x887ab00914440b536d95077,w1t,w1T,w1W,w1f,w1g,w1h,w1i,w43,w44]⟩,⟨[r3b,r1C,r0f,r7,r0I,r3,rE,rH,rl,rf,r5a,rb,rp,rG,rD,rA,r07,rm,r5J],[3,w0n,wct,w8c,w8b,w8a,w89,w2l,w0m,w88,w1Y,w0i,w2l,wU,wP,wY,wZ,w87,w2I]⟩,⟨[r3b,r13,r3,r7,r0f,rE,rm,r1Q,rl,r5a,r4,r9,rG,rD,rA,rH,r07,r0,r5J],[1,w0q,wcr,wco,w5V,wcq,wcn,wcp,wv,w47,w0D,w0y,wa,wf,wg,wcs,wh,ww,w2E]⟩,⟨[r3b,r29,r0f,r5a,r5u,rH,r9,rl,rf,rj,ri,r4,rG,rD,rA,rm,r07,r0,r5J],[1,w0q,w5V,w47,0xa92e0a4fc625a9717b5000,0x1147eeeb9261523c7556800,0x1004bd911ac8ad854510a80,wv,w0Y,0x533a08b016d11c61401d00,0x1865232290b25ec486c300,0x169a81e813a77325a0bce80,wa,wf,wg,-0x6b6afc3722762545d3b000,wh,ww,w2E]⟩,⟨[r3b,r0K,rE,r7,rm,r0L,r5a,rl,r0f,rf,r3,r4,r9,rG,rD,rA,r07,r0,r5J],[3,w0n,w3u,w3s,w3t,w1r,w1Y,w0m,wct,w3w,w3v,w1q,w0R,wU,wP,wY,wZ,w0i,w2I]⟩,⟨[r3b,r0K,r0f,r3,r0L,rf,rm,r5a,rl,r7,rE,r4,r9,rG,rD,rA,r07,r0,r5J],[3,w0n,wct,w3v,w1r,w3w,w3t,w1Y,w0m,w3s,w3u,w1q,w0R,wU,wP,wY,wZ,w0i,w2I]⟩,⟨[r3b,rp,r1Y,r1E,rfV,r2,rm,ra,r3,rd,r5,rb,r7,rG,rD,rA,r07,r0,r7Q],[15,w3p,w1e,w1W,whs,w2o,whr,wht,whu,wce,w1s,w1U,w2o,w26,w1D,w1E,w1F,w3q,-0x18ea96f51d14f783e0adfc34]⟩,⟨[r3b,r5,r1Y,r2,rp,r3,rm,rH,rl,r7,rX,rb,rd,rh,rD,rA,r07,r0,r7Q],[3,w0n,wj,0x59d31923487dc597a485a3c,w0A,w2F,-0x258f3a86f821c6c97834b10,0x2dee27ae67a0f6d88aee62c,0x34105ae29a9896552ac2b4,0x5914b19ed8a2092a518a9e0,0x3ff6d32998545d2a5a7310,w0x,0x145d34bf3c0f018703af44c,wU,wP,wY,wZ,w1V,-0x63e705fb7418d185715bc4]⟩,⟨[r3b,rfW,r7Q,rj,rE,rf,rm,r0q,rl,r7,rY,rH,rp,rb,rG,rD,rA,r07,r0],[3,0x123d06e3c09d29f58b51a26,0x58df4ff269b88612c7d761f,0xb93ab5ef2fc60b93748700,0x289c199556d300231e75800,0x5fb995403052d7378084700,0x5c4bb5adb727540b8d90000,w0n,w0m,0x15a658696a505df6bbe6700,w07,0x198160d03c06d7c4c913800,w0A,w0x,wU,wP,wY,wZ,w1V]⟩,⟨[r3b,rp,rm,r3,rH,raa,rE,rl,r2,rd,r5,rb,rg,rG,rD,rA,r07,r0,rbG],[7,0x76aa3d80be5bea2a6ae0e20,-0x19961eaf4c349b2d73af130,0x7b3771b217913e6eab26c50,0x2d1e480b505d60a5f4b5b1c,0xf16144d3014eda1236bdab,0x1f06b4f07b626fa9a7bb450,0x797b7ebb68b95ec6b91ba4,0xb29085b72dc3080d82d1e3c,0x2f8425be36cdae3b0898f5c,0x9662944d303f00fb5b9000,0x2e185e60ce17676281b5c00,0x79101b33a4cc37bf7ec4260,0x10f9d0b8b1834b3038820a8,0x245f9d67a3e42d32112dfe,0x9f126432002d4737f2f458,0x5b009dd34b107a9dda4b00,0xbce1a957cd4b0a263d5b400,0x482f8abe0e0557808ead02]⟩]
theorem Qp:WidePrice73.allOkay73 18 C47=true:=by decide +kernel
abbrev C48:_L:=[⟨[r3b,rq,r3,rd,rX,r10,r1,ra,r7,r2,r5,rp,rb,rf4,rbF,r0y,r7E,r0G,r0,r0v],[15,w5W,w52,w53,w1W,w8d,w25,w54,w2o,w55,w1s,w3p,w1U,whv,w1D,w1E,w26,w1F,w3q,w85]⟩,⟨[r3b,rq,r3,rd,rX,r1,ra,r7,r2,r5,rp,rb,r9m,rf5,r0v,r0B,r10,r07,r0,r9A],[15,w5W,w52,w53,w1W,w25,w54,w2o,w55,w1s,w3p,w1U,w1D,w8d,w85,w1E,w8d,w1F,w3q,w26]⟩,⟨[r3b,rq,r3,rd,rX,rf6,r1,ra,r7,r2,r5,rp,rb,r0v,r10,r0B,r7E,r07,r0,r62],[15,w5W,w52,w53,w1W,whv,w25,w54,w2o,w55,w1s,w3p,w1U,w85,w8d,w1E,w26,w1F,w3q,w1D]⟩,⟨[r3b,rq,rx,rd,rf,r10,r0z,ra,r0b,r2,r5,rp,rb,r7t,rY,r7P,r7E,r8,r0,r62],[1,whw,whx,why,whz,wa,0x2d6c8e96a699eea1569bf5,whA,whB,0x382bfb2dd146b7647213d40,wO,whC,w04,wh,wj,wg,wa,0xe782b9ad5be611d1da8a20,w0u,wf]⟩]
theorem QV:WidePrice73.allOkay73 19 C48=true:=by decide +kernel
abbrev C49:_L:=[⟨[r3b,rd,rq,r2,rT,rf,rl,rY,r5,ri,rb,rhh,r81,r7F,r79,r5Y,r3,r7G,r1I,r0,r2I],[1,w0v,w2m,w3o,0x10d337633eed16c3f766e7a,w3n,w1j,wj,wO,w0A,w04,wg,0xe6662b693480c063878e62,wf,wa,wP,w0v,wh,w45,w0u,w8e]⟩,⟨[r3b,rq,r2v,r3,rr,r5F,rl,r8,r2,r5,ry,r0f,r4L,r1n,r7g,r1I,r56,rT,r0,r2I],[1,w2m,wa,w1S,w84,wc8,wv,0x66cd8789ace40f144a50f4,0x4ad7f7b2d8307c83fe57f4,wO,w04,w5V,wg,w0D,wf,wP,wh,w45,ww,w8e]⟩,⟨[r3b,rd,r2v,ri,rq,rl,r2,rf,r5,r0w,ry,r0f,r4L,r0Z,r7g,r1I,r56,rT,r0,r2I],[1,w0v,wa,w27,w2m,w1j,0x30ee89c3bd2b661a869c7f4,w1S,wO,-0x58303cd4632fb3465f5f9e8,w04,w5V,wg,0x21a66ec67dda2d87eecdcf4,wf,wP,wh,w45,ww,w8e]⟩,⟨[r3b,rq,r2v,r3,rN,r2,r5F,rl,rf,r5,rb,rg,r0f,r4L,r0Z,r7g,r1I,r56,rT,r2I],[1,w2m,wa,0x2ddb5d2c620a641e1601e8,w0u,0x2658fd57814cf2e2dad0e0c,wc8,wv,0xa4dd2db2b9ce4fed5f8618,wO,ww,whb,w5V,wg,0x1dca8379c2fb470d09980f4,wf,wP,wh,w45,w8e]⟩,⟨[r3b,rd,r2v,r2,r1Y,rl,r3,rf,r5,r1n,rb,rq,r4L,r0Z,r7g,r1I,r56,rT,r0,r7Q],[3,w1p,wU,0x48c49cd38cebfe954f3ce24,wj,0x76b6a1047f240af718f00,0x17af4c791cab724808c45b8,0xfd34d90b88d2f7a1d45248,w0n,w0R,w0x,0x5949e1a4a54cab4b726768,wY,0x329b9854eba3c72590952dc,wP,w5X,wZ,w5Y,w1V,-0x6013255d9bb42c66ed790c]⟩,⟨[r3b,rd,r2v,r2,raa,rl,r3,rf,r5,r1n,rb,rq,r4L,r0Z,r7g,r1I,r56,rT,r0,rbG],[1,w0v,wa,0x1841899bd9a3ff871a69a0c,wj,w1j,0x7e5197db439261802ec1e8,0x5466f303d846528b46c618,wO,w0y,w04,w2m,wg,0x10de881c4e8bed0c85870f4,wf,wP,wh,w45,w0u,0x9094f0b1b654f5d86e586]⟩]
theorem QL:WidePrice73.allOkay73 20 C49=true:=by decide +kernel
abbrev C50:_L:=[⟨[r3b,rq,r3,rd,rX,r10,r2,ra,r7,rY,r5,rp,rb,r7H,rh,r6G,r7E,rb7,rhi,r6b,r0,r2I],[15,w5W,w52,w53,w1W,wcu,w55,w54,w2o,w25,w1s,w3p,w1U,w1E,whD,w1D,wcu,whE,w1F,0x2a9bc88d649e69eefc81730,w3q,0x19970101b3ccc21fa48bf165]⟩,⟨[r3b,rY,rq,rT,r2g,r1D,rd,ra,r3,r7,r2,rb,rbH,r5,r8,r4Q,rbI,r0g,r56,r5r,r0,r2I],[3,w07,wcv,w5X,wcw,wU,wcx,wcy,w2F,wcz,whF,w0x,wP,w0n,whG,wU,wY,w0A,wZ,w5Y,w1V,wcA]⟩,⟨[r3b,rY,rq,rT,rf,r1D,rd,ra,r3,rg,r2,rb,r4L,r5,r4Q,r8,r6G,r0g,r56,r5r,r0,r2I],[3,w07,wcB,w5Y,whH,wU,wcC,wcD,whI,whJ,0x5ea8c4a3c1dad26a355a4f0,w0x,wY,w0n,wU,whK,wP,whL,wZ,w5X,w1V,wcE]⟩,⟨[r3b,rY,rq,rT,rf,r1D,rd,ra,rx,r0b,r2,rb,r4L,r5,r8,r6G,r7e,r0g,r56,r4Q,r0,r2I],[1,wj,whw,w45,whz,wa,why,whA,whx,whB,0x308ac6067ac696ffc3e8a34,w04,wg,wO,0x6d6f6737f3e40b86f7d714,wf,wP,whC,wh,wa,w0u,0xc6ba1654296a1df46eca23]⟩,⟨[r3b,rY,rq,rT,r2g,r1D,rd,ra,rb,r7,r2,r3,r5,r4Q,r6G,r7H,r5r,r0g,r7G,r79,r0,r2I],[21,0x2d423ce7903ec8e36a43901,0x180a993d5d712ab864d62d08,whM,0x11b77445e1fda2a202f21dc8,0x6d23afe0e15812cbd296384,0x14ee13b258ff26074407c498,0xa98da227c7e693fde3fc398,0x8a491b226a4636278521400,0x6ad7abf044f89785a37d260,0x1893040064b58549976b6130,0x114923644d48c6c4f0a42800,0x1c327bce790bd02f212b000,0x317cca4e21471816d77a974,0x6d1ed836ebac87963389fa,0x1dd372c960087d5a7d8dd08,0x1475c88a4c30596c29a9dee,0xeaee9d4e964786bfc1de800,0x11101d979e1316fd98ee100,whM,0x236a4fc0767e11e72b811c00,0x23f845652da5571ee1c512c7]⟩,⟨[r3b,rY,rq,rT,r2g,r1D,rd,ra,r3,r7,r2,rb,r6G,r5,r81,r4Q,r7H,r0g,r7G,r7e,r0,r2I],[3,w07,wcv,whN,wcw,whO,wcx,wcy,w2F,wcz,0x30ec8efb6efb42f68e0e740,w0x,wP,w0n,whN,wU,wY,w0A,wZ,w5X,w1V,wcA]⟩,⟨[r3b,rY,rq,rT,rf,r1D,rd,ra,r3,rg,r2,rb,rbI,r5,r4Q,r81,r7F,r0g,r7G,r7e,r0,r2I],[3,w07,wcB,whP,whH,whQ,wcC,wcD,whI,whJ,0x37d9f0d48ea6b19819fa3e8,w0x,wY,w0n,wU,whP,wP,whL,wZ,w5Y,w1V,wcE]⟩,⟨[r3b,r2v,r3,r79,r2g,raG,r2,ra,r7,rY,r5,r0g,rb,rd,r7F,r4L,r1D,r98,rq,r0,r2I],[15,whD,w52,wcu,w1W,0x4e43eabd79a8a650436dc56,w55,w54,w2o,w25,w1s,w3p,w1U,w53,w1D,w1E,whE,w1F,w5W,w3q,0x19c515fd32351b4edecd626d]⟩,⟨[r3b,rY,r8,rT,r2g,r1D,rd,ra,rb,r4Q,r2,r3,r7,r5,rbH,r7H,r0g,r98,rq,r0,r2I],[3,w07,whG,w5X,wcw,whO,wcx,wcy,w0x,wU,whF,w2F,wcz,w0n,wP,wY,w0A,wZ,wcv,w1V,wcA]⟩,⟨[r3b,rY,r8,rT,r2g,r1D,rd,ra,r3,r4Q,r2,rb,rf,r5,r7F,r4L,r0g,r98,rq,r0,r2I],[3,w07,whK,w5Y,0x73b2fa4fd3ba0be38695a8,whQ,wcC,wcD,0xa6be51ac92091e51e1b4e0,wU,0x65e3f448bf1673286dc3a98,w0x,0x1d16b4ef0c180fdd07ee320,w0n,wP,wY,w0A,wZ,wcB,w1V,wcE]⟩]
theorem QA:WidePrice73.allOkay73 21 C50=true:=by decide +kernel
abbrev C51:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩,⟨[rbC,roh],[1,1]⟩,⟨[rwj,roh],[1,1]⟩,⟨[rrv,rrw],[1,1]⟩]
theorem QC:WidePrice73.allOkay73 1 C51=true:=by decide +kernel
abbrev C52:_L:=[⟨[r5X,rwk,rjP],[1,1,4]⟩,⟨[r5X,rwl,rjP],[1,1,4]⟩,⟨[r5X,rwm,rjP],[1,1,4]⟩,⟨[r76,ra,r1o],[1,2,1]⟩,⟨[r76,r1o,ra],[1,1,2]⟩]
theorem QR:WidePrice73.allOkay73 2 C52=true:=by decide +kernel
abbrev C53:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩]
theorem QY:WidePrice73.allOkay73 3 C53=true:=by decide +kernel
abbrev C54:_L:=[⟨[r6j,rqT,rg,rb5,rBu],[4,4,4,4,1]⟩,⟨[r6j,r1r,rvO,rc9,rBv],[4,4,4,4,1]⟩,⟨[r75,r4D,r5q,rc4,r94,rfQ,rii],[10,-6,-6,2,12,10,1]⟩]
theorem Q06:WidePrice73.allOkay73 6 C54=true:=by decide +kernel
abbrev C55:_L:=[⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rij,r94],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rik,r3,r6o,r6w,r6x,rcQ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r5m,ra,r7L,ril,r3,rim,r7,rcQ,rin],[6,14,2,10,6,-6,2,12,1]⟩,⟨[r5m,ra,r7L,rg,r8Q,rfR,r7,rio,reL],[6,14,2,6,-6,12,2,10,1]⟩]
theorem QZ:WidePrice73.allOkay73 8 C55=true:=by decide +kernel
abbrev C56:_L:=[⟨[r75,r4D,rsM,rcf,rg,r2O,r94,rfQ,ra7,rsN],[10,-6,2,6,14,2,12,10,6,1]⟩,⟨[r2,r4D,rfv,rcf,rkC,riq,rkD,rg,r94,rkE],[2,-6,2,6,6,16,6,14,12,1]⟩]
theorem Q0b:WidePrice73.allOkay73 9 C56=true:=by decide +kernel
abbrev C57:_L:=[⟨[r4J,r0F,r3M,r2,r6,r1,rP,rc,r5,ry,ro,rh,rF,r0],[1,whR,wcF,0x9d4d0b41b68c701e3b3ea7044673420197ddc020,wB,wW,0xa28d84fb9371cb98345a5e5d94194474c5182f0,whS,w0j,0x59c06ac137e87fd43d5ff735057a2a4e7f06bc50,wQ,wL,wR,w03]⟩,⟨[r4J,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,rN],[1,whR,wcF,wB,whS,wW,0xc5636b2df284b856c34b81f78c635f96f8a2b740,w0j,w03,0x12a999a79313b7da566e7b6151d75631602b2f440,wQ,wL,wR,w00]⟩,⟨[r4J,r1e,ru,rk,r9,r1,ri,re,r6,rb,rW,r0C,r6D,rc,r50],[3,w0j,w8f,w8f,whT,wS,whU,whV,whW,w0o,wJ,wG,wH,w56,-0x833fe38c4c8fb80cfc6215090d10e8a3025446b2]⟩,⟨[r4J,r1e,ru,rk,r9,r1,ri,re,r6,rb,rW,r0C,r6K,rc,r8b],[3,w0j,w8f,w8f,whT,wS,whU,whV,whW,w0o,wJ,wG,wH,w56,0x833fe38c4c8fb80cfc6215090d10e8a3025446b2]⟩,⟨[r4J,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r0c,r1T,r0J,r0,rb6],[3,wcG,w0E,wS,whX,w57,w08,whY,wF,wJ,wG,wH,wB,wF,wcH]⟩,⟨[r4J,r4,raR,rr,r1,ra,rd,r2,r5,r9,rW,r0C,r1T,rj,r0,rwn],[3,w5Z,w2J,w48,wS,wB,wB,w60,w08,w49,wJ,wG,wH,w57,w0o,whZ]⟩,⟨[r4J,rU,raR,rr,r1,ra,rd,r2,r5,rb,rW,r0C,r1T,rj,r0,rwn],[3,w0E,w2J,w48,wS,wB,wB,w60,w08,wF,wJ,wG,wH,w57,wF,whZ]⟩,⟨[r4J,rk,r4,r2,r1,ra,rd,r5,ri,r2O,rW,r0C,r1T,r0w,r0,rb6],[1,w58,w00,0x7fae3062d8985c9ec9f1f83c29e1441329fe7680,wW,wi0,wi0,w0j,w0H,w8g,wQ,wL,wR,-0x25787ea8e4773b0a425ccfe87b9895aba40b8bc00,w03,wi1]⟩,⟨[r4J,rk,r2,r1,r0J,ri7,r5,r0w,r4,ri,rW,r0C,r1T,r0,rb6],[1,w58,w1k,wW,wB,w0H,w0j,-0x17bf0b51f9baa68c32300352a68a4e887e1e64c40,w00,w0H,wQ,wL,wR,w03,wi1]⟩,⟨[r4J,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r0C,r1T,r0J,r0,rdw],[3,wcG,w0E,wS,whX,w57,w08,whY,wF,wJ,wG,wH,wB,wF,wcH]⟩]
theorem QB:WidePrice73.allOkay73 15 C57=true:=by decide +kernel
abbrev C58:_L:=[⟨[r4J,r7,rk,r7V,ru,r1,r5o,re,r5,r0d,rb,rW,r0C,r0m,r0,rZ],[1,0xfa47466e7ab5fb0dbe3341ebd912318147edadda0,0xbdf85a8fcdd5346191801a9534527443f0f32620,w4a,0x49a20cb01d2def7d61e19a4b9205676269ba61d00,wW,w4a,0x10edd7370dad0d9cad67674cc98a79c3600d168540,w0j,w0H,w00,wQ,wL,wR,w00,-0xf21daf903d1f3799f219a9a08db8dc0063249a26]⟩,⟨[r4J,r7U,ru,r7,r7V,r8,r1,r6,re,rb,rc,rW,r0C,r0m,r8M,rZ],[9,0x27cbc938bf58b18d5d0d28a7961c4b03995a9cb0,0x4aa41bf07ee29643a39610ca3cb67bdf72f3b5230,0x674ccefff4e9081e578b4e9393d11bca1d254e5f0,0xd87d8e536d15b1676ad6f1a4265c795b423ed980,0x2f22841e6e799d868882d72218dd8863e24fa5350,wi2,0x69c388ed68c249dc983ebc8e09f17141a35128d10,0x554354e09f146d0babd7b67669ee89ad788f938b0,wi3,0x3152d8256484e4bb1bb57beddfd768ad0abede770,wi4,wi5,w3x,wi6,-0x27bb567d4f630d04f3f61c5a57030aaf4ab613096]⟩,⟨[r4J,r5c,r0A,rk,rc,r4,r1,r8L,rg,r3,rW,r0C,r0m,r2,r0,rZ],[3,w0j,0x20f0e4ebb9650494d0178acd0a939340094c3cc80,wi7,wcI,wF,wS,wi7,w56,wi8,wJ,wG,wH,wcJ,w0o,-0x11ee4232a0b5901b50e2e8bd4f7d695d8838864a2]⟩,⟨[r4J,rag,rc,r3,r6,r1,ru,r4,rg,rW,r0C,r0m,r26,r0,rZ],[1,w0z,wi9,0x7aaf7f1767226711acfbc3c3afea2d557415e80,w8h,wW,w8h,w00,0x5c3e4b1f7aad761ca5d5e0dea3bd1bc07416e0c0,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r7J,r6,re,r1,rc,r8,r3,r4,r9,rW,r0C,r0m,r0A,r0,rZ],[1,w0z,w3y,w0r,wW,wcK,wcL,wcM,wcN,wcO,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,rjG,r6,r7,r1,r4,r0A,r74,rc,rg,rW,r0C,r0m,r3,r0,rZ],[1,w28,wB,wia,wW,w00,w2K,w28,0xbbc0fadadf82536feb8f0f3da59a9c95e4238c00,wi9,wQ,wL,wR,w2K,w03,w0F]⟩,⟨[r4J,rgt,r9,r7,rc,r68,r1,r6,r3,r4,rW,r0C,r0m,re,r0,rZ],[1,w0z,wib,wB,wic,wid,wW,wcP,0x8f440799173f4bfce895c58e82cc4140281300e0,wie,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r7k,re,rg,r1,r3,r6,r7,rc,r4,rW,r0C,r0m,r0A,r0,rZ],[3,w28,w1G,w56,wS,w59,w61,wcJ,wcI,wF,wJ,wG,wH,w2K,w0o,w2p]⟩,⟨[r4J,r7l,re,r0A,r6,r7,r1,r3,rg,r4,rW,r0C,r0m,rc,r0,rZ],[3,w62,w1G,w0r,w63,wif,wS,wcQ,w56,wF,wJ,wG,wH,wcI,w0o,w2p]⟩,⟨[r4J,r8,r3,r6,r1,rc,r6y,r4,r7,rW,r0C,r0m,r26,r0,rZ],[1,wcR,0xf068e9a27127dceb7e409aadb3b9f4a0161a9160,w3y,wW,w4a,w0z,w00,0xb2f3d42fc6ecd4faf5b631c5ebde21152d8c6400,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r7J,rc,r0A,r3,r1,r6,r8,r4,r9,rW,r0C,r0m,re,r0,rZ],[1,w0z,wcK,w0r,wcM,wW,w3y,wcL,wcN,wcO,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r6W,r3,r8,r1,rc,r6,r4,rg,rW,r0C,r0m,r26,r0,rZ],[1,w0z,wig,wih,wW,wcS,w4b,w00,wcT,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r0A,r74,r8,re,r1,rc,r6,r4,r9,rW,r0C,r0m,r3,r0,rZ],[1,w0r,w0z,0x38017d36221bc27113abb8031b9508639e1c6900,w0r,wW,0x63e94310f11f9c8dc0a59d1adebbbe95cb583f40,w4b,wcU,0x9e257a664c50762c0c0c793c9b67a836410f8a0,wQ,wL,wR,0x2781328542b91ae2320d765be6487871d1f04240,w03,w0F]⟩,⟨[r4J,r3K,r6N,r3,r1,rc,r8,r6,r4,rg,rW,r0C,r0m,r0,rZ],[1,w28,w28,0x2f76c12a35cad7fe77dce4e3d11aedd8f09bfb30,wW,wcS,wii,w4b,w00,wcT,wQ,wL,wR,w03,w0F]⟩,⟨[r4J,r6q,r8,r3,r6,r1,rc,r3K,r4,rg,rW,r0C,r0m,r26,r0,rZ],[13,w0j,0x485df728b0126c3b4b979a8d3eef630cf7faa57a0,wij,0x6ceaec6b1a5505775d09c3b6dd2bb5c9e5f08abc0,wik,0x66121ceec1f83f9d63c711ca9d60ff0865ba78da0,w0z,wil,0x19b95e73985cf4d3f547bff969086147de69f6e80,wim,win,wio,0x15e348459c70c80dbffa6ff5c5c2c2db94583c940,wip,wiq]⟩,⟨[r4J,r7k,r6,re,r1,rc,r0A,r3,r4,r9,rW,r0C,r0m,r8,r0,rZ],[3,w28,w61,w1G,wS,0x12bbbc932d35ed5a941f0d7509c333bc16208bdc0,w2K,w8i,0x10c6dbe47aa633f7870914aa8e1cd319fc4529600,0x1da706f32e4f1628424256bb5d236f8a2c32e9e0,wJ,wG,wH,0xa80477a2665347533b03280952bf192ada553b00,w0o,w2p]⟩,⟨[r4J,r6r,r8,r3K,r3,r1,rc,r6,r4,rg,rW,r0C,r0m,r26,r0,rZ],[7,w28,0x296a75e63371d6ed8cf3eb622f106d26b65956ee0,w0z,0x1740b116037e49982a4176ae24dd8cbf22d9e7b00,wir,0x32acea27be2d59f6c15df572aeea4a1bc3ccdd7e0,0x3eef0730073755146b6142709312b4cba0055f840,wis,0x547acef1132a47b118252cc8a70a2417e1daa180,wit,wiu,wiv,w03,wiw,wix]⟩,⟨[r4J,r7l,r3,r0A,r6,r1,rc,re,r4,r9,rW,r0C,r0m,r8,r0,rZ],[3,w62,w8i,w0r,w63,wS,wcV,w1G,wcW,wcX,wJ,wG,wH,wcY,w0o,w2p]⟩,⟨[r4J,r3K,r0j,rk,r6,r1,r2,r9,ri,r4,rW,r0C,r0m,r9T,r0,rZ],[1,w0z,0x19a9c94e5757302878e3f261b549f73dd3eebc640,0x10b588d4c5e33b68aa5a9608cd1d3329d16d8c560,wia,wW,0x18ab1779b8f4f884f02a0490b7efa890f01945460,0x4a96b37c9f96ab2affb24bafd3d291c76a5a70,0xdb020807b28a1a8aaccd64c5f13ccd0ecffdbae0,0x4fe22924fb50f9c5e51a039adc0c6898fa1f93d0,wQ,wL,wR,w1G,w03,w0F]⟩,⟨[r4J,r3K,r6,r2,rc,r1,r7I,r6y,r4,r7,rW,r0C,r0m,r3,r0,rZ],[1,0x70553098ae2df218b069b2001e20bbd17ba894,wcZ,0x118d4f97db372dd3db9083d004b51d58bb525720,w4a,wW,0x289ce25fb9e28b5b0505fc07ada46448d8580f50,0x2beb0aafbbf50e6033c28eac4360e3a3ac907cc,w00,0x75853d9c47abb495753c646ddb643a5e9dec3310,wQ,wL,wR,0xb98f50e7e41b6db5701cfec3a503f8eaccb9411c,w03,w0F]⟩,⟨[r4J,r3K,r6W,r7I,rg,r2,r1,r3,rc,r4,rW,r0C,r0m,r6,r0,rZ],[1,wiy,0x12de7762b077b3baeb8badd673b60ae943ad738,wii,wiz,wB,wW,0x55057e7dde63ad4139c41bba4813e4556517f38,wiA,w00,wQ,wL,wR,w2K,w03,w0F]⟩,⟨[r4J,r3K,r6N,r7I,r2,r1,rg,r7,rc,r4,rW,r0C,r0m,r6,r0,rZ],[7,w08,w0z,w0o,0x27cbc938bf58b18d5d0d28a7961c4b03995a9cb00,wir,0x581c98bb781652562b6a2990e8917c8eead057f40,0x33d595ae8324ac05fcd857531e8444639fd747c0,0x5c17600df19f30e44e51e0d4ddfab7427a26346c0,wis,wit,wiu,wiv,0x17233df747dea3870e5419c8fcf669c806aac2d40,wiw,wix]⟩,⟨[r4J,r6q,r7I,r3,rc,r2,r1,r3K,r4,rg,rW,r0C,r0m,r6,r0,rZ],[1,0x32513e5c813f349d1ec9cf9134901d18b47934,0x43fe41a0ce264c8d58e2d0db991eb0ebed5a62d0,0x93eb0c717ff2af05a0405f2fc9c808b446af748,wiA,0x4c3e66f93dd7a054c9b1f1af33c4f8e4d3707630,wW,wiy,w00,wiz,wQ,wL,wR,w2K,w03,w0F]⟩,⟨[r4J,r6r,r7I,r2,r3,r68,r1,rg,rc,r4,rW,r0C,r0m,r6,r0,rZ],[9,0x2634464af521f2214f16df5933f233889338448,wif,0xb0d9ca61cf43c87101d1ad744d0d06474f400340,0x252517e03d4961b43f0c81d289d35fe15f9920060,0xb7ef94ec4c76c18bc6a20519286403f917acace0,wi2,0x1ce517a42b72ba3ea4740dda170ddf1d1e5748d00,0x4c3512d93609f9569b039f8f4a472facb9d6d3d60,0x2cc5425fd743c7bf08aecdbc88dfd4640c85f0460,wi4,wi5,w3x,0x45dc9129ec52e7b7c316ccde0a906133a1ee56080,wi3,-0x1e9425a604a84057a3adf6d7a29103abe77097f56]⟩,⟨[r4J,rah,r4,r9,r68,r1,r6,rc,r7,rW,r0C,r0m,re,r0,rZ],[1,w0z,wie,wib,wid,wW,wcP,wic,wB,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,rc,r9,r3,r1,r6y,r8,r4,r6,rW,r0C,r0m,r26,r0,rZ],[1,wiB,wcU,wiC,wW,w0z,w8h,wiD,w3y,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r0A,r7J,rc,r8,r1,r3,re,r4,r9,rW,r0C,r0m,r6,r0,rZ],[1,w0r,w0z,wcK,wcL,wW,wcM,w0r,wcN,wcO,wQ,wL,wR,w3y,w03,w0F]⟩,⟨[r4J,r6W,r8,r3,r1,rc,r6,r4,rg,rW,r0C,r0m,r26,r0,rZ],[1,w0z,wih,wig,wW,wcS,w4b,w00,wcT,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r74,r8,r0A,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,re,r0,rZ],[1,w0z,wcR,w0r,0x31638a2ba77e2244f2ce3defaffef2f536013ae0,wW,w4a,w4b,w00,0x13c4af4cc98a0ec581818f27936cf506c821f140,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r5d,r6N,rx,rr,r1,r6,r8,r4,r9,rW,r0C,r0m,re,r0,rZ],[11,wiE,wiF,0x8b29ef79d3d4d115210f2b2a22b1bef5cf323120,0x6f82ac9f3591d0a7060190cb3716287ed3eb3dec0,0x2dd54a61e093ddd8449310a13121fd1c790da5a66,0x72d071b9f17a6da1c6a56a09e1549932cb16bed40,0x627ec5393ffb843ddfe6f7d1f9ec6cdc1b8d109a0,0x82342f0c122724d7b8e87d1e82356e664374eddc0,0x4b7bfa5e0b0d30b558f6653813ce87415098566a0,0x11a9034d164223169d46731d58d052c316f50d6d3,0x56e967f4d69622625d14e78c53c8b6a11b326e40,0x17a26c1e929f372d5728b28d23ae727eba7fa651,0xfeb1d49e6237a388b9edd0fd5a4eace3d5771e00,0x6d70695c0e33e844bfe42fccdccdce49e5b92ee40,-0x255fbc3cb05bdcdce47f4a23ff94cb993750b9ba2]⟩,⟨[r4J,r6q,r8,r3,r6,r1,rc,r5d,r4,rg,rW,r0C,r0m,r26,r0,rZ],[25,0xcbc176e51b5fb606fb24a731150bbd83112c180,0x8e3a88529c6553f30eae676b497fc44099e8fb820,0x618ae0d67e110d00a85a7a5338844c81e20c27bc0,0xd0d8458633a22359862a34cb5c302d2d90729a1c0,0x682a91c72cf2f83156086b9ce4076dcc58f0787a2,0xc4e6f3d7d67c4dce62c9dbf28f7bf37a8ae9f6a20,w0z,0x7c5cd4d155f52ad9c2c91f0bb5186a6b3f3b29a60,0x32b1a432c08e1b4d3133bd435092f48661ab1ea80,0x28230780a6f36704d9cea888840801e9ee5b7b9b1,0xc586d4fde7b24e255f2f829c043c87cb3dcfb4c0,0x35b6f5b9d8de3795978b0a297fa3be65d667ee5b,0x2fc157ddb26a6ea9a2dc972f80eec06ab80655a00,0xf8b9a9a2abea55b385923e176a30d4d67e76534c0,-0x54f0da5b62452481aa38913a8aaf43166671a61b6]⟩,⟨[r4J,r7k,rr,rx,r8,r1,r6,r0A,r4,r9,rW,r0C,r0m,re,r0,rZ],[3,w28,wiG,wiH,w59,wS,w61,w2K,w5Z,w49,wJ,wG,wH,w1G,w0o,w2p]⟩]
theorem Q5:WidePrice73.allOkay73 16 C58=true:=by decide +kernel
abbrev C59:_L:=[⟨[r4J,r6r,r8,r3,r6,r1,rc,r5d,r4,rg,rW,r0C,r0m,r26,r0,rZ],[13,w0z,0x505385cda32429579167091529c1d87416a65e6a0,wij,0x74e07b100d66c293a2d9323ec7fe2b31049c43ac0,wik,0x5e1c8e49cee682811df7a342b28e89a1470ebfea0,w0z,wil,0x9ce4129b2397a9b69a8e2e993637679a11285080,wim,win,wio,wcQ,wip,wiq]⟩,⟨[r4J,r7l,rc,r3,r8,r1,r6,r0A,r4,r9,rW,r0C,r0m,re,r0,rZ],[3,w62,wcV,w8i,wcY,wS,w63,w0r,wcW,wcX,wJ,wG,wH,w1G,w0o,w2p]⟩,⟨[r4J,r0A,r4,r2,rx,r9,r1,rr,r6y,r8,r65,rW,r0C,r0m,r0,rZ],[1,w0r,w8j,0xef5be4bb755356a6844e5884e451673926f46100,wiI,w4a,wW,0x247079fdd68110915442ebce0843ccac8748c9540,w0z,wi8,w3y,wQ,wL,wR,w03,w0F]⟩,⟨[r4J,rx,r6W,r3,r0A,r1,r65,r2,rr,r4,r9,rW,r0C,r0m,r0,rZ],[1,w58,w0z,w1G,w0r,wW,w4b,0x7002fa6c443784e227577006372a10c73c38d200,wd0,w8j,w4a,wQ,wL,wR,w03,w0F]⟩,⟨[r4J,rx,r6N,r3,r65,r1,r4I,r2,rr,r4,rg,rW,r0C,r0m,r0,rZ],[1,wcZ,w0z,w1G,w3y,wW,w1G,w4b,0x1a7d87afa6aae42dfcffa1a422bcb9eba0f222280,w00,0x42f0d9c382b55018ce5ec1bfb4b4104df1539200,wQ,wL,wR,w03,w0F]⟩,⟨[r4J,r6q,r3,r2,r65,r1,r0A,rx,rr,r4,r9,rW,r0C,r0m,r0,rZ],[3,w28,w59,wcJ,w61,wS,w2K,wcG,wiJ,w5Z,w49,wJ,wG,wH,w0o,w2p]⟩,⟨[r4J,r6r,r3,r2,r65,r1,r0A,rx,rr,r4,r9,rW,r0C,r0m,r0,rZ],[3,w62,wcQ,0x18fb5646c65347788a481c451fc11dd8eaa083d80,w63,wS,w0r,0x3c2f854fd03bb71d8672ef20aece1b3505672e180,wiJ,w5Z,w49,wJ,wG,wH,w0o,w2p]⟩,⟨[r4J,r5d,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r0C,r0m,r9T,r0,rZ],[15,0x1f20d985f2f50ebb36c27e28c88def7119d73930,0xb15a98fd4f8ea9ef2bc10af2595e0a66974bda0,0x11907b5f2b17e3accf1b8174f9ef862874e5698200,0xd3108f6ce7a5dec2cf78ca37a6b31075907bd210,0x3e7ff1111af82e84006b73c488d141e10229e1e2e,0x18b1ab9b511a214a0f5434f8abccc054cc414eef80,0x1b4abf5907047847503848e1b89be0fbccf8ab6100,0xcdddc217c10cb362f29ffcc77bd62b0f38e548c40,0x4a9e194a66c64ce90e78ac3a39750ca6bf89e5ca0,0x18150480642ba4361c48cb851c04cdf2c236e3c37,0x76841965249e2ee3391c8190cf5784ad25163940,0x203a936f821eee268e20394c19623f09e70b289d,0x913ff0a6e71fedb30e3c2727b7892a997e56ac2a0,0x953c3294cd8c99d21cf1587472ea194d7f13cb940,-0x2f80246d15354c95ba472b85fddd853fd61c8201a]⟩,⟨[r4J,r6,r9,r8,r1,r6y,rc,r4,r3,rW,r0C,r0m,r26,r0,rZ],[1,w3y,wcU,w8h,wW,w0z,wiB,wiD,wiC,wQ,wL,wR,w0r,w03,w0F]⟩,⟨[r4J,r4A,r6N,r3,rc,r1,r6,r8,r4,r9,rW,r0C,r0m,re,r0,rZ],[5,0x4c688c95ea43e4429e2dbeb267e467112670890,0xb249480877f3bf461bc0124af26a45d2af06950,0x12cfe3afaa58420da85cbecb26c1a5075a869af70,0x1545f2a71b83b488f4f076ee801398cde934ec980,wd1,0x36e6d2de34fdb24d5ad1e755bc4b4ac00f7f0ff80,0x1b73696f1a7ed926ad68f3aade25a56007bf87fc0,0x25e90b75a6eb2daa8da7c1f0d261c7ec357496cc0,0xd09adb22f53beb2337f888814901909f59bf4de0,wd2,wd3,wd4,w03,wiK,wiL]⟩,⟨[r4J,r6q,r6,r3,r8,r1,rc,r4A,r4,rg,rW,r0C,r0m,r26,r0,rZ],[19,wiE,0x9ee198f8a6fb94687199fc411cadf17bbb31926c0,0x48c77b96553576887e5223c6dca20c964cfb67b80,0x6f4707101fc4bea5500ab84039a0ce5a5847acf60,0x4f2a97c0555c7f2fbc43d6e7e08086a58b461e1f6,0x957c88634c3a46b5e34876de966e7941785237be0,w0z,0x5e83fde6c672a5afbcff408e048332288c3734220,0x263581532c758810933dbe9e5ccdaae7200a8ac80,0x1e8105b3b21525559b4b23ecdf3949226d78ba19b,0x961ecad572a63b6415241b954ae652b92efa0440,0x28d2bac0719ea51fc517c00b0f160b951396aae9,0x25ce658f829442464b994d059b67ada9d1afae740,0xbd07fbcd8ce54b5f79fe811c09066451186e68440,-0x408e16975f2a4ef1e7c4975573a3eb4e76d140cd2]⟩,⟨[r4J,r7k,r8,rx,rr,r1,r6,r0A,r4,r9,rW,r0C,r0m,re,r0,rZ],[3,w28,w59,wiH,wiG,wS,w61,w2K,w5Z,w49,wJ,wG,wH,w1G,w0o,w2p]⟩,⟨[r4J,r6r,r6,r3,r8,r1,rc,r4A,r4,rg,rW,r0C,r0m,r26,r0,rZ],[5,0x131a23257a90f910a78b6fac99f919c4499c224,0x2cf3e090052785ea038e9d2bd6c437ff292868cc0,0x11d131db0bf60a6a1fa2d0fa2967565a76b123d90,0x206ce2963269ef58590a98bfd0e92ec07aeadb920,wd1,0x24325e1c6344f71df7d5662d585e34ef42b6e75a0,w28,wd5,0x3c57b8630db07c59ecacd6d8775062ec7cc0bc80,wd2,wd3,wd4,w03,wiK,wiL]⟩,⟨[r4J,r7l,r8,re,rc,r1,r6,r0A,r4,r9,rW,r0C,r0m,r3,r0,rZ],[3,w62,wcY,w1G,wcV,wS,w63,w0r,wcW,wcX,wJ,wG,wH,w8i,w0o,w2p]⟩,⟨[r4J,r4A,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r0C,r0m,r9T,r0,rZ],[1,0x29812207ee9c13a4490352e10b67e9ec22744c4,0x64a27cb9027e693a3d939f2269203a3168f268,w58,0xeef8712179d3e317a04ec01ff9e1a3cc1d113dc,wW,0x1afd21fa985ed81507e445cc3b6e6ccef0cf7ab90,0x1fb499f6eccc63a877ff71da915cc3ef9cca1db40,w0H,w00,wQ,wL,wR,wcP,w03,-0x34658845c0906c1be356b8473c109e4787f4521e]⟩,⟨[r4J,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rW,r0C,r0m,rc,r5c,rZ],[27,0x77635baa3e0a14a8172779f6c254e10acc0fd610,0x18801827b3048fa33e1430502bdb85f04772e6c838,0xa5e4daa2bd95f034634e2dd8409b0b1cf5e413d88,0x35b982d968b7bc7ed7382a15710c98780f0720540,0x73239c07c2e5821cb328cbd8f6e215bdc1b840870,0x707fe51eca25208733f49d2e8fdf102e9d7e96986,0x95356c1e86a5a62cd23b6306163f685ecba02d588,0x74291452a82ead658698af1850e71559590155e08,0x10c9f8e3f0b96ae7a3418d26b353efa584b23a1a40,0x2b59081a4de82794994fd4bc65a23f81c3fc66c63,0xd5542db60eb65465cd334f9e4203eed142c19a40,0x3a030962509e13123306cd88fa7da4ab6cadaf81,0x93f888702d8eae31532073c99f863a07203c9b650,wi6,-0x7b92ab85da3fb57802479ea692fce0a03100aba02]⟩,⟨[r4J,r0b,r0n,r7U,r1,rb,rr,r4I,r0,rj,rW,r0C,r1T,r63,rBw,rb6],[3,0x56aa67c5221cc113a74fb4e27ba02bb818535d1c0,w56,0x1cbc93788d935df77f47e26680c1dcc55e1b4d8,wS,0x1545444f3e238ffcb5bdb98b99d37ca5370e818f0,0x5b68ed06609b48345fb60ab84871dddd90d7fbe00,w1G,0x893929b515ef52d500c24f216c1bb9d7bf573f50,0x323c9301a0658aba2f2fa4f6c94708741f1086ec0,wJ,wG,wH,0x4b56e4aaf16988c37c932d9ead0a8e91598fddac0,0x114e59edf1b7c3312f96f18631ecfbf7f3ba6d68,wcH]⟩,⟨[r4X,r6Y,rf,r2,r1,ra,r3,r1c,r5,ri,rb,r0c,r2h,rcR,rd,r0,r1l],[3,wiM,w2L,w64,wS,wB,wB,w2J,w08,w0E,wF,wJ,wG,wH,wB,wF,w65]⟩,⟨[r4X,rf9,rf,r2,r1,ra,r3,r1c,r5,ri,rb,r0c,r2h,rcR,rd,r0,r1l],[3,0x5da6cddd25d1c546030d6a0832c3581ba0d6da7a,w2L,w64,wS,wB,wB,0x2854b9247557aa2ce1572a7f64bca39a63d2a6306,w08,w0E,wF,wJ,wG,wH,wB,wF,w65]⟩,⟨[r4X,rd,rZ,r2,r8z,r33,ra,rf,r5,ri,rb,r0c,rF,r7s,r3,r0,r0k],[3,wB,w4c,wd6,wiN,w2M,wB,w2L,w08,w0E,wF,wJ,wG,wH,0x1ab9f8126c61440821bfda84b2f636c745f6b7e13,wF,wS]⟩,⟨[r4X,rZ,r2,r33,rf,ra,r3,r0k,r5,ri,rb,r0c,r2h,r7s,rd,r0,r5H],[3,w4c,wd6,w2J,w2L,wB,wB,wS,w08,w0E,wF,wJ,wG,wH,wB,wF,wiN]⟩,⟨[r4X,r5,rd,rf,r8z,r33,ra,r3,r2,ri,rb,r0c,r2h,rdx,r1,r0,rlS],[3,w08,wB,w2L,0x9372f117916fe8043dbf4cbc874bf813308ebcfd,0x24f7f6f0ce9dc800fdac0c541f74199aead728083,wB,0xe39fb0f0096078754dd902a3132c333df218ab3d,wd6,w0E,wF,wJ,wG,wH,wS,wF,wiM]⟩,⟨[r4X,r2z,rq,r3,rr,r18,r8,r2,r5,ry,rfs,r0k,rgD,r1n,r0,r7M],[1,wB,w5a,w0H,wd0,w8k,wd7,0x8003e051deeb14b87cacbf9b7b8907696844600,w0j,w00,wL,wW,wQ,w8j,w03,wR]⟩,⟨[r4X,rd,rq,ri,r18,ra,r2,rf,r5,r0w,ry,rfs,r0k,rgD,r0Z,r0,r7M],[3,wB,w3z,w66,w2M,wB,w8l,w0E,w08,-0x7f39eeeca66b1b3399db7c1be924ee2d9adcbc180,wF,wG,wS,wJ,w2J,w0o,wH]⟩,⟨[r4X,r2z,rq,r3,rN,r2,r18,rf,r5,rb,r1n,rfs,r0k,rgD,r0Z,r7M],[1,wB,w5a,0x4f02650a857235c4641aecb7cc90f0e3a3e08480,w00,0x133c4334c41a8899d9ab14b3d947d3dd3b6e0a400,w8k,wiI,w0j,w03,wd7,wL,wW,wQ,w8j,wR]⟩,⟨[r4X,r5,r7,rd,rU,rgE,ra1,r18,ra,rf,r0k,ry,r0c,r2h,r3S,r0,r5R],[3,w08,wd8,w1k,w66,w8l,wiO,w2M,w1k,w0E,wS,wF,wJ,wG,wH,w0o,wiP]⟩,⟨[r4X,r3,rlT,ry,r0k,ri,r18,ra,r5R,rd,r2,r0I,r0c,r2h,r3S,r5,r0],[3,w0E,w2J,wd9,wS,w48,w2M,wB,w4c,wB,w60,wda,wJ,wG,wH,w08,w0o]⟩,⟨[r4X,rN,rb,rd,rU,rgE,ra1,r18,ra,rf,r0k,r5,r0c,r2h,r3S,r7,r5R],[3,wF,w0o,w1k,wiQ,w8l,wiO,w2M,w1k,w0E,wS,w08,wJ,wG,wH,wd8,wiP]⟩,⟨[r4X,rcg,rf,r18,r0k,ra,r5,r3,r2,rd,ry,r0c,rF,r2o,rU,r0,r6e],[3,w2J,w48,w2M,wS,wB,w08,w57,wiR,wB,wF,wJ,wG,wH,w66,w0o,w4c]⟩,⟨[r4X,r5,r0I,rd,ris,r18,ri,r0k,r2,ra,ry,r0c,rF,r2o,rit,r0,r6e],[3,w08,wda,wB,wiS,w2M,w48,wS,w60,wB,wd9,wJ,wG,wH,w0E,w0o,w4c]⟩,⟨[r4X,riu,r0I,ri,r0k,r18,r2,r3,rd,ra,ry,r0c,rF,r2o,r5,r0,r6e],[3,w2J,wda,w48,wS,w2M,w60,wiS,wB,wB,wd9,wJ,wG,wH,w08,w0o,w4c]⟩,⟨[r4X,rcg,r6e,rN,r18,rb,ra,r5,r3,r2,rf,r0c,rF,r2o,rU,r0k,rd],[3,w2J,w4c,wF,w2M,w0o,wB,w08,w57,wiR,w48,wJ,wG,wH,wiQ,wS,wB]⟩]
theorem Qe:WidePrice73.allOkay73 16 C59=true:=by decide +kernel
abbrev C60:_L:=[⟨[r4X,rrx,rd,r1c,r2,r01,r1,ra,rf,r5,ri,rb,r0c,r2h,rcR,r3,r0,r1l],[5,wiT,wiU,0x39767f2064f6ec68d73fe11e229b62291af35e394,0x3c96e12b73c4fc648f8479b95c863ae58ad9ec0b0,wiT,wd1,wiU,0x4413288921aca7db0a1e6f7b299afa32ec354c4f8,w0r,0x2180b37fa7803c7c0fbaf72a163e22a5615130fe4,wd5,wd2,wd3,wd4,0x8c182974023e9b46c18f71ffac697cd16c769c8,wd5,0x4cb96b7c105b52218879b2dcc8261a56ec0b3058b]⟩,⟨[r4X,r2i,r9X,rf,rd,r2,r1,ra,r3,r01,r5,rb,rg,r0c,r2h,rcR,r0,r1l],[1,0x905e0e4e434eb1faaf97ffe955ba0d730dc3b81,w67,wiV,w2q,wiW,wW,w2q,wiX,w67,w0j,w00,wdb,wQ,wL,wR,w00,w68]⟩,⟨[r4X,r1q,r20,rf,r01,r8z,r33,rb,r0k,ri,r2,r0c,r2h,r5g,rj,r0,riv],[1,wiY,w0j,wiZ,w0j,wj0,w8k,w00,wW,wj1,wj2,wQ,wL,wR,wj3,w00,wj4]⟩,⟨[r4X,r1q,r20,rf,r01,r8z,r33,ri,r0k,r2,rb,r0c,r2h,r7s,rj,r0,r66],[1,wiY,w0j,wiZ,w0j,wj0,w8k,wj1,wW,wj2,w00,wQ,wL,wR,wj3,w00,wj4]⟩,⟨[r4X,rq,r2,r4b,r1,ra,r3,rf,r5,ri,rb,roi,r4N,reM,rbl,rd,r0,r1l],[3,w3z,w64,w8g,wS,wB,wB,w2L,w08,w0E,wF,0x1246921aa96b426901823e42218d102a4e7ea92b5,wG,wH,wJ,wB,wF,w65]⟩,⟨[r4X,rq,r2,r4b,r1,ra,r3,rf,r5,ri,rb,reN,rry,r1l,rbY,rd,r0,res],[3,w3z,w64,w8g,wS,wB,wB,w2L,w08,w0E,wF,wH,0x159c52afe03202aa9673a557be29bae57e795c680,w65,wG,wB,wF,wJ]⟩,⟨[r4X,rq,r2,rlU,r1,ra,r9,rf,r5,ri,r4,r1l,r4b,rbY,rbl,rd,r0,r7M],[3,w3z,wj5,0x10cb51c965c2e1d2f731e309ebc25e81be07fba75,wS,wB,wcF,w0E,w08,w2L,0x116dd1740b80c7188b65bcee0ca99dfaaf8e4a340,w65,w8g,wG,wJ,wB,w0o,wH]⟩,⟨[r4X,rq,rd,rwo,rBx,rbl,ra,ri,rf,r5,r7,rhM,r0k,r4b,rbY,rb,r0,r7M],[4,-0x13d44cdbda012029287cc6477b6094af6f92792e0,wj6,wj5,0x3dae50872e7e12272a3c0a2bb2860dea8a14bd5,0x66c01334de9811f7f025867c3347b2fab41d6564,wj6,wj7,wj7,wiF,0x3158dacb7ca12e15b0d2e07de318d7e5be28add00,0x1bf76a0c3d314f6cf95c2cecbba3c919d855b4db1,0x10aaa6af3a6450abbbd8632357af44c4891c3c3c8,0x241f680608ccd3425ef4c2ea9adeab1c59abb3240,0x1bbfcc67db202b5e6963d961c0666d2d61427f2b,w59,w59,0x8982750ef7fb6f936f786bef5b3cc8b2c8b824c]⟩,⟨[r4X,r5W,r7,rb,r01,rf,rd,r1,ra,r2P,r1l,r16,r5,rh,r2h,rmH,r0,r50],[3,0x2a0f961754e1ccc8162fcb354e9ecc3966ba442c0,0x51ce8d76d9996018e22e1507f5f369deb61b9aac0,wF,w0H,w0E,w1k,wS,w1k,0x1665f4af1e103ec44ec7f654c5d063f933be8c280,0x2346d91b42fbde83c03d798116493c9dc8803e3fd,-0x241f680608ccd3425ef4c2ea9adeab1c59abb3240,w08,wJ,wG,wH,wF,w8m]⟩,⟨[r4X,rf,r16,r7,r2P,rd,r1,ra,ret,r1l,r5,r01,ry,r0c,r2h,r3S,r0,r5R],[3,w0E,wdc,0x5bc17fc5096f8c7c39715f31db7a7c9f9c7241d80,0x36829878431bdf290db477602ee81d71b42229280,w1k,wS,w1k,wdd,wde,w08,wdf,wF,wJ,wG,wH,w0o,w8m]⟩,⟨[r4X,r0k,ra1,r2,ry,r5,r18,rgF,rr,r2P,r16,rU,r0c,r2h,r3S,r0,rf],[1,wW,wj8,w1k,w00,w0j,wj9,wja,w58,wjb,w5a,wdf,wQ,wL,wR,w03,w0H]⟩,⟨[r4X,r0w,rd,r1l,rU,r2,r5,r1,ra,r0r,r5R,r16,ry,r0c,r2h,r3S,r0,rf],[1,-0x42fced2259b484a0919ab4476f2730f945bdf00,w2q,w68,wdf,0x10d308d621f3eb833c131e1552a5eb4a29174e780,w0j,wW,w2q,w69,w8n,w69,w00,wQ,wL,wR,w03,w0H]⟩,⟨[r4X,r5,rd,rlV,r0d,rf,r1,ra,r5R,r9c,r1l,r16,ry,r0c,r2h,r3S,r7,r0],[3,w08,w1k,wdd,w66,w0E,wS,w1k,w8m,w8l,wde,wdc,wF,wJ,wG,wH,wd8,w0o]⟩,⟨[r4X,rN,r16,rb,r2P,rd,r1,ra,r01,r1l,r5,r7,rf,r0c,r2h,r3S,ret,r5R],[3,wF,wdc,w0o,0x4a687d14a2c837efbc3b0bb3f9f642f380cf77800,w1k,wS,w1k,w8o,wde,w08,0x47db9b28a9c333b58aeacade106c571dcfc4f3800,w0E,wJ,wG,wH,wdd,w8m]⟩,⟨[r4X,r0k,ra1,r2,rU,r5,rN,r18,rgF,rr,r2P,r16,rb,r0c,r2h,r3S,rf],[1,wW,wj8,w1k,w8o,w0j,w00,wj9,wja,w58,wjb,w5a,w03,wQ,wL,wR,w0H]⟩,⟨[r4X,r2,rd,r0d,rr,r5R,r1,ra,rN,r9c,r1l,r16,r5,r0c,r2h,r3S,rb,r3],[1,wjc,w2q,w8o,wjd,w8n,wW,w2q,w00,w67,w68,w69,w0j,wQ,wL,wR,w03,w0H]⟩,⟨[r4X,rf,r16,ra,rd,r3,r2,r1,r01,r5,r1l,rb,rg,rh,r4N,r2n,r0,r9y],[1,wiV,w69,w2q,w2q,wiX,wiW,wW,w67,w0j,w68,w00,wdb,wQ,wL,wR,w00,w8n]⟩,⟨[r4X,rcS,r16,r5,rU,r83,r1,ra,rr,rcT,r1l,r01,ry,r0c,rF,r2o,r0,r6e],[1,wje,wjf,w0j,0xcaf45951714dd23dea36b9e22890e79e7197b500,wjg,wW,wjh,0xb72faa04a7c3c37868b52aba9523f297a975c3c0,wji,wjj,0x3a9b55aabd4a13f2d998e608804192361b8c6480,w00,wQ,wL,wR,w03,wjk]⟩,⟨[r4X,rcS,r16,r5,r2P,r83,r1,ra,rr,rcT,rN,r01,rb,r0c,rF,r2o,r1l,r6e],[1,wje,wjf,w0j,0x2678a57c2dd2936454bb83c8d81b257f73146580,wjg,wW,wjh,0xdda84f80d59656dcbd70ae836d3f18171c8a2940,wji,w00,0x1422b02e8f77808e84dd623fa8266cb6a877ff00,w03,wQ,wL,wR,wjj,wjk]⟩,⟨[r4X,ra,r16,rd,r9c,r2,r1,r3,r5,rN,r63,rb,r0c,rF,r2o,r1l,ri,r6e],[1,w2q,w69,w2q,w67,wjc,wW,w0H,w0j,w00,0x9aff5610d7c77deb6b1af759e17eb8fed10e93c0,w03,wQ,wL,wR,w68,wjd,w8n]⟩,⟨[r4X,r20,r2,r4f,rf,r16,r18,r3,r0k,rH,r01,rb,r0c,r2h,r7c,r0,r66],[3,w08,wjl,wjm,wjn,wjo,wjp,wjq,wS,wjr,w0H,wF,wJ,wG,wH,wF,wjs]⟩,⟨[r4X,r80,r20,rf,r4f,r2,r16,r18,r3,r0k,rH,r01,rb,r0c,r2h,r7s,r0],[3,wjs,w08,wjn,wjm,wjl,wjo,wjp,wjq,wS,wjr,w0H,wF,wJ,wG,wH,wF]⟩,⟨[r4X,r01,r16,r3,r0f,r2,r4f,ra,rf,rd,r5,rb,rg,r0c,r2h,r2n,r0,r7O],[1,wdg,wdh,wdi,-0x42aa9abce99142aeef618c8d5ebd13122470f0f2,wdj,wdk,w5b,wdl,w5b,w0j,w00,wdm,wQ,wL,wR,w00,-0x52944f7a6ff7e623ef32ae827ec18e27bfdbfe91]⟩,⟨[r4X,r01,r1Y,r3,r2,r4f,r16,ra,rf,rd,r5,rb,rg,r0c,r2h,r2n,r0,r7d],[1,wdg,wdn,wdi,wdj,wdk,wdh,w5b,wdl,w5b,w0j,w00,wdm,wQ,wL,wR,w00,-0x3c5b713b7772253ef4bcd4fe09d7dd21b3b658eb]⟩,⟨[r4X,r01,r16,r3,r2,reP,r4f,ra,rf,rd,r5,rb,rg,r0c,r2h,r2n,r0,rwp],[1,wdg,wdh,wdi,wdj,wW,wdk,w5b,wdl,w5b,w0j,w00,wdm,wQ,wL,wR,w00,0xfe9b4bd8666a374ffd121f520047b159b6b0d9f]⟩]
theorem Qi:WidePrice73.allOkay73 17 C60=true:=by decide +kernel
abbrev C61:_L:=[⟨[r4X,rq,r3,rd,r2P,r6P,r1,ra,rf,r2,r5,r01,rb,rbZ,r8,reM,r8E,r0,r1l],[3,w6a,w6b,w2r,w6c,w6d,wS,w2r,w6e,w8p,w08,w0H,wF,wG,w8q,wH,wJ,wF,w8r]⟩,⟨[r4X,rq,r3,rd,r2P,r6P,r1,ra,rf,r2,r5,r01,rb,reN,r8E,r1l,rbZ,r0,r8],[3,w6a,w6b,w2r,w6c,w6d,wS,w2r,w6e,w8p,w08,w0H,wF,wH,wJ,w8r,wG,wF,w8q]⟩,⟨[r4X,rq,r3,rd,r2P,r8,r1,ra,rf,r2,r5,r01,rb,r1l,r6P,rbZ,r8E,r0,r7M],[3,w6a,w6b,w2r,w6c,w8q,wS,w2r,w6e,w8p,w08,w0H,wF,w8r,w6d,wG,wJ,wF,wH]⟩,⟨[r4X,rb,rq,rr,r3n,rf,riy,r1,r01,r2,r0d,r0k,rT,rbZ,r8E,rrz,r0,r7M],[1,0x690fc14e221d59db997ee6354eda0db794dabc60,0x756bc1a163b4a351afdd1d5845b5ea649afcd3a8,wcZ,w0j,0xfb6d700278103c521a0a837cfc2e47ced9815380,0xc887466722eb3701fdfa84f2628ed9e8a8b2447,0x35fcb6a23ba2aee2f22261df53cc1758d2cddcf1,w0r,0x2e661824110e7a007c050d54610466314b9593c40,w8o,0xcade41aadee93cbfd3f2aae0af0fbb951a31401,wcR,wL,wQ,0x1ce377ec60b4405be26fe6f6293563e8081bc9b40,0x361f6394db456c59dab5bc6909971e56d08fb660,wR]⟩,⟨[r4X,rq,r3,rd,r2P,r6P,r1,ra,rf,r2,r5,r01,rb,r8,r1l,rbZ,r8E,r0,r7M],[3,w6a,w6b,w2r,w6c,w6d,wS,w2r,w6e,w8p,w08,w0H,wF,w8q,w8r,wG,wJ,wF,wH]⟩,⟨[r4X,rq,r2,r4b,rf,ra,r3,r0k,r5,ri,rb,reQ,rhM,rbY,rbl,rd,rT,r0,r5H],[3,w3z,w64,0x15e22d79c22c6d859509319d196723ca7cac6b995,w2L,wB,wB,wS,w08,w0E,wF,wH,0xf95ec420414ec17eb771417113515be2bc45d54a,wG,wJ,wB,w3x,wF,wdo]⟩,⟨[r4X,rd,r2v,r2,rbY,rq,ra,r3,rf,r5,r1n,rb,rgG,r0f,r0Z,reQ,rT,r0,r5H],[3,wB,wJ,wjt,wG,w3z,wB,wju,wjv,w08,w49,wF,wG,-0xc7ffd036bcb3c80cce24a5a81c3739366d52d2d6,wjw,wH,w3x,wF,wdo]⟩,⟨[r4X,r2z,r2v,r3,rr,r1Y,rbY,r8,r0b,r5,ry,rgG,rq,r1n,reQ,rT,r0,r7d],[1,0x4664c5efe54ece1c7ac8b99d1a35f67668eff35c,wQ,w0H,wd0,wdn,wL,0x1633ca40b9448f8a3f814765c481129b662fb880,0x9c7f9e892a1c2549550fc4971aa44b45899fae4,w0j,w00,wL,w5a,0xb87f30348b4525e0f0d837d91bd5acc635d173ce,wR,wH,w03,wjx]⟩,⟨[r4X,rd,r2v,r1Y,rbY,ra,r2,rf,r5,ri,ry,rgG,rq,r0Z,reQ,r0w,rT,r0,r7d],[3,wB,wJ,wW,wG,wB,0x4bc4330e9a52b4945daef03a3462e5ce9bdebaaaa,w0E,w08,w66,wF,wG,w3z,0x2bc45af38458db0b2a12633a32ce4794f958d732a,wH,-0x7a6458cf1fb344476af040507eefcb1f51ce42cd4,w3x,w0o,-0x163f7634daa3cf7b573d7211760e406e665a8739]⟩,⟨[r4X,r2z,r2v,rN,r2,r1Y,rbY,r3,rf,r5,rb,r1n,rgG,rq,r0Z,reQ,rT,r7d],[1,wB,wQ,w00,0x140a86e45a8e81c136d24955c050af0a479b1e772,wdn,wL,0x3539ef17b6f310d8bf34587aeb758b421e3dfd9c,0xa65d4656f4d63708439870e2656ee6f040947224,w0j,w03,wd7,wL,w5a,0xb07ef22f6d567495690d6bdf641d1c4f9f4d2dce,wR,wH,wjx]⟩,⟨[r4X,rd,r2v,r2,reP,rbY,ra,r3,rf,r5,r1n,rb,rgG,rq,r0Z,reQ,rT,r0,r0k],[3,wB,wJ,wjt,wdo,wG,wB,wju,wjv,w08,w49,wF,wG,w3z,wjw,wH,w3x,wF,0x6f15bf44f87eb5e28785a709476be5b5e2875aab]⟩]
theorem Qz:WidePrice73.allOkay73 18 C61=true:=by decide +kernel
abbrev C62:_L:=[⟨[r4X,rq,r3,rd,r2P,r6P,r2,ra,rf,r0k,r5,r01,rb,riA,r4N,rbZ,r8E,rjL,r0,r5H],[3,0xb99fec931df8743ef265bca5a39dbafadb3a5eb8,0xe826a1e51c9b20bf1e19cb2ab5bbcb611be60cc0,wjy,wdb,0x5b8135f5c46c1a5247ffe0521d5a49a3f0464a75,0x23f6b0641412107dc257bd8d4c96052869878a9c0,wjy,0x1aa9efe66e6c0b6e3ea4c90ed3cf18b3600914280,wS,w08,w0H,wF,wH,0x942dd861d0bfc885121f80e65c697211e3a99d6,0xe71278e1d7a0cd853e3bb74f6e48367e9303e6a,wJ,w3x,wF,0x1ef3cd488cd32f81510ca5c64566c4e7063e1cf53]⟩,⟨[r4X,r0k,rq,r4b,rX,r10,rd,ra,r3,rf,r8,rb,rwq,r2,r5,rgH,rp,ra2,r0,r5H],[3,wS,w6a,w3x,w6c,w6d,w2r,w2r,w6b,w6e,0x1c7fd7fe666d1856a444911fc2b3f42ddf878136,wF,wH,0x276c97b6a4c6c73493b32fcf294397ef487fe492e,w08,wG,w0H,wJ,wF,0x1ebfa5ee14a156d94ab266020e14ed694c4cf0957]⟩,⟨[r4X,r0k,rq,r2,r4b,rX,r10,rd,ra,r3,rf,rbY,rb,r5,ra2,riA,rp,rgH,r0,r5H],[21,0x577feb17f28ea7859a3008798c582907cfd43c3da,0x4c9488bd4e96b497617b868144b1b63d30cc3c858,0x10060417f9b0471b478f72ae44afd6fab71d2172f0,wjz,0x5af4ebb7c5d301ac985b58fbfb1912f403b84f138,0x2ec1c4c60c3ec447c2653c45339f413a834d17fde,wjA,wjA,0x5c4e094e1f77e1cb4c0950d449bb91d95dfa0bbe0,0xc3e86cd322004c8c07a3777630704408be7a26ee0,wjz,wjB,0x85b6f60659f6cf7494d00db835cfb45e0344efc0,0x21b7064d5909e5e55acc5020c0d386ba4319a544d,0x2d1ece68e95e809c6093836a89eff1daa9dc6c0f,0x601227606b280f7271399818d363f1f6097c10e40,0x494f7c507732645157d438078eebd27405a1e764,wjB,0xe1ed7a81f6d24911887a807a4b95f97249ed648a5]⟩]
theorem Q07:WidePrice73.allOkay73 19 C62=true:=by decide +kernel
abbrev C63:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩,⟨[rBy,rBz],[1,1]⟩]
theorem Qv:WidePrice73.allOkay73 1 C63=true:=by decide +kernel
abbrev C64:_L:=[⟨[r24,r4w,rbm],[1,1,1]⟩]
theorem Q0d:WidePrice73.allOkay73 2 C64=true:=by decide +kernel
abbrev C65:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rhY,reA],[-1,1]⟩,⟨[r0s,r7C],[1,-1]⟩,⟨[r0s,rbq],[1,1]⟩,⟨[r8T,r0s],[-1,1]⟩,⟨[r8T,r7C],[1,-1]⟩,⟨[r8T,rbq],[1,1]⟩,⟨[r0s,rbr],[1,1]⟩,⟨[r8U,rbr],[1,1]⟩,⟨[r0s,r8V],[1,1]⟩,⟨[r8U,r8V],[1,1]⟩,⟨[r7C,r8V],[1,1]⟩,⟨[r0s,r8W],[1,1]⟩,⟨[r8U,r8W],[1,1]⟩,⟨[r7C,r8W],[1,1]⟩]
theorem Qk:WidePrice73.allOkay73 3 C65=true:=by decide +kernel
abbrev C66:_L:=[⟨[r44,rwr,r0w,rhG,r54,ras,rws],[-6,10,-6,2,10,12,1]⟩,⟨[r92,rnr,rns,r0d,r8G,rwt,rwu],[-6,-6,2,10,12,10,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q08:WidePrice73.allOkay73 6 C66=true:=by decide +kernel
abbrev C67:_L:=[⟨[r1o,rgV,rfF,rgW,r5q,rg,rgX,rgY],[22,17,62,1,-62,2,2,-4]⟩]
theorem Q0c:WidePrice73.allOkay73 7 C67=true:=by decide +kernel
abbrev C68:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rgZ],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rh0,r8G],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rh1,r3,r6o,r6w,r6x,r9u],[14,1,6,1,2,5,2,-1,2]⟩]
theorem Q00:WidePrice73.allOkay73 8 C68=true:=by decide +kernel
abbrev C69:_L:=[⟨[rwv,r8f,r4w,rg,r8,rd4,r2O,rfE,ra7,rww],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[r44,r54,r7,rlz,r2O,ras,ra7,rwx,rg,rwy],[-6,10,6,2,2,12,6,10,14,1]⟩,⟨[r5m,ra,r7L,r0d,r3,rc7,r7,r9u,rcH,rcI],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[r2,r2m,r27,rap,r8Q,rwz,rfG,r7q,r7,rwA],[14,2,6,6,-6,10,12,10,2,1]⟩,⟨[r5m,r7L,r0d,r3,rc7,r7,r9u,rcH,ra,rcI],[6,2,10,6,-6,2,12,10,14,1]⟩]
theorem QS:WidePrice73.allOkay73 9 C69=true:=by decide +kernel
abbrev C70:_L:=[⟨[r3F,r0F,r3M,r2,r7,r6,r1,rc,r5,ry,ro,rh,rF,r1b,r0],[1,w3A,w8s,w8t,w8u,wk,wE,w6f,wK,w0b,wt,wx,wy,wz,wX]⟩,⟨[r3F,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w3A,w8v,wk,w8w,wE,w4d,wK,wX,w6g,wt,wx,wy,wz,w0w]⟩,⟨[r3F,r0F,r3M,r2,r7,r6,r1,rc,r5,ry,ro,rh,rF,r1S,r0],[1,w3A,w8s,w8t,w8u,wk,wE,w6f,wK,w0b,wt,wx,wy,wz,wX]⟩,⟨[r3F,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1S],[1,w3A,w8v,wk,w8w,wE,w4d,wK,wX,w6g,w0w,wt,wx,wy,wz]⟩,⟨[r3F,r0F,r3M,r2,r7,r6,r1,rc,r5,ry,ro,rh,r4Z,r1b,r0],[1,w3A,w8s,w8t,w8u,wk,wE,w6f,wK,w0b,wt,wx,wy,wz,wX]⟩,⟨[r3F,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r4Z,r1b],[1,w3A,w8v,wk,w8w,wE,w4d,wK,wX,w6g,w0w,wt,wx,wy,wz]⟩,⟨[r3F,r0F,r3M,r2,r7,r6,r1,rc,r5,ry,ro,rh,r4Z,r1S,r0],[1,w3A,w8s,w8t,w8u,wk,wE,w6f,wK,w0b,wt,wx,wy,wz,wX]⟩,⟨[r3F,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r4Z,r1S],[1,w3A,w8v,wk,w8w,wE,w4d,wK,wX,w6g,w0w,wt,wx,wy,wz]⟩,⟨[r3F,ru,rc,r1,r7,re,r0d,rb,r1e,r0h,r15,r4Z,rk,r0a,r0,rO],[3,w1l,w5c,wV,w5d,w5e,wdp,wdq,wK,wA,wn,wC,w1l,wD,wdr,wjC]⟩,⟨[r3F,ru,rc,r1,r7,re,r0d,rb,r1e,r0h,r15,r4Z,rk,r1S,r0,rO],[3,w1l,w5c,wV,w5d,w5e,wdp,wdq,wK,wA,wn,wC,w1l,wD,wdr,wjC]⟩,⟨[r3F,r1e,ru,rc,r1,r7,re,r0d,rb,r0h,roS,r5N,rk,r3N,r0,rbs],[3,wK,w1l,w5c,wV,w5d,w5e,wdp,wdq,wA,wn,wC,w1l,wD,wdr,0x203a7efbdf3b78527d83701fa]⟩,⟨[r3F,rk,r0n,r1,r2,r0b,r5,ri,rb,r0h,r1V,r11,r0J,r3N,r0,r8H],[1,w6h,w0K,wE,w6i,w4e,wK,w6j,w0b,wt,wx,wy,w6k,wz,w0w,w8x]⟩,⟨[r3F,rk,r0n,r1,r2,r0b,r5,ri,rb,r0h,r1V,r11,r0J,r1S,r0,r8H],[1,w6h,w0K,wE,w6i,w4e,wK,w6j,w0b,wt,wx,wy,w6k,wz,w0w,w8x]⟩,⟨[r3F,rk,r0n,r1,r2,r0b,r5,ri,rb,r0h,r1V,r4Z,r0J,r3N,r0,r8H],[1,w6h,w0K,wE,w6i,w4e,wK,w6j,w0b,wt,wx,wy,w6k,wz,w0w,w8x]⟩,⟨[r3F,rk,r0n,r1,r2,r0b,r5,ri,rb,r0h,r1V,r4Z,r0J,r1S,r0,r8H],[1,w6h,w0K,wE,w6i,w4e,wK,w6j,w0b,wt,wx,wy,w6k,wz,w0w,w8x]⟩,⟨[r3F,rk,r0n,r1,r2,r0b,r5,ri,rb,r0h,r1V,roT,r0J,roU,r0,rc8],[1,w6h,w0K,wE,w6i,w4e,wK,w6j,w0b,wt,wx,wy,w6k,wz,w0w,0xc63d03eec2cb4746a8b7d900]⟩]
theorem Qs:WidePrice73.allOkay73 16 C70=true:=by decide +kernel
abbrev C71:_L:=[⟨[r3F,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,r0h,r15,r0O,r0a,r20,rO],[9,wds,wdt,wdu,wdv,wdw,w8y,wdx,wdy,w8z,wdz,w8A,w1H,w8B,w8C,wdA,wdB]⟩,⟨[r3F,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r15,r0O,r7,r0a,r0,rO],[3,wK,w1l,w1l,w5c,w5e,wV,w1l,wdC,wdD,wA,wn,wC,w5d,wD,w0c,wdE]⟩,⟨[r3F,r2x,rc,r7,r6,r1,ru,r0S,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[1,w10,0x2d5d8ef4d60fdeacbeba62200,0x14debd0cd908f6eaa9f092c00,0x1d2bd4fc0b9d02f76fc1fbe00,wE,0x30a0d0900eb13e4b5e905ca00,0x50e94a53e4aa8ac6d0196a00,w0b,0x292bdcedfb6ceb87d346ce000,wt,wx,wy,w2s,wz,wX,w0U]⟩,⟨[r3F,r1x,r6,re,r1,ru,r8,r3,r4,r9,r0h,r15,r0O,rn,r0a,r0,rO],[1,w10,0x363414c7917d0237dfe468000,w2s,wE,0x21b5ba0f05669063c8711dc00,w6l,0x173cecc18036b632a2f6d0000,w2t,w1u,wt,wx,wy,w0s,wz,wX,w0U]⟩,⟨[r3F,r7K,rg,r6,r1,rc,rn,re,r4,r8,r0h,r15,r0O,r3,r0a,r0,rO],[1,w10,wjD,w8D,wE,w8E,w5f,wdF,w0b,w09,wt,wx,wy,0x3df7ccaeab3c908707e78000,wz,wX,w0U]⟩,⟨[r3F,r3u,r7,rc,r0S,r1,r6,r3,r4,r9,r0h,r15,r0O,re,r0a,r0,rO],[1,w10,0x3c080e4935e2ac02cfa844000,w4f,w6m,wE,w8F,0x2b923bead066959ef18ec6000,0x20d47308e65770d4e65d02000,0x91be371ad4bb621033b9ee00,wt,wx,wy,w2s,wz,wX,w0U]⟩,⟨[r3F,r1k,r4,r7,r8,r1,r3,r6,rc,re,r0h,r15,r0O,rn,r0a,r0,rO],[3,w5g,w0h,0xb0a72fa1f0e5814feaf57d400,wdG,wV,0x50949e3b230b2e97147dcea00,wjE,w0G,w2u,wA,wn,wC,w8G,wD,w0c,w2v]⟩,⟨[r3F,r1y,r4,rn,r6,re,r1,r3,r7,r8,r0h,r15,r0O,rc,r0a,r0,rO],[3,w8H,w0h,w0s,wjF,w2u,wV,0x63f20e31b88e1bc146f626a00,0xd7620f8f1beb5ba44fe62d400,wdG,wA,wn,wC,w0G,wD,w0c,w2v]⟩,⟨[r3F,r00,r8,r3,r6,r1,rc,r1v,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[5,wdH,wjG,0xfa9bbf5bfb34566ff408e9580,0x1526d6d48149caf91c58bd8400,w11,w4g,wdI,w19,0x134ebd08c4098c5c57fdca2a00,w0L,w0M,w0N,wdJ,w0O,w29,w4h]⟩,⟨[r3F,r00,r1K,r3,r8,r1,rc,r6,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[5,wdH,wdI,0x23fce597dee85311621394b80,wjH,w11,w4g,wdK,w19,wdL,w0L,w0M,w0N,wdJ,w0O,w29,w4h]⟩,⟨[r3F,r00,r1p,r3,r8,r1,rc,r6,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[5,0x30d80937a79b2bad3ef3dd40,wjI,0x1b0b9c8508652842c6a95bdc0,0xa3fbb3d88612436c1ee1d7900,w11,w4g,wdK,w19,wdL,w0L,w0M,w0N,0x25ed5ad7532ff10d318be9b00,w0O,w29,w4h]⟩,⟨[r3F,r1w,r8,r3,r6,r1,rc,r00,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[65,0x7276da8ab9c223ee2bb60b00,0x9dd40b13bad78c80047b9b8200,0x17a6acdf9f0ac8bcfe8d854c00,0x95c6e9c2d592f759f0b283ac00,wdM,wjJ,wdN,wdO,0x3abbf65cf07808566a777da800,wdP,wdQ,wdR,0x376862c2c17fa992e3a5ca3c00,wdS,wdT,wdU]⟩,⟨[r3F,r1t,r8,r00,r3,r1,rc,r6,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[35,wjI,0x52ebba0646cbf3018fc7956200,wjK,0xea07b5016b53efdc77b49f500,0x66beec98aeec70dec3028aa5b,0x3634af134943957d5222455600,0x5576e04bab6e61298685a09800,0x33e3ba1accc9a86980d908d600,0x2941abf78fe1950d0815322000,0x78364de7467cd990c4e455630,0x9ec994c0222596e8b96d5720,0x51104655c6750d71f07a07de6,0x1bc57315c088eef807f1fd5000,0x27bd382ce4ea9a7e1a92f6efd,0x69e6fc4c81a400fec402214000,-0x1e8f62bee3f318de33410c81ba]⟩,⟨[r3F,r1x,r3,r7,r8,r1,re,rn,r4,r9,r0h,r15,r0O,r6,r0a,r0,rO],[1,w10,0x38f2a6d0859d46966b67edc00,wjL,w6l,wE,w2s,w0s,w2t,w1u,wt,wx,wy,wjM,wz,wX,w0U]⟩,⟨[r3F,rn,r1a,r6,r1,r9,re,rx,r7,r4,r0h,r15,r0O,r8,r0a,r0,rO],[1,w0s,w10,w8I,wE,w1u,w2s,0x125a9133aeb80e82c011a400,0x953243a4a445948f97933800,w2t,wt,wx,wy,w5f,wz,wX,w0U]⟩,⟨[r3F,r3u,r6,r00,r1,r9,re,rx,rc,r4,r0h,r15,r0O,r8,r0a,r0,rO],[1,w5g,w8I,w5g,wE,0x1899d69d581ada42c5357ee00,0xa1d294a7c955158da032d400,wjN,0x2dc9e0803e8ea60fe17c400,0x30526634912694f6a856e2000,wt,wx,wy,0x244f31ee58557caf1ea1a5000,wz,wX,w0U]⟩,⟨[r3F,r1k,r6,r3,re,r1,r9,rn,r7,r4,r0h,r15,r0O,r8,r0a,r0,rO],[3,w5g,wjE,wdV,w2u,wV,w0G,w8G,0x1bf96caedecd0bdaec6b9a800,w0P,wA,wn,wC,w1v,wD,w0c,w2v]⟩,⟨[r3F,r1y,r6,rn,r3,r1,r9,re,r7,r4,r0h,r15,r0O,r8,r0a,r0,rO],[3,w8H,wjF,w0s,wdW,wV,w0G,w2u,0x42b44c9c09d2e62f515c4a800,w0P,wA,wn,wC,w1v,wD,w0c,w2v]⟩,⟨[r3F,r00,r2N,r6,rc,r1,r2,r4,rg,rj,r0h,r15,r0O,r7,r0a,r0,rO],[1,w10,w5f,w8D,w0K,wE,0x1c9db6a2ae7088fb8aed82c00,w0b,w0K,w6m,wt,wx,wy,0xb3005118e47805590b466c00,wz,wX,w0U]⟩,⟨[r3F,r2y,re,r7,r0S,r1,r6,rk,r4,r9,r0h,r15,r0O,r8,r0a,r0,rO],[1,w10,wdX,wdY,w6m,wE,w8F,w4f,w2t,w1u,wt,wx,wy,w4f,wz,wX,w0U]⟩,⟨[r3F,r02,r4,r3,rc,r1,ru,r1v,r6,r8,r0h,r15,r0O,rK,r0a,r0,rO],[5,0xa1d294a7c955158da032d40,w19,0x82ea1505e7293b2ea18583940,w4g,w11,0xad6c95b1c9e45b6958b446280,wjO,0xbe49bed0822d9f868ddf83380,wjG,w0L,w0M,w0N,0x5ca92c8e56d494ce37fac1f80,w0O,w29,w4h]⟩,⟨[r3F,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r0h,r15,r0O,r6,r0a,r0,rO],[1,w0s,w10,w2s,wjL,wE,0x4cbe88164cf40e845ea747000,w6l,w2t,w1u,wt,wx,wy,wjM,wz,wX,w0U]⟩,⟨[r3F,r1K,r6,r7B,r3,r1,r8,rc,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[5,wdI,wdK,wdH,0x439806a0a43af1470b5d82200,w11,wjH,w4g,w19,wdL,w0L,w0M,w0N,wdJ,w0O,w29,w4h]⟩,⟨[r3F,r1a,r6,r8,r3,r1,rn,rc,r4,r7,r0h,r15,r0O,re,r0a,r0,rO],[1,w10,w8I,wjP,wjQ,wE,w0s,w1u,w0b,wjR,wt,wx,wy,w2s,wz,wX,w0U]⟩,⟨[r3F,r02,r1p,r3,re,r1,r6,r8,ru,r4,r9,r0h,r15,r0O,r0a,r0,rO],[11,w2N,0x7bef995d5679210e0fcf0000,0x20eba4bccaf82cc7bc32fc000,0xbcb6860db076337a280451c00,0x204aa2215b8c237935f97c083,0x1f84110bffa3131de2f14d6000,0x14c23fb382b0ed33224cdccc00,0x7238f321fe616dda8021b9400,0x2158210e7bf5887bbea6c0cc00,0x11093e5684bd7820127fcca600,0x25c7ec9924c8271edecb6b4b0,0x31e795267121c1b6db30fe20,0x197a24bbdf495bff3cf3270b6,0xc7d4c2b5de35520517ea5615,0x2148986fd0f907a086bed74000,-0x99ac7434ef4a16a67e13e71ea]⟩,⟨[r3F,r1w,r8,r3,r6,r1,rc,r02,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[125,0x10d625a3f65d98d3fbf78cb00,0x1469b5a9a4c86b80386a99c9a00,0x4a58b1d81a36fdb24713a6e400,0x11c2f28dcb970a51d9c55848c00,0x16ef303d82795931b93e481745,0xc19795d72a3a839b00c389ea00,wdN,0xb951e1cd6daba29d5e74d66a00,0x6940e37ed0cdf1aeddce8a2800,0x1ad543acc44e276bbe3c1c33d0,0x23719134079f3f663bacfa4e0,0x121834456e958e6e011b3d2f5a,0x8e26dfbcc92d88a11819211800,0x8deced329f45de9dcc9f28c63,0x17a38f2c81825282029be76c000,-0x6d24a9ce52ad58d06de8513d06]⟩,⟨[r3F,r1k,r8,r7,re,r1,r6,rn,ru,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,w5g,w1v,w8J,w2u,wV,w8K,w8G,wdV,w0P,w0G,wA,wn,wC,wD,w0c,w2v]⟩,⟨[r3F,r1t,r8,r02,r3,r1,rc,r6,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[65,wjO,0xa74f61c98fa388c350de95ee00,wjK,0x2e06b0c9630443959b83f64100,wdM,wjJ,0x9eb832d5ac1622288c1cbc8800,wdO,0x4c9e88829d7e5df3a14bef6000,wdP,wdQ,wdR,0x48a7fe52080e19066e1d0f9e00,wdS,wdT,wdU]⟩,⟨[r3F,r1y,r8,rn,r7,r1,r6,re,ru,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,w8H,w1v,w0s,w8J,wV,w8K,w2u,wdW,w0P,w0G,wA,wn,wC,wD,w0c,w2v]⟩,⟨[r3F,r02,r2,rk,rc,r1,r0j,r1v,rg,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,wjS,0x3ae2593477e5e04dbbe1ce7100,0xd6b8ea42e63a0efbf0f554500,0x2e845998f2da47dfe33d7a4080,w2O,0x5bae9ce8133f15bfaf67b14b80,wjT,0x2e926645f00ceb0b36efdda500,w4i,w2P,w2Q,w2R,0x3927a998f099d358e7b72e6500,w2S,w3B,w5h]⟩,⟨[r3F,r02,r1K,rrA,rk,r1,r0j,r2,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[5,0x312eeee96bddb8474364d5c0,wjU,0x201b8bcec5f14af35661f6fc0,0x12864c16d348742e92fe947000,w11,0x2a626ef64e3522587e0981d900,0x1ebbd9d87e0f145913ed191800,wjV,w19,w0L,w0M,w0N,0x10796ed25adb15721450603280,w0O,w29,w4h]⟩,⟨[r3F,r02,r1p,rk,r0j,r1,r2,r01,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,wjS,wjT,0x3befe83d213de8cfa24ccf8580,wjW,w2O,0x609091822191c94f25185d7d80,0x22e81fc53b24621f4a8891ac0,0x27eac6f6fa90d24eb1917b8bc0,w4i,w2P,w2Q,w2R,0x32800a49fb1dba9c6258cc4bc0,w2S,w3B,w5h]⟩]
theorem Q8:WidePrice73.allOkay73 17 C71=true:=by decide +kernel
abbrev C72:_L:=[⟨[r3F,r1w,r0j,rk,r01,r1,r2,r02,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,0xe2368787516fe30c33e4520,wjW,0x3c7d4a51d5d0cebd89ed3e38c0,0x2753306adfbb918e878c07460,w2O,0x60032f6d6cfee3613d77eeca40,0x938cccbc439928d5ca2e8140,0x2716b3d7ebb47969d620d57ee0,w4i,w2P,w2Q,w2R,0x32c6bb5455672d93562903a560,w2S,w3B,w5h]⟩,⟨[r3F,r1t,r02,rk,r1,r2,r01,r0r,ri,r4,r0h,r15,r0O,r0j,r0a,r0,rO],[65,wjU,0x29ba8f2cb647057fff29b6500,0x1094018829dc94179763bd64300,wdM,0x1a7f84b5849df63a2025892cb00,0xc371dacf18dad8dffa7264980,0xe146fa322587f87d387b2b7380,0xa4b09ef7a92d6bb9c465458780,wdO,wdP,wdQ,wdR,0x224ca1a2f266726c6c7f9dd3800,wdS,wdT,wdU]⟩,⟨[r3F,r09,r4,r3,rc,r1,r1v,r6,r8,ru,r0h,r15,r0O,rK,r0a,r0,rO],[15,wjX,w4i,0x165fa0121a93a69ea77259f300,wjY,w2O,wdZ,0x2348b02a2f8ab8bbc215c8d600,0x1b3357d1bf2fb5f5155babea00,0x1f54f13a9b41519b57156dda00,w2P,w2Q,w2R,wjZ,w2S,w3B,w5h]⟩,⟨[r3F,r09,r1K,r3,r8,r1,rc,r6,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[15,wjX,wdZ,0x8b91d1d0620b9769cf84ab900,0x2a31d3e1a46bcae0e08b804600,w2O,wjY,0x24a0a9450053e07f82cb8df800,w4i,0x11ae6e4586ce64734c9b5ea000,w2P,w2Q,w2R,wjZ,w2S,w3B,w5h]⟩,⟨[r3F,r1a,r3,r8,rn,r1,rc,r6,r4,r7,r0h,r15,r0O,re,r0a,r0,rO],[1,w10,wjQ,wjP,w0s,wE,w1u,w8I,w0b,wjR,wt,wx,wy,w2s,wz,wX,w0U]⟩,⟨[r3F,r09,r1p,ru,r8,r1,r6,re,r4,r9,r0h,r15,r0O,r3,r0a,r0,rO],[5,0x173cecc18036b632a2f6d000,wjN,0x47b9727a2f72301feddbdcc00,0x96f9151987ef7745568c17400,w11,0xde9acffd61a9ba2de1492c000,0x62fb665ce4b1e7a5c03cbe400,wk0,w4g,w0L,w0M,w0N,0x26badfed2b05da5464f0b000,w0O,w29,w4h]⟩,⟨[r3F,r1w,r6,r3,r8,r1,rc,r09,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[95,wdZ,0xd8fb094fc781ce3bc684041c00,0x30ffaf5bdca0e337a2d0961800,0x10b3b933fbc0004e58e1e2c6600,0x116e1a6c2ff5d325ca3992f2f7,0x932148eb3492dee67138730e00,wdN,0x8cd7d491e2b5a48c14963c8e00,0x51fe6cede0a2fd02a42303e800,0x1464a412a9ac097ad84229e9f0,0x1aefe93c05caf2be5650435a0,0xdc079a5688624910b14b39ede,0x758a898e4f934314d44821ec00,0x6bdd0630b67cc7e89145c2d41,0x11f72f5f43b4f706a5d2a5a4000,-0x52f2e773d86f437fafb08fa942]⟩,⟨[r3F,r1k,re,ru,r8,r1,r6,rn,r4,r9,r0h,r15,r0O,r7,r0a,r0,rO],[3,w5g,w2u,wdV,w1v,wV,w8K,w8G,w0P,w0G,wA,wn,wC,w8J,wD,w0c,w2v]⟩,⟨[r3F,r1t,r3,r09,r8,r1,rc,r6,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[25,0x17fd934ca1f9bb12deb2ed60,0xf29cb065e6e60a4d8bfd00d80,0x6369d7ac1685c2698103bf80,0x46530bcd675e5221763dd5ca00,w8L,0x26b7eac4a20bb3ebccf3e86200,0x3d0bc4c855e120d484a8974800,w8M,0x1d780d1e8b57fcc02a58486000,w8N,w8O,w8P,0x1eee8ffd07779863cc12fb7400,w8Q,w8R,w8S]⟩,⟨[r3F,r1y,ru,rn,r8,r1,r6,re,r4,r9,r0h,r15,r0O,r7,r0a,r0,rO],[3,w8H,wdW,w0s,w1v,wV,w8K,w2u,w0P,w0G,wA,wn,wC,w8J,wD,w0c,w2v]⟩,⟨[r3F,r09,r2,rrA,rc,r1,r4,r1v,r0j,rg,r0h,r15,r0O,r0r,r0a,r0,rO],[25,wk1,0x429da164cacc0a57192b36b000,0x17c673d38d9a491cbffe5c3700,0x566c2024cf7b90c0e191035400,w8L,w8M,we0,0x99112ae89511153949b5d88400,0x5f686ac05adfb9aa293a35e400,w8N,w8O,w8P,0x618c3161d243a2bae53e322400,w8Q,w8R,w8S]⟩,⟨[r3F,r09,r1K,rk,r0j,r1,r2,rrA,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,0xc4bbbba5af76e11d0d935700,we0,0x3792e44479d95c8bb8fbbd5000,0x8aae4ce19fe75e3a2de827a400,w2O,0x5c338d897a2d3d0b3bc74b4800,0xad2bf8b90a5e50c95c7372f00,0x2e764cebf5a7a4b48f8b16dc00,w4i,w2P,w2Q,w2R,0x372fcc766b353bee96d6f1a400,w2S,w3B,w5h]⟩,⟨[r3F,r09,r1p,rk,r0j,r1,r2,r01,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[25,wk1,we0,0x6e3293f85d15d9dda18f5f8b00,wk2,w8L,0xab3e58c0b2f6fab22637f6d300,0x8c98bc31e55ca7a614b3cad80,0x3313323fe916086876061abb80,w8M,w8N,w8O,w8P,0x64c3e0887bae83b2b206cf6980,w8Q,w8R,w8S]⟩,⟨[r3F,r1w,r01,rk,r0j,r1,r2,r09,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[45,we1,0xf89e3bdca5b7a628e1a7ed980,0xc5cc744902430a68472835a300,0x19d41f856a540a5ed3f77273800,0x841a0b9fbc54911e6870fb675,0x13249f8f0e603f1862a6a37b100,0x24e3332f10e64a35728ba0500,0x5cc53b8a81e47ef60451c80780,0x42b713d95070fd19eecde6ca00,0x9a8ef6727f32ce958f6eb6ed0,0xcc27bf402be72fbd80b126e0,0x68397f009171ecb7109ce58ba,0xb3b4d1f9eec073cdad7eabeb80,0x3317da82dd2da20fd90618eb3,0x8828fb3dcb409390b2de2ac000,-0x274aa387b75d1ff91d53a25da6]⟩,⟨[r3F,r1t,rk,r09,r0j,r1,r2,r01,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[25,0x474b07d2a55879baa021920,0x6e8bb1c224648875cad7898180,0x14dd47965b2382bfff94db280,wk2,w8L,0xab97768a7a45a94a4f8020c980,0x8f61aa801fd21c675ef51a8c0,0x328d85913e2002843819dbc9c0,w8M,w8N,w8O,w8P,0x64f06f6d5f55dafec6aae464c0,w8Q,w8R,w8S]⟩,⟨[r3F,ru,rk,r12,r8,r1,r6,re,rb,rc,r14,r0h,r15,r0O,r1S,r20,rO],[9,wdt,wdu,wdv,wdw,w8y,wdx,wdy,w8z,wdz,wds,w8A,w1H,w8B,w8C,wdA,wdB]⟩,⟨[r3F,rn,rk,rc,re,r1,r1H,r4,r9,r1e,r0h,r15,r0O,r7,r1S,r0,rO],[3,w1l,w1l,w5c,w5e,wV,w1l,wdC,wdD,wK,wA,wn,wC,w5d,wD,w0c,wdE]⟩,⟨[r3F,r6,r7,re,r1,ru,r8,r4,r9,r2x,r0h,r15,r0O,rn,r1S,r0,rO],[1,wk3,wk4,w2s,wE,wk5,w6l,w2t,w1u,w10,wt,wx,wy,w0s,wz,wX,w0U]⟩,⟨[r3F,rc,r7,r6,r1,rk,rj,r4,rg,r00,r0h,r15,r0O,rn,r1S,r0,rO],[1,w0K,wk6,w8D,wE,wdF,wk7,w0b,w0K,w10,wt,wx,wy,w5f,wz,wX,w0U]⟩,⟨[r3F,re,r7,r0S,r1,r6,rk,r4,r9,r2y,r0h,r15,r0O,r8,r1S,r0,rO],[1,wdX,wdY,w6m,wE,w8F,w4f,w2t,w1u,w10,wt,wx,wy,w4f,wz,wX,w0U]⟩,⟨[r3F,r1e,rk,rc,re,r1,rn,r4,r9,r02,r0h,r15,r0O,r2,r1S,r0,rO],[75,wk8,wk9,wka,wkb,wkc,wkd,wke,wkf,wkg,wkh,wki,wkj,wkk,wkl,wkm,wkn]⟩,⟨[r3F,r1e,rk,rc,re,r1,rn,r4,rg,r09,r0h,r15,r0O,r2,r1S,r0,rO],[15,we1,wko,wkp,wkq,w2O,wkr,wks,wkt,wku,w2P,w2Q,w2R,wkv,w2S,w3B,wkw]⟩,⟨[r3F,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,r0h,r8X,r5N,r3N,r20,r3V],[9,wds,wdt,wdu,wdv,wdw,w8y,wdx,wdy,w8z,wdz,w8A,w1H,w8B,w8C,wdA,wdB]⟩,⟨[r3F,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r8X,r5N,r7,r3N,r0,r3V],[3,wK,w1l,w1l,w5c,w5e,wV,w1l,wdC,wdD,wA,wn,wC,w5d,wD,w0c,wdE]⟩,⟨[r3F,r2x,r6,r7,re,r1,ru,r8,r4,r9,r0h,r8X,r5N,rn,r3N,r0,r3V],[1,w10,wk3,wk4,w2s,wE,wk5,w6l,w2t,w1u,wt,wx,wy,w0s,wz,wX,w0U]⟩,⟨[r3F,r00,rc,r7,r6,r1,rk,rj,r4,rg,r0h,r8X,r5N,rn,r3N,r0,r3V],[1,w10,w0K,wk6,w8D,wE,wdF,wk7,w0b,w0K,wt,wx,wy,w5f,wz,wX,w0U]⟩,⟨[r3F,r2y,re,r7,r0S,r1,r6,rk,r4,r9,r0h,r8X,r5N,r8,r3N,r0,r3V],[1,w10,wdX,wdY,w6m,wE,w8F,w4f,w2t,w1u,wt,wx,wy,w4f,wz,wX,w0U]⟩,⟨[r3F,r02,r1e,rk,rc,re,r1,rn,r4,r9,r0h,r8X,r5N,r2,r3N,r0,r3V],[75,wkg,wk8,wk9,wka,wkb,wkc,wkd,wke,wkf,wkh,wki,wkj,wkk,wkl,wkm,wkn]⟩,⟨[r3F,r09,r1e,rk,rc,re,r1,rn,r4,rg,r0h,r8X,r5N,r2,r3N,r0,r3V],[15,wku,we1,wko,wkp,wkq,w2O,wkr,wks,wkt,w2P,w2Q,w2R,wkv,w2S,w3B,wkw]⟩,⟨[r2L,r2,r1c,rj,r2z,r1,re,r5,rb,rR,rcJ,r77,ri,r2d,r0,r0V],[1,0x3ba2fde5acb5963a21d8fb800,w0K,w6n,wk,wE,0x3b4759e2a41b0d61d661db000,wK,w0b,wt,wx,wy,w0K,wz,w0w,0x4063f60606aaa1a4df1295998]⟩,⟨[r2L,rd,r6Y,rj,r2,re,r1,ra,r1c,r5,ri,rb,rR,rcJ,r2u,r2d,r0,r0V],[3,wk,wkx,w12,wk,w1I,wV,wk,w0Q,w09,w1a,w0h,wA,wn,wC,wD,w0S,w6o]⟩,⟨[r2L,rd,rO,re,r2,r1,ra,rj,r1c,r5,ri,rb,rR,r7Y,r2u,r2d,r0,r0V],[3,wk,w8T,w1I,wk,wV,wk,w12,w0Q,w09,w1a,w0h,wA,wn,wC,wD,w0S,w6o]⟩]
theorem Qf:WidePrice73.allOkay73 17 C72=true:=by decide +kernel
abbrev C73:_L:=[⟨[r2L,r5,rd,rf,rj,r78,r33,ra,r05,r2,ri,rb,rh,ri1,r2u,r2d,r0,ri2],[3,w09,wk,w1I,0xc822ceed6a16b2a21f71ff1fd,0x531e2760c2ae4443613b7da03,w3C,wk,wV,we2,w1a,w0h,wA,wn,wC,wD,w0S,wkx]⟩,⟨[r2L,rq,rx,rr,r6a,ra,r1z,r5F,rd,r5,r9,r9O,r05,ra5,rbt,r4,r0,r8x],[1,wky,w6n,wkz,w4d,w8U,w3D,wkA,w8U,wK,w1u,wz,wE,wy,wt,w2t,wX,wx]⟩,⟨[r2L,rq,rr,r3M,r1z,r2,r5,rj,r9O,r05,ra5,rbt,r7X,r4,r0,r8x],[1,w8V,w6p,w0K,w3D,wkB,wK,w4j,wz,wE,wy,wt,wk,w0b,wX,wx]⟩,⟨[r2L,rd,rr,r0d,ry,r1z,ra,rq,r5,rj,r9O,r05,ra5,rbt,r2,rb3,r0,r8x],[3,wk,w8W,w8X,w0h,w3C,wk,w0V,w09,we3,wD,wV,wC,wA,w6q,w0Q,w0c,wn]⟩,⟨[r2L,rx,r2,rr,rq,r1z,ra,rd,r5,rb,r0b,r9O,r05,ra5,rbt,rN,r6a,r8x],[1,w6n,0x38c1219d0a5faa14fca90000,0x77d18e04a6fd789d24fd1400,-0xcaba03e63dd7058695cf7bf8,w3D,w4j,w4j,wK,wX,we4,wz,wE,wy,wt,w0w,0x2e5ed2e4e8a76008a5da86c00,wx]⟩,⟨[r2L,rq,rx,rb,rr,r1z,r2,r5,r7X,r3M,r9O,r05,ra5,rbt,rN,rj,r8x],[1,w8V,wkC,wX,w6p,w3D,wkD,wK,wk,we4,wz,wE,wy,wt,w0w,w4j,wx]⟩,⟨[r2L,rb3,rf,r2,r1z,ra,rd,r5,ri,r4,r9O,r05,ra5,rbt,rq,rj,r0,r8x],[3,w0Q,w1I,we2,w3C,wk,wk,w09,w1a,w0h,wD,wV,wC,wA,w0V,wkE,w0c,wn]⟩,⟨[r2L,ri3,r2,r7,r6i,r1z,ra,ri,rd,r05,ry,rR,r5N,r3N,r5,r1f,r0,rj],[3,w0Q,w6q,0x53c34baec36064861354b8c00,w8T,w3C,wk,w8X,wk,wV,w0h,wA,wn,wC,w09,wD,w0c,w12]⟩,⟨[r2L,roV,r5,r0d,rd,r1z,ra,rr,r2,r05,ry,rh,r0O,r0a,rj,r2d,r0,r7o],[3,w0Q,w09,w8X,wk,w3C,wk,w8W,w6q,wV,w0h,wA,wn,wC,w12,wD,w0c,w8T]⟩,⟨[r2L,r5,r6Z,rj,ra,r1z,rd,ry,r2,r0d,rr,rR,r4Z,r1S,r05,r2k,r0,r4c],[3,w09,w0Q,we3,wk,w3C,wk,w0h,w6q,w8X,w8W,wA,wn,wC,wV,wD,w0c,w8T]⟩]
theorem QD:WidePrice73.allOkay73 17 C73=true:=by decide +kernel
abbrev C74:_L:=[⟨[r2L,r2i,r1O,rj,rd,rX,r1,ra,r2,rg,r5,rp,rb,rR,rcJ,r77,r2d,r0,r0V],[5,0x115340c122c2b62190dbdbb00,w0Q,w4k,w13,w1b,w11,w13,w1b,w3E,w0s,w3F,w19,w0L,w0M,w0N,w0O,w2w,w2T]⟩,⟨[r2L,rd,r2i,rj,r7,r2,r1,ra,rp,r1O,r5,rb,rg,rR,rcJ,r2u,r2d,r0,r0V],[5,w13,0x1ce7dd16884125c420ed4a86a,w4k,w1b,w1b,w11,w13,w0Q,w0Q,w0s,w19,we5,w0L,w0M,w0N,w0O,w2w,w2T]⟩,⟨[r2L,rd,rO,rj,r7,r2,r1,ra,rp,r1O,r5,rb,rg,rR,r7Y,r2u,r2d,r0,r0V],[5,w13,w4l,w4k,w1b,w1b,w11,w13,w0Q,w0Q,w0s,w19,we5,w0L,w0M,w0N,w0O,w2w,w2T]⟩,⟨[r2L,r1q,r0q,rf,rj,r78,r33,rp,r05,r2,ri,rb,rR,ri1,r2u,r2d,r0,rbs],[1,w8Y,wK,we6,we7,we8,w3D,wK,wE,we9,w8E,w0b,wt,wx,wy,wz,w0w,0x902f0768bfdff1597e94e11e]⟩,⟨[r2L,r1q,r0q,rf,rp,rj,r78,r33,rb,r05,ri,r2,rR,r1U,r2u,r2d,r0,rh2],[1,w8Y,wK,we6,wK,we7,we8,w3D,w0b,wE,w8E,we9,wt,wx,wy,wz,w0w,wkF]⟩,⟨[r2L,r1q,r0q,rf,rp,rj,r78,r33,ri,r05,r2,rb,rR,r7Y,r2u,r2d,r0,r5G],[1,w8Y,wK,we6,wK,we7,we8,w3D,w8E,wE,we9,w0b,wt,wx,wy,wz,w0w,wkF]⟩,⟨[r2L,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,rb,rh3,ri4,r3N,r2d,rcK,r0,r0V],[3,wk,w0V,w1I,wk,w2a,wV,wk,w12,w09,w1a,w0h,wkG,wn,wC,wD,wA,w0S,w6o]⟩,⟨[r2L,rd,rq,re,r2,rT,r1,ra,rj,r5,ri,rb,re2,rkr,r0V,r1S,r1f,r0,rb4],[3,wk,w0V,w1I,wk,w2a,wV,wk,w12,w09,w1a,w0h,wn,w2a,w6o,wC,wD,w0S,wA]⟩,⟨[r2L,rd,rq,re,r2,rks,r1,ra,rj,r5,ri,rb,r0V,rT,r1S,r1f,rcK,r0,r8x],[3,wk,w0V,w1I,wk,wkG,wV,wk,w12,w09,w1a,w0h,w6o,w2a,wC,wD,wA,w0S,wn]⟩,⟨[r2L,rd,rq,re,rr,rT,r1z,ra,rj,r5,rb,r9O,r05,ra5,rbt,rcd,r0d,r0,r8x],[3,wk,w0V,w6r,w0Q,w2a,w3C,wk,w12,w09,w0h,wD,wV,wC,wA,w2a,w1a,w0S,wn]⟩,⟨[r2L,rq,rrB,rj,r1z,ri,r6c,ry,rp,r9O,r05,ra5,rbt,r0I,r0b,r1n,r0,r8x],[1,wkH,wkI,wkJ,w3D,0x6327e2e30a0c689e6753a5400,wK,0x94b024824c5d455f9036d3200,w0s,wz,wE,wy,wt,0x75389b553de9f89acc1880000,wkK,wkL,wX,wx]⟩,⟨[r2L,rd,rq,re,rT,r1z,ra,r2,rj,r5,ri,r4,r9O,r05,ra5,rbt,rcd,r0,r8x],[3,wk,w0V,w1I,w2a,w3C,wk,wk,w12,w09,w1a,w0h,wD,wV,wC,wA,w2a,w0c,wn]⟩,⟨[r2L,rd,rb,rp,r1E,rj,r1,ra,re,r0V,rm,r5,rh,roW,r2u,r1f,r0,r3V],[15,0x27e53bdcd25d8f85889783000,w4i,wjV,we5,0x343c2f570bb7f3f676aa41b800,w2O,0x267483d6b5e14e0c13f9227800,w3E,0x2260d583f21be65837d7a2b7e8,-0x2177dc5b1b959c1b62e6321800,w5f,w2P,w2Q,w2R,w2S,0x1725f7cc28efdcd2415ac15200,0x637a13379b81e4483ad2f201e]⟩,⟨[r2L,r5,r1E,rm,roj,rU,r6i,r1,ra,rr,rj,r0V,rp,ry,rR,r5N,r3N,r1f,r0],[1,wK,wkM,wkN,wkO,0x42da47184e5e6fe6195bd7000,wkP,wE,wkQ,0x130d83e6d3ac71a607a1f0400,wkR,wkS,0xa0cb305f17947c6725c4c800,w0b,wt,wx,wy,wz,wX]⟩,⟨[r2L,rj,rm,rd,r3w,re,r1,rwB,r5,r0V,ra,r0d,ry,rR,r5N,r3N,r1f,r0,r6i],[7,0x20c476a5e67084a249831bbc00,-0x164fe83cbd0e681241eecc1000,wkT,0x164fe83cbd0e681241eecc1000,0x79240d4bfc9067e676921c00,0x148c95b822fc1692f3cd4eedf,w0Q,wkU,0x1d6e333fe26aff45308d821b28,wkT,0x2a702a126f387f292131527800,0xa60bed228f521aeb35e9b5e00,wkV,wkW,wkX,wkY,wkZ,0x4045b1b0f0e1bdc9e9cc2540e]⟩,⟨[r2L,rN,r1E,rm,roj,rX,r6i,r1,ra,rr,rj,r0V,rp,r5,rR,r5N,r3N,r1f,rb],[1,w0w,wkM,wkN,wkO,0x9fda2e8346565f9a0ff4b000,wkP,wE,wkQ,0x1d0b26cf0811d79fa8a13b400,wkR,wkS,wl0,wK,wt,wx,wy,wz,wX]⟩,⟨[r2L,r0w,rm,r2,rf,r6i,r1z,rdZ,r5,ri,r4,rR,r5N,r3N,r28,r1f,r0,r05],[1,0x18fabc7c79fcf9122018df800,wk,0x72090157b9c63a16bcda90000,0x224c9d662a1e144fb648fb800,wl1,0x5b6e06bcb94c94ff0697471ff,w13,wK,w0K,w0b,wt,wx,wy,wk,wz,wX,wE]⟩,⟨[r2L,ra,rm,r1E,rU,re,r1,rj,r5,r0V,rp,ry,rh,r0O,r0a,r2d,r0,r7o],[5,wl2,w4m,w13,0x1151ad7c50cd2da8c67e562400,w6s,w11,wl3,w0s,w2T,0x454d03048b0ad886436f6ec00,w19,w0L,w0M,w0N,w0O,w29,w4l]⟩,⟨[r2L,rj,rm,ri,rd,r3w,roX,r1,r5,r0V,r0d,ry,rh,r0O,r0a,ra,r2d,r0,r7o],[1,w6n,-0x31eae4feb94d5aa9f5a516c00,0x286159c3fedacd4cd230b400,w4e,w4d,0x17b267b13cafd6ea944105c00,wE,wK,0x411b3e0c17dfb3557600d6998,0x5e7a4a8de2dc9a64a34db1400,w0b,wt,wx,wy,w4e,wz,wX,0x90060fbd4b3d7e912bf3b602]⟩,⟨[r2L,ra,rm,r1E,rX,re,r1,rN,r5,r0V,rr,rp,rb,rh,r0O,r0a,r2d,rj,r7o],[5,wl2,w4m,w13,wl4,w6s,w11,w2w,w0s,w2T,wl4,0x4b5094b163690016d107800,w29,w0L,w0M,w0N,w0O,wl3,w4l]⟩,⟨[r2L,r9,rm,rd,r28,r2,r1,r5,ra,r0V,rj,ri,r4,rh,r0O,r0a,r2d,r0,r7o],[5,0x46321d0c208d2ea3001940000,w4m,w13,w4m,w1b,w11,w0s,w13,w2T,w4k,w3F,0xbccceb003dc7d4266fc02fa00,w0L,w0M,w0N,w0O,w29,w4l]⟩,⟨[r2L,r05,rm,rok,r1E,rU,rr,r1z,r2,ra,r5,rj,ry,rR,r4Z,r1S,r2k,r0,r4c],[1,wE,-0xee8bf796b2d658e88763ee00,0x22a6818245856c4321b7b7600,0xee8bf796b2d658e88763ee00,wl5,0x31339cf8a81848f95eb6d5c00,0x1f989e4363c33a7d3d1cddff,0x1419660be2f28f8ce4b899000,wk,wK,w4j,w0b,wt,wx,wy,wz,wX,0x32ab01047ae8464808cc2102]⟩,⟨[r2L,r05,rm,rok,rb,rj,rr,r1z,r2,ra,rN,rp,r5,rR,r4Z,r1S,r2k,r1E,r4c],[1,wE,-0xeff57a606cb3841c281c1200,0x2280d937ecd3b7c3164f33a00,wX,0x197480bafcbf45840e4a03000,w6g,0x1cc598aff008e415fbac95ff,0x13fb45d068cacbf341fe96000,0x1de08f10936eace9e2497f400,w0w,wl0,wK,wt,wx,wy,wz,0xef0478849b75674f124bfa00,0x32e7417b6f37cd7b4e402702]⟩,⟨[r2L,rf,r0q,r05,r1z,r6Z,r2,ri,rp,rm,r4,rR,r4Z,r1S,r28,r2k,r0,r4c],[1,0x4af73bb8ca7dd3285378e7800,wK,wE,0x89e7e03fb9ba01644c84e71ff,wl6,0x5eab916124434cec8a6238000,0x1a076e3a771ea927ee8b63800,0x7d7f0eb133162e33e8b86400,w8Y,w0b,wt,wx,wy,0x3af69e39f468ffaeba2f98000,wz,wX,-0x8292c77589bf76b342cd55fe]⟩,⟨[r2L,r1C,rp,re,rH,rE,r1z,rj,r05,rm,rb,rg,rh,r1U,r0D,r1f,r0q,r4S],[27,w8Z,w90,w91,w92,w93,w94,w95,wea,w96,w97,w98,w99,w9a,w9b,w9c,w9d,-0x204a41465313e22d1c5442b9ca]⟩,⟨[r2L,r13,r4O,rj,r7,rm,r1z,r05,rf,r4,r9,rh,r1U,r0D,rwC,r1f,r0,r4S],[5,0x407800751be0376032a435200,0x41193c43bba063a6ba1ee57400,0xa7b7e46e6c4f3fb919acea0000,0x13198c65da4a8dac269114c0400,0x69643c8ced0c8642d9c586a800,0xdcb7ebdd0e083c233b0684f1fb,w11,0x112829a7f6388ccdbc71f57f400,wk0,w4g,w0L,w0M,w0N,web,w0O,w29,-0x29a2072f13c4b11afccd1e61f6]⟩,⟨[r2L,r13,r4O,r1o,r05,rr,rX,r1z,rE,rm,r4,r9,rh,r1U,r0D,r1f,r0,r4S],[9,0x8b6d8c890148452fd1c8e000,0x12d74aa14ab4fb408517c23c00,0x1d0c56d15520c665350a97d400,w8y,0x2a616c7bc4fed24c7339237800,0x11e9a81a14fff5ef5c36f5a000,0x278734278578508a52e70159f7,0x4729592b76fd898c20b560c00,0x13b7aabcb61161cf4d34a78000,0x1b481b0bd9c8e408279fb50400,0xdf04a46c9b24b02f7dced4200,w8A,w1H,w8B,w8C,w8z,-0x7dbba4e57df6ccb6c43ed45ee]⟩,⟨[r2L,rE,rp,r6h,rr,rm,r1z,r05,rwD,rj,r4,rg,rh,r1U,r0D,r1f,r0,r4S],[1,0x12330a7ae4e6bc01f7567da00,w1u,0x19234480e0f3f1c1208e1ba00,0x540efa607c74764aab78d6200,wk,0x12a1dcd125b1a4f7293d509ff,wE,wK,0x38b297004e6397ba1e6778a00,w0b,w1u,wt,wx,wy,wz,wX,wl1]⟩,⟨[r2L,r13,r0w,r05,rm,rH,re,r1z,rj,ri,r4,rh,r1U,r0D,r28,r1f,r0,r4S],[3,w2N,-0x1bc963b83effceef0358b9e400,wV,w9e,wl6,0x1eb7cdf1ba950d94f4d2a8400,w3G,w12,w1a,w0h,wA,wn,wC,wec,wD,w0c,w2v]⟩,⟨[r2L,r29,r05,rX,rE,r1z,rj,r40,rr,r4,r9,rh,r1U,r0D,rm,r1f,r0,r4S],[3,w2N,wV,wdG,0x6702b759247b84ef643054e00,w3G,0x15f521cfaa440b5caae428d900,0x25d11ab38f43e582e0ccfa900,0x1a66d3b324e364a9bf9e576500,w0P,w0G,wA,wn,wC,0x107bd6c83c4aab7d2f90091400,wD,w0c,w2v]⟩,⟨[r2L,r0K,r7,rj,rm,rE,r1z,r0L,r05,r4,r9,rh,r1U,r0D,rf,r1f,r0,r4S],[3,w09,w3H,w3I,w3J,w3K,w3L,w1v,wV,w0P,w0G,wA,wn,wC,w3M,wD,w0c,wl7]⟩,⟨[r2L,r0K,rj,r05,r0L,rm,r1z,r7,rE,r4,r9,rh,r1U,r0D,rf,r1f,r0,r4S],[3,w09,w3I,wV,w1v,w3J,w3L,w3H,w3K,w0P,w0G,wA,wn,wC,w3M,wD,w0c,wl7]⟩]
theorem Qg:WidePrice73.allOkay73 18 C74=true:=by decide +kernel
abbrev C75:_L:=[⟨[r2L,r1C,rp,re,rH,rj,r1z,rE,r05,rm,rb,rg,rR,r7p,r2u,r2d,r0q,r5G],[27,w8Z,w90,w91,w92,w95,w94,w93,wea,w96,w97,w98,w99,w9a,w9b,w9c,w9d,wed]⟩,⟨[r2L,r13,rm,rj,r7,r4O,r1z,r05,rf,r4,r9,rR,r7p,r2u,rH,r2d,r0,r5G],[3,w2N,w9e,wl8,wl9,wec,w3G,wV,w2u,w0P,w0G,wA,wn,wC,web,wD,w0c,w5i]⟩,⟨[r2L,r29,re,r05,r5u,rH,r1z,rj,r2,r4,r9,rR,r7p,r2u,rm,r2d,r0,r5G],[3,w2N,wee,wV,wef,weg,w3G,weh,wei,w0P,w0G,wA,wn,wC,wej,wD,w0c,w5i]⟩,⟨[r2L,r0K,r7,rj,rm,rE,r1z,r0L,r05,r4,r9,rR,r7p,r2u,rf,r2d,r0,r5G],[3,w09,w3H,w3I,w3J,w3K,w3L,w1v,wV,w0P,w0G,wA,wn,wC,w3M,wD,w0c,w5j]⟩,⟨[r2L,r0K,r7,r05,r0L,rj,r1z,rm,rE,r4,r9,rR,r7p,r2u,rf,r2d,r0,r5G],[3,w09,w3H,wV,w1v,w3I,w3L,w3J,w3K,w0P,w0G,wA,wn,wC,w3M,wD,w0c,w5j]⟩,⟨[r2L,r1C,rp,re,rH,rj,r1z,r05,rm,rE,rb,rg,rR,r7Y,r2u,r2d,r0q,r8y],[27,w8Z,w90,w91,w92,w95,w94,wea,w96,w93,w97,w98,w99,w9a,w9b,w9c,w9d,wed]⟩,⟨[r2L,r13,rm,rH,r1Q,rj,r4O,r1z,r05,r7,rp,r4,rR,r7Y,r2u,r2d,r0,r8y],[3,w2N,w9e,0x45b207f33c4c2659a1de48000,0x36797266835b94cdc1f601000,0xe7a70dee8bad819068e932400,0x17c1a474c8c68738cd2358c00,w3G,wV,0x199534a26c4054d67d1afb400,w0K,w0h,wA,wn,wC,wD,w0c,w5i]⟩,⟨[r2L,r29,rj,r05,r5u,re,r1z,rH,r2,r4,r9,rR,r7Y,r2u,rm,r2d,r0,r8y],[3,w2N,weh,wV,wef,wee,w3G,weg,wei,w0P,w0G,wA,wn,wC,wej,wD,w0c,w5i]⟩,⟨[r2L,r0K,rE,rj,rm,r0L,r1z,r7,r05,r4,r9,rR,r7Y,r2u,rf,r2d,r0,r8y],[3,w09,w3K,w3I,w3J,w1v,w3L,w3H,wV,w0P,w0G,wA,wn,wC,w3M,wD,w0c,w5j]⟩,⟨[r2L,r0K,r7,r05,r0L,rj,r1z,rm,rE,r4,r9,rR,r7Y,r2u,rf,r2d,r0,r8y],[3,w09,w3H,wV,w1v,w3I,w3L,w3J,w3K,w0P,w0G,wA,wn,wC,w3M,wD,w0c,w5j]⟩,⟨[r2L,rg,rm,r1E,r0f,rwE,ra,rj,rd,r5,rp,rb,rR,r0O,r0a,r1f,r0,r89],[5,w3E,w4m,w1b,wla,w4l,wek,wel,w6s,w0s,w3F,w19,w0L,w0M,w0N,w0O,w2w,wlb]⟩,⟨[r2L,rd,rp,r0f,rm,r1E,ra,r5,r89,rj,rb,rg,rh,r0O,r0a,r1f,r0,rwF],[5,w6s,w3F,wla,w4m,w1b,wek,w0s,wlb,wel,w19,w3E,w0L,w0M,w0N,w0O,w2w,w4l]⟩,⟨[r2L,r1C,r0f,re,rH,rE,rp,rj,r89,rm,rb,rg,rR,r0O,r0a,r1f,r0q,rcD],[27,w8Z,-0x4f42d3c63dcc57123eaa30713,w91,w92,w93,w90,w95,w94,w96,w97,w98,w99,w9a,w9b,w9c,w9d,wed]⟩,⟨[r2L,r13,r4O,r0f,r7,rm,rj,r89,rf,r4,r9,rR,r0O,r0a,rH,r1f,r0,rcD],[3,w2N,wec,w1Z,wl9,w9e,wl8,w3G,w2u,w0P,w0G,wA,wn,wC,web,wD,w0c,w5i]⟩,⟨[r2L,r29,r0f,r89,r5u,rH,re,rj,r2,r4,r9,rR,r0O,r0a,rm,r1f,r0,rcD],[3,w2N,w1Z,w3G,wef,weg,wee,weh,wei,w0P,w0G,wA,wn,wC,wej,wD,w0c,w5i]⟩,⟨[r2L,r0K,r7,rj,rm,rE,r0L,r0f,r89,r4,r9,rR,r0O,r0a,rf,r1f,r0,rcD],[3,w09,w3H,w3I,w3J,w3K,w1v,w1Z,w3L,w0P,w0G,wA,wn,wC,w3M,wD,w0c,w5j]⟩,⟨[r2L,r0K,r0f,r89,r0L,rm,rj,r7,rE,r4,r9,rR,r0O,r0a,rf,r1f,r0,rcD],[3,w09,w1Z,w3L,w1v,w3J,w3I,w3H,w3K,w0P,w0G,wA,wn,wC,w3M,wD,w0c,w5j]⟩,⟨[r2L,rg,r1Y,r1E,rwG,rm,ra,rj,rd,r5,rp,rb,rR,r0O,r0a,r1f,r0,rbu],[5,w3E,0x4e4852bd7915ab5463d12caf,w1b,w4l,w4m,wek,wel,w6s,w0s,w3F,w19,w0L,w0M,w0N,w0O,w2w,-0xc122d26cba622c9660f834156]⟩,⟨[r2L,r5,r1Y,rp,r1E,rm,rH,ra,rj,rbu,rb,rd,rh,r0O,r0a,r1f,r0,rwH],[3,w09,wE,w0K,0x3218b7003d9a9f161b60a7000,-0x63a7f7fbee4d70e7c58e9d400,0x94d7b718475a34bd4a683d00,0x6e085f768c92aebc7c9a82900,0xae982d715c445c1e25d93bc00,-0x64ff525868b1e2474c574c59a,w0h,wlc,wA,wn,wC,wD,w0S,0x111ac535ddc37caae591d5a86]⟩,⟨[r2L,rwI,rbu,r7,rE,rj,rb,r0q,rp,r05,rH,rm,re,rR,r0O,r0a,r1f,r0],[3,0x187b856609d3e6419c86801fa,0x75dd63221c517f6c839f71dfd,0x129ce2bbbbb04a0003a6f5800,0x36fe2a19cbeb65d3ec2289c00,0xa3e37f276de5e7d3ac59a5000,w0h,w09,w0K,wV,wjD,0x793a7882131d0d36c2f75b000,0x8fce47ef47093ae7785e3a000,wA,wn,wC,wD,w0S]⟩,⟨[r2L,rp,rm,r1E,rH,re3,rE,ra,rj,rd,r5,r2,rb,rR,r0O,r0a,r1f,r0,re4],[3,w0K,-0x1f3ce324773f7e3c2f47469e8,0xfe32c948213a5c0503cfbaf4,0x2b8305dd3ffc9ca19fca2f20c,wV,0xb672e23e92cfdc743b68e704,0x299d4a9f1584bc10e6532bee8,0xc56689b92e9e57acad4658a08,wlc,w09,0x446b14d7770df2ab964756a18,w0h,wA,wn,wC,wD,w0S,0x3e6db048301ed9a0d8cc24a8]⟩]
theorem Qn:WidePrice73.allOkay73 18 C75=true:=by decide +kernel
abbrev C76:_L:=[⟨[r2L,rq,r2,rd,rX,r10,r1,ra,rj,rg,r5,rp,rb,rh4,ri4,r3N,r2d,r9h,r0,r0V],[5,wem,w1b,w13,w1b,w9f,w11,w13,w4k,w3E,w0s,w3F,w19,wld,w0M,w0N,w0O,w0L,w2w,w2T]⟩,⟨[r2L,rq,r2,rd,rX,r10,r1,ra,rj,rg,r5,rp,rb,re2,rh5,r0V,r1S,r1f,r0,rb4],[5,wem,w1b,w13,w1b,w9f,w11,w13,w4k,w3E,w0s,w3F,w19,w0M,w9f,w2T,w0N,w0O,w2w,w0L]⟩,⟨[r2L,rq,r2,rd,rX,reE,r1,ra,rj,rg,r5,rp,rb,r0V,r10,r1S,r1f,r9h,r0,r8x],[5,wem,w1b,w13,w1b,wld,w11,w13,w4k,w3E,w0s,w3F,w19,w2T,w9f,w0N,w0O,w0L,w2w,w0M]⟩,⟨[r2L,rq,r2,rd,r0Z,r10,r1z,ra,rj,r3M,r5,rp,rb,r9O,r05,ra5,rx,r9h,r0,r8x],[1,0xbe2f6154ccc537887e6f8588,0x1bd5c472692c19a8ed7f6e880,wle,0x1283108c4dd57e62012567460,wt,0x450e867ac056df442b5fd97f,wle,0x38ceb717aec80a9b436d7e620,0x85810549fd87898b72181340,wK,0xdbd1037b048c868510427040,w0b,wz,wE,wy,0x9beda0ee4a9d0881b2ef6aa0,wt,w0w,wx]⟩]
theorem Q01:WidePrice73.allOkay73 19 C76=true:=by decide +kernel
abbrev C77:_L:=[⟨[r2L,rd,rq,re,r2,rT,rj,ra,r05,r5,ri,rb,rkw,rcd,rfL,rcK,r5Y,rBA,r1I,r0,r5O],[3,wk,w0V,w1I,wk,w9g,w12,wk,wV,w09,w1a,w0h,wC,0x3e7f00651c12069ef2e0f0b24,wn,wA,w1H,wD,w2U,w0S,w2V]⟩,⟨[r2L,rd,r2v,re,rr,rq,ra,rj,r5,rU,rb,r0f,r8Y,rcd,ra6,r1I,r9x,rT,r0,r5O],[3,wk,wA,w6r,w0Q,w0V,wk,w12,w09,w1a,w0h,w1Z,wC,w9g,wn,w1H,wD,w5k,w0S,w2V]⟩,⟨[r2L,rd,r2v,re,rr,r7R,rq,ra,rj,r5,rU,rb,r0f,rlW,ra6,r1I,r9x,r8Y,r0,r5O],[3,wk,wA,w6r,w0Q,w2U,w0V,wk,w12,w09,w1a,w0h,w1Z,w5k,wn,w2a,wD,wC,w0S,w2V]⟩,⟨[r2L,rq,r2v,rx,rr,r6a,r7R,r5F,rd,rU,r5,ry,r0f,r8Y,ra6,ra,r9x,rab,r0,r5O],[1,wky,wt,w6n,wkz,w4d,w3N,wkA,w8U,wl5,wK,w0b,w9h,wy,wx,w8U,wz,wn,wX,w9i]⟩,⟨[r2L,rq,r2v,rU,rr,r7R,r7X,r2,r5,rj,ry,r0f,r8Y,ra6,r3M,r9x,rab,r0,r5O],[1,w8V,wt,w6f,w6p,w3N,wk,wkB,wK,w4j,w0b,w9h,wy,wx,w0K,wz,wn,wX,w9i]⟩,⟨[r2L,r2v,rx,ra,r3,r7R,rN,rq,rd,r6a,r5,rb,r0b,r0f,r8Y,ra6,rf,r9x,rab,r5O],[7,wkV,0x217509558821e1c4fba4c1d000,wlf,0x2c228c07e5e3612ea552d800,0x206ce8ef1c2ed22d93640325c,0xacd73a38a9211b773d504e200,-0x63ba8caed623e49603a5277c8,wlf,0x165b34530add516bdef48d3000,wkU,wkZ,0x13c527082a185cd2ca11f800,-0x148c95b822fc1692f3cd4eedf,wkX,wkW,0x84702399cb79c1837c533c00,wkY,0x5f45bfa67ae35a8ba274cde0,0x1b23474a8950a2d12c163fcb7]⟩,⟨[r2L,rq,r2v,rx,rb,rr,r7R,rN,r2,r5,r7X,r3M,r0f,r8Y,ra6,rj,r9x,rab,r5O],[1,w8V,wt,wkC,wX,w6p,w3N,w0w,wkD,wK,wk,we4,w9h,wy,wx,w4j,wz,wn,w9i]⟩,⟨[r2L,rd,r2v,re,rb,rq,ra,ri,rj,r5,r0f,r8Y,rcd,ra6,r1I,r63,r9x,rT,r0,r5O],[3,wk,wA,w6r,w0h,w0V,wk,w0Q,w12,w09,w1Z,wC,w9g,wn,w1H,wk,wD,w5k,w0S,w2V]⟩,⟨[r2L,rd,r2v,re,rb,r7R,rq,ra,ri,rj,r5,r0f,rlW,ra6,r1I,r63,r9x,r8Y,r0,r5O],[3,wk,wA,w6r,w0h,w2U,w0V,wk,w0Q,w12,w09,w1Z,w5k,wn,w2a,wk,wD,wC,w0S,w2V]⟩,⟨[r2L,r2,r2v,rb3,rj,rb,r7R,rd,ra,ri,r5,rq,r0f,r8Y,ra6,r63,r9x,rab,r0,r5O],[3,w6q,wA,w0Q,we3,w0h,w2U,wk,wk,w8W,w09,w0V,w1Z,wC,wn,w1I,wD,w1H,w0S,w2V]⟩,⟨[r2L,rd,r2v,re,rq,ra,r2,rj,r5,ri,r4,r0f,r8Y,rcd,ra6,r1I,r9x,rT,r0,r5O],[3,wk,wA,w1I,w0V,wk,wk,w12,w09,w1a,w0h,w1Z,wC,w9g,wn,w1H,wD,w5k,w0c,w2V]⟩,⟨[r2L,rd,r2v,re,r7R,rq,ra,r2,rj,r5,ri,r4,r0f,rlW,ra6,r1I,r9x,r8Y,r0,r5O],[3,wk,wA,w1I,w2U,w0V,wk,wk,w12,w09,w1a,w0h,w1Z,w5k,wn,w2a,wD,wC,w0c,w2V]⟩,⟨[r2L,r2v,rb3,rf,r2,r7R,rq,ra,rd,r5,ri,r4,r0f,r8Y,ra6,rj,r9x,rab,r0,r5O],[3,wA,w0Q,w1I,we2,w2U,w0V,wk,wk,w09,w1a,w0h,w1Z,wC,wn,wkE,wD,w1H,w0c,w2V]⟩,⟨[r2L,rd,r2v,r2,r1Y,ra,rj,r5,ri,rb,rq,r8Y,r0Z,ra6,r1I,r3M,r9x,rT,r0,rbu],[3,wk,wA,wlg,wE,wk,wlh,w09,wli,w0h,w0V,wC,wlj,wn,w1H,wlk,wD,w2U,w0S,-0x8b1e497ecb5672014a31010a]⟩,⟨[r2L,rd,r2v,r2,re3,ra,rj,r5,ri,rb,rq,r8Y,r0Z,ra6,r1I,r3M,r9x,rT,r0,re4],[3,wk,wA,wlg,wV,wk,wlh,w09,wli,w0h,w0V,wC,wlj,wn,w1H,wlk,wD,w2U,w0S,0x2d2de63506d60acf38cf9838]⟩]
theorem Qt:WidePrice73.allOkay73 20 C77=true:=by decide +kernel
abbrev C78:_L:=[⟨[r2L,rq,r2,rd,rX,r10,rg,ra,rj,r05,r5,rp,rb,rmy,rx,rrC,r9h,rb7,rBB,r6b,r0,r5O],[1,wll,wlm,w9j,wln,wt,0xf0090df73786bc979ee338c0,w9j,wlo,wE,wK,0x158545f3b6b914890c0963440,w0b,wy,wlp,wx,wt,wn,wz,w3N,w0w,wlq]⟩,⟨[r2L,r05,rq,rT,r7,r1D,rd,ra,rg,rj,r2,rb,roY,r5,rx,reF,rBC,r0g,r9x,r5r,r0,r5O],[1,wE,wlr,wn,wls,wt,w9k,w9k,wlt,wlu,wlv,w0b,wx,wK,wlw,wt,wy,wlx,wz,w3N,w0w,wly]⟩,⟨[r2L,r05,rq,rT,r0Z,r1D,rd,ra,rg,rj,r2,rb,r8Y,r5,reF,rx,rrC,r0g,r9x,r5r,r0,r5O],[1,wE,wlz,w3N,wlA,wt,w9l,w9l,wlB,wlC,wlD,w0b,wy,wK,wt,wlE,wx,wlF,wz,wn,w0w,wlG]⟩,⟨[r2L,r05,rq,r3M,rT,r1D,rd,ra,ri,rj,r2,rb,r8Y,r5,r0Z,rrC,r7e,r0g,r9x,reF,r0,r5O],[3,wV,0x23a8e23fe664fa6997b4e9098,0x1697749638f1065fe64e43370,w2U,wA,wlH,wlH,0x270bc67a698636a3f1640650,0xca196fdb60edf4d45aeb9f890,0x350c60f6ba3aa9ad576647678,w0h,wC,w09,0x3650d37116344970e3e5159f8,wn,w1H,0x293730a710da5938f30c750c0,wD,wA,w0S,0x34d898594bb3c392983a90633]⟩,⟨[r2L,r05,rq,r7,r10,rd,ra,rg,rj,r2,rb,rx,r5,r9h,rfL,rkw,r6b,rp,re5,r0,r5O],[1,wE,wll,wln,wlI,w9j,w9j,0x3973413bafeb94d6a93b07f70,wlo,wlm,w0b,wlp,wK,wt,wx,wy,wn,0x23ab80bd2034cce2c67854bd0,wz,w0w,wlq]⟩,⟨[r2L,r05,rq,r7,r10,rd,ra,rg,rj,r2,rb,rfL,r5,rx,r9h,rkw,rp,re5,r5Y,r0,r5O],[1,wE,wlr,wls,wlI,w9k,w9k,wlt,wlu,wlv,w0b,wx,wK,wlw,wt,wy,wlx,wz,wn,w0w,wly]⟩,⟨[r2L,r05,rq,r0Z,r10,rd,ra,rg,rj,r2,rb,rmy,r5,r9h,rx,ra6,rp,re5,r5Y,r0,r5O],[1,wE,wlz,wlA,0x449080d1f7439c477fd82730,w9l,w9l,wlB,wlC,wlD,w0b,wy,wK,wt,wlE,wx,wlF,wz,w3N,w0w,wlG]⟩,⟨[r2L,rb,r2v,rj,r8k,rq,r7R,ric,ri,riM,r9,r1n,rrB,r0f,r8Y,rfL,r63,re5,rBD,r5O],[1,wX,wt,wkJ,wkK,wkH,w3N,w0s,w6p,wK,0x10f20ebb67540424ba0e88e00,wkL,wkI,w9h,wy,wx,0xa5e4d7ca7a734bc42253d2400,wz,wn,w9i]⟩]
theorem QF:WidePrice73.allOkay73 21 C78=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psidx199a0n0sb
end
open ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psidx199a0n0sb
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
theorem G32Psi73psidx199a0n0sb:JRulesB72 .d .psi 32 ⟨252900877832491084316772912384,249183397749545406349107223488,-303315981219392908547689716096,93317197810486051936406521560,153751004296356962464006989480,-247068202106843014400413511040,-48554788632850584598731440040,0,3540296542947641661149092123,152546153221209221201929000320,3983946707302903676137317120,-49799333841286295951716464000,-95353116623355293992902566670,3451056785449803787339402268,9712854669490296038081580780,0,1148131620740520575924985942⟩ 7694752226454904109541895012 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have o:=h.q.hv.1
  have u0:=h.q.hr
  have u5:=h.q.he.1
  have u6:=h.q.hv.2
  have u8:=h.limit
  have v1:=hz.hw
  have v2:=h.pay.pos
  have v4:=h.q.hi
  have v7:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v5 : T-2 ≤ max (T-2) 0:=le_max_left _ _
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
  rcases cost with ⟨s,l,c6,d1⟩|⟨s,l⟩|⟨s,l⟩|⟨s,l⟩|⟨s,l⟩
  ·have mixZ:=pickZero73_0 (by decide) s mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,m,b3,c3⟩|⟨a5,m,b3,c3,d3⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qr 0 j s re erz ezr n h.bi v4 v2 o h.cz l d1 c3 x;exact p16 Qr 1 s re erz ezr n h.bi v4 v2 v5 un h.cz l d1 c3 j;exact p16 Qr 2 v5 s re erz ezr n h.bi v4 v2 o l d1 d3 x c3
  ·have mixZ:=pickZero73_1 (by decide) s mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,m⟩|⟨a5,m,b3⟩
   ·rcases h.fix with j|⟨j,a9,b6⟩
    ·rcases h.noGPay with a1|⟨a1,b4⟩|a1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩
      ·exact vd1 Qw 0 j a8
      ·exact p17 Q2 0 o h.so u8 u6 n h.b0 b2 v2 j ut h.cz t l m a1 x s
      ·rcases h.zero67plus with y|y|y|y|⟨y,c1⟩|y|y|y;exact vd1 Qw 1 y j;exact vd3 Qh 0 y b2;exact p17 Q2 1 b5 ezr o erz n h.bi v1 b8 j un h.cz t l m y x s;exact p17 Q2 2 y erz u6 n h.bi v1 u5 u0 j ut h.cz t l m u8 x s;exact p17 Q2 3 u8 u6 o n h.bi ezr erz c1 j u0 h.cz t l m u5 x s;exact p17 Q2 4 y u6 o ezr erz n h.bi u5 b8 j ut h.cz t l m x s;exact p17 Q2 5 y o ezr u8 n h.bi u5 erz j un h.cz t l m u6 x s;exact p17 Q2 6 y o ezr u8 n h.bi u5 erz j un h.cz t l m u6 x s
      ·rcases h.zero66 with y|y|y|y;exact vd1 Qw 1 y j;exact vd3 Qh 1 b2 y;rcases h.alignedZero73 a8 b2 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q2 7 b5 u0 o a1 n h.bi ezr erz j un h.cz t l m b1 x s;exact p17 Q2 8 b1 v1 u8 u0 ut n h.bi u6 erz j h.cz t l m u5 x s;rcases alignedPay with b1|⟨b1,c7⟩;exact p17 Q2 9 b5 erz o u0 n h.bi ezr a1 j un h.cz t l m b1 x s;exact p17 Q2 10 u8 c7 u6 re n h.bi erz o j ut h.cz t l m u0 x s;exact p17 Q2 11 b5 d re u0 n h.bi erz o j ut h.cz t l m u6 x s;rcases alignedPay with b1|b1;exact p17 Q2 12 erz u0 o a1 n h.bi ezr b5 j un h.cz t l m b1 x s;exact p17 Q2 13 b1 u5 o u0 n h.bi erz u8 j ut h.cz t l m u6 x s;rcases alignedPay with b1|b1;exact p17 Q2 14 erz o b5 u0 n h.bi ezr a1 j un h.cz t l m b1 x s;exact p17 Q2 15 b1 u5 u8 u0 n h.bi erz o j ut h.cz t l m u6 x s;exact p17 Q2 16 b5 y ez a1 n h.bi u6 b8 j ut h.cz t l m erz x s
      ·exact p17 Q2 17 b5 u6 ez o n h.bi erz b8 j ut h.cz t l m u0 x s
      ·rcases h.zero66 with y|y|y|y
       ·exact vd1 Qw 1 y j
       ·exact vd3 Qh 1 b2 y
       ·rcases h.vCases with d|⟨d,c4,d5,d7,d9,e3⟩
        ·rcases h.alignedZero73 a8 b2 with ⟨b1,alignedPay⟩|⟨⟨b1,c7⟩,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩;rcases alignedPay with c2|c2;exact p17 Q2 18 b5 erz re c2 n h.bi ezr d a1 j h.cz t l m u0 x s;exact p17 Q2 19 u8 c2 u5 o n h.bi j u0 erz ut h.cz t l m u6 x s;rcases alignedPay with c2|⟨c2,c9⟩;exact p17 Q2 20 b5 c2 a1 erz o n h.bi ezr j un h.cz t l m u0 x s;exact p17 Q2 21 erz u6 u8 u5 n h.bi ezr c9 j o h.cz t l m u0 x s;exact p17 Q2 22 b5 b1 o v1 n h.bi erz u6 u0 j ut h.cz t l m x s;rcases alignedPay with c2|c2;exact p17 Q2 23 b5 erz o u0 n h.bi ezr a1 j un h.cz t l m c2 x s;exact p17 Q2 24 c2 v1 ez o n h.bi erz u8 u0 j ut h.cz t l m x s;rcases alignedPay with c2|c2;exact p17 Q2 25 b5 erz j un n h.bi o a1 ezr u0 h.cz t l m c2 x s;exact p17 Q2 26 c2 v1 o n h.bi erz u8 u0 j ut h.cz t l m ez x s
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
         exact vd7 Q02 0 vw u5 a1 d vr b8 u6 s
       ·exact p17 Q2 27 b5 ez u6 a1 n h.bi erz y b8 j ut h.cz t l m x s
      ·rcases h.zero66 with y|y|y|y
       ·exact vd1 Qw 1 y j
       ·exact vd3 Qh 1 b2 y
       ·rcases h.vCases with d|⟨d,c4,d5,d7,d9,e3⟩
        ·rcases h.alignedZero73 a8 b2 with ⟨b1,alignedPay⟩|⟨⟨b1,c7⟩,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩;rcases alignedPay with c2|c2;exact p17 Q2 28 b5 erz c2 d n h.bi j re a1 ezr h.cz t l m u0 x s;exact p17 Q2 29 u8 c2 ut n h.bi j u0 erz o u5 h.cz t l m u6 x s;rcases alignedPay with c2|⟨c2,c9⟩;exact p17 Q2 30 b5 erz u0 re n h.bi ezr a1 j un h.cz t l m c2 x s;exact p17 Q2 31 c9 u0 u8 u5 n h.bi ezr u6 j o h.cz t l m erz x s;exact p17 Q3 0 b5 b1 ez n h.bi erz o u0 j ut h.cz t l m v1 x s;rcases alignedPay with c2|c2;exact p17 Q3 1 b5 erz o u0 n h.bi ezr a1 j un h.cz t l m c2 x s;exact p17 Q3 2 u8 c2 ez n h.bi erz o u0 j ut h.cz t l m v1 x s;rcases alignedPay with c2|c2;exact p17 Q3 1 b5 erz o u0 n h.bi ezr a1 j un h.cz t l m c2 x s;exact p17 Q3 3 u8 c2 ez n h.bi erz o u0 j ut h.cz t l m v1 x s
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
         exact vd7 Q02 1 u5 a1 d vr vw b8 u6 s
       ·exact p17 Q3 4 b5 ez u6 a1 n h.bi erz y b8 j ut h.cz t l m x s
     ·exact vd1 Qw 0 j a1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩;exact vd1 Qw 0 j a8;exact p17 Q3 5 a1 u8 ez ezr j n h.bi b2 un v7 h.cz t l m v4 x s;rcases h.zero67plus with y|y|y|y|⟨y,c1⟩|y|y|y;exact vd1 Qw 1 y j;exact vd3 Qh 1 b2 y;exact p17 Q2 1 b5 ezr o erz n h.bi v1 b8 j un h.cz t l m y x s;exact p17 Q2 2 y erz u6 n h.bi v1 u5 u0 j ut h.cz t l m u8 x s;exact p17 Q3 6 y o erz n h.bi ezr u8 c1 j u0 h.cz t l m u6 x s;exact p17 Q2 4 y u6 o ezr erz n h.bi u5 b8 j ut h.cz t l m x s;exact p17 Q3 7 y u6 u0 n h.bi u5 erz o ezr j h.cz t l m u8 x s;exact p17 Q3 8 y j ezr u8 u6 n h.bi u5 erz u0 h.cz t l m o x s;rcases h.zero66 with y|y|y|y;exact vd1 Qw 1 y j;exact vd3 Qh 1 b2 y;rcases h.alignedZero73 a8 b2 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q3 9 b5 u0 u5 erz n h.bi ezr d j o h.cz t l m b1 x s;exact p17 Q3 10 b1 erz u0 ez n h.bi u5 o j ut h.cz t l m u8 x s;rcases alignedPay with b1|⟨b1,c7⟩;exact p17 Q3 11 b5 c4 u5 u0 n h.bi ezr erz j o h.cz t l m b1 x s;exact p17 Q3 12 u8 c7 erz ez n h.bi u5 u0 o j h.cz t l m ut x s;exact p17 Q3 13 b5 d u5 erz n h.bi o u6 ezr j h.cz t l m u0 x s;rcases alignedPay with b1|b1;exact p17 Q3 14 d u0 u5 erz n h.bi ezr b5 j o h.cz t l m b1 x s;exact p17 Q3 15 b1 erz u5 u6 n h.bi ut u8 o j h.cz t l m u0 x s;rcases alignedPay with b1|b1;exact p17 Q3 16 d u5 b5 u0 n h.bi ezr erz j o h.cz t l m b1 x s;exact p17 Q3 17 b1 u5 u8 erz n h.bi ut u6 o j h.cz t l m u0 x s;exact p17 Q3 18 b5 y o erz n h.bi v4 j v7 re h.cz t l m ezr x s;exact p17 Q2 17 b5 u6 ez o n h.bi erz b8 j ut h.cz t l m u0 x s;rcases h.alignedZero73 a8 b2 with ⟨y,alignedPay⟩|⟨⟨y,c1⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with d|d;exact p17 Q3 19 b5 v1 ut u5 n h.bi y u0 j erz h.cz t l m d x s;exact p17 Q3 20 u8 d u0 o u5 n h.bi u6 erz j ut h.cz t l m x s;rcases alignedPay with d|⟨d,c4⟩;exact p17 Q3 21 d c1 u0 y erz n h.bi ezr j o h.cz t l m u5 x s;exact p17 Q3 22 u6 c4 u8 u0 erz n h.bi ezr j o h.cz t l m u5 x s;exact p17 Q2 22 b5 y o v1 n h.bi erz u6 u0 j ut h.cz t l m x s;rcases alignedPay with d|d;exact p17 Q3 23 b5 y u5 u0 n h.bi ezr erz j o h.cz t l m d x s;exact p17 Q2 24 d v1 ez o n h.bi erz u8 u0 j ut h.cz t l m x s;rcases alignedPay with d|d;exact p17 Q3 24 b5 y j o n h.bi u5 erz ezr u0 h.cz t l m d x s;exact p17 Q2 26 d v1 o n h.bi erz u8 u0 j ut h.cz t l m ez x s;rcases h.alignedZero73 a8 b2 with ⟨y,alignedPay⟩|⟨⟨y,c1⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with d|d;exact p17 Q3 25 b5 v1 ut u5 n h.bi y u0 j erz h.cz t l m d x s;exact p17 Q3 20 u8 d u0 o u5 n h.bi u6 erz j ut h.cz t l m x s;rcases alignedPay with d|⟨d,c4⟩;exact p17 Q3 26 b5 c1 u0 u5 n h.bi ezr erz j o h.cz t l m d x s;exact p17 Q3 27 c4 u8 u0 u5 n h.bi ezr erz j o h.cz t l m u6 x s;exact p17 Q3 0 b5 y ez n h.bi erz o u0 j ut h.cz t l m v1 x s;rcases alignedPay with d|d;exact p17 Q3 28 b5 y u5 u0 n h.bi ezr erz j o h.cz t l m d x s;exact p17 Q3 2 u8 d ez n h.bi erz o u0 j ut h.cz t l m v1 x s;rcases alignedPay with d|d;exact p17 Q3 29 b5 y u5 u0 n h.bi ezr erz j o h.cz t l m d x s;exact p17 Q3 3 u8 d ez n h.bi erz o u0 j ut h.cz t l m v1 x s
    ·exact p17 Q3 30 b6 v1 re az ez n h.bi v5 ezr v2 erz o h.cz t l m s
   ·exact p17 Q3 31 m u0 ezr erz h.pay.floor n h.bi av re v5 o v2 t l b3 x s
  ·have mixZ:=pickZero73_2 (by decide) s mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,m⟩
   ·rcases h.noGPay with j|⟨j,a9⟩|j;exact p17 Qj 0 o ez az v1 n h.bi j u6 v2 um v5 h.cz t l m x s;exact p17 Qj 1 a9 v1 ez az u0 n h.bi erz o v5 ezr h.cz t l m h.pay.floor s;rcases h.fix with a1|⟨a1,b4,c0⟩;exact p17 Qj 2 j u0 ez az v1 n h.bi erz o a1 ut h.cz t l m x s;exact p17 Qj 3 c0 v1 ez az u0 n h.bi erz o v5 h.cz t l m ezr j s
  ·have mixZ:=pickZero73_3 (by decide) s mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,m⟩
   ·exact p16 Qr 3 rb v1 ez ezr n h.bi o erz um v5 h.cz t l m x s
  ·have mixZ:=pickZero73_4 (by decide) s mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,m,b3⟩|⟨a5,m,b3⟩|⟨a5,m⟩
   ·rcases cashZ with j|j|⟨j,a9,b6⟩|⟨j,a9⟩|j;exact p16 Qr 4 j h.so kz kwz ez n h.b0 v4 uk v2 v5 t l b3 x s;exact vd3 Qh 2 a5 j;exact vd3 Qh 3 a5 j;rcases splitGap53 h.q.hp (by decide) (3) with a1|a1;exact vd6 QH 0 a1 o kwz ez s;exact p16 Qr 5 h.so uv a1 ez n h.b0 v4 v2 v5 h.cz t l b3 uk s x;exact vd3 Qh 4 j s
   ·exact p16 Qr 6 m h.so kz kwz ez n h.b0 v4 uk v2 v5 t l b3 x s
   ·rcases cashZ with j|j|⟨j,a9,b6⟩|⟨j,a9⟩|j
    ·rcases splitGap53 h.q.hp (by decide) (7) with a1|a1
     ·exact vd6 QH 1 kwz a1 o ez a5
     ·rcases h.vCases with a8|⟨a8,b2,b8,b5,d4,e4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y|y;rcases h.fix with d|⟨d,c4,d5⟩;rcases splitMultiple53 hb0 (by decide) (-3) with b1|b1;exact p16 Qr 7 v7 j d n h.bi v4 h.q.hK v2 ut a8 kwz t l m x b1;rcases h.zeros60 with ⟨c2,c9⟩|⟨c2,c9⟩|⟨c2,c9,e7,e9⟩|⟨c2,c9,e7,e9⟩|⟨c2,c9,e7,e9⟩|⟨c2,c9,e7,e9⟩|⟨c2,c9,e7,e9⟩;exact vd1 Qw 1 c2 d;rcases splitGap53 (remAeps73 a) (by decide) (0) with e1|e1;exact p18 Q9 0 d ay j a8 n h.b0 h.so v4 v2 c9 ut a1 t l m e1 x b1;rcases step53 k (0) with d0|d0;exact p16 Qr 8 h.so d0 j o n h.b0 a1 ez v2 d ut t l m x b1;exact p16 Qr 9 ez j v4 n h.bi d0 a8 v2 d ut a1 t l m x a5;exact p17 Qj 4 v4 v7 j n h.b0 e7 h.so v2 d ut c9 t l m a8 x a5;exact p17 Qj 5 e9 h.so ez j n h.b0 e7 v7 d ut c9 t l m v4 x a5;exact p17 Qj 4 v4 v7 j n h.b0 e7 h.so v2 d ut c9 t l m a8 x a5;exact p17 Qj 6 v7 h.so j n h.b0 e9 v4 e7 d ut c9 t l m ez x a5;exact p17 Qj 7 v7 h.so e7 j n h.b0 e9 ez d ut c9 t l m v4 x a5;exact p17 Qj 8 d a1 j a8 n h.bi av d5 v7 y uk t l m ez x a5;rcases splitMultiple53 hb0 (by decide) (-3) with d|d;exact p16 Qr 10 y v5 v7 j n h.bi uk v2 v4 a8 kwz t l m h.q.hK d;rcases h.uCases with b1|⟨b1,c7,g0,g2,g1⟩;rcases step53 k (0) with c2|c2;exact p16 Qr 11 c2 b1 j ez n h.b0 y d v2 v5 h.so a1 t l m o;exact p16 Qr 12 b1 j v7 n h.bi c2 y v2 v4 v5 a1 t l m a8 a5;exact p16 Qr 13 y v7 a1 j um n h.bi g1 v2 a8 t l m v5 v4 a5
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       exact p16 Qr 14 ut ez j v4 n h.bi kz v2 d4 a8 a1 t l m x a5
    ·exact p16 Qr 15 v7 ez kwz n h.bi v4 uk v2 v5 h.cz t l m kz x j
    ·exact p16 Qr 16 v7 ez kwz n h.bi v4 uk v2 v5 h.cz t l b6 kz a5 x
    ·exact vd3 Qh 5 j a5
    ·exact vd3 Qh 6 j a5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.pay.pos
  have o:=h.q.he.2
  have u1:=h.q.hc
  have u2:=h.q.hL
  have u3:=h.q.hi
  have u8:=h.q.ha
  have u9:=h.q.hv.1
  have v1:=h.q.hv.2
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,d⟩|⟨j,d⟩|⟨j,d,c6⟩|⟨j,d,c6⟩|⟨j,d⟩;rcases costs53 mix hp with ⟨l,m⟩|⟨l,m,n⟩|⟨l,m,n⟩|⟨l,m⟩;rcases hf with t|t;exact p17 Qj 9 uk t o u3 h.so u1 h.b0 v1 x u0 h.cz u2 d m h.q.hK y hg;exact p18 Q9 1 j t o h.so u8 u1 h.b0 u3 u9 x av u0 h.cz u2 d m y hg;rcases hf with t|t;exact p17 Qj 10 h.so l o v1 u1 h.b0 t x uv u0 h.cz u2 d n u9 y hg;exact p18 Q9 2 h.so j o u9 u3 u1 h.b0 av t x u0 un h.cz u2 d n y hg;exact vd3 Qh 7 j l;exact vd3 Qh 8 j l;rcases costs53 mix hp with ⟨l,m⟩|⟨l,m,n⟩|⟨l,m,n⟩|⟨l,m⟩;exact vd3 Qh 9 j l;rcases h.vCases with t|⟨t,a9,b6,b9,c5,e2⟩;rcases hf with s|s;exact p17 Qj 11 h.so j v1 t u1 h.b0 o s x u0 h.cz u2 d n um y hg;rcases splitGap53 h.modT (by decide) (0) with a8|a8;rcases step53 k (14) with a6|a6;rcases step53 i (0) with a7|a7;exact vd8 QE 0 h.so j a6 u8 a7 h.b0 u9 s hg;exact p18 Q9 3 j h.so o u8 a7 u1 h.b0 u9 s x av a8 h.cz u2 d n y hg;exact p18 Q9 4 a6 j o u3 u1 h.b0 av s x a8 t h.cz u2 d n h.so y hg;rcases step53 k (14) with a6|a6;rcases step53 i (0) with a7|a7;exact vd8 QE 1 j a6 u8 h.b0 u9 s a7 h.so hg;exact p18 Q9 5 av j h.so a8 u8 a7 u1 h.b0 u9 s x u0 o h.cz u2 d n hg;exact p18 Q9 6 a6 j o a8 u8 av u1 h.bi t s x u3 u0 h.cz u2 d n hg;rcases hf with s|s;exact p17 Qj 12 h.so j v1 ut u1 h.b0 o s x uv c5 h.cz u2 d n y hg;exact p18 Q9 7 h.so j o u3 ut u1 h.b0 a9 s x t c5 h.cz u2 d n y hg;exact vd3 Qh 10 j l;exact vd3 Qh 11 j l;rcases costs53 mix hp with ⟨l,m⟩|⟨l,m,n⟩|⟨l,m,n⟩|⟨l,m⟩;exact vd3 Qh 12 l j;exact vd3 Qh 13 m j;rcases h.vCases with t|⟨t,a9,b6,b9,c5,e2⟩;rcases hf with s|s;exact p17 Qj 13 x h.so s o t u1 h.b0 hg v1 u0 h.cz m c6 n um y j;rcases splitGap53 h.modT (by decide) (0) with a8|a8;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;exact p18 Q9 8 x her s j a6 u3 ef h.b0 t cm a8 av h.cz m c6 n y h.so;rcases splitGap53 h.q.hp (by decide) (16) with a7|a7;exact vd5 QT 0 s c8 hw hg o a7;exact p18 Q9 9 cm s o c8 a7 h.so h.b0 t u3 um a8 h.cz m c6 n x y l;exact p18 Q9 10 a8 her s j u8 u3 ef h.b0 t cm u0 x av h.cz m c6 n h.so;rcases hf with s|s;exact p17 Qj 14 x h.so s o u1 h.b0 ut hg v1 uv c5 h.cz m c6 n y j;exact p18 Q9 11 ut h.so s x a9 u3 u1 h.b0 l hg t c5 h.cz m c6 n y o;exact p18 Q9 12 hw v7 ie o x gr h.bi av cm u3 uv u0 h.cz u2 c6 m y l;rcases costs53 mix hp with ⟨l,m⟩|⟨l,m,n⟩|⟨l,m,n⟩|⟨l,m⟩;exact vd3 Qh 14 l j;exact vd3 Qh 15 m j;exact vd3 Qh 16 l j;exact p18 Q9 13 hw v7 ie av o x gr h.bi u0 cm uv u3 h.cz u2 c6 m y j;rcases costs53 mix hp with ⟨l,m⟩|⟨l,m,n⟩|⟨l,m,n⟩|⟨l,m⟩;exact vd3 Qh 17 l j;exact vd3 Qh 18 m j;exact vd3 Qh 19 l j;exact p18 Q9 14 hw v7 ie av o x gr h.bi uv cm u3 u0 h.cz u2 d m y j
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.pay.pos
  have o:=h.q.he.2
  have d:=h.q.hi
  have u0:=h.q.hv.1
  have u3:=h.q.ha
  have u6:=h.q.hc
  have u8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨m,a4⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p19 QU 0 hk d h.so u3 j u6 h.b0 o u0 x av s h.cz m wax1 a4 lmu n hg
    ·have l:=j
     exact p18 Q9 15 h.so hk u8 j u6 h.b0 o x uv s h.cz m wax1 a4 lmu u0 n hg
   ·obtain ⟨m,a4,b3,c3⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p19 QU 1 hk d h.so u3 u6 h.b0 o u0 x av s h.cz wax3 m hg c3 l n wax1
    ·have l:=j
     exact p18 Q9 16 h.so hk u8 u6 h.b0 o x uv s h.cz wax3 m hg c3 u0 l n wax1
   ·obtain ⟨m,a4,b3,c3⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p19 QU 2 hk d h.so u3 m u6 h.b0 o u0 x av s h.cz hg j c3 lmu n wax3
    ·have l:=j
     exact p18 Q9 17 h.so hk u8 m u6 h.b0 o x uv s h.cz hg j c3 lmu u0 n wax3
   ·obtain ⟨m,a4,b3⟩:=mixCell
    rcases nu with j|j
    ·exact p19 QU 3 hk d h.so rv j g0x0 h.b0 o un x av s h.cz re cm b3 lmu n wax2
    ·have l:=j
     have a8:=j
     obtain ⟨a6,c1,c8⟩:=jetCell
     rcases h.vCases with a7|⟨a7,c4,d5,d7,d9,e3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with b1|b1;exact p17 Qj 15 uk hk a7 g0x0 h.bi h.q.hK d x b1 h.cz b3 wax0 h.q.hr ue cm n wax2;exact p17 Qj 16 hk h.q.hs h.q.he.1 b1 a7 g0x0 h.bi d x s ur h.cz b3 wax0 re cm wax2
     ·have vr:=hv a7
      exact p17 Qj 17 h.so hk g0x0 h.b0 d o x uv d9 h.cz b3 wax0 rv a7 cm n wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with m|m;rcases nu2 with j|j;rcases nu with l|l;exact p21 QI 0 hk d h.so u3 m u0 h.b0 o cm x av s h.cz y2 y hL lmu3 l j n g0x0;exact p21 QI 1 cm hk l u3 m h.so h.b0 u0 o lmu s h.cz y d lmu3 x y2 av j n g0x0;rcases nu with l|l;exact p21 QI 2 cm hk re j u0 m h.so h.b0 un o s h.cz y2 lmu3 d y x av l n g0x0;exact p21 QI 3 cm hk d j rv m h.so h.b0 un o s h.cz y2 re y x l av lmu3 n g0x0;rcases nu2 with j|j;rcases nu with l|l;exact p21 QI 4 cm hk m u3 j h.so h.b0 u0 o lmu3 s h.cz d lmu2 y y2 l av x n g0x0;exact p21 QI 5 cm hk m u3 j h.so h.b0 u0 o lmu3 s h.cz y d lmu2 x y2 av l n g0x0;rcases nu with l|l;exact p20 Q09 0 cm hk re u0 l h.so h.b0 un o s h.cz y2 lmu d y x av j n g0x0;exact p20 Q09 1 h.so hk u8 m o h.b0 cm x ue s h.cz y2 rv y lmu3 l uv j n g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have n:=h.q.he.2
  have o:=h.q.hL
  have u0:=h.q.hv.1
  have u1:=h.pay.pos
  have u6:=h.q.hv.2
  have u8:=h.q.ha
  have v0:=h.q.hi
  have v4:=high.w2
  have y5:=h.q.hc
  have y9:=h.q.hp
  have w9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*32∨4*(k-r+w)=3*32∧-3*32≤yW∨4*32≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QE 2 hw l h.b0 u6 u0 h.so u8 wax0 hg
   ·exact vd8 QE 3 u0 hw u6 u8 h.so h.b0 wax0 l hg
   ·obtain ⟨x,a4,b3⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (31) with m|m;exact vd8 QE 4 h.so l u0 u8 h.b0 hg m u6 wax0;rcases h.uCases with t|⟨t,b2,b8,b5,d4⟩;exact p17 Qj 18 h.b0 h.so j cm m g0x0 n u0 u1 t hw h.cz wax1 wax2 b3 s wax0;exact vd8 QE 5 h.so h.b0 u6 b8 l hg u0 hw wax0;rcases step53 r (31) with m|m;exact vd8 QE 6 l u0 u8 h.b0 hg u6 h.so m wax0;exact p18 Q9 18 j h.b0 v1 av cm m g0x0 n u0 u1 hw h.cz wax1 wax2 b3 l h.so wax0
   ·obtain ⟨x,a4⟩:=mixCell
    rcases fresh73 with j|⟨j,a9⟩|j
    ·exact vd3 Qh 20 j wax0
    ·obtain ⟨m,b4⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with t|t;rcases splitGap53 y9 (by decide) (13) with d|d;exact vd9 QJ 0 d l u6 u0 u8 h.so h.b0 n hg wax0;rcases h.uCases with a7|⟨a7,c4,d5,d7,d9⟩;rcases h.vCases with b1|⟨b1,c7,g0,g2,g1,g7⟩;exact p18 Q9 19 u1 la l b1 a7 d y5 h.b0 h.so hg av t h.cz o wax1 a9 wax0 s;exact p18 Q9 20 n h.so l u1 c7 v0 y5 h.b0 b1 hg a7 t h.cz o wax1 a9 wax0 s;exact p18 Q9 21 u1 h.so l v0 d5 h.b0 y5 wax0 n uv u0 t h.cz o wax1 a9 hg s;rcases splitGap53 y9 (by decide) (13) with d|d;exact vd9 QJ 1 l n u8 h.so h.b0 hg u6 d wax0 u0;rcases h.vCases with a7|⟨a7,c4,d5,d7,d9,e3⟩;exact p18 Q9 22 t la l a7 u8 d y5 h.b0 v1 h.so hg av u1 h.cz o wax1 a9 wax0;exact vd2 Q0a 0 t d9 un
    ·exact vd3 Qh 21 wax0 j
   ·obtain ⟨x,a4,b3,c3⟩:=mixCell
    exact p18 Q9 23 av l h.b0 h.so la u6 y5 n u1 hg v1 u0 h.cz wax1 wax3 c3 s wax0
   ·obtain ⟨x,a4,b3⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 y9 (by decide) (10) with m|m;exact vd9 QJ 2 u6 u0 m u8 l n h.b0 hg h.so wax0;rcases h.uCases with t|⟨t,b2,b8,b5,d4⟩;rcases h.vCases with d|⟨d,c1,c8,d2,e0,e5⟩;rcases step53 k (20) with a7|a7;exact p17 Qj 19 ie u0 a7 h.b0 g0x0 h.so u1 cm m t j h.cz o wax2 b3 s wax0;rcases step53 r (22) with b1|b1;exact vd5 QT 1 hg l a7 u8 b1 wax0;exact p17 Qj 20 v0 m t b1 g0x0 h.b0 d cm u1 h.so j h.cz o wax2 b3 s wax0;exact p18 Q9 24 l h.so u1 c1 d y5 v0 h.b0 hg n t j h.cz o wax2 b3 s wax0;rcases splitGap53 y9 (by decide) (11) with d|d;exact vd9 QJ 3 h.so l h.b0 n b8 d u0 hg u6 wax0;exact p18 Q9 25 h.so d l b8 g0x0 h.b0 uv u1 v0 u0 j h.cz o wax2 b3 cm s wax0;rcases splitGap53 y9 (by decide) (10) with m|m;exact vd9 QJ 4 m u8 l n h.b0 hg h.so u6 u0 wax0;rcases h.vCases with t|⟨t,b2,b8,b5,d4,e4⟩;rcases step53 k (20) with d|d;exact p18 Q9 26 ie l v1 d h.b0 g0x0 j u1 cm m av h.so h.cz o wax2 b3 u0 wax0;rcases step53 r (22) with a7|a7;exact vd5 QT 2 l d u8 hg a7 wax0;rcases h.uCases with b1|⟨b1,c7,g0,g2,g1⟩;exact p17 Qj 21 j v0 m h.so a7 g0x0 h.b0 t cm u1 b1 v1 h.cz o wax2 b3 wax0;exact p18 Q9 27 j l v0 h.so g0 u0 y5 h.b0 u1 hg um h.cz o wax2 b3 v1 n wax0;exact vd2 Q0a 0 j d4 un
   ·obtain ⟨x,a4,b3,_⟩:=mixCell
    rcases h.vCases with j|⟨j,a9,b6,b9,c5,e2⟩;rcases h.mains60 high with ⟨m,b4⟩|⟨m,b4,c0,b7⟩|⟨m,b4,c0,b7⟩|⟨m,b4,c0,b7,d6⟩|⟨m,b4,c0,b7,d6⟩;exact p18 Q9 28 b4 v4 u6 j lm g0x0 h.bi ie v1 u1 cm av h.cz wax1 wax2 b3 l wax0;rcases step53 p (53) with t|t;exact p18 Q9 29 b7 u0 u6 b4 n l g0x0 h.bi cm m ut h.cz wax1 wax2 b3 t s wax0;rcases step53 b (0) with d|d;exact p18 Q9 30 b7 av lm j l g0x0 d cm t c0 m un h.cz wax1 wax2 b3 s wax0;exact p18 Q9 31 lm h.bi u6 d u8 l g0x0 cm t n av m h.cz wax1 wax2 b3 s wax0;exact p18 Qa 0 b7 l cm u8 g0x0 h.bi n b4 lm m ut h.cz wax1 wax2 b3 j s wax0;exact p18 Qa 1 b7 u0 b4 l ie g0x0 h.bi lm cm n m ut h.cz wax1 wax2 b3 s wax0;exact p18 Qa 2 b7 u0 cm n l g0x0 h.bi ie b4 lm m ut h.cz wax1 wax2 b3 s wax0;rcases h.mains60 high with ⟨m,b4⟩|⟨m,b4,c0,b7⟩|⟨m,b4,c0,b7⟩|⟨m,b4,c0,b7,d6⟩|⟨m,b4,c0,b7,d6⟩;exact vd1 Qw 1 m c5;exact p18 Qa 3 b7 j v4 v0 l g0x0 h.bi cm n uv c5 h.cz wax1 wax2 b3 a9 s wax0;exact vd6 QH 2 v4 v0 j n c0 a9;exact vd6 QH 3 j ie b4 v4 a9;exact vd6 QH 4 j b4 ie v4 a9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨x,a4⟩:=mixCell
     rcases h.mains60 high with ⟨j,a9⟩|⟨j,a9,b6,b9⟩|⟨j,a9,b6,b9⟩|⟨j,a9,b6,b9,c5⟩|⟨j,a9,b6,b9,c5⟩;exact p18 Qa 4 a9 v4 u6 w9 ie g0x0 h.bi lm cm v1 av h.cz o y7 a4 uv l wax0;exact p18 Qa 5 b9 u0 n l lm a9 g0x0 h.bi cm j ut h.cz o y7 a4 v4 s wax0;exact p18 Qa 6 b9 u6 cm high.w5 v4 g0x0 h.bi n ut uv j h.cz o y7 a4 l s wax0;exact p18 Qa 7 b9 u0 cm l ie a9 g0x0 h.bi n lm j ut h.cz o y7 a4 s wax0;exact p18 Qa 8 b9 cm n a9 l g0x0 h.bi u0 lm j ut h.cz o y7 a4 ie s wax0
    ·obtain ⟨x,a4⟩:=mixCell
     exact p18 Qa 9 ge8 w9 n lm v1 l g0x0 h.bi av cm v4 u6 h.cz o wax1 a4 uv s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with x|⟨x,a4,b3,c3,d3,g5⟩;rcases hb2 g0x0 with j|⟨j,a9⟩|j;exact p18 Qa 10 u0 l la g0x1 u8 j h.b0 n h.so u1 av v1 h.cz o y y2 s g0x0;exact p18 Qa 11 la u6 u0 g0x1 l h.so h.b0 u1 g0x0 n av v1 h.cz a9 y y2 s j;rcases h.fix with m|⟨m,b4,c0⟩;rcases h.mains60 high with ⟨t,b2⟩|⟨t,b2,b8,b5⟩|⟨t,b2,b8,b5⟩|⟨t,b2,b8,b5,d4⟩|⟨t,b2,b8,b5,d4⟩;exact vd1 Qw 1 t m;rcases splitGap53 y9 (by decide) (20) with d|d;exact vd6 QH 5 n u6 u8 d g0x0 lm u0;rcases step53 r (42) with a7|a7;exact vd5 QT 3 l b2 u8 d a7 g0x0;rcases step53 e (0) with b1|b1;exact p18 Qa 12 b5 l a7 g0x1 b2 g0x0 v0 h.bi b1 ie m ut h.cz o y y2 s j;rcases step53 k (45) with c2|c2;exact p18 Qa 13 l a7 g0x1 u6 b1 c2 h.bi g0x0 b8 u1 m ut h.cz o y y2 s j;exact p18 Qa 14 b5 l u8 g0x1 v0 g0x0 x h.bi c2 n m ut h.cz o y y2 s b8;rcases step53 b (0) with d|d;rcases step53 i (0) with a7|a7;rcases step53 k (45) with b1|b1;exact vd8 QE 7 l g0x0 lm a7 x b2 b1 j;rcases step53 r (42) with c2|c2;exact vd7 Q02 2 g0x0 b2 v4 lm l u8 c2 a7;rcases step53 p (29) with e1|e1;rcases step53 a (0) with d0|d0;exact vd9 QJ 5 b5 g0x0 x d0 l b1 c2 n e1 a7;exact p18 Qa 15 b5 g0x1 g0x0 d0 l b1 h.bi x n lm m ut h.cz o y y2 v0 s;rcases step53 w (85) with d0|d0;exact p18 Qa 16 b5 g0x1 g0x0 u8 d0 l h.bi x v0 b1 av m h.cz o y y2 s n;exact p18 Qa 17 b1 g0x1 g0x0 v0 l e1 h.bi x n d0 m ut h.cz o y y2 s lm;exact vd3 Qh 22 a7 x n b2;exact vd4 Q0e 0 h.bi n x d b2;exact p18 Qa 18 b5 u0 g0x0 u6 ie lm h.bi g0x1 l m ut h.cz o y y2 b2 s j;exact p18 Qa 19 b5 g0x1 l g0x0 lm u0 h.bi ie b2 n m ut h.cz o y y2 s j;rcases h.cash67 with t|⟨t,b2⟩;exact vd1 Qw 1 m t;exact p18 Qa 20 c0 g0x1 v1 ie l x h.bi g0x0 b2 lm v4 av h.cz o y y2 m j;rcases hb2 g0x0 with j|⟨j,a9⟩|j;exact p18 Qa 21 l x g0x1 v0 a4 j h.b0 h.so ut u1 d3 n h.cz o y y2 s g0x0;exact p18 Qa 22 h.so n u1 g0x1 l a4 ut h.b0 g0x0 v0 x d3 h.cz a9 y y2 s j;exact p18 Qa 23 j w9 u6 g0x1 l h.bi n g0x0 v4 uv d3 h.cz o y y2 a4 s x
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with x|⟨x,a4,b3⟩|x;exact p18 Qa 24 u0 g0x1 la x u8 l h.b0 n h.so u1 av v1 h.cz o y y2 s g0x0;rcases h.vCases with j|⟨j,a9,b6,b9,c5,e2⟩;rcases h.uCases with m|⟨m,b4,c0,b7,d6⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;exact p18 Qa 25 u1 g0x0 lm m j l la h.b0 n cm av t h.cz a4 y y2 s x;exact p18 Qa 26 t g0x0 lm j u8 l la h.b0 v1 cm av u1 h.cz a4 y y2 n x;exact p18 Qa 27 g0x1 v0 c0 l h.so u1 u0 g0x0 h.b0 v1 um h.cz a4 y y2 n s x;exact p18 Qa 28 ut g0x0 v0 u1 l v4 h.bi n cm j c5 h.cz a4 y y2 a9 s x;exact p18 Qa 29 x g0x0 uv lm n l w9 h.bi av cm v4 v1 h.cz o y y2 u6 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with x|⟨x,a4,b3,c3,d3,g5⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p18 Qa 30 av l la v0 g0x1 lm h.b0 n h.so u1 j x h.cz o y y2 s g0x0;exact p18 Qa 31 av l la j v4 g0x1 lm h.b0 n x u1 v1 un h.cz o y y2 g0x0;exact p18 Q0f 0 la l n v0 v4 g0x1 h.b0 x ut u1 d3 h.cz o y y2 av s g0x0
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
theorem G32Psi73skipdx253a0n0sb:JRulesB72 .d .skip 32 ⟨19779792746827712,19779792746827712,-31779240162999296,4938044940671904,13882016473216096,-18820061413888000,-5084922728576096,0,1563099981541322,16082249907073792,439854687232000,-4398546872320000,-6210408175518208,0,248365466077728,161238271749552,516510402951426⟩ 0 42318934697903:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hX
  have u0:=h.q.hv.2
  have u3:=h.q.he.1
  have u4:=h.q.hr
  have u5:=h.limit
  have u7:=h.q.hv.1
  have v2:=hz.hw
  have v4:=h.q.hi
  have v9:=h.pay.pos
  have y1:=hz.hv
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c6,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a5,o,b3,c3⟩|⟨a5,o,b3,c3,d3⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 QG 0 l erz ezr n v4 v9 j u7 m c6 d1 c3 t;exact p16 QG 1 l re erz ezr n v4 v9 v7 un m c6 d1 c3 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 QG 2 l erz ezr n v4 v9 j u7 m c6 d1 d3 t;exact p16 QG 3 l re erz ezr n v4 v9 v7 un j m c6 d1 d3
  ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a5,o⟩|⟨a5,o,b3⟩
   ·rcases h.fix with j|⟨j,a9,b6⟩
    ·rcases h.noGPay with a1|⟨a1,b4⟩|a1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩
      ·exact vd1 Qm 0 j a8
      ·exact p17 Q0 0 u7 h.so u5 u0 n h.b0 b2 v9 j ut s x m a1 o t l
      ·rcases h.zero67plus with a6|a6|a6|a6|⟨a6,c1⟩|a6|a6|a6;exact vd1 Qm 1 a6 j;exact vd3 Ql 0 a6 b2;exact p17 Q0 1 b5 ezr u3 erz n v2 b8 j un s x m a6 o t l;exact p17 Q0 2 a6 erz u0 n v2 u3 j ut s x m u5 o t l;exact p17 Q0 3 u5 u0 u7 n ezr erz c1 j s x m u3 o t l;exact p17 Q0 4 a6 u0 u7 ezr erz n u3 b8 j ut s x m o t l;exact p17 Q0 5 a6 erz ezr u5 n u3 u7 j s x m u0 o t l;exact p17 Q0 6 a6 erz ezr u5 n u3 u7 j s x m u0 o t l
      ·rcases h.zero66 with a6|a6|a6|a6
       ·exact vd1 Qm 1 a6 j
       ·exact vd3 Ql 1 b2 a6
       ·rcases h.vCases with d|⟨d,c4,d5,d7,d9,e3⟩
        ·rcases h.zero67plus with y|y|y|y|⟨y,c7⟩|y|y|y;exact vd1 Qm 1 y j;exact vd3 Ql 1 b2 y;exact p17 Q0 7 b5 u4 j n ezr erz un a1 u7 s x m y o t l;exact p17 Q0 8 y v2 u5 ut n u0 j erz s x m u3 o t l;exact p17 Q0 9 u5 c7 u0 u3 n u7 erz j ut s x m u4 o t l;exact p17 Q0 10 y u3 b5 u4 n u7 erz j ut s x m u0 o t l;exact p17 Q0 11 y u3 erz u4 n u7 u5 j ut s x m u0 o t l;exact p17 Q0 12 y u3 u5 u4 n u7 erz j ut s x m u0 o t l
        ·obtain ⟨ve,vr,vw,_⟩:=y1 d
         exact vd7 QM 0 vr u3 a1 b8 d u0 vw l
       ·exact p17 Q0 13 b5 a6 ez a1 n u0 b8 j ut s x m erz o t l
      ·exact p17 Q0 14 b5 u0 ez u7 n erz b8 j ut s x m u4 o t l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.alignedZero73 a8 b2 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with y|y;exact p17 Q0 15 b5 erz re y n ezr a6 a1 j s x m u4 o t l;exact p17 Q0 16 y u3 u7 u5 n j erz ut s x m u0 o t l;rcases alignedPay with y|⟨y,c7⟩;exact p17 Q0 17 b5 y a1 erz u7 n ezr j un s x m u4 o t l;exact p17 Q0 18 erz u0 u5 u3 n ezr c7 j u7 s x m o t l;exact p17 Q0 19 b5 d u3 v2 n erz u0 u4 j ut s x m o t l;rcases alignedPay with y|y;exact p17 Q0 20 b5 erz u7 u4 n ezr a1 j un s x m y o t l;exact p17 Q0 21 y v2 u3 u0 n erz u5 u4 j ut s x m o t l;rcases alignedPay with y|y;exact p17 Q0 22 b5 erz j un n u7 a1 ezr u4 s x m y o t l;exact p17 Q0 23 y v2 u0 n erz u5 u4 j ut s x m u3 o t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact vd7 QM 1 vw u3 a1 a6 vr b8 u0 l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.zero66 with d|d|d|d;exact vd1 Qm 1 d j;exact vd3 Ql 1 b2 d;rcases h.alignedZero73 a8 b2 with ⟨y,alignedPay⟩|⟨⟨y,c7⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with c2|c2;exact p17 Q0 24 b5 erz c2 a6 n j re a1 ezr s x m u4 o t l;exact p17 Q0 25 c2 ut u5 n j erz u7 u3 s x m u0 o t l;rcases alignedPay with c2|⟨c2,c9⟩;exact p17 Q0 26 b5 erz u4 re n ezr a1 j un s x m c2 o t l;exact p17 Q0 27 c9 u5 u3 n ezr u0 j u7 s x m erz o t l;exact p17 Q0 28 b5 y u3 n erz u0 u4 j ut s x m v2 o t l;rcases alignedPay with c2|c2;exact p17 Q0 29 b5 erz u7 u4 n ezr a1 j un s x m c2 o t l;exact p17 Q0 30 u5 c2 u3 n erz u0 u4 j ut s x m v2 o t l;rcases alignedPay with c2|c2;exact p17 Q0 29 b5 erz u7 u4 n ezr a1 j un s x m c2 o t l;exact p17 Q0 31 u5 c2 u3 n erz u0 u4 j ut s x m v2 o t l;exact p17 Q6 0 b5 ez erz a1 n a6 d b8 j ut s x m o t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact vd7 QM 2 u3 a1 a6 vr vw b8 u0 l
     ·exact vd1 Qm 0 j a1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩
      ·exact vd1 Qm 0 j a8
      ·exact p17 Q6 1 a1 u5 ez ezr u0 n b2 j s x m v4 o t l
      ·rcases h.zero67plus with a6|a6|a6|a6|⟨a6,c1⟩|a6|a6|a6;exact vd1 Qm 1 a6 j;exact vd3 Ql 1 b2 a6;exact p17 Q0 1 b5 ezr u3 erz n v2 b8 j un s x m a6 o t l;exact p17 Q0 2 a6 erz u0 n v2 u3 j ut s x m u5 o t l;exact p17 Q6 2 a6 un u0 n ezr u5 c1 j erz s x m u3 o t l;exact p17 Q0 4 a6 u0 u7 ezr erz n u3 b8 j ut s x m o t l;exact p17 Q6 3 a6 u0 n u3 erz u7 ezr j s x m u5 o t l;exact p17 Q6 4 a6 u0 ezr u5 n u3 erz j s x m u7 o t l
      ·rcases h.zero66 with a6|a6|a6|a6
       ·exact vd1 Qm 1 a6 j
       ·exact vd3 Ql 1 b2 a6
       ·rcases h.vCases with d|⟨d,c4,d5,d7,d9,e3⟩
        ·rcases h.zero67plus with y|y|y|y|⟨y,c7⟩|y|y|y;exact vd1 Qm 1 y j;exact vd3 Ql 1 b2 y;rcases h.zero67 with c2|c2|c2|⟨c2,c9⟩|c2|c2|c2;exact vd1 Qm 1 c2 j;exact vd3 Ql 0 c2 b2;exact p17 Q6 5 b5 u4 u3 erz n ezr c2 j u7 s x m y o t l;exact p17 Q6 6 b5 c9 u3 u4 n ezr erz j un s x m y o t l;exact p17 Q6 7 b5 c2 u3 u4 n ezr erz j un s x m y o t l;exact p17 Q6 8 c2 u4 u3 erz n ezr b5 j un s x m y o t l;exact p17 Q6 9 c2 u3 b5 u4 n ezr erz j un s x m y o t l;exact p17 Q6 10 y u7 u3 n erz u5 j ut s x m u0 o t l;exact p17 Q6 11 u5 c7 erz u3 n u7 u0 j ut s x m u4 o t l;exact p17 Q6 12 y erz u3 b5 n u7 u0 ezr j s x m u4 o t l;exact p17 Q6 13 y erz u3 u0 n u7 u5 j ut s x m u4 o t l;exact p17 Q6 14 y u3 u5 erz n u7 u0 j ut s x m u4 o t l
        ·obtain ⟨ve,vr,vw,_⟩:=y1 d
         exact p17 Q6 15 b5 vr ez erz n v4 ut uv j s x m c4 o t l
       ·exact p17 Q6 16 b5 a6 ez erz n v4 h.q.he.2 un j s x m ezr o t l
      ·exact p17 Q0 14 b5 u0 ez u7 n erz b8 j ut s x m u4 o t l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.alignedZero73 a8 b2 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with y|y;exact p17 Q6 17 b5 ezr ut u3 n d u4 j erz s x m y o t l;exact p17 Q6 18 y u5 ez u3 n u7 erz j ut s x m o t l;rcases alignedPay with y|⟨y,c7⟩;exact p17 Q6 19 y c4 u4 d erz n ezr j un s x m u3 o t l;exact p17 Q6 20 u0 c7 u5 erz n ezr j u7 s x m u3 o t l;exact p17 Q0 19 b5 d u3 v2 n erz u0 u4 j ut s x m o t l;rcases alignedPay with y|y;exact p17 Q6 21 b5 d u3 u4 n ezr erz j un s x m y o t l;exact p17 Q0 21 y v2 u3 u0 n erz u5 u4 j ut s x m o t l;rcases alignedPay with y|y;exact p17 Q6 22 b5 d j un n u3 erz ezr u4 s x m y o t l;exact p17 Q0 23 y v2 u0 n erz u5 u4 j ut s x m u3 o t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact p17 Q6 23 b5 a1 ez u0 n v4 vr uv j s x m c1 o t l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.alignedZero73 a8 b2 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with y|y;exact p17 Q6 24 b5 ezr ut u3 n d u4 j erz s x m y o t l;exact p17 Q6 18 y u5 ez u3 n u7 erz j ut s x m o t l;rcases alignedPay with y|⟨y,c7⟩;exact p17 Q6 25 b5 c4 u4 u3 n ezr erz j un s x m y o t l;exact p17 Q6 26 c7 u5 u3 n ezr erz j u7 s x m u0 o t l;exact p17 Q0 28 b5 d u3 n erz u0 u4 j ut s x m v2 o t l;rcases alignedPay with y|y;exact p17 Q6 27 b5 d u3 u4 n ezr erz j un s x m y o t l;exact p17 Q0 30 u5 y u3 n erz u0 u4 j ut s x m v2 o t l;rcases alignedPay with y|y;exact p17 Q6 28 b5 d u3 u4 n ezr erz j un s x m y o t l;exact p17 Q0 31 u5 y u3 n erz u0 u4 j ut s x m v2 o t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact p17 Q6 29 b5 erz ez u0 n v4 vr uv j s x m c1 o t l
    ·exact p17 Q6 30 b6 v2 u3 az ez n v7 ezr v9 erz un s x m o l
   ·rcases h.fix with j|⟨j,a9,b6⟩
    ·rcases h.noGPay with a1|⟨a1,b4⟩|a1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩
      ·exact vd1 Qm 0 j a8
      ·exact p17 Q6 31 u7 h.so u5 u0 n h.b0 b2 v9 j ut s x m a1 b3 t l
      ·exact p17 Q1 0 erz u7 u0 n v2 j ut b5 s x m u5 b3 t l
      ·exact p17 Q1 1 a1 u7 n ezr erz ez j un b5 s x m u5 b3 t l
      ·exact p17 Q1 2 u0 ez u7 n erz b8 j ut b5 s x m u4 b3 t l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.zero67 with d|d|d|⟨d,c4⟩|d|d|d;exact vd1 Qm 1 d j;exact vd3 Ql 1 b2 d;exact p17 Q1 3 d u3 u7 u5 n j erz ut s x m u0 b3 t l;exact p17 Q1 4 erz u0 u5 u3 n ezr c4 j u7 s x m b3 t l;exact p17 Q1 5 d u3 v2 n erz u0 u4 j ut b5 s x m b3 t l;exact p17 Q1 6 d u3 v2 n erz u0 u4 j ut u5 s x m b3 t l;exact p17 Q1 7 d j u3 n u0 u4 erz v2 u5 s x m ut b3 t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact vd7 QM 1 vw u3 a1 a6 vr b8 u0 l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.zero66 with d|d|d|d;exact vd1 Qm 1 d j;exact vd3 Ql 1 b2 d;rcases h.zero67 with y|y|y|⟨y,c7⟩|y|y|y;exact vd1 Qm 1 y j;exact vd3 Ql 1 b2 y;exact p17 Q1 8 y j u5 n u7 erz ut u3 s x m u0 b3 t l;exact p17 Q1 9 erz u5 u3 n ezr u0 j u7 c7 s x m b3 t l;exact p17 Q1 10 y u3 n erz u0 u4 j ut b5 s x m v2 b3 t l;exact p17 Q1 11 y u3 n erz u0 u4 j ut u5 s x m v2 b3 t l;exact p17 Q1 12 y u3 n erz u0 u4 j ut u5 s x m v2 b3 t l;exact p17 Q1 13 ez erz a1 n a6 d b8 j ut b5 s x m b3 t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact vd7 QM 2 u3 a1 a6 vr vw b8 u0 l
     ·exact vd1 Qm 0 j a1
     ·rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩
      ·exact vd1 Qm 0 j a8
      ·exact p17 Q1 14 u5 ez ezr u0 n b2 j a1 s x m v4 b3 t l
      ·exact p17 Q1 0 erz u7 u0 n v2 j ut b5 s x m u5 b3 t l
      ·rcases h.zero66 with a6|a6|a6|a6
       ·exact vd1 Qm 1 a6 j
       ·exact vd3 Ql 0 a6 b2
       ·rcases h.vCases with d|⟨d,c4,d5,d7,d9,e3⟩
        ·exact p17 Q1 15 u4 u0 erz n d a6 j ut b5 s x m u5 b3 t l
        ·obtain ⟨ve,vr,vw,_⟩:=y1 d
         exact p17 Q1 16 vr ez erz n v4 ut uv j b5 s x m c4 b3 t l
       ·exact p17 Q1 17 a6 ez erz n v4 h.q.he.2 un j b5 s x m ezr b3 t l
      ·exact p17 Q1 2 u0 ez u7 n erz b8 j ut b5 s x m u4 b3 t l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.zero67 with d|d|d|⟨d,c4⟩|d|d|d;exact vd1 Qm 1 d j;exact vd3 Ql 1 b2 d;exact p17 Q1 18 ez u5 u3 n d erz j ut s x m u7 b3 t l;exact p17 Q1 19 c4 u5 erz n ezr j u7 u0 s x m u3 b3 t l;exact p17 Q1 5 d u3 v2 n erz u0 u4 j ut b5 s x m b3 t l;exact p17 Q1 6 d u3 v2 n erz u0 u4 j ut u5 s x m b3 t l;exact p17 Q1 7 d j u3 n u0 u4 erz v2 u5 s x m ut b3 t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact p17 Q1 20 a1 ez u0 n v4 vr uv j b5 s x m c1 b3 t l
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.zero67 with d|d|d|⟨d,c4⟩|d|d|d;exact vd1 Qm 1 d j;exact vd3 Ql 0 d b2;exact p17 Q1 21 ez u5 erz n d u3 j ut s x m u7 b3 t l;exact p17 Q1 22 c4 u5 u3 n ezr erz j u7 u0 s x m b3 t l;exact p17 Q1 10 d u3 n erz u0 u4 j ut b5 s x m v2 b3 t l;exact p17 Q1 11 d u3 n erz u0 u4 j ut u5 s x m v2 b3 t l;exact p17 Q1 12 d u3 n erz u0 u4 j ut u5 s x m v2 b3 t l
       ·obtain ⟨ve,vr,vw,_⟩:=y1 a6
        exact p17 Q1 23 erz ez u0 n v4 vr uv j b5 s x m c1 b3 t l
    ·exact p17 Q1 24 v2 u3 az ez n v7 ezr v9 erz un b6 s x m b3 l
  ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a5,o⟩
   ·rcases h.noGPay with j|⟨j,a9⟩|j;exact p17 Q1 25 u7 ez az v2 n j u0 v9 um v7 s x m o t l;exact p17 Q1 26 a9 v2 ez az u4 n erz u0 v7 ezr s x m o h.pay.floor l;rcases h.fix with a1|⟨a1,b4,c0⟩;rcases h.zeros60 with ⟨a8,b2⟩|⟨a8,b2⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩|⟨a8,b2,b8,b5⟩;exact vd1 Qm 1 a8 a1;exact p17 Q1 27 j u5 ez ezr u0 n b2 a1 s x m v4 o t l;exact p17 Q1 28 b5 erz u7 u0 n v2 u5 a1 ut s x m o t l;exact p17 Q1 29 b5 ezr ez erz n v4 h.q.he.2 un a1 s x m u5 o t l;exact p17 Q1 30 b5 u0 u7 erz n b8 ez a1 ut s x m u4 o t l;exact p17 Q1 31 b5 j ez erz n ezr u0 a1 s x m u5 o t l;exact p17 Qo 0 b5 erz ez v4 n ezr u0 a1 s x m u5 o t l;exact p17 Qo 1 c0 v2 ez az u4 n erz u0 v7 s x m ezr o j l
  ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a5,o⟩
   ·rcases h.noGPay with j|⟨j,a9⟩|j;exact vd8 QN 0 az u3 j v2 h.b0 u7 u0 h.so l;exact p17 Qo 2 a9 v2 ez az u4 n erz u0 v7 ezr s x m o h.pay.floor l;exact p17 Qo 3 j ez az v2 n erz u0 v7 s x m ezr o t l
  ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a5,o,b3⟩|⟨a5,o,b3⟩|⟨a5,o⟩;exact p16 QG 4 kz kwz ez n v4 uk v9 v7 s o m uv b3 t l;exact p16 QG 5 kz kwz ez n v4 uk v9 v7 s x m uv b3 t l;exact p16 QG 6 uk ez kwz n v4 v9 uv v7 s x m kz o t a5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.he.2
  have y:=h.pay.pos
  have u0:=h.q.hc
  have u1:=h.q.hL
  have u2:=h.q.hX
  have u5:=h.q.hv.2
  have u9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have d : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,s⟩|⟨j,s⟩|⟨j,s,c6⟩|⟨j,s,c6⟩|⟨j,s⟩;rcases hf with m|m;exact p18 Qb 0 t m x h.q.hK u9 u0 av u5 y d u1 u2 s uv jetCost n hg;exact p18 Qb 1 j m x h.so t u0 h.b0 u5 av y d un u1 u2 s jetCost n hg;rcases h.far1 hg more j with m|m;rcases h.vCases with a0|⟨a0,a9,b6,b9,c5,e2⟩;rcases hf with l|l;exact p17 Qo 4 h.so j u5 a0 u0 h.b0 x l y d u1 m s um jetCost n hg;rcases splitGap53 h.modT (by decide) (0) with o|o;exact p18 Qb 2 h.so j x h.q.ha t u0 h.b0 av l y o a0 u1 m s jetCost n hg;exact p18 Qb 3 h.so j x o h.q.ha un u0 h.b0 a0 l y t d u1 m s jetCost hg;rcases hf with l|l;exact p17 Qo 5 h.so j u5 t u0 h.b0 x l y uv c5 u1 m s jetCost n hg;exact p18 Qb 4 h.so j x t ut u0 h.b0 a9 l y uv c5 u1 m s jetCost n hg;exact p17 Qo 6 h.so j u5 t gr x h.b0 cm y uv d u1 u2 s jetCost n m;rcases id hp with m|⟨m,a4⟩|m;exact vd3 Ql 2 m j;rcases h.vCases with a0|⟨a0,a9,b6,b9,c5,e2⟩;rcases hf with l|l;exact p17 Qo 7 y h.so l x a0 u0 h.b0 hg u5 d a4 u2 c6 um jetCost n j;rcases splitGap53 h.modT (by decide) (0) with o|o;exact p18 Qb 5 y her l ef u0 t h.so h.b0 a0 hg o av a4 u2 c6 jetCost n j;exact p18 Qb 6 o her l j h.q.ha t h.so h.b0 a0 hg d y un a4 u2 c6 jetCost u0;rcases hf with l|l;exact p17 Qo 8 y h.so l x u0 h.b0 t hg u5 uv c5 a4 u2 c6 jetCost n j;rcases step53 r (33) with o|o;exact vd5 Q03 0 b9 l a9 m hg o;exact p18 Qb 7 x cm ie t a9 o h.so h.b0 y l uv c5 a4 u2 c6 jetCost n j;exact p18 Qb 8 hw u9 ie x her gr av cm t uv d u1 u2 c6 jetCost n m;exact p18 Qb 9 hw u9 ie av x her gr d cm uv t u1 u2 c6 jetCost n j;exact p18 Qb 10 hw u9 ie av x her gr uv cm t d u1 u2 s jetCost n j
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.hi
  have o:=h.q.he.2
  have d:=h.q.hv.2
  have u4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨l,a4⟩:=jetCell
    rcases nu with j|j;exact p19 QO 0 hk d h.so x j u4 h.b0 o av s n un l hX wax1 hg lmu m a4;exact p18 Qb 11 h.so hk d x j u4 h.b0 o s uv n l hX wax1 hg lmu m a4
   ·obtain ⟨l,a4,b3,c3⟩:=jetCell
    rcases nu with j|j;exact p19 QO 1 hk d h.so x j u4 h.b0 o av s n un wax3 l c3 hg xmu m wax1;exact p18 Qb 12 h.so hk d x j u4 h.b0 o s uv n wax3 l c3 hg xmu m wax1
   ·obtain ⟨l,a4,b3,c3⟩:=jetCell
    rcases nu with j|j;exact p19 QO 2 hk d h.so x l u4 h.b0 o av s n un c3 j xmu hg lmu m wax3;exact p18 Qb 13 h.so hk d x l u4 h.b0 o s uv n c3 j xmu hg lmu m wax3
   ·obtain ⟨l,a4,b3⟩:=jetCell
    rcases nu with j|j
    ·exact p19 QO 3 hk h.so x j g0x0 h.b0 o av s n ue rv b3 xmu uv cm lmu m wax2
    ·have a1:=j
     rcases h.vCases with a8|⟨a8,b2,b8,b5,d4,e4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with a6|a6;exact p17 Qo 9 h.so hk ue a8 g0x0 h.b0 h.q.hs re s a6 wax1 b3 wax0 ur cm m wax2;exact p17 Qo 10 h.q.hK hk re a6 a8 g0x0 x s n un wax1 b3 wax0 h.q.hr cm wax2
     ·have vr:=hv a8
      exact p17 Qo 11 h.so hk ut g0x0 h.b0 x o s a8 d4 wax1 b3 wax0 rv cm m wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with l|l;rcases nu with j|j;exact p20 Q04 0 hk d h.so x l av h.b0 o cm s n un y hX xmu3 lmu3 y3 j m g0x0;exact p20 Q04 1 cm hk ue j l h.so h.b0 uv o xmu3 n y x rv s av y3 lmu3 m g0x0;rcases nu with j|j;exact p20 Q04 2 cm hk d l j h.so h.b0 un o lmu3 n xmu3 x lmu y av y3 s m g0x0;exact p19 QO 4 h.so hk x l o h.b0 cm s uv n y rv xmu3 lmu3 ue y3 j m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have o:=h.q.hL
  have u0:=h.q.hX
  have u2:=h.pay.pos
  have u4:=h.q.he.2
  have u6:=h.q.hv.2
  have u7:=h.q.hv.1
  have u9:=h.q.hi
  have v2:=h.q.ha
  have v5:=high.w2
  have v6:=h.q.hc
  have v9:=h.q.he.1
  have y1:=h.q.hp
  have y8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact vd8 QN 1 hw l h.b0 u6 u7 h.so v2 wax0 hg
   ·exact vd8 QN 2 u7 hw u6 v2 h.so h.b0 wax0 l hg
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨t,n,b3⟩
    ·rcases h.vCases with j|⟨j,x,b6,b9,c5,e2⟩;rcases splitGap53 h.modT (by decide) (0) with m|m;rcases h.uCases with a8|⟨a8,b2,b8,b5,d4⟩;rcases step53 r (31) with d|d;exact vd8 QN 3 h.so l u7 v2 h.b0 hg d u6 wax0;exact p17 Qo 12 h.b0 h.so m cm d g0x0 u4 u6 u2 a8 hw wax1 u0 wax2 b3 s wax0;exact vd8 QN 4 l h.b0 b8 h.so hg u6 u7 hw wax0;exact p18 Qb 14 m l u2 av j h.so v6 h.b0 un hg v1 la u4 wax1 u0 wax2 b3 wax0;exact vd5 Q03 1 b9 l x hg hw wax0
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨t,n⟩
    ·rcases h.vCases with j|⟨j,x,b6,b9,c5,e2⟩;rcases splitGap53 h.modT (by decide) (0) with m|m;rcases h.uCases with a8|⟨a8,b2,b8,b5,d4⟩;rcases splitGap53 y1 (by decide) (13) with d|d;exact vd9 QP 0 d l u6 u7 v2 h.so h.b0 u4 hg wax0;rcases step53 r (28) with a7|a7;exact vd9 QP 1 u7 l d v2 ie h.so a7 hg h.b0 wax0;rcases splitGap53 y1 (by decide) (14) with b1|b1;rcases step53 k (17) with c2|c2;exact p17 Qo 13 cm j h.so a8 c2 a7 g0x0 h.b0 u2 d m o u0 wax1 wax0 s n;exact p18 Qb 15 hg c2 b1 u2 la v6 h.b0 j a8 wax0 l m o u0 wax1 a7 s n;exact p17 Qo 14 cm v9 m u2 u9 g0x0 h.b0 j wax0 a8 o u0 wax1 h.so b1 s n;rcases step53 r (30) with d|d;exact p18 Qb 16 u6 l u4 h.so b8 u2 v6 d wax0 hg h.b0 um m o u0 wax1 s n;exact p17 Qo 15 cm d u9 m u2 g0x0 h.b0 uv h.so wax0 b2 o u0 wax1 u4 s n;exact p18 Qb 17 m l j la v2 u6 v6 h.b0 un hg u2 v1 o u0 wax1 wax0 h.so n;rcases splitGap53 y1 (by decide) (14) with m|m;exact vd6 Q05 0 l x b9 m hg u4 wax0;exact p18 Qb 18 ut ie l u9 m g0x0 wax0 u2 uv c5 o u0 wax1 x cm s n
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨t,n,b3,c3⟩
    ·rcases h.vCases with j|⟨j,x,b6,b9,c5,e2⟩;rcases splitGap53 h.modT (by decide) (0) with m|m;exact p18 Qb 19 j l h.b0 la h.so u9 v6 u4 u2 c3 av m wax1 wax2 wax3 hg s wax0;exact p18 Qb 20 v1 l h.b0 la v2 m v6 h.so u2 c3 un u6 wax1 wax2 wax3 hg j wax0;exact p18 Qb 21 h.b0 l ut h.so x u2 v6 u4 u9 c3 uv c5 wax1 wax2 wax3 hg s wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨t,n,b3⟩
    ·rcases h.vCases with j|⟨j,x,b6,b9,c5,e2⟩;rcases splitGap53 h.modT (by decide) (0) with m|m;rcases h.uCases with a8|⟨a8,b2,b8,b5,d4⟩;rcases splitGap53 y1 (by decide) (10) with d|d;exact vd9 QP 2 u6 u7 d v2 l u4 h.b0 hg h.so wax0;rcases step53 k (20) with a7|a7;exact p17 Qo 16 ie u7 a7 h.b0 g0x0 h.so u2 cm d a8 m o wax1 wax2 b3 s wax0;rcases step53 r (22) with b1|b1;exact vd5 Q03 2 hg l a7 v2 b1 wax0;exact p17 Qo 17 u9 d a8 b1 g0x0 h.b0 j cm u2 h.so m o wax1 wax2 b3 s wax0;rcases splitGap53 y1 (by decide) (11) with d|d;exact vd9 QP 3 d h.so u7 b8 l h.b0 u4 hg u6 wax0;rcases step53 k (21) with a7|a7;exact p17 Qo 18 u7 u2 h.so g0x0 h.b0 a7 ie d um m o wax1 wax2 cm b3 s wax0;exact p18 Qb 22 a7 d l b8 v6 j cm u9 um m o wax1 wax2 u2 b3 s wax0;rcases splitGap53 y1 (by decide) (10) with a8|a8;exact vd9 QP 4 a8 v2 l u4 h.b0 hg h.so u6 u7 wax0;rcases step53 k (20) with d|d;exact p17 Qo 19 ie v1 d h.b0 g0x0 m u2 cm a8 un h.so o wax1 wax2 b3 u7 wax0;exact p18 Qb 23 m l u9 j v2 d v6 h.b0 u2 v1 un hg o wax1 wax2 b3 la wax0;rcases splitGap53 y1 (by decide) (11) with m|m;exact vd6 Q05 1 m x l b9 u4 hg wax0;exact p18 Qb 24 m y8 l ie j u9 g0x0 cm uv c5 o wax1 wax2 x b3 s wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨t,n,b3,c3⟩|⟨t,n,b3⟩|⟨t,n,b3⟩|⟨t,n⟩|⟨t,n,b3,c3⟩|⟨t,n,b3⟩|⟨t,n,b3,_⟩|⟨t,n⟩;exact vd3 Ql 25 t wax0;exact vd3 Ql 26 t wax0;exact vd3 Ql 9 t wax0;exact vd3 Ql 15 t wax0;exact vd3 Ql 20 t wax0;exact vd3 Ql 24 t wax0;exact vd3 Ql 27 t wax0;rcases h.mains60 high with ⟨j,x⟩|⟨j,x,b6,b9⟩|⟨j,x,b6,b9⟩|⟨j,x,b6,b9,c5⟩|⟨j,x,b6,b9,c5⟩;exact p18 Qb 25 x v5 u6 y8 ie g0x0 lm cm v1 av o u0 y7 uv n l wax0;rcases step53 p (213) with m|m;exact p18 Qb 26 b9 u7 l u4 x g0x0 cm ie j ut o u0 y7 m n s wax0;rcases h.vCases with a8|⟨a8,b2,b8,b5,d4,e4⟩;rcases step53 e (0) with d|d;exact p18 Qb 27 u9 x d v2 l g0x0 cm ie b9 j ut o u0 y7 n s wax0;rcases step53 k (34) with a7|a7;exact p18 Qb 28 m a7 lm v5 l d g0x0 av cm j u6 o u0 y7 n s wax0;exact p18 Qb 29 a8 b6 a7 v2 l g0x0 cm d b9 j ut o u0 y7 n s wax0;exact p18 Qb 30 u4 a8 cm l v5 u6 g0x0 b9 uv j o u0 y7 b2 n s wax0;rcases h.vCases with m|⟨m,b4,c0,b7,d6,g3⟩;exact p18 Qb 31 b9 cm lm g0x0 u4 x m j ut o u0 y7 l n s wax0;exact vd6 Q05 2 u9 b6 v5 u4 m b4;exact p18 Qq 0 b9 u7 cm l ie x g0x0 v9 lm j ut o u0 y7 n s wax0;exact p18 Qq 1 b9 cm v9 x l g0x0 u7 lm j ut o u0 y7 ie n s wax0
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨t,n⟩
     ·rcases h.mains60 high with ⟨j,x⟩|⟨j,x,b6,b9⟩|⟨j,x,b6,b9⟩|⟨j,x,b6,b9,c5⟩|⟨j,x,b6,b9,c5⟩;exact p18 Qq 2 x av u6 v5 ie g0x0 cm l lm v1 o u0 wax1 uv n y8 ge8;exact p18 Qq 3 b9 l u7 x u4 b6 g0x0 cm v5 j ut o u0 wax1 n s ge8;exact p18 Qq 4 b9 u4 cm high.w5 u6 g0x0 v5 u9 uv j o u0 wax1 l n s ge8;exact p18 Qq 5 b9 lm v9 l ie x g0x0 u7 cm j ut o u0 wax1 n s ge8;exact p18 Qq 6 b9 u7 cm x v9 g0x0 l lm j ut o u0 wax1 ie n s ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases h.vCases with t|⟨t,n,b3,c3,d3,g5⟩;rcases hb2 g0x0 with j|⟨j,x⟩|j;exact p18 Qq 7 av l la g0x1 t j h.b0 u4 h.so u2 v1 un o u0 y y3 s g0x0;exact p18 Qq 8 la u6 t g0x1 l v2 h.b0 u2 g0x0 h.so av v1 x u0 y y3 s j;exact p18 Qq 9 u2 j u9 lm g0x1 l t un g0x0 v9 av v1 o u0 y y3 s;exact p18 Qq 10 la l u4 g0x1 v5 u9 h.b0 t av u2 d3 o u0 y ut y3 s g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with t|⟨t,n,b3⟩|t;exact p18 Qq 11 av g0x1 u6 t u9 l h.b0 u4 h.so u2 v1 un o u0 y y3 s g0x0;rcases h.vCases with j|⟨j,x,b6,b9,c5,e2⟩;rcases splitGap53 h.modT (by decide) (0) with m|m;rcases h.uCases with a8|⟨a8,b2,b8,b5,d4⟩;exact p18 Qq 12 u2 g0x1 lm j a8 l la h.b0 v9 g0x0 av m n b3 y y3 s t;exact p18 Qq 13 g0x1 u9 b8 l h.so u2 j g0x0 h.b0 um m n b3 y u4 y3 s t;exact p18 Qq 14 m g0x1 lm j v2 l la h.b0 v1 g0x0 un u2 n b3 y y3 v9 t;exact p18 Qq 15 ut g0x0 u9 u2 l v5 u4 cm j c5 n b3 y x y3 s t;exact p18 Qq 16 t g0x0 uv lm ie l y8 cm v5 av v1 o u0 y u4 y3 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact p18 Qq 17 av l la v5 g0x1 lm h.b0 u9 h.so u2 v1 u4 o u0 y y3 s cm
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
theorem G128Boost73psiex301a0n0M1:JRulesB72 .e .psi 128 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have d:=h.q.hv.1
  have u1:=h.q.hr
  have u6:=h.limit
  have u7:=h.q.he.1
  have v0:=hz.hw
  have v2:=h.q.hi
  have v4:=h.q.hv.2
  have y0:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v3 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,s,c6,d1⟩|⟨j,s⟩|⟨j,s⟩|⟨j,s⟩|⟨j,s⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,a4,b3,c3⟩|⟨a5,a4,b3,c3,d3⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨o,n,b6,b9⟩|⟨o,n,b6,b9,c5⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qx 0 j ue d erz v2 t h.bi ezr y0 l s d1 c3 b9 y;exact p16 Qx 1 j re erz ezr t h.bi v2 y0 v3 un s d1 c3 b9 l;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qx 2 j ue d erz v2 t h.bi ezr y0 l s d1 c3 c5 y;exact p16 Qx 3 j re erz ezr t h.bi v2 y0 v3 un l s d1 c3 c5
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨o,n,b6,b9⟩|⟨o,n,b6,b9,c5⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qx 4 j ue d erz v2 t h.bi ezr y0 l s d1 d3 b9 y;exact p16 Qx 5 j re erz ezr t h.bi v2 y0 v3 un l s d1 d3 b9;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qx 6 j ue d erz v2 t h.bi ezr y0 l s d1 d3 c5 y;exact p16 Qx 7 j re erz ezr t h.bi v2 y0 v3 un l s d1 d3 c5
  ·rcases h.noGPay with a5|⟨a5,a4⟩|a5
   ·exact vd8 QK 0 v0 u7 az a5 h.b0 d v4 h.so j
   ·rcases h.cash67 with o|⟨o,n⟩
    ·exact vd1 Qy 0 a5 o
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩|⟨l,b4,c0⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;exact p17 Q7 0 a4 v0 u1 az a5 t v3 erz n d av x s b4 m h.bi j;exact p17 Q7 1 v0 u1 az a5 t v3 erz n d av a4 x s b4 b8 h.bi j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;exact p17 Q7 2 v0 u1 az a5 t v3 erz n d av a4 x s c0 m h.bi j;exact p17 Q7 3 v0 u1 az a5 t v3 erz n d av a4 x s c0 b8 h.bi j
   ·have mixZ:=pickZero73_1 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨o,n⟩|⟨o,n,b6⟩
    ·rcases h.zeros60 with ⟨l,b4⟩|⟨l,b4⟩|⟨l,b4,c0,b7⟩|⟨l,b4,c0,b7⟩|⟨l,b4,c0,b7⟩|⟨l,b4,c0,b7⟩|⟨l,b4,c0,b7⟩
     ·rcases h.cash67 with a8|⟨a8,m⟩
      ·exact vd1 Qy 0 l a8
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a6,c1⟩|⟨a6,c1,c8⟩;exact p17 Q7 4 b4 v0 l az av t h.bi m erz d u1 x s n v3 c1 j;exact p17 Q7 5 v0 l az av t h.bi m erz d u1 b4 x s n v3 c8 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;exact p17 Q7 6 a5 u6 ez ezr l t h.bi b4 un re x s n v2 m y j;exact p17 Q7 7 u6 ez ezr l t h.bi b4 un re a5 x s n v2 b8 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;rcases h.zero67plus with a6|a6|a6|a6|⟨a6,c1⟩|a6|a6|a6;exact vd1 Qy 0 a6 l;exact vd3 Q4 0 a6 b4;exact p17 Q7 8 b7 ezr d erz t h.bi v0 c0 l un x s n a6 m y j;exact p17 Q7 9 a6 erz v4 t h.bi v0 u1 u7 l ut x s n u6 m y j;exact p17 Q7 10 a6 un erz t h.bi ezr u6 c1 l u1 x s n d m y j;exact p17 Q7 11 a6 v4 d ezr l t h.bi erz u7 c0 ut x s n m y j;exact p17 Q7 12 a6 u1 l t h.bi u7 erz d ezr v4 x s n u6 m y j;exact p17 Q7 13 a6 l u6 erz v4 t h.bi u7 d u1 x s n ezr m y j;exact p17 Q7 14 erz d v4 t h.bi v0 u6 l ut b7 x s n u1 b8 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;rcases h.zero66 with a6|a6|a6|a6;exact vd1 Qy 0 a6 l;exact vd3 Q4 1 b4 a6;rcases h.alignedZero73 l b4 with ⟨a7,alignedPay⟩|⟨⟨a7,c4⟩,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q7 15 b7 u1 u7 erz t h.bi ezr a7 l d x s n b1 m y j;exact p17 Q7 16 b1 erz ez u1 u7 t h.bi d l ut x s n u6 m y j;rcases alignedPay with b1|⟨b1,c7⟩;exact p17 Q7 17 b7 c4 u7 u1 t h.bi ezr erz l d x s n b1 m y j;exact p17 Q7 18 u6 c7 ut u1 t h.bi u7 erz d l x s n ez m y j;exact p17 Q7 19 b7 a7 re t h.bi l v4 erz d ut x s n u1 m y j;rcases alignedPay with b1|b1;exact p17 Q7 20 a7 u1 u7 erz t h.bi ezr b7 l d x s n b1 m y j;exact p17 Q7 21 b1 erz v4 t h.bi d u6 u7 l ut x s n u1 m y j;rcases alignedPay with b1|b1;exact p17 Q7 22 a7 u1 b7 u7 t h.bi ezr erz l d x s n b1 m y j;exact p17 Q7 23 b1 u7 u6 erz t h.bi ut v4 d l x s n u1 m y j;exact p17 Q7 24 b7 a6 ez erz t h.bi v2 l un re x s n ezr m y j;exact p17 Q7 25 ezr ez erz t h.bi v2 l un re b7 x s n u6 b8 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;exact p17 Q7 26 b7 l ez u1 erz t h.bi c0 d u7 ut x s n m y j;exact p17 Q7 27 l ez u1 erz t h.bi c0 d u7 ut b7 x s n b8 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;rcases h.alignedZero73 l b4 with ⟨a6,alignedPay⟩|⟨⟨a6,c1⟩,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩;rcases alignedPay with a7|a7;exact p17 Q7 28 b7 l ezr u7 t h.bi v0 a6 u1 erz x s n a7 m y j;exact p17 Q7 29 u6 a7 ez erz d t h.bi u1 l ut x s n u7 m y j;rcases alignedPay with a7|⟨a7,c4⟩;exact p17 Q7 30 c1 erz a6 u7 t h.bi u1 ezr l d x s n a7 m y j;exact p17 Q7 31 c4 erz u1 u7 t h.bi u6 ezr l d x s n v4 m y j;exact p17 Qc 0 b7 a6 d v0 t h.bi erz u1 l ut x s n v4 m y j;rcases alignedPay with a7|a7;exact p17 Qc 1 a6 u1 u7 erz t h.bi ezr b7 l d x s n a7 m y j;exact p17 Qc 2 a7 v4 v0 u1 t h.bi erz u6 l ut x s n d m y j;rcases alignedPay with a7|a7;exact p17 Qc 3 a6 u1 u7 erz t h.bi ezr b7 l d x s n a7 m y j;exact p17 Qc 4 a7 v4 v0 erz t h.bi u6 u1 l ut x s n d m y j;exact p17 Qc 5 a5 ez v2 t h.bi ezr l un re b7 x s n u6 b8 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩|⟨a8,m,b8⟩;rcases h.alignedZero73 l b4 with ⟨a6,alignedPay⟩|⟨⟨a6,c1⟩,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩;rcases alignedPay with a7|a7;exact p17 Qc 6 b7 u1 l u7 t h.bi v0 a6 ut erz x s n a7 m y j;exact p17 Q7 29 u6 a7 ez erz d t h.bi u1 l ut x s n u7 m y j;rcases alignedPay with a7|⟨a7,c4⟩;exact p17 Qc 7 b7 c1 u1 u7 t h.bi ezr erz l d x s n a7 m y j;exact p17 Qc 8 c4 u7 u1 u6 t h.bi ezr erz l d x s n v4 m y j;exact p17 Qc 9 b7 a6 d v0 t h.bi erz u1 l ut x s n v4 m y j;rcases alignedPay with a7|a7;exact p17 Qc 10 a6 erz u7 u1 t h.bi ezr b7 l d x s n a7 m y j;exact p17 Qc 11 a7 u1 d v0 t h.bi erz u6 l ut x s n v4 m y j;rcases alignedPay with a7|a7;exact p17 Qc 12 a6 erz u7 u1 t h.bi ezr b7 l d x s n a7 m y j;exact p17 Qc 13 a7 u1 v4 v0 t h.bi erz u6 l ut x s n d m y j;exact p17 Qc 14 a5 ez v2 t h.bi ezr l un re b7 x s n u6 b8 y j
    ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨l,b4⟩|⟨l,b4,c0⟩;exact p17 Qc 15 u1 ez az v0 t h.bi erz d v3 a5 x s b6 ezr b4 y j;exact p17 Qc 16 u1 ez az v0 t h.bi erz d v3 a5 x s b6 ezr c0 y j
  ·rcases h.noGPay with a5|⟨a5,a4⟩|a5
   ·exact vd8 QK 1 h.so v0 u7 az a5 h.b0 d v4 j
   ·rcases h.cash67 with o|⟨o,n⟩
    ·exact vd1 Qy 0 a5 o
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 17 a4 v0 u1 az a5 t v3 erz n d av x s b4 m h.bi j
   ·rcases h.zeros60 with ⟨o,n⟩|⟨o,n⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩
    ·rcases h.cash67 with l|⟨l,b4⟩
     ·exact vd1 Qy 0 o l
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a8,m⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a6,c1⟩
       ·exact p17 Qc 18 n v0 v3 az av t h.bi b4 erz o u1 x s m d c1 j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 19 a5 u6 ez ezr o t h.bi n un re x s b4 v2 m y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 20 b9 erz d v4 t h.bi v0 u6 o ut x s b4 u1 m y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 21 b9 ezr ez erz t h.bi v2 o un re x s b4 u6 m y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 22 b9 o ez u1 erz t h.bi b6 d u7 ut x s b4 m y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 23 b9 a5 ez v2 t h.bi ezr o un re x s b4 u6 m y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 24 b9 a5 ez v2 t h.bi ezr o un re x s b4 u6 m y j
  ·rcases h.noGPay with a5|⟨a5,a4⟩|a5
   ·exact vd8 QK 2 h.so v0 u7 az a5 h.b0 d v4 j
   ·rcases h.cash67 with o|⟨o,n⟩
    ·exact vd1 Qy 0 a5 o
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 25 a4 v0 u1 az a5 t h.bi v3 n d av x s b4 m erz j
   ·rcases h.zeros60 with ⟨o,n⟩|⟨o,n⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩|⟨o,n,b6,b9⟩
    ·rcases h.cash67 with l|⟨l,b4⟩
     ·exact vd1 Qy 0 o l
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a8,m⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a6,c1⟩
       ·exact p17 Qc 26 n v0 o az d t h.bi b4 erz u1 av x s m v3 c1 j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 27 a5 u6 ez ezr o t h.bi n un re x s b4 v2 m y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 28 b9 erz d v4 t h.bi v0 u6 o ut x s b4 u1 m y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 29 b9 ezr ez erz t h.bi v2 o un re x s b4 u6 m y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 30 b9 o ez u1 erz t h.bi b6 d u7 ut x s b4 m y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qc 31 b9 a5 ez v2 t h.bi ezr o un re x s b4 u6 m y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b4⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a8,m⟩
      ·exact p17 Qu 0 b9 a5 ez v2 t h.bi ezr o un re x s b4 u6 m y j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,a4,b3⟩|⟨a5,a4,b3⟩|⟨a5,a4⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨o,n,b6⟩|⟨o,n,b6⟩|⟨o,n⟩;exact p16 Qx 8 ez kwz t h.bi v2 uk y0 uv v3 x s b3 kz b6 y j;exact p16 Qx 9 ez kwz t h.bi v2 uk y0 uv v3 x s b3 kz b6 y j;exact vd3 Q4 2 a5 o
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨o,n,b6⟩|⟨o,n,b6⟩|⟨o,n⟩;exact p16 Qx 10 ez kwz t h.bi v2 uk y0 uv v3 x s b3 kz b6 y j;exact p16 Qx 11 ez kwz t h.bi v2 uk y0 uv v3 x s b3 kz b6 y j;exact vd3 Q4 2 a5 o
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨o,n,b6⟩|⟨o,n,b6⟩|⟨o,n⟩;exact vd3 Q4 2 o a5;exact vd3 Q4 2 o a5;exact p16 Qx 12 ez kwz t h.bi v2 uk y0 uv v3 x s a4 kz n y a5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u1:=h.q.hi
  have u3:=h.q.hL
  have u4:=h.q.hc
  have u5:=h.pay.pos
  have u7:=h.q.he.1
  have u9:=h.q.he.2
  have v0:=h.q.hv.1
  have v1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,o⟩|⟨l,o⟩|⟨l,o,c6⟩|⟨l,o,c6⟩|⟨l,o⟩;rcases hf with m|m;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact p17 Qu 1 u1 m ie u9 u4 h.bi uk u5 y u3 o s uv jetCost x hg;exact p17 Qu 2 h.so j ie u1 u4 h.bi m u5 uv y u3 o d u7 jetCost x hg;exact vd3 Q4 3 l j;exact vd3 Q4 4 l j;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact p18 Qd 0 l m u7 h.so h.q.ha u4 h.b0 u1 av u5 y v0 u3 o s jetCost x hg;exact p18 Qd 1 h.so l v0 u7 u1 u4 h.b0 av m u5 y un u3 o d jetCost x hg;exact vd3 Q4 3 l j;exact vd3 Q4 4 l j;rcases hf with m|m;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact vd3 Q4 5 l j;exact p17 Qu 3 h.so l u1 u4 h.bi ie m u5 uv y u3 o d u7 jetCost x hg;exact vd3 Q4 6 l j;exact vd3 Q4 7 l j;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact vd3 Q4 5 l j;exact p18 Qd 2 h.so l v0 u7 u1 u4 h.b0 av m u5 y un u3 o d jetCost x hg;exact vd3 Q4 6 l j;exact vd3 Q4 7 l j;rcases hf with m|m;rcases id hp with j|⟨j,s⟩|j;exact vd3 Q4 8 j l;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,c0⟩|⟨n,t,c0⟩|⟨n,t⟩;exact vd3 Q4 9 n l;exact vd3 Q4 8 t l;exact p17 Qu 4 u5 h.so m ie u1 u4 h.bi hg uv y s c6 c0 u7 jetCost x l;exact vd3 Q4 10 j n;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,c0⟩|⟨n,t,c0⟩|⟨n,t⟩;exact vd3 Q4 4 n j;exact vd3 Q4 11 t j;exact vd3 Q4 10 n j;exact p17 Qu 5 u5 h.so m ie u1 u4 h.bi hg uv y u3 c6 t u7 jetCost x j;rcases id hp with j|⟨j,s⟩|j;exact vd3 Q4 8 j l;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,c0⟩|⟨n,t,c0⟩|⟨n,t⟩;exact vd3 Q4 9 n l;exact vd3 Q4 8 t l;exact p18 Qd 3 u5 h.so m av v0 u1 u4 h.b0 u7 hg y un s c6 c0 jetCost x j;exact vd3 Q4 10 j n;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,c0⟩|⟨n,t,c0⟩|⟨n,t⟩;exact vd3 Q4 4 n j;exact vd3 Q4 11 t j;exact vd3 Q4 10 n j;exact p18 Qd 4 v1 m av ie u1 hw h.bi her cm u9 un y u3 c6 t jetCost x j;rcases costs53 mix hp with ⟨m,a4⟩|⟨m,a4,b3⟩|⟨m,a4,b3⟩|⟨m,a4⟩;exact vd3 Q4 12 m l;exact vd3 Q4 13 a4 l;exact vd3 Q4 14 m l;exact p18 Qd 5 hw v1 ie av u9 her gr h.bi y cm uv u1 u3 c6 a4 jetCost x l;rcases costs53 mix hp with ⟨m,a4⟩|⟨m,a4,b3⟩|⟨m,a4,b3⟩|⟨m,a4⟩;exact vd3 Q4 15 m l;exact vd3 Q4 16 a4 l;exact vd3 Q4 17 m l;exact p18 Qd 6 hw v1 ie av u9 her gr h.bi uv cm u1 y u3 o a4 jetCost x l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hi
  have o:=h.pay.pos
  have u1:=h.q.he.1
  have u6:=h.q.ha
  have u7:=h.q.hv.1
  have u8:=h.q.hr
  have v4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u8;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have d : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,b2⟩:=mixCell
     obtain ⟨a6,c1⟩:=jetCell
     exact p19 QV 0 hk u1 h.so u6 j v4 h.b0 u7 x o av d wax0 wax1 b2 lmu c1 s hg
    ·rcases nearDiv53 nuq with n|⟨n,a9⟩
     ·have l:=j
      have m:=j
      obtain ⟨a6,c1⟩:=mixCell
      obtain ⟨a7,c4⟩:=jetCell
      exact p18 Qd 7 h.so hk x j v4 h.bi ie o uv d wax0 wax1 c1 lmu u1 c4 s hg
     ·have l:=j
      have m:=j
      obtain ⟨a6,c1⟩:=mixCell
      obtain ⟨a7,c4⟩:=jetCell
      exact vd2 QW 0 a7 a9 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,b2,b8,b5⟩:=mixCell
     obtain ⟨a6,c1,c8,d2⟩:=jetCell
     exact p19 QV 1 hk u1 h.so u6 v4 h.b0 u7 x o av d wax3 wax0 hg b5 l d2 s wax1
    ·rcases nearDiv53 nuq with n|⟨n,a9⟩
     ·have l:=j
      have m:=j
      obtain ⟨a6,c1,c8,d2⟩:=mixCell
      obtain ⟨a7,c4,d5,d7⟩:=jetCell
      exact p18 Qd 8 h.so hk x v4 h.bi ie o uv d wax3 wax0 hg d2 m u1 d7 s wax1
     ·have l:=j
      have m:=j
      obtain ⟨a6,c1,c8,d2⟩:=mixCell
      obtain ⟨a7,c4,d5,d7⟩:=jetCell
      exact vd2 QW 1 a9 a7 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,b2,b8,b5⟩:=mixCell
     obtain ⟨a6,c1,c8,d2⟩:=jetCell
     exact p19 QV 2 hk u1 h.so u6 wax0 v4 h.b0 u7 x o av d hg j b5 lmu d2 s wax3
    ·rcases nearDiv53 nuq with n|⟨n,a9⟩
     ·have l:=j
      have m:=j
      obtain ⟨a6,c1,c8,d2⟩:=mixCell
      obtain ⟨a7,c4,d5,d7⟩:=jetCell
      exact p18 Qd 9 h.so hk x wax0 v4 h.bi ie o uv d hg j d2 lmu u1 d7 s wax3
     ·have l:=j
      have m:=j
      obtain ⟨a6,c1,c8,d2⟩:=mixCell
      obtain ⟨a7,c4,d5,d7⟩:=jetCell
      exact vd2 QW 2 a9 hg a7
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,b2,b8⟩:=mixCell
     obtain ⟨a6,c1,c8⟩:=jetCell
     exact p19 QV 3 hk re h.so ie j g0x0 h.b0 uk x o av d c8 cm b8 lmu u8 s wax2
    ·have n:=j
     have l:=j
     obtain ⟨m,b2,b8⟩:=mixCell
     obtain ⟨a6,c1,c8⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a7|a7;exact p17 Qu 6 h.so hk x g0x0 h.bi u1 ie o ur a7 c8 cm b8 wax0 rv s wax2;exact p17 Qu 7 hk h.q.hs u1 a7 x g0x0 h.bi u7 o d un c8 cm b8 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j
   ·rcases nu2 with n|n;rcases nu with l|l;exact p21 QA 0 hk u1 h.so u6 j x h.b0 u7 cm o av d y2 hL y lmu3 l y3 n s g0x0;exact p21 QA 1 cm hk l u6 j h.so h.b0 u1 u7 x d y o u8 lmu3 y2 av y3 n s g0x0;rcases nu with l|l;exact p21 QA 2 cm hk n ie j h.so h.b0 u1 un x d y2 o lmu3 u8 y av y3 l s g0x0;exact p21 QA 3 cm hk n ie j h.so h.b0 re uk x d y2 o u8 y l av y3 lmu3 s g0x0
   ·rcases nearDiv53 nuq3 with n|⟨n,a9⟩
    ·rcases nu2 with l|l;rcases nu with m|m;exact p21 QA 4 cm hk j u6 l h.so h.b0 d u7 x u1 o lmu2 y y2 m av y3 lmu3 s g0x0;exact p21 QA 5 cm hk j u6 l h.so h.b0 u1 u7 x d y o n lmu2 y2 av y3 m s g0x0;rcases nu with m|m;exact p21 QA 6 cm hk j ie m h.so h.b0 u1 un x d y2 o lmu n y av y3 l s g0x0;exact p20 QL 0 h.so hk x j ie h.bi cm o uv d y2 n y lmu3 m u1 y3 l s g0x0
    ·rcases nu2 with l|l
     ·rcases nu with m|m;exact p21 QA 7 n u1 lmu2 u6 l x h.b0 u7 cm o av d h.so y y2 m y3 hk s g0x0;exact p21 QA 8 cm u8 m u6 l h.so h.b0 d lmu2 x u1 u7 o y y2 av y3 hk s g0x0
     ·rcases nu with m|m
      ·exact p21 QA 9 cm u8 l u6 m h.so h.b0 u1 lmu x d ie o y y2 av y3 hk s g0x0
      ·rcases h.bucket hg with a6|⟨a6,c1⟩|⟨a6,c1⟩|⟨a6,c1⟩
       ·exact vd1 Qy 1 a6 g0x0
       ·rcases splitGap53 h.modT (by decide) (0) with a7|a7
        ·rcases h.vCases with b1|⟨b1,c7,g0,g2,g1,g7⟩
         ·exact p20 QL 1 hk n u1 b1 h.q.hs h.bi u8 x o a7 c1 y2 ur y m y3 l s g0x0
         ·have vr:=hv b1
          exact p20 QL 2 h.so n uv hk h.bi x ie o b1 a7 c1 y2 rv y m y3 l s g0x0
        ·exact p20 QL 3 hk n u1 a7 x h.q.hs h.bi ie o d un c1 y2 rv y m y3 l g0x0
       ·exact p20 QL 4 h.so n x c1 h.bi u1 ie o ur d hk y2 rv y m y3 l s a6
       ·exact p20 QL 5 h.so n x c1 h.bi u1 ie o ur d hk y2 rv y m y3 l s a6
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have o:=h.q.hv.1
  have u1:=h.q.hL
  have u3:=h.q.he.1
  have u8:=h.pay.pos
  have u9:=h.q.hi
  have v2:=high.w2
  have v3:=h.q.ha
  have v4:=h.q.hc
  have v5:=h.q.he.2
  have y0:=h.q.hv.2
  have y5:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QK 3 hw l h.b0 y0 o h.so v3 wax0 hg
   ·exact vd8 QK 4 o v3 y0 wax0 h.b0 hw h.so l hg
   ·obtain ⟨j,m,b3⟩:=mixCell
    obtain ⟨n,s,b6⟩:=jetCell
    exact p18 Qd 10 hw o v1 av ie h.so v4 h.b0 v3 hg l u8 wax1 wax2 b3 b6 t wax0
   ·obtain ⟨j,m⟩:=mixCell
    obtain ⟨n,s⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with x|x;rcases splitGap53 y5 (by decide) (57) with a8|a8;rcases step53 k (69) with a6|a6;exact vd8 QK 5 a6 l y0 o v3 h.so h.b0 hg wax0;rcases step53 i (0) with a7|a7;exact vd9 QQ 0 a7 l la o v3 h.b0 v5 hg a8 wax0;exact p18 Qd 11 ie l la h.bi a7 v4 a6 y0 hg u8 av x u1 wax1 m s t wax0;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;rcases h.highCash64 high with ⟨a7,c4⟩|a7|⟨a7,c4,d5,d7⟩|⟨a7,c4,d5,d7⟩;exact vd2 QW 3 a7 a6 x;exact p18 Qd 12 a8 l u9 a7 g0x0 h.bi wax0 u8 ie x u3 u1 wax1 m a6 s t cm;exact p18 Qd 13 wax0 c4 h.so ie v4 h.b0 l hg u8 u9 x u1 wax1 m u3 s t a6;exact vd9 QQ 1 y0 l h.so v5 hw h.b0 d5 hg o wax0;rcases splitGap53 y5 (by decide) (58) with a7|a7;exact p18 Qd 14 hg l a7 c8 uv v4 h.b0 wax0 h.so u9 o x u1 wax1 m u8 s t;exact p17 Qu 8 a7 cm h.so u3 g0x0 h.bi wax0 uv u9 o x u1 wax1 m u8 s t;exact p18 Qd 15 x l v1 h.so u3 u9 v4 h.b0 un hg u8 o u1 wax1 m s av wax0
   ·obtain ⟨j,m,b3,d⟩:=mixCell
    obtain ⟨n,s,b6,b9⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with x|x;rcases step53 r (102) with a8|a8;rcases splitGap53 y5 (by decide) (50) with a6|a6;exact vd9 QQ 2 h.b0 l y0 o v3 h.so a6 hg v5 wax0;exact vd9 QQ 3 a8 a6 l h.b0 v3 o h.so hg ie wax0;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;rcases h.vCases with a7|⟨a7,c4,d5,d7,d9,e3⟩;rcases splitGap53 y5 (by decide) (51) with b1|b1;exact p17 Qu 9 u9 u8 h.so a6 cm g0x0 h.bi a7 b1 a8 x wax1 wax3 d b9 t wax0;exact p17 Qu 10 cm b1 u8 a6 u9 g0x0 h.bi a7 u3 x wax1 wax3 d h.so b9 t wax0;rcases splitGap53 y5 (by decide) (51) with b1|b1;exact vd6 QX 0 v5 c4 b1 d7 hg l wax0;exact p18 Qd 16 l h.pay.floor b1 uv u9 g0x0 h.bi a7 ie cm x wax1 wax3 d c4 b9 t wax0;rcases step53 k (77) with a7|a7;exact p18 Qd 17 h.so o u8 um a7 ie v4 hg h.b0 c8 l x wax1 wax3 d b9 t wax0;exact p18 Qd 18 u3 a7 c1 c8 uv v4 h.bi u8 hg l x wax1 wax3 d u9 b9 t wax0;exact p18 Qd 19 h.b0 l h.so u3 u9 v4 x u8 hg v1 un o wax1 wax3 d b9 av wax0
   ·obtain ⟨j,m,b3⟩:=mixCell
    obtain ⟨n,s,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with x|x;rcases step53 r (89) with a8|a8;exact p18 Qd 20 o h.so a8 v3 l v4 h.b0 u8 hg ie av x u1 wax2 b3 b6 t wax0;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;rcases h.vCases with a7|⟨a7,c4,d5,d7,d9,e3⟩;rcases step53 k (83) with b1|b1;exact p17 Qu 11 ie u8 o b1 g0x0 h.b0 cm a8 h.so a6 x u1 wax2 b3 b6 t wax0;exact p17 Qu 12 u3 u9 a8 a6 g0x0 h.bi a7 cm u8 b1 x u1 wax2 b3 b6 t wax0;exact p18 Qd 21 ie l u9 h.so c4 u8 v4 a7 h.b0 hg a6 x u1 wax2 b3 b6 t wax0;rcases step53 r (91) with a7|a7;exact p18 Qd 22 l h.so c8 o v4 a7 ie hg h.b0 um x u1 wax2 b3 u8 b6 t wax0;exact p17 Qu 13 a7 o h.so uv g0x0 cm u9 u3 h.bi x u1 wax2 b3 u8 b6 t wax0;exact p18 Qd 23 h.so u9 v1 u3 l v4 h.b0 u8 hg x un o u1 wax2 b3 b6 av wax0
   ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,b3,d⟩|⟨j,m,b3,d⟩|⟨j,m,b3,d,d3⟩|⟨j,m,b3,d,d3⟩
    ·rcases h.cash67 with n|⟨n,s⟩
     ·exact vd1 Qy 0 j n
     ·obtain ⟨x,b4,c0,_⟩:=mixCell
      obtain ⟨a8,b2,b8,_⟩:=jetCell
      exact p18 Qd 24 m cm l ie v1 g0x0 h.bi lm u3 v2 j av wax1 wax2 c0 b8 o wax0
    ·obtain ⟨n,s,b6,_⟩:=mixCell
     obtain ⟨x,b4,c0,_⟩:=jetCell
     rcases splitGap53 y5 (by decide) (42) with a8|a8;rcases step53 p (373) with a6|a6;exact vd9 QQ 4 d o y0 m a6 l g0x0 v5 a8 wax0;exact p18 Qd 25 av b3 a8 v3 l v4 h.bi hg a6 y0 j o wax1 wax2 b6 c0 t wax0;exact p18 Qd 26 d l u9 b3 ie g0x0 h.bi m cm j ut wax1 wax2 b6 a8 c0 t wax0
    ·rcases h.vCases with n|⟨n,s,b6,b9,c5,e2⟩
     ·obtain ⟨x,b4,c0,_⟩:=mixCell
      obtain ⟨a8,b2,b8,_⟩:=jetCell
      exact p18 Qd 27 d cm v3 lm g0x0 h.bi v5 m n j ut wax1 wax2 c0 l b8 t wax0
     ·exact vd6 QX 1 u9 b3 v2 v5 n s
    ·obtain ⟨n,s,b6,_⟩:=mixCell
     obtain ⟨x,b4,c0,_⟩:=jetCell
     exact p18 Qd 28 d o cm l lm m g0x0 h.bi u3 j ut wax1 wax2 b6 ie c0 t wax0
    ·obtain ⟨n,s,b6,_⟩:=mixCell
     obtain ⟨x,b4,c0,_⟩:=jetCell
     exact p18 Qd 29 d u3 o m l g0x0 h.bi cm lm j ut wax1 wax2 b6 ie c0 t wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,m⟩|⟨j,m,b3,d⟩|⟨j,m,b3,d⟩|⟨j,m,b3,d,d3⟩|⟨j,m,b3,d,d3⟩
     ·rcases h.cash67 with n|⟨n,s⟩
      ·exact vd1 Qy 0 j n
      ·obtain ⟨x,b4⟩:=mixCell
       obtain ⟨a8,b2⟩:=jetCell
       exact p18 Qd 30 m cm l ie v1 g0x0 h.bi lm u3 v2 j av u1 y7 b4 b2 o wax0
     ·obtain ⟨n,s⟩:=mixCell
      obtain ⟨x,b4⟩:=jetCell
      exact p18 Qd 31 d l o m lm u3 g0x0 h.bi cm j ut u1 y7 s v2 b4 t wax0
     ·rcases h.vCases with n|⟨n,s,b6,b9,c5,e2⟩
      ·obtain ⟨x,b4⟩:=mixCell
       obtain ⟨a8,b2⟩:=jetCell
       exact p18 Qp 0 d cm v3 lm g0x0 h.bi v5 m n j ut u1 y7 b4 l b2 t wax0
      ·exact vd6 QX 1 u9 b3 v2 v5 n s
     ·obtain ⟨n,s⟩:=mixCell
      obtain ⟨x,b4⟩:=jetCell
      exact p18 Qp 1 d o u3 l lm g0x0 h.bi m cm j ut u1 y7 s ie b4 t wax0
     ·obtain ⟨n,s⟩:=mixCell
      obtain ⟨x,b4⟩:=jetCell
      exact p18 Qp 2 d o cm m u3 g0x0 h.bi l lm j ut u1 y7 s ie b4 t wax0
    ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,b3,d⟩|⟨j,m,b3,d⟩|⟨j,m,b3,d,d3⟩|⟨j,m,b3,d,d3⟩
     ·rcases h.cash67 with n|⟨n,s⟩
      ·exact vd1 Qy 0 j n
      ·obtain ⟨x,b4⟩:=mixCell
       obtain ⟨a8,b2⟩:=jetCell
       exact p18 Qp 3 m cm j ie l g0x0 h.bi v1 u3 v2 lm av u1 wax1 b4 b2 o ge8
     ·obtain ⟨n,s⟩:=mixCell
      obtain ⟨x,b4⟩:=jetCell
      exact p18 Qp 4 d l v2 m lm u3 g0x0 h.bi cm o j ut u1 wax1 s b4 t ge8
     ·rcases h.vCases with n|⟨n,s,b6,b9,c5,e2⟩
      ·obtain ⟨x,b4⟩:=mixCell
       obtain ⟨a8,b2⟩:=jetCell
       exact p18 Qp 5 d v5 cm v3 g0x0 h.bi lm m n j ut u1 wax1 b4 l b2 t ge8
      ·exact vd6 QX 2 v2 b3 u9 v5 n s
     ·obtain ⟨n,s⟩:=mixCell
      obtain ⟨x,b4⟩:=jetCell
      exact p18 Qp 6 d lm u3 l m g0x0 h.bi o cm j ut u1 wax1 s ie b4 t ge8
     ·obtain ⟨n,s⟩:=mixCell
      obtain ⟨x,b4⟩:=jetCell
      exact p18 Qp 7 d o cm m u3 g0x0 h.bi l lm j ut u1 wax1 s ie b4 t ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,m⟩|j;exact p18 Qp 8 av l la g0x1 u9 j h.b0 u3 h.so u8 v1 o u1 y y2 y3 t g0x0;exact p18 Qp 9 h.so u9 av g0x1 l u3 h.b0 u8 g0x0 o v1 un m y y2 y3 t j;rcases h.mains60 high with ⟨n,s⟩|⟨n,s,b6,b9⟩|⟨n,s,b6,b9⟩|⟨n,s,b6,b9,c5⟩|⟨n,s,b6,b9,c5⟩;exact p18 Qp 10 s g0x1 o n u3 lm v2 h.bi ie g0x0 v1 av u1 y y2 y3 l j;exact p18 Qp 11 b9 u3 o g0x1 lm l s h.bi g0x0 n ut u1 y y2 v2 y3 t j;exact p18 Qp 12 b9 g0x1 g0x0 high.w5 v2 ut h.bi ie v5 uv n u1 y y2 l y3 t j;exact p18 Qp 13 b9 lm o l s g0x0 h.bi g0x1 ie u3 n ut u1 y y2 y3 t j;exact p18 Qp 14 b9 g0x1 u3 s ie l g0x0 h.bi o lm n ut u1 y y2 y3 t j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,m,b3⟩|j;exact p18 Qp 15 av g0x1 la j u9 l h.b0 u3 h.so u8 v1 o u1 y y2 y3 t g0x0;exact p18 Qp 16 u8 g0x1 u9 av u3 l v2 h.bi o v3 v1 h.so m y y2 y3 t g0x0;exact p18 Qp 17 j g0x0 v5 lm ie l h.pay.floor h.bi o cm v2 av v1 u1 y y2 y3 t
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qp 18 av l u3 v2 g0x1 lm h.bi u9 h.so u8 v1 un u1 y y2 y3 t g0x0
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
private theorem CJet73x55geFarG64Psi73skipzx462a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT)∧(k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w)∨a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G64Psi73skipzx462a0n0sb:JRulesB72 .z .skip 64 ⟨1584605498838288367612167746215610590920373478784,1584605498838288367612167746215610590920373478784,-2964999298453587585503507647117468318880555257280,514386943744454491779521704082151227451421272472,1196971308763176272400181206898664062251351389288,-1711358252507630764179702910980815289702772661760,56669737182780548923623529237988966926431206232,0,380597997133706445309055193011862453649094537458,2964999298453587585503507647117468318880555257280,36351235234729497572782889399078978399851077824,-454390440434118719659786117488487229998138472800,-1125618471351694800710239315942229137495667299713,0,146650118706535875769957926944957919353427679577,45107121436517333392023993868965138761023812288,12266266089214171768268863629509578343558865043⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hX
  have d:=h.q.he.1
  have u1:=h.q.hr
  have u3:=h.q.hv.2
  have u5:=h.q.hi
  have u6:=h.limit
  have v0:=h.q.hv.1
  have v4:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,c6,d1⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p15 QB 0 j ue u5 erz n h.pay.pole.1 ezr v4 a5 l c6 d1 t;exact p15 QB 1 j re erz ezr n u5 v4 v1 un l c6 d1 a5
  ·rcases h.noGPay with a5|⟨a5,a4⟩|a5
   ·exact p16 Q5 0 v0 ez az hz.hw n a5 u3 v4 um v1 s x l t j
   ·exact p16 Q5 1 a4 hz.hw v0 az u1 n erz u3 v1 ezr s x l h.pay.floor j
   ·rcases h.fix with m|⟨m,a9,b6⟩
    ·rcases h.zeros60 with ⟨a1,b4⟩|⟨a1,b4⟩|⟨a1,b4,c0,b7⟩|⟨a1,b4,c0,b7⟩|⟨a1,b4,c0,b7⟩|⟨a1,b4,c0,b7⟩|⟨a1,b4,c0,b7⟩
     ·exact vd1 QC 0 a1 m
     ·exact p16 Q5 2 a5 u6 ez ezr m n b4 un d s x l u5 t j
     ·rcases h.zero67plus with y|y|y|y|⟨y,b2⟩|y|y|y;exact vd1 QC 0 y m;exact vd3 QY 0 y b4;exact p16 Q5 3 b7 ezr d erz n hz.hw m un s x l y t j;exact p16 Q5 4 y erz u3 n ezr u1 d m ut s x l u6 t j;exact p16 Q5 5 y erz v0 n m u6 b2 ezr un s x l d t j;exact p16 Q5 6 y ut v0 ezr c0 n erz d m s x l u3 t j;exact p16 Q5 7 y u3 un n d erz v0 ezr m s x l u6 t j;exact p16 Q5 8 y u3 u6 erz v0 n d un m s x l ezr t j
     ·rcases h.zero66 with y|y|y|y
      ·exact vd1 QC 0 y m
      ·exact vd3 QY 1 b4 y
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·rcases h.alignedZero73 a1 b4 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p16 Q5 9 u1 d erz n ezr o m v0 s x l b1 t j;exact p16 Q5 10 b1 ezr u6 d n erz u1 m ut s x l u3 t j;rcases alignedPay with b1|⟨b1,c7⟩;exact p16 Q5 11 c4 d u1 n ezr erz m un s x l b1 t j;exact p16 Q5 12 u6 c7 u1 u3 n ezr erz m ut s x l d t j;exact p16 Q5 13 b7 o d n ezr u1 erz m un s x l t j;rcases alignedPay with b1|b1;exact p16 Q5 14 o u1 d erz n ezr b7 m un s x l b1 t j;exact p16 Q5 15 b1 erz u3 n ezr u6 d m ut s x l u1 t j;rcases alignedPay with b1|b1;exact p16 Q5 16 o u1 b7 d n ezr erz m un s x l b1 t j;exact p16 Q5 17 b1 d u6 erz n ezr u3 m ut s x l u1 t j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
        exact p16 Q5 18 b7 vr ez erz n u5 ut uv m s x l c1 t j
      ·rcases h.zero67 with a6|a6|a6|⟨a6,c1⟩|a6|a6|a6;exact vd1 QC 0 a6 m;exact vd3 QY 1 b4 a6;exact p16 Q5 19 b7 erz u5 ezr n y a6 m v0 s x l d t j;exact p16 Q5 20 b7 c1 y un u5 n d ezr m s x l erz t j;exact p16 Q5 21 b7 a6 y u5 n un v0 ezr m s x l erz t j;exact p16 Q5 22 a6 y d ezr u5 n b7 m un s x l erz t j;exact p16 Q5 23 a6 y u5 d c0 n un ezr m s x l erz t j
     ·exact p16 Q5 24 b7 m ut c0 n erz ezr v0 s x l u3 t j
     ·rcases h.vCases with y|⟨y,b2,b8,b5,d4,e4⟩
      ·rcases h.neg hz with a6|⟨a6,c1⟩;rcases h.alignedZero73 a1 b4 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p16 Q5 25 ezr ut d n o u1 m erz s x l b1 t j;exact p16 Q5 26 u6 b1 ezr u1 n d u3 m ut s x l erz t j;rcases alignedPay with b1|⟨b1,c7⟩;exact p16 Q5 27 c4 u1 d n ezr erz m un s x l b1 t j;exact p16 Q5 28 c7 u1 u6 d n ezr erz m v0 s x l u3 t j;exact p16 Q5 29 b7 o re y n erz u1 m ut s x l u3 t j;rcases alignedPay with b1|b1;exact p16 Q5 30 o u1 d erz n ezr b7 m un s x l b1 t j;exact p16 Q5 31 b1 y re u1 n erz u6 m ut s x l u3 t j;rcases alignedPay with b1|b1;exact p16 Qe 0 o u1 d erz n ezr b7 m un s x l b1 t j;exact p16 Qe 1 b1 ezr d u1 n erz u6 m ut s x l u3 t j;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QC 1 m o;exact vd3 QY 0 o b4;exact p16 Qe 2 u6 m u5 re ut n y o u1 a6 s x l t j;exact p16 Qe 3 re c4 d u6 n a6 u5 y m ut s x l t j;exact p16 Qe 4 re o d a6 n av u5 y m un s x l t j;exact p16 Qe 5 o d u5 a6 n u6 re y m ut s x l t j;exact p16 Qe 6 o d u5 a6 n u6 re y m ut s x l t j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact p16 Qe 7 b7 a5 ez d n u5 vr uv m s x l b2 t j
     ·rcases h.vCases with y|⟨y,b2,b8,b5,d4,e4⟩
      ·rcases h.alignedZero73 a1 b4 with ⟨a6,alignedPay⟩|⟨⟨a6,c1⟩,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩;rcases alignedPay with o|o;exact p16 Qe 8 erz ut u1 n a6 ezr m d s x l o t j;exact p16 Q5 26 u6 o ezr u1 n d u3 m ut s x l erz t j;rcases alignedPay with o|⟨o,c4⟩;exact p16 Q5 27 c1 u1 d n ezr erz m un s x l o t j;exact p16 Q5 28 c4 u1 u6 d n ezr erz m v0 s x l u3 t j;exact p16 Qe 9 b7 a6 d ezr n erz u1 m ut s x l u3 t j;rcases alignedPay with o|o;exact p16 Qe 10 a6 erz d u1 n ezr b7 m un s x l o t j;exact p16 Qe 11 o u1 re y n erz u6 m ut s x l u3 t j;rcases alignedPay with o|o;exact p16 Qe 12 a6 erz d u1 n ezr b7 m un s x l o t j;exact p16 Qe 13 o u1 u3 ezr n erz u6 m ut s x l d t j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact p16 Qe 14 b7 a5 ez d n u5 vr uv m s x l b2 t j
    ·exact p16 Qe 15 b6 hz.hw ez az u1 n erz u3 v1 s x l ezr a5 j
  ·exact p15 QB 2 rb hz.hw ez ut n uv u3 erz v1 s x l ezr j
  ·exact p15 QB 3 rb hz.hw ez ut n uv u3 erz v1 s x l ezr j
  ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
   try simp only[JSpec72,zSpec72] at jetCostZ
   rcases jetCostZ with ⟨a5,a4,b3⟩|⟨a5,a4,b3⟩|⟨a5,a4⟩
   ·exact p15 QB 4 ez kwz n u5 uk v4 uv v1 s a4 l kz t j
   ·rcases h.vCases with m|⟨m,a9,b6,b9,c5,e2⟩
    ·rcases h.fix with a1|⟨a1,b4,c0⟩;rcases splitGap53 h.q.hp (by decide) (7) with y|y;exact vd6 Q06 0 kwz y v0 ez j;exact p15 QB 5 a1 y m n h.b0 h.so u5 v4 ut s x l h.q.he.2 t a5;rcases h.uCases with y|⟨y,b2,b8,b5,d4⟩;rcases splitGap53 h.q.hp (by decide) (7) with a6|a6;exact vd6 Q06 1 kwz v0 a6 ez j;exact p15 QB 6 y a6 m n h.b0 h.so u5 v4 v1 s x l h.q.he.2 t a5;rcases h.cash67 with a6|⟨a6,c1⟩;exact vd1 QC 0 a1 a6;exact p16 Qe 16 uk kwz c0 n v1 m av t h.q.he.2 s x l y c1 j
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m
     rcases h.neg hz with a1|⟨a1,b4⟩;exact p15 QB 7 ez c5 u5 n h.b0 h.so v4 uv a1 s x l m t j;exact p15 QB 8 ez u5 n kz b4 v4 m c5 uv s x l t j
   ·exact p15 QB 9 ez kwz n u5 uk v4 uv v1 s x l kz t a5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.q.he.1
  have u0:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,c6⟩|⟨j,l,c6⟩|⟨j,l⟩;rcases hf with s|s;rcases CJet73x55geFarG64Psi73skipzx462a0n0sb more with o|o|o;exact p16 Qe 17 o ie t h.q.hc h.b0 d s u0 uv n x y l h.so m hg;exact p17 Qi 0 o h.so s t av h.q.hc h.b0 ie u0 uv n x y l d m hg;exact p16 Qe 18 o ie t h.q.hc h.b0 d s u0 uv n x y l h.so m hg;exact p17 Qi 1 j s ie h.so t h.q.hc h.b0 d av u0 n un x y l m hg;rcases h.far1 hg more j with s|s;exact p16 Qe 19 h.so j t her gr h.b0 ie u0 uv n x s l d m cm;exact p16 Qe 20 j t gr ie h.b0 d cm u0 uv n x y l h.so m s;exact p16 Qe 21 u0 h.so ie her gr h.b0 d t uv n x y c6 h.q.hc m j;exact p17 Qi 2 hw h.pay.floor ie av her gr n cm uv t x y c6 h.q.he.2 m j;exact p17 Qi 3 hw h.pay.floor ie av her gr uv cm t n x y l h.q.he.2 m j
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.hi
  have u0:=h.q.he.1
  have u5:=h.q.hr
  have u6:=h.q.hc
  have u7:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u5;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have o : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   have jlz : L<0∨(2*64≤L∧L<4*64)∨6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·exact p18 Qz 0 hk u0 h.so u7 j u6 h.b0 ie x s av o xmu u5 wax1 lmu n hg
    ·rcases nearDiv53 nuq with l|⟨l,a9⟩
     ·have m:=j
      exact p17 Qi 4 hk x j u6 h.b0 u0 ie s uv o wax0 hX wax1 lmu h.so n hg
     ·have m:=j
      exact vd2 QR 0 a9 wax0 hg
   ·rcases nu with j|j
    ·exact p18 Qz 1 hk u0 h.so u7 j u6 h.b0 ie x s av o wax3 lmu hg xmu n u5
    ·rcases nearDiv53 nuq with l|⟨l,a9⟩
     ·have m:=j
      exact p17 Qi 5 hk x j u6 h.b0 u0 ie s uv o wax3 wax0 hg xmu h.so n wax1
     ·have m:=j
      exact vd2 QR 1 a9 wax0 hg
   ·rcases nu with j|j
    ·exact p18 Qz 2 hk u0 h.so u7 u5 u6 h.b0 ie x s av o hg j xmu lmu n wax3
    ·rcases nearDiv53 nuq with l|⟨l,a9⟩
     ·have m:=j
      rcases h.fix with d|⟨d,b2,b8⟩;exact p17 Qi 6 hk x wax0 u6 h.b0 ut ie s uv d hg j xmu lmu h.so n wax3;rcases step53 k (10) with a6|a6;exact p17 Qi 7 hk h.so a6 wax2 lmu h.b0 uv ie s h.q.hv.1 l cm j xmu o n wax3;rcases h.cash67 with a7|⟨a7,c4⟩;exact vd1 QC 0 d a7;exact p18 Qz 3 o hk b2 c4 ie wax0 u6 av x um cm j xmu lmu a6 n wax3
     ·have m:=j
      exact vd2 QR 2 a9 wax0 hg
   ·rcases nu with j|j
    ·exact p18 Qz 4 hk u0 h.so u7 j u6 h.b0 ie x s av o u5 hg xmu lmu n wax2
    ·have l:=j
     rcases jlz with m|⟨m,b4⟩|m
     ·exact vd1 QC 2 m wax0
     ·exact vd1 QC 3 b4 wax0
     ·rcases splitGap53 h.modT (by decide) (0) with d|d
      ·rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩
       ·exact p16 Qe 22 h.q.hK hk u0 a6 g0x0 u5 x s d wax1 cm m ur n wax2
       ·have vr:=hv a6
        exact p16 Qe 23 h.so hk uv g0x0 h.b0 x ie s a6 d wax1 cm m rv n wax2
      ·exact p16 Qe 24 h.q.hK hk u0 d x g0x0 ie s o ur wax1 cm m rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j
   ·rcases nu with l|l;exact p19 Q07 0 hk u0 h.so u7 j x h.b0 ie cm s av o y hX xmu3 lmu3 l n g0x0;exact p19 Q07 1 cm hk l u7 j h.so h.b0 u0 ie u5 o y x s xmu3 av lmu3 n g0x0
   ·rcases nu with l|l
    ·exact p19 Q07 2 cm hk x j u7 l h.so h.b0 u0 ie xmu3 o s lmu y av xmu n g0x0
    ·rcases nearDiv53 nuq3 with m|⟨m,b4⟩
     ·exact p18 Qz 5 hk x j ie h.b0 u0 cm s uv o y m xmu3 lmu3 h.so l n g0x0
     ·rcases h.bucket hg with d|⟨d,b2⟩|⟨d,b2⟩|⟨d,b2⟩
      ·exact vd1 QC 4 d g0x0
      ·exact p18 Qz 6 h.so m x xmu3 hk h.b0 u0 ie s ur o b4 b2 rv y l n g0x0
      ·rcases splitGap53 h.modT (by decide) (0) with a6|a6
       ·rcases h.vCases with a7|⟨a7,c4,d5,d7,d9,e3⟩
        ·exact p18 Qz 7 h.q.hK m u0 a7 b2 xmu3 u5 uk s a6 b4 hk ur y l n d
        ·have vr:=hv a7
         exact p18 Qz 8 h.so m b2 xmu3 h.b0 x ie s uv a6 b4 hk rv y a7 l n d
       ·exact p18 Qz 9 h.q.hK m a6 x b2 xmu3 u0 ie s o ur b4 hk rv y l d
      ·exact p18 Qz 10 h.so m x b2 xmu3 h.b0 u0 ie s ur o b4 hk rv y l n cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have s:=h.pay.pos
  have x:=h.q.hL
  have u0:=h.q.hX
  have u2:=h.q.hi
  have u3:=h.q.hv.1
  have u4:=h.q.he.1
  have u5:=h.q.ha
  have u6:=h.q.hc
  have v4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have o : 0 ≤ max (T-2) 0:=le_max_right _ _
  have d : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz : L<0∨(2*64≤L∧L<4*64)∨6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact vd8 QZ 0 hw l h.b0 v4 u3 h.so u5 wax0 hg
   ·exact vd8 QZ 1 u3 u5 v4 wax0 h.b0 hw h.so l hg
   ·exact p17 Qi 8 hw u3 d av ie h.so u6 h.b0 u5 hg l s wax1 u0 wax2 o wax0
   ·rcases splitGap53 h.modT (by decide) (0) with m|m;rcases step53 r (57) with t|t;exact p17 Qi 9 ie l u3 u5 h.so u6 h.b0 t hg s av m x u0 wax1 o wax0;rcases h.uCases with j|⟨j,b4,c0,b7,d6⟩;rcases h.vCases with n|⟨n,b2,b8,b5,d4,e4⟩;rcases step53 k (35) with a6|a6;exact p16 Qe 25 s u3 h.so j a6 t g0x0 h.b0 ie cm m x u0 wax1 o wax0;exact p17 Qi 10 cm t u2 m s g0x0 a6 n u5 l j x u0 wax1 o ie;exact p17 Qi 11 n h.so hg j u2 s u6 h.b0 b2 wax0 l m x u0 wax1 o ie;rcases step53 r (59) with n|n;exact p17 Qi 12 s h.so n um ie u6 h.b0 wax0 c0 hg l m x u0 wax1 u3 o;exact p16 Qe 26 u4 n m cm uv g0x0 h.b0 wax0 h.so u2 b4 x u0 wax1 s o;rcases step53 r (57) with t|t;exact p17 Qi 13 m l d u5 h.so u6 h.b0 av hg s u3 ie x u0 wax1 t wax0;rcases h.vCases with j|⟨j,b4,c0,b7,d6,g3⟩;rcases h.uCases with n|⟨n,b2,b8,b5,d4⟩;rcases step53 k (35) with a6|a6;exact p16 Qe 27 m d h.so n a6 t g0x0 h.b0 ie cm s x u0 wax1 u3 wax0;exact p17 Qi 14 cm t u2 n s m g0x0 a6 j u5 l d x u0 wax1 ie;exact p17 Qi 15 u2 h.so um j wax0 u6 h.b0 m b8 hg l s x u0 wax1 d u4;exact vd2 QR 3 m un d6
   ·exact p17 Qi 16 ie l h.b0 h.so u4 u2 u6 av s hg d un wax1 wax2 wax3 o wax0
   ·rcases splitGap53 h.modT (by decide) (0) with m|m;rcases splitGap53 h.q.hp (by decide) (22) with t|t;rcases step53 r (44) with j|j;exact vd8 QZ 2 v4 u3 h.so j u5 l h.b0 hg wax0;rcases h.vCases with n|⟨n,b2,b8,b5,d4,e4⟩;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;exact p17 Qi 17 j l s a6 la u6 h.b0 n t hg av m x wax1 wax2 o wax0;exact vd9 Q0b 0 h.q.he.2 l h.so c8 u3 h.b0 hg t v4 wax0;exact vd6 Q06 2 h.q.he.2 l b2 b5 hg t wax0;rcases h.uCases with j|⟨j,b4,c0,b7,d6⟩;exact p16 Qe 28 t ie g0x0 cm h.b0 s u4 u2 h.so m x wax1 wax2 j o wax0;rcases step53 r (46) with n|n;exact vd9 Q0b 1 h.b0 l h.so c0 ie n t u3 hg wax0;rcases splitGap53 h.q.hp (by decide) (23) with a6|a6;exact p16 Qe 29 s b4 h.so n g0x0 uv cm u2 h.b0 m x wax1 wax2 a6 o wax0;exact p16 Qe 30 a6 b4 uv cm g0x0 u2 u4 h.so h.b0 m x wax1 wax2 s o wax0;rcases splitGap53 h.q.hp (by decide) (22) with t|t;rcases step53 r (44) with j|j;exact vd8 QZ 3 v4 u3 h.so u5 l hg h.b0 j wax0;rcases h.vCases with n|⟨n,b2,b8,b5,d4,e4⟩;exact p17 Qi 18 j l s u5 la u6 h.b0 n t m av d x wax1 wax2 hg wax0;exact vd2 QR 4 m d4 un;rcases h.uCases with j|⟨j,b4,c0,b7,d6⟩;exact p16 Qe 31 t wax0 m g0x0 d h.b0 s u4 u2 ie x wax1 wax2 j cm h.so;exact p17 Qi 19 h.b0 l h.so c0 u2 u6 u4 s m j d x wax1 wax2 hg uv wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact p17 Qi 20 h.pay.floor u2 lm ie l g0x0 u4 cm high.w2 av d x u0 y7 o wax0
    ·exact p17 Qi 21 ge8 h.pay.floor ie lm u2 l g0x0 u4 cm high.w2 av d x u0 wax1 o
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact p17 Qi 22 av l u4 g0x1 u2 lm h.b0 ie h.so s d un x u0 y o g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact p17 Qi 23 av g0x1 u4 u2 lm l h.b0 ie h.so s d un x u0 y o g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact p17 Qi 24 av l u4 u2 g0x1 lm h.b0 ie h.so s d un x u0 y o g0x0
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
theorem G512Psi73psiex403a0n0R:JRulesB72 .e .psi 512 ⟨394833052804360029651689097216,394833052804360029651689097216,-538941160509266080580027356160,84929358016727169092071938040,308131106409259861213709330440,-393060464425987030305781268480,-62723926444924880528081978376,0,14536358492573077281099002985,22188507416060522189134748672,9589078430690866410082779136,-117460410634816291278431859200,-171968182360293047748544261736,0,17007474770887695500600974352,0,1404066517028283625144921696⟩ 11468782060146369256585729506 5622248065652374395080423007:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have y:=h.q.hL
  have u0:=h.q.hv.1
  have u1:=h.q.hr
  have u2:=h.q.hv.2
  have u6:=h.q.he.1
  have u8:=h.q.hi
  have u9:=h.limit
  have v3:=hz.hw
  have v7:=h.pay.pos
  have y7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c6,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t,b3,c3⟩|⟨a5,t,b3,c3,d3⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n,b6,b9⟩|⟨a0,n,b6,b9,c5⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 0 l ue u8 u0 erz s ezr v7 j m d1 c3 b9 x;exact p16 Qs 1 l re erz ezr s u8 v7 v4 un m d1 c3 b9 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 2 l ue u8 u0 erz s ezr v7 j m d1 c3 c5 x;exact p16 Qs 3 l re erz ezr s u8 v7 v4 un j m d1 c3 c5
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n,b6,b9⟩|⟨a0,n,b6,b9,c5⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 4 l ue u8 u0 erz s ezr v7 j m d1 d3 b9 x;exact p16 Qs 5 l re erz ezr s u8 v7 v4 un j m d1 d3 b9;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qs 6 l ue u8 u0 erz s ezr v7 j m d1 d3 c5 x;exact p16 Qs 7 l re erz ezr s u8 v7 v4 un j m d1 d3 c5
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t⟩|⟨a5,t,b3⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n⟩|⟨a0,n,b6⟩
    ·rcases h.zeros60 with ⟨j,b4⟩|⟨j,b4⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩
     ·exact p17 Q8 0 b4 v3 ez az u1 s erz u2 v4 ezr y m t n y7 l
     ·exact p17 Q8 1 rb u9 ez ezr u2 s b4 j ut y m t u0 n x l
     ·rcases h.zero67plus with a8|a8|a8|a8|⟨a8,b2⟩|a8|a8|a8;exact vd1 Qv 0 a8 j;exact vd3 Qk 0 b4 a8;exact p17 Q8 2 d ezr u0 erz s v3 c0 j un y m t a8 n x l;exact p17 Q8 3 a8 erz u2 s v3 u1 u6 j ut y m t u9 n x l;exact p17 Q8 4 a8 un erz s ezr u9 u2 j u1 y m t u6 n x l;exact p17 Q8 5 a8 u0 ezr c0 s erz u6 j ut y m t u2 n x l;exact p17 Q8 6 a8 j u0 u1 s u6 erz ezr u2 y m t u9 n x l;exact p17 Q8 7 a8 j u9 erz u2 s u6 u0 u1 y m t ezr n x l
     ·rcases h.zero66 with a8|a8|a8|a8;exact vd1 Qv 0 a8 j;exact vd3 Qk 0 b4 a8;rcases h.zero67plus with a6|a6|a6|a6|⟨a6,c1⟩|a6|a6|a6;exact vd1 Qv 0 a6 j;exact vd3 Qk 0 b4 a6;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 Qv 0 o j;exact vd3 Qk 0 b4 o;exact p17 Q8 8 d u1 u6 erz s ezr o j u0 y m t a6 n x l;exact p17 Q8 9 d c4 u6 u1 s ezr erz j u0 y m t a6 n x l;exact p17 Q8 10 d o u6 u1 s ezr erz j u0 y m t a6 n x l;exact p17 Q8 11 o u1 u6 erz s ezr d j u0 y m t a6 n x l;exact p17 Q8 12 o u1 d u6 s ezr erz j u0 y m t a6 n x l;exact p17 Q8 13 a6 u6 u0 u1 s u2 u9 j ut y m t erz n x l;exact p17 Q8 14 u9 c1 erz s ut u2 re u0 j y m t u1 n x l;exact p17 Q8 15 a6 erz d s ut u2 re ezr j y m t u1 n x l;exact p17 Q8 16 a6 erz u6 u2 s ut u9 u0 j y m t u1 n x l;exact p17 Q8 17 a6 erz u9 u6 s ut u2 u0 j y m t u1 n x l;exact p17 Q8 18 d a8 erz ezr s u8 j un h.q.he.2 y m t u0 n x l
     ·exact p17 Q8 19 d u2 u0 c0 s erz ez j ut y m t u1 n x l
     ·rcases h.vCases with a8|⟨a8,b2,b8,b5,d4,e4⟩
      ·rcases h.noGPay with a6|⟨a6,c1⟩|a6;exact vd8 Q00 0 h.so v3 u6 a6 u2 h.b0 az u0 l;exact vd1 Qv 0 a6 j;rcases h.alignedZero73 j b4 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Q8 20 d j u6 ezr s v3 o erz u1 y m t b1 n x l;exact p17 Q8 21 u9 b1 ez u0 s u6 u1 j ut y m t erz n x l;rcases alignedPay with b1|⟨b1,c7⟩;exact p17 Q8 22 c4 erz o u6 s u1 ezr j u0 y m t b1 n x l;exact p17 Q8 23 c7 erz u1 u6 s u9 ezr j u0 y m t u2 n x l;exact p17 Q8 24 d o u6 u2 s erz u1 v3 j ut y m t n x l;rcases alignedPay with b1|b1;exact p17 Q8 25 o u1 u6 erz s ezr d j u0 y m t b1 n x l;exact p17 Q8 26 b1 u1 u0 u2 s erz u9 v3 j ut y m t n x l;rcases alignedPay with b1|b1;exact p17 Q8 27 o u1 d u6 s ezr erz j u0 y m t b1 n x l;exact p17 Q8 28 b1 u1 u9 u0 s erz u2 v3 j ut y m t n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       rcases h.noGPay with a6|⟨a6,c1⟩|a6;exact vd7 Q0c 0 vw vr u2 c0 a8 u6 a6 l;exact vd1 Qv 0 a6 j;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 Qv 0 o j;exact vd3 Qk 1 o b4;exact p17 Q8 29 d u8 ez ezr s vr o un j y m t b2 n x l;exact p17 Q8 30 d c4 ve ez s vr u8 uv j y m t b2 n x l;exact p17 Q8 31 d o ez vr s u8 av uv j y m t b2 n x l;exact p17 Qf 0 o vr ez av s u8 d uv j y m t b2 n x l;exact p17 Qf 1 o d ez s u8 av b2 uv j y m t vr n x l
     ·rcases h.vCases with a8|⟨a8,b2,b8,b5,d4,e4⟩
      ·rcases h.noGPay with a6|⟨a6,c1⟩|a6;exact vd8 Q00 0 h.so v3 u6 a6 u2 h.b0 az u0 l;exact vd1 Qv 0 a6 j;rcases h.alignedZero73 j b4 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p17 Qf 2 d j u6 ezr s o erz u1 v3 y m t b1 n x l;exact p17 Q8 21 u9 b1 ez u0 s u6 u1 j ut y m t erz n x l;rcases alignedPay with b1|⟨b1,c7⟩;exact p17 Qf 3 d c4 u6 u1 s ezr erz j u0 y m t b1 n x l;exact p17 Qf 4 c7 u6 u1 u9 s ezr erz j u0 y m t u2 n x l;exact p17 Qf 5 d o v3 u1 s erz u2 j ut y m t u6 n x l;rcases alignedPay with b1|b1;exact p17 Qf 6 o erz u6 u1 s ezr d j u0 y m t b1 n x l;exact p17 Qf 7 b1 u2 v3 u1 s erz u9 j ut y m t u0 n x l;rcases alignedPay with b1|b1;exact p17 Qf 8 o u6 d u1 s ezr erz j u0 y m t b1 n x l;exact p17 Qf 9 b1 v3 u9 u1 s erz u2 j ut y m t u0 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
       rcases h.noGPay with a6|⟨a6,c1⟩|a6;exact vd7 Q0c 0 vw vr u2 c0 a8 u6 a6 l;exact vd1 Qv 0 a6 j;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 Qv 0 o j;exact vd3 Qk 1 o b4;exact p17 Qf 10 d u8 ve ezr s j o vr un y m t b2 n x l;exact p17 Qf 11 d c4 ez vr s u8 ve uv j y m t b2 n x l;exact p17 Qf 12 d o ez vr s u8 av uv j y m t b2 n x l;exact p17 Qf 13 o av ez vr s u8 d uv j y m t b2 n x l;exact p17 Qf 14 o ez d vr s u8 av uv j y m t b2 n x l
    ·rcases h.zeros60 with ⟨j,b4⟩|⟨j,b4⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩;exact p17 Qf 15 v3 ez az u1 s erz u2 v4 ezr b4 y m t b6 y7 l;exact p17 Qf 16 u9 ez ezr u2 s b4 j ut rb y m t u0 b6 x l;exact p17 Qf 17 erz u0 u2 s v3 u1 j ut d y m t u9 b6 x l;exact p17 Qf 18 ezr u0 erz s ez h.q.he.2 j un d y m t u9 b6 x l;exact p17 Qf 19 u2 u0 c0 s erz ez j ut d y m t u1 b6 x l;exact p17 Qf 20 rb ez ezr u2 s u9 j ut d y m t u8 b6 x l;exact p17 Qf 21 rb ez ezr u2 s u9 j un d y m t u8 b6 x l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n⟩|⟨a0,n,b6⟩;exact p16 Qs 8 v3 ezr s u0 u2 um v4 rb y m b3 ez n x l;exact p16 Qs 9 v3 ezr s u0 u2 um v4 rb y m b3 ez b6 x l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n⟩
    ·rcases h.zeros60 with ⟨j,b4⟩|⟨j,b4⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩|⟨j,b4,c0,d⟩;exact p17 Qf 22 b4 v3 ez az u1 s erz u2 v4 ezr y m t n y7 l;exact p17 Qf 23 rb u9 ez ezr u2 s b4 j ut y m t u0 n x l;exact p17 Qf 24 d erz u0 u2 s v3 u1 j ut y m t u9 n x l;exact p17 Qf 25 d ezr u0 erz s ez h.q.he.2 j un y m t u9 n x l;exact p17 Qf 26 d u2 u0 c0 s erz ez j ut y m t u1 n x l;exact p17 Qf 27 d rb ez ezr u2 s u9 j ut y m t u8 n x l;exact p17 Qf 28 d rb ez ezr u2 s u9 j un y m t u8 n x l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n⟩
    ·exact p16 Qs 10 rb v3 ezr s u0 u2 um v4 y m t ez n x l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a5,t,b3⟩|⟨a5,t,b3⟩|⟨a5,t⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n,b6⟩|⟨a0,n,b6⟩|⟨a0,n⟩;exact p16 Qs 11 ez kwz s u8 uk v7 uv v4 y m b3 kz b6 x l;exact p16 Qs 12 ez kwz s u8 uk v7 uv v4 y m b3 kz b6 x l;exact vd3 Qk 2 a5 a0
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n,b6⟩|⟨a0,n,b6⟩|⟨a0,n⟩;exact p16 Qs 13 ez kwz s u8 uk v7 uv v4 y m b3 kz b6 x l;exact p16 Qs 14 ez kwz s u8 uk v7 uv v4 y m b3 kz b6 x l;exact vd3 Qk 2 a5 a0
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a0,n,b6⟩|⟨a0,n,b6⟩|⟨a0,n⟩;exact vd3 Qk 2 a0 a5;exact vd3 Qk 2 a0 a5;exact p16 Qs 15 ez kwz s u8 uk v7 uv v4 y m t kz n x a5
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.he.2
  have u0:=h.q.hL
  have u1:=h.pay.pos
  have u3:=h.q.hc
  have u4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c6⟩|⟨m,s,c6⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Qf 29 o t d h.q.hK u3 h.q.hv.2 u1 y u0 s l uv jetCost x hg;exact p18 Qg 0 m t d h.so h.q.ha u3 h.b0 o un u1 av y u0 s l jetCost x hg;rcases hf with t|t;exact p17 Qf 30 h.so j d o h.q.hv.2 u3 h.b0 t u1 uv y u0 s n jetCost x hg;exact p18 Qg 1 h.so m d h.q.hv.1 o u3 h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qk 3 m j;exact vd3 Qk 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 5 m j;rcases hf with t|t;exact p17 Qf 31 h.so m h.q.hv.2 o u3 h.b0 d t u1 uv y u0 s n jetCost x hg;exact p18 Qg 2 h.so m d h.q.hv.1 o u3 h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qk 6 m j;exact vd3 Qk 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 8 j m;exact vd3 Qk 9 l m;exact p17 QD 0 u1 h.so ie d her gr h.b0 cm o uv y l c6 n jetCost x m;exact p18 Qg 3 hw u4 ie d her gr av cm o uv y u0 c6 l jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 10 j m;exact vd3 Qk 11 l m;exact vd3 Qk 12 j m;exact p18 Qg 4 hw u4 ie av d her gr y cm uv o u0 c6 l jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 13 j m;exact vd3 Qk 14 l m;exact vd3 Qk 15 j m;exact p18 Qg 5 hw u4 ie av d her gr uv cm o y u0 s l jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.pay.pos
  have x:=h.q.hi
  have v1:=h.q.hv.2
  have y1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a5,a4⟩:=mixCell
    obtain ⟨o,a9⟩:=jetCell
    rcases nu with j|j;exact p19 Q01 0 hk x h.so h.q.ha j y1 h.b0 l un m av s o wax1 a4 a9 lmu n hg;exact p18 Qg 6 h.so hk v1 x j y1 h.b0 l m uv s o wax1 a4 a9 lmu n hg
   ·obtain ⟨a5,a4,b3,c3⟩:=mixCell
    obtain ⟨o,a9,b6,b9⟩:=jetCell
    rcases nu with j|j;exact p19 Q01 1 hk x h.so h.q.ha j y1 h.b0 l un m av s wax3 o hg c3 b9 n wax1;exact p18 Qg 7 h.so hk v1 x j y1 h.b0 l m uv s wax3 o hg c3 b9 n wax1
   ·obtain ⟨a5,a4,b3,c3⟩:=mixCell
    obtain ⟨o,a9,b6,b9⟩:=jetCell
    rcases nu with j|j;exact p19 Q01 2 hk x h.so h.q.ha o y1 h.b0 l un m av s hg j c3 b9 lmu n wax3;exact p18 Qg 8 h.so hk v1 x o y1 h.b0 l m uv s hg j c3 b9 lmu n wax3
   ·obtain ⟨a5,a4,b3⟩:=mixCell
    obtain ⟨o,a9,b6⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Q01 3 hk x h.so rv j g0x0 h.b0 l ue m av s b6 cm b3 re lmu n wax2
    ·have a8:=j
     have a6:=j
     rcases h.vCases with a7|⟨a7,c4,d5,d7,d9,e3⟩
     ·rcases nearDiv53 nuq with d|⟨d,c7⟩
      ·exact p18 Qg 9 h.so hk v1 a7 j g0x0 h.b0 l m s b6 cm b3 wax0 d um n wax2
      ·have c2:=d
       have c9:=c7
       have e1:=d
       have e8:=c7
       rcases splitGap53 h.modT (by decide) (0) with d0|d0;rcases h.fix with d8|⟨d8,g6,g9⟩;rcases step53 k (0) with e6|e6;exact p17 QD 1 hk re a7 e6 h.b0 g0x0 h.q.hs h.so m ut b6 cm b3 wax0 d8 n wax2;exact p17 QD 2 hk a7 ue g0x0 x m l b6 cm b3 wax0 e6 d8 n wax2;rcases h.cash67 with e6|⟨e6,g8⟩;exact vd1 Qv 1 e6 d8;rcases splitGap53 h.q.hp (by decide) (0) with g4|g4;exact p18 Qg 10 hk g4 l g0x0 uv g8 d0 av b6 cm b3 wax0 d8 uk ur n wax2;exact p17 QD 3 h.so a7 um d0 g0x0 h.b0 hk m l b6 cm b3 wax0 x g4 n wax2;rcases step53 k (0) with d8|d8;exact p17 QD 4 re x a7 hk g0x0 h.b0 h.so m s uk b6 cm b3 wax0 d0 d8 wax2;exact p17 QD 5 hk re s a7 g0x0 x m d8 ue b6 cm b3 wax0 d0 l wax2
     ·have vr:=hv a7
      rcases nearDiv53 nuq with d|⟨d,c7⟩
      ·exact p18 Qg 11 h.so hk v1 j g0x0 h.b0 x l m uv d9 b6 cm b3 wax0 d n wax2
      ·have c2:=d
       have c9:=c7
       have e1:=d
       have e8:=c7
       rcases splitGap53 h.q.hp (by decide) (0) with d0|d0;exact vd2 Q0d 0 vr l d0;exact p17 QD 6 d0 ie x g0x0 h.b0 h.so m uv d9 b6 cm b3 wax0 hk l n wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with a5|a5
   ·rcases nu2 with o|o;rcases nu with j|j;exact p21 QF 0 hk x h.so h.q.ha a5 un h.b0 l cm m av s y2 re y lmu3 j y3 o n g0x0;exact p21 QF 1 cm hk j h.q.hv.1 a5 h.so h.b0 un l x s y m re lmu3 y2 av y3 o n g0x0;rcases nu with j|j;exact p21 QF 2 cm hk o rv a5 h.so h.b0 un l x s y2 m lmu3 re y av y3 j n g0x0;exact p21 QF 3 cm hk ue o a5 h.so h.b0 uv l x s y2 m rv y j av y3 lmu3 n g0x0
   ·rcases nu2 with o|o
    ·rcases nu with j|j;exact p21 QF 4 cm hk h.q.hv.1 o h.so h.b0 un l x s re m lmu2 y y2 j av y3 n g0x0;exact p21 QF 5 cm hk h.q.hv.1 o h.so h.b0 un l x s y m re lmu2 y2 av y3 j n g0x0
    ·rcases nu with j|j
     ·exact p21 QF 6 cm hk rv j h.so h.b0 un l x s y2 m lmu re y av y3 o n g0x0
     ·rcases nearDiv53 nuq3 with a8|⟨a8,b2⟩
      ·exact p20 Qt 0 h.so hk v1 x a5 l h.b0 cm m uv s y2 a8 y lmu3 j y3 o n g0x0
      ·rcases h.bucket hg with a6|⟨a6,c1⟩|⟨a6,c1⟩|⟨a6,c1⟩
       ·exact vd1 Qv 2 a6 g0x0
       ·rcases h.vCases with a7|⟨a7,c4,d5,d7,d9,e3⟩
        ·rcases h.uCases with d|⟨d,c7,g0,g2,g1⟩;rcases nearDiv53 nuq2 with c2|⟨c2,c9⟩;exact p20 Qt 1 h.so a8 v1 a7 hk h.b0 l m d s c1 y2 c2 y j y3 o n g0x0;rcases nearDiv53 nuq with e1|⟨e1,e8⟩;exact p20 Qt 2 h.so a8 v1 a7 c9 hk h.b0 l m d s c1 e1 y j y3 y2 n g0x0;rcases splitGap53 h.modT (by decide) (0) with d0|d0;rcases step53 k (0) with d8|d8;exact p20 Qt 3 hk a8 re a7 d8 c9 h.q.hs h.so d m d0 c1 y2 y h.b0 y3 e8 n g0x0;exact p20 Qt 4 hk a8 d a7 c9 d8 x m l d0 c1 y2 y ue y3 e8 n g0x0;rcases step53 k (0) with d8|d8;exact p20 Qt 5 a8 re h.b0 h.q.he.1 c9 d0 hk h.so d8 m s uk c1 y2 y ie y3 e8 g0x0;exact p20 Qt 6 hk a8 re s a7 c9 d0 x m d8 ue c1 y2 y l y3 e8 g0x0;rcases nearDiv53 nuq2 with c2|⟨c2,c9⟩;exact p20 Qt 7 h.so a8 v1 s hk h.b0 uv l m c1 y2 c2 y j d y3 o n g0x0;rcases nearDiv53 nuq with e1|⟨e1,e8⟩;exact p20 Qt 8 h.so a8 v1 s c9 hk h.b0 uv l m c1 e1 y j d y3 y2 n g0x0;rcases h.fix with d0|⟨d0,h0,h1⟩;exact vd1 Qv 0 c7 d0;rcases h.cash67 with d8|⟨d8,g6⟩;exact vd1 Qv 0 c7 d8;rcases splitGap53 h.q.hp (by decide) (0) with e6|e6;exact p21 QF 7 s a8 l g1 hk c9 g0 uv g6 ut ur e6 c1 y2 y d y3 e8 g0x0;exact p20 Qt 9 x a8 e6 l s c9 h.so h.b0 uv m hk c1 y2 y d y3 e8 n g0x0
        ·have vr:=hv a7
         rcases nearDiv53 nuq2 with d|⟨d,c7⟩;exact p20 Qt 10 h.so a8 v1 hk h.b0 x l m uv d9 c1 y2 d y j y3 o n g0x0;rcases nearDiv53 nuq with c2|⟨c2,c9⟩;exact p20 Qt 11 h.so a8 v1 c7 hk h.b0 x l m uv d9 c1 c2 y j y3 y2 n g0x0;rcases splitGap53 h.q.hp (by decide) (0) with e1|e1;exact vd2 Q0d 0 vr l e1;exact p20 Qt 12 a8 e1 ie x c7 hk h.b0 h.so m uv d9 c1 y2 y l y3 c9 n g0x0
       ·exact p20 Qt 13 h.so a8 x c1 h.b0 l m uv s hk y2 rv y j ue y3 o n a6
       ·exact p20 Qt 14 h.so a8 x c1 h.b0 l m uv s hk y2 rv y j ue y3 o n a6
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have d:=h.q.hL
  have u5:=h.q.hv.1
  have u7:=h.q.hv.2
  have u9:=h.pay.pos
  have v3:=high.w2
  have v5:=h.q.hi
  have v6:=h.q.ha
  have v7:=h.q.hc
  have v9:=h.q.hp
  have y4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q00 1 hw j h.b0 u7 u5 h.so v6 wax0 hg
   ·exact vd8 Q00 2 u5 v6 u7 wax0 h.b0 hw h.so j hg
   ·obtain ⟨a5,a4,b3⟩:=mixCell
    obtain ⟨a0,o,b6⟩:=jetCell
    exact p18 Qg 12 h.so v1 av la l v7 h.b0 u7 hg j u9 wax1 wax2 b3 b6 n wax0
   ·obtain ⟨a5,a4⟩:=mixCell
    obtain ⟨a0,o⟩:=jetCell
    rcases h.vCases with m|⟨m,s,c0,x,d6,g3⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;rcases splitGap53 v9 (by decide) (229) with a7|a7;exact vd9 QS 0 a7 j l u5 v6 h.so h.b0 hg u7 wax0;exact p18 Qg 13 u9 la j a7 a6 wax0 v7 h.b0 m l hg av t d wax1 a4 o n;rcases step53 r (462) with a7|a7;exact p18 Qg 14 l j h.so c8 u7 v7 a7 u9 hg h.b0 um t d wax1 a4 o n wax0;exact p17 QD 7 a7 v5 u5 wax0 g0x0 h.b0 uv h.so cm t d wax1 a4 u9 o n l;rcases splitGap53 v9 (by decide) (229) with a6|a6;exact vd9 QS 1 j l v6 h.so h.b0 hg u7 a6 u5 wax0;exact p18 Qg 15 t la j a6 v6 wax0 v7 h.b0 m l hg av u9 d wax1 a4 o v1;rcases splitGap53 v9 (by decide) (230) with t|t;exact vd6 Q08 0 j t s x l hg wax0;exact p18 Qg 16 m j v5 ie wax0 g0x0 t u9 uv d6 d wax1 a4 s o n cm
   ·obtain ⟨a5,a4,b3,c3⟩:=mixCell
    obtain ⟨a0,o,b6,b9⟩:=jetCell
    rcases h.vCases with m|⟨m,s,c0,x,d6,g3⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;exact p18 Qg 17 h.b0 j la a6 u7 v7 l u9 hg av t wax1 wax3 c3 b9 n wax0;rcases step53 r (411) with a7|a7;exact p18 Qg 18 l j uv h.so c8 a7 v7 u9 hg um t wax1 wax3 c3 h.b0 b9 n wax0;exact p17 QD 8 a7 u9 um h.so g0x0 h.b0 m v5 cm t wax1 wax3 c3 l b9 n wax0;exact p18 Qg 19 h.b0 j la v6 u7 v7 t u9 hg m av v1 wax1 wax3 c3 b9 l wax0;exact p18 Qg 20 ut j h.so s v5 v7 u9 h.b0 hg l uv d6 wax1 wax3 c3 b9 n wax0
   ·obtain ⟨a5,a4,b3⟩:=mixCell
    obtain ⟨a0,o,b6⟩:=jetCell
    rcases h.vCases with m|⟨m,s,c0,x,d6,g3⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;rcases h.uCases with a6|⟨a6,c1,c8,d2,e0⟩;rcases splitGap53 v9 (by decide) (178) with a7|a7;exact vd9 QS 2 u7 u5 h.so l v6 j h.b0 hg a7 wax0;exact p18 Qg 21 cm j a7 la a6 m g0x0 v5 h.b0 u9 l t d wax2 b3 b6 n wax0;rcases splitGap53 v9 (by decide) (179) with a7|a7;exact vd9 QS 3 u5 h.so u7 c8 j a7 hg l h.b0 wax0;exact p17 QD 9 u9 a7 l h.b0 g0x0 h.so t v5 um m d wax2 b3 cm b6 n wax0;rcases splitGap53 v9 (by decide) (178) with a6|a6;exact vd9 QS 4 u7 h.so l v6 j h.b0 hg a6 u5 wax0;exact p18 Qg 22 cm j a6 v1 l m g0x0 v5 h.b0 t av u9 d wax2 b3 b6 la wax0;rcases splitGap53 v9 (by decide) (179) with t|t;exact vd6 Q08 1 s j x l hg t wax0;exact p18 Qg 23 ie y4 cm g0x0 t v5 uv av j d6 d wax2 b3 s b6 n wax0
   ·obtain ⟨a5,a4,b3,_⟩:=mixCell
    obtain ⟨a0,o,b6,_⟩:=jetCell
    rcases h.mains60 high with ⟨m,s⟩|⟨m,s,c0,x⟩|⟨m,s,c0,x⟩|⟨m,s,c0,x,d6⟩|⟨m,s,c0,x,d6⟩;exact p18 Qg 24 s av u7 v3 lm g0x0 l cm j v1 un wax1 wax2 b3 b6 y4 wax0;rcases step53 p (1653) with t|t;exact p18 Qg 25 x c0 l u5 j g0x0 cm ie m ut wax1 wax2 b3 t b6 n wax0;rcases h.vCases with a6|⟨a6,c1,c8,d2,e0,e5⟩;rcases step53 i (0) with a7|a7;exact p18 Qg 26 x c0 a7 cm a6 v6 g0x0 lm j m ut wax1 wax2 b3 b6 n wax0;exact p18 Qg 27 lm av a7 a6 j g0x0 cm t l m un wax1 wax2 b3 b6 n wax0;exact p18 Qg 28 x a6 cm j v3 u7 g0x0 l uv m wax1 wax2 b3 c1 b6 n wax0;rcases h.vCases with t|⟨t,b2,b8,b5,d4,e4⟩;exact p18 Qg 29 x cm v6 lm g0x0 l s t m ut wax1 wax2 b3 j b6 n wax0;exact vd6 Q08 2 v5 c0 v3 l t b2;exact p18 Qg 30 x u5 l j lm g0x0 s cm m ut wax1 wax2 b3 ie b6 n wax0;exact p18 Qg 31 x l cm s j g0x0 u5 lm m ut wax1 wax2 b3 ie b6 n wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a5,a4⟩:=mixCell
     obtain ⟨a0,o⟩:=jetCell
     rcases h.mains60 high with ⟨m,s⟩|⟨m,s,c0,x⟩|⟨m,s,c0,x⟩|⟨m,s,c0,x,d6⟩|⟨m,s,c0,x,d6⟩;exact p18 Qn 0 s av u7 v3 l g0x0 lm cm j v1 un d y7 a4 o y4 wax0;exact p18 Qn 1 x j l u5 c0 g0x0 cm ie m ut d y7 a4 v3 o n wax0;exact p18 Qn 2 x u7 cm high.w5 v3 g0x0 l v5 m ut d y7 a4 j o n wax0;exact p18 Qn 3 x u5 l j lm g0x0 s cm m ut d y7 a4 ie o n wax0;exact p18 Qn 4 x u5 cm s l g0x0 j lm m ut d y7 a4 ie o n wax0
    ·obtain ⟨a5,a4⟩:=mixCell
     obtain ⟨a0,o⟩:=jetCell
     rcases h.mains60 high with ⟨m,s⟩|⟨m,s,c0,x⟩|⟨m,s,c0,x⟩|⟨m,s,c0,x,d6⟩|⟨m,s,c0,x,d6⟩;exact p18 Qn 5 s av u7 v3 l g0x0 cm j lm v1 un d wax1 a4 o y4 ge8;exact p18 Qn 6 x j v3 s l c0 g0x0 cm u5 av m d wax1 a4 o n ge8;exact p18 Qn 7 x l cm high.w5 u7 g0x0 v3 v5 m ut d wax1 a4 j o n ge8;exact p18 Qn 8 x lm l j s g0x0 u5 cm m ut d wax1 a4 ie o n ge8;exact p18 Qn 9 x u5 cm s l g0x0 j lm m ut d wax1 a4 ie o n ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a5|⟨a5,a4⟩|a5;exact p18 Qn 10 un j la g0x1 a5 h.b0 l h.so u9 av v1 d y y2 y3 n g0x0;exact p18 Qn 11 h.so av g0x1 j la h.b0 u9 g0x0 l v1 un a4 y y2 y3 n a5;rcases h.mains60 high with ⟨a0,o⟩|⟨a0,o,b6,b9⟩|⟨a0,o,b6,b9⟩|⟨a0,o,b6,b9,c5⟩|⟨a0,o,b6,b9,c5⟩;exact p18 Qn 12 o g0x1 u7 v3 lm av l g0x0 j v1 un d y y2 y3 y4 a5;exact p18 Qn 13 b9 b6 g0x1 u5 j l g0x0 ie a0 ut d y y2 v3 y3 n a5;exact p18 Qn 14 b9 g0x1 g0x0 high.w5 v3 u7 l v5 a0 ut d y y2 j y3 n a5;exact p18 Qn 15 b9 u5 l j lm o g0x1 g0x0 a0 ut d y y2 ie y3 n a5;exact p18 Qn 16 b9 g0x1 g0x0 o j l u5 lm a0 ut d y y2 ie y3 n a5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a5|⟨a5,a4,b3⟩|a5;exact p18 Qn 17 un g0x1 la a5 j h.b0 l h.so u9 av v1 d y y2 y3 n g0x0;exact p18 Qn 18 u9 g0x1 av la j v3 h.b0 l g0x0 v1 h.so a4 y y2 y3 n a5;exact p18 Qn 19 a5 g0x0 u5 lm l v1 y4 av cm v3 j u7 d y y2 y3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qn 20 av j la v3 g0x1 lm h.b0 l h.so u9 v5 v1 d y y2 y3 n g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
