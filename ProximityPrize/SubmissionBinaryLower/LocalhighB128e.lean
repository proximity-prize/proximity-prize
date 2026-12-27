import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0Y4
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x12a0c0967abe7f4d7038399b534e
def w1:_I:=0x2fb8f7f07dfb4aaef740466080e
def w2:_I:=0xa6476f7bcbb3018ff6efa372c06
def w3:_I:=0x723daca418e1863a7da86e7aba2
def w4:_I:=0x14d577bcff3bbad8e0a7a1b6220f
def w5:_I:=0x106c53b9ebf9422529d31f2e2
def w6:_I:=0x46ee7c066aa24c
def w7:_I:=0xaaa80f6b71ef0e
def w8:_I:=78714459680498658
def w9:_I:=82547668791181578
def wa:_I:=0xb3b513f65b4eeb
def wb:_I:=0x280376f8ac32b3f32be859f6
def wc:_I:=0x99b46bae5a2c64df1d126aba
def wd:_I:=0x5da93caf618f55721ad73409
def we:_I:=0xf66dda03f2d3b8bb78b
def wf:_I:=0x1cf10abfd6ea2dac1f92
def wg:_I:=0xfe9491498b54386ea7451282
def wh:_I:=0x16f8d6911fbcf619215e
def wi:_I:=0x20d274d8cdab52427832
def wj:_I:=0x4f19a6f8469ad78b6bc
def wk:_I:=0x52b3e8e04060b8110a4
def wl:_I:=0xa9e1ae5e59cd1eb485f6ca48000
def wm:_I:=0x780a64ea04981bd983b90de2
def wn:_I:=0x10904497ec1478d78bea31b34f800
def wo:_I:=0x848224bf60a3c6bc5f518d9a7c00
def wp:_I:=0x10970a0736c507ffa11519c108000
def wq:_I:=0x8abf9474e5ed00094d00
def wr:_I:=0xa2ead2422dbb166a0ee93ab00
def ws:_I:=0x95bc0742aa6c5afddb16a000
def wt:_I:=0xed4cf4e8d3d086a2434
def wu:_I:=0x279f7b794b160e99f1e00
def wv:_I:=0x3144fb2dc3ebc66f7d795d8a6
def ww:_I:=0x1cd1d430b0e852e9d5737402e
def wx:_I:=0x118fbb60e24ae005650859c1b
def wy:_I:=0x44ea83b35f36e24b641a
def wz:_I:=0x62775e8a6901f6c76896
def wA:_I:=0x56d3203f84be89045eb6
def wB:_I:=0xf81bbaa0c12228331ec
def wC:_I:=0x8f2ae7d179f1e00ce5c0d32182a
def wD:_I:=0xe9f5cb582a494e2ca6535a000
def wE:_I:=0x3592d34e6cba2ebec4600
def wF:_I:=0x3536f35d8e78cc2542ac
def wG:_I:=0x37e241c3703b7de850a8acd1f9ea
def wH:_I:=0x2fbbdb3dca1fca94bf5cf3786
def wI:_I:=0x1bc32189a632dc3ea0000
def wJ:_I:=0xa278d36bcfe800
def wK:_I:=0xfddcca5874da800
def wL:_I:=0x1f7da9afd7300ac7f3a0
def wM:_I:=0x3e5f00bb495022f01d6e
def wN:_I:=0x16d4a038fabe8114e78c
def wO:_I:=0x12f4e14dcbc44fa5089
def wP:_I:=0x1f2d64e73631904afe4ceea58412
def wQ:_I:=0x156b905ec4aa492af78f94b702e6
def wR:_I:=0x2e3498e0bd87b2a326a1
def wS:_I:=0x24f81c717900e30974fe
def wT:_I:=0x5e78fd0f85902057dae0
def wU:_I:=0xbb1d0231dbf068d0584a
def wV:_I:=0x447de0aaf03b833eb6a4
def wW:_I:=0x9fa4da18ab6a646fc804
def wX:_I:=0x38dea3e9634ceeef19b
def wY:_I:=0x3e806736fdb3308aa1f6e522662d
def wZ:_I:=0x15b2eb5241e4b99752200
def w00:_I:=0xa0b879eb462e8c3c4d200
def w01:_I:=0x6ee855546b02a91c5efa
def w02:_I:=0x1fff82e4255cd2a
def w03:_I:=0x36fce009201431e
def w04:_I:=0xd4cb74133fe6e4
def w05:_I:=0x346f326efd42ba6
def w06:_I:=0x3d97bc6ecdbe40dc9e06f7173800
def w07:_I:=0x5349649cf29894bbe0000
def w08:_I:=0x2bde162087edbea85f2fa0e000
def w09:_I:=0x31c51e15a44f17fee33f4d4318000
def w0a:_I:=0x18d866e3e21eb54351df4a8cf7400
def w0b:_I:=0x7c48151f157453409100
def w0c:_I:=0xcc2306da473f468c6f00
def w0d:_I:=0x21b1f3be311ecc1
def w0e:_I:=0x6e85e9f5422be00
def w0f:_I:=0x2f9965f095e8f800
def w0g:_I:=0x354db1084957696e0000
def w0h:_I:=0xf3bb08619a37400
def w0i:_I:=0x22497cfefde7cbff3600
def w0j:_I:=0x154bddaea5f82b8fbf31adab00
def w0k:_I:=0x11c490581872787a0000
def w0l:_I:=0x58d6d1b87a3c5a620000
def w0m:_I:=0x84ee7bb40bacb93db2000e760400
def w0n:_I:=0x404c2a13752cc00
def w0o:_I:=0x66dc76fcf9b763fda200
def w0p:_I:=0x2758404d65943c00
def w0q:_I:=0xe6986a439a05d854de00
def w0r:_I:=0x32c5c211b0f8800
def w0s:_I:=0xab6f70faf586fbfc0e00
def w0t:_I:=0x513c69b5e7f400
def w0u:_I:=0x71949e4e1fd63da95108f3900
def w0v:_I:=-0x92b17441aae5131328ee
def w0w:_I:=0x18e32e7d877ea6d262a00
def w0x:_I:=0x1a03ebd5eb1c7001be700
def w0y:_I:=0x174d83f5d405cf9c1b300
def w0z:_I:=0xe8636e260f47800
def w0A:_I:=0x9d74506f33f035e7c220
def w0B:_I:=0x7227211ce5b8856885bc
def w0C:_I:=0x10a12c0d3c85bfcba4d5c
def w0D:_I:=0x5ec86684fad58e392ad
def w0E:_I:=0x10bde20881fa2e9b9d5e00
def w0F:_I:=0x1c13415c7ff4510f99143e000
def w0G:_I:=0x9ed73c83c9275a47eae8dcc7f800
def w0H:_I:=0x79dd8430cd1ba00
def w0I:_I:=0x355484d1939ab46
def w0J:_I:=99827324103764860
def w0K:_I:=0x5763feb8fb6f36a
def w0L:_I:=0x137db03a86e90aeb09326
def w0M:_I:=0x810553eda5296ad8a9000
def w0N:_I:=0x78612d0a0a731083554a66700
def w0O:_I:=0x8c1987474257314d45db29d00
def w0P:_I:=0x1486b1bf95cb399cd0000
def w0Q:_I:=0x8f56e06332aea00
def w0R:_I:=0x11121f8a5f6aae9e0800
def w0S:_I:=0x33365e9f1e400bda1800
def w0T:_I:=0x72dc30d59eb0ce7da6d6
def w0U:_I:=0x18b8042d9610635b91ac
def w0V:_I:=0x90b535bf3292e45c9dda
def w0W:_I:=0x19d838c6141e39855334
def w0X:_I:=0xc0e47e3a5f86400
def w0Y:_I:=0x5ba575648acc532
def w0Z:_I:=0x1124be7f7ef3e5ff9b00
def w10:_I:=0x74d785e8766d7515f764a6e80
def w11:_I:=0x3516867d7c10199869dd1f368000
def w12:_I:=0x3828963cfc88a97
def w13:_I:=0x2289d91ca4adb600
def w14:_I:=0xe66c24369643b2bf486d9a780
def w15:_I:=0x2ecac244d541dc6f547712000
def w16:_I:=0x4d0254213be229ba95b7
def w17:_I:=0xa41c483c04589b4c58fa
def w18:_I:=0x469892334e8739d25da00
def w19:_I:=0x4ade03a155362d7eed8b5000
def w1a:_I:=0x54f0d72f2ce68f5a42fb6524000
def w1b:_I:=0xc5e92a102ce50a45a300
def w1c:_I:=0x62400de41c9c740bfbc00
def w1d:_I:=0x555a9db3dd1569162800
def w1e:_I:=0x22f84b055485117000c9bc3300
def w1f:_I:=0xb8d88e375d046f2f48f6
def w1g:_I:=0x16923871e1f593189ffdf33500
def w1h:_I:=0xb8c7354c693ac295da14e545a800
def w1i:_I:=0x8e2482c0c393c3d0000
def w1j:_I:=-0x51847b7b49c3d1e
def w1k:_I:=-0x466989cbdac459fe4e24a9224
def w1l:_I:=-0x4ff12e5bc2047c241297511ea5d0
def w1m:_I:=0x1fda50b1b0d675c1d91e45ed8000
def w1n:_I:=0x198460db48e7e8d18de00
def w1o:_I:=0x4510083a937b66a6c500
def w1p:_I:=0xdd0bd3ea8457c00
def w1q:_I:=0x2b92a4a722dd6800
def w1r:_I:=0x16d988c926752e00
def w1s:_I:=0x39c15975f2e2c000
def w1t:_I:=0x17d20c84e187fbe882200
def w1u:_I:=0x35ff7f5b4f44bd4eddb4524200
def w1v:_I:=0x13fea037b4db970a96f00
def w1w:_I:=0x26d68699b6b45a042d500
def w1x:_I:=0x3bfbe0a71e92c51fc4d00
def w1y:_I:=-0x114b66b8293666a3e92d4
def w1z:_I:=0xbcf2926a780df78841a00
def w1A:_I:=0x2968ab7bce332e1addc97c4046c00
def w1B:_I:=0x3d94153ec161acd670000
def w1C:_I:=0x26469148ed5bdd3a54d00
def w1D:_I:=0x4c8d2291dab7ba74a9a00
def w1E:_I:=0x44ea377fccb15c0032200
def w1F:_I:=0x2bd0d2372c690be83cc5be9700
def w1G:_I:=0x521da2a19bde4ab9d11f9be6a
def w1H:_I:=0xc81152db5cfd83bfdb89c1ce
def w1I:_I:=0x300861a67c2ddf85b915c15a2
def w1J:_I:=0x1d44e2f6ce7ccab3a8634042d
def w1K:_I:=0xab6fcb0ba5371e83e75165372a53
def w1L:_I:=0x63f921168849f334f2b00
def w1M:_I:=0x5965d8745a135c3eb7200
def w1N:_I:=0x4aa98b78967bf47727e00
def w1O:_I:=0x2fa41909c30ff7d104400
def w1P:_I:=0x4f8e6d66fb8a51a2944595c8a
def w1Q:_I:=0x237e717869f2f344e952cc1d00
def w1R:_I:=0x31b0cdc7c43d6a86a3be9519ee800
def w1S:_I:=0x5d23c2f065b87c8331192008a086
def w1T:_I:=0xee9cd7b275e8756ad4415fe2846
def w1U:_I:=0x33f652d6afa7f07cfd2ae313dc1e
def w1V:_I:=0x23b345f347c679f24744a2865a2a
def w1W:_I:=0x18ecb731c23062bb916002b620c00
def w1X:_I:=0x38396fd965504a01d317000f54000
def w1Y:_I:=0x3d3d411c8ad116b0015fe36e49000
def w1Z:_I:=0x27a92b41793bd12a472cce5c04800
def w20:_I:=0x8da5e488a065e73aa0000
def w21:_I:=0x1e76a7a436fb800
def w22:_I:=0x10c31895d0e3a14bc25600
def w23:_I:=0x13f46bdec9ebf5099be9471700
def w24:_I:=0x6312a897276d635e885a9ac07a00
def w25:_I:=0x682b56b0fc2aa63c6346288eaa4b
def w26:_I:=0x2f374c2d8acca268e0000
def w27:_I:=0x53264b3a703dd41da9600
def w28:_I:=0x8e2f843e3846400
def w29:_I:=0x1aa8e8cbaa8d2c00
def w2a:_I:=0x31c65cfb0efd4da4c5400
def w2b:_I:=0x4776258ea497f3b986600
def w2c:_I:=0x4f3ef6f2962c1d33e3c00
def w2d:_I:=0x15e8691b963485f41e62df4b80
def w2e:_I:=0x1c1cb7ecb2a82500e98b8007aa000
def w2f:_I:=0x7c3a02736a998a50995c74c0d4400
def w2g:_I:=0xb1bf6f0d6cb02571e000
def w2h:_I:=0xec147ce3b5ff2c0c60000
def w2i:_I:=0x3528fd8c0dd9b800
def w2j:_I:=0x614fe7a9c2f6600
def w2k:_I:=0x4f54ff3ba4844800
def w2l:_I:=0x2ccb261effd69200
def w2m:_I:=0x32aa9910bc0ce800
def w2n:_I:=0x4cbd3bdd8a6c4a00
def w2o:_I:=0x126919288d4e8400
def w2p:_I:=0xf7720728196768cae0200
def w2q:_I:=0xe3293c9c3fac7b52a211e7200
def w2r:_I:=0x1d3f055098bdae44d7f2591a72e00
def w2s:_I:=0x1176b48d131297589934b6019e192
def w2t:_I:=0x2cbd6871761b960407cc41fa78d2
def w2u:_I:=0x9be2f8840ef7d176f780a93b945a
def w2v:_I:=0x6b19d1d9d7536dd6d5cde7930e7e
def w2w:_I:=0x1aa6d88424abb4b70000
def w2x:_I:=0x198e591b44d74bfd4a100
def w2y:_I:=0x1b6d896e77ce8ec444c00
def w2z:_I:=0x11b291fbd22a021b7a510ac618600
def w2A:_I:=0x138820412f47ff2b529d279abfee1
def w2B:_I:=0x1ad80b7746dd5a026b142796487e
def w2C:_I:=0x1161eace98ad032ce5d00
def w2D:_I:=0x5d578db03684d1d050590
def w2E:_I:=0x1060c8f50723f448bc45a
def w2F:_I:=0x1b49f869bf9bd800
def w2G:_I:=0x80985426ea59800
def w2H:_I:=0x14b91bddfc683a00
def w2I:_I:=0x611999c35876fc00
def w2J:_I:=0x8eec4b1d492fe7730cc00
def w2K:_I:=0x570fb554fd554a055c36bd500
def w2L:_I:=0x9f43937874304cc93d975da38000
def w2M:_I:=0x395bbd3d4b65d345c17dd9221ce00
def w2N:_I:=0x135dce9a53020e00
def w2O:_I:=0x193cb851605ee785b3400
def w2P:_I:=0x55094c9310e54a6fca800
def w2Q:_I:=0x1befd3a45c260cd3993a00
def w2R:_I:=0x2b3446ca3c2cb183dd948cf680
def w2S:_I:=0x8c6046ce7fc5954dfd6536000
def w2T:_I:=0xe9af0bd0ecdaea2beec94dd00
def w2U:_I:=0x4de503f04ef3a363fa4319f00
def w2V:_I:=0x52f3322411d927fe256980c528000
def w2W:_I:=0x2120892fd828f1af17d463669f000
def w2X:_I:=0x23ec0ae5d4af36d12200
def w2Y:_I:=0x7cfd9d36097a964840000
def w2Z:_I:=0x265b32a4d8d00a89b2200
def w30:_I:=0x8acfa7b03efe4d3920000
def w31:_I:=0x158949280dc126b78f482
def w32:_I:=0x1ec54d8b40d09d1e50aee
def w33:_I:=0x4a280c88c2312a12b504
def w34:_I:=0x1b21fa13d97b8ad15d98e
def w35:_I:=0x4d88aa523c5aac8ff99c
def w36:_I:=0x869af9b9d13341202ccf0
def w37:_I:=0x37b8c1cbf86f455964a00
def w38:_I:=0x2a874c18242d2eb297200
def w39:_I:=0x1340732750f64000
def w3a:_I:=-0x19796696870d3196
def w3b:_I:=0x1a8921e141ad3da8
def w3c:_I:=0x37abdcc904893448
def w3d:_I:=0x1f9c7bac713ee2f78afdc
def w3e:_I:=0x9c65030d808ca790c231d4000
def w3f:_I:=0x898a558f024d3e776c6b32b0
def w3g:_I:=0x46348f5fb3b9b0e70a2b3bc300
def w3h:_I:=0x46bf873d6e6400b78a0c300
def w3i:_I:=0x807d76cefd8456a31cb06ef60
def w3j:_I:=0x4196d536acffc6c73fbb263800
def w3k:_I:=0x137a9c038fcf7d28224d8ad50
def w3l:_I:=0x16faade0ed388967b5df2a1f00
def w3m:_I:=0x9957f04c3240c576b7279332c
def w3n:_I:=0xd54e789fcfd75c262b3d19800
def w3o:_I:=0x9bbfdcf65f464ab0409794ab860
def w3p:_I:=0x4aab0fd81bceeb925f7467eb80400
def w3q:_I:=0x6c56f4ab08f28152ae80db8800
def w3r:_I:=0x871a4efdcc4ed35779027195f6c0
def w3s:_I:=0x4f5f6de1f9af34307d4b3930be400
def w3t:_I:=0x161e52e24ae21116d514cca2c7a0
def w3u:_I:=0x4fd7f5368f9c9fa54822ef3f8400
def w3v:_I:=0x1dc85b58b5b760ed7c0ba9657e800
def w3w:_I:=0x4fa1c9bc3a1826649ecbaed1c000
def w3x:_I:=0xf8d9966c358b77fa703c824f78000
def w3y:_I:=-0xefd38b13460d746c37c5f35bf170
def w3z:_I:=0x314e9d777617f80577f00
def w3A:_I:=0xe4845e321dd6412a5d0
def w3B:_I:=0x8780fb4314a57b0012200
def w3C:_I:=0x2229373e4e9b3333f3ba0
def w3D:_I:=0x27056b25277a055b5a30
def w3E:_I:=0x59effa44937fe6ecbdc00
def w3F:_I:=-0x2c298d1ee6f64485f7aca
def w3G:_I:=0x1dcbd9f4ae8a9c58d8
def w3H:_I:=0xa108635b30a946a
def w3I:_I:=0x7ee30ffc593c1504e8000
def w3J:_I:=0x765a00372986bdb5e4000
def w3K:_I:=0x6a2e2fbe31a1b4e9d1c00
def w3L:_I:=0x1a44c95d5c70593e7d1917d700
def w3M:_I:=0xf658e7e4d39ae02d735ed3b3e
def w3N:_I:=0x25833f89216f88b3f929d456a
def w3O:_I:=0x901924f374899e912b41440e6
def w3P:_I:=0x57cea8e46b76601af929c0c87
def w3Q:_I:=0x45e963e0027466a647288ed00
def w3R:_I:=0x463023673fe2caa6feb29b000
def w3S:_I:=-0xd33c9d63904d0dfaea6dfb66c
def w3T:_I:=0x491ccf8b8d36e86df3fa0c2000
def w3U:_I:=0x2a97bb5d4bf0571f7e635b5600
def w3V:_I:=0x259e5e132343f5290aa7400300
def w3W:_I:=0x371a9cc85f1c97ce78e7ed279a
def w3X:_I:=0x4a763edc70c717ae6849c265ef800
def w3Y:_I:=0x12937f9c576482a1b990fd0416e00
def w3Z:_I:=-0x18fb5e7caca166cb45cf495993d10
def w40:_I:=0x545627c617f86f02bca28016fe000
def w41:_I:=0x64e66c5e040ce7da488cb1ca4d800
def w42:_I:=0x10a8475296eb50f260000
def w43:_I:=0x61562faee2ab50c1de00
def w44:_I:=0x85423a94b75a87930000
def w45:_I:=0x1a06ef710bcfae7ab60000
def w46:_I:=0x2c298d1ee6f64485f7aca
def w47:_I:=0x13ab482ac96463ef32c25
def w48:_I:=0x3b01d8805c2d2bcd9846f
def w49:_I:=0xe50c90df429f821d20c6f
def w4a:_I:=0x1cd2472433059e00
def w4b:_I:=0xa21c1f6daa3400
def w4c:_I:=0x9ffd8e74bad01d2
def w4d:_I:=0x112f0602da064f96
def w4e:_I:=0x427f944603f8274
def w4f:_I:=0x1062bfc2af24da3e
def w4g:_I:=0xedfefdb2ed8cd800
def w4h:_I:=0x4c28a31a8974c00
def w4i:_I:=0x9851463512e9800
def w4j:_I:=-0x56790198ce1001338de24
def w4k:_I:=0xb2027498f44d007e760b2
def w4l:_I:=-0x5e7b1e1c1609f63be6b65c890
def w4m:_I:=-0x15f9ce4321012a348e7d33166c
def w4n:_I:=0x38de14b320882032824eb52100
def w4o:_I:=0x41a41920088479876225088100
def w4p:_I:=0xeeab4834f29ef4e7bcd0c159e
def w4q:_I:=0xdb566ea2a7a4b949dbee246000
def w4r:_I:=0x1052f1ffef7ffde1014a437f00
def w4s:_I:=0x45554db883375d8b65fb16b00
def w4t:_I:=0x20690e392914a5b8dd74c7ab00
def w4u:_I:=0x1941efee0a35a0ec16e3bd6a00
def w4v:_I:=0x2a644a3019584a2069af5fc50
def w4w:_I:=0x1cc07d0e496c250642576b9984
def w4x:_I:=0x2ed861103065b8821723480100
def w4y:_I:=0x19cc22d432fd9991fdfa565600
def w4z:_I:=0x1ccd8486d2c87657e90db34f00
def w4A:_I:=0x75d5bb5ad1d01431ebe131500
def w4B:_I:=0x3608574c36f289cef4a593c800
def w4C:_I:=0x25d47e2209594bcee51884672c
def w4D:_I:=0x2e598d60a2c12901a8ba5a0f00
def w4E:_I:=0x13368d75cb458c9be3a24d574
def w4F:_I:=-0x6b6a9f7917d18a2ea2e8c7a09740
def w4G:_I:=-0x18f171e8bba3dc135755d50ff7170
def w4H:_I:=0x408205a4e98412e1d4704c8bb7800
def w4I:_I:=0x4e9a2851711a8f65065aa6d8a800
def w4J:_I:=0x18433c25c5cc40f31fab109636800
def w4K:_I:=0x158c0dc2bf05e62944317a378be00
def w4L:_I:=0xd8ade95611e502a55d01b71000
def w4M:_I:=0x24f600ea9bbd260ea6b4056ab6300
def w4N:_I:=0x3a21a80bbac7bb6b845ab2f0d600
def w4O:_I:=0x3d4acbfb203235002bb5b389ba000
def w4P:_I:=0x16a247c92c568dae61422520f0800
def w4Q:_I:=0x2ac37582495da52f10d7e8e324a53
def w4R:_I:=0x1efe46e37448eb1e2b53c28106000
def w4S:_I:=0x76fb81c46bb3737ed5866b140d800
def w4T:_I:=0x13538794ec27980204400
def w4U:_I:=0x312006f20e4e3a05fde00
def w4V:_I:=0x34eac6d2a58d2390de00
def w4W:_I:=0x20cdc589512c44e392200
def w4X:_I:=0xe706fc63b3a67d2fc125
def w4Y:_I:=0x82139b2d978e3008b8300
def w4Z:_I:=0x772f67d2ba2a71636
def w50:_I:=-0x62400de41c9c740bfbc00
def w51:_I:=0x5262538560720776d1b00
def w52:_I:=0x13438adc2859710b260000
def w53:_I:=0x6f99a8c9892ef2c54de00
def w54:_I:=0x2b3c93ecace1188fe9a00
def w55:_I:=0x6e64878ecc82fef24a500
def w56:_I:=0x100d71a511987aa9fe1d00
def w57:_I:=0x4e69283d65a40e2
def w58:_I:=0x92655577f4e5a0
def w59:_I:=0x49d793e3c1bf8200
def w5a:_I:=0xb41157cfc5d4f40
def w5b:_I:=0x4b4c003023046200
def w5c:_I:=95988622649119328
def w5d:_I:=0x2f32b56355f7200
def w5e:_I:=-0x18cdeb8a6f034f5a
def w5f:_I:=0x40ba14d4e574f400
def w5g:_I:=0x4a3f293836a38c00
def w5h:_I:=0x28a4001ad655400
def w5i:_I:=0xa879c2b6f599fc5
def w5j:_I:=0x123efb6fd48e3200
def w5k:_I:=-0xf48d7271dd4b75a
def w5l:_I:=0x5b58fa16fd95400
def w5m:_I:=0x18cdeb8a6f034f5a
def w5n:_I:=0x51847b7b49c3d1e
def w5o:_I:=0x59d6e80872c388
def w5p:_I:=0xb440f5969e3f36d
def w5q:_I:=0xbc18882766fde00
def w5r:_I:=0x3184f8d599f13c00
def w5s:_I:=0xb110b51e6aa57800
def w5t:_I:=0x40bc2dd796ac0400
def w5u:_I:=0x80fce0eab846ba47
def w5v:_I:=0x9f7af8a4298d2800
def w5w:_I:=0x955316f12cf7e8ee4fc00
def w5x:_I:=0x5e7949353c06fbc420d00
def w5y:_I:=0x4bb628f4211cb69119c00
def w5z:_I:=-0x33e234287ba333ebbb87c
def w5A:_I:=0x7c6fe873a579421bed200
def w5B:_I:=0x25aaa1781acc87ec9e878
def w5C:_I:=0x70ffe468506597c5db968
def w5D:_I:=0x49bb0cdfc48a8200210
def w5E:_I:=0x685cf34ad2e6ed94cb766b00
def w5F:_I:=0x2e8402bd97d3786e9ced05d00
def w5G:_I:=0x248359d8a5023496dd4f742880
def w5H:_I:=-0x1600fb0fb45d5c1f786b74dab4
def w5I:_I:=0x3aeaddad68e80a18f5f098a80
def w5J:_I:=0x4a9586908bd1ac886b013c6c16
def w5K:_I:=0x1069064802211e61d889422040
def w5L:_I:=0x4cfbc8778220660e340da22836
def w5M:_I:=0xbb903dada72dab83ddd125b12
def w5N:_I:=0x2d07db8c146b018d5d8465447e
def w5O:_I:=0x4e995c6ae17fff51c44531af680
def w5P:_I:=0x1b7094c76194fe086ddd0c3ea3
def w5Q:_I:=0x448b0292d46379e714ba6b5e000
def w5R:_I:=0x30806da24e98b6a685e61aa0
def w5S:_I:=0x41a4192008847987622508810
def w5T:_I:=0x11c56677fa2a8a0fc8b8989a500
def w5U:_I:=0x4c42c3f4787b58ee2d1b69b2f6
def w5V:_I:=0xa99128c065612881a6bd7f14
def w5W:_I:=0x26fc31aaf5a427be89fc46fa00
def w5X:_I:=0x56688d9478596307bb2919ed00
def w5Y:_I:=0x7134e43280b36dabbcb7f100
def w5Z:_I:=0x1681f2ebe0dc8538c8b2b29a6
def w60:_I:=0x34aa2f88d1072717172e9e5af800
def w61:_I:=0xfed2858d86b3ae0ec8f22f6c000
def w62:_I:=0x208d8b174ecd53f2df05ecac95377
def w63:_I:=0xcf0b596b06ffe68654ef6d4161c00
def w64:_I:=0x1d1b2ceb1fc9a6e8ff57da02b229e
def w65:_I:=0x4a910367c4d8a4b162546df6c95e
def w66:_I:=0x103cf9e316e47b270f1d66f634c96
def w67:_I:=0xb2805dc066e061bb64572c9fc2d2
def w68:_I:=0x19ebffab4593dc7f6bb0f83d9c8000
def w69:_I:=0x52d156f79c665c35bb92f8808d800
def w6a:_I:=0x3725c9530e0b47979abf2f28b00
def w6b:_I:=0xf87404e6d53314a132b8e981a8800
def w6c:_I:=0x4a763edc70c717ae6849c265ef80
def w6d:_I:=0x1428a1c388f945e6926317eba95800
def w6e:_I:=0x1469c05ed8f05ce555caa124c3000
def w6f:_I:=0x1ccf2c9127998c34df15b1dab139e
def w6g:_I:=0xfc4d96483aaf78a9925268dd8c0
def w6h:_I:=0x14c8edef79766031feddf46e580c
def w6i:_I:=0x3e5ac9ce6c632095fc99dd4b0824
def w6j:_I:=0x1b9bb22534333e6e25d00
def w6k:_I:=0x630d9465cc050cf89a00
def w6l:_I:=0x25f63bd55bd21954de00
def w6m:_I:=0x3a26ecee9307366305600
def w6n:_I:=0x1a75636952c691c86f00
def w6o:_I:=0x2b5bde6487da1002e8100
def w6p:_I:=0x3fcaf2243643c60be2b00
def w6q:_I:=0x8c35bf26c86327bb20c6f
def w6r:_I:=-0x2e3498e0bd87b2a326a1
def w6s:_I:=0x10c3ff408d0d3a00
def w6t:_I:=0x1884eba7369c600
def w6u:_I:=0x15935c46f726fc00
def w6v:_I:=0x10aa69817e20585e
def w6w:_I:=0x118caef30eeab4f3
def w6x:_I:=0x1ca3b4af6b5fd9fa
def w6y:_I:=0x6ed4a1ca069d96c
def w6z:_I:=0x1b4f3f99ce92c112
def w6A:_I:=0x18ca8fc2a36956800
def w6B:_I:=5740636523771776
def w6C:_I:=0x4a3f293836a38c0
def w6D:_I:=0x143a268287b48c400
def w6E:_I:=6321891247436002
def w6F:_I:=0x33e8a0ec5aeaa37886400
def w6G:_I:=0x112985530f202163768600
def w6H:_I:=0xc45fc442947c685a2300
def w6I:_I:=0x126ec337f122a080084
def w6J:_I:=0x2e06474d2ede101534e00
def w6K:_I:=-0x1ab023f9edd1d17a91e8b0b6ac
def w6L:_I:=0x6a7b54693dd8d9cebbf8645700
def w6M:_I:=0x256f01d0aa9b16bf76c5a800
def w6N:_I:=0xe09a0ae3ffa2887cc8a1f000
def w6O:_I:=0x10c4ce62adbc3a9d1121fd400
def w6P:_I:=0x192019fb2c408f33c4989ae900
def w6Q:_I:=0x45f0960aa90a22e00193786600
def w6R:_I:=0x58f7ca60a3c9cebede7e0e7500
def w6S:_I:=0x3d4b2b2f2d062591ce8fe24b00
def w6T:_I:=0x75344c10b006366da29bbb224
def w6U:_I:=0x6fd2fabe83f41d76e1e4656a0
def w6V:_I:=0x65d21d0058e7707a16ea4eec8
def w6W:_I:=0x5634e8cc1f9761fc5d0bfe4b0
def w6X:_I:=-0x1e49600078d19b98d6f0fddbd2f70
def w6Y:_I:=0x2dfc2219ab5d49c61e7d7b89fa00
def w6Z:_I:=0x2a786b97967347ad217db292000
def w70:_I:=0x164aa8461530f92a1ad9a3aae400
def w71:_I:=0x19e16b2d60dffcd0ca9deda82c3800
def w72:_I:=0x634853d0965eca3de0625887ea00
def w73:_I:=0x1db83a5513bfc099de8bfb1375c400
def w74:_I:=-0x3d3d411c8ad116b0015fe36e49000
def w75:_I:=0x587cd9eb1ad20a89639535de79e00
def w76:_I:=0x4f525682f277a2548e599cb809000
def w77:_I:=0x298a86a843a5f9e347a00484e1400
def w78:_I:=0x3e64dd5a623e49730441f4b26a216
def w79:_I:=0x457e2a79a801377f76c5e0977c800
def w7a:_I:=0x8507b4d93e1495bc7c74705525d0
def w7b:_I:=0x17a38a958988ab896cfddd234b610
def w7c:_I:=0x1566def643a0e4093966d9d6c5568
def w7d:_I:=0x12714f19ab2b137ced466007b55e0
def w7e:_I:=-0xe76a8a24c2a2e2c4a3b8
def w7f:_I:=0x83028e2cfa89d0f25712
def w7g:_I:=0x6611836d239fa3463780
def w7h:_I:=0x5ec301d5d7b7d7e0000
def w7i:_I:=0x1cb535d1c6aaba3f20000
def w7j:_I:=0xba21155fd1c8ebf94d00
def w7k:_I:=0x748393cd241d0e0c87f00
def w7l:_I:=0x290d637f2b967339a0000
def w7m:_I:=0xae74c6cbb915a32910200
def w7n:_I:=0x1b8145cc500af39397aca
def w7o:_I:=0x1ae04a129980be00
def w7p:_I:=-0x1eac4554106e125a
def w7q:_I:=0x679d8b55ee092200
def w7r:_I:=0x289e34daf3fa00
def w7s:_I:=0x12670025dc177400
def w7t:_I:=0xf3b53d21b7dc00
def w7u:_I:=83873841480606208
def w7v:_I:=0x62fee1a048da100
def w7w:_I:=0x1dd84b5e9f5465200
def w7x:_I:=-0x39c15975f2e2c000
def w7y:_I:=0x22243f14bed55d3c1000
def w7z:_I:=0x14bf8234f4d2abf145400
def w7A:_I:=0x22288eadbef40c605aa00
def w7B:_I:=0x358672a8ef1c8b3455a00
def w7C:_I:=0x1d7899f7872ecf8f1e800
def w7D:_I:=0xe2c376dd8263712a1c00
def w7E:_I:=0x6ea80bc519b8ea5c1c00
def w7F:_I:=0x47c460a8591f5dd934800
def w7G:_I:=0x8925f3fbf79f2ffcd80
def w7H:_I:=0x101f6bb1759062cb8e1b9e
def w7I:_I:=0x3a6cc1ba56a231064b600
def w7J:_I:=0x1349564f6ed262bf8e600
def w7K:_I:=0x11b6af72e90b0610790a0
def w7L:_I:=0x23157069593d13a7108de
def w7M:_I:=0xcd79a200d0b289bc23ec
def w7N:_I:=0x1deee8e4a023f2d4f580c
def w7O:_I:=0xaa9bebbc29e6cccd4d1
def w7P:_I:=0x1e2296dc1d28ba4b4e7600
def w7Q:_I:=0x7a46bb9da77d865c0bc00
def w7R:_I:=0xd6c408070bc05d9b47200
def w7S:_I:=0x24da27d339a972d34bfa00
def w7T:_I:=0xd62cf6dd347bb821c2800
def w7U:_I:=0x1b391035ab3a511a850d68
def w7V:_I:=0x1f6efeb92b331c56ac3c00
def w7W:_I:=0x94f6bb157f66278a40f8fd200
def w7X:_I:=0x4a5cd9a394fc201c1f91799800
def w7Y:_I:=0x4d64687c98f8ccb5f9ef030200
def w7Z:_I:=0x14c5b73b908a49bad6a89dc100
def w80:_I:=0x170b1afb9bdec22d661d20d600
def w81:_I:=0x12f4b1910ad80abb80c4e70b00
def w82:_I:=0x30181046388bc6dda27861c100
def w83:_I:=-0x137a550a560afe2b04170a91c0c
def w84:_I:=-0x41106f0af18f18cd28a4e00afc
def w85:_I:=0x60973ab89b35146e5c17ad9800
def w86:_I:=0xa1a87287889c17b525e9edecc
def w87:_I:=-0x35ff7f5b4f44bd4eddb4524200
def w88:_I:=0x2477e279f322f0e529804c4500
def w89:_I:=0x42b2b82146ca06fd5ad27b3584
def w8a:_I:=0x212e140e6d8a0fff422a338210000
def w8b:_I:=0x7b2f78dd9b7c81b93c0dee2e7000
def w8c:_I:=0xcb6c8d0ff3894c9c209c241dc000
def w8d:_I:=0x354cb1f7d19492d913345fa44400
def w8e:_I:=0x4f3572c78f0f33e34c1d2df63800
def w8f:_I:=0x1580ac8c4dd6b0f5f17ac42e92800
def w8g:_I:=0xb9ced6b7323859957285ed3ec000
def w8h:_I:=-0x49de5e87669dfbfbdb682020f0030
def w8i:_I:=0x3f1365920eabde2a64949a37630
def w8j:_I:=0x13572574d45a4e19cdcb07694430
def w8k:_I:=0xb70412b46c189c97edc3795766f0
def w8l:_I:=0x4b33da096008d5f4c8aa9b72edef9
def w8m:_I:=-0x14d577bcff3bbad8e0a7a1b6220f
def w8n:_I:=0xa98111b329d2e4b12200
def w8o:_I:=0x17b0c07575edf5f8000
def w8p:_I:=0x3b39e125a6d2e6ec0000
def w8q:_I:=0xbd8603abaf6fafc000
def w8r:_I:=0x1d9cf092d36973760000
def w8s:_I:=-0x2dd77454856795f5fcca6
def w8t:_I:=0x57a91982b182bccbc7a00
def w8u:_I:=0xa72a4563e94dd00c2de00
def w8v:_I:=-0x4d0254213be229ba95b7
def w8w:_I:=0xe3c13baa38c781d77400
def w8x:_I:=0x418323d41c8fd122f1168
def w8y:_I:=0x32d68a273ab1000
def w8z:_I:=0x3ceec218668dd00
def w8A:_I:=0x1c2755b024d1800
def w8B:_I:=0x2db311924cea5c00
def w8C:_I:=0x37d6a30d1e4a200
def w8D:_I:=0x45395a0f27dd600
def w8E:_I:=0x4206e123aed1800
def w8F:_I:=0xa65c8d026076000
def w8G:_I:=0x4c2a729e80314400
def w8H:_I:=-0x4c063a5f193bff42
def w8I:_I:=0x181c8fc74bf0c800
def w8J:_I:=0x22f4cc49fe2c7c4
def w8K:_I:=0x284218d6cc2a51a8
def w8L:_I:=-0x1a51bea1e777db90a1350
def w8M:_I:=0x2f4f135dd5f4a08290704
def w8N:_I:=-0xbcf2926a780df78841a00
def w8O:_I:=0x2024e52f0e094f3f42a00
def w8P:_I:=0x101272978704a79fa1500
def w8Q:_I:=0x771a3e9867a7eb8a8aa00
def w8R:_I:=0x14cb8fffd4107fb551cee
def w8S:_I:=0x580b30ca94b4b1e416478
def w8T:_I:=0xf3518bcc54f013dc8404c4000
def w8U:_I:=0x54b850bb6d74c2a1add050b00
def w8V:_I:=0xf9d75b01021e82b5d0bc2ab00
def w8W:_I:=0x13100c46e26d785ef3dbd79500
def w8X:_I:=0xcc151d0d628c828ac88a6e5ee
def w8Y:_I:=0x21defad9bf78b08ac0f6ea3f00
def w8Z:_I:=0xb4c69482bbef88bec3a066200
def w90:_I:=0x53159a272173c6b0dcfdeaaf00
def w91:_I:=0x8c00f2c39d8099a381b6821900
def w92:_I:=0x4923c2c9b4836b53612f165700
def w93:_I:=0x1b3954a6cdb68fe36e50ddf00
def w94:_I:=0x6022dca31592dafb2286e13900
def w95:_I:=0x5d958489aa83b8dea8ee24000
def w96:_I:=0x12b780e8554d8b5fbb62d400
def w97:_I:=0x1008056cbd83ecf48b7d75eb00
def w98:_I:=0x532b147e9034656c38e3a5f80
def w99:_I:=0x1e5187f3e53d3c0d1d3ce42400
def w9a:_I:=0x2026f996dec6614c7e993b9d00
def w9b:_I:=0x12fdf2f382cbdb4d2ed7be8d00
def w9c:_I:=0x1c2c5453b59b1b8fa379885800
def w9d:_I:=0x1a3adde562e26f16843b7a300
def w9e:_I:=0xb539500627160bfee65259700
def w9f:_I:=0x8bcf7c3382b8acbfd5446dc00
def w9g:_I:=0x11265174fae0e35f150e2e800
def w9h:_I:=0x45e2ccc6fe14258cd50f2f100
def w9i:_I:=0x7247e05b2a0d57b247d992e7f00
def w9j:_I:=0xaab9c098d45edc22b49e5291600
def w9k:_I:=0xc63e3377a36f8a152c01989ec00
def w9l:_I:=0x45e349674fa473766fedc8fcc0
def w9m:_I:=0x447648763564229adef4f9cbf00
def w9n:_I:=0x21468a60e353c4109abd9f5b300
def w9o:_I:=0x16db2cdf0869118a0e5eb6fb300
def w9p:_I:=0x232bb6e977683ded0e750b0be40
def w9q:_I:=0x2bc04bdd21383003188908a7d00
def w9r:_I:=0xf5857bccbd6d99fd75d20e870
def w9s:_I:=0xdb141b13de0d3b892fdcb8f300
def w9t:_I:=0x466989cbdac459fe4e24a9224
def w9u:_I:=0x4c39e070557db1a11a3a864200
def w9v:_I:=0x1c8a0046c24c77002af41dd800
def w9w:_I:=0x1dd00979d41cafe0872ce11d00
def w9x:_I:=0x1affbfada7a25ea76eda292100
def w9y:_I:=0x481b88b16fea40c761c694580
def w9z:_I:=0x12f91d897eaef0fb8c3d87ce00
def w9A:_I:=0xa33191c96b297a6ac67346e00
def w9B:_I:=0xd33c9d63904d0dfaea6dfb66c
def w9C:_I:=-0xfe9491498b54386ea7451282
def w9D:_I:=0x8db8ad2a210ef159da118acd8
def w9E:_I:=0xd7fdfd6d3d12f53b76d149080
def w9F:_I:=0x40005605557c1a303f1b4a960
def w9G:_I:=0x39a3a86161d0a5d3aae6e805c
def w9H:_I:=0x23a2e12fb73ecec10d756c856
def w9I:_I:=0x4ca589576d0d13772f17c1046a06
def w9J:_I:=0x267bf20b65ea8c3ae143e8b886e00
def w9K:_I:=0xcc071fa24958040d8b51c0590a00
def w9L:_I:=0x82305d80ca0651ca9801177575200
def w9M:_I:=0x9ecc66a288bf86b124ec427ced800
def w9N:_I:=0x5104bf5e40376d693604ae2396000
def w9O:_I:=0x25f6c2662b7c06159f81bcf077800
def w9P:_I:=0x9101955def4cfa25c8b2cee73e200
def w9Q:_I:=0x1c558b0fd12dbb7f7be67d250e300
def w9R:_I:=0x31f5ab403ebfa43096dbce3bc500
def w9S:_I:=0x368dcc6d62410e154096d6b17f800
def w9T:_I:=0x6a2d0cfaf8203330d3ba3e6d0000
def w9U:_I:=0x153c35cbcb39a3d690bed949000
def w9V:_I:=0x3d309d3d11c311484dd27a984f800
def w9W:_I:=0x122f44247615af5c6adcf23b2a800
def w9X:_I:=0x2e662acf372cf815324bab343f000
def w9Y:_I:=0x2478b706fa9a8270b39d1d67bf800
def w9Z:_I:=0x158a6133afb5fb3dd5d6eca06b800
def wa0:_I:=0x283bc5b50f66b1075ef0e995efe00
def wa1:_I:=0x84b85039b6283ffd08a8ce084000
def wa2:_I:=-0x75f183d97887b41b34a86b9a7bd50
def wa3:_I:=0x18d56164af555bb41388fb7c74fb80
def wa4:_I:=0x3321bb9693979c056edda3d83a2000
def wa5:_I:=0x319fe012cabbda175b89d4c70a3800
def wa6:_I:=0xc593728b252b8638f3105f9cf3c80
def wa7:_I:=0x4ff12e5bc2047c241297511ea5d0
def wa8:_I:=0x28d380bdb1e0b9caab95424986000
def wa9:_I:=0x2cacfc849ebc9dd87575b1baf9800
def waa:_I:=0x9118cd2f159ede144954e47175800
def wab:_I:=0x896dddb98e7675552b95a06947200
def wac:_I:=0xa34e02f6c782e72aae5509261800
def wad:_I:=0x17a4df24f8951728b11c033587590
def wae:_I:=0xc209d0fd894348e011554efc42c0
def waf:_I:=0x295b941cc6fb9c3eeed7dfc791800
def wag:_I:=0xa7cf306e0d49acddf1eed29682e00
def wah:_I:=0x158771fb9887401e06a5ac3c4b000
def wai:_I:=0xb9338c411443b5172cc366213000
def waj:_I:=0xa7a6c54a50b279b8f1fa0675edbe
def wak:_I:=0x5d882eb5a294b0e0fae6cbf08c36
def wal:_I:=0x4042b11c4dfedb80e6aebe2508b2
def wam:_I:=0x954f5a40eced47fca9bde7c948000
def wan:_I:=0xefd38b13460d746c37c5f35bf170
def wao:_I:=0x7c9f93f8caf1eda9d6e00d8ea3c00
def wap:_I:=0x2dedf0d5681cd1040107ea92b6c00
def waq:_I:=0x489a51bc71490dfc0a51cbeca1a0
def war:_I:=0x1601a9008a18d77d0e7787b7e3bd
def was:_I:=0x763d0b91dc9e9e7e4d428a1d020e
def wat:_I:=0x1ef3f68023f5adac32200
def wau:_I:=0xd997b373788c45b69a00
def wav:_I:=0x2be89fc06073d02fd2200
def waw:_I:=0x1ae959326299fe545600
def wax:_I:=0xd00b6d02179929e4400
def way:_I:=0x77a89a811dfd1bb97f00
def waz:_I:=0x2d5791a05b078cda06f00
def waA:_I:=0x4188fb78a818aa472200
def waB:_I:=0x7cc2dc9e4eeb91332200
def waC:_I:=0x31e4633996f488223400
def waD:_I:=0xb330d53d7bc5027b5500
def waE:_I:=0xe515387712b98a9d8900
def waF:_I:=0x6492fa614a39b983c500
def waG:_I:=0x1eee0afc21672f54b9100
def waH:_I:=0x2b65d6a483c9732ea4400
def waI:_I:=0xf8902a3e2ae8a6812200
def waJ:_I:=0x7f95e4486c878c17c5600
def waK:_I:=-0x6227b2f24a42f46bf9b47
def waL:_I:=0x432e3fed4c10c5944de00
def waM:_I:=0x2899f353361afdf6c4400
def waN:_I:=0x4f602a3bf853b5594d00
def waO:_I:=0x1890037907271d02fef00
def waP:_I:=0x2af2b864cb26000
def waQ:_I:=0x2549243676eb6200
def waR:_I:=0xebf801a024b7200
def waS:_I:=0x7a31d46db2a1c600
def waT:_I:=0x8d38d7b04b2c5e00
def waU:_I:=0x4eb18d1c23c40000
def waV:_I:=0x9c1d127575771400
def waW:_I:=0x231659f5b8decc00
def waX:_I:=0x1ab65ba9d3e4b100
def waY:_I:=0x46215007470e300
def waZ:_I:=0x658b842361f1000
def wb0:_I:=0x3735007194465c00
def wb1:_I:=5716474458668288
def wb2:_I:=0x3d8db8b3ca656c00
def wb3:_I:=0x2615394f4018a200
def wb4:_I:=0x147baea7fa474300
def wb5:_I:=0x29bdde492e271000
def wb6:_I:=0x2245d94cbc00a400
def wb7:_I:=0x13fe3ab7c23ac000
def wb8:_I:=0x244afbedffa1de00
def wb9:_I:=0x683f30b5248dc00
def wba:_I:=-0x798d1ade26434dee
def wbb:_I:=0xacb13d8f37648e00
def wbc:_I:=0x181bbd7ec2d22f6c0
def wbd:_I:=0x31eeb29f7bc2a4500
def wbe:_I:=0x30c915c4b4b536400
def wbf:_I:=0xb72bab6d220b0540
def wbg:_I:=0xe47f57db8093cc00
def wbh:_I:=0xb878587994c3eb4
def wbi:_I:=0xe70565d7cb8b000
def wbj:_I:=0x11bf147f2cf9f158
def wbk:_I:=0xc71973ec3bf536931500
def wbl:_I:=0x101148a8350c142988200
def wbm:_I:=0x12318d59ec652f1a70200
def wbn:_I:=0x156dee1f5eb0df7f81c00
def wbo:_I:=0x4492f9fdfbcf97fe6c0
def wbp:_I:=0xe8a649b2dbc24fa186400
def wbq:_I:=0x4fbd145f444aba625ec00
def wbr:_I:=0x3d0d6998a9c6ee1973a00
def wbs:_I:=0x375405e28cdc752e0e00
def wbt:_I:=0x1124be7f7ef3e5ff9b000
def wbu:_I:=0xa10be2c034c5b73e9ca00
def wbv:_I:=0x1000fd91b97403b427800
def wbw:_I:=0x1d85cf14d9bd0a1b74660
def wbx:_I:=0x3a7910af94bb20c11b972
def wby:_I:=0x156756356b12990399134
def wbz:_I:=0x31e38427b5913f62ee814
def wbA:_I:=0x11c59338ef080aaab807
def wbB:_I:=0x3239a61985ee8bd2d81a00
def wbC:_I:=0x13cfbdbca58b074cf8f00
def wbD:_I:=0x5b881c65a600b21278200
def wbE:_I:=-0xb8d88e375d046f2f48f6
def wbF:_I:=0xc79de620f3b0a4ab06a00
def wbG:_I:=0x17864a81273d9936736000
def wbH:_I:=0x114b66b8293666a3e92d4
def wbI:_I:=0x5407195789ac832afe27c
def wbJ:_I:=0x7e71eeb1c4fb8bde2bf70
def wbK:_I:=0x3cec63b65c19b79b331e8
def wbL:_I:=0x35f1688ed334026b8d07440100
def wbM:_I:=0x175347cf0aff5125e5376ff800
def wbN:_I:=0x74200ffd587939faba7228b00
def wbO:_I:=0x4676e2ee7d512ea7b63ca7300
def wbP:_I:=0x5089e6205026db2c0f7f56a0
def wbQ:_I:=0x125cc2c0659e8084e94393960
def wbR:_I:=0x14ea22b008e79e023b9b286480
def wbS:_I:=0x1010dd5da531b974a26eb77100
def wbT:_I:=0x1bbab5fdf2d46410609b3a6b00
def wbU:_I:=0x43928f2aa70d8e87d707680e00
def wbV:_I:=0xd3ed9afcbeabf84b6c0558b00
def wbW:_I:=0x53cccdbaa6be1298b5db09f80
def wbX:_I:=0x238c13a402a75cfabdce6f680
def wbY:_I:=0x28fb858ffc023bb431b7a60000
def wbZ:_I:=0x13afa7e1560a10247285f85500
def wc0:_I:=0x180c08231c45e36ed13c30e080
def wc1:_I:=0x16277c2d372e7ae157807205f80
def wc2:_I:=0xa096aca42842ff6bcf4e1aade80
def wc3:_I:=0x290b7aa1e06f8b71a377353ff00
def wc4:_I:=0x2eb6b4f59d750a27e5e30f123c0
def wc5:_I:=0x4381ae9bfe05d55e0a381c41280
def wc6:_I:=0x223b243b1ab2114d6f7a7ce5f80
def wc7:_I:=0x1b34e8aa8f2aa721acd11b2900
def wc8:_I:=0x574dc6d8b2b5dacc8a244899c0
def wc9:_I:=0x1f179222bb1e8795d8ba3e00c40
def wca:_I:=0x8357eed2ce31be38717d773300
def wcb:_I:=0x83b4c08839d2a5fc12ec8efdd0
def wcc:_I:=0xd80561f32cdf779353e6c0d080
def wcd:_I:=0x6d8a0d89ef069dc497ee5c7980
def wce:_I:=0xbe8e05fda8672b0ae46daa92
def wcf:_I:=0x446fb42617b1202e2832de270
def wcg:_I:=0x136b36ca6bdacff6884e90380
def wch:_I:=0x1b4cd3ad82e307f4f38404d280
def wci:_I:=0x111bed0985ec480b8a0cb789c
def wcj:_I:=0x2ae819b40fff0df5c0dc129d4
def wck:_I:=0x11337d7b42d8c5aa8733a32b00
def wcl:_I:=0x530874c8e26930841bf0f59dc
def wcm:_I:=-0x179ec78705827d8ef9ad97224
def wcn:_I:=0x7c6b40d60fc3f6a5cdc71da80
def wco:_I:=0x14e22feb086de8a113b8aa84aa
def wcp:_I:=0x379827c83cdccb7b2d755963c00
def wcq:_I:=0x200383b1a455886c848e2670b00
def wcr:_I:=0x133129ae3b780369a9a4d662000
def wcs:_I:=0x31a6e58cac45337f8cb02dc769c
def wct:_I:=0x1287682e8364ecea62d03104d00
def wcu:_I:=0x8fce86555c6f1b0c77b4703c00
def wcv:_I:=0x158e2de405b726d0c6e518ec8a
def wcw:_I:=0x34848c2662028c2f29a0f612e
def wcx:_I:=0xc9bccd54d65a4464d6282c142
def wcy:_I:=0x7aee1fa6300c2025c33a744bd
def wcz:_I:=0x13f9afcaef3f25093ee2625ef00
def wcA:_I:=0x2a1ce20abfee7997659e5d000
def wcB:_I:=0x8f3391b95e5f5fbe3e16da692
def wcC:_I:=0xd1520c552b379df1c22a9a280
def wcD:_I:=0x605286a886b558d0605e3b2c80
def wcE:_I:=0xc8182863d45e14f8107771a08c
def wcF:_I:=0x112860fe9098ab4b73a6ceff80
def wcG:_I:=0x279b2be1d8e60f66c9d4218f80
def wcH:_I:=0x1bb1d0571eb958d16e2b8949980
def wcI:_I:=0x819cd45eb486148b98bda6e380
def wcJ:_I:=0x41b93b52c29d91dc5b289de280
def wcK:_I:=0x93cef1894bc3534e786c189f2
def wcL:_I:=0x56757c9212b8f8bd805a5c08a
def wcM:_I:=0xf99065ed8977849365750dc300
def wcN:_I:=0x34af3222a6e0a0102f190d451
def wcO:_I:=0x839a426197c93bf91d8ee2a000
def wcP:_I:=0x41340393de5316c5784255d00
def wcQ:_I:=0x2064a240b53dbf78d1fc26e800
def wcR:_I:=0x1ceaf4e6eb9f4c59080c5c2600
def wcS:_I:=-0x2fbbdb3dca1fca94bf5cf3786
def wcT:_I:=0x286a1ca1e22705ed497a7b7b30
def wcU:_I:=0x2848a7ea727188a062141e3f00
def wcV:_I:=0x1da7ee2036989a3f9f7f5a2700
def wcW:_I:=0x1eb43b0661745de9709179fb00
def wcX:_I:=0x36c8081b62d929736417f51000
def wcY:_I:=0x1857913b18ac230f3e34f81b00
def wcZ:_I:=0x812ad760f1de44b1dd126e4b0
def wd0:_I:=0x809710d7442e18a9842227180
def wd1:_I:=0x5ea91a090f2d9e969c80db9e0
def wd2:_I:=0x62922bc4fb7e62a91defc0080
def wd3:_I:=0xbfc44ba68a01be7e766057e94
def wd4:_I:=0x6d291be49bc4eab8471e41500
def wd5:_I:=0x40a680ce8e0797a03b9298258
def wd6:_I:=0x589399de97fb64b65839cd220
def wd7:_I:=0x8a95a2bda7b1169c49d819fe0
def wd8:_I:=0xa1c1b26c08dbb78815721470c
def wd9:_I:=0x4deeb37c2924cdbcd361a00d0
def wda:_I:=0x11cee431e2176c270df7a6410
def wdb:_I:=0x1a1ec90db2bb2abf70c08a9c0
def wdc:_I:=0xc90a738e8cf1509331515c840
def wdd:_I:=0x72ea15cf5ceb8c0ee7d7228c4
def wde:_I:=-0x4af21b7605e43461d16ddc0cbb730
def wdf:_I:=0x1e187570a66174b55a9e61718300
def wdg:_I:=0x5bf8443356ba938c3cfaf713f40
def wdh:_I:=0x14cbbefb889c6393711ee02a00c0
def wdi:_I:=0x17c66f5b398b9b8695d8b50e97100
def wdj:_I:=0x63eb56807d7f48612db79c778a00
def wdk:_I:=0x1f74e5c3d519b5c285543a08ca800
def wdl:_I:=0x54a3366fcce2a71110a900f3ea5cf
def wdm:_I:=0x5f8576653f13fb7562aac8ea3700
def wdn:_I:=0x21a50b5497899575d433b4f4397c00
def wdo:_I:=0x4bad0e6352a5e52a97e46a07026ce
def wdp:_I:=0xc1df6f40ffccdf66cc751de80b8e
def wdq:_I:=0x2a38234e6eb873658db2d88022d86
def wdr:_I:=0x1d01a8d5aa514314d9e7c40d29422
def wds:_I:=0x436598bd4e80707e7e65b8a0308000
def wdt:_I:=-0x144c3cc54c43238528b86b98c819d0
def wdu:_I:=0x71a6463d0b2cfd24b5fa3ac8600
def wdv:_I:=0x868bee8d375b800bfb282d5837e00
def wdw:_I:=0x4f70ffdadad7bba21a216d426fc200
def wdx:_I:=0xf8304e8dea4d7d105f0bd8f873800
def wdy:_I:=0x11a13ca3b3b25b2e9f5e8bb9f0e400
def wdz:_I:=0x298d007565cceb006501cc1efb9a00
def wdA:_I:=0x5347cf028db77f6b2e0f7aadb94e00
def wdB:_I:=0x4af3799306245904c308b3b672c000
def wdC:_I:=0x146b5320e7a08bd1aa343650cb6e00
def wdD:_I:=0x4422c135cf40d3f3172c4fef4180
def wdE:_I:=0x6357eba5709bdf8c63f7589b37000
def wdF:_I:=0x2e805a2177f18768efa61a84ab5000
def wdG:_I:=0x94e9c8bb8c94e4a36c3a4efb78800
def wdH:_I:=0x951461e9f824f711685e1030a0380
def wdI:_I:=0x5017823f6b4601e2812c38ea1fa
def wdJ:_I:=0x4d5c95d351693867372c1da510c0
def wdK:_I:=0x3086784b8b9881e63f56212c6d000
def wdL:_I:=0x3586458287d19ee6329e371e05b00
def wdM:_I:=0x51a2fd6f3a79c3e71c29b725afb00
def wdN:_I:=0x63558f6b0ca3c602967ac1ebc8100
def wdO:_I:=0xad419140441e121fe3e2ccc134700
def wdP:_I:=-0x8080de359a9a4a20cd050e419490
def wdQ:_I:=0x2024f6122efa55b8bb5f42fa57ef9
def wdR:_I:=0x63619b8f887ad50d477d2a33dd000
def wdS:_I:=0x28a09bc0235af07f01705253000
def wdT:_I:=0x1383078132c94999d3e8dfcfba800
def wdU:_I:=-0x896dddb98e7675552b95a06947200
def wdV:_I:=0xeecebeed7e1761e8f1ac8f860feda
def wdW:_I:=0x87b1182aafd62a58d8c389d60600
def wdX:_I:=0x1b582d280efe653ca6dc043f0cb3b
def wdY:_I:=0x3f12a11b304197b05bad037ee50000
def wdZ:_I:=0x3413f5875078ffca8ff059e4c75800
def we0:_I:=0x15c63d2977e29a7f836bb1cd5a8000
def we1:_I:=0x38208a3b004ae8cdc61b61aa2018cf
def we2:_I:=0x150538e8d5317304f0ce14a84c1800
def we3:_I:=0x57471cb126070df417105fa87a00
def we4:_I:=0xa31cdd07a6275e51413f65d0c6000
def we5:_I:=0x1872fcc5811a0715a349cb9bdd566
def we6:_I:=0x3ea2c56ba559d205a4845c5ea926
def we7:_I:=0xda3dc2527b5af20cf41a86869c7e
def we8:_I:=0x95f0f29760a8002cc4ed1101144a
def we9:_I:=0x276c748035feda9be5dae4c4b8ee00
def wea:_I:=0x2fc7790a8941b0a2c5ad68e44000
def web:_I:=0xbb8135a4f919919fe5e4af673287
def wec:_I:=0xecfdd5e7aca02fe7e851c8995c00
def wed:_I:=0x6d42def7da28d1be4e0282cd1ec00
def wee:_I:=0xe19b8e1c201a81de59ffd258c9ceb
def wef:_I:=0x5b5768ec5ba70de6b8983fa476200
def weg:_I:=0x50f0e28fee4f4c6531e8299d28400
def weh:_I:=0x286af2881a9b4034114cfed446c400
def wei:_I:=0x951269574cb83f93eb3bbf4dcb800
def wej:_I:=0x4a8934aba65c1fc9f59ddfa6e5c00
def wek:_I:=0x11b1c13e27de763d6aff60a4f1e800
def wel:_I:=0x7d0f104df26610ae9ecf0cfc5200
def wem:_I:=0x4584efe8f2b1c6a78bf0c8a535000
def wen:_I:=0x33dff1914026d09bde5810fb6000
def weo:_I:=0x89430e0751127571f2529b018d340
def wep:_I:=0x8910972ad359ff236280245dcd800
def weq:_I:=0x11c9e2fb3a4802bea4cac5c1528800
def wer:_I:=0x16e5cfa1f54830776734c5365bb200
def wes:_I:=0xbb2e980f26badc590cc5de173e642
def wet:_I:=0x1b2317445e9a0d2a1b7014d87a660
def weu:_I:=0x1ac84727fa3eb7fa833f26297f040
def wev:_I:=0x13b5012a5cca8548a22b7ab983230
def wew:_I:=0x398de09e1db9b708396359ed7efc0
def wex:_I:=0x2865957262c3a687a0cc15df4d567
def wey:_I:=0x16a9c005d2ca7e29b4420e3f6e510
def wez:_I:=0xcfefe4c8b132ec8076670d3f1038
def weA:_I:=0x11d598aae29f99f9b4e318f766da0
def weB:_I:=0x42808f1b3558d50907bf671f97260
def weC:_I:=0x21af9294910c500706070bf9bb36f
def weD:_I:=0x10bea04ca1dedd111c011aa14e600
def weE:_I:=0x41e4eb6c1b1bd2323050366c11a0
def weF:_I:=0x5ff593880c857c8846131bb26f80
def weG:_I:=0x4e56ce8d9730173a38414e5bd7080
def weH:_I:=0x18cee2fec7aade6221a59e8c8b4d7
def weI:_I:=0xac34a9139aa259d2cc00
def weJ:_I:=0xe78df9420cf4543a0000
def weK:_I:=-0x124b702b0594ae05c716e
def weL:_I:=0x2c70959fc6fabf95d0000
def weM:_I:=0x1ffdf6baee750e20b4d00
def weN:_I:=0xa92e457a8c09be642200
def weO:_I:=0xda24b0af65515fc7460
def weP:_I:=0x1ec91dd146c917348ba0
def weQ:_I:=0x2ccdff575a1d37ba31780
def weR:_I:=0x81ef20132e08a17ab7b00
def weS:_I:=0x60b183c5e974bf1e19e00
def weT:_I:=0xd006ed5fc91b35067480
def weU:_I:=0x370379f76fbb5b7c12200
def weV:_I:=0x2fede1f48defe5f62c500
def weW:_I:=0x3523bf6a3ff645ed39100
def weX:_I:=0x7106b3f57eee32115d00
def weY:_I:=0x66a178bdecf8201010000
def weZ:_I:=0xf00f11c01bee7d5d9100
def wf0:_I:=0x69fda47ecab05b9a1740
def wf1:_I:=0x1059237b954ba025bc0
def wf2:_I:=0x1b7ea1abbdca13a2e30600
def wf3:_I:=0xfc751124370ba3c87b880
def wf4:_I:=0xd82ee39f60657acf90200
def wf5:_I:=0x319c1a657b345157d0200
def wf6:_I:=0xaa8a4da209fc1d9cdd60
def wf7:_I:=0x83b9df41215b708f7660
def wf8:_I:=0x23f57f7a8b4309e116fe00
def wf9:_I:=0x92b17441aae5131328ee
def wfa:_I:=0xad975a920f25ccba9100
def wfb:_I:=0x688601c1de7e74e1c3900
def wfc:_I:=0x126c029ac55d55c23f3400
def wfd:_I:=0xf972e1af50b97c58fc200
def wfe:_I:=0x31225adf156bdcda34d0e
def wff:_I:=-0x121a6f394cb0abaa843c1e
def wfg:_I:=0x238920b030e4f0f40000
def wfh:_I:=0x15e3da35cc72b2fe72c25
def wfi:_I:=0x5e69ffa7599bb9c797fdb
def wfj:_I:=0x7c2d8b40e71016f9c7ddb
def wfk:_I:=0x59b7f75371d98bd4d7025
def wfl:_I:=0x1157f28e9cbda00129a00
def wfm:_I:=0x2cfe934f2cdcd87b63b6
def wfn:_I:=0x1ecdbb407e5a77176f16
def wfo:_I:=0xb7d01cc27958e20261c25
def wfp:_I:=0xea2ccead38847583c86f
def wfq:_I:=0x2df1ad223f79ec3242bc
def wfr:_I:=0x41a4e9b19b56a484f064
def wfs:_I:=0x9e334df08d35af16d78
def wft:_I:=0x39e2157fadd45b583f24
def wfu:_I:=0xa567d1c080c17022148
def wfv:_I:=0x27fd406f69b72e152de00
def wfw:_I:=0xbac78672c31b534a51dc
def wfx:_I:=0x51471ae73d469156aeb00
def wfy:_I:=0xd3175b3d44216a6cd800
def wfz:_I:=0xb45bbb17bd8fe6b2fb600
def wfA:_I:=0x5c3824d608f882001d10
def wfB:_I:=0x47e77ba61827835833fc00
def wfC:_I:=0x106459b540e37c08b0ac00
def wfD:_I:=0x4793ed45c4d1d8a91a3e2b
def wfE:_I:=0x16aae76ba212d2ede35400
def wfF:_I:=0xae4c505365bc8d25e2f0
def wfG:_I:=0x989925bdf55724153ea20
def wfH:_I:=0x9997b861e56db755d0200
def wfI:_I:=0x14dd0e69d3a7ebd340000
def wfJ:_I:=0x3e383d498c8b8a3eb9100
def wfK:_I:=0xd1295c539b6fe4a95c000
def wfL:_I:=0x1508dd4363f816a151b00
def wfM:_I:=0xe4ce32b44ae45baf21d00
def wfN:_I:=0xa50a6de64f32127436600
def wfO:_I:=0xada6407f097d1208bd6c
def wfP:_I:=-0x7afae5a6632d478
def wfQ:_I:=0xb579a3b8aefc00
def wfR:_I:=0x2515f307308e8800
def wfS:_I:=72780319489563904
def wfT:_I:=0x5d144b3023fbc0
def wfU:_I:=88130003176507456
def wfV:_I:=0x172362854a1d5300
def wfW:_I:=0x376ea4e05bca5e00
def wfX:_I:=0x4d77d4fdc6d5ee00
def wfY:_I:=0x22b2d72237637800
def wfZ:_I:=0x2da0fa118d2f09ab
def wg0:_I:=0x5f32196cf379100
def wg1:_I:=0x1c10006745cd23e00
def wg2:_I:=0x2b54abea47edb28e
def wg3:_I:=0x4a766f61b0c6038a
def wg4:_I:=0x12028d7da113354c
def wg5:_I:=0x47013ef64c4a5c62
def wg6:_I:=0x40750f6075ab7a800
def wg7:_I:=-0x14b2a35a4dbab849e
def wg8:_I:=0x91045e6601a0f00
def wg9:_I:=0x22825ec0c2c35900
def wga:_I:=0xdc942e2c65b1f00
def wgb:_I:=0x1198a2e54a731d00
def wgc:_I:=0x43b9c799efaa00
def wgd:_I:=0x7d18f1640110a800
def wge:_I:=0x4b3e7d14959325000
def wgf:_I:=0xde2a3ea137edc400
def wgg:_I:=0x12a3485b9e976dd00
def wgh:_I:=0x16b1b5c1b77dfb800
def wgi:_I:=0xbe6a1e8c407b2a00
def wgj:_I:=0x28577b5bf22754900
def wgk:_I:=0x514984a1acd824e00
def wgl:_I:=0x49933aa75227a6800
def wgm:_I:=0x12eb4cfd5b6d75b00
def wgn:_I:=0x17cd43d1880f65400
def wgo:_I:=0x1e68f8650cecfe00
def wgp:_I:=0x5d9ec18a0e4c7b00
def wgq:_I:=0x2bfc819aac1754d00
def wgr:_I:=0x854c8bfa54c1dc00
def wgs:_I:=0x9ed08a67ca149fc0
def wgt:_I:=0xd9dd3743ae530800
def wgu:_I:=0x723fabedc049e600
def wgv:_I:=0x3cedb5970df24800
def wgw:_I:=0x20261509ba96600
def wgx:_I:=91463591338692608
def wgy:_I:=0xc8901004183c36d
def wgz:_I:=0x5dc8fa17da2fac93
def wgA:_I:=0x7014452c23e0b893
def wgB:_I:=0x329bf2f2d1527b6d
def wgC:_I:=0x2db7bbe00ffc126
def wgD:_I:=0x1676a27ecb69dd6
def wgE:_I:=0x3e071235b105236d
def wgF:_I:=0x723a1f491446247
def wgG:_I:=96071060442832412
def wgH:_I:=0x24a8955b6ab8214
def wgI:_I:=0x8ddcf80cd54498
def wgJ:_I:=0x11eadc0c6655d400
def wgK:_I:=0x661ba7ae2590a3c
def wgL:_I:=0x9a03993a87b2000
def wgM:_I:=0x1d0c6dc4c1e8f000
def wgN:_I:=0x51fb44b040df5600
def wgO:_I:=0x56abd0baf4e86700
def wgP:_I:=0x84acafbce169437f
def wgQ:_I:=0x21e403fd519fc13000
def wgR:_I:=0x17a19eb92bfa9d4400
def wgS:_I:=0xbb6c01634e4550800
def wgT:_I:=0x1fbe3b59c35967d779
def wgU:_I:=0xb16c2fd78c4d95000
def wgV:_I:=0x2147635ba395e100
def wgW:_I:=0x31f874b0ba6398400
def wgX:_I:=0x1b804ff89a9422800
def wgY:_I:=0x7dfe1362531d7d56
def wgZ:_I:=0xd883b223ee4f8462
def wh0:_I:=0x345e1190bcb9d21c
def wh1:_I:=0xce75d6950536bdda
def wh2:_I:=0x167824b81fcf75c00
def wh3:_I:=0xec26f9c9e5d17a600
def wh4:_I:=0xf7e5dcc5af79600
def wh5:_I:=0x7672822219b1000
def wh6:_I:=0x43acc01068b8800
def wh7:_I:=0x1a125f9dad1a136d
def wh8:_I:=0x3cf60028417fe00
def wh9:_I:=0x2389eccc3a17c600
def wha:_I:=0x4e371ed9074e3a47
def whb:_I:=0x3e1868a46230c00
def whc:_I:=0xcf7f0fe4f649e00
def whd:_I:=0xbf7d12691b4ef600
def whe:_I:=0x5d4951fed900bc00
def whf:_I:=0xf48d7271dd4b75a
def whg:_I:=-0x21b1f3be311ecc1
def whh:_I:=0x398f95b549b37200f2c00
def whi:_I:=0x6362a198c2cc5daad3200
def whj:_I:=0x303ad5948af7b1412f800
def whk:_I:=0x707da456bb36dafb1da00
def whl:_I:=0x87d54b6dbeafe569ea800
def whm:_I:=0xaefd6a865da86ad90200
def whn:_I:=0x1718208170806ac5bfe00
def who:_I:=-0x1c025dc7d88ed663aa0d4
def whp:_I:=0x5bb8246308a77e614d600
def whq:_I:=0x73006db7cbd7e646c6600
def whr:_I:=0x42c5982340e0350596e00
def whs:_I:=-0x6707bee2d2a49e5eb2afc
def wht:_I:=0xcdb8edf9f36ec7fb4400
def whu:_I:=0x3ceca3201ae080631800
def whv:_I:=0x1d0b8283620cef8be4c0
def whw:_I:=0x38ac35fa18b68e722240
def whx:_I:=0x59e13672a74a5a2da2500
def why:_I:=0x962ff38cfb939a566b47e
def whz:_I:=0x1b241d6a6135eb88cc000
def whA:_I:=0x4559a02223a1656200800
def whB:_I:=0x7fee815a5a332bcc4dba0
def whC:_I:=0xfd61f2f8d9d58def778ee
def whD:_I:=0x5cbfcae77aa5ec64eca8c
def whE:_I:=0xd82f3cac12cabd575edac
def whF:_I:=0x4d02d34c0bcd838e72c9
def whG:_I:=0xd9a47a6e99b45de6fdc600
def whH:_I:=-0x4642514c276d00f9e347d4
def whI:_I:=0x67e945d76728ad1877200
def whJ:_I:=0x161c5a09c88f130dbe400
def whK:_I:=0x2b8a4829273ff28d40000
def whL:_I:=0xcf6bc0d3717210011100
def whM:_I:=0x29e269a5b9618e3334400
def whN:_I:=0x336e3b7e7cdbb1fed100
def whO:_I:=0x22a89aaa6170d4d8ddae2
def whP:_I:=-0x1036b04ca6a30039aa9a6c
def whQ:_I:=0x7e2f9996e1da859c80400
def whR:_I:=0x527b57b80877cd98f560
def whS:_I:=0x2284083a187caee0bc0
def whT:_I:=0x168db9fc5250c237d31840
def whU:_I:=-0x55cc6d6fab9591c92a364
def whV:_I:=0x45961ab7b48854f1be300
def whW:_I:=0xde2b420fdf5c04a6f0800
def whX:_I:=0x9bb9e2c510bfea6992c00
def whY:_I:=0xeaf8d9b7a6ec079d76800
def whZ:_I:=0x13df7e6581d376260eaa00
def wi0:_I:=0x3d9d84bd1f017a651852
def wi1:_I:=-0xb9b62530982d2fcb19156
def wi2:_I:=-0xbd8ffd7c6a1d47716a9a8
def wi3:_I:=0x415699388983e7995a600
def wi4:_I:=0x5388269275e916b3ca800
def wi5:_I:=0xa7400af3ab67237a35078
def wi6:_I:=0x3895c4334b6d2b859388
def wi7:_I:=0x6ca1e0ca0ff8ad87ca000
def wi8:_I:=0x29365199f37481912a200
def wi9:_I:=0xadd9f48599af0640f0d4
def wia:_I:=0x74e9986ab0f8a52082478
def wib:_I:=0xa6828b75a452239ed9e00
def wic:_I:=0x360ae4dda6d7f94c47400
def wid:_I:=0x99a31bdd5ac0238e4800
def wie:_I:=0x50cb170e46243b7a2ce00
def wif:_I:=0x2a25ef9cfe317b3650b400
def wig:_I:=0x5d85b79ca667685b05c00
def wih:_I:=0x1d43615ecb0e7849014e00
def wii:_I:=0x51ab30a101aef34f8f2838
def wij:_I:=0xefefd69d4faacbe693600
def wik:_I:=0x58c45da44f6ae3ff3d9a00
def wil:_I:=0xcbaa08e60432ce0d8e00
def wim:_I:=0x909b8de9dd6cb575c9200
def win:_I:=0x193047a93cf414fbbbe00
def wio:_I:=0xe7950998d9ba53bfb000
def wip:_I:=-0x6ee855546b02a91c5efa
def wiq:_I:=-0x24f81c717900e30974fe
def wir:_I:=0xe9b306e95a88c4192d80
def wis:_I:=0x2f3ca49a9e037de210680
def wit:_I:=0xff9ae2dccc2bec0f0eee
def wiu:_I:=0x13b2474f203b87560f63deb280
def wiv:_I:=0x8b8c0838c77a694bd6c711700
def wiw:_I:=0x206fb857b8c52f4f0d5cd3fa80
def wix:_I:=0x119074d243cf98e9cb25478300
def wiy:_I:=0x3763abc837cb4ff530f14c7600
def wiz:_I:=0x40a3b8e3ac606254187889b302
def wiA:_I:=0x1daab9000611caba93d08e60e80
def wiB:_I:=0x1cd6bc31d61565a7fd9345d7900
def wiC:_I:=0x42b814234ea49cb6f9e9aeab62
def wiD:_I:=0xa28e13523b8dfb0be25fed776
def wiE:_I:=0x2706cf5744e5459ca661ad193a
def wiF:_I:=0x17c7f86887c564b1f8d0a43649
def wiG:_I:=0x3b6768a162bc9cd9563b29da000
def wiH:_I:=-0x11e0cbfcc28bdad991d74ef1b24
def wiI:_I:=0x3599176e88af8068300b497c0
def wiJ:_I:=0x8d3485643810c15024035a900
def wiK:_I:=0x7412e1cb4fb8b7c7d63f69300
def wiL:_I:=0x14e111f1681fb75e49bf8e4b0
def wiM:_I:=0x1742015ecbe9bc374e7682e80
def wiN:_I:=0x751e456fb3dbd916aeeeb3180
def wiO:_I:=0xd1fc540e406b56da1aea58e00
def wiP:_I:=0x35b144158ac4921d5faa39c0
def wiQ:_I:=0x140a4ce111f4a515d440e5640
def wiR:_I:=0x45c6041c63bd34a5eb6388b80
def wiS:_I:=0x224862a22aec4ba72bb63cd080
def wiT:_I:=0x20d8ae84b2049623c247756500
def wiU:_I:=0xf3f61c1868730b9e030ec5c00
def wiV:_I:=0x85c9ca47c88be38751700ce80
def wiW:_I:=-0xa471db1ebb0b318b95f6e966c
def wiX:_I:=0x15f9ce4321012a348e7d33166c
def wiY:_I:=0x1ab023f9edd1d17a91e8b0b6ac
def wiZ:_I:=0x137a550a560afe2b04170a91c0c
def wj0:_I:=0x41106f0af18f18cd28a4e00afc
def wj1:_I:=0x46c4398ebf1fd3c1dfe013200
def wj2:_I:=0x48a483e463635214151d9e5700
def wj3:_I:=0x1539eac97821a49033627d300
def wj4:_I:=0x1befd8470bcb246521a0667500
def wj5:_I:=-0x2437b11e6e098efe00c28ed64
def wj6:_I:=0x7c2532fe672c8f012cc019962
def wj7:_I:=0x198cb8fc6c2b51d1c6c5df5d00
def wj8:_I:=0x815e79024862ce242bbe9212c
def wj9:_I:=0xcd9bca746ce6991c55b50fd00
def wja:_I:=0x213716ef8c85cc5f0738785300
def wjb:_I:=0x2a56486f5ad008eeb5106b224
def wjc:_I:=0x17eb6ffacb63a240770293485a
def wjd:_I:=-0x14d9caf87623a19074056f3d00
def wje:_I:=0x67308b50cbf66647f7e959580
def wjf:_I:=0xce6116a197eccc8fefd2b2b00
def wjg:_I:=0xbaf5dfd72c11fc99678422780
def wjh:_I:=0x1f1f825adf97e2910df1203452
def wji:_I:=0x14a59c7ed0ba2e19a99fb40780
def wjj:_I:=0xd300ed6c2a68e2c8c01f0a400
def wjk:_I:=0x4ab6f6172b7d34bb5c281e27c
def wjl:_I:=0x900396a21dea4fb78d44808b00
def wjm:_I:=0x2eaafb9689d5888bd5e780b300
def wjn:_I:=0x27feb69df6f86147281b74c800
def wjo:_I:=0x5f10b005d54ab213c62c134f00
def wjp:_I:=-0x1dd00979d41cafe0872ce11d00
def wjq:_I:=0x1fb03aac9c6e3b5becb95bc500
def wjr:_I:=0x310bff5d9b89ff31344003f452
def wjs:_I:=0x5175692116dd8b3507749d580
def wjt:_I:=-0x75344c10b006366da29bbb224
def wju:_I:=0x99d4a3d5e708276fe56c659cf4
def wjv:_I:=0x279b5d82ab0e729f0bf49f2344
def wjw:_I:=-0x4f8e6d66fb8a51a2944595c8a
def wjx:_I:=-0x3c13839eced53ce8a22c468424
def wjy:_I:=0x68e8e10ffd8f3450025d349900
def wjz:_I:=0x85e05acba134aa81a5b1ad216
def wjA:_I:=0x4620ad08721a0e92906410498
def wjB:_I:=0x4ae7371614c08f4059f8e16f8
def wjC:_I:=0x249b1f19dd2bd06df8e3d7a68
def wjD:_I:=0x12e1073b2546d0a92fc0ac88f8
def wjE:_I:=0x41b14ee7afe50894a74c7cb88
def wjF:_I:=0x39a2890783a1758b9ed52711c
def wjG:_I:=0x13362dad2be07c83df9c625b4
def wjH:_I:=0x2f005f4f25e41adb22cb3c5e84
def wjI:_I:=0xa82a09917e7c970c5e55458f8
def wjJ:_I:=0x20151ac434088daeb87e06fd08
def wjK:_I:=0x161262d610ba91f930de3fa27c
def wjL:_I:=0xafdb68cc9f7ba36457e7f52a0
def wjM:_I:=0x65ca9cb48c83ada325c81e0
def wjN:_I:=0xe6e02c628c415ad2b44770dc4
def wjO:_I:=0x2368d2b64b38e122699116d54
def wjP:_I:=0x13cc0cb81c779aa86328e2c548
def wjQ:_I:=0x5a0f096d13d113da741b310a8
def wjR:_I:=0x32e54e5a4641d6d192e40f0
def wjS:_I:=0x11b4695b259c709134c88b6aa
def wjT:_I:=0x2d0784b689e889ed3a0d98854
def wjU:_I:=0x17ecfa088c42c3e2c20eb00c4
def wjV:_I:=0x9dfe8e9a73157545458bdb10e800
def wjW:_I:=0x24f82cbd6bc36c376eadb5f473000
def wjX:_I:=0x13ef37de593698c13cddd3c228800
def wjY:_I:=0x285d79627050a38636edcecf9f100
def wjZ:_I:=0x40020d913469734462effb999ba00
def wk0:_I:=0x4c8d8a0e48df45c02cc9848cb6600
def wk1:_I:=0x2d32c42acc6c8a530a4cfeb2a9c00
def wk2:_I:=0x17e4544041d7ceae6561b50004900
def wk3:_I:=0x3d085cd1fe8e0420cbccac42bb80
def wk4:_I:=0x17ab811d2352382fd306b7e2a060
def wk5:_I:=0x1a5517c46883938b8b974f2d7c00
def wk6:_I:=0x2e68790e56663c47712bfc658200
def wk7:_I:=0x28fd3715140a3f393e8655c6e6200
def wk8:_I:=0x365b8b5b7d2af11c61e8a1c91800
def wk9:_I:=0x1bb79575b50638d3240f0df946200
def wka:_I:=0xa0889856754b244d35a2e0361800
def wkb:_I:=0x14f8992d38bbce81ae3826b08700
def wkc:_I:=0x7497944a9affc5d3244dec31a5b00
def wkd:_I:=0x592aa11854c3e4a86b668eab900
def wke:_I:=0x122f44247615af5c6adcf23b2a80
def wkf:_I:=0x85bff1a47f25d6fca119d601580
def wkg:_I:=0x112db6255a70a5b9390a98c58cce00
def wkh:_I:=0xee7340ebb25473afce6e3e738dc00
def wki:_I:=0x5e67ff0141bc13bcaa82bcba88200
def wkj:_I:=0xb7f08866ad75271879f5ee27e80
def wkk:_I:=0x5ce17e0db4f68d289fd4f11472600
def wkl:_I:=0x29cd5a733dab8dd467e1baabeee00
def wkm:_I:=0x924f33109572fc442122f67a8600
def wkn:_I:=0xcf46067debd50851c746728fa00
def wko:_I:=0x382c587a5e18b825e42563969ec00
def wkp:_I:=0x30702b42ed2d9107751d5e92bee00
def wkq:_I:=-0xbabd0495c9fd5ad3cde8d4257170
def wkr:_I:=0x18f171e8bba3dc135755d50ff7170
def wks:_I:=0x1e49600078d19b98d6f0fddbd2f70
def wkt:_I:=0x75f183d97887b41b34a86b9a7bd50
def wku:_I:=0x49de5e87669dfbfbdb682020f0030
def wkv:_I:=0x1718e6a98d275852bb429ca8b5000
def wkw:_I:=0x503d1432580ccae2e48e35ef5000
def wkx:_I:=0xc219e12e2e620798fd5884b1b400
def wky:_I:=0x6b0c8b050fa33dcc653c6e3c0b600
def wkz:_I:=-0xab698496b08862c99c964e4ca6f0
def wkA:_I:=0x8a46aa42f5fd0693e5f7375cee1e
def wkB:_I:=0x31bd0bb31fe6051be646d5f2e7a53
def wkC:_I:=0x28fcee9e35ef6b67b038bbf094800
def wkD:_I:=0x90493d56c93a6d396ca04e7e5a53
def wkE:_I:=0x331c12db859d2747b5d4036bcdad
def wkF:_I:=0xe929f8cd107117b6e584d5477800
def wkG:_I:=0x31a99fd161cd42f4abf2328c4f600
def wkH:_I:=0x3016ddaa112e066239790b3125d0
def wkI:_I:=0x90ad42604cc467dd3e1ccf8ac4b2
def wkJ:_I:=0x2461d72f89bc9daa033ffecf4c840
def wkK:_I:=-0x1adaa7de45f4628ba8ba31e825d0
def wkL:_I:=0xa5a2adef38ccb86b7725f1011b000
def wkM:_I:=0x25a67388fc0ab56b7ebdd0870f41e
def wkN:_I:=-0x18d563dac328f180a59eb07af2040
def wkO:_I:=0x14f9e60dc1a9359bbe3dda52d05c0
def wkP:_I:=0x462a40a07ead41e45ff07595fb90
def wkQ:_I:=0x722d1def0feef652b4da5b4d9a40
def wkR:_I:=0x34eecce0d83fd79061a41629a4800
def wkS:_I:=0x300befcb0bdebdc2266953c9d2800
def wkT:_I:=0x1159cd8069d5751b4bb0ba3a42a53
def wkU:_I:=0x27060f0265929333a7d1bf9f75000
def wkV:_I:=0x113360d6ffbdb6ce2b45406fdf000
def wkW:_I:=0x3b280a52f166614c1d30ded22430
def wkX:_I:=0x3a2f6876195a094d64b5951afc00
def wkY:_I:=0x5c639aa6349d614aed0a72a2d400
def wkZ:_I:=-0x8507b4d93e1495bc7c74705525d0
def wl0:_I:=0xae9a1d5d217b04876358d36fc1a10
def wl1:_I:=0x2cf7aa139d2285d44a751da13d450
def wl2:_I:=-0x682b56b0fc2aa63c6346288eaa4b
def wl3:_I:=-0x44e792c57200f3d6ca76573b54c61
def wl4:_I:=-0x3e806736fdb3308aa1f6e522662d
def wl5:_I:=0xb7b7c355a0734410041faa4adb000
def wl6:_I:=0xa11fef35a3ba4f45f45d2b70e2e0
def wl7:_I:=0x1e0e09a5c66851c76bbca9fb8680
def wl8:_I:=0x625b710c2d3a9fc00e1fec657f80
def wl9:_I:=0x35b54fbc8be8c517517463d04ba0
def wla:_I:=0x1c773c48550a39ab67d3349118a6e
def wlb:_I:=0x4f454670cb1a27a0edbb3825bc58
def wlc:_I:=0x54df357f7a641ae8ae8fea5acc48
def wld:_I:=0x297b4271005995d77c0067ed1058
def wle:_I:=0x216aab44aa4e66af74747ead56c48
def wlf:_I:=0x4a830259eaf9fd35c0e0e66d4d38
def wlg:_I:=0x2a17d65af2af77560a354a99b4594
def wlh:_I:=-0x2d2f83449f0ecb9e4abef5718928
def wli:_I:=0x4a6050cf4b58bf3a7a40cdd2f5790
def wlj:_I:=0xc9ccd8bc0819cfb4911963949b0
def wlk:_I:=0x56ae00bb4bd3887b95ff5ff7d6b2c
def wll:_I:=0x89e258630b354106921a4ef69bfc
def wlm:_I:=0x66f497f8925b837f38b1fdeaae898
def wln:_I:=0x12f99d0a464fadfb73934f4421a58
def wlo:_I:=0x64e66c5e040ce7da488cb1ca4d8
def wlp:_I:=0x44f12c31859aa083490d277b4dfe
def wlq:_I:=0x97cce852327d6fdb9c9a7a210d2c
def wlr:_I:=0x52ba4d3ab718d7eabbbcd4684268
def wls:_I:=0x2175149eb4b559c97f00
def wlt:_I:=0x2474019c51227ccbb3400
def wlu:_I:=0x13f6f3bfc144232b6de00
def wlv:_I:=0x2481639bab99735252200
def wlw:_I:=0x72eb8b8d5202d87e97180
def wlx:_I:=0xf648ee8a3648b9a45d0
def wly:_I:=0x3e91e45b00a7c1e799a4b
def wlz:_I:=0x233aa4b1ae612d025c8d00
def wlA:_I:=0x33d4e4bd6c1710e9a82f00
def wlB:_I:=0x1f8e4d5ce472892364d100
def wlC:_I:=0x5d52e7ad90efa7c6178de
def wlD:_I:=0x8556fab0c387fe2e084b2
def wlE:_I:=0x1415836509ed50ba665bc
def wlF:_I:=0x75933bab5917598b40412
def wlG:_I:=0x14ffae20f0588ebc539a4
def wlH:_I:=0x70c8b83f332e9ebe6a0000
def wlI:_I:=-0x253f0e84ac6429d7dd646e
def wlJ:_I:=0x7e392b1e031cb11bba40
def wlK:_I:=0x13d330c5121fa40879100
def wlL:_I:=0x4712416061c9e1e8000
def wlM:_I:=0x259a4356c1f3a232c5d0
def wlN:_I:=0x4712416061c9e1e80000
def wlO:_I:=0x39a203552a1fb00324f00
def wlP:_I:=0x744fcfc44046b2e4d7600
def wlQ:_I:=0xa96b85e2b6f18f00e2f9
def wlR:_I:=0x5f63b6105e12f00664f00
def wlS:_I:=0x120f315fe79be701370000
def wlT:_I:=0x9e88c90e79e404ba58a00
def wlU:_I:=0xe1c9a33b6fbb79bcf0000
def wlV:_I:=0x8c5814b610fb80808c500
def wlW:_I:=0xfcb1383c5d1e93146f0a
def wlX:_I:=0x1690b0550d65c88db2a26
def wlY:_I:=0x3661a2cab08a742fda14
def wlZ:_I:=0x13e5b763e3c0ff6655b46
def wm0:_I:=0x7768059887f2261d80100
def wm1:_I:=0x38dbb01a2c427e8bb70c
def wm2:_I:=0x1316270ea242f76b0e0000
def wm3:_I:=-0x64d9ffed257d7d1d2c23a
def wm4:_I:=0x1b449615ecaa2bf8e8c0
def wm5:_I:=0xbf60d66ca2cb5223a8100
def wm6:_I:=0xb98a976f2a16b9a148d00
def wm7:_I:=-0x89865cfd9036c1e1f65f2
def wm8:_I:=-0x89349f4c264c47c139b32
def wm9:_I:=0x1d06d9f399b9a196ba300
def wma:_I:=0x1d3952c631c3cfb193400
def wmb:_I:=0x39472c31f687531fee00
def wmc:_I:=0x38d33668e6b3e6940700
def wmd:_I:=-0x751483aed77b9f9d28ee
def wme:_I:=0x20ee77d04856dc23dd980
def wmf:_I:=0x5ced1a975f8f426b6f00
def wmg:_I:=0x8979285ab4f2622e6f1e00
def wmh:_I:=0x592f1acc67cec7f9dbda00
def wmi:_I:=0x48322edf2824071eec5b9
def wmj:_I:=0x28a6207e3f5c6f02b98f00
def wmk:_I:=0x438ea721ce1fb660dd0a00
def wml:_I:=0x24691e301b491463ea7b00
def wmm:_I:=0xf80c83fb680596b710a00
def wmn:_I:=0x4303ea2ec142fa4ff6d80
def wmo:_I:=0x6bae6dc844c5c195cc68a
def wmp:_I:=0x99da83b844131197936a6
def wmq:_I:=0x172c83eabcaf5d25d8914
def wmr:_I:=0x87a9e2633f69b616d3fc6
def wms:_I:=0x9f3672828b18e7cf087700
def wmt:_I:=0x183ab539b2dc55ecfe00c
def wmu:_I:=0x8222ad353b0e68658e0000
def wmv:_I:=0x67cd7affa44039b21bc00
def wmw:_I:=0x2d16a7645fbdfd09b1580
def wmx:_I:=0x56cbad490792e65d4880
def wmy:_I:=0x2447ab6c82920e6ebaa00
def wmz:_I:=0x3681cd955a947585c2400
def wmA:_I:=0x73a1f8b2b5497738e1900
def wmB:_I:=0x7b282a7d82c359ace0000
def wmC:_I:=0x4118c1f6c5ae2cc5f6600
def wmD:_I:=0x2c43d76ab21fd842520000
def wmE:_I:=0xcebea67f6614140096600
def wmF:_I:=0x4cab0b51ce85e3f7de300
def wmG:_I:=0x12beb634398ddd99ed8100
def wmH:_I:=0xf19c2a9ac5e9fee52600
def wmI:_I:=-0x126c029ac55d55c23f3400
def wmJ:_I:=0x23065794543a93f2d2200
def wmK:_I:=0x2e1b032809457ae140000
def wmL:_I:=0x1ca9a725d11c8086c1900
def wmM:_I:=0x15133cc542cb4ab30de00
def wmN:_I:=0x1584c385b83f5dbe2d850
def wmO:_I:=0x22db1e1e4d2d9ca0b7800
def wmP:_I:=0x162f85cac452723aade00
def wmQ:_I:=0x5d63c339618da9a528ee
def wmR:_I:=0x5e78909b1188a7fd7c300
def wmS:_I:=0xa05de11193cda2757ce00
def wmT:_I:=0x1d55d6644feb180bc9a00
def wmU:_I:=0x707c219ec028ec2973000
def wmV:_I:=0x245dd68469da459d36f00
def wmW:_I:=0x3de197dbb303383c090d00
def wmX:_I:=0x257bede0fd885e43085600
def wmY:_I:=0x3c3693f3bfb0c9c54aac00
def wmZ:_I:=0x7e92ae74de50f2c55534b9
def wn0:_I:=0x500dc1e640f5793afabb00
def wn1:_I:=0x15e5502736f5300c817400
def wn2:_I:=0x335eed6e4e26cd5920c6f
def wn3:_I:=-0x117c2176037df26970c500
def wn4:_I:=0x5b1febedeb407298b2200
def wn5:_I:=0xd2a0be2693b44e8aa500
def wn6:_I:=0x17f1ac009f2fad0464400
def wn7:_I:=-0x1b8145cc500af39397aca
def wn8:_I:=0xdccfc19a82cf569dd65f2
def wn9:_I:=0x128ddbf1843578f687480
def wna:_I:=0x956c205beea6f8156d580
def wnb:_I:=0x563d00f1afa340ddcf80
def wnc:_I:=0x63a808f89227a73604580
def wnd:_I:=0x52489c4b676bac4cce400
def wne:_I:=0x12e3e461c85568875d048
def wnf:_I:=0x1f23ef245669f9861ddb8
def wng:_I:=0xac8ff6210eefea21abfc
def wnh:_I:=0x714c2dd8f63eff318cca
def wni:_I:=0x520034e6b4d89845f6b8
def wnj:_I:=0x86bffd0ddf784f07ff78
def wnk:_I:=0x1c530b763d8fbfcc63328
def wnl:_I:=0x1f30e00c8e5278f2593ca
def wnm:_I:=0xcbac315a3c1d880fa469
def wnn:_I:=0x6795cc120d4c0776b34c
def wno:_I:=-0x292b3d18cc4ac42bfaa7c
def wnp:_I:=0xb4edf4da00140e512f400
def wnq:_I:=0x2cb2ec3a2d09ae1f5b900
def wnr:_I:=0xa5fc11a7a6955f8a2a00
def wns:_I:=0xb7283cc9fd54ca4c5ae00
def wnt:_I:=0xcc962ae95c05a9cbdca00
def wnu:_I:=0xe95b11e05529c46886f00
def wnv:_I:=0x1c561afd0c5b47391120
def wnw:_I:=0x651aecddf67285b6b0aa00
def wnx:_I:=0x103fcc791c7111b456380
def wny:_I:=0x54be45e476c34d3237c00
def wnz:_I:=0xe85c141b10677c5f2600
def wnA:_I:=0x4731f73bc9bd063814a0
def wnB:_I:=0x1cafa4d0e53b87ec61c00
def wnC:_I:=0x463ad88169adfc5877c00
def wnD:_I:=0xcfd28baece515a30ee40
def wnE:_I:=0x31549dc9a1f91fc926c0
def wnF:_I:=0x18aa4ee4d0fc8fe49360
def wnG:_I:=0xee347d30cf4fd71515400
def wnH:_I:=0x90e6aa3ff4441c2e5f1b00
def wnI:_I:=0x2ca9d77926def853f3fc00
def wnJ:_I:=0x3b29e128ff7e3a75b7e980
def wnK:_I:=0x135d01acec089fb29880
def wnL:_I:=0x425ab6d08ebade4b6e80
def wnM:_I:=0x540a5cec8267245ed6b00
def wnN:_I:=0x2d00740ead403bbef6e00
def wnO:_I:=0x13dee8eae4c188b9a0700
def wnP:_I:=0xc43a86585569f996fd00
def wnQ:_I:=0x939d0b6840b1328945fe0
def wnR:_I:=0xc552772687e47f249b00
def wnS:_I:=0x16036a9803da7909ceba000
def wnT:_I:=0x6dbeddaf46797d68623e00
def wnU:_I:=0xd7f6bee12c92ac3223000
def wnV:_I:=0xad4b0553e734283c5466a
def wnW:_I:=0x1354e88f21fc142fd982800
def wnX:_I:=0x1713f61017af17194f6400
def wnY:_I:=0x3e3d091d3fe261cf2cfa80
def wnZ:_I:=0x3ddc81ca0659da32b8080
def wo0:_I:=0x1245d536de7a7a3c589f3a
def wo1:_I:=0x6b04af0b175cfd11fd604
def wo2:_I:=0xf97194c68bd63ceea8864
def wo3:_I:=0xbe1a62d3f3165a9599a000
def wo4:_I:=0x58dbe01cab2835559823
def wo5:_I:=0xfb203e7f9da8bb1e388200
def wo6:_I:=-0x4d36d52b80878aa49dfd1c
def wo7:_I:=0x16711ed4678ed54a091100
def wo8:_I:=0x89aeb153a29f8a3bfb780
def wo9:_I:=0x4b89efbddbd181e2c5960
def woa:_I:=0x2194915cb85a62c50e00
def wob:_I:=0x18df615d4126b80d93e00
def woc:_I:=0xda75243f4ed6b1ec223c0
def wod:_I:=0x3f32016899a56ad967000
def woe:_I:=0xc7a9897a2766674802800
def wof:_I:=0x573f281ad517940d94900
def wog:_I:=0x32567288fa6e7e59b2c00
def woh:_I:=0x1459cddd8decfa087be00
def woi:_I:=0xc4925730fd494de94600
def woj:_I:=0x9e7dede52c583a67c7800
def wok:_I:=0xd4dbcd7639e330950ab0
def wol:_I:=0x1830ffbc8ef7c4089fb000
def wom:_I:=0x74d98374ad44620c96c00
def won:_I:=0x148a33a0e98da0f83afa00
def woo:_I:=0x3bed3e7cd2e48caf98a00
def wop:_I:=-0x810553eda5296ad8a9000
def woq:_I:=-0x6946fa879ddf6e4284d4
def wor:_I:=0x14d0516eb48a4473db3c00
def wos:_I:=0x72eb7509fdd07701c6f600
def wot:_I:=0xf19c3c898400d87d7f7658
def wou:_I:=0x476da4572cfb41eab01800
def wov:_I:=0x80753e5fb9b83a23bb800
def wow:_I:=0x82ca9b795625641ff700
def wox:_I:=0x1743d42b7c603b29c0a00
def woy:_I:=0x679f3bd0dcdbd9db27600
def woz:_I:=0x330ad9d4f6b53c2d35500
def woA:_I:=0x3603f4e7459134709d678
def woB:_I:=0x19ce2183965654a782100
def woC:_I:=0x2ade301d6152e5eb35e00
def woD:_I:=0x394b100ecb83b89d39800
def woE:_I:=-0xa0b0b1006aa6078aba800
def woF:_I:=0xac367b7d2c34249b8400
def woG:_I:=-0x5407195789ac832afe27c
def woH:_I:=0xfc154c069d058980fa774
def woI:_I:=0x61ca998b2672738487774
def woJ:_I:=0xc1ec81d3659a4b8297400
def woK:_I:=0x1e3a8866422af7b95a1400
def woL:_I:=0x1cc40d61e79363de256600
def woM:_I:=0x1e3cf52284d34150be2838
def woN:_I:=0x24f5ec3f456418ff24a800
def woO:_I:=0x7fca8cde5c6ce681d7000
def woP:_I:=0x8cce05ab266b0764fdc00
def woQ:_I:=0x65ad056684ea02a2d000
def woR:_I:=0x2ae38b8701cbdc84829e0
def woS:_I:=0x24887432342132cf13e54
def woT:_I:=0x3fe6b8b7330afb03c3bb8
def woU:_I:=0x2a6113346c29081cfb728
def woV:_I:=0x13f49b43156d4c8df9008
def woW:_I:=0xdfa4c8024f7fe4ac6bc8
def woX:_I:=0xaa82ca7626fcb8037d8b8
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rmV,rmW],[1,1]⟩]
theorem QA:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,r8e,rea],[1,4,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r76,r1o,ra],[1,1,2]⟩,⟨[r2,rgP,r5y],[2,1,1]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem QN:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩]
theorem Q3:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r75,r95,riD,rch,rcV,rfS,riE],[10,-6,10,2,12,-6,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩]
theorem Q03:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩,⟨[rkX,r4D,r48,r3,r1r,rkY,r2O,r7f,rkZ],[20,-4,24,56,4,8,8,8,-1]⟩,⟨[r44,r8,r7,rg,rb8,rhS,rpG,rk3,rkT],[-4,56,4,8,8,24,20,8,-1]⟩]
theorem QM:WidePrice73.allOkay73 8 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r5m,rck,reg,r7q,rfX,r3,rfY,r9z,ra,rfZ],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[r2m,r2,r9g,rz1,rg1,rtu,r7,rtm,rz2,rcV],[2,14,-6,6,6,6,2,1,16,12]⟩,⟨[r2,r4D,r48,r3,r1r,rbo,reU,r7f,r7q,reV],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,reY,r9z,reZ,rf0],[16,6,-6,2,6,14,2,12,6,1]⟩,⟨[r2m,r2,rcV,rbJ,r9f,r7,rc6,rmX,rmY,rmZ],[8,56,8,20,24,8,4,-4,24,-1]⟩,⟨[r2m,rpC,r2,rj,rbE,r7,rhj,rpD,r27,rpE],[2,10,14,10,12,2,6,-6,6,1]⟩,⟨[r2,r4D,r48,r1r,rbo,r7f,r7q,reU,r3,reV],[2,-6,6,6,2,12,10,10,14,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,r9z,reZ,reY,rf0],[16,6,-6,2,6,14,12,6,2,1]⟩,⟨[r9N,r2O,rf7,ra3,riI,rf8,rl0,r43,riJ,rl1],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem QI:WidePrice73.allOkay73 9 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2E,r0F,r3M,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r1b,r0],[1,w4l,w5E,w8T,wr,w3e,wg,w2q,ws,w0u,w5,wb,wc,wd,wD]⟩,⟨[r2E,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w4l,w8U,wr,w7W,wg,w8V,ws,wD,w8W,w5,wb,wc,wd,w0N]⟩,⟨[r2E,r0F,r3M,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r0B,r0],[1,w4l,w5E,w8T,wr,w3e,wg,w2q,ws,w0u,w5,wb,wc,wd,wD]⟩,⟨[r2E,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r0B],[1,w4l,w8U,wr,w7W,wg,w8V,ws,wD,w8W,w0N,w5,wb,wc,wd]⟩,⟨[r2E,r0F,r3M,r2,r6,r7,r1,rc,r5,ry,ro,rh,r19,r1b,r0],[1,w4l,w5E,w8T,wr,w3e,wg,w2q,ws,w0u,w5,wb,wc,wd,wD]⟩,⟨[r2E,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r19,r1b],[1,w4l,w8U,wr,w7W,wg,w8V,ws,wD,w8W,w0N,w5,wb,wc,wd]⟩,⟨[r2E,r0F,r3M,r2,r6,r7,r1,rc,r5,ry,ro,rh,r19,r0B,r0],[1,w4l,w5E,w8T,wr,w3e,wg,w2q,ws,w0u,w5,wb,wc,wd,wD]⟩,⟨[r2E,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r19,r0B],[1,w4l,w8U,wr,w7W,wg,w8V,ws,wD,w8W,w0N,w5,wb,wc,wd]⟩,⟨[r2E,rk,r0n,r1,r2,r0b,r5,ri,rb,rv,r1V,r0p,r0J,r0y,r0,r5I],[3,w7X,w1F,wH,w7Y,w7Z,w0F,w80,w0j,wv,wm,ww,w3e,wx,w1g,w8X]⟩,⟨[r2E,rk,r0n,r1,r2,r0b,r5,ri,rb,rv,r1V,r0p,r0J,r0B,r0,r5I],[3,w7X,w1F,wH,w7Y,w7Z,w0F,w80,w0j,wv,wm,ww,w3e,wx,w1g,w8X]⟩,⟨[r2E,rk,r0n,r1,r2,r0b,r5,ri,rb,rv,r1V,r19,r0J,r0y,r0,r5I],[3,w7X,w1F,wH,w7Y,w7Z,w0F,w80,w0j,wv,wm,ww,w3e,wx,w1g,w8X]⟩,⟨[r2E,rk,r0n,r1,r2,r0b,r5,ri,rb,rv,r1V,r19,r0J,r0B,r0,r5I],[3,w7X,w1F,wH,w7Y,w7Z,w0F,w80,w0j,wv,wm,ww,w3e,wx,w1g,w8X]⟩,⟨[r2E,rk,r0n,r1,r2,r0b,r5,ri,rb,rv,r1V,rci,r0J,rhe,r0,r8g],[3,w7X,w1F,wH,w7Y,w7Z,w0F,w80,w0j,wv,wm,ww,w3e,wx,w1g,0xaf4348dcb1a42fa0f316fa5c0]⟩]
theorem Qz:WidePrice73.allOkay73 16 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r2E,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,rv,rL,rD,rA,rz],[3,w3f,w3g,w0O,w3h,w3i,wH,w08,w3j,w3k,w3l,w0O,wv,wm,ww,wx,w4m]⟩,⟨[r2E,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,rD,r0B,rz],[3,w3g,w0O,w3h,w3i,wH,w08,w3j,w3k,w3l,w0O,w3f,wv,wm,ww,wx,w4m]⟩,⟨[r2E,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,r19,rA,rz],[3,w3g,w0O,w3h,w3i,wH,w08,w3j,w3k,w3l,w0O,w3f,wv,wm,ww,wx,w4m]⟩,⟨[r2E,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rv,rL,r19,r0B,rz],[3,w3g,w0O,w3h,w3i,wH,w08,w3j,w3k,w3l,w0O,w3f,wv,wm,ww,wx,w4m]⟩,⟨[r2E,r14,ru,r0I,r12,r01,r1,r3n,r6,r7,r8,rv,rL,rD,rb,rA,rz],[3,w3f,w3g,w3i,w3h,w0O,wH,w3k,w3j,w3l,w0O,wv,wm,ww,w08,wx,w4m]⟩,⟨[r2E,ru,r0I,r12,r01,r1,r3n,r6,r7,r8,r14,rv,rL,rD,rb,r0B,rz],[3,w3g,w3i,w3h,w0O,wH,w3k,w3j,w3l,w0O,w3f,wv,wm,ww,w08,wx,w4m]⟩,⟨[r2E,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,rL,rD,rr,rA,r0,rz],[3,ws,w4n,w8Y,w3L,w8Z,wH,w4o,w2R,w2d,wv,wm,ww,w90,wx,w08,w6K]⟩,⟨[r2E,rn,rk,rx,rj,r1,r1H,r4,r9,r0t,rv,rL,rD,rr,r0B,r0,rz],[3,w4n,w8Y,w3L,w8Z,wH,w4o,w2R,w2d,ws,wv,wm,ww,w90,wx,w08,w6K]⟩,⟨[r2E,r0t,r0j,rk,r3,r1,r2,r1H,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[3,ws,w91,w92,w93,wH,w94,w4o,w1F,w0j,wv,wm,ww,w4n,wx,w08,w6K]⟩,⟨[r2E,r0j,rk,r3,r1,r2,r1H,ri,r4,r0t,rv,rL,rD,r0r,r0B,r0,rz],[3,w91,w92,w93,wH,w94,w4o,w1F,w0j,ws,wv,wm,ww,w4n,wx,w08,w6K]⟩,⟨[r2E,r2x,rc,r7,r6,r1,ru,r0S,r4,rg,rv,rL,rD,rK,rA,r0,rz],[1,w19,0xc880f3df7e7455ae517aaac80,0x1d105aa85b23eff55e3b6b600,0xacb389113180bcb001fc54b80,wg,0xe6b2e3bdd3b216bffff7a6a80,0x142279881409b6cb03dfd5a80,w0u,0xa752dbee100dc130b42c07c00,w5,wb,wc,w2K,wd,wD,w1k]⟩,⟨[r2E,r1x,r6,re,r1,ru,r8,r3,r4,r9,rv,rL,rD,rn,rA,r0,rz],[1,w19,wiu,w2K,wg,0x8086eaed298dcba51375bb880,w5F,0x98806237136bc2f79edebca80,w14,w10,w5,wb,wc,w15,wd,wD,w1k]⟩,⟨[r2E,r7K,rg,re,r1,rc,rn,r1a,r4,r6,rv,rL,rD,r3,rA,r0,rz],[15,0x402015b2f60fb3d22df5d7ac0,0xcbebf8d1257d82752604d0a100,0x1769edff9ec549e4d0003e400,w4p,0xd38009f281c55eff2af0c4ca00,0x7c0631403b815f6f18a2ee7700,0x6100db449d316d4d0bcc3540,w6L,0x50281b1fb393a0c6b9734d9700,w3M,w3N,w3O,0x33722741e4359b32641b950900,w3P,w4q,-0x4202f12f1d18145e69425e901c]⟩,⟨[r2E,r3u,re,r7,rc,r4,r1,r6,r3,r0S,r9,rv,rL,rD,rA,r0,rz],[1,w19,w2K,0xd1b5948702fcf2d963604cb00,w3Q,0xa082c05693cf4c1901450ba80,wg,w81,0xd2906a35bfa85ff4fc17d1000,w3R,0x2eee220873f90e6fb03c18180,w5,wb,wc,wd,wD,w1k]⟩,⟨[r2E,r1k,re,rg,r1,r3,r6,r7,rc,r4,rv,rL,rD,rn,rA,r0,rz],[3,w6M,w4r,wiv,wH,0x1d3eb96b054929c594ca6b4000,w82,w82,w3L,w0j,wv,wm,ww,w95,wx,w08,w3S]⟩,⟨[r2E,r1y,r4,rn,r6,r7,r1,r3,rg,re,rv,rL,rD,rc,rA,r0,rz],[3,w96,w0j,w15,wbL,0x3bcac0d76ddc3df97796264100,wH,0x231811b39ff165537f594d8000,wiv,w4r,wv,wm,ww,w3L,wx,w08,w3S]⟩,⟨[r2E,r6,r7,re,r1,ru,rn,r4,r9,r2x,rv,rL,rD,r8,r0B,r0,rz],[1,wbM,wbN,w2K,wg,wbO,w15,w14,w10,w19,w5,wb,wc,w5F,wd,wD,w1k]⟩,⟨[r2E,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wbP,wiw,0x55024c9630ed38235178ac6b60,0x717a760ba519cfd41e30590500,w1P,w5G,wbQ,w1Q,0x521ab40148fd2177217dbefd80,w1G,w1H,w1I,wbR,w1J,w3T,w5H]⟩,⟨[r2E,r1x,r7,r3,r8,r6,r1,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[1,w19,wbS,wix,w5F,wbT,wg,w15,w14,w10,w5,wb,wc,w2K,wd,wD,w1k]⟩,⟨[r2E,r00,r1K,r3,r8,r1,rc,r6,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wbP,wbQ,0x10267244b3dad630e6bb42f8e0,wiy,w1P,w5G,wbU,w1Q,wbV,w1G,w1H,w1I,wbR,w1J,w3T,w5H]⟩,⟨[r2E,rn,r1a,r8,re,r1,rc,r6,r4,r9,rv,rL,rD,r3,rA,r0,rz],[1,w15,w19,0x80402b65ec1f67a45bebaf580,w2K,wg,0xbd95be15637c9a8e9ef7a780,w97,0xda92c855400be9165e7e20000,0x68fe2a072035ab6d0d752c700,w5,wb,wc,0xc201b6893a62da9a17986a80,wd,wD,w1k]⟩,⟨[r2E,r00,r1p,r3,r1,rc,r8,r6,r4,r9,rv,rL,rD,re,rA,r0,rz],[1,w6M,w6M,0x17d2cbf9c8f6a4c576974b280,wg,0x233ebd03c0d8b7e0942b03780,0x97a58c8856c055dc062738580,w97,0xc32d6732d56afadeb44297000,0x5198c8e4b594bd356339a3700,w5,wb,wc,0x2844f31028136d9607bfab500,wd,wD,w1k]⟩,⟨[r2E,r1w,r8,r3,r6,r1,rc,r00,r4,r7,rv,rL,rD,rK,rA,r0,rz],[65,0x24b98580cb3d0109d287272c0,0x2b91bc5ba564ceecd58ac698280,0xb542dd30835537ac0b08d00900,0x340895e497da3fb99a43757bf00,wiz,wiA,wbW,wiB,0x5061402b5ed33724b972762100,wiC,wiD,wiE,0xf8efcf7ff4bce576e34c949f00,wiF,wiG,wiH]⟩,⟨[r2E,r1k,r6,re,r1,rc,rn,r3,r4,r9,rv,rL,rD,r8,rA,r0,rz],[3,w6M,w82,w4r,wH,wbX,w95,w98,wbY,wbZ,wv,wm,ww,wc0,wx,w08,w3S]⟩,⟨[r2E,r1t,r8,r00,r3,r1,rc,r6,r4,r7,rv,rL,rD,rK,rA,r0,rz],[35,0x92e616032cf404274a1c9cb0,0x16cc5bf0907890f0e33049ebe80,wiI,0x6b502304cb3a532cc639b6af40,0x22ce4fdd0e0c83b720de7187c6,0xff9774ec830f70200d2c2d1b80,0x1d901ea2a915ee5b6e133d86200,0xf8751a4ae5a4a6e2614394cb00,0x5cb7f3ce936b3ca0ff4256cd00,0x23ecf726b43140b14b7dd434e6,0x5787943ff8aee9a3f00c44ca2,0x1503aab8d65411ca80f984976e,0x7b72ff5fbf4f31697da9a24400,0xcce234bfa5698ae99ab6c1d3b,0x1ffc9acd0dc805b01abd654e000,-0x9a06dd6dee8d84dc4af031faec]⟩,⟨[r2E,r1y,r3,rn,r6,r1,r7,re,r4,r9,rv,rL,rD,r8,rA,r0,rz],[3,w96,wiJ,w15,wbL,wH,wiK,w4r,w2R,w2d,wv,wm,ww,w3L,wx,w08,w3S]⟩,⟨[r2E,r00,r2N,rj,r6,r1,rr,r2,r4,r9,rv,rL,rD,rx,rA,r0,rz],[1,w19,w2S,w3R,w4s,wg,w99,0x92e616032cf404274a1c9cb00,w14,w10,w5,wb,wc,w2T,wd,wD,w1k]⟩,⟨[r2E,rx,r2,r6,r1,rr,rj,r4,r9,r00,rv,rL,rD,rn,r0B,r0,rz],[1,w2T,w5E,w4s,wg,w99,w3R,w14,w10,w19,w5,wb,wc,w2S,wd,wD,w1k]⟩,⟨[r2E,r00,r0j,rk,r6,r1,r2,r9,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[1,w19,w9a,w9b,w4s,wg,w9c,w9d,w9e,w9f,w5,wb,wc,w2S,wd,wD,w1k]⟩,⟨[r2E,r0j,rk,r6,r1,r2,r9,ri,r4,r00,rv,rL,rD,r0r,r0B,r0,rz],[1,w9a,w9b,w4s,wg,w9c,w9d,w9e,w9f,w19,w5,wb,wc,w2S,wd,wD,w1k]⟩,⟨[r2E,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rv,rL,rD,r8,rA,r0,rz],[1,w19,w9g,w9h,w81,wg,w3R,w3Q,w14,w10,w5,wb,wc,w3Q,wd,wD,w1k]⟩,⟨[r2E,re,r7,r6,r1,r0S,rk,r4,r9,r2y,rv,rL,rD,r8,r0B,r0,rz],[1,w9g,w9h,w81,wg,w3R,w3Q,w14,w10,w19,w5,wb,wc,w3Q,wd,wD,w1k]⟩]
theorem Q9:WidePrice73.allOkay73 17 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r2E,r02,r4,rc,r3,r1,ru,r1v,r8,r6,rv,rL,rD,rK,rA,r0,rz],[5,0x2844f31028136d9607bfab50,w1Q,w5G,0x349bc2ce050ad3f2fc63fabad0,w1P,0x2dc56e7c8930d79325a7559220,wiL,wiw,0x49ffcd89a22c016069bef63760,w1G,w1H,w1I,0x19a2372bed99e4d9d0839e77e0,w1J,w3T,w5H]⟩,⟨[r2E,rn,r1x,r8,r7,r3,r1,re,r4,r9,rv,rL,rD,r6,rA,r0,rz],[1,w15,w19,w5F,wbS,wix,wg,w2K,w14,w10,w5,wb,wc,wbT,wd,wD,w1k]⟩,⟨[r2E,r1K,r6,r7B,r3,r1,r8,rc,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wbQ,wbU,wbP,0x1803e9bddbaea198343eb26e80,w1P,wiy,w5G,w1Q,wbV,w1G,w1H,w1I,wbR,w1J,w3T,w5H]⟩,⟨[r2E,r1a,r6,r8,r3,r1,rn,rc,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,w19,w97,wiM,wiN,wg,w15,w10,w0u,wiO,w5,wb,wc,w2K,wd,wD,w1k]⟩,⟨[r2E,r02,r1p,r3,r7,r1,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[11,w6N,0x256f01d0aa9b16bf76c5a8000,0x3071bc03f627d0134d49b2f100,0x15b9df8216b8cdd232f7763b00,0xaf0623e28fc9e6cc12ff7cb96,0xc7bd9cce8f4c1cb9a89f9a1900,0x60518d00fd9bf1e52006acbf00,0x9e6a58e5874e8ae381cb5a3280,0x50542c0fd16b407f1a1532bf80,0xb4a798fd23b5d798cc1256fb6,0x1b8261caf662dbb72e2fbdd92,0x69ac0a07ddfe855963fca95fe,0x3314c83d862e498ecf8f4ec700,0x406459b893128abe7273f3c63,0xa0d8fbcc9d1265beb2594de000,-0x30688ebc2666fdded5b934478c]⟩,⟨[r2E,r1w,r8,r3,r6,r1,rc,r02,r4,r7,rv,rL,rD,rK,rA,r0,rz],[125,0x538447c5a07edd7926fe392c0,0x59d491adb3ef91bc4f283604080,0x1d571d216cf84cace7df92d3700,0x630eaa17347b4566c8efb61e700,0x7c4e8af0e9081f8e07acba097a,0x390d3c6281d3722bb9cc257f480,wbW,0x3775914c258b9c1bac915eed500,0x7a588ebcd8af8a46f74ccba500,0x804e4e1c838b54c256c163985a,0x1389b1176c14c1ddbc7073ed1e,0x4b0d18942207ad40f131fe1cd2,0x273cab81352f386aa6ec2c0c600,0x2dbba2a1a2a2fcb8b71b146865,0x723d044a0ca5cb2bcd36b2f2000,-0x2261884889d1dff12c27e695b94]⟩,⟨[r2E,r1k,r8,rc,re,r1,r6,rn,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w6M,wc0,wbX,w4r,wH,w82,w95,wbY,wbZ,wv,wm,ww,w98,wx,w08,w3S]⟩,⟨[r2E,r1t,r8,r3,r6,r1,rc,r02,r4,r7,rv,rL,rD,rK,rA,r0,rz],[65,wiL,0x2dedc69997bdf2589fff01a1d80,0x118a656e2f69b4683947c508640,0x36e71452a7bb03ce5eb6048b600,wiz,wiA,wiI,wiB,0xac310ded5aebb9bd47c4580f00,wiC,wiD,wiE,0x1403022042fbccc74a897532780,wiF,wiG,wiH]⟩,⟨[r2E,r1y,r8,ru,r6,r1,rn,re,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w96,w3L,0x3a0970e5a7dc5be3eb1fb4980,0x3250d18078b63cad4e5548b780,wH,w15,w4r,w2R,w2d,wv,wm,ww,w98,wx,w08,w3S]⟩,⟨[r2E,r0t,rk,rr,r1,rx,rj,r4,r9,r02,rv,rL,rD,rn,r0B,r0,rz],[75,w5I,wc1,wc2,w5J,wc3,wc4,wc5,wc6,w5K,w5L,w5M,w5N,w5O,w5P,w5Q,w83]⟩,⟨[r2E,r02,r0t,rk,r2,r1,r0j,r3,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[75,w5K,w5I,w9i,w9j,w5J,w9k,w9l,w9m,w9n,w5L,w5M,w5N,w5O,w5P,w5Q,w83]⟩,⟨[r2E,r0t,rk,r2,r1,r0j,r3,ri,r4,r02,rv,rL,rD,r0r,r0B,r0,rz],[75,w5I,w9i,w9j,w5J,w9k,w9l,w9m,w9n,w5K,w5L,w5M,w5N,w5O,w5P,w5Q,w83]⟩,⟨[r2E,r09,r4,rc,ru,r1,rK,r1v,r8,r3,rv,rL,rD,r6,rA,r0,rz],[5,wiP,w1Q,w5G,0x2c32bcfde7a0154b4959d8e100,w1P,wc7,wiQ,0x24a191a9679c8ab958d6207d80,0x31b97d65dcd6c519e8809620c0,w1G,w1H,w1I,0x4979925f6c5115f3204fcca700,w1J,w3T,w5H]⟩,⟨[r2E,rn,r1x,rk,r7,r3,r1,r8,r4,r9,rv,rL,rD,r6,rA,r0,rz],[1,w15,w19,w2K,wbS,0x1701702793a4ed8a20e8b35800,wg,w5F,w14,w10,w5,wb,wc,wbT,wd,wD,w1k]⟩,⟨[r2E,r09,r1K,r8,r3,r1,rc,r6,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wiP,wiQ,0x3dae71c2be0e5914a2273f3a80,0x12c59a17c1216f5355e712cac0,w1P,w5G,wbU,w1Q,wbV,w1G,w1H,w1I,wc7,w1J,w3T,w5H]⟩,⟨[r2E,r1a,r3,r8,rn,r1,rc,r6,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,w19,wiN,wiM,w15,wg,w10,w97,w0u,wiO,w5,wb,wc,w2K,wd,wD,w1k]⟩,⟨[r2E,r09,r1p,r3,r7,r1,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[5,0x704d0571ffd1443e6450f800,0x106090cb4aa3d9f3c3f679800,0x1836a805c12874e9a0e8891700,0x15d6dffe2f664bbc0294beb500,w1P,0x5ec777d5363835a983d8833700,0x2bc7fa4644bb3f6825d47d1100,0x4801cb510ef527dbc6a2404580,w5G,w1G,w1H,w1I,wc7,w1J,w3T,w5H]⟩,⟨[r2E,r1w,r6,r3,r8,r1,rc,r09,r4,r7,rv,rL,rD,rK,rA,r0,rz],[95,0x3c1ee6a335ddef417cc2b02c0,0x4b8b9ffde62ac290319995cd300,0x1455a57a3a96d013d4480fea000,0x493f271741b109c8808e9b15780,0x5e7921ea4ab440f11012a1de3e,0x2b5bfab143f29e7326ce59f0180,wbW,0x2a2626befdd080e1d5125262700,0x655ce7741bc160b5d85fa0e300,0x6183311fe917f8bca8558921de,0xed9492647e6d0c73d4b39624a,0x3909f3f5b376796ecbc9d59b06,0x204ed44a8a02a677fd385040b00,0x22c1cd85153430b557f5dc4f57,0x56d23675b7b1340291b8ee66000,-0x1a212a22a62edd655eff9ac3b5c]⟩,⟨[r2E,r1k,r8,r3,rc,r1,r6,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[3,w6M,wc0,w98,wbX,wH,w82,w95,wbY,wbZ,wv,wm,ww,w4r,wx,w08,w3S]⟩,⟨[r2E,r1t,r6,r3,r8,r1,rc,r09,r4,r7,rv,rL,rD,rK,rA,r0,rz],[25,0x783dcd466bbbde82f9856058,0x151dccbd54343c8a73325084600,0x60fd9e79f075666c16ad81cd60,0x1346838cdb647bd672ac43c2480,0x18dc82302e9b3982ce55beceb2,0xb690c13b390b06f2528d44ca80,0x1acc8bb74457c0341805a4be0,0xb178375a11bec0588e9dfc9100,0x423a406efb95bd9791c1abb700,0x19a942d280b5775a1159e0b812,0x3e8569e48d0f392bf49b0c906,0xf029e8406ce55d9c9d6cc6c2a,0x88088b54cbd543a8601587cd00,0x92586ed2086ff58249f0414e1,0x16d900db9c2128a25c3e23ca000,-0x6e04e74e85d2cc9d5a19484584]⟩,⟨[r2E,r1y,r8,re,r7,r1,r6,rn,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w96,w3L,w4r,wiK,wH,wbL,w15,w2R,w2d,wv,wm,ww,wiJ,wx,w08,w3S]⟩,⟨[r2E,r0t,rk,rr,r1,rx,rj,r4,r9,r09,rv,rL,rD,rn,r0B,r0,rz],[15,w5R,wc8,wc9,w4p,wca,wcb,wcc,wcd,w5S,w3M,w3N,w3O,w5T,w3P,w4q,w84]⟩,⟨[r2E,r09,r0t,rk,r2,r1,r0j,r3,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[15,w5S,w5R,w9o,w9p,w4p,w9q,w9r,w9s,w6L,w3M,w3N,w3O,w5T,w3P,w4q,w84]⟩,⟨[r2E,r0t,rk,r2,r1,r0j,r3,ri,r4,r09,rv,rL,rD,r0r,r0B,r0,rz],[15,w5R,w9o,w9p,w4p,w9q,w9r,w9s,w6L,w5S,w3M,w3N,w3O,w5T,w3P,w4q,w84]⟩,⟨[r2E,r8,rk,r12,ru,r1,r6,re,rb,r0t,rv,rL,r19,rc,rA,r0,rz],[3,wiR,wiS,w2S,wiT,wH,wiU,wiV,w0j,ws,wv,wm,ww,w2d,wx,w1g,wiW]⟩,⟨[r2E,r8,rk,r12,ru,r1,r6,re,rb,r0t,rv,rL,r19,rc,r0B,r0,rz],[3,wiR,wiS,w2S,wiT,wH,wiU,wiV,w0j,ws,wv,wm,ww,w2d,wx,w1g,wiW]⟩,⟨[r2E,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,rv,r38,r0l,r0y,r1L],[3,w3f,w3g,w0O,w3h,w3i,wH,w08,w3j,w3k,w3l,w0O,wv,wm,ww,wx,w4m]⟩,⟨[r2E,r14,ru,rb,r12,r01,r1,r3n,r6,r0I,r8,rv,r38,r0l,r7,r0y,r1L],[3,w3f,w3g,w08,w3h,w0O,wH,w3k,w3j,w3i,w0O,wv,wm,ww,w3l,wx,w4m]⟩,⟨[r2E,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,r38,r0l,rr,r0y,r0,r1L],[3,ws,w4n,w8Y,w3L,w8Z,wH,w4o,w2R,w2d,wv,wm,ww,w90,wx,w08,w6K]⟩,⟨[r2E,r0t,r2,rk,r0j,r3,r1,r1H,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[3,ws,w94,w92,w91,w93,wH,w4o,w1F,w0j,wv,wm,ww,w4n,wx,w08,w6K]⟩,⟨[r2E,r2x,r6,r7,re,r1,ru,rn,r4,r9,rv,r38,r0l,r8,r0y,r0,r1L],[1,w19,wbM,wbN,w2K,wg,wbO,w15,w14,w10,w5,wb,wc,w5F,wd,wD,w1k]⟩,⟨[r2E,r00,rx,r2,r6,r1,rr,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[1,w19,w2T,w5E,w4s,wg,w99,w3R,w14,w10,w5,wb,wc,w2S,wd,wD,w1k]⟩]
theorem Qa:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r2E,r00,r0j,rk,r6,r1,r2,r9,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[1,w19,w9a,w9b,w4s,wg,w9c,w9d,w9e,w9f,w5,wb,wc,w2S,wd,wD,w1k]⟩,⟨[r2E,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rv,r38,r0l,r8,r0y,r0,r1L],[1,w19,w9g,w9h,w81,wg,w3R,w3Q,w14,w10,w5,wb,wc,w3Q,wd,wD,w1k]⟩,⟨[r2E,r02,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[75,w5K,w5I,wc1,wc2,w5J,wc3,wc4,wc5,wc6,w5L,w5M,w5N,w5O,w5P,w5Q,w83]⟩,⟨[r2E,r02,r0t,rk,r2,r1,r0j,r3,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[75,w5K,w5I,w9i,w9j,w5J,w9k,w9l,w9m,w9n,w5L,w5M,w5N,w5O,w5P,w5Q,w83]⟩,⟨[r2E,r09,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[15,w5S,w5R,wc8,wc9,w4p,wca,wcb,wcc,wcd,w3M,w3N,w3O,w5T,w3P,w4q,w84]⟩,⟨[r2E,r09,r0t,rk,r2,r1,r0j,r3,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[15,w5S,w5R,w9o,w9p,w4p,w9q,w9r,w9s,w6L,w3M,w3N,w3O,w5T,w3P,w4q,w84]⟩,⟨[r2E,r14,ru,r8,r12,r0I,r1,rb,r3n,r7,r01,rv,r2V,r0l,r0y,r6,r1Z],[3,w3f,w3g,w0O,w3h,w3i,wH,w08,w3k,w3l,w0O,wv,wm,ww,wx,w3j,wiX]⟩,⟨[r2E,r14,ru,r0I,r12,r7,r1,r3n,r6,r8,r01,rv,r2V,r0l,rb,r0y,r1Z],[3,w3f,w3g,w3i,w3h,w3l,wH,w3k,w3j,w0O,w0O,wv,wm,ww,w08,wx,wiX]⟩,⟨[r2E,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,r2V,r0l,rr,r0y,r0,r1Z],[3,ws,w4n,w8Y,w3L,w8Z,wH,w4o,w2R,w2d,wv,wm,ww,w90,wx,w08,wiY]⟩,⟨[r2E,r0t,r2,rk,r0j,r3,r1,r1H,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[3,ws,w94,w92,w91,w93,wH,w4o,w1F,w0j,wv,wm,ww,w4n,wx,w08,wiY]⟩,⟨[r2E,r2x,r6,r7,re,r1,ru,rn,r4,r9,rv,r2V,r0l,r8,r0y,r0,r1Z],[1,w19,wbM,wbN,w2K,wg,wbO,w15,w14,w10,w5,wb,wc,w5F,wd,wD,w9t]⟩,⟨[r2E,r00,rx,r2,r6,r1,rr,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[1,w19,w2T,w5E,w4s,wg,w99,w3R,w14,w10,w5,wb,wc,w2S,wd,wD,w9t]⟩,⟨[r2E,r00,r0j,rk,r6,r1,r2,r9,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[1,w19,w9a,w9b,w4s,wg,w9c,w9d,w9e,w9f,w5,wb,wc,w2S,wd,wD,w9t]⟩,⟨[r2E,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rv,r2V,r0l,r8,r0y,r0,r1Z],[1,w19,w9g,w9h,w81,wg,w3R,w3Q,w14,w10,w5,wb,wc,w3Q,wd,wD,w9t]⟩,⟨[r2E,r02,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[75,w5K,w5I,wc1,wc2,w5J,wc3,wc4,wc5,wc6,w5L,w5M,w5N,w5O,w5P,w5Q,wiZ]⟩,⟨[r2E,r02,r0t,rk,r2,r1,r0j,r3,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[75,w5K,w5I,w9i,w9j,w5J,w9k,w9l,w9m,w9n,w5L,w5M,w5N,w5O,w5P,w5Q,wiZ]⟩,⟨[r2E,r09,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[15,w5S,w5R,wc8,wc9,w4p,wca,wcb,wcc,wcd,w3M,w3N,w3O,w5T,w3P,w4q,wj0]⟩,⟨[r2E,r09,r0t,rk,r2,r1,r0j,r3,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[15,w5S,w5R,w9o,w9p,w4p,w9q,w9r,w9s,w6L,w3M,w3N,w3O,w5T,w3P,w4q,wj0]⟩,⟨[r2S,r2,r1c,rf,rj,r1,r0b,r5,rb,rG,r7D,r6l,ri,r0G,r0,r0v],[1,0x239273050b06640b0a1d739600,w2T,0x228fee1209b22a826bfe45c800,0x145d5a4845b762cd41dd275600,wg,wr,ws,w0u,w5,wb,wc,wj1,wd,w0N,0x12a1cde410ebfcb5a3bf6b7452]⟩,⟨[r2S,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,rG,r7D,r17,r3,r0G,r0,r0v],[3,wr,wce,w4t,w4u,wH,wr,w1u,w0F,w1F,w0j,wv,wm,ww,wr,wx,w1g,w5U]⟩,⟨[r2S,rd,rz,r2,r1,ra,rf,r1c,r5,ri,rb,rG,r4P,r17,r3,r0G,r0,r0v],[3,wr,w5V,w4u,wH,wr,w4t,w1u,w0F,w1F,w0j,wv,wm,ww,wr,wx,w1g,w5U]⟩,⟨[r2S,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rh,r9k,r17,r3,r0G,r0,reb],[3,w0F,wr,w1u,w4t,w4u,wH,wr,w5U,w1F,w0j,wv,wm,ww,wr,wx,w1g,wce]⟩,⟨[r2S,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rG,r9k,r17,r3,r0G,r0,r1Z],[3,w0F,wr,w1u,w4t,w4u,wH,wr,w5U,w1F,w0j,wv,wm,ww,wr,wx,w1g,wce]⟩,⟨[r2S,r2z,rq,r3,rr,r0z,r8,r2,r5,ry,r7t,rY,r7P,r9l,r1n,r0,r62],[1,wr,wcf,w2q,w5W,w3m,0x342e79a5697376ca65bb3580,wcg,ws,w0u,wd,wg,wc,w5,w14,wD,wb]⟩,⟨[r2S,rd,rq,ri,r0z,ra,r2,rf,r5,r0w,ry,r7t,rY,r7P,r9l,r0Z,r0,r62],[3,wr,w4v,w5X,w4w,wr,0x59701c6d7c560fa19586a35700,w3U,w0F,-0xa0c567380d558323daba938500,w0j,wx,wH,ww,wv,w1u,w08,wm]⟩,⟨[r2S,r2z,rq,r3,rN,r2,r0z,rg,rf,r5,rb,r7t,rY,r7P,r9l,r0Z,r62],[1,wr,wcf,wj1,w0N,0x1963c5e0e82ab2a4692edfeb00,w3m,w5Y,w3e,ws,wD,wd,wg,wc,w5,w2T,wb]⟩,⟨[r2S,rn0,rY,rd,r3,r0z,ra,r4l,ri,r2,r7,ry,rG,r0l,r0y,r5,r07,r0],[3,w1u,wH,wr,w85,w4w,wr,w5V,w5X,w4x,wr,w0j,wv,wm,ww,w0F,wx,w08]⟩,⟨[r2S,r8A,rb,rf,rd,riG,r0z,rN,r7,rg,r5,rG,r0l,r0y,ra,r07,rY,r4l],[1,0x29e7c46a91b0b697b27099af80,wD,0x381a583455ab7e4cdc91b82180,wch,0x47b7cde465cd6678399d7acc80,w3m,w0N,0x7e51753f6b93766220a5847180,w5Y,ws,w5,wb,wc,wch,wd,wg,-0x5c1761ac859fd7c844035bc04]⟩,⟨[r2S,rN,r8A,r2,r4l,r0z,rr,r5,rb,rg,r3,rG,r0l,r0y,riH,r07,rY],[1,w0N,w2T,w4y,wci,w3m,w5W,ws,wD,w5Y,w4z,w5,wb,wc,wr,wd,wg]⟩,⟨[r2S,r2,r5,rd,rU,rY,r0z,ra,rr,rg0,rf1,ry,rh,rD,rA,r0G,r0,r5s],[3,w4x,w0F,wr,w5X,wH,w4w,wr,w9u,w3U,w85,w0j,wv,wm,ww,wx,w08,w5V]⟩,⟨[r2S,rY,r8K,r5,rU,r2,r0z,ra,rr,r3,ry,rh,rD,rA,rd,r0G,r0,r5s],[3,wH,w1u,w0F,w5X,w4x,w4w,wr,w9u,w85,w0j,wv,wm,ww,wr,wx,w08,w5V]⟩,⟨[r2S,rd,rY,r8p,r0d,rbJ,r5,r0z,ra,r8K,ri,ry,rh,rD,rA,r0G,r0,r5s],[3,w4y,wH,0x7034b068ab56fc99b923704300,wj2,w4x,w0F,w4w,w4y,0x459cf50b5f66a57a3ac014ed00,0xdc409b014f610f3a60b7b9600,w0j,wv,wm,ww,wx,w08,-0x33dcc4343a318e2559c332bac]⟩]
theorem Qb:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r2S,r2,r5,rg,rd,rb,r0z,ra,rr,rg0,rN,rf1,rh,rD,rA,r0G,rY,r5s],[3,w4x,w0F,wj3,wr,w08,w4w,wr,w9u,w3U,w1g,w85,wv,wm,ww,wx,wH,w5V]⟩,⟨[r2S,rY,r8K,r5,rg,r2,r0z,ra,rr,rb,rN,r3,rh,rD,rA,rd,r0G,r5s],[3,wH,w1u,w0F,wj3,w4x,w4w,wr,w9u,w08,w1g,w85,wv,wm,ww,wr,wx,w5V]⟩,⟨[r2S,rf,r5,r7,rcl,r0z,ra,rY,r7S,rd,rU,ry,rG,r19,r0B,r2R,r0,r42],[1,w2q,ws,w9v,w9w,w3m,w3n,wg,wj4,w3n,w4z,w0u,w5,wb,wc,wd,wD,wj5]⟩,⟨[r2S,r3,r2,r7S,rU,r0z,rr,rY,r5,rcm,ry,rG,r19,r0B,r2R,r0,r42],[1,w2q,w4y,w2T,w4z,w3m,w5W,wg,ws,wr,w0u,w5,wb,wc,wd,wD,wci]⟩,⟨[r2S,rkV,r7,rd,ri,r0z,rY,r2,r3,ra,ry,rG,r19,r0B,r5,r2R,r0,r42],[3,w1u,wr,wr,w5X,w4w,wH,w4x,w3U,wr,w0j,wv,wm,ww,w0F,wx,w08,w5V]⟩,⟨[r2S,rf,rN,rb,rcl,r0z,ra,rY,r7S,rd,rg,r5,rG,r19,r0B,r2R,r7,r42],[1,w2q,w0N,wD,w9w,w3m,w3n,wg,wj4,w3n,w5Y,ws,w5,wb,wc,wd,w9v,wj5]⟩,⟨[r2S,rb,r2,r7S,rcm,r0z,rr,rY,rN,rg,r5,rG,r19,r0B,r2R,r3,r42],[1,wD,w4y,w2T,wr,w3m,w5W,wg,w0N,w5Y,ws,w5,wb,wc,wd,w2q,wci]⟩]
theorem QO:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r2S,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rG,r7D,r6l,r0G,r0,r0v],[5,0x4c1cd157eafeaf7b73aa583c0,w1u,w6O,w1e,w6P,w1P,w1e,w6Q,w1u,w15,w1Q,w6R,w1G,w1H,w1I,w1J,w3V,w3W]⟩,⟨[r2S,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r7D,r17,r0G,r0,r0v],[5,w1e,wj6,w6O,w6Q,w6P,w1P,w1e,w1u,w1u,w15,w1Q,w6R,w1G,w1H,w1I,w1J,w3V,w3W]⟩,⟨[r2S,rd,rz,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r4P,r17,r0G,r0,r0v],[5,w1e,w86,w6O,w6Q,w6P,w1P,w1e,w1u,w1u,w15,w1Q,w6R,w1G,w1H,w1I,w1J,w3V,w3W]⟩,⟨[r2S,r5,rd,r1O,rp,rf,r2,r1,ra,r3,r0v,rb,rg,rh,r9k,r17,r0G,r0,r1L],[5,w15,w1e,w1u,w1u,w6O,w6P,w1P,w1e,w6Q,w3W,w1Q,w6R,w1G,w1H,w1I,w1J,w3V,wj6]⟩,⟨[r2S,r0q,r1O,rp,rf,r2,rj,r67,rY,r1q,rb,rG,r9k,r17,rg,r0G,r0,r1Z],[1,ws,0x4cabf826192062bb5b93c9996,0x5607b89a43c7286b394533996,0x219bb6215167b537d667f3c06a,0x2946141471c22fc516da8cb66a,0x1024e4b509c29048525dfd8496,wcj,wg,0x15fe3cfda46acbd63cecdfc496,w0u,w5,wb,wc,0x18681dfdde7a8f15bd064cfc2,wd,w0N,0x31d6eebdfb198aac4d4bfc006]⟩,⟨[r2S,r1q,r0q,rf,rp,rj,r67,r33,rb,rY,ri,r2,rG,r2Q,r17,r0G,r0,rbc],[1,wck,ws,wj7,ws,wj8,wcj,w3m,w0u,wg,wj9,wja,w5,wb,wc,wd,w0N,wjb]⟩,⟨[r2S,r1q,r0q,rf,rp,rj,r67,r33,ri,rY,r2,rb,rG,r4P,r17,r0G,r0,r3W],[1,wck,ws,wj7,ws,wj8,wcj,w3m,wj9,wg,wja,w0u,w5,wb,wc,wd,w0N,wjb]⟩,⟨[r2S,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rf2,rbF,r0y,r79,r3,r0G,r0,r0v],[3,wr,w4v,w4u,w9x,wH,wr,w4t,w0F,w1F,w0j,wjc,wm,ww,wv,wr,wx,w1g,w5U]⟩,⟨[r2S,rd,rq,r2,r1,ra,rf,r5,ri,rb,r9m,rf3,r0v,r0B,rT,r3,r07,r0,r9A],[3,wr,w4v,w4u,wH,wr,w4t,w0F,w1F,w0j,wm,w9x,w5U,ww,w9x,wr,wx,w1g,wv]⟩,⟨[r2S,rd,rq,r2,red,r1,ra,rf,r5,ri,rb,r0v,rT,r0B,r79,r3,r07,r0,r62],[3,wr,w4v,w4u,wjc,wH,wr,w4t,w0F,w1F,w0j,w5U,w9x,ww,wv,wr,wx,w1g,wm]⟩,⟨[r2S,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0v,rm,r5,rh,rhf,r17,r07,r0,r1L],[1,0xfd81d564e371dadf65cade280,0x21685085c73bb1366a984f7700,w0u,w2U,w2q,w3n,wg,w3n,0x9199be480f657fc512c019b80,0x115bc4b0ff1bc3d54786a82f52,-0xdf7ec2385e5923290d0333a80,ws,w5,wb,wc,wd,w0N,wcl]⟩,⟨[r2S,rm,r1E,rP,rX,r5,r1,ra,rcj,r0v,rhk,rp,ry,rG,r0l,r0y,r07,r0,r4l],[1,wjd,wje,0x56153feba959a16dd7c0f4e80,wcg,ws,wg,wjf,wjg,wjh,wji,wjj,0xc7a9de39c92fdf1728c9e8780,w5,wb,wc,wd,wD,wjk]⟩,⟨[r2S,r8A,rm,r2,r3G,r0z,r4l,r5,rf,ry,r3,rG,r0l,r0y,rU,r07,r0,rY],[1,w1e,wr,0x40c8547f28a1c15087f69d5000,wr,0x1df2d94d08db6f24ad4fa0892c,wcm,ws,w5W,w0u,wr,w5,wb,wc,w4z,wd,wD,wg]⟩,⟨[r2S,r4l,r9s,rd,rf,r1,ra,rm,r0v,r5,rU,ry,rG,r0l,r0y,r3,r07,r0,r2],[5,w86,w1u,w1e,0x370bcc417a2080f8aec6721600,w1P,w1e,w87,w3W,w15,wjl,w1Q,w1G,w1H,w1I,0xff116af59c5659123df262400,w1J,w3T,0x4f1f99567b854c82a24ced2b00]⟩,⟨[r2S,r0v,rd,r7,rn1,r5,r1,ra,r4l,r3w,rpy,rm,ry,rG,r0l,r0y,ri,r07,r0],[3,0x3df4875e3abd4f549ff95530f6,w4y,wj2,w3U,w0F,wH,w4y,0x8784c00c876553e302c9ed494,w4x,0x1283ee484a8b8b958adce04100,-0x2ed861103065b8821723480100,w0j,wv,wm,ww,w5X,wx,w08]⟩,⟨[r2S,rm,rb,rp,rX,rN,r1,ra,rg,r0v,rhk,r1E,r5,rG,r0l,r0y,r07,rcj,r4l],[1,wjd,wD,wjj,wcg,w0N,wg,wjf,0x280161687a745df34fc289dd00,wjh,wji,wje,ws,w5,wb,wc,wd,wjg,wjk]⟩,⟨[r2S,rm,r0q,r8K,ri,r2,r0z,r0w,rf,rY,ry,rh,rD,rA,r28,r0G,r0,r5s],[1,wck,ws,wjm,w4z,0x451da95ab0d537293e564ebb00,0x2bfc79fb48d597ac79d9bf892c,-0x33449e436d9f0b355cf5221a00,0x3d734b67907abc9bfde3b5c500,wg,w0u,w5,wb,wc,0x109dc174002e594f89588c8b00,wd,wD,-0x2a56486f5ad008eeb5106b224]⟩,⟨[r2S,r1C,r2,rcW,r63,rb,rm,r0z,rf,ri,rp,rh,rD,rA,rY,r0G,ry,r5s],[1,ws,0x2aeb62c2444c7f0e1d62e5e800,0x2ebadeedaf8bb27d952f495980,0xfdaa658c5ac6787226dd5b600,wD,-0x1742015ecbe9bc374e7682e80,0x6ad3ed8e9a6d4d081a3a8d62c,0x111f3fee114ee57c1f688f9200,0x117c2582aa4288b80064de1980,0x460cc3a3a12b98a6a2ed94e80,w5,wb,wc,wg,wd,0x30125b20f546d5da412f0d900,0x45b72fa60e289388b2216a43c]⟩,⟨[r2S,r7,rd,rcn,rX,rm,r1,ra,r5,r0v,rf,rp,ry,rG,r19,r0B,r2R,r0,r42],[3,0x726b855b19addb5869ea0cd700,wjn,wjo,0x3ca297e6a98d9949ac78f00800,-0x59701c6d7c560fa19586a35700,wH,wjn,w0F,0x9323fe18d29dfd939cc00bdcf6,w3U,w4z,w0j,wv,wm,ww,wx,w08,0xf9195e5aa73b918c53d2e0d94]⟩,⟨[r2S,rf,rm,r2,rd,r28,r5,r1,r0w,ra,r0v,rU,ry,rG,r19,r0B,r2R,r0,r42],[5,0x46fce2f0d3e5e689d2a5983a00,w87,wjo,w1e,w87,w15,w1P,-0xff116af59c5659123df262400,w1e,w3W,wjl,w1Q,w1G,w1H,w1I,w1J,w3T,w86]⟩,⟨[r2S,rm,rd,r3w,r7,r1,rkW,rf,r0v,ra,r0d,ry,rG,r19,r0B,r5,r2R,r0,r42],[1,wjp,w3n,w9w,w9v,wg,wjq,w2q,wjr,w3n,w4z,w0u,w5,wb,wc,ws,wd,wD,wcl]⟩,⟨[r2S,r7,rd,rb,rX,rm,r1,ra,r5,r0v,rN,rg,rf,rG,r19,r0B,r2R,rcn,r42],[1,w9v,w3n,wD,w9w,wjp,wg,w3n,ws,wjr,w0N,w5Y,w2q,w5,wb,wc,wd,wjq,wcl]⟩,⟨[r2S,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rh,r2Q,r1d,r07,r2,r2a],[21,wcn,wco,wcp,wcq,wcr,wcs,wct,w9y,w6S,wcu,w6S,wcv,wcw,wcx,wcy,wcz,-0x99d4a3d5e708276fe56c659cf4]⟩,⟨[r2S,rp,r4O,rcX,rX,rm,r1,r0v,ree,re,r4,r7,rh,r2Q,r1d,r07,r0,r2a],[1,w2U,0x312adecf187fd9252aeadaa500,0x70885167f4fa79ff7ff6d3bc00,0x5348c03b0934c6ad7542f00000,-0x26fc31aaf5a427be89fc46fa00,wg,0x43644fbfde98eeed39decfae52,ws,0x48899ac9fe0218b857db5ef400,w0u,0x5796982d25cd0455386e243e00,w5,wb,wc,wd,wD,wcm]⟩,⟨[r2S,r13,rm,rr,rhl,rf,r0z,r1Q,rY,r4,r9,rh,r2Q,r1d,r6M,r07,r0,r2a],[31,wch,0x3485427a1e47904a28656696900,0x35da780ee72571a908334422700,w88,0x15ae282c54c89b5823258561f00,0x7b9c2b0d76a4f87db0f89800454,0x23753e2dac79ab511032e393000,0x1ed3fd97e7df32d566415d3dbe,0x1be718629c3232a529c545b4880,0xe2619372657412da8f53036180,0x1fd1e2383932f02801090c695e,0x4d86b681cda23ca725122e4ca,0x129cd90a1ceb603704853aec86,0x1da16803158c63ba31b83df8100,0xb577e593cd05b58d1400f4d17,0x1c54c39fad1ee077682417e6000,-0x13ec3e75cb78b22d686e8850b5c]⟩,⟨[r2S,rm,r3,rr,r6M,r0z,rY,rhm,r2,r4,r9,rh,r2Q,r1d,r1Q,r07,r0,r2a],[1,wjs,w4z,w5W,wiu,0x13c42c28e5ffbdbe0c610cde2c,wg,ws,w4y,w14,w10,w5,wb,wc,wjs,wd,wD,wcm]⟩,⟨[r2S,r13,rm,rH,r0w,r2,r0z,rf,rY,ri,r4,rh,r2Q,r1d,r28,r07,r0,r2a],[3,w6N,w9z,wjm,-0x9c1fe6edbec30dfb74d247cb00,w88,w89,w3U,wH,w1F,w0j,wv,wm,ww,w9A,wx,w08,w3S]⟩,⟨[r2S,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rh,r2Q,r1d,rm,r07,r0,r2a],[9,wcA,wcB,wcC,wcD,wcE,wcF,wcG,wcH,wcI,wcJ,wcK,w5Z,wcL,wcM,wcN,wcO,-0x279b5d82ab0e729f0bf49f2344]⟩,⟨[r2S,r0K,r7,rY,rm,rE,r0L,r0z,r3,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[1,ws,w4A,wg,w4B,w23,w0O,w4C,w23,w14,w10,w5,wb,wc,w4D,wd,wD,wjt]⟩,⟨[r2S,r0K,r3,r7,r0L,rm,r0z,rY,rE,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[1,ws,w23,w4A,w0O,w4B,w4C,wg,w23,w14,w10,w5,wb,wc,w4D,wd,wD,wjt]⟩,⟨[r2S,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rG,r6F,r17,r0G,r2,r3W],[21,wcn,wco,wcp,wcq,wcr,wcs,wct,w9y,w6S,wcu,w6S,wcv,wcw,wcx,wcy,wcz,wju]⟩,⟨[r2S,r13,rm,r2,r1Q,r3,r0z,rY,r7,r4,r9,rG,r6F,r17,rH,r0G,r0,r3W],[3,w6N,w9z,wcP,w9A,wcQ,w89,wH,wcR,w2R,w2d,wv,wm,ww,w88,wx,w08,w9B]⟩]
theorem Qc:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r2S,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rG,r6F,r17,rm,r0G,r0,r3W],[9,wcA,wcB,wcC,wcD,wcE,wcF,wcG,wcH,wcI,wcJ,wcK,w5Z,wcL,wcM,wcN,wcO,wjv]⟩,⟨[r2S,r0K,r7,r3,rm,rE,r0z,r0L,rY,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[1,ws,w4A,w23,w4B,w23,w4C,w0O,wg,w14,w10,w5,wb,wc,w4D,wd,wD,w6T]⟩,⟨[r2S,r0K,r7,rY,r0L,r3,r0z,rm,rE,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[1,ws,w4A,wg,w0O,w23,w4C,w4B,w23,w14,w10,w5,wb,wc,w4D,wd,wD,w6T]⟩,⟨[r2S,r1C,rY,r3,rf,rm,r0z,rb,r6c,rH,rE,rp,rG,r4P,r17,r0G,r2,r4T],[21,wcn,wco,wcu,wcq,wcp,wcs,wcr,w9y,w6S,wct,w6S,wcv,wcw,wcx,wcy,wcz,wju]⟩,⟨[r2S,r13,rm,r7,r1Q,r3,r0z,rY,r2,rH,r4,r9,rG,r4P,r17,r0G,r0,r4T],[3,w6N,w9z,wcR,w9A,wcQ,w89,wH,wcP,w88,w2R,w2d,wv,wm,ww,wx,w08,w9B]⟩,⟨[r2S,r29,r2,rY,rX,r0z,rE,r40,rr,r4,r9,rG,r4P,r17,rm,r0G,r0,r4T],[9,wcA,wcF,wcB,wcC,wcE,wcD,wcG,wcH,wcI,wcJ,wcK,w5Z,wcL,wcM,wcN,wcO,wjv]⟩,⟨[r2S,r0K,rE,r3,rm,r0L,r0z,r7,rY,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[1,ws,w23,w23,w4B,w0O,w4C,w4A,wg,w14,w10,w5,wb,wc,w4D,wd,wD,w6T]⟩,⟨[r2S,r0K,r7,rY,r0L,r3,r0z,rm,rE,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[1,ws,w4A,wg,w0O,w23,w4C,w4B,w23,w14,w10,w5,wb,wc,w4D,wd,wD,w6T]⟩,⟨[r2S,rp,rm,r3,r0f,r2,rfT,ra,rf,rd,r5,rb,rg,rG,rD,rA,r07,r0,r5a],[5,w1u,w87,w6Q,wjw,w6P,w86,w1e,w6O,w1e,w15,w1Q,w6R,w1G,w1H,w1I,w1J,w3V,wjx]⟩,⟨[r2S,rd,r2,rp,r0f,rm,r3,ra,r5,r5a,rf,rb,rg,rh,rD,rA,r07,r0,rfU],[5,w1e,w6P,w1u,wjw,w87,w6Q,w1e,w15,wjx,w6O,w1Q,w6R,w1G,w1H,w1I,w1J,w3V,w86]⟩,⟨[r2S,r1C,r0f,r2,r0q,r3,rE,rH,rf,r5a,rb,rp,rG,rD,rA,r07,rm,r5J],[27,0xb491c38f0fac98c4ffef99a80,-0x1ad9ab52c1b1e1f3aba448f3b6,0x894c80767c657f80784f826e80,w9y,0x8ed4e61ea03a0315a0ded22600,0x13e1290b3df53c7de0d762e9600,0x54d0a77c33f9e676bf71293700,0x26b828684b67168ade42cdbc000,0x33d1fe113274fa76924d9c0a1a4,0x18acec724c75bb3eb58aca7e000,0x5dd4189261f72e8faba9fbc200,0x1bb6cd49be349f9eb694449dd6,0x4385d8c3a2958faa5a1817cf2,0x1036075b6382aea38810f1419e,0x9e0d9667f4a1e0308d4b27cf3,0x39952df3107e8bcd482cfd94a00,0xa1ba7c0371155b755183819dcc]⟩,⟨[r2S,r13,r2,r0f,r3,rm,r1Q,r5a,r7,r4,r9,rG,rD,rA,rH,r07,r0,r5J],[3,w6N,wcP,wcS,wcQ,w9z,w9A,w89,wcR,w2R,w2d,wv,wm,ww,w88,wx,w08,w9B]⟩,⟨[r2S,r29,r0f,r5a,r5u,rH,r2,rf,rj,r4,r9,rG,rD,rA,rm,r07,r0,r5J],[3,w6N,wcS,w89,0xddf90fb3355a5283609ed9700,0x1698517ebfcd4bbcf3765eae00,0x1bcc65dfc22ffd108e7dbd7700,0x2c1f57dfb1affaf18fc800f600,0x8e08c3f9f05bed524aa17f200,w2R,w2d,wv,wm,ww,-0x8c6046ce7fc5954dfd6536000,wx,w08,w9B]⟩,⟨[r2S,r0K,rE,r7,rm,r0L,r5a,r0f,rf,r3,r4,r9,rG,rD,rA,r07,r0,r5J],[1,ws,w23,w4A,w4B,w0O,w4C,w9C,w4D,w23,w14,w10,w5,wb,wc,wd,wD,w6T]⟩,⟨[r2S,r0K,r0f,r3,r0L,rf,rm,r5a,r7,rE,r4,r9,rG,rD,rA,r07,r0,r5J],[1,ws,w9C,w23,w0O,w4D,w4B,w4C,w4A,w23,w14,w10,w5,wb,wc,wd,wD,w6T]⟩,⟨[r2S,rp,r1Y,r3,rfV,r2,rm,ra,rf,rd,r5,rb,rg,rG,rD,rA,r07,r0,r7Q],[15,0xa1fe7e11edce37ec991cf6c600,w1P,0xd1d1c21ffb1e68a004ba693200,0x1e4f9579699d4471f71bdc9c64,0x4b604df184c1ad9b4dc9d0bb00,-0xa1fe7e11edce37ec991cf6c600,wjy,0x324e6b280934afd73365f7c00,wjy,w2S,w6L,0x10ae75f21eb5d6c3c9b7a2b5f00,w3M,w3N,w3O,w3P,0x70db1a3969cbdf7b1ff5c00900,-0xaf41a405fcc7119fbd407a2fe2]⟩,⟨[r2S,r5,r1Y,r2,rp,r3,rm,rH,ra,r7,r7Q,rb,rd,rh,rD,rA,r07,r0,rX],[3,w0F,wg,0x1e9cb9b3c1b27c7e7c4e7b3de0,w2T,w3U,-0x103ba75c6eb33c039ad4ccc320,0x14350e50f11382f6a4bd3dbd98,w9D,0xde8c04a7a72ff982a711998c0,-0x2b83d194a6efec884aae8da3a,w0j,w9D,wv,wm,ww,wx,w1g,0x1a0b69f5fe58d60dbe837e620]⟩,⟨[r2S,rfW,r7Q,r2,rE,rf,rm,r0q,r3,rY,rH,rp,rb,rG,rD,rA,r07,r0],[3,0x7f02d94e10701acc1f314166c,0x269f76c4c6d5b5edc1be3d3584,0x108266be2898ebac16419c0100,0x11c9398285833205850eb9cb00,0x39f781fdd6e23695afe00b9d00,0x2881efe049bb2c7ec9d0dc6400,w0F,0x42aa6f7c29097a04d234d6400,wH,0xb1888917ecf2480cbca0d1d00,w2T,w0j,wv,wm,ww,wx,w1g]⟩,⟨[r2S,rp,rm,r3,rH,raa,rE,ra,r2,rd,r5,rb,rg,rG,rD,rA,r07,r0,rbG],[3,0x1273dceb8de474b9772ab3d540,-0xbcb3c3e3050ca97e228fe9ee0,0x2ccff0ec6b218fd55ab9426820,0xfc4a332b2b1118aec116f9958,wH,0x238358f1f3138b5dc55e71220,w9D,0x1c648424a28143c89ff8942bc0,w9D,w0F,w0j,0xb8ac48b7d44524428ba5ce8c0,wv,wm,ww,wx,w1g,0xbb13f6b7585657a75c5eb536]⟩]
theorem Qv:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r2S,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rf4,rbF,r0y,r7E,r0G,r0,r0v],[5,wcT,wcU,w1e,wcV,w9E,w1P,w1e,wcW,wcX,w15,wcY,w1Q,wjz,w1H,w1I,w1G,w1J,w3V,w3W]⟩,⟨[r2S,rq,r3,rd,rX,r1,ra,rf,r2,r5,rp,rb,r9m,rf5,r0v,r0B,r10,r07,r0,r9A],[5,wcT,wcU,w1e,wcV,w1P,w1e,wcW,wcX,w15,wcY,w1Q,w1H,w9E,w3W,w1I,w9E,w1J,w3V,w1G]⟩,⟨[r2S,rq,r3,rd,rX,rf6,r1,ra,rf,r2,r5,rp,rb,r0v,r10,r0B,r7E,r07,r0,r62],[5,wcT,wcU,w1e,wcV,wjz,w1P,w1e,wcW,wcX,w15,wcY,w1Q,w3W,w9E,w1I,w1G,w1J,w3V,w1H]⟩,⟨[r2S,rq,rx,rd,r0b,r10,r0z,ra,rf,r2,r5,rp,rb,r7t,rY,r7P,r7E,r8,r0,r62],[1,wjA,wjB,w9F,wjC,w5,0x15f5527cd276b44d688e99c1c,w9F,wjD,0x1e6367fcba6a684b4257a76870,ws,wjE,w0u,wd,wg,wc,w5,0x5b658cf0cdcc63f28552bd858,w0N,wb]⟩]
theorem Q02:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r2S,rd,rq,r2,rT,rf,ra,rY,r5,ri,rb,rhh,r81,r7F,r79,r5Y,r3,r7G,r1I,r0,r2I],[3,wr,w4v,w4u,0x15fd65f8d3778bf6a7a08f76fe,w4t,wr,wH,w0F,w1F,w0j,ww,0x12e91645f738cf8fafc8f99e58,wm,wv,w5Z,wr,wx,w9G,w1g,wjF]⟩,⟨[r2S,r0b,r2v,r3,rr,rq,r8,r2,r5,ry,r0f,r4L,r1n,r7g,r1I,r56,rT,r0,r2I],[1,wr,w5,w2q,w5W,wcf,0x1f49e9329656a5eeb61494454,0x2f723862ab9a3e78980771254,ws,w0u,w9C,wc,w7W,wb,wm,wd,w4E,wD,wjG]⟩,⟨[r2S,rd,r2v,ri,rq,ra,r2,rf,r5,r0w,ry,r0f,r4L,r0Z,r7g,r1I,r56,rT,r0,r2I],[3,wr,wv,w5X,w4v,wr,0x4f6b6903d4006a4007137002fc,w3U,w0F,-0x8cbc0064bcaa3860bdd42cdcf8,w0j,wcS,ww,0x2bfacbf1a6ef17ed4f411eedfc,wm,w5Z,wx,w9G,w08,wjF]⟩,⟨[r2S,r2z,r2v,r5F,rN,r2,rq,rg,rf,r5,rb,r0f,r4L,r0Z,r7g,r1I,r56,rT,r2I],[1,0x36a111b96065e57de023098f8,w5,0x120c4ac1778e32d207cbb2dac,w0N,0x1a79230146aace1557b1255654,0x20571ea32894ba8a189b78718,w5Y,w2q,ws,wD,w9C,wc,0xc64cef098d4b004afed944400,wb,wm,wd,w4E,wjG]⟩,⟨[r2S,rd,r2v,r2,r1Y,ra,r3,rf,r5,r1n,rb,rq,r4L,r0Z,r7g,r1I,r56,rT,r0,r7Q],[3,wr,wv,wjH,wg,wr,wjI,wjJ,w0F,w2d,w0j,w4v,ww,wjK,wm,w5Z,wx,w9G,w1g,-0x29b93ff2eaec3204b460d5e9a]⟩,⟨[r2S,rd,r2v,r2,raa,ra,r3,rf,r5,r1n,rb,rq,r4L,r0Z,r7g,r1I,r56,rT,r0,rbG],[3,wr,wv,wjH,wH,wr,wjI,wjJ,w0F,w2d,w0j,w4v,ww,wjK,wm,w5Z,wx,w9G,w1g,0x9e6adc9b981aaf6df7833996]⟩]
theorem QW:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r2S,rq,r3,rd,rX,r10,r2,ra,rf,rY,r5,rp,rb,r7H,r8,r6G,r7E,rb7,rhi,r6b,r0,r2I],[1,wcZ,wd0,w6U,wd1,w5,wjL,w6U,wd2,wg,ws,w2U,w0u,wc,wjM,wb,w5,wm,wd,w4E,w0N,wd3]⟩,⟨[r2S,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rbH,r5,r8,r4Q,rbI,r0g,r56,r5r,r0,r2I],[1,wg,wd4,wm,wd5,w5,w6V,w6V,wd6,wd7,wjN,w0u,wb,ws,wjO,w5,wc,w2U,wd,w4E,w0N,wd8]⟩,⟨[r2S,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r4L,r5,r4Q,r8,r6G,r0g,r56,r5r,r0,r2I],[1,wg,wd9,w4E,wda,w5,w6W,w6W,wdb,wdc,wjP,w0u,wc,ws,w5,wjQ,wb,w2U,wd,wm,w0N,wdd]⟩,⟨[r2S,rY,rq,rT,r0b,r1D,rd,ra,rx,rf,r2,rb,r4L,r5,r8,r6G,r7e,r0g,r56,r4Q,r0,r2I],[1,wg,wjA,w4E,wjC,w5,w9F,w9F,wjB,wjD,0x1b0c81842cf8868012dbeba1c4,w0u,wc,ws,0x25f72567f6ae473f8d97011ac,wb,wm,wjE,wd,w5,w0N,0x54e77c94dbc5851886e8df13c]⟩,⟨[r2S,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r81,r5,r4Q,r6G,r7H,r5r,r0g,r7G,r0,r2I],[1,wg,wcZ,wjR,wd1,w9H,w6U,w6U,wd0,wd2,0xaf759e2feaef1fb6b4c22d0c0,w0u,wjR,ws,w5,wb,wc,wm,w2U,wd,w0N,wd3]⟩,⟨[r2S,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r6G,r5,r81,r4Q,r7H,r0g,r7G,r7e,r0,r2I],[1,wg,wd4,wjS,wd5,w9H,w6V,w6V,wd6,wd7,0xc37759ac410879b04ab65a070,w0u,wb,ws,wjS,w5,wc,w2U,wd,wm,w0N,wd8]⟩,⟨[r2S,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rbI,r5,r4Q,r81,r7F,r0g,r7G,r7e,r0,r2I],[1,wg,wd9,wjT,wda,wjU,w6W,w6W,wdb,wdc,0xe2b1c214b3a896abbe72fb4a0,w0u,wc,ws,w5,wjT,wb,w2U,wd,w4E,w0N,wdd]⟩,⟨[r2S,r8,r3,r79,r2g,raG,r2,ra,rf,rY,r5,r0g,rb,rd,r7F,r4L,r1D,r98,rq,r0,r2I],[1,wjM,wd0,w5,wd1,w9H,wjL,w6U,wd2,wg,ws,w2U,w0u,w6U,wb,wc,wm,wd,wcZ,w0N,wd3]⟩,⟨[r2S,rY,r8,rT,r2g,r1D,rd,ra,r3,r4Q,r2,rb,rf,r5,rbH,r7H,r0g,r98,rq,r0,r2I],[1,wg,wjO,wm,wd5,w9H,w6V,w6V,wd6,w5,wjN,w0u,wd7,ws,wb,wc,w2U,wd,wd4,w0N,wd8]⟩,⟨[r2S,rY,r8,rT,r2g,r1D,rd,ra,r3,r4Q,r2,rb,rf,r5,r7F,r4L,r0g,r98,rq,r0,r2I],[1,wg,wjQ,w4E,wda,wjU,w6W,w6W,wdb,w5,wjP,w0u,wdc,ws,wb,wc,w2U,wd,wd9,w0N,wdd]⟩]
theorem QG:WidePrice73.allOkay73 21 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rmV,rmW],[1,1]⟩]
theorem Qx:WidePrice73.allOkay73 1 C16=true:=by decide +kernel
abbrev C17:_L:=[⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,r8e,rea],[1,4,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r76,r1o,ra],[1,1,2]⟩,⟨[r2,rgP,r5y],[2,1,1]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem QP:WidePrice73.allOkay73 2 C17=true:=by decide +kernel
abbrev C18:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩]
theorem Q2:WidePrice73.allOkay73 3 C18=true:=by decide +kernel
abbrev C19:_L:=[⟨[reB,rtq,rdW,rpB,r9z,rtr],[4,8,-4,4,8,1]⟩]
theorem Q0g:WidePrice73.allOkay73 5 C19=true:=by decide +kernel
abbrev C20:_L:=[⟨[r75,r95,riD,rch,rcV,rfS,riE],[10,-6,10,2,12,-6,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩]
theorem Q05:WidePrice73.allOkay73 6 C20=true:=by decide +kernel
abbrev C21:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩]
theorem Q00:WidePrice73.allOkay73 8 C21=true:=by decide +kernel
abbrev C22:_L:=[⟨[r5m,rck,reg,r7q,rfX,r3,rfY,r9z,ra,rfZ],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[r2,r4D,r48,r3,r1r,rbo,reU,r7f,r7q,reV],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,reY,r9z,reZ,rf0],[16,6,-6,2,6,14,2,12,6,1]⟩,⟨[r2m,r2,rcV,rbJ,r9f,r7,rc6,rmX,rmY,rmZ],[8,56,8,20,24,8,4,-4,24,-1]⟩,⟨[r2m,rpC,r2,rj,rbE,r7,rhj,rpD,r27,rpE],[2,10,14,10,12,2,6,-6,6,1]⟩,⟨[r2,r4D,r48,r1r,rbo,r7f,r7q,reU,r3,reV],[2,-6,6,6,2,12,10,10,14,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,r9z,reZ,reY,rf0],[16,6,-6,2,6,14,12,6,2,1]⟩]
theorem QR:WidePrice73.allOkay73 9 C22=true:=by decide +kernel
abbrev C23:_L:=[⟨[r2q,r0F,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1b,r0],[1,w4F,w1h,wn,w4,w2z,wl,wo,w0,w1,w2,w3,wp]⟩,⟨[r2q,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w4F,w1h,wn,w4,w2z,wl,wp,w8a,w0,w1,w2,w3,w0m]⟩,⟨[r2q,r0F,r6,rc,r1,r2,r5,ry,ro,rh,rF,r0B,r0],[1,w4F,w1h,wn,w4,w2z,wl,wo,w0,w1,w2,w3,wp]⟩,⟨[r2q,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r0B],[1,w4F,w1h,wn,w4,w2z,wl,wp,w8a,w0m,w0,w1,w2,w3]⟩,⟨[r2q,r0F,r6,rc,r1,r2,r5,ry,ro,rh,r19,r1b,r0],[1,w4F,w1h,wn,w4,w2z,wl,wo,w0,w1,w2,w3,wp]⟩,⟨[r2q,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r19,r1b],[1,w4F,w1h,wn,w4,w2z,wl,wp,w8a,w0m,w0,w1,w2,w3]⟩,⟨[r2q,r0F,r6,rc,r1,r2,r5,ry,ro,rh,r19,r0B,r0],[1,w4F,w1h,wn,w4,w2z,wl,wo,w0,w1,w2,w3,wp]⟩,⟨[r2q,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r19,r0B],[1,w4F,w1h,wn,w4,w2z,wl,wp,w8a,w0m,w0,w1,w2,w3]⟩,⟨[r2q,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r0p,r0b,r0y,r0,r5I],[1,w2e,wn,w4,w2r,w8b,wl,w8c,wo,w0,w1,w2,w06,w3,w0m,w9I]⟩,⟨[r2q,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r0p,r0b,r0B,r0,r5I],[1,w2e,wn,w4,w2r,w8b,wl,w8c,wo,w0,w1,w2,w06,w3,w0m,w9I]⟩,⟨[r2q,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r19,r0b,r0y,r0,r5I],[1,w2e,wn,w4,w2r,w8b,wl,w8c,wo,w0,w1,w2,w06,w3,w0m,w9I]⟩,⟨[r2q,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r19,r0b,r0B,r0,r5I],[1,w2e,wn,w4,w2r,w8b,wl,w8c,wo,w0,w1,w2,w06,w3,w0m,w9I]⟩,⟨[r2q,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,rci,r0b,rhe,r0,r8g],[1,w2e,wn,w4,w2r,w8b,wl,w8c,wo,w0,w1,w2,w06,w3,w0m,0x4241125fb051e35e2fa8c6cd3e00]⟩]
theorem QB:WidePrice73.allOkay73 16 C23=true:=by decide +kernel
abbrev C24:_L:=[⟨[r2q,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,rv,rL,rD,rA,rz],[3,w3o,w3p,w0G,w3q,w3r,wY,w09,w3s,w3t,w3u,w0G,wG,wC,wP,wQ,w4G]⟩,⟨[r2q,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,r14,rv,rL,rD,r0B,rz],[3,w3p,w0G,w3q,w3r,wY,w09,w3s,w3t,w3u,w0G,w3o,wG,wC,wP,wQ,w4G]⟩,⟨[r2q,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,r14,rv,rL,r19,rA,rz],[3,w3p,w0G,w3q,w3r,wY,w09,w3s,w3t,w3u,w0G,w3o,wG,wC,wP,wQ,w4G]⟩,⟨[r2q,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,r14,rv,rL,r19,r0B,rz],[3,w3p,w0G,w3q,w3r,wY,w09,w3s,w3t,w3u,w0G,w3o,wG,wC,wP,wQ,w4G]⟩,⟨[r2q,r14,ru,r0I,r12,r01,r1,r3n,r6,r3,r8,rv,rL,rD,rb,rA,rz],[3,w3o,w3p,w3r,w3q,w0G,wY,w3t,w3s,w3u,w0G,wG,wC,wP,w09,wQ,w4G]⟩,⟨[r2q,ru,r0I,r12,r01,r1,r3n,r6,r3,r8,r14,rv,rL,rD,rb,r0B,rz],[3,w3p,w3r,w3q,w0G,wY,w3t,w3s,w3u,w0G,w3o,wG,wC,wP,w09,wQ,w4G]⟩,⟨[r2q,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,rL,rD,rr,rA,r0,rz],[3,wl,w4H,w9J,w3v,w9K,wY,w3X,w1R,w0a,wG,wC,wP,w9L,wQ,w09,w6X]⟩,⟨[r2q,rn,rk,rx,rj,r1,r1H,r4,r9,r0t,rv,rL,rD,rr,r0B,r0,rz],[3,w4H,w9J,w3v,w9K,wY,w3X,w1R,w0a,wl,wG,wC,wP,w9L,wQ,w09,w6X]⟩,⟨[r2q,r0t,r0j,rk,re,r1,r2,r1H,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[3,wl,w9M,w9N,w9O,wY,w9P,w3X,w1R,w0a,wG,wC,wP,w4H,wQ,w09,w6X]⟩,⟨[r2q,r0j,rk,re,r1,r2,r1H,ri,r4,r0t,rv,rL,rD,r0r,r0B,r0,rz],[3,w9M,w9N,w9O,wY,w9P,w3X,w1R,w0a,wl,wG,wC,wP,w4H,wQ,w09,w6X]⟩,⟨[r2q,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,rv,rL,rD,rK,rA,r0,rz],[1,w1a,0xe3d16faa4a3348f118a51616ef00,w3w,0x11310959e5c5f20b5e9f0099a3100,w4,0xb641a48549def1ac4cd61b687d00,0x16fe110cd5aea4e30f3ebdc4fd00,wo,0xbe9e95d5d31f046972a710f8e600,w0,w1,w2,w24,w3,wp,w1l]⟩,⟨[r2q,r1x,r6,re,r1,ru,r8,r3,r4,r9,rv,rL,rD,rn,rA,r0,rz],[1,w1a,w9Q,w24,w4,w9R,w60,0x10cfdd2a554a9e7e337016de6c300,wn,wo,w0,w1,w2,w11,w3,wp,w1l]⟩,⟨[r2q,r7K,r6,re,r1,r4,rn,r1a,rc,rg,rv,rL,rD,r3,rA,r0,rz],[15,0x18c4aa25c9db58d7a216a6b01e80,0xd2d954c472a0e84f2db990bf31400,0x3deba95e78a45e1b1538a0b84c400,w2A,w2f,0x50baf2c4e0a1470c6ddb9d9f3e200,0x36dd1f96703ccd8cfcb50821a180,0xb3df9d6ac8e713b0f6d69f579ea00,0x6f4b35eebc9b12c0baf4552d94c00,w2s,w2t,w2u,0x76598591b09b18ef1f21976d21e00,w2v,w3x,wde]⟩,⟨[r2q,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,rv,rL,rD,re,rA,r0,rz],[1,w1a,w8d,w6Y,w8e,w3w,w4,w8f,0xeee55d34ae48732ddc630c754000,w8g,w0,w1,w2,w24,w3,wp,w1l]⟩,⟨[r2q,r1k,re,rg,r1,r3,r7,r6,rc,r4,rv,rL,rD,rn,rA,r0,rz],[3,w6Z,w3Y,wjV,wY,w8a,w3Y,w9S,w3v,w0a,wG,wC,wP,w9T,wQ,w09,w3y]⟩,⟨[r2q,r1y,re,rn,r6,r7,r1,r3,rg,r4,rv,rL,rD,rc,rA,r0,rz],[3,w9U,w3Y,w11,w9V,0x1fd9213bb6688907d40844d1b6e00,wY,0x27d0e4de1d0c13324f65d768e0000,wjV,w0a,wG,wC,wP,w3v,wQ,w09,w3y]⟩,⟨[r2q,r6,r3,re,r1,ru,rn,r4,r9,r2x,rv,rL,rD,r8,r0B,r0,rz],[1,w9Q,wdf,w24,w4,w9R,w11,wn,wo,w1a,w0,w1,w2,w60,w3,wp,w1l]⟩,⟨[r2q,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,wdg,wjW,0x602c89867aeb0fd594581466531c0,0x808ae7831e663eb0c796b4f5b8400,w25,w1A,wdh,w1A,0x20c9480473ddeb15dde6c9ead9100,w1S,w1T,w1U,wdi,w1V,w2V,w3Z]⟩,⟨[r2q,r1x,r7,r3,r8,r6,r1,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[1,w1a,wdj,wjX,w60,wdk,w4,w11,wn,wo,w0,w1,w2,w24,w3,wp,w1l]⟩,⟨[r2q,r00,r1K,r3,r8,r1,rc,r6,r4,rg,rv,rL,rD,rK,rA,r0,rz],[5,wdg,wdh,0x28c9df6ca0d6df96314acb22252c0,wjY,w25,wjZ,wk0,w1A,wk1,w1S,w1T,w1U,wdi,w1V,w2V,w3Z]⟩,⟨[r2q,rn,r1a,r8,re,r1,rc,r6,r4,r9,rv,rL,rD,r3,rA,r0,rz],[1,w11,w1a,0x3189544b93b6b1af442d4d603d00,w24,w4,0x6d4de8383570a898a6bb8f67bb00,w9W,0x9bb661468bd6e4e017e78bcd3d00,0x17343c872b331e23b895fe32c100,w0,w1,w2,0x6dba3f2ce0799b19f96a10434300,w3,wp,w1l]⟩,⟨[r2q,r00,r1p,r3,r1,rc,r8,r6,r4,rg,rv,rL,rD,re,rA,r0,rz],[1,w6Z,w6Z,0x7affe0cc3f7da18013e15810e300,w4,0x87d92b76f378b564dbaa1f02fb00,0x4c14978a51bebe7b791bdcfb7d00,w9W,wo,0x6ae0d6f25a9dd50f8b122d0fe00,w0,w1,w2,w6Y,w3,wp,w1l]⟩,⟨[r2q,r1w,r8,r3,r6,r1,rc,r00,r4,rg,rv,rL,rD,rK,rA,r0,rz],[65,0x29977df71138c726e23dc0540180,0x1bec31dd073cdd867e1dfb7ed91000,0x225bf5b8ffafbf7fabad942e343f00,0x3af32a544ddcf91d1ab6e8abc41000,wdl,0x374180dd47ee1d369a0fcf735e9000,wdm,wdn,0x2b38eb1160c90f818bb834fe4a2800,wdo,wdp,wdq,0x11b14f8e78153695d4e9a99892ae00,wdr,wds,wdt]⟩,⟨[r2q,r1k,r6,re,r1,rc,rn,r3,r4,r9,rv,rL,rD,r8,rA,r0,rz],[3,w6Z,w9S,w3Y,wY,0x147e9b8a8a051f9c9f432ae373100,w9T,wk2,0x1d32323d3a384aea047b6a367b700,0x459cb59581995a6b29c1fa984300,wG,wC,wP,0x949bfce2bb24150dcc87e820b700,wQ,w09,w3y]⟩,⟨[r2q,r1t,r8,r00,r3,r1,rc,r6,r4,rg,rv,rL,rD,rK,rA,r0,rz],[35,0xa65df7dc44e31c9b88f70150060,0x1008fa2f6a770fc33331a0f78d8800,wk3,0x117057049cb2f3dfd45b1e7e1e3f80,0x2d92f5ed6e52a8ba6b6eb1be6a80d,0x1c00e5ef86ee226deb48fe13341600,0x217dec663fe1ae84139829fd8fca00,0x121dcb062a36642bc108265c1ef400,0x13c635d2b96f7c845481af6e2a4400,0x28bfa5492c80b679657afe03c63aa,0x68649e5e1395b35ebcdc99f319ea,0x16bbc43decd97936aec2c358b04d2,0x8c6e5cc4280dc435cb865b31a0800,0xf9e6e9a6f66d559ff2e071ac7726,0x244a65efc7cf017f305e2856418000,-0xaedf9568b869cf8ee8ab01730ab70]⟩,⟨[r2q,r1y,r3,rn,r6,r1,rc,re,r4,r9,rv,rL,rD,r8,rA,r0,rz],[3,w9U,wk2,w11,w9V,wY,0xddbcabada831c69920786fca3100,w3Y,0x23d5030ce9ba4e1d11b70e1d4b700,0xafc9c29079b98d9bfd7c39054300,wG,wC,wP,0xfec909ddb344483ea042268db700,wQ,w09,w3y]⟩,⟨[r2q,r00,r2N,rj,r6,r1,rr,r2,r4,r9,rv,rL,rD,rx,rA,r0,rz],[1,w1a,w2L,w3w,w4I,w4,w9X,0xa65df7dc44e31c9b88f701500600,wn,wo,w0,w1,w2,wn,w3,wp,w1l]⟩,⟨[r2q,rx,r2,r6,r1,rr,rj,r4,r9,r00,rv,rL,rD,rn,r0B,r0,rz],[1,wn,wdu,w4I,w4,w9X,w3w,wn,wo,w1a,w0,w1,w2,w2L,w3,wp,w1l]⟩,⟨[r2q,r00,r0j,rk,r6,r1,r2,re,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[1,w1a,w9Y,w9Z,w4I,w4,wa0,wa1,wn,wo,w0,w1,w2,w2L,w3,wp,w1l]⟩,⟨[r2q,r0j,rk,r6,r1,r2,re,ri,r4,r00,rv,rL,rD,r0r,r0B,r0,rz],[1,w9Y,w9Z,w4I,w4,wa0,wa1,wn,wo,w1a,w0,w1,w2,w2L,w3,wp,w1l]⟩,⟨[r2q,r2y,re,rc,r6,r1,r0S,r4,r9,rv,rL,rD,r7,rA,r0,rz],[1,w1a,w24,w8e,w8f,w4,w3w,w8g,w8d,w0,w1,w2,w6Y,w3,wp,w1l]⟩,⟨[r2q,re,rc,r6,r1,r0S,r4,r9,r2y,rv,rL,rD,r7,r0B,r0,rz],[1,w24,w8e,w8f,w4,w3w,w8g,w8d,w1a,w0,w1,w2,w6Y,w3,wp,w1l]⟩]
theorem Qd:WidePrice73.allOkay73 17 C24=true:=by decide +kernel
abbrev C25:_L:=[⟨[r2q,r02,r4,rc,r3,r1,ru,r1v,r8,r6,rv,rL,rD,rK,rA,r0,rz],[5,0x2dfc2219ab5d49c61e7d7b89fa0,w1A,w1A,0x59a910d7c4cd252435f1a4fb8b4a0,w25,0x15c830013c03e4302686196f97d40,wk4,wjW,0x71f21cd5e528ee0795d436d3af7c0,w1S,w1T,w1U,0x1d29fb5a3ba08a2bcd6b6988c25c0,w1V,w2V,w3Z]⟩,⟨[r2q,rn,r1x,r8,r7,r3,r1,re,r4,r9,rv,rL,rD,r6,rA,r0,rz],[1,w11,w1a,w60,wdj,wjX,w4,w24,wn,wo,w0,w1,w2,wdk,w3,wp,w1l]⟩,⟨[r2q,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,rv,rL,rD,rK,rA,r0,rz],[5,wdh,wk0,wdg,w09,w25,wjY,wjZ,w1A,wk1,w1S,w1T,w1U,wdi,w1V,w2V,w3Z]⟩,⟨[r2q,r1a,r6,r8,r3,r1,rn,rc,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,w1a,w9W,wk5,w0m,w4,w11,wo,wo,wk6,w0,w1,w2,w24,w3,wp,w1l]⟩,⟨[r2q,r02,r1p,r3,rr,r1,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[11,w61,0x2a786b97967347ad217db2920000,0x3709b6799d86c11e160400c721800,0x6b28d20754add3060f3e3bd259200,0xe52c251ef7910751a733f2d376a5,0xe29330cfd0f695c4cc6cf82613800,0x6d33f99a9a4b0e11718017c97a800,0xb632f28724e13143031022b46a800,0x5b197943927098a18188115a35400,0xcce84677462f7853d26a79ac945a,0x20cf2a75569cc35849fc3062589a,0x72511ca51c0b1112f9c4c05ee442,0x3a289ab063d82f8469e4d48a1be00,0x4e8a66b0d11b0c483663cbf45ff6,0xb67d6e4f5a7757fbebe81b4b58000,-0x36f5cfdf15631558ccc807c511ff0]⟩,⟨[r2q,r1w,r8,r3,r6,r1,rc,r02,r4,rg,rv,rL,rD,rK,rA,r0,rz],[125,0x5eae04748d48e0bf4c1adf8a8180,0x3b7016640fdd04d0769dc4a479a800,0x4bd58ecb089c537ebe625490c83f00,0x70378f5d36d32b6d5408c5a50ad800,0xa2c3b7748a02a3be5b1d9f5eea153,0x6b68cd8bfcee75a9cc891296d54800,wdm,0x40b38bf1722ff809fa8ad2246e8c00,0x556a8335157cfb3fa3fc80e4cd7800,0x9187e0979ef0428cfcb7420d7ad16,0x174d51106d83b3776eba625d1eed6,0x5130e16f727667c34b9302cf07eee,0x2ca4e5b1d9c9a1b292b991b6d56c00,0x37c81d4c20261e8a8f5b3df1ece1a,0x819bfe585be34e7d1a74d9340e8000,-0x2708c3a2cdbc309d9d13e29bf6f690]⟩,⟨[r2q,r1k,r8,rr,re,r1,r6,rn,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w6Z,w3v,wk7,w3Y,wY,w9S,w9T,w1R,w0a,wG,wC,wP,wk8,wQ,w09,w3y]⟩,⟨[r2q,r1t,r8,r3,r6,r1,rc,r02,r4,rg,rv,rL,rD,rK,rA,r0,rz],[65,wk4,0x21ddcdb3d59fc468239428c27ed400,0x262d238da1293ddf5db57eaf683f80,0x3e33002b9b3568ac2463bbb2542e00,wdl,0x3401ab05fa95ada79062fc6cce7200,wk3,wdn,0x24b93f62c6183063785e8ef129ec00,wdo,wdp,wdq,0x16c5692e2d113a11b8a9029043a700,wdr,wds,wdt]⟩,⟨[r2q,r1y,r8,rr,r6,r1,rn,re,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w9U,w3v,wk9,w9V,wY,w11,w3Y,w1R,w0a,wG,wC,wP,wka,wQ,w09,w3y]⟩,⟨[r2q,r0t,rk,rr,r1,rx,rj,r4,r9,r02,rv,rL,rD,rn,r0B,r0,rz],[25,w70,wdv,wdw,w62,wdx,wdy,w71,w63,w72,w64,w65,w66,w73,w67,w68,wa2]⟩,⟨[r2q,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,rv,rL,rD,r0r,rA,r0,rz],[5,wkb,0x5a7c333a161de17a7d918ad784e00,0x36e75b3fab31343fff3b2b0ebfe00,wkc,w25,0x8ec1aa62cb329774234c5bb21dd00,wkd,0x965dd19d99992f708d08dfe2bde00,w1A,w1S,w1T,w1U,0x6c56a82d0efaaf76fb4ac30556a00,w1V,w2V,w3Z]⟩,⟨[r2q,r02,r1K,r0j,rk,r1,r2,r3,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[5,wke,wkf,0xf1eeeb36a5a41a9e62a0400641600,0xc64dd8475e2b15d363e007cc16800,w25,wkg,0x4f1984448caf92cd506c9a6c6a180,w69,w1A,w1S,w1T,w1U,0x6025d426bb63e733f49bbd83e1f00,w1V,w2V,w3Z]⟩,⟨[r2q,r02,r1p,rk,r0j,r1,r2,re,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[5,wkb,wkd,wkc,wkh,w25,wkg,0x51b643fcc32b50003f921b9a70d00,w69,w1A,w1S,w1T,w1U,wki,w1V,w2V,w3Z]⟩,⟨[r2q,r1w,r0j,rk,re,r1,r2,r02,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[5,0x164aa8461530f92a1ad9a3aae40,wkh,0x75767edd57d3af8ec95a6c9652980,0x50d7596a065766449a859b35c3e80,w25,0x1111d8d302d62881c46908b8f73100,wke,w69,w1A,w1S,w1T,w1U,wki,w1V,w2V,w3Z]⟩,⟨[r2q,r1t,r0j,rk,re,r1,r2,r02,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[65,wkf,0xc3eaef2e58f66653f458d3b9937000,0x605d204fbffd26fb62f6c0a51ad200,0x40c21f6a3c85dac05e2f45b0b77600,wdl,0xdf523fe597b86a67e589c208267600,0xf4c274f4470c45213749ea613e00,0x434a16a92f132aeba86769e872f800,wdn,wdo,wdp,wdq,0x4dcb24687171b433d8d9d9d566bc00,wdr,wds,wdt]⟩,⟨[r2q,r0t,rk,r2,r1,r0j,re,ri,r4,r02,rv,rL,rD,r0r,r0B,r0,rz],[25,w70,wdz,wdA,w62,wdB,wdC,w71,w63,w72,w64,w65,w66,w73,w67,w68,wa2]⟩,⟨[r2q,r09,r4,rc,ru,r1,rK,r1v,r8,r3,rv,rL,rD,r6,rA,r0,rz],[15,wkj,w2f,w2f,0x3bf50404b1f6bdeb3bff97d49c300,w2A,wkk,wdD,0x7d4750e048d76bb43590587877200,0x1031a0733ca9664931147f967fd280,w2s,w2t,w2u,0x1540a7d2caec92535044bbda7aab00,w2v,w3x,wde]⟩,⟨[r2q,rn,r1x,rk,r7,r3,r1,r8,r4,r9,rv,rL,rD,r6,rA,r0,rz],[1,w11,w1a,w24,wdj,0x1a206267cbad6ef725637d6e30200,w4,w60,wn,wo,w0,w1,w2,wdk,w3,wp,w1l]⟩,⟨[r2q,r09,r1K,r8,r3,r1,rc,r6,r4,rg,rv,rL,rD,rK,rA,r0,rz],[15,wkj,wdD,0x8ea69c235945a52783143e578a600,0x8358dceee5fcd72b45d4e38762580,w2A,0xc00628b39d3c59cd28cff2ccd2e00,0xe5a89e2ada9dd140865c8da623200,w2f,0x87984c8065459ef91ee6fc17fd400,w2s,w2t,w2u,wkk,w2v,w3x,wde]⟩,⟨[r2q,r1a,r3,r8,rn,r1,rc,r6,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,w1a,w0m,wk5,w11,w4,wo,w9W,wo,wk6,w0,w1,w2,w24,w3,wp,w1l]⟩,⟨[r2q,r09,r1p,r3,rr,r1,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[5,0x7f6942c6c359d707647917b6000,0x1294af1251d26f5bbea6fe1fe000,0x1b817885296b18fb006c8c5cb4800,0x23229d14b3dc5960260b061ec4e00,w25,0x6b835ebd853174cdb765d4e8dc800,0x31a342e92edc4c367968c4fe7d800,w69,w1A,w1S,w1T,w1U,0x1ef5d4af3c522f0d8a9c505c26200,w1V,w2V,w3Z]⟩,⟨[r2q,r1w,r6,r3,r8,r1,rc,r09,r4,rg,rv,rL,rD,rK,rA,r0,rz],[95,wdD,0x55955cd8c2581245375fd728677400,0x3718c2420426097f3507f45f7e3f00,0x33249160747a80d0a61337c3f5a800,0x7bb376f22b72a567b5e350296a391,0x51552734a26e4970334c710519ec00,wdm,0x312c4ba304dcc6bfe75f438c540400,0x4051b7233b23056097da5af18bd000,0x6e9a777d78cb13dbca4dd60a3e9f2,0x11b5a4023ec040b6edc0da1dcfd32,0x3db4825ef0976d946ca2eda79563a,0x24c3ec9017a197e014999f6d6d4600,0x2a64e310e53bb0cfb4a180ff8b11e,0x6280cb8ad531df7dcc6d48ea1f8000,-0x1daa80340cffaa1162e6271a5f8830]⟩,⟨[r2q,r1k,r8,r3,rr,r1,r6,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[3,w6Z,w3v,wk8,wk7,wY,w9S,w9T,w1R,w0a,wG,wC,wP,w3Y,wQ,w09,w3y]⟩,⟨[r2q,r1t,r6,r3,r8,r1,rc,r09,r4,rg,rv,rL,rD,rK,rA,r0,rz],[25,0x8845826b9e81a7e62e589fde830,0x17ec3b2476c5c5cc0dfef96bf8fe00,0xde75ea48f770c6fcc84274b619fc0,0xedc059903f741341da771291e6a00,w62,0x1400a43d6060f4055eeafea000a200,0x1e842e68ff47021065e656215dc0,w63,0xe1fdd4d5fe1eb39f3380f97d50c00,w64,w65,w66,0x9acd276c2d9aeb43b50d91ccbea00,w67,w68,-0x7ce8d86f5f2701f85d0c6ebfe3150]⟩,⟨[r2q,r1y,r8,re,rr,r1,r6,rn,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w9U,w3v,w3Y,wk9,wY,w9V,w11,w1R,w0a,wG,wC,wP,wka,wQ,w09,w3y]⟩,⟨[r2q,r0t,rk,rr,r1,rx,rj,r4,r9,r09,rv,rL,rD,rn,r0B,r0,rz],[15,w6a,wdE,wdF,w2A,wdG,wdH,w6b,w2f,w6c,w2s,w2t,w2u,w6d,w2v,w3x,w8h]⟩,⟨[r2q,r09,r0t,rk,r2,r1,r0j,re,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[15,w6c,w6a,wa3,wa4,w2A,wa5,wa6,w6b,w2f,w2s,w2t,w2u,w6d,w2v,w3x,w8h]⟩,⟨[r2q,r0t,rk,r2,r1,r0j,re,ri,r4,r09,rv,rL,rD,r0r,r0B,r0,rz],[15,w6a,wa3,wa4,w2A,wa5,wa6,w6b,w2f,w6c,w2s,w2t,w2u,w6d,w2v,w3x,w8h]⟩,⟨[r2q,r8,r7,r12,r2P,r1,r6,re,rb,r0t,rv,rL,r19,rc,rA,r0,rz],[3,w11,wkl,wkm,wkn,wY,wko,wkp,w0a,wl,wG,wC,wP,w0a,wQ,w1W,wkq]⟩,⟨[r2q,r8,r7,r12,r2P,r1,r6,re,rb,r0t,rv,rL,r19,rc,r0B,r0,rz],[3,w11,wkl,wkm,wkn,wY,wko,wkp,w0a,wl,wG,wC,wP,w0a,wQ,w1W,wkq]⟩,⟨[r2q,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,rv,r38,r0l,r0y,r1L],[3,w3o,w3p,w0G,w3q,w3r,wY,w09,w3s,w3t,w3u,w0G,wG,wC,wP,wQ,w4G]⟩,⟨[r2q,r14,ru,rb,r12,r01,r1,r3n,r6,r0I,r8,rv,r38,r0l,r3,r0y,r1L],[3,w3o,w3p,w09,w3q,w0G,wY,w3t,w3s,w3r,w0G,wG,wC,wP,w3u,wQ,w4G]⟩]
theorem Qe:WidePrice73.allOkay73 17 C25=true:=by decide +kernel
abbrev C26:_L:=[⟨[r2q,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,r38,r0l,rr,r0y,r0,r1L],[3,wl,w4H,w9J,w3v,w9K,wY,w3X,w1R,w0a,wG,wC,wP,w9L,wQ,w09,w6X]⟩,⟨[r2q,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[3,wl,w9P,w9N,w9M,w9O,wY,w3X,w1R,w0a,wG,wC,wP,w4H,wQ,w09,w6X]⟩,⟨[r2q,r2x,r6,r3,re,r1,ru,rn,r4,r9,rv,r38,r0l,r8,r0y,r0,r1L],[1,w1a,w9Q,wdf,w24,w4,w9R,w11,wn,wo,w0,w1,w2,w60,w3,wp,w1l]⟩,⟨[r2q,r00,rx,r2,r6,r1,rr,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[1,w1a,wn,wdu,w4I,w4,w9X,w3w,wn,wo,w0,w1,w2,w2L,w3,wp,w1l]⟩,⟨[r2q,r00,r0j,rk,r6,r1,r2,re,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[1,w1a,w9Y,w9Z,w4I,w4,wa0,wa1,wn,wo,w0,w1,w2,w2L,w3,wp,w1l]⟩,⟨[r2q,r2y,re,rc,r6,r1,r0S,r4,r9,rv,r38,r0l,r7,r0y,r0,r1L],[1,w1a,w24,w8e,w8f,w4,w3w,w8g,w8d,w0,w1,w2,w6Y,w3,wp,w1l]⟩,⟨[r2q,r02,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[25,w72,w70,wdv,wdw,w62,wdx,wdy,w71,w63,w64,w65,w66,w73,w67,w68,wa2]⟩,⟨[r2q,r02,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[25,w72,w70,wdz,wdA,w62,wdB,wdC,w71,w63,w64,w65,w66,w73,w67,w68,wa2]⟩,⟨[r2q,r09,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[15,w6c,w6a,wdE,wdF,w2A,wdG,wdH,w6b,w2f,w2s,w2t,w2u,w6d,w2v,w3x,w8h]⟩,⟨[r2q,r09,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[15,w6c,w6a,wa3,wa4,w2A,wa5,wa6,w6b,w2f,w2s,w2t,w2u,w6d,w2v,w3x,w8h]⟩,⟨[r2q,r14,ru,r8,r12,r0I,r1,rb,r3n,r3,r01,rv,r2V,r0l,r0y,r6,r1Z],[3,w3o,w3p,w0G,w3q,w3r,wY,w09,w3t,w3u,w0G,wG,wC,wP,wQ,w3s,wkr]⟩,⟨[r2q,r14,ru,r0I,r12,r3,r1,r3n,r6,r8,r01,rv,r2V,r0l,rb,r0y,r1Z],[3,w3o,w3p,w3r,w3q,w3u,wY,w3t,w3s,w0G,w0G,wG,wC,wP,w09,wQ,wkr]⟩,⟨[r2q,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,r2V,r0l,rr,r0y,r0,r1Z],[3,wl,w4H,w9J,w3v,w9K,wY,w3X,w1R,w0a,wG,wC,wP,w9L,wQ,w09,wks]⟩,⟨[r2q,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[3,wl,w9P,w9N,w9M,w9O,wY,w3X,w1R,w0a,wG,wC,wP,w4H,wQ,w09,wks]⟩,⟨[r2q,r2x,r6,r3,re,r1,ru,rn,r4,r9,rv,r2V,r0l,r8,r0y,r0,r1Z],[1,w1a,w9Q,wdf,w24,w4,w9R,w11,wn,wo,w0,w1,w2,w60,w3,wp,wa7]⟩,⟨[r2q,r00,rx,r2,r6,r1,rr,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[1,w1a,wn,wdu,w4I,w4,w9X,w3w,wn,wo,w0,w1,w2,w2L,w3,wp,wa7]⟩,⟨[r2q,r00,r0j,rk,r6,r1,r2,re,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[1,w1a,w9Y,w9Z,w4I,w4,wa0,wa1,wn,wo,w0,w1,w2,w2L,w3,wp,wa7]⟩,⟨[r2q,r2y,re,rc,r6,r1,r0S,r4,r9,rv,r2V,r0l,r7,r0y,r0,r1Z],[1,w1a,w24,w8e,w8f,w4,w3w,w8g,w8d,w0,w1,w2,w6Y,w3,wp,wa7]⟩,⟨[r2q,r02,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[25,w72,w70,wdv,wdw,w62,wdx,wdy,w71,w63,w64,w65,w66,w73,w67,w68,wkt]⟩,⟨[r2q,r02,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[25,w72,w70,wdz,wdA,w62,wdB,wdC,w71,w63,w64,w65,w66,w73,w67,w68,wkt]⟩,⟨[r2q,r09,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[15,w6c,w6a,wdE,wdF,w2A,wdG,wdH,w6b,w2f,w2s,w2t,w2u,w6d,w2v,w3x,wku]⟩,⟨[r2q,r09,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[15,w6c,w6a,wa3,wa4,w2A,wa5,wa6,w6b,w2f,w2s,w2t,w2u,w6d,w2v,w3x,wku]⟩,⟨[r2A,r2,r1c,rf,rj,r1,r0b,r5,rb,rG,r7D,r6l,ri,r0G,r0,r0v],[1,0x3457ebfa25e506979334f5c327e00,wn,0x33359e963fcf7d53a4ce1cb05f000,wkv,w4,w1h,wl,wo,w0,w1,w2,wkw,w3,w0m,0x151c35034de1c4194b54d2f7ca39e]⟩,⟨[r2A,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,rG,r7D,r17,r3,r0G,r0,r0v],[1,w06,wdI,w4J,w4K,w4,w06,w6e,wl,wn,wo,w0,w1,w2,w06,w3,w0m,w6f]⟩,⟨[r2A,rd,rz,r2,r1,ra,rf,r1c,r5,ri,rb,rG,r4P,r17,r3,r0G,r0,r0v],[1,w06,w8i,w4K,w4,w06,w4J,w6e,wl,wn,wo,w0,w1,w2,w06,w3,w0m,w6f]⟩,⟨[r2A,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rh,r9k,r17,r3,r0G,r0,reb],[1,wl,w06,w6e,w4J,w4K,w4,w06,w6f,wn,wo,w0,w1,w2,w06,w3,w0m,wdI]⟩,⟨[r2A,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rG,r9k,r17,r3,r0G,r0,r1Z],[1,wl,w06,w6e,w4J,w4K,w4,w06,w6f,wn,wo,w0,w1,w2,w06,w3,w0m,wdI]⟩,⟨[r2A,r2z,rq,r3,rr,r0z,r2,r5,ry,r7t,rY,r7P,r9l,r1n,r0,r62],[1,w1h,wdJ,w2e,w1X,w1K,0x1224d63e6158943ee66d912c8e00,wl,wo,w3,w4,w2,w0,wn,wp,w1]⟩,⟨[r2A,rd,rq,ri,r0z,ra,r2,rf,r5,r0w,ry,r7t,rY,r7P,r9l,r0Z,r0,r62],[1,w06,w6g,w2W,w1K,w06,0x2dcf49e884d2271c63dc8acdc2600,w2e,wl,w74,wo,w3,w4,w2,w0,w6e,wp,w1]⟩,⟨[r2A,r2z,rq,r3,rN,r2,r0z,rg,rf,r5,rb,r7t,rY,r7P,r9l,r0Z,r62],[1,w1h,wdJ,wkw,w0m,0x28cb78a55f515a6e3593a76ecd600,w1K,w4L,wkv,wl,wp,w3,w4,w2,w0,wn,w1]⟩,⟨[r2A,rn0,rY,rd,r3,r0z,ra,r4l,ri,r2,r0I,ry,rG,r0l,r0y,r5,r07,r0],[1,w6e,w4,w06,wdK,w1K,w06,w8i,wa8,w2z,w06,wkx,w0,w1,w2,wl,w3,wp]⟩,⟨[r2A,r8A,rb,rf,rd,riG,r0z,rN,r7,rg,r5,rG,r0l,r0y,ra,r07,rY,r4l],[1,wdL,wp,wdM,w4M,wdN,w1K,w0m,wdO,w4L,wl,w0,w1,w2,w4M,w3,w4,wdP]⟩]
theorem Qf:WidePrice73.allOkay73 17 C26=true:=by decide +kernel
abbrev C27:_L:=[⟨[r2A,rN,r8A,r2,r4l,r0z,rr,r5,rb,rg,r3,rG,r0l,r0y,riH,r07,rY],[1,w0m,wn,w2r,w8j,w1K,w1X,wl,wp,w4L,wa9,w0,w1,w2,w1h,w3,w4]⟩,⟨[r2A,r2,r5,rd,rU,rY,r0z,ra,rr,rg0,rf1,ry,rh,rD,rA,r0G,r0,r5s],[1,w2z,wl,w06,w2W,w4,w1K,w06,wa8,w2e,wdK,wo,w0,w1,w2,w3,wp,w8i]⟩,⟨[r2A,ra,r5,rU,rbJ,r0z,rd,rf,rY,r8K,ry,rh,rD,rA,r7,r0G,r0,r5s],[1,w4M,wl,w2W,wdN,w1K,w4M,wdM,w4,wdL,wo,w0,w1,w2,wdO,w3,wp,wdP]⟩,⟨[r2A,rY,r8K,r5,rU,r2,r0z,rr,r3,ry,rh,rD,rA,rcW,r0G,r0,r5s],[1,w4,wn,wl,w2W,w2r,w1K,w1X,wa9,wo,w0,w1,w2,w1h,w3,wp,w8j]⟩,⟨[r2A,rd,rY,r8p,r7,rbJ,r5,r0z,ra,r8K,ri,ry,rh,rD,rA,r0G,r0,r5s],[3,w2r,wY,0xa345fade74f387ce38536e4b5f600,0x2fb16145bb80b01b2e018e6fac800,0x3517b5f3767e06526ef3205249200,w1m,wdQ,w2r,0x4eefd3185cfb18cb7bb0ee3461600,wdR,w0a,wG,wC,wP,wQ,w09,-0x3af6a4e3e5e7cec5f6684e2dfef0]⟩,⟨[r2A,r2,r5,rg,rd,rb,r0z,ra,rr,rg0,rN,rf1,rh,rD,rA,r0G,rY,r5s],[1,w2z,wl,w4L,w06,wp,w1K,w06,wa8,w2e,w0m,wdK,w0,w1,w2,w3,w4,w8i]⟩,⟨[r2A,ra,r5,rg,rbJ,r0z,rd,rf,rb,rN,r8K,rh,rD,rA,r7,r0G,rY,r5s],[1,w4M,wl,w4L,wdN,w1K,w4M,wdM,wp,w0m,wdL,w0,w1,w2,wdO,w3,w4,wdP]⟩,⟨[r2A,rY,r8K,r5,rg,r2,r0z,rr,rb,rN,r3,rh,rD,rA,rcW,r0G,r5s],[1,w4,wn,wl,w4L,w2r,w1K,w1X,wp,w0m,wa9,w0,w1,w2,w1h,w3,w8j]⟩,⟨[r2A,rf,r5,r7,rcl,r0z,ra,rY,r7S,rd,rU,ry,rG,r19,r0B,r2R,r0,r42],[3,w40,w1m,waa,wab,wdQ,w2M,wY,wky,w2M,wdR,w0a,wG,wC,wP,wQ,w09,wkz]⟩,⟨[r2A,r3,r2,r7S,rU,r0z,rr,rY,r5,rcm,ry,rG,r19,r0B,r2R,r0,r42],[1,w2e,w2r,wn,w2W,w1K,w1X,w4,wl,w1h,wo,w0,w1,w2,w3,wp,w8j]⟩,⟨[r2A,rkV,r0I,rd,ri,r0z,rY,r2,r3,ra,ry,rG,r19,r0B,r5,r2R,r0,r42],[1,w6e,w06,w06,wa8,w1K,w4,w2z,w2e,w06,wkx,w0,w1,w2,wl,w3,wp,w8i]⟩,⟨[r2A,rf,rN,rb,rcl,r0z,ra,rY,r7S,rd,rg,r5,rG,r19,r0B,r2R,r7,r42],[3,w40,w1W,w09,wab,wdQ,w2M,wY,wky,w2M,wdS,w1m,wG,wC,wP,wQ,waa,wkz]⟩,⟨[r2A,rb,r2,r7S,rcm,r0z,rr,rY,rN,rg,r5,rG,r19,r0B,r2R,r3,r42],[1,wp,w2r,wn,w1h,w1K,w1X,w4,w0m,w4L,wl,w0,w1,w2,w3,w2e,w8j]⟩]
theorem QC:WidePrice73.allOkay73 17 C27=true:=by decide +kernel
abbrev C28:_L:=[⟨[r2A,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rG,r7D,r6l,r0G,r0,r0v],[5,0x5650576c46551616e8cc54491200,w1Y,w1Y,w1Z,w75,w25,w1Z,w76,w1Y,w11,w1A,w41,w1S,w1T,w1U,w1V,w77,w78]⟩,⟨[r2A,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r7D,r17,r0G,r0,r0v],[5,w1Z,wkA,w1Y,w76,w75,w25,w1Z,w1Y,w1Y,w11,w1A,w41,w1S,w1T,w1U,w1V,w77,w78]⟩,⟨[r2A,rd,rz,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r4P,r17,r0G,r0,r0v],[5,w1Z,w8k,w1Y,w76,w75,w25,w1Z,w1Y,w1Y,w11,w1A,w41,w1S,w1T,w1U,w1V,w77,w78]⟩,⟨[r2A,r5,rd,r1O,rp,rf,r2,r1,ra,r3,r0v,rb,rg,rh,r9k,r17,r0G,r0,r1L],[5,w11,w1Z,w1Y,w1Y,w1Y,w75,w25,w1Z,w76,w78,w1A,w41,w1S,w1T,w1U,w1V,w77,wkA]⟩,⟨[r2A,r0q,r1O,rp,rf,r2,rj,r67,rY,r1q,rb,rG,r9k,r17,rg,r0G,r0,r1Z],[2,0x153c35cbcb39a3d690bed9490000,w1K,0xc0ac00d77070c25a78103e802a53,0x64681fa5539987ddfeacfc36a55ad,0x75c1820bab5536f7f61fe96e1b1ad,0x24776a13c0e1feb5cbcf8e2547a53,0x663825b70b3a4e8f6ba806d79b5a,0x29aaef79fe7775b1c14f436c441e,wkB,wn,0x2541812cf57cfe9ae0707336a69c,0x5f71efe0fbf6955dee808cc101c,w6h,0x2ffb6f88cec32c1deaea85168ef9,0xe47b594831c30c74fb50dcf5744,0x109dcf7681759727b64001cec0800,0x7213184e519a48c60faa30c67bf4]⟩,⟨[r2A,r1q,r0q,rf,rp,rj,r67,r33,rb,rY,ri,r2,rG,r2Q,r17,r0G,r0,rbc],[1,wdT,wl,wkC,wl,wkD,wkE,w1K,wo,w4,wkF,wkG,w0,w1,w2,w3,w0m,wkH]⟩,⟨[r2A,r1q,r0q,rf,rp,rj,r67,r33,ri,rY,r2,rb,rG,r4P,r17,r0G,r0,r3W],[1,wdT,wl,wkC,wl,wkD,wkE,w1K,wkF,w4,wkG,wo,w0,w1,w2,w3,w0m,wkH]⟩,⟨[r2A,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rf2,rbF,r0y,r79,r3,r0G,r0,r0v],[1,w06,w6g,w4K,wac,w4,w06,w4J,wl,wn,wo,wkI,w1,w2,w0,w06,w3,w0m,w6f]⟩,⟨[r2A,rd,rq,r2,r1,ra,rf,r5,ri,rb,r9m,rf3,r0v,r0B,rT,r3,r07,r0,r9A],[1,w06,w6g,w4K,w4,w06,w4J,wl,wn,wo,w1,wac,w6f,w2,wac,w06,w3,w0m,w0]⟩,⟨[r2A,rd,rq,r2,red,r1,ra,rf,r5,ri,rb,r0v,rT,r0B,r79,r3,r07,r0,r62],[1,w06,w6g,w4K,wkI,w4,w06,w4J,wl,wn,wo,w6f,wac,w2,w0,w06,w3,w0m,w1]⟩,⟨[r2A,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0v,rm,r5,rh,rhf,r17,r07,r0,r1L],[3,0x53e7983706a4d66ef8f7694b41700,0xa1a911c701b356ebd53f1624c5000,w0a,wn,w40,w2M,wY,w2M,w4M,0x46ff8e7f70cdb50affbdbcef8d0da,-0x3586458287d19ee6329e371e05b00,w1m,wG,wC,wP,wQ,w1W,wad]⟩,⟨[r2A,rhk,rm,rf,ra,rd,r1,rX,rp,r0v,r5,r7,ry,rG,r0l,r0y,r07,r0,r4l],[3,0x3eedb22944fba0d33ab98ef871140,-0x4a802b90497ad481f0dc1170d60c0,0x1568759cd2fcce2f81e8f11e8cec0,wkJ,wkJ,wY,0x295fa2607151e2d2d907ae0a370c0,w2W,0x70f35a9af42020427c3971952dc5a,w1m,0x1f640bfea22758812d784f9461fc0,w0a,wG,wC,wP,wQ,w09,0xd27ec1e17c07c5ad1fd160c1f2b0]⟩,⟨[r2A,r8A,rm,r2,r3G,r0z,r4l,r5,rf,ry,r3,rG,r0l,r0y,rU,r07,r0,rY],[1,w1Z,w1h,0x55787529fe0df846ab095929c6e00,w1h,0x21cfe35a477aca3af9b7b2fc27a53,wkK,wl,w1X,wo,w1h,w0,w1,w2,w2W,w3,wp,w4]⟩,⟨[r2A,r4l,r9s,rd,rf,r1,ra,rm,r0v,r5,rU,ry,rG,r0l,r0y,r3,r07,r0,r2],[5,w8k,w1Y,w1Z,0x7a7a823915a22d6002bfc6dc92000,w25,w1Z,w74,w78,w11,wkL,w1A,w1S,w1T,w1U,0x1215156667a68ba48cf9b949c0000,w1V,w2V,0x95ba1b07a5a3213964f5194cc2e00]⟩,⟨[r2A,r0v,rm,rn1,r3w,ri,r1,ra,r4l,rd,rf,r7,ry,rG,r0l,r0y,r5,r07,r0],[1,wkM,wkN,wkO,0x18d563dac328f180a59eb07af2040,w2W,w4,wae,wkP,wae,wkQ,0x208c5f74c628694a74605ccb35540,wo,w0,w1,w2,wl,w3,wp]⟩,⟨[r2A,rN,rm,rb,ra,rd,r1,rX,rg,r0v,r5,rf,rhk,rG,r0l,r0y,r07,rp,r4l],[1,w0m,wkN,wp,wae,wae,w4,0x18413a1fb128691c022aa9df88580,0x1ca080fcb62b77e14b1e3edae040,wkM,wl,wkQ,wkO,w0,w1,w2,w3,0x9429bb12008864a374069b69ac0,wkP]⟩,⟨[r2A,rm,r0q,r8K,ri,r2,r0z,r0w,rf,rY,ry,rh,rD,rA,r28,r0G,r0,r5s],[1,wdT,wl,wkR,w2W,0x5a6217af151fa13cfb6f039751600,wkB,-0x3a9c7fd25c1a715d4472f052e1800,0x51b5667be941c9afffb58cfb96800,w4,wo,w0,w1,w2,0x12d925d2d46f7c7b1f62e90572800,w3,wp,-0x3016ddaa112e066239790b3125d0]⟩,⟨[r2A,r1C,rpF,rcW,rm,r2,rY,r0z,rts,rr,ri,r5s,rh,rD,rA,rb,r0G,ry],[1,wl,waf,wkS,w11,w2r,w4,wkT,0x1f6e20548a69269a702951fb12000,wkU,wkV,wkW,w0,w1,w2,wp,w3,wkX]⟩,⟨[r2A,r1C,r2,rm,rtt,rf,r0z,r3,rY,ri,rb,rh,rD,rA,rcW,r0G,ry,r5s],[1,wl,0x44451452fe5041787fc418b9e7e00,w11,w0G,wkU,wkT,0x255851a6169090b470620281c800,w4,wkV,wp,w0,w1,w2,wkS,w3,wkX,wkW]⟩,⟨[r2A,r7,rd,rcn,rX,rm,r1,ra,r5,r0v,rf,rp,ry,rG,r19,r0B,r2R,r0,r42],[3,0xb239565eedc7cfc3612947d814800,w2M,wag,0x684d5489b64d83a613c13d02a8200,wdU,wY,w2M,w1m,wdV,w40,w2W,w0a,wG,wC,wP,wQ,w09,wad]⟩,⟨[r2A,rf,rm,r2,rd,r28,r5,r1,r0w,ra,r0v,rU,ry,rG,r19,r0B,r2R,r0,r42],[5,0x8c8f979f7d48b9048fb9802652000,w74,wag,w1Z,w74,w11,w25,-0x1215156667a68ba48cf9b949c0000,w1Z,w78,wkL,w1A,w1S,w1T,w1U,w1V,w2V,w8k]⟩,⟨[r2A,rm,rd,r3w,r7,r1,rkW,rf,r0v,ra,r0d,ry,rG,r19,r0B,r5,r2R,r0,r42],[3,wdU,w2M,wab,waa,wY,wag,w40,wdV,w2M,wdR,w0a,wG,wC,wP,w1m,wQ,w09,wad]⟩,⟨[r2A,r7,rd,rb,rX,rm,r1,ra,r5,r0v,rN,rg,rf,rG,r19,r0B,r2R,rcn,r42],[3,waa,w2M,w09,wab,wdU,wY,w2M,w1m,wdV,w1W,wdS,w40,wG,wC,wP,wQ,wag,wad]⟩,⟨[r2A,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rh,r2Q,r1d,r07,r2,r2a],[21,wdW,wdX,wdY,wdZ,we0,we1,we2,we3,w79,we4,w79,we5,we6,we7,we8,we9,-0xae9a1d5d217b04876358d36fc1a10]⟩,⟨[r2A,r13,rp,re,r1Q,rE,r1,r0v,rj,r4,rg,rh,r2Q,r1d,rcX,r07,r0,r2a],[3,w61,0x9582a6d45d0d45604823c3fae2100,0x1329a8b7d2e398a531213c3319f00,w3X,0x15b2ba4021abb84c6eaad93e3e300,wY,0x32bdec7ae7d95870552cb3ac7a6da,0xa3341049cabf0283e8ee853b09700,w0a,0x18ed726b552ea659a34acb6d6b7b00,wG,wC,wP,0xc2c6b373939c1224abf21c2a56200,wQ,w09,w3y]⟩,⟨[r2A,r13,rm,rr,rhl,rf,r0z,r1Q,rY,r4,r9,rh,r2Q,r1d,r6M,r07,r0,r2a],[31,w4M,0x44f07128b3b69a3ef72d8c58745700,0x4493a099836a8d2275c98e88d31400,0x3559adb7ca9a7565712f2856b4600,0x285ba81bb0e1024113330194dfac00,0x9ea36be7d06ee12fe75df3f296ce0d,0x2dd6b09612606275cefd08f5c27900,0x285d97fe2e83ba043344c950e1fd1,0x201784e65967aa219f15c04b6a0800,0x100bc2732cb3d510cf8ae025b50400,0x241775238dd116a6096cef9cf1672,0x5c766061f416e0b2ff0c885af9b2,0x1422a67ffdaaad306ee704cae54ba,0x1fbab457291b9d051db1c27bc8c500,0xdd577e7df034f4115376560dc89e,0x2024a36dfa1dbf7f4818e1e5ff8000,-0x1a5a3ae68bcecfb8119f0f6dce7230]⟩,⟨[r2A,rm,r3,rr,r6M,r0z,rY,rhm,r2,r4,r9,rh,r2Q,r1d,r1Q,r07,r0,r2a],[1,wkY,wa9,w1X,0x16567e424f5e4eec3abad8dd7cc00,0x1643700580e71e119c1664a7cd253,w4,wl,w2r,wn,wo,w0,w1,w2,wkY,w3,wp,wkK]⟩,⟨[r2A,r13,rm,rH,r0w,r2,r0z,rf,rY,ri,r4,rh,r2Q,r1d,r28,r07,r0,r2a],[3,w61,wah,wkR,-0xb115d9850d4459c56dac6da982800,0x4d55e0edd1d827b275ddb974fa200,w8l,w40,wY,w1R,w0a,wG,wC,wP,wai,wQ,w09,w3y]⟩,⟨[r2A,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rh,r2Q,r1d,rm,r07,r0,r2a],[9,wea,web,wec,wed,wee,wef,weg,weh,wei,wej,waj,w2B,wak,wek,wal,wam,-0x2cf7aa139d2285d44a751da13d450]⟩,⟨[r2A,r0K,r2,rY,rm,rE,r0L,r0z,r3,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[1,wl,w4N,w4,w4O,w4P,w0G,w4Q,w4R,wn,wo,w0,w1,w2,w1X,w3,wp,wkZ]⟩,⟨[r2A,r0K,r3,r2,r0L,rm,r0z,rY,rE,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[1,wl,w4R,w4N,w0G,w4O,w4Q,w4,w4P,wn,wo,w0,w1,w2,w1X,w3,wp,wkZ]⟩,⟨[r2A,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rG,r6F,r17,r0G,r2,r3W],[21,wdW,wdX,wdY,wdZ,we0,we1,we2,we3,w79,we4,w79,we5,we6,we7,we8,we9,wl0]⟩]
theorem Qg:WidePrice73.allOkay73 18 C28=true:=by decide +kernel
abbrev C29:_L:=[⟨[r2A,r13,rm,r2,r1Q,r3,r0z,rY,rf,r4,r9,rG,r6F,r17,rH,r0G,r0,r3W],[3,w61,wah,wel,wai,wem,w8l,wY,wen,w1R,w0a,wG,wC,wP,waf,wQ,w09,wan]⟩,⟨[r2A,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rG,r6F,r17,rm,r0G,r0,r3W],[9,wea,web,wec,wed,wee,wef,weg,weh,wei,wej,waj,w2B,wak,wek,wal,wam,wl1]⟩,⟨[r2A,r0K,r2,r3,rm,rE,r0z,r0L,rY,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[1,wl,w4N,w4R,w4O,w4P,w4Q,w0G,w4,wn,wo,w0,w1,w2,w1X,w3,wp,w7a]⟩,⟨[r2A,r0K,r2,rY,r0L,r3,r0z,rm,rE,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[1,wl,w4N,w4,w0G,w4R,w4Q,w4O,w4P,wn,wo,w0,w1,w2,w1X,w3,wp,w7a]⟩,⟨[r2A,r1C,rY,r3,rf,rm,r0z,rb,r6c,rH,rE,rp,rG,r4P,r17,r0G,r2,r4T],[21,wdW,wdX,we4,wdZ,wdY,we1,we0,we3,w79,we2,w79,we5,we6,we7,we8,we9,wl0]⟩,⟨[r2A,r13,rm,rf,r1Q,r3,r0z,rY,r2,rH,r4,r9,rG,r4P,r17,r0G,r0,r4T],[3,w61,wah,wen,wai,wem,w8l,wY,wel,waf,w1R,w0a,wG,wC,wP,wQ,w09,wan]⟩,⟨[r2A,r29,r2,rY,rX,r0z,rE,r40,rr,r4,r9,rG,r4P,r17,rm,r0G,r0,r4T],[9,wea,wef,web,wec,wee,wed,weg,weh,wei,wej,waj,w2B,wak,wek,wal,wam,wl1]⟩,⟨[r2A,r0K,rE,r3,rm,r0L,r0z,r2,rY,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[1,wl,w4P,w4R,w4O,w0G,w4Q,w4N,w4,wn,wo,w0,w1,w2,w1X,w3,wp,w7a]⟩,⟨[r2A,r0K,r2,rY,r0L,r3,r0z,rm,rE,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[1,wl,w4N,w4,w0G,w4R,w4Q,w4O,w4P,wn,wo,w0,w1,w2,w1X,w3,wp,w7a]⟩,⟨[r2A,rp,rm,r3,r0f,r2,rfT,ra,rf,rd,r5,rb,rg,rG,rD,rA,r07,r0,r5a],[5,w1Y,w74,w76,wl2,w75,w8k,w1Z,w1Y,w1Z,w11,w1A,w41,w1S,w1T,w1U,w1V,w77,wl3]⟩,⟨[r2A,rd,r2,rp,r0f,rm,r3,ra,r5,r5a,rf,rb,rg,rh,rD,rA,r07,r0,rfU],[5,w1Z,w75,w1Y,wl2,w74,w76,w1Z,w11,wl3,w1Y,w1A,w41,w1S,w1T,w1U,w1V,w77,w8k]⟩,⟨[r2A,r1C,r0f,r2,r0q,r3,rE,rH,rf,r5a,rb,rp,rG,rD,rA,r07,rm,r5J],[9,0x42773dda05d65c9ed900073b0200,-0xbb8135a4f919919fe5e4af673287,0x9ff00785f22799622c7fe4a778400,0x1d17b43b0cad04a6b25aca8d7e00,0x34ef4df936abf1e627bb8ad014800,0x76af11ad7884d534972c8a21a9400,0x2034ffb2f6c5cbfb603de4f149000,0x15558f99e5c5ffd92b44e2e81d7400,0x1334a964c727d6ceb114fbe82f9ceb,wam,0x23d7f63a585b6c9036893e42f8c00,waj,w2B,wak,wal,0x156cbfd65e3d0e0499df20f0d4b800,0x3c487b9cac9511e6acd419e926450]⟩,⟨[r2A,r13,r2,r0f,r3,rm,r1Q,r5a,rf,r4,r9,rG,rD,rA,rH,r07,r0,r5J],[3,w61,wel,wl4,wem,wah,wai,w8l,wen,w1R,w0a,wG,wC,wP,waf,wQ,w09,wan]⟩,⟨[r2A,r29,r0f,r5a,r5u,rH,r2,rf,rj,r4,r9,rG,rD,rA,rm,r07,r0,r5J],[3,w61,wl4,w8l,0xfbdd5998fe522754d3f910b41800,0x199dbe83371679c9a1984ebc50000,0x438a48520ab87dd66105b3ed15200,0x561dc7ee621d00781a96b0f12c000,0xa1cd9d347665fbd12dae62c8b000,w1R,w0a,wG,wC,wP,-0x9f43937874304cc93d975da38000,wQ,w09,wan]⟩,⟨[r2A,r0K,rE,r2,rm,r0L,r5a,r0f,rf,r3,r4,r9,rG,rD,rA,r07,r0,r5J],[1,wl,w4P,w4N,w4O,w0G,w4Q,w8m,w1X,w4R,wn,wo,w0,w1,w2,w3,wp,w7a]⟩,⟨[r2A,r0K,r0f,r3,r0L,rf,rm,r5a,r2,rE,r4,r9,rG,rD,rA,r07,r0,r5J],[1,wl,w8m,w4R,w0G,w1X,w4O,w4Q,w4N,w4P,wn,wo,w0,w1,w2,w3,wp,w7a]⟩,⟨[r2A,rp,r1Y,r3,rfV,r2,rm,ra,rf,rd,r5,rb,rg,rG,rD,rA,r07,r0,r7Q],[15,wl5,w25,0xedf70388d766e6fdab0cd6281b000,0x2250c381d4449d5c7c94a6c0634d0,0x109768dc150761f9c2abfa19b6da00,-0xb7b7c355a0734410041faa4adb000,w4S,wl5,w4S,w2L,w2f,0x12eb3451a0c26b78ed9a6155ee8800,w2s,w2t,w2u,w2v,wao,-0xc83402e546403120992ea32913ad8]⟩,⟨[r2A,r5,r1Y,r2,rp,r3,rm,rH,ra,rf,r7Q,rb,rd,rh,rD,rA,r07,r0,rX],[3,w1m,w4,0x36f8968dd2e48b6ee5aeeaf201880,wn,0x400421f97316ebf24340b9243db00,-0x12712532487afdf402a5fc5307e80,0x16e082568d831392fdb86f2aecde0,wl6,0x145205cca4e183107961c6f2c0500,-0x36ffcd69207ea81bbe23b9055bf8,w0a,wl6,wG,wC,wP,wQ,w1W,wl7]⟩,⟨[r2A,rfW,r7Q,r2,rE,rf,rm,r0q,r3,rY,rH,rp,rb,rG,rD,rA,r07,r0],[3,0x904498fe338a1326ac6b21937170,0x2b598957af326032ef8c55856def9,0x36b27e76862c550eb35aa1b3b8200,0x142ce92f912316b8886ed69a02800,0x65c820ed6bf5bcb0aa412aa42e800,0x2df41c01e26232ae2af4367990000,w1m,0x4b8951358333066b862106baa000,wY,0xc94fa81b5f9aa1f50c668f59f800,wn,w0a,wG,wC,wP,wQ,w1W]⟩,⟨[r2A,rp,rm,r3,rH,raa,rf,ra,r2,rd,r5,rb,rg,rG,rD,rA,r07,r0,rbG],[1,wl8,-0x625b710c2d3a9fc00e1fec657f80,0x15f700dbefd47b04e8a9814152080,0x7a02b722f2bb130ff3d7a63a44a0,w4,wl8,wl9,w2z,wl9,wl,wo,wl7,w0,w1,w2,w3,w0m,0x4719f4fb60266235446d1ddb29e]⟩]
theorem Qu:WidePrice73.allOkay73 18 C29=true:=by decide +kernel
abbrev C30:_L:=[⟨[r2A,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rf4,rbF,r0y,r7E,r0G,r0,r0v],[15,weo,wep,w4S,w41,wap,w2A,w4S,weq,wer,w2L,w69,w2f,wla,w2t,w2u,w2s,w2v,wao,wes]⟩,⟨[r2A,rq,r3,rd,rX,r1,ra,rf,r2,r5,rp,rb,r9m,rf5,r0v,r0B,r10,r07,r0,r9A],[15,weo,wep,w4S,w41,w2A,w4S,weq,wer,w2L,w69,w2f,w2t,wap,wes,w2u,wap,w2v,wao,w2s]⟩,⟨[r2A,rq,r3,rd,rX,rf6,r1,ra,rf,r2,r5,rp,rb,r0v,r10,r0B,r7E,r07,r0,r62],[15,weo,wep,w4S,w41,wla,w2A,w4S,weq,wer,w2L,w69,w2f,wes,wap,w2u,w2s,w2v,wao,w2t]⟩,⟨[r2A,rq,rx,rd,r0b,r10,r0z,ra,rf,r2,r5,rp,rb,r7t,rY,r7P,r7E,r8,r0,r62],[1,wlb,wlc,waq,wld,w0,0x1669c657cf432418658f985c8fe3,waq,wle,0x2e750d1addc8c8f792b77b0c9a510,wl,wlf,wo,w3,w4,w2,w0,0x67b96107e238862098a32fec32e8,w0m,w1]⟩]
theorem Q04:WidePrice73.allOkay73 19 C30=true:=by decide +kernel
abbrev C31:_L:=[⟨[r2A,rd,rq,r2,rT,rf,ra,rY,r5,ri,rb,rhh,r81,r7F,r79,r5Y,r3,r7G,r1I,r0,r2I],[1,w06,w6g,w4K,0x8592668a366d68f7e11b0785a7ca,w4J,w06,w4,wl,wn,wo,w2,0x72f1a5f3bbaee9aa70e2cdea547c,w1,w0,wC,w06,w3,w6h,w0m,war]⟩,⟨[r2A,r0b,r2v,r3,rr,rq,r8,r2,r5,ry,r0f,r4L,r1n,r7g,r1I,r56,rT,r0,r2I],[1,w1h,w0,w2e,w1X,wdJ,0x20ec61cd127264e552966f61f394,0x3311380b73caf9243904008e8194,wl,wo,w8m,w2,0xaca0aed88caa2c2dd198a8922400,w1,wC,w3,w6h,wp,war]⟩,⟨[r2A,rd,r2v,ri,rq,ra,r2,rf,r5,r0w,ry,r0f,r4L,r0Z,r7g,r1I,r56,rT,r0,r2I],[1,w06,w0,w2W,w6g,w06,wlg,w2e,wl,-0x35ce5a01668bb7234e1163062cf28,wo,w8m,w2,0x10b24cd146cdad1efc2360f0b4f94,w1,wC,w3,w6h,wp,war]⟩,⟨[r2A,r2z,r2v,r5F,rN,r2,rq,rg,rf,r5,rb,r0f,r4L,r0Z,r7g,r1I,r56,rT,r2I],[1,0x44b31ccca45f38dce907738e5578,w0,0x1358aebff62496f4282ce849386c,w0m,wlg,0x26ab385365200a7ee6d24d129fe8,w4L,w2e,wl,wp,w8m,w2,0xe0e5bf65954128074c5c003d5000,w1,wC,w3,w6h,war]⟩,⟨[r2A,rd,r2v,r2,r1Y,ra,rf,r5,r1n,ry,rq,r4L,r0Z,r7g,r1I,ri,r56,rT,r0,r7Q],[3,w1h,wG,0x55ecbf8fcb259ca7a412d5887b55e,w4,w1h,w40,w1m,0x285ac3810ce8c95a7a8d0a44a1b5e,w0a,0x2f4e8c2d8b00e69fcb6f73a98a40,wP,0x9bc22f2c7803e0279dd188d7d35e,wC,w2B,0x12ac148d6ea94258526315aa99944,wQ,w6i,w09,wlh]⟩,⟨[r2A,r2z,r2v,r5F,rN,r2,r1Y,rg,rf,r5,rb,rq,r4L,r0Z,r7g,r1I,r56,rT,r7Q],[3,0xce195665ed1daa96bb165aab0068,wG,0x3a0a0c3fe26dc4dc7886b8dba944,w1W,0x7e478310d80e66021e9fdfcd1d0bc,w4,wdS,w40,w1m,w09,0x7401a8fa2f601f7cb476e737dfb8,wP,0x2a2b13e30bfc37815e51400b7f000,wC,w2B,wQ,w6i,wlh]⟩,⟨[r2A,rd,r2v,r2,raa,ra,r3,rf,r5,r1n,rb,rq,r4L,r0Z,r7g,r1I,r56,rT,r0,rbG],[1,w06,w0,0x1db227d55a56ee4d99ed63d3ce26c,w4,w06,0x41d8c39a24e4c9caa52cdec3e728,0x17ff2bb31059d8643f38b21b6b8d8,wl,wo,wo,w6g,w2,0x86a2a8550c370b3362e48170d394,w1,wC,w3,w6h,w0m,0x12c31438add1ca42dcfe601c1ae]⟩]
theorem QQ:WidePrice73.allOkay73 20 C31=true:=by decide +kernel
abbrev C32:_L:=[⟨[r2A,rq,r3,rd,rX,r10,r2,ra,rf,rY,r5,rp,rb,r7H,r8,r6G,r7E,rb7,rhi,r6b,r0,r2I],[3,wet,weu,w7b,wev,wG,wli,w7b,wew,wY,w1m,wn,w0a,wP,wlj,wC,wG,w2B,wQ,w6i,w1W,wex]⟩,⟨[r2A,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rbH,r5,r8,r4Q,rbI,r0g,r56,r5r,r0,r2I],[3,wY,wey,w2B,wez,wG,w7c,w7c,weA,weB,wlk,w0a,wC,w1m,wll,wG,wP,wn,wQ,w6i,w1W,weC]⟩,⟨[r2A,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r4L,r5,r4Q,r8,r6G,r0g,r56,r5r,r0,r2I],[3,wY,weD,w6i,weE,wG,w7d,w7d,weF,weG,wlm,w0a,wP,w1m,wG,wln,wC,wn,wQ,w2B,w1W,weH]⟩,⟨[r2A,rY,rq,rT,r0b,r1D,rd,ra,rx,rf,r2,rb,r4L,r5,r8,r6G,r7e,r0g,r56,r4Q,r0,r2I],[1,w4,wlb,w6h,wld,w0,waq,waq,wlc,wle,0x2abd998d4ba6193139103ad88c4a4,wo,w2,wl,0x2c42282ec00d89bafe2f2cab527c,w1,wC,wlf,w3,w0,w0m,0x6084ab5a7512d4b2cf586e2530f5]⟩,⟨[r2A,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r81,r5,r4Q,r6G,r7H,r5r,r0g,r7G,r0,r2I],[3,wY,wet,wlo,wev,was,w7b,w7b,weu,wew,0x499683f68f50a56ac5afb46f60de0,w0a,wlo,w1m,wG,wC,wP,w2B,wn,wQ,w1W,wex]⟩,⟨[r2A,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r6G,r5,r81,r4Q,r7H,r0g,r7G,r7e,r0,r2I],[3,wY,wey,wlp,wez,was,w7c,w7c,weA,weB,0x4e0fdb351b20346b2cddbb086cf30,w0a,wC,w1m,wlp,wG,wP,wn,wQ,w2B,w1W,weC]⟩,⟨[r2A,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rbI,r5,r4Q,r81,r7F,r0g,r7G,r7e,r0,r2I],[3,wY,weD,wlq,weE,wlr,w7d,w7d,weF,weG,0x53fafaee4c0bd583c51eaea68ce40,w0a,wP,w1m,wG,wlq,wC,wn,wQ,w6i,w1W,weH]⟩,⟨[r2A,r8,r3,r79,r2g,raG,r2,ra,rf,rY,r5,r0g,rb,rd,r7F,r4L,r1D,r98,rq,r0,r2I],[3,wlj,weu,wG,wev,was,wli,w7b,wew,wY,w1m,wn,w0a,w7b,wC,wP,w2B,wQ,wet,w1W,wex]⟩,⟨[r2A,rY,r8,rT,r2g,r1D,rd,ra,r3,r4Q,r2,rb,rf,r5,rbH,r7H,r0g,r98,rq,r0,r2I],[3,wY,wll,w2B,wez,was,w7c,w7c,weA,wG,wlk,w0a,weB,w1m,wC,wP,wn,wQ,wey,w1W,weC]⟩,⟨[r2A,rY,r8,rT,r2g,r1D,rd,ra,r3,r4Q,r2,rb,rf,r5,r7F,r4L,r0g,r98,rq,r0,r2I],[3,wY,wln,w6i,weE,wlr,w7d,w7d,weF,wG,wlm,w0a,weG,w1m,wC,wP,wn,wQ,weD,w1W,weH]⟩]
theorem QH:WidePrice73.allOkay73 21 C32=true:=by decide +kernel
abbrev C33:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem Qw:WidePrice73.allOkay73 1 C33=true:=by decide +kernel
abbrev C34:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[rtv,r4w,rz3],[1,1,1]⟩,⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,rea,r8e],[1,1,4]⟩,⟨[r24,r4w,rbm],[1,1,1]⟩,⟨[rz4,r4w,rz5],[1,1,1]⟩]
theorem QS:WidePrice73.allOkay73 2 C34=true:=by decide +kernel
abbrev C35:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[rb9,rpH],[-1,1]⟩,⟨[rb9,rz6],[-1,1]⟩,⟨[rat,rtw],[1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩,⟨[r6h,r4w,rl2,rr],[2,3,1,1]⟩]
theorem Q0:WidePrice73.allOkay73 3 C35=true:=by decide +kernel
abbrev C36:_L:=[⟨[rtx,rco,rty,r6a,r6h],[2,3,1,1,2]⟩]
theorem Q0i:WidePrice73.allOkay73 4 C36=true:=by decide +kernel
abbrev C37:_L:=[⟨[rtv,rn2,rn3,rcf,r7f,r4w],[2,1,1,1,2,2]⟩,⟨[rl3,rn4,r95,r8e,rz7,rz8],[6,2,-6,12,10,1]⟩,⟨[rc0,rth,rti,r5q,rkS,rtj],[2,10,1,-6,12,-6]⟩]
theorem Q08:WidePrice73.allOkay73 5 C37=true:=by decide +kernel
abbrev C38:_L:=[⟨[r6j,rpI,rg,rb5,rpJ],[4,4,4,4,1]⟩,⟨[r6j,r1r,rtz,rc9,rtA],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,rtB,rtC],[4,4,4,4,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩,⟨[r2,r27,rco,rz9,rza,rpK,rg],[3,3,5,6,-4,1,3]⟩,⟨[r92,rtD,rg,r43,rl4,r47],[-3,1,1,2,1,1]⟩]
theorem QK:WidePrice73.allOkay73 6 C38=true:=by decide +kernel
abbrev C39:_L:=[⟨[r2,r2m,riK,r7,rzb,rn5,r27,rzc],[14,2,2,2,2,6,4,1]⟩]
theorem Q0h:WidePrice73.allOkay73 7 C39=true:=by decide +kernel
abbrev C40:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2m,r2,r27,r7,rg,rtE,rzd,r8Q,rtF],[2,14,6,2,6,12,10,-6,1]⟩,⟨[r2,r27,r7,r1r,rkS,rpL,rpM,rze,rzf],[14,6,2,6,12,-6,2,10,1]⟩,⟨[r2,ra,rpN,rap,rtE,rl5,r8Q,riF,rtF],[2,14,2,1,2,6,-1,5,1]⟩,⟨[r44,r8,rU,r7,rbp,r3,rtk,rb8,rkT],[-6,8,6,6,2,2,10,12,1]⟩,⟨[r44,r8,rg,r7,rk3,rhS,rtl,rb8,rkT],[-6,14,2,6,2,6,10,12,1]⟩,⟨[rzg,rtG,r6a,rzh,rzi,rr,rzj,rzk],[24,4,28,36,12,4,36,9]⟩]
theorem QE:WidePrice73.allOkay73 8 C40=true:=by decide +kernel
abbrev C41:_L:=[⟨[r2w,ry,r0F,rx,r6,rc,r1,rl,r2,r5,r7,ro,rh,rF,r1b,r2P,r0],[1,w0b,w7e,0x4fdaf1bb31caf34bde00,wZ,w0P,we,wq,w6j,w0k,0x1a4c4d351c58b0053ee00,wh,wi,wj,wf,wk,wI]⟩,⟨[r2w,r0F,rx,r6,rc,r1,rl,r2,r5,rb,rg,ro,rh,rF,r1b,r2P,rN],[1,w7e,0x1223d5b6414907375d500,wZ,0x7608b25079ee19a30900,we,wq,w6j,w0k,wI,0x1d39f5de300d087801200,wh,wi,wj,wf,wk,w1v]⟩,⟨[r2w,rb,r0F,rx,r6,rc,r1,rl,r2,r5,r7,rh,rF,r1b,r2R,r0,r0v],[1,w0b,w7e,w0c,wZ,w0c,we,wq,w6j,w0k,weI,wi,wj,wf,wk,w1v,wh]⟩,⟨[r2w,rb,r0F,rx,r6,rc,r1,rl,r2,r5,r7,rh,rF,r0B,r2P,r0,r0v],[1,w0b,w7e,w0c,wZ,w0c,we,wq,w6j,w0k,weI,wi,wj,wf,wk,w1v,wh]⟩,⟨[r2w,rb,r0F,rx,r6,rc,r1,rl,r2,r5,r7,rh,rF,r0B,r2R,r0,r0v],[1,w0b,w7e,w0c,wZ,w0c,we,wq,w6j,w0k,weI,wi,wj,wf,wk,w1v,wh]⟩,⟨[r2w,r0v,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rG,r2B,rA,r0J,r07,r0,r5I],[1,wh,w26,w1n,we,wq,w3z,w4T,w0k,w6k,w0b,wi,wj,wf,w6l,wk,w1v,w7f]⟩,⟨[r2w,r0v,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rG,r2B,rA,r0J,r2R,r0,r5I],[1,wh,w26,w1n,we,wq,w3z,w4T,w0k,w6k,w0b,wi,wj,wf,w6l,wk,w1v,w7f]⟩,⟨[r2w,r0v,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rG,r2B,r0B,r0J,r07,r0,r5I],[1,wh,w26,w1n,we,wq,w3z,w4T,w0k,w6k,w0b,wi,wj,wf,w6l,wk,w1v,w7f]⟩,⟨[r2w,r0v,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rG,r0p,r0B,r0J,r2R,r0,r5I],[1,wh,w26,w1n,we,wq,w3z,w4T,w0k,w6k,w0b,wi,wj,wf,w6l,wk,w1v,w7f]⟩,⟨[r2w,rj,r0v,r9,r1,rl,r2,r2z,r5,r4,rr,r0n,rG,r0p,r6l,rbK,r0,rn6],[1,w26,wh,w0c,we,wq,wls,wZ,w0k,w0P,w6m,w1n,wi,wj,wf,wk,wI,w7g]⟩,⟨[r2w,r4,rzl,r0v,rr,r1,rl,r2,r5,r2z,r9,rac,rG,r0p,r6l,rbK,r0],[1,w0P,wZ,wh,w6m,we,wq,w6j,w0k,wZ,w0c,w26,wi,wj,wf,wk,wI]⟩,⟨[r2w,rd,r6a,r0v,r7,r1,ra,rac,rk,r5,r4,r9,rG,r0p,r6l,rbK,r0,rhn],[1,0x13eb60844196e06757b80,0x260f363a82dfe79eb5080,wh,0x174e1ff073a2246a53e80,we,0xb3f673cf3381066c2e80,0x2d6fc15f8a7ec938e5980,0x1c78ace004dd92ffa680,w0k,w0P,w0c,wi,wj,wf,wk,wI,0x4fad8211065b819d5ee0]⟩,⟨[r2w,rr,rk,r0v,r2,r1,rl,r7X,r5,r4,r9,rac,rG,r0p,r6l,rbK,r0],[1,wlt,wZ,wh,0x470188c9b7fcb19cca100,we,wq,wZ,w0k,w0P,w0c,w1n,wi,wj,wf,wk,wI]⟩,⟨[r2w,rN,rg,r2z,r0v,rr,r1,rl,r2,r5,rb,rac,rG,r0p,r6l,rj,rbK],[1,w1v,weJ,wZ,wh,w6m,we,wq,w6j,w0k,wI,w1n,wi,wj,wf,wZ,wk]⟩,⟨[r2w,r2O,rk,r0v,r2,r1,ra,rd,r5,ri,r4,rG,r0p,r6l,r0w,rbK,r0,r8g],[1,w4U,w26,wh,0x225ef0a7ff1076d19cc00,we,0xeefaccf77078133db300,0x179ba616c566513470000,w0k,w1n,w0b,wi,wj,wf,-0x6d035875564699a928800,wk,wI,w7g]⟩,⟨[r2w,ri,rk,r0v,r2,r1,rl,r0J,ri7,r5,r0w,r4,rG,r0p,r6l,rbK,r0,r8g],[1,w1n,w26,wh,0x4ad2fe52beffe0d705d00,we,wq,wZ,w1n,w0k,-0x537ef79a0d5eb0d79aa00,w0b,wi,wj,wf,wk,wI,w7g]⟩,⟨[r2w,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,ro,rG,r0p,r6l,r0J,rbK,r0,rpO],[1,w26,w1n,we,wq,w3z,w4T,w0k,w6k,w0b,wh,wi,wj,wf,w6l,wk,w1v,w7g]⟩,⟨[r2w,rj,r0n,rb,r1,rl,r2,r0b,r5,rr,ro,rG,r0p,r6l,r0d,rpP,r0,r7t],[1,w26,w1n,w0b,we,wq,wls,wZ,w0k,w6m,wh,wi,wj,wf,0x3d1758907032f3a3bc00,w7g,w1v,wk]⟩,⟨[r2w,r4,rk,r0n,r2,r1,rl,r0J,r5,ri,ro,rG,r0p,r6l,r0w,rpP,r0,r7t],[1,w0b,w26,w1n,w3z,we,wq,wZ,w0k,w1n,wh,wi,wj,wf,-0x39fa96bec476c8060cc00,w7g,wI,wk]⟩,⟨[r2w,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,ro,rG,r2B,rA,r0J,r5I,r0,rtH],[1,w26,w1n,we,wq,w3z,w4T,w0k,w6k,w0b,wh,wi,wj,wf,w6l,w7f,w1v,wk]⟩,⟨[r2w,r0v,rk,r0n,r1,rl,r2,r0b,r5,ri,rb,rG,r0p,r0B,r0J,r5I,r0,rtH],[1,wh,w26,w1n,we,wq,w3z,w4T,w0k,w6k,w0b,wi,wj,wf,w6l,w7f,w1v,wk]⟩]
theorem Qq:WidePrice73.allOkay73 17 C41=true:=by decide +kernel
abbrev C42:_L:=[⟨[r2w,r1C,ru,r8,r8Z,r0I,r1,rb,r6,r6c,r7,rp,ro,rG,r0p,r1d,r07,rl,rz],[3,w3A,w3B,w0q,w2X,w3C,wR,w07,w2Y,w3D,w3E,w0q,wy,wz,wt,wA,wB,w0x,w3F]⟩,⟨[r2w,r0v,ru,r8,r8Z,r0I,r1,rb,r6,r6c,r7,rp,r1C,rG,r0p,r1d,r2R,rl,rz],[3,wy,w3B,w0q,w2X,w3C,wR,w07,w2Y,w3D,w3E,w0q,w3A,wz,wt,wA,wB,w0x,w3F]⟩,⟨[r2w,r0v,ru,r8,r8Z,r0I,r1,rb,r6,r6c,r7,rp,r1C,rG,r0p,r0B,r07,rl,rz],[3,wy,w3B,w0q,w2X,w3C,wR,w07,w2Y,w3D,w3E,w0q,w3A,wz,wt,wA,wB,w0x,w3F]⟩,⟨[r2w,r0v,ru,r8,r8Z,r0I,r1,rb,r6,r6c,r7,rp,r1C,rG,r0p,r0B,r2R,rl,rz],[3,wy,w3B,w0q,w2X,w3C,wR,w07,w2Y,w3D,w3E,w0q,w3A,wz,wt,wA,wB,w0x,w3F]⟩,⟨[r2w,r1C,ru,r0I,r8Z,rp,r1,rl,r6c,r6,r7,r8,ro,rG,r0p,r1d,rb,r07,rz],[3,w3A,w3B,w3C,w2X,w0q,wR,w0x,w3D,w2Y,w3E,w0q,wy,wz,wt,wA,w07,wB,w3F]⟩,⟨[r2w,r0v,ru,r0I,r8Z,rp,r1,rl,r6c,r6,r7,r8,r1C,rG,r0p,r1d,rb,r2R,rz],[3,wy,w3B,w3C,w2X,w0q,wR,w0x,w3D,w2Y,w3E,w0q,w3A,wz,wt,wA,w07,wB,w3F]⟩,⟨[r2w,rdG,r22,rk,rc,r4,r1,rl,rau,rg,rx,ro,rG,r0p,r1d,r2,r07,r0,rz],[1,w7h,w2Z,wat,wau,w0b,we,wq,wav,waw,wax,wh,wi,wj,wf,way,wk,wI,weK]⟩,⟨[r2w,r0v,r22,rk,rc,r4,r1,rl,rau,rg,rx,rdG,rG,r0p,r1d,r2,r2R,r0,rz],[1,wh,w2Z,wat,wau,w0b,we,wq,wav,waw,wax,w7h,wi,wj,wf,way,wk,wI,weK]⟩,⟨[r2w,rca,rc,r7,r6,r1,rl,ru,r6Q,r4,rg,ro,rG,r0p,r1d,r3G,r07,r0,rz],[1,w1i,0x18a33eec72602e02a5280,0x139f6419eba6bd7c5aa00,0x13cd56b3549a91932ad80,we,wq,0x1c64fdbe9ff63eeaad180,0x36892c2bd95457f1d180,w0b,0x17c21cfd9bd87333bc700,wh,wi,wj,wf,w1b,wk,wI,w0v]⟩,⟨[r2w,rcM,r6,re,r1,rl,ru,r8,r3,r4,r9,ro,rG,r0p,r1d,r22,r07,r0,rz],[1,w1i,0x1c719a424fc0388575980,w1b,we,wq,0x1a91dfb51ffb22f69c880,w4V,0x8fd6f9e6b26725b35980,w0P,w0c,wh,wi,wj,wf,w0l,wk,wI,w0v]⟩,⟨[r2w,rmA,rg,r6,r1,rl,rc,r22,re,r4,r8,ro,rG,r0p,r1d,r7,r07,r0,rz],[1,w1i,w0q,w8n,we,wq,wlu,w42,0x143b869f386c5581a300,w0b,w0l,wh,wi,wj,wf,0x43ad531484231e214d00,wk,wI,w0v]⟩,⟨[r2w,ri8,re,r7,rc,r4,r1,rl,r6,r3,r6Q,r9,ro,rG,r0p,r1d,r07,r0,rz],[1,w1i,w1b,0x2b18d0f1fdbc996cf4d00,w43,0xe714ec4a7a08490b2200,we,wq,w2Z,0x18fc6afbe260f96b90000,w44,0x6accd72b6493f5ca9100,wh,wi,wj,wf,wk,wI,w0v]⟩,⟨[r2w,rav,r8,r4,r1,rl,r3,r6,r7,rc,re,ro,rG,r0p,r1d,r22,r07,r0,rz],[1,w8o,w6n,w0b,we,wq,0x10dac0252ef57f0d39100,w4W,waz,w0c,w1b,wh,wi,wj,wf,w8p,wk,wI,w0v]⟩,⟨[r2w,raw,r4,r22,r6,re,r1,rl,r3,r7,r8,ro,rG,r0p,r1d,rc,r07,r0,rz],[1,w8q,w0b,w8r,wlv,w1b,we,wq,0x148e5e378962ad7bf9100,0x34becdc50fe1e9b786f00,w6n,wh,wi,wj,wf,w0c,wk,wI,w0v]⟩,⟨[r2w,r0v,r6,r7,re,r1,rl,ru,r22,r4,r9,rca,rG,r0p,r1d,r8,r2R,r0,rz],[1,wh,weL,weM,w1b,we,wq,weN,w0l,w0P,w0c,w1i,wi,wj,wf,w4V,wk,wI,w0v]⟩,⟨[r2w,r64,r8,r3,r6,r1,rl,rc,rax,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[5,weO,0x4c702647b9877b7ce8900,0x871394804972f4e0b0220,0xcee5ea9e5eff5b7e14c00,w16,w6o,w6p,weP,w1w,0xd423b396b2e6d62325780,w0T,w17,w0U,w0V,weQ,w0W,w30,w8s]⟩,⟨[r2w,r64,ray,r3,r8,r1,rl,rc,r6,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[5,weO,weP,0x13a164af8000dddba48a0,wlw,w16,w6o,w6p,weR,w1w,weS,w0T,w17,w0U,w0V,weQ,w0W,w30,w8s]⟩,⟨[r2w,r64,raz,r3,r8,r1,rl,rc,r6,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[5,0x1d06d9f399b9a196ba30,wlx,0xed1f806ccf1723b6eb90,0x5fadd8ea85c529fdbfd40,w16,w6o,w6p,weR,w1w,weS,w0T,w17,w0U,w0V,0x19904cb48ddf89395a340,w0W,w30,w8s]⟩,⟨[r2w,raA,r8,r3,r6,r1,rl,rc,r64,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[65,0x3d923ba28d922e691740,0x5af7ab0e791a9a16bfdb00,0xcf17de5281710fe540d80,0x64c2dd66e25797937f6e00,wly,wlz,wlA,weT,wlB,0x44f161bf67900408096400,wlC,wlD,wlE,wlF,0x21ffa9229fb007772d4900,wlG,wlH,wlI]⟩,⟨[r2w,raB,r8,r64,r3,r1,rl,rc,r6,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[35,wlx,0x2fdf56b97a5988e7473200,wlJ,0x7fcae77b19e739c114240,0x21b104ce8a32f241a1801,0x12f8314bfb6f6701458700,0x1be8c9efd7bda6a5332d00,0x38d89e086423c6a5b05d00,0x10fddae33feee761d3d300,0x2a4da9a69623139d2b5200,0x3240555d756d5a56f8fda,0x47cc5f9a41e6c3f166ed6,0xad081d3f1a72b780fbb4,0x3f4f4783a62043e8850f6,0x11326961dde512915abc00,0xb4e98d6a8cd392a5466c,0x3cbad95d1b8f41c8fe0000,-0x140e42e4fa5d519b9e988a]⟩,⟨[r2w,rcM,r6,rk,r8,r3,r1,rl,r7,r4,r9,ro,rG,r0p,r1d,r22,r07,r0,rz],[1,w1i,weU,w1b,w4V,weV,we,wq,weW,w0P,w0c,wh,wi,wj,wf,w0l,wk,wI,w0v]⟩,⟨[r2w,r22,rbw,r9,r8,r1,rl,r3,r6,r7,r4,ro,rG,r0p,r1d,rk,r07,r0,rz],[1,w0l,w1i,w0c,w0q,we,wq,0xe9d534f601944116c500,w4W,wlK,w0P,wh,wi,wj,wf,w1b,wk,wI,w0v]⟩,⟨[r2w,ri8,r3,r64,r1,rl,r4,re,r6,r7,r9,ro,rG,r0p,r1d,r8,r07,r0,rz],[1,wlL,0xdb65677b6202038a200,wlL,we,wq,w0P,0x6d125857b2a8afe3a300,w4W,0xe45c3a98a7bde6259100,w0c,wh,wi,wj,wf,wlu,wk,wI,w0v]⟩,⟨[r2w,rav,r6,re,r1,rl,r7,r22,r3,r4,r9,ro,rG,r0p,r1d,r8,r07,r0,rz],[1,w8o,w4W,w1b,we,wq,wlK,w8p,waA,w0P,w0c,wh,wi,wj,wf,w0q,wk,wI,w0v]⟩,⟨[r2w,raw,r3,r22,r6,r1,rl,r9,re,r7,r4,ro,rG,r0p,r1d,r8,r07,r0,rz],[1,w8q,waB,w8r,wlv,we,wq,w0c,w1b,0x1b3a6ce9c6fa00e5f9100,w0P,wh,wi,wj,wf,w0q,wk,wI,w0v]⟩,⟨[r2w,r64,rmB,rk,r6,r1,rl,r2,r4,rg,rx,ro,rG,r0p,r1d,rc,r07,r0,rz],[1,w1i,w42,w44,w8n,we,wq,0x17b8b291eeda341375d00,w0b,waC,waD,wh,wi,wj,wf,waE,wk,wI,w0v]⟩,⟨[r2w,r0v,rc,rk,r6,r1,rl,r2,r4,rg,rx,r64,rG,r0p,r1d,r22,r2R,r0,rz],[1,wh,waE,w44,w8n,we,wq,weX,w0b,waC,waD,w1i,wi,wj,wf,w42,wk,wI,w0v]⟩,⟨[r2w,rcb,re,r7,r6,r1,rl,r6Q,rk,r4,r9,ro,rG,r0p,r1d,r8,r07,r0,rz],[1,w1i,waF,waG,w2Z,we,wq,w44,w43,w0P,w0c,wh,wi,wj,wf,w43,wk,wI,w0v]⟩,⟨[r2w,r0v,re,r7,r6,r1,rl,r6Q,rk,r4,r9,rcb,rG,r0p,r1d,r8,r2R,r0,rz],[1,wh,waF,waG,w2Z,we,wq,w44,w43,w0P,w0c,w1i,wi,wj,wf,w43,wk,wI,w0v]⟩,⟨[r2w,r5P,r8,r4,r3,r1,rl,ru,rax,r9,r6,ro,rG,r0p,r1d,r3G,r07,r0,rz],[5,0x6d125857b2a8afe3a30,0x8c3b186befcb4188cb400,weY,0x3470abafc761c799056b0,w16,w6o,0x370f0e016a1f69a25d260,wlM,w6p,0xa8e1ba6aa8ca4d5749120,w0T,w17,w0U,w0V,0x399625b1a10cfc56de920,w0W,w30,w8s]⟩,⟨[r2w,r22,rcM,rk,r6,r7,r1,rl,r8,r4,r9,ro,rG,r0p,r1d,r3,r07,r0,rz],[1,w0l,w1i,w1b,weU,weW,we,wq,w4V,w0P,w0c,wh,wi,wj,wf,weV,wk,wI,w0v]⟩,⟨[r2w,r0v,r7,rk,r1,rl,r8,rax,r6,r4,r9,r22,rG,r0p,r1d,r3,r2R,r0,rz],[1,wh,weW,w1b,we,wq,w4V,w1i,weU,w0P,w0c,w0l,wi,wj,wf,weV,wk,wI,w0v]⟩]
theorem Q4:WidePrice73.allOkay73 18 C42=true:=by decide +kernel
abbrev C43:_L:=[⟨[r2w,ray,r6,rmC,r3,r1,rl,r8,rc,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[5,weP,weR,weO,0x28eef9f0a0e5d0361a600,w16,w6o,wlw,w6p,w1w,weS,w0T,w17,w0U,w0V,weQ,w0W,w30,w8s]⟩,⟨[r2w,rbw,r6,r8,r3,r1,rl,r22,rc,r4,r7,ro,rG,r0p,r1d,re,r07,r0,rz],[1,w1i,w4W,w6n,weZ,we,wq,w0l,w0c,w0b,waz,wh,wi,wj,wf,w1b,wk,wI,w0v]⟩,⟨[r2w,r0v,ray,r6,r8,r3,r1,rl,r22,rc,r4,r7,rG,r0p,r1d,re,r2R,r0,rz],[1,wh,w1i,w4W,w6n,weZ,we,wq,w0l,w0c,w0b,waz,wi,wj,wf,w1b,wk,wI,w0v]⟩,⟨[r2w,r5P,raz,r7,ru,r1,rl,r6,r8,r4,r9,ro,rG,r0p,r1d,re,r07,r0,rz],[11,w2w,wlN,wlO,wlP,wlQ,wlR,wlS,wlT,wlU,wlV,wlW,wlX,wlY,wlZ,wm0,wm1,wm2,wm3]⟩,⟨[r2w,r0v,raz,r7,ru,r1,rl,r6,r8,r4,r9,r5P,rG,r0p,r1d,re,r2R,r0,rz],[11,wlW,wlN,wlO,wlP,wlQ,wlR,wlS,wlT,wlU,wlV,w2w,wlX,wlY,wlZ,wm0,wm1,wm2,wm3]⟩,⟨[r2w,raA,r8,r3,r6,r1,rl,rc,r5P,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[125,0x96690d5b07ce88cb1740,0xbdf07a12bd8c81125e4700,0x2ba4b959a0c36d26e7d580,0xbf456d12db51599fe13200,0x7853a373ed91613389edf,0x43bf8b7d1444b9048a9900,0x63ad1a5894c9e572923300,weT,0x3caf32502d79cca686cd00,0x7f94f3cf038e253f4ccc00,0xb3780c4dc7f442a454ae6,0x1006c30ddc6ca72a74b06a,0x269f86873a799b3f139cc,0xe21b23fabf0584d0b6a4a,0x588294442810c5f1c00a00,0x2861d8b57f6f39e052014,0xd8e47603626d58a9420000,-0x47a0a5c41071da505afc36]⟩,⟨[r2w,rav,r8,ru,re,r1,rl,r6,r22,r4,r9,ro,rG,r0p,r1d,r7,r07,r0,rz],[1,w8o,w0q,waA,w1b,we,wq,w7i,w8p,w0P,w0c,wh,wi,wj,wf,w7j,wk,wI,w0v]⟩,⟨[r2w,r0v,r8,ru,re,r1,rl,r6,r22,r4,r9,raA,rG,r0p,r1d,r7,r2R,r0,rz],[1,wh,w0q,waA,w1b,we,wq,w7i,w8p,w0P,w0c,w8o,wi,wj,wf,w7j,wk,wI,w0v]⟩,⟨[r2w,raB,r8,r3,r6,r1,rl,rc,r5P,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[65,wlM,0x615bbe3b9c927c65166800,0x1aceb06322bafd382f2640,0x69924a0f95670333b53f00,wly,wlz,wlA,wlJ,wlB,0x4e903b10cdaedb48750600,wlC,wlD,wlE,wlF,0x2d51f7feef4708b0991c80,wlG,wlH,wlI]⟩,⟨[r2w,raw,r8,ru,r6,r1,rl,r22,re,r4,r9,ro,rG,r0p,r1d,r7,r07,r0,rz],[1,w8q,w0q,waB,w7i,we,wq,w8r,w1b,w0P,w0c,wh,wi,wj,wf,w7j,wk,wI,w0v]⟩,⟨[r2w,r0v,r8,ru,re,r1,rl,r6,r22,r4,r9,raB,rG,r0p,r1d,r7,r2R,r0,rz],[1,wh,w0q,waB,w1b,we,wq,w7i,w8r,w0P,w0c,w8q,wi,wj,wf,w7j,wk,wI,w0v]⟩,⟨[r2w,r6B,r8,r4,r3,r1,rl,ru,rax,r9,r6,ro,rG,r0p,r1d,r3G,r07,r0,rz],[15,wm4,0x1c6c704df37367b9184b00,0x133e46a39c6e8603030000,0x85e312147ec31901283c0,w4X,w4Y,0x986503a9f76e784a6a580,wf0,wm5,0x1f66277cc8d645126f6d80,w31,w32,w33,w34,wm6,w35,w45,wm7]⟩,⟨[r2w,r6B,ray,r8,r3,r1,rl,rc,r6,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[15,wm4,wf0,0x18be33c1111c79bee79b00,0x5031c34fa0e78bed63740,w4X,w4Y,wm5,0x185cd60398a19e47027100,w7k,0x122148b51bc5e3d5a4da00,w31,w32,w33,w34,wm6,w35,w45,wm7]⟩,⟨[r2w,rbw,r3,r8,r22,r1,rl,rc,r6,r4,r7,ro,rG,r0p,r1d,re,r07,r0,rz],[1,w1i,weZ,w6n,w0l,we,wq,w0c,w4W,w0b,waz,wh,wi,wj,wf,w1b,wk,wI,w0v]⟩,⟨[r2w,r6B,raz,r7,ru,r1,rl,r6,re,r4,r9,ro,rG,r0p,r1d,r8,r07,r0,rz],[1,0x2aa48da03aac5458000,0x637ff52088e76f78000,0x81dd4c48d9b3c3cc4d00,0xb681b1bc9e5f98bfa200,we,wq,0x1af317890eea10fdb8000,w1b,w0P,w0c,wh,wi,wj,wf,w0q,wk,wI,w0v]⟩,⟨[r2w,raA,r6,r3,r8,r1,rl,rc,r6B,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[95,wf0,0x9204253cded47899b05000,0x1c4b1b9f646d3f129df180,0x9cb49d1c1709adb9102b00,0x5b72c3e7771c918d91c95,0x337d18176152f303739300,0x4bc0ff8b00707b2e1d3100,weT,0x2e1ebfd688f62ae4f5cf00,0x62432ac7358f14a3ab1800,0x886579fdac71f535361e2,0xc2e195c74529386aa9a8e,0x1d5a84f6223375fcbcfc4,0xabd72fd30c0e6f2dfb72e,0x4971869c00a8fecfd77d00,0x1eb0c36b37e3e44e52cdc,0xa4d697214acdfbb3d60000,-0x366fda245e6b02141c3052]⟩,⟨[r2w,rav,re,r7,ru,r1,rl,r6,r22,r4,r9,ro,rG,r0p,r1d,r8,r07,r0,rz],[1,w8o,w1b,w7j,waA,we,wq,w7i,w8p,w0P,w0c,wh,wi,wj,wf,w0q,wk,wI,w0v]⟩,⟨[r2w,raB,r6,r3,r8,r1,rl,rc,r6B,r4,r7,ro,rG,r0p,r1d,r3G,r07,r0,rz],[25,0xd3fb48fd9560b7342e8,0x289aba05fe62b276596700,0x8b2d7b6b5165c35101a20,0x293d00ec71da203e2cad00,0x1810ba4a62b6ad0a4ec93,0xd8cb57f6a742500e88500,0x13ef6bab50f52de3b6d700,0x3f1c958f018e588ddd20,0xc230a1009185c214e2900,0x1e37792dd8f47bb9681600,0x23e4cf42c19740874422e,0x3348d692c15bb087dbce2,0x7b9814e3ee51f0c9d85c,0x2d38a0cbbfcde75cf1542,0x1353c51b94625e00cceb00,0x81391bde64971f9aa004,0x2b60e46713af7821da0000,-0xe53545a69b05edcdeff3e]⟩,⟨[r2w,raw,re,r8,ru,r1,rl,r6,r22,r4,r9,ro,rG,r0p,r1d,r7,r07,r0,rz],[1,w8q,w1b,w0q,waB,we,wq,w7i,w8r,w0P,w0c,wh,wi,wj,wf,w7j,wk,wI,w0v]⟩,⟨[r2w,r0v,rdG,rk,r2,r1,rl,rc,r4,rg,rj,r6B,rG,r0p,r1d,r22,r2R,r0,rz],[15,w31,wf1,wf2,wf3,w4X,w4Y,wf4,w7k,wf5,wf6,wf7,w32,w33,w34,wf8,w35,w45,wm8]⟩,⟨[r2w,r0v,r8,rk,r8Z,ru,r1,rl,r6,r7,rb,rdG,rG,r0p,r0B,rc,r07,r0,rz],[1,wh,w6n,wm9,w0l,wma,we,wq,wmb,wmc,w0b,w7h,wi,wj,wf,w0c,wk,w1v,wmd]⟩,⟨[r2w,r0v,r8,rk,r8Z,ru,r1,rl,r6,r7,rb,rdG,rG,r0p,r0B,rc,r2R,r0,rz],[1,wh,w6n,wm9,w0l,wma,we,wq,wmb,wmc,w0b,w7h,wi,wj,wf,w0c,wk,w1v,wmd]⟩,⟨[r2w,r1C,ru,r8,r8Z,r0I,r1,rb,r6,r6c,r7,rp,ro,rG,r0p,r17,r07,rl,r1L],[3,w3A,w3B,w0q,w2X,w3C,wR,w07,w2Y,w3D,w3E,w0q,wy,wz,wt,wA,wB,w0x,w3F]⟩,⟨[r2w,r1C,ru,rb,r8Z,rp,r1,rl,r6c,r6,r0I,r8,ro,rG,r0p,r17,r7,r07,r1L],[3,w3A,w3B,w07,w2X,w0q,wR,w0x,w3D,w2Y,w3C,w0q,wy,wz,wt,wA,w3E,wB,w3F]⟩,⟨[r2w,rdG,r22,rk,rc,r4,r1,rl,rau,rg,rx,ro,rG,r0p,r17,r2,r07,r0,r1L],[1,w7h,w2Z,wat,wau,w0b,we,wq,wav,waw,wax,wh,wi,wj,wf,way,wk,wI,weK]⟩,⟨[r2w,rca,r6,r7,re,r1,rl,ru,r22,r4,r9,ro,rG,r0p,r17,r8,r07,r0,r1L],[1,w1i,weL,weM,w1b,we,wq,weN,w0l,w0P,w0c,wh,wi,wj,wf,w4V,wk,wI,w0v]⟩,⟨[r2w,r64,rc,rk,r6,r1,rl,r2,r4,rg,rx,ro,rG,r0p,r17,r22,r07,r0,r1L],[1,w1i,waE,w44,w8n,we,wq,weX,w0b,waC,waD,wh,wi,wj,wf,w42,wk,wI,w0v]⟩,⟨[r2w,rcb,re,r7,r6,r1,rl,r6Q,rk,r4,r9,ro,rG,r0p,r17,r8,r07,r0,r1L],[1,w1i,waF,waG,w2Z,we,wq,w44,w43,w0P,w0c,wh,wi,wj,wf,w43,wk,wI,w0v]⟩,⟨[r2w,r5P,rdG,rk,r2,r1,rl,rc,r4,rg,rj,ro,rG,r0p,r17,r22,r07,r0,r1L],[75,wme,wmf,wmg,wmh,wmi,wmj,wmk,wml,wmm,wmn,wmo,wmp,wmq,wmr,wms,wmt,wmu,-0x29295b8a4833504a83d2ba]⟩,⟨[r2w,r6B,rdG,rk,r2,r1,rl,rc,r4,rg,rj,ro,rG,r0p,r17,r22,r07,r0,r1L],[15,wf7,wf1,wf2,wf3,w4X,w4Y,wf4,w7k,wf5,wf6,w31,w32,w33,w34,wf8,w35,w45,wm8]⟩,⟨[r2w,r1C,ru,r8,r8Z,r0I,r1,rl,rb,r6c,r7,rp,ro,rG,r0p,r17,r07,r6,r1Z],[3,w3A,w3B,w0q,w2X,w3C,wR,w0x,w07,w3D,w3E,w0q,wy,wz,wt,wA,wB,w2Y,w46]⟩,⟨[r2w,r1C,ru,r0I,r8Z,r7,r1,rl,r6c,r6,r8,rp,ro,rG,r0p,r17,rb,r07,r1Z],[3,w3A,w3B,w3C,w2X,w3E,wR,w0x,w3D,w2Y,w0q,w0q,wy,wz,wt,wA,w07,wB,w46]⟩]
theorem Qh:WidePrice73.allOkay73 18 C43=true:=by decide +kernel
abbrev C44:_L:=[⟨[r2w,rdG,r22,rk,rc,r4,r1,rl,rau,rg,rx,ro,rG,r0p,r17,r2,r07,r0,r1Z],[1,w7h,w2Z,wat,wau,w0b,we,wq,wav,waw,wax,wh,wi,wj,wf,way,wk,wI,0x124b702b0594ae05c716e]⟩,⟨[r2w,rca,r6,r7,re,r1,rl,ru,r22,r4,r9,ro,rG,r0p,r17,r8,r07,r0,r1Z],[1,w1i,weL,weM,w1b,we,wq,weN,w0l,w0P,w0c,wh,wi,wj,wf,w4V,wk,wI,wf9]⟩,⟨[r2w,r64,rc,rk,r6,r1,rl,r2,r4,rg,rx,ro,rG,r0p,r17,r22,r07,r0,r1Z],[1,w1i,waE,w44,w8n,we,wq,weX,w0b,waC,waD,wh,wi,wj,wf,w42,wk,wI,wf9]⟩,⟨[r2w,rcb,re,r7,r6,r1,rl,r6Q,rk,r4,r9,ro,rG,r0p,r17,r8,r07,r0,r1Z],[1,w1i,waF,waG,w2Z,we,wq,w44,w43,w0P,w0c,wh,wi,wj,wf,w43,wk,wI,wf9]⟩,⟨[r2w,r5P,rdG,rk,r2,r1,rl,rc,r4,rg,rj,ro,rG,r0p,r17,r22,r07,r0,r1Z],[75,wme,wmf,wmg,wmh,wmi,wmj,wmk,wml,wmm,wmn,wmo,wmp,wmq,wmr,wms,wmt,wmu,0x29295b8a4833504a83d2ba]⟩,⟨[r2w,r6B,rdG,rk,r2,r1,rl,rc,r4,rg,rj,ro,rG,r0p,r17,r22,r07,r0,r1Z],[15,wf7,wf1,wf2,wf3,w4X,w4Y,wf4,w7k,wf5,wf6,w31,w32,w33,w34,wf8,w35,w45,0x89349f4c264c47c139b32]⟩,⟨[r2w,rk,r2,rd,r0v,r1,ra,r6Q,r0q,r4,r9,rcN,rG,r0p,r6l,rj,rbK,r0,r8g],[3,0x26cc8c906e47f17c47a00,0x7b79e203578a807b7800,0x21ea0e8ed2b36c6b32200,wy,wR,0x7e622b8e796fc6973b00,wmv,w0g,w1B,w1C,0xcc461aeec3eafccd57800,wz,wt,wA,0x63847ce7ad887f2778600,wB,w07,wmw]⟩,⟨[r2w,r64,rk,rd,r0v,r1,ra,r6Q,r2,r4,r9,rcN,rG,r0p,r6l,rj,rbK,r0,r8g],[3,w2w,0x4173651492f3a63347a00,0x1b40586dc9887f3d72200,wy,wR,0x13c6c97de6c0f3bb3b00,wmv,0x57ac27aca37bc62cb7800,w1B,w1C,0x10193cbf70d42663b57800,wz,wt,wA,0x43de5bcac1fc988e28600,wB,w07,wmw]⟩,⟨[r2w,rj,rr,rd,r0v,r1,ra,r5P,r6Q,r4,r9,rcN,rG,r0p,r6l,r2,rbK,r0,r8g],[3,0x8551c0df54f03ec170000,0x2b3db0a674648f9ac7a00,w4W,wy,wR,0x6c9d9b3660fd4e1d3b00,w2w,0x4c0a5975fe0d5d737bc00,w1B,w1C,0x11d56ed80b3754279f7800,wz,wt,wA,0x5907b45799ccf070fe00,wB,w07,0x36ce26548d1c96ec69580]⟩,⟨[r2w,rj,rk,rd,r0v,r1,ra,r6B,r6Q,r4,r9,rcN,rG,r0p,r6l,r2,rbK,r0,r8g],[3,0x7049c4a6ff1ac5bf28600,0x1507fc3855d5790247a00,w2Z,wy,wR,0xc5746ceedb39a87f3b00,w2w,0x5197c69185b123199bc00,w1B,w1C,0x117c980652bd17cd3d7800,wz,wt,wA,0x9f0302b3886f716f7800,wB,w07,0x3831819b6f058855f1580]⟩,⟨[r2w,rj,r6c,rac,r0v,r2,r1,rl,r8k,rb,rp,rr,rG,r0p,r6l,r63,rbK,r0,r8g],[1,w2Z,w0k,w4V,wh,0xe4845e321dd6412a5d00,we,wq,0x5854089c9d91fd60d2200,0xc35a567f773e35289100,w0l,0x34997fd30b6370bce5600,wi,wj,wf,w2X,wk,0xf8d7c21aebef8ec16f00,w0l]⟩,⟨[r2J,rd,r6Y,rj,r2,re,r1,rl,r1c,r5,ri,rb,rh,r2B,rA,riL,r4v,r0,r0v],[3,wZ,wmx,w20,w2C,w2g,wR,w1o,w1c,w0g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w36]⟩,⟨[r2J,rd,r2i,rj,r2,re,r1,rl,r1c,r5,ri,rb,rh,r2B,rA,r4H,r4v,r0,r0v],[3,wZ,w4Z,w20,w2C,w2g,wR,w1o,w1c,w0g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w36]⟩,⟨[r2J,rd,r2i,rj,r1c,r2,re,r1,rl,r5,ri,rb,rh,r2B,rA,r4H,r4v,r0,r0v],[3,wZ,w4Z,w20,w1c,w2C,w2g,wR,w1o,w0g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w36]⟩,⟨[r2J,rd,rf9,rj,r2,re,r1,rl,r1c,r5,ri,rb,rh,r2B,rA,riL,r4v,r0,r0v],[3,wZ,wfa,w20,w2C,w2g,wR,w1o,0x5766983afbaa174052b00,w0g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w36]⟩,⟨[r2J,rd,r2i,rj,r2,re,r1,rl,rf9,r5,ri,rb,rh,r2B,rA,r4H,r4v,r0,r0v],[3,wZ,0x31207e217620f4306f436,w20,w2C,w2g,wR,w1o,w1c,w0g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w36]⟩,⟨[r2J,rd,rz,re,r2,r1,rl,rj,r1c,r5,ri,rb,rh,r2B,rA,r4H,r4v,r0,r0v],[3,wZ,w4Z,w2g,w2C,wR,w1o,w20,w1c,w0g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w36]⟩,⟨[r2J,r5,rd,r1c,rj,r2,r1,rl,r0v,re,ri,rb,rh,rF,rA,r4H,r4v,r0,r1L],[3,w0g,wZ,w1c,w20,w2C,wR,w1o,w36,w2g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w4Z]⟩,⟨[r2J,r5,rd,r1c,rj,r2,r1,rl,r0v,re,ri,rb,rh,r2B,rA,r4H,r4v,r0,rtI],[3,w0g,wZ,w1c,w20,w2C,wR,w1o,w36,w2g,w1D,w0y,wy,wz,wt,wA,wB,w1x,w4Z]⟩,⟨[r2J,r5,r67,rY,rzm,reb,rbD,ra,r7,r0z,rU,ry,rh,rF,rA,r4H,r4v,r0,rd],[1,w0k,0x2ba836918a30f008eb300,we,wmy,0x39daa28930a8b8b128ee,0x38f159c009bb25ff4d00,0x977dc6ef2ea3736c8800,0xe6869ea721ce67a6fe00,w47,w7l,w0b,wh,wi,wj,wf,wk,wI,0xe94c01a40ad54d768800]⟩,⟨[r2J,r5,r67,rr,rzn,r2,r0z,rl,rU,rY,rj,ry,rh,rF,rA,r4H,r4v,r0,r1L],[1,w0k,w1n,w6m,wZ,w3z,w47,wq,w7l,we,wZ,w0b,wh,wi,wj,wf,wk,wI,wf]⟩,⟨[r2J,rN,r67,rr,rbD,r2,r0z,rl,rY,rb,rg,r5,rh,rF,rA,r4H,rj,r4v,reb],[1,w1v,0x1ef11bafd961173762680,wlt,wmx,0x21086cf9c4ac6cd3fa580,w47,0x33f3e72bde5a19ac0480,we,wI,weJ,w0k,wh,wi,wj,wf,wfa,wk,0xe74cbe4acdf458284ae]⟩,⟨[r2J,rY,rd,rr,rj,rn7,r0z,rl,r2,rb,r0d,rh,rF,rA,r4H,r5,r4v,r0,r1L],[3,wR,wZ,w8t,waH,w1c,w48,w1o,wfb,w0y,w1D,wy,wz,wt,wA,w0g,wB,w1x,w4Z]⟩,⟨[r2J,rj,rY,r5,rf,rd,r0z,rl,rn7,r2,ri,r4,rh,rF,rA,r4H,r4v,r0,r1L],[3,wmz,wR,w0g,w2g,wZ,w48,w1o,w1c,wmA,w1D,w0y,wy,wz,wt,wA,wB,w07,w4Z]⟩,⟨[r2J,rq,rx,r7,rU,ra,r0z,r1o,rd,r5,ry,rh,rdH,raH,rcp,rcY,r6a,rY,r0],[1,w7e,w26,0x1ca4c05a748baffa43200,w7l,0xd06f20af385e996bd500,w47,0x71e2b38013764bfe9a00,wZ,w0k,w0b,wh,wj,wk,wf,wi,waH,we,wI]⟩,⟨[r2J,rd,rx,rU,rf,r0z,rl,rq,r5,ry,rh,rdH,raH,rcp,rcY,r6h,rj,rY,r0],[3,wZ,w1c,wmB,w8t,w48,w1o,w3G,w0g,w0y,wy,wt,wB,wA,wz,0xc02f1b44900131ad8b300,0x830ef027354c2ffa6be00,wR,w07]⟩,⟨[r2J,rq,rr,r0z,rl,r2,r5,rj,ry,rh,rdH,raH,rcp,rcY,r7X,rU,rY,r3M,r0],[1,0x73c42aff5ba8b6b07e48,w6m,w47,wq,0x17ca3c9c2d300f33ea100,w0k,wZ,w0b,wh,wj,wk,wf,wi,wZ,waI,we,w1n,wI]⟩,⟨[r2J,rx,rr,rq,r0z,rl,rd,r2,r5,rb,rg,rh,rdH,raH,rcp,rcY,rN,rj,rY],[3,w1c,w8t,w3G,w48,w1o,wZ,wfb,w0g,w07,0x2b6a9ebc626dcfcae0000,wy,wt,wB,wA,wz,w1x,waH,wR]⟩,⟨[r2J,rb3,rf,r2,r0z,rl,rd,r5,ri,r4,rh,rdH,raH,rcp,rcY,rq,rj,rY,r0],[3,w1c,w2g,wmA,w48,w1o,wZ,w0g,w1D,w0y,wy,wt,wB,wA,wz,w3G,wmz,wR,w07]⟩,⟨[r2J,rN,ra,rb,rg,rY,rzo,r0z,rj,r7,r5,r5W,rh,rF,rA,r4H,r4v,rd,r1L],[1,w1v,0xaa78e4d9dc8c8016f700,wI,weJ,we,0x2cd7e870350f80d392200,w47,w26,0x132731651d9729a50ba00,w0k,wmy,wh,wi,wj,wf,wk,w4T,0x60c19a1e3094075ef912]⟩,⟨[r2J,r5,rzp,r2,ry,rj,r0z,rl,rr,r4l,rU,rh,r2B,rA,r0G,rd,rY,r0,rl6],[3,w0g,w1c,wfb,w0y,w20,w48,w1o,w8t,w4Z,wmB,wy,wz,wt,wA,wZ,wR,w07,wB]⟩]
theorem Qi:WidePrice73.allOkay73 18 C44=true:=by decide +kernel
abbrev C45:_L:=[⟨[r2w,rr,rj,r0v,rp1,r1,rl,rau,r2,r5,r4,r9,rzq,rG,r0p,r6l,rp2,rbK,r0,rhn],[1,w6m,w26,wh,wZ,we,wq,wZ,w3z,w0k,w0P,w0c,w1E,wi,wj,wf,wZ,wk,wI,wfa]⟩,⟨[r2J,rzr,rd,r1c,r2,re,r1,ra,rj,r5,ri,rb,rh,r2B,rA,riL,r0g,r4v,r0,r0v],[5,wZ,waH,waJ,wmC,0x20fb3872e7402a4b68c00,w16,0x9f83ffbef632bbc300,w2h,w0l,0x3e7d2251a6d95f51cf000,w1w,w0T,w17,w0U,w0V,wZ,w0W,w1L,0xc369111d5a24751687d90]⟩,⟨[r2J,r2i,r6C,rj,rd,r2g,r1,ra,r2,r7,r5,r0g,rb,rh,r2B,rA,riL,r4v,r0,r0v],[5,0x755759913fac602f2680,w1c,w2h,w1E,w37,w16,w2x,w27,w2y,w0l,w38,w1w,w0T,w17,w0U,w0V,w0W,w1L,w2D]⟩,⟨[r2J,rd,r2i,rj,r7,r2,r1,ra,r0g,r6C,r5,rb,rg,rh,r2B,rA,r4H,r4v,r0,r0v],[5,w1E,w2E,w2h,w27,w27,w16,w2x,w1c,w1c,w0l,w1w,w8u,w0T,w17,w0U,w0V,w0W,w1L,w2D]⟩,⟨[r2J,rd,rz,rj,r7,r2,r1,ra,r0g,r6C,r5,rb,rg,rh,r2B,rA,r4H,r4v,r0,r0v],[5,w1E,w2E,w2h,w27,w27,w16,w2x,w1c,w1c,w0l,w1w,w8u,w0T,w17,w0U,w0V,w0W,w1L,w2D]⟩,⟨[r2J,r5a,rd,r7,r2,r0f,r5,r2g,ra,rj,r6C,r0g,rb,rh,rF,rA,r4H,r4v,r0,r1L],[5,waK,w1E,w2y,w27,w8v,w0l,w37,w2x,w2h,w1c,w38,w1w,w0T,w17,w0U,w0V,w0W,w1L,w2E]⟩,⟨[r2J,r6C,r1Y,rj,r7,r1L,rd,ra,r0g,r2,r5,rb,rg,rh,rF,rA,r4H,r4v,r0,r7Q],[15,wfc,w16,wmD,wfd,wfe,wmE,wmF,wfc,wfd,w42,w7k,0x1f57ed02bbbe9702489a00,w31,w32,w33,w34,w35,wmG,wff]⟩,⟨[r2J,r7,r1L,rj,r2g,raa,r6C,ra,rd,r2,r5,r0g,rb,rh,rF,rA,r4H,r4v,r0,rbG],[5,w2y,w2E,w2h,w37,w16,w1c,w2x,w1E,w27,w0l,w38,w1w,w0T,w17,w0U,w0V,w0W,w1L,w2D]⟩,⟨[r2J,r5a,rd,r9,r2,r0f,rj,r91,ra,r5,r6C,ri,r4,rh,rF,rA,r4H,r4v,r0,r1L],[5,waK,w1E,0x383e10cf60147614b9800,w27,w8v,w2h,w50,w2x,w0l,w1c,wmH,0x5f14976916c8d018e6d00,w0T,w17,w0U,w0V,w0W,w30,w2E]⟩,⟨[r2J,r6C,r1Y,r9,r91,r1L,rd,ra,r2,rj,r5,ri,r4,rh,rF,rA,r4H,r4v,r0,r7Q],[15,wfc,w16,0xa8ba326e203d623e2c800,wmI,wfe,wmE,wmF,wfd,wmD,w42,0x2d4d47fd051bdfcaf7200,0x11d3dc63b445a704ab4700,w31,w32,w33,w34,w35,w45,wff]⟩,⟨[r2J,r1L,rd,rj,r2,raa,r6C,ra,r0g,r91,r5,r4,r9,rh,rF,rA,r4H,r4v,r0,rbG],[5,w2E,w1E,w2h,w27,w16,w1c,w2x,wmH,-0x53264b3a703dd41da9600,w0l,0x4ffad4bf6a6a302a94700,0x29244e25b3b5d62667200,w0T,w17,w0U,w0V,w0W,w30,w2D]⟩,⟨[r2J,r7Z,r6C,r0g,rf,r2,r1q,rl,r67,rY,rj,rb,rg,rh,r2B,rA,r4H,r4v,r0,r1Z],[2,wfg,w47,wfh,wfi,wfj,wfk,wfl,wfm,wfn,wfo,waI,wfp,wfq,wfr,wfs,wft,wfu,wfv,wfw]⟩,⟨[r2J,r1q,r7Z,rj,r0g,r2,r1,rl,r1c,r0v,re,ri,rb,rh,r2B,rA,r4H,r4v,r0,rbc],[1,wmJ,w0k,wmK,w0k,wmL,we,wq,wmM,wmN,wmO,wmP,w0b,wh,wi,wj,wf,wk,w1v,wmQ]⟩,⟨[r2J,r7Z,r6C,r0g,rf,r67,rj,rl,r1q,rY,r2,rb,rg,rh,r2B,rA,r4H,r4v,r0,rbc],[2,wfg,w47,wfh,wfi,wfm,wfo,wfl,wfk,wfn,wfj,waI,wfp,wfq,wfr,wfs,wft,wfu,wfv,wfw]⟩,⟨[r2J,r1q,r7Z,rj,r0g,r2,r1,rl,r1c,r0v,re,ri,rb,rh,r2B,rA,r4H,r4v,r0,r3W],[1,wmJ,w0k,wmK,w0k,wmL,we,wq,wmM,wmN,wmO,wmP,w0b,wh,wi,wj,wf,wk,w1v,wmQ]⟩,⟨[r2J,r3W,r7Z,rf,rb,r1q,r67,rj,rl,r0g,rY,r6C,r2,rg,rh,r2B,rA,r4H,r4v,r0],[2,wfw,wfg,wfi,waI,wfk,wfm,wfo,wfl,wfh,wfn,w47,wfj,wfp,wfq,wfr,wfs,wft,wfu,wfv]⟩,⟨[r2J,rd,rq,re,r2,r1I,r1,rl,rj,r5,ri,rb,rh,rf4,rdI,r0G,rfa,r0v,r0,raH],[3,wZ,w3G,w2g,w2C,w4U,wR,w1o,w20,w0g,w1D,w0y,wy,0x2af8910967be1a998756a,wt,wA,wz,w36,w1x,wB]⟩,⟨[r2J,rd,rq,re,r2,r1I,r1,rl,rj,r5,ri,rb,rh,rf5,raH,r2R,rfb,r0v,r0,r9m],[3,wZ,w3G,w2g,w2C,w4U,wR,w1o,w20,w0g,w1D,w0y,wy,0x3032b9fd257a697f5b9cc,wB,wA,wt,w36,w1x,wz]⟩,⟨[r2J,rd,rq,re,r2,rf6,r1,rl,rj,r5,ri,rb,rh,raH,r1I,rfb,r2R,rfa,r0v,r0],[3,wZ,w3G,w2g,w2C,0x2a0b44147eea4a12e5136,wR,w1o,w20,w0g,w1D,w0y,wy,wB,w4U,wt,wA,wz,w36,w1x]⟩,⟨[r2J,rd,rq,r2,rr,r1I,r0z,rl,rj,r5,rb,rh,rdH,raH,rcp,rcY,rkU,r0d,rY,r0],[3,wZ,w3G,0x645f3ddc1e200d5c7d00,w8t,w4U,w48,w1o,w20,w0g,w0y,wy,wt,wB,wA,wz,w4U,w1D,wR,w1x]⟩,⟨[r2J,r0I,rj,r8k,rcc,r0z,rl,ri,riM,r1n,rq,rh,rdH,raH,rcp,rcY,ric,ry,rY,r0],[3,0x1d4cc837e6351261bcbe0,w2Y,0x108fc19d5d8b5f82276600,0xaf99975f78491d997f0,w48,w0x,w7m,0x2a54179251d2d7946810,0x9ec05477f0a76ab29a00,0x5855e55a3cdce60a97ad8,wy,wt,wB,wA,wz,w42,0x4b881eb70524bbf7bce00,wR,w07]⟩,⟨[r2J,rd,rq,re,r1I,r0z,rl,r2,rj,r5,ri,r4,rh,rdH,raH,rcp,rcY,rkU,rY,r0],[3,wZ,w3G,w2g,w4U,w48,w1o,w2C,w20,w0g,w1D,w0y,wy,wt,wB,wA,wz,w4U,wR,w07]⟩,⟨[r2J,r5,r6h,rd,re,r8a,r0z,rtn,r4l,rU,rY,r1s,ry,rh,r2B,rA,r0G,rj,r0,rl6],[1,w0k,0x3de7337fb0b9e004a2e80,0x683790579c2f4cb5ea80,0x1bc8085502c3accb1e700,0x1144020ea4ded9a9b140,0x1182c7e8f4c888b9fc9a5,0x1ef399bfd85cf00251740,0x2e326a9efde5a7ea4f2,w7l,we,-0x1144020ea4ded9a9b140,w0b,wh,wi,wj,wf,0x2e230c0ca07eb4ce44ec0,wI,wk]⟩,⟨[r2J,rY,rpy,r2,ri,r5,rj,r0z,rl,r4l,r1s,ry,rh,r2B,rA,r0G,r91,rf,r0,rl6],[1,we,w1E,0x426826e6dd88bb2edd500,w7l,w0k,0x4050d59cf23d659245600,0x3f111ecf4d2dd71dd7025,wq,-0x39daa28930a8b8b128ee,wZ,w0b,wh,wi,wj,wf,wZ,0x1119896f6770c32965600,wI,wk]⟩,⟨[r2J,rN,r1s,rb,r7,r8a,r2,r1,ra,rg,r0v,r5,rj,rh,r2B,rA,r0G,r4l,r0g,rl6],[5,w1L,w50,w30,w8w,w1E,w8w,w16,wmR,wmS,w2D,w0l,w8u,w0T,w17,w0U,w0V,w2E,wmT,w0W]⟩,⟨[r2J,rj,r1s,rd,ric,r2,r1,r5,r0v,ri,rb,r7,rh,r2B,rA,r0G,ra,r4l,r0,rl6],[5,w2h,w50,w1E,w1c,w27,w16,w0l,w2D,waJ,w1w,wmU,w0T,w17,w0U,w0V,w2x,w2E,w1L,w0W]⟩,⟨[r2J,ra,r1s,rd,r8a,r2,r1,rj,r5,raH,r0g,rb,r7,rh,rF,rdI,r07,r0v,r0,r5s],[5,wfx,w50,wfy,w37,w2y,w16,wfz,w0l,w0W,w38,w1w,w2y,w0T,w17,w0U,w0V,w2D,w1L,w2E]⟩,⟨[r2J,r8a,r7,rj,re,r1s,r1,ra,r5,r0v,rto,r0g,ry,rh,r2B,r1b,r2R,rn8,r0,r42],[3,0x351312baf8a24fffcb300,0x75416e4eea2ef7fcc3200,0x933388f51cdb133936600,0x265c86af9524e7ed06800,-0x5e20763a2438c3396b300,wR,0x502239a006282ffdd7f00,w0g,0x7e5bca65e06bdf7b0baf0,0x3aa0b72775177bfe61900,w7l,w0y,wy,wz,wt,wA,wB,w07,0xfb08ae3c331855eadeb6]⟩,⟨[r2J,r0v,r1s,rtp,rj,r0g,r8a,r1,r2,ra,r5,ry,rU,rh,r2B,r1b,r2R,rn8,r0,r42],[3,0x2f76e2c68b61cf6b4f0f0,-0x36ae026a79b3bb318ce00,0x71e09dd51c63c0ebba00,0x5e9aee8ae429b32eb8a00,0xec1164a0f3dc33461200,0x27ecec206a75f7fd2bc00,wR,w8w,0x35d5ec6ae9cf7ff899100,w0g,w0y,0x4ee4e79f550a100fbca00,wy,wz,wt,wA,wB,w07,0x91d77967c1b595d5e336]⟩,⟨[r2J,r7,r2,rb,r8a,r1s,r1,ra,r5,r0v,rN,rg,rj,rh,r2B,r1b,r2R,rn8,r0g,r42],[5,w8w,w8w,w30,w1E,w50,w16,wmR,w0l,w2D,w1L,wmS,w8u,w0T,w17,w0U,w0V,w0W,wmT,w2E]⟩,⟨[r2J,ri,rd,r5,r2,ric,r1s,r1,r0v,rj,rb,r7,rh,r2B,r1b,r2R,ra,rn8,r0,r42],[5,waJ,w1E,w0l,w27,w1c,w50,w16,w2D,w2h,w1w,wmU,w0T,w17,w0U,w0V,w2x,w0W,w1L,w2E]⟩,⟨[r2J,rcc,rY,r1s,rj,rb,r0z,rl,r4u,riM,rH,r0I,rh,rF,rA,rad,ri,r4v,r0g,r2a],[15,wfA,w4X,wfB,wfC,w45,wfD,w4Y,wfE,wfF,w7m,wfG,w31,w32,w33,w34,wfH,w35,wfI,-0xdccfc19a82cf569dd65f2]⟩]
theorem Qj:WidePrice73.allOkay73 19 C45=true:=by decide +kernel
abbrev C46:_L:=[⟨[r2J,r7r,r7,raD,rj,r1s,r0z,rl,rY,rf,r4,r9,rh,rF,rA,rad,rpz,r4v,r0,r2a],[5,wmV,wmW,wmX,0x844af79579ddca3ec91100,wmY,wmZ,w6o,w16,wn0,weY,w6p,w0T,w17,w0U,w0V,waL,w0W,w30,-0x17dbeb3f701bb71db822a6]⟩,⟨[r2J,r7r,r0g,r4u,rr,r1s,r0z,r5y,rY,ree,raC,r4,rg,rh,rF,rA,rad,r4v,r0,r2a],[269,0x344045168a80d87d85200,0x176d3bb2ae3f3c470ca9200,wn1,0xd8e483f4e8a7e0b4a58600,0x6d7a90c412c9f03e874400,0x1ce0f8e3aa3a6f0708e1ae1,0x91cb4efed59a0909c5e900,0x102f16e162628791cfdd0f,0xc238309c0602d88815c00,0x181f6304b3b4d9d3b5a4600,0x8297be31a98b3b7ad85d00,0x2b7799519f220530f3e7000,0x182379767e598e98680fc6,0x227d24c7d01d056fd84c8a,0x531df472e230b47d8038c,0x1e69484b94d411fddd2c6a,0x56e70bb3a3a5a169e7c54,0x1d2c0a3da3a3716dce20000,-0x5d72e7f83eb1d1609b3616]⟩,⟨[r2J,r4u,rl,re,rpQ,r2g,r1s,r0z,rY,ree,rj,r0g,r4,rh,rF,rA,rad,r4v,r0,r2a],[3,0x22751bbfe658ae0019100,0xdb80d6ed0a8808695d500,0x94f065f0702dba5782400,0xc17ceb171f6b98679ee00,w0c,wmC,wn2,wR,w0g,0x6b30c8c8ba0d393a86f00,w1n,w0y,wy,wz,wt,wA,wB,w07,-0xad8fe79b91fa2a137aca]⟩,⟨[r2J,r7r,r0w,rY,r1s,rH,re,r0z,rl,rj,ri,r4,rh,rF,rA,rad,r91,r4v,r0,r2a],[3,w2w,wn3,wR,waM,wn4,wn5,w6q,w0x,w20,w1D,w0y,wy,wz,wt,wA,wn6,wB,w07,wn7]⟩,⟨[r2J,rcP,rY,r2g,r4u,r0z,rl,rj,r40,rr,r4,r9,rh,rF,rA,rad,r1s,r4v,r0,r2a],[3,w2w,wR,waN,wfJ,w6q,w0x,wfK,wfL,wfM,w1B,w1C,wy,wz,wt,wA,wfN,wB,w07,wn7]⟩,⟨[r2J,r8q,r7,rY,r1s,r4u,r8r,r0z,rl,rj,r4,r9,rh,rF,rA,rad,rf,r4v,r0,r2a],[3,w0g,w51,wR,w52,w53,w54,w49,w0x,w55,w1B,w1C,wy,wz,wt,wA,w56,wB,w07,w3F]⟩,⟨[r2J,r8q,rj,r7,r8r,r1s,r0z,rl,rY,r4u,r4,r9,rh,rF,rA,rad,rf,r4v,r0,r2a],[3,w0g,w55,w51,w54,w52,w49,w0x,wR,w53,w1B,w1C,wy,wz,wt,wA,w56,wB,w07,w3F]⟩,⟨[r2J,rcc,rY,r1s,rj,rb,r0z,rl,r4u,riM,rH,r0I,rh,r2B,rA,r4H,ri,r4v,r0g,r3W],[15,wfA,w4X,wfB,wfC,w45,wfD,w4Y,wfE,wfF,w7m,wfG,w31,w32,w33,w34,wfH,w35,wfI,wn8]⟩,⟨[r2J,r7r,r1s,raD,rj,raC,r0z,rl,rY,r7,r4,r9,rh,r2B,rA,r4H,rH,r4v,r0,r3W],[3,w2w,waM,wn9,wna,wnb,w6q,w0x,wR,wnc,w1B,w1C,wy,wz,wt,wA,waL,wB,w07,w7n]⟩,⟨[r2J,rcP,rY,r2g,r4u,r0z,rl,rj,r40,rr,r4,r9,rh,r2B,rA,r4H,r1s,r4v,r0,r3W],[3,w2w,wR,waN,wfJ,w6q,w0x,wfK,wfL,wfM,w1B,w1C,wy,wz,wt,wA,wfN,wB,w07,w7n]⟩,⟨[r2J,r8q,r7,rj,r1s,r4u,r0z,rl,r8r,rY,r4,r9,rh,r2B,rA,r4H,rf,r4v,r0,r3W],[3,w0g,w51,w55,w52,w53,w49,w0x,w54,wR,w1B,w1C,wy,wz,wt,wA,w56,wB,w07,w46]⟩,⟨[r2J,r8q,r7,rY,r8r,rj,r0z,rl,r1s,r4u,r4,r9,rh,r2B,rA,r4H,rf,r4v,r0,r3W],[3,w0g,w51,wR,w54,w55,w49,w0x,w52,w53,w1B,w1C,wy,wz,wt,wA,w56,wB,w07,w46]⟩,⟨[r2J,rcc,rY,r0I,rj,r1s,r0z,rl,rb,riM,rH,r4u,rh,r2B,rA,r4H,ri,r4v,r0g,r4T],[15,wfA,w4X,wfG,wfC,wfB,wfD,w4Y,w45,wfF,w7m,wfE,w31,w32,w33,w34,wfH,w35,wfI,wn8]⟩,⟨[r2J,r7r,r1s,rH,raD,rj,raC,r0z,rl,rY,r7,r4,r9,rh,r2B,rA,r4H,r4v,r0,r4T],[3,w2w,waM,waL,wn9,wna,wnb,w6q,w0x,wR,wnc,w1B,w1C,wy,wz,wt,wA,wB,w07,w7n]⟩,⟨[r2J,rcP,rj,rY,r2g,r0z,rl,r4u,r40,rr,r4,r9,rh,r2B,rA,r4H,r1s,r4v,r0,r4T],[3,w2w,wfK,wR,waN,w6q,w0x,wfJ,wfL,wfM,w1B,w1C,wy,wz,wt,wA,wfN,wB,w07,w7n]⟩,⟨[r2J,r8q,r4u,rj,r1s,r8r,r0z,rl,r7,rY,r4,r9,rh,r2B,rA,r4H,rf,r4v,r0,r4T],[3,w0g,w53,w55,w52,w54,w49,w0x,w51,wR,w1B,w1C,wy,wz,wt,wA,w56,wB,w07,w46]⟩,⟨[r2J,r8q,r7,rY,r8r,rj,r0z,rl,r1s,r4u,r4,r9,rh,r2B,rA,r4H,rf,r4v,r0,r4T],[3,w0g,w51,wR,w54,w55,w49,w0x,w52,w53,w1B,w1C,wy,wz,wt,wA,w56,wB,w07,w46]⟩,⟨[r2J,r7,r1s,r8a,r0f,r2,rfT,ra,rj,rd,r5,r0g,rb,rh,r2B,rA,r07,r4v,r0,r5a],[5,w2y,w50,w37,w8v,w2y,w2E,wfx,wfz,wfy,w0l,w38,w1w,w0T,w17,w0U,w0V,w0W,w1L,waK]⟩,⟨[r2J,rd,r2,r0g,r0f,r1s,r8a,ra,r5,r5a,rj,rb,r7,rh,rF,rA,r07,r4v,r0,rfU],[5,wfy,w2y,w38,w8v,w50,w37,wfx,w0l,waK,wfz,w1w,w2y,w0T,w17,w0U,w0V,w0W,w1L,w2E]⟩,⟨[r2J,rcc,r0f,re,r0I,r7,r4u,rH,rl,rj,r5a,rb,r0g,rh,r2B,rA,r07,r4v,r1s,r5J],[3,w0g,w6r,0x72d180c119231ca4fc700,0x4797dcc106e8404d00,0xc6c5b2a802f4d1671b00,0x52c69b8115ee37bab2200,w0q,w0x,0x2a3701b4f38c5e8d8de00,w49,w07,w0q,wy,wz,wt,wA,wB,0xfa9293319f159a9d28800,w46]⟩,⟨[r2J,r7r,r1s,r0f,r4u,rpR,r0g,rl,raD,r5a,rpS,r4,rg,rh,r2B,rA,r07,r4v,r0,r5J],[3,w2w,0x83472f75a486bcca46b40,w6r,0x19fca003d601b9e557f00,0xd2ab1f17c7d72d8bbf580,w7m,w0x,0x72afcb7cd4b3c52fac0,0xd99db75c4d33bdccc5eef,0x741bf4504738e11a77bc0,w0y,0x1bed131d150892f0686c00,wy,wz,wt,wA,wB,w07,w7n]⟩,⟨[r2J,r7r,r1s,r7,r0f,rj,re,rl,raD,r5a,r4,r9,rh,r2B,rA,r07,rzs,r4v,r0,r5J],[5,wmV,wmY,wmW,w8v,0x343d35af38e85103ce5600,wn0,w6o,wmX,wmZ,weY,w6p,w0T,w17,w0U,w0V,waL,w0W,w30,0x17dbeb3f701bb71db822a6]⟩,⟨[r2J,r7r,r1s,raC,rmI,r5a,rr,r5y,riN,raD,r0f,r4,r9,rh,r2B,rA,r07,r4v,r0,r5J],[229,0x32578a5206ff40e067400,0x41aff075a4df9025845c00,0x15cd6613984c30244c3ba00,0x999e3d48cfe7da9151800,0x19ce359cfac2bf69a8f3519,0x1e376bddd13943824793400,0x7c1d5fcc91ad010851e100,0x15082775e5b382ab8015a00,wn1,-0xdc7044058837643fb2f57,0x125c7d0060feca894610000,0xb69b552141bb9a1b9f4b00,0x148c97efd16408247ad916,0x1d5c4285effa40957584ba,0x46c1f25c172882cfb762c,0x19e39e9d9b3f7adaf83d9a,0x49faef50999684a73e2b4,0x18d58d0021ab7f040520000,0x533749d7fce675c2ba24e6]⟩,⟨[r2J,r5J,r1s,rmI,rpQ,rl,rr,r5a,riN,rj,r0f,r4,r9,rh,r2B,rA,r07,r4v,r0,raD],[3,0xad8fe79b91fa2a137aca,-0x3d1758907032f3a3bc00,w0g,0x93ebd8666247e81067d00,0xadefc43c4d64581226400,w7m,wn2,0x48bbad08d3b48b3a6de00,0xd2901c086d17433ad2200,w6r,w1B,w1C,wy,wz,wt,wA,wB,w07,w1E]⟩,⟨[r2J,r7r,rH,r0f,rj,r1s,r0w,rl,re,r5a,ri,r4,rh,r2B,rA,r07,r91,r4v,r0,r5J],[3,w2w,wn4,w6r,w20,waM,wn3,w0x,wn5,w6q,w1D,w0y,wy,wz,wt,wA,wn6,wB,w07,w7n]⟩,⟨[r2J,rcP,r0f,r1s,r2g,rzt,r2,rl,rr,rj,r4,r9,rh,r2B,rA,r07,r5a,r4v,r0,r4u],[3,w2w,w6r,0x370556b50f064425d7ad8,waN,0x6e051731402bce4e5eb28,0x43f35caa783ba10bbb528,w0x,0xcfc55570e6ec450dd0200,0xb6bb2199da40e58a312b8,w1B,w1C,wy,wz,wt,wA,0x42dd0505f2f09e318c4ff,wB,w07,0x198be03921d24579eed48]⟩,⟨[r2J,r8q,r4u,r7,r1s,r8r,r5a,rl,r0f,rf,rj,r4,r9,rh,r2B,rA,r07,r4v,r0,r5J],[3,w0g,w53,w51,w52,w54,w49,w0x,w6r,w56,w55,w1B,w1C,wy,wz,wt,wA,wB,w07,w46]⟩,⟨[r2J,r8q,r0f,rj,r8r,rf,r1s,r5a,rl,r7,r4u,r4,r9,rh,r2B,rA,r07,r4v,r0,r5J],[3,w0g,w6r,w55,w54,w56,w52,w49,w0x,w51,w53,w1B,w1C,wy,wz,wt,wA,wB,w07,w46]⟩,⟨[r2J,r7,r1Y,r8a,rfV,r2,r1s,ra,rj,rd,r5,r0g,rb,rh,r2B,rA,r07,r4v,r0,r7Q],[15,wnd,w16,w8u,wfe,wnd,wmI,0xf3d550b5b7d3b4040c100,0x21d13314738afb418f2200,0x2794611b7cc643f468800,w42,waJ,w7k,w31,w32,w33,w34,w35,wmG,wff]⟩,⟨[r2J,r5,r1Y,r2,r0g,r8a,r1s,r4u,ra,rj,r7Q,rb,rd,rh,rF,rdI,r07,r4v,r0,rpA],[3,w0g,we,0x14922712d9daeb1333900,w1n,0x1f603d2bb279abb3b7380,-0x2e9b8a7d8e741efbab500,0x36db12dcef9d1d888980,0x2a986ad1e368aa47d9580,0x6ad7f62f1ef269ae60300,-0x2ef59357f8af85d325406,w0y,0x5dbdc506991c2e229580,wy,wz,wt,wA,wB,w1x,0x7c50e4454e614a9b89b6]⟩,⟨[r2J,rfW,r7Q,r7,r4u,rj,rb,r7Z,rl,r0g,rY,rH,r1s,re,rh,r2B,rA,r07,r4v,r0],[3,0x1182b49ac24a8fcef7aca,0x56e80e1e7f0bbe4d20c6f,0x9178019fb99d67f91b00,0x2422a099d5c1bb7a72200,0x662e68de460eb5294de00,w0y,w0g,w0x,w1n,wR,0x12daaaba3fbcfba3cde00,0x56385c02bcf2c034a8800,0x529d3b216cd3a247dc700,wy,wz,wt,wA,wB,w1x]⟩,⟨[r2J,r0g,r1s,r8a,rH,raa,r4u,ra,rj,rd,r5,r2,rb,rh,r2B,rA,r07,r4v,r0,rbG],[1,0x881759e6da2a2f084a00,-0x52d1b24139e9971984b8,0x54760365839d6201755c,0x52e0982e3440dc67b124,we,0x2de93903b69f5350138c,0x3d6bb402ff01d35a7a38,0x27115866f728d713c7718,0x1f3f41acddb40f60dc80,w0k,0x11377561647bbf3e07548,w0b,wh,wi,wj,wf,wk,w1v,0x132ce84478dd00f473f0]⟩]
theorem Qk:WidePrice73.allOkay73 19 C46=true:=by decide +kernel
abbrev C47:_L:=[⟨[r2J,rq,r2,rd,r2g,r1D,r1,ra,rj,r7,r5,r0g,rb,rh,rzu,rdI,r0G,riO,r0v,r0,raH],[5,w8x,w27,w1E,w37,waO,w16,w2x,w2h,w2y,w0l,w38,w1w,w0T,0xe4e3ef546e1934e39606,w0U,w0V,w17,w2D,w1L,w0W]⟩,⟨[r2J,rq,r2,rd,r2g,r1D,r1,ra,rj,r7,r5,r0g,rb,rh,rzv,raH,r2R,rn9,r0v,r0,r9m],[5,w8x,w27,w1E,w37,waO,w16,w2x,w2h,w2y,w0l,w38,w1w,w0T,0x170483362dc616cd45d54,w0W,w0V,w0U,w2D,w1L,w17]⟩,⟨[r2J,rq,r2,rd,r2g,rzw,r1,ra,rj,r7,r5,r0g,rb,rh,raH,r1D,rn9,r2R,riO,r0v,r0],[5,w8x,w27,w1E,w37,0xcc2beb26d808d188045a,w16,w2x,w2h,w2y,w0l,w38,w1w,w0T,w0W,waO,w0U,w0V,w17,w2D,w1L]⟩,⟨[r2J,rq,r2,rd,r0Z,r1D,r0z,ra,rj,rg,r5,r0g,rb,rh,rx,raH,rcp,rn9,riO,rY,r0],[3,wne,0x5083f6cf4a266b7fccad8,wnf,wng,wnh,0x25bc193e10dac34d1e1f,wni,0x6563e920fb52b17ab9a94,wnj,w0g,wnk,w0y,wy,0x2841fb67a51335bfe656c,wB,wA,wt,wz,wR,w1x]⟩,⟨[r2J,rd,rq,re,r2,r1I,rj,rl,rY,r5,ri,rb,rh,rna,rkU,rfb,rfa,rpT,r5Y,r0,r2I],[3,wZ,w3G,w2g,w2C,0x2645a2ea1db668e572094,w20,w1o,wR,w0g,w1D,w0y,wy,wA,wnl,wt,wz,wB,wfO,w1x,wnm]⟩,⟨[r2J,rd,r97,r2,rfb,rj,rl,rY,r5,ri,rb,rh,rab,rq,r0Z,rna,r3M,rpT,r5Y,r0,r2I],[3,wZ,wz,0x237db2ca1d49f236732b8,wt,0x5e525da0c06106d067490,w1o,wR,w0g,0x1d399ba9fab2da0a70e90,w0y,wy,wt,w3G,0x1d37beec5b67f160ab5b8,wA,0x2f5386e7e004e06a38b70,wB,wfO,w1x,wnm]⟩]
theorem QX:WidePrice73.allOkay73 20 C47=true:=by decide +kernel
abbrev C48:_L:=[⟨[r2J,rq,r2,rd,r2g,r1D,r7,ra,rj,rY,r5,r0g,rb,rh,rtJ,rdI,rF,riO,rzx,r5r,r0,r2I],[5,w8x,w27,w1E,w37,wnn,w2y,w2x,w2h,w16,w0l,w38,w1w,w0T,w0V,w0U,0x3c867c29f70c93d5a5ae,wnn,w0W,0x1216a6b7e6525c8b93bb4,w1L,0x6227b2f24a42f46bf9b47]⟩,⟨[r2J,rY,rq,r1I,r0Z,riP,rd,ra,rg,rj,r2,rb,rh,rnb,r5,rx,rzy,rg2,rtK,rtL,r0,r2I],[3,wR,wne,wfO,wng,wnh,wnf,wni,wnj,0x7b18b130dc8253bbd156c,0x3acf2ebf68f6c93eb5000,w0y,wy,wA,w0g,0x128d3357c3e3937ecea94,wt,wnk,wB,wz,w1x,0x290dce8be151984d5d791]⟩,⟨[r2J,rY,rq,r1I,r7,riP,rd,ra,rg,rj,r2,rb,rh,rfb,r5,rtL,rtJ,rg2,rpT,rfa,r0,r2I],[7,0x6bd00f61ba3ca0d204cd,0x5331588699e00c1265968,0xaa7d00af1a39ee626eb4,0x5692ef99922605a519c08,wnl,0x5c37fa7b5783a7a4369b8,0x1f84298832ebf7a024eb8,0xc3abda97ad864da14db78,0x14a83153ecb9870de20000,0x6be28faf756d437167970,0x365f893d9962e46c3f700,0xa0cdddf7de2abaafe992,0x229b390c9ee3be4cff24,0x7c5ff268ab214b560000,0x5ddf6a4b24590fbbd9ce,0xca974b3ee0673fb4dcfe,0x7cc380323949e3c964f28,0x242eb5e21c2a5087747c,0x87e1c7a27b5630156f90,0x8bf66185f201214a20900,0x9a774764b76387a10241d]⟩,⟨[r2J,r97,r2,rfa,rzz,rtM,r7,ra,rj,rY,r5,rg2,rb,rh,rd,rfb,rnb,rtK,rq,r0,r2I],[5,0x553e80578d1cf731375a,w27,0x4eddc7e4773ba41b21a0,w37,waO,w2y,w2x,w2h,w16,w0l,w38,w1w,w0T,w1E,w0U,w0V,w0W,w8x,w1L,0x777753082d8a3238478af]⟩]
theorem Q06:WidePrice73.allOkay73 21 C48=true:=by decide +kernel
abbrev C49:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem Qy:WidePrice73.allOkay73 1 C49=true:=by decide +kernel
abbrev C50:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r5X,rtN,rg3],[1,1,4]⟩,⟨[r5X,rtO,rg3],[1,1,4]⟩,⟨[r5X,rtP,rg3],[1,1,4]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem QY:WidePrice73.allOkay73 2 C50=true:=by decide +kernel
abbrev C51:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rg4,rtQ],[-1,1]⟩,⟨[rg4,rho],[-1,1]⟩,⟨[rat,rtR],[1,1]⟩,⟨[r0s,r7h],[1,-1]⟩,⟨[r0s,r9R],[1,1]⟩,⟨[r99,r0s],[-1,1]⟩,⟨[r99,r7h],[1,-1]⟩,⟨[r99,r9R],[1,1]⟩,⟨[r8B,rbL],[1,1]⟩,⟨[r0s,rbL],[1,1]⟩,⟨[r7h,r9R],[1,1]⟩,⟨[r8B,r9R],[1,1]⟩,⟨[r0s,r9a],[1,1]⟩,⟨[r8B,r9a],[1,1]⟩,⟨[r7h,r9a],[1,1]⟩,⟨[r0s,r9b],[1,1]⟩,⟨[r8B,r9b],[1,1]⟩,⟨[r7h,r9b],[1,1]⟩,⟨[rpU,riQ],[1,-1]⟩,⟨[riQ,rpV],[1,1]⟩]
theorem Q1:WidePrice73.allOkay73 3 C51=true:=by decide +kernel
abbrev C52:_L:=[⟨[r92,r93,rh7,rtS,rtT],[-4,4,4,4,1]⟩]
theorem Q0j:WidePrice73.allOkay73 5 C52=true:=by decide +kernel
abbrev C53:_L:=[⟨[r6j,rpW,rg,rb5,rpX],[4,4,4,4,1]⟩,⟨[r6j,r1r,rpY,rc9,rpZ],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,rzA,rtU],[4,4,4,4,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩,⟨[rnc,rg,rnd,rco,r47,r5q],[1,1,1,2,-3,1]⟩]
theorem QT:WidePrice73.allOkay73 6 C53=true:=by decide +kernel
abbrev C54:_L:=[⟨[r2,r27,rfA,rl7,rfB,rg5,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r44,r47,r0w,rhX,rcq,rc5,rne,rj],[-1,-5,-1,1,2,1,3,3]⟩]
theorem Q0e:WidePrice73.allOkay73 7 C54=true:=by decide +kernel
abbrev C55:_L:=[⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rhp],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,rnf,rng,r7,r2,r27,r2O,rtV],[2,4,1,1,2,51,43,1,-1]⟩,⟨[r2m,r5e,rnf,rng,r7,r2,r27,r2O,rtW],[2,4,1,1,2,51,43,1,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rhq,r9B],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rhr,r3,r6o,r6w,r6x,rbM],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r44,r8,rc5,r7,rbp,r3,rcq,riR,riS],[-4,56,24,4,8,8,8,20,-1]⟩,⟨[r44,r8,rc5,r7,r3,rcq,riR,rbp,riS],[-4,56,24,4,8,8,20,8,-1]⟩,⟨[rb2,rU,rl8,r54,rc1,riT,rcE,rnh],[4,6,8,14,6,12,12,-3]⟩]
theorem QL:WidePrice73.allOkay73 8 C55=true:=by decide +kernel
abbrev C56:_L:=[⟨[r2,r4D,rg,rcf,rtX,rtY,rtZ,r9B,rni,ru0],[2,-6,14,6,6,2,6,12,16,1]⟩,⟨[r9N,rey,rez,r1,riU,ra3,r43,rnj,rnk,rnl],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[r9N,r2O,rf7,riI,rf8,ra3,rzB,r43,rzC,rzD],[1,42,42,2,25,15,50,20,5,10]⟩]
theorem Q0b:WidePrice73.allOkay73 9 C56=true:=by decide +kernel
abbrev C57:_L:=[⟨[r2b,r0F,rx,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1b,r0],[1,wfP,wfQ,w0X,w0z,wa,w6s,wJ,w0e,w7,w9,w6,w8,wK]⟩,⟨[r2b,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,wfP,wfQ,w0X,w0z,wa,w6s,wJ,wK,0x1fbb994b0e9b5000,w7,w9,w6,w8,w0Q]⟩,⟨[r2b,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rh,rF,r1F,r0,r0i],[1,wfP,wfQ,w0X,w0z,wa,w6s,wJ,w0e,w1p,w9,w6,w8,w0Q,w7]⟩,⟨[r2b,r0i,rj,r0n,r1,r2,r0b,r5,rb,rr,rI,r1G,r0e,r0d,r0,r7i],[1,w7,w2F,w0h,wa,w6t,w0X,wJ,w0e,w2i,w9,w6,w8,w8y,w0Q,w57]⟩,⟨[r2b,r0i,rj,r0n,r1,r2,r0b,r5,rb,rr,rI,r0u,r1F,r0d,r0,r7i],[1,w7,w2F,w0h,wa,w6t,w0X,wJ,w0e,w2i,w9,w6,w8,w8y,w0Q,w57]⟩,⟨[r2b,rj,r0i,r9,r1,r2,r2z,r5,r4,rr,r0n,rI,r0u,r51,r0,rnm],[1,w2F,w7,w0H,wa,w6t,w0X,wJ,w0z,w2i,w0h,w9,w6,w8,wK,w8z]⟩,⟨[r2b,rd,r6a,r0i,rr,r1,ra,raI,rk,r5,r4,r9,rI,r0u,r51,r0,rhs],[1,0xa3823c1f63f8080,0x129a23623cc61d80,w7,0xa724a628522d280,wa,0xa3823c1f63f8080,0x1973d4480fe2f480,0x1d62421afb8e380,wJ,w0z,w0H,w9,w6,w8,wK,0x28e08f07d8fe020]⟩,⟨[r2b,rr,rk,r0i,r2,r1,r7X,r5,r4,r9,raI,rI,r0u,r51,r0],[1,0x291ab5a867e15400,w0X,w7,0x28e08f07d8fe0200,wa,w0X,wJ,w0z,w0H,w0h,w9,w6,w8,wK]⟩,⟨[r2b,rr,rj,r0i,r1,r2,rN,r5,rb,r0n,rI,r0u,r51,r2z,rg,rnm],[1,w2i,w2F,w7,wa,w6t,w0Q,wJ,wK,w0h,w9,w6,w8,w0X,waP,w8z]⟩,⟨[r2b,rN,rg,r0i,rr,r1,ra,rd,r2,r5,rb,raI,rI,r0u,r51,rj,rhs],[1,w0Q,waP,w7,wfR,wa,w0n,w0n,w6s,wJ,wK,w39,w9,w6,w8,w2G,72392568433062656]⟩,⟨[r2b,r0i,rk,r0n,r2,r1,r0J,r5,r4,r0w,r9,rI,r1G,r0e,r0,r7i],[1,w7,w2F,w0h,w4a,wa,w0X,wJ,w0z,w8A,w0H,w9,w6,w8,wK,w57]⟩,⟨[r2b,r0i,rk,r0n,r2,r1,r0J,r5,r4,r0w,r9,rI,r0u,r1F,r0,r7i],[1,w7,w2F,w0h,w4a,wa,w0X,wJ,w0z,w8A,w0H,w9,w6,w8,wK,w57]⟩,⟨[r2b,r2O,r9,rk,r0i,r2,r1,ra,rd,r5,r0w,r4,rI,r0u,r51,r0,r8s],[1,0x1ce0acbaf9716000,w0H,w2F,w7,0xf2d4aef5337b200,wa,0xda4fc34dfcdec00,0xda4fc34dfcdec00,wJ,-0x1cb4ebb130f9d000,w0z,w9,w6,w8,wK,w8z]⟩,⟨[r2b,rk,r9,r0i,r2,r1,r0w,r5,r4,rn7,rI,r0u,r51,r0,r0J],[1,w0X,w0H,w7,w4a,wa,0x10fe25e11bf08c00,wJ,w0z,w0h,w9,w6,w8,wK,w0X]⟩,⟨[r2b,rj,r0n,r1,r2,r0b,r5,rb,rr,ro,rI,r0u,r51,r0d,r0,rnn],[1,w2F,w0h,wa,w6t,w0X,wJ,w0e,w2i,w7,w9,w6,w8,w8y,w0Q,w8z]⟩,⟨[r2b,r9,rk,r0n,r2,r1,r0J,r5,r4,r0w,ro,rI,r0u,r51,r0,rnn],[1,w0H,w2F,w0h,w4a,wa,w0X,wJ,w0z,w8A,w7,w9,w6,w8,wK,w8z]⟩,⟨[r2b,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,rI,r0u,r3D,r0b,ru1,r0],[3,0x51dde93d3ed38800,w8B,w0d,0x5676d56c9910da00,0x16b19c7fda92d000,w21,0x2039d66735940000,w2H,w02,w03,w04,w05,0xd793b2b17565c00,0xeb3b78b830ec2a6,w7o]⟩,⟨[r2b,rj,r0n,r1,r2,r0b,r5,rb,rr,ro,rI,r1G,r0e,r0d,r7i,r0],[1,w2F,w0h,wa,w6t,w0X,wJ,w0e,w2i,w7,w9,w6,w8,w8y,w57,w0Q]⟩,⟨[r2b,r0i,rj,r0n,r1,r2,r0b,r5,rb,rr,rI,r0u,r1F,r0d,r7i,r0],[1,w7,w2F,w0h,wa,w6t,w0X,wJ,w0e,w2i,w9,w6,w8,w8y,w57,w0Q]⟩,⟨[r2b,r9,rk,r0n,r2,r1,r0J,r5,r4,r0w,ro,rI,r1G,r0e,r7i,r0],[1,w0H,w2F,w0h,w4a,wa,w0X,wJ,w0z,w8A,w7,w9,w6,w8,w57,wK]⟩,⟨[r2b,r0i,rk,r0n,r2,r1,r0J,r5,r4,r0w,r9,rI,r0u,r1F,r7i,r0],[1,w7,w2F,w0h,w4a,wa,w0X,wJ,w0z,w8A,w0H,w9,w6,w8,w57,wK]⟩]
theorem Qr:WidePrice73.allOkay73 16 C57=true:=by decide +kernel
abbrev C58:_L:=[⟨[r2b,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,ro,rI,r0u,r0E,rV],[3,w58,w59,w28,w4b,w5a,w0d,w0f,w5b,w5c,w5d,w28,w02,w03,w04,w05,w5e]⟩,⟨[r2b,r0i,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,r14,rI,r0u,r1F,rV],[3,w02,w59,w28,w4b,w5a,w0d,w0f,w5b,w5c,w5d,w28,w58,w03,w04,w05,w5e]⟩,⟨[r2b,r14,ru,rb,r12,r01,r1,r3n,r6,r0I,r8,ro,rI,r0u,r0E,r3,rV],[3,w58,w59,w0f,w4b,w28,w0d,w5c,w5b,w5a,w28,w02,w03,w04,w05,w5d,w5e]⟩,⟨[r2b,r0i,ru,rb,r12,r01,r1,r3n,r6,r0I,r8,r14,rI,r0u,r1F,r3,rV],[3,w02,w59,w0f,w4b,w28,w0d,w5c,w5b,w5a,w28,w58,w03,w04,w05,w5d,w5e]⟩,⟨[r2b,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,ro,rI,r0u,r0E,rr,r0,rV],[3,wJ,w5f,waQ,w29,waR,w0d,w5g,w1q,w1r,w02,w03,w04,w05,waS,w0f,w7p]⟩,⟨[r2b,r0i,rn,rk,rx,rj,r1,r1H,r4,r9,r0t,rI,r0u,r1F,rr,r0,rV],[3,w02,w5f,waQ,w29,waR,w0d,w5g,w1q,w1r,wJ,w03,w04,w05,waS,w0f,w7p]⟩,⟨[r2b,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,ro,rI,r0u,r0E,r0r,r0,rV],[3,wJ,waT,waU,waV,waW,w0d,w5g,w8B,w2H,w02,w03,w04,w05,w5f,w0f,w7p]⟩,⟨[r2b,r0i,r2,rk,r0j,re,r1,r1H,ri,r4,r0t,rI,r0u,r1F,r0r,r0,rV],[3,w02,waT,waU,waV,waW,w0d,w5g,w8B,w2H,wJ,w03,w04,w05,w5f,w0f,w7p]⟩,⟨[r2b,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[1,w0t,0xd3febca25343100,0x40d108defe85000,0x1080ef1cfcc83300,wa,0xbaedf33ca6d8300,0x174512cc08fef00,w0e,0xb44270e30c4ee00,w7,w9,w6,w8,w2j,wK,w1j]⟩,⟨[r2b,r1x,r6,re,r1,ru,r8,r3,r4,r9,ro,rI,r0u,r0E,rn,r0,rV],[1,w0t,waX,w2j,wa,waY,w5h,0xf4a2fe59b968100,w0z,w0H,w7,w9,w6,w8,w0r,wK,w1j]⟩,⟨[r2b,r7K,r6,re,r1,r4,rn,r1a,rc,rg,ro,rI,r0u,r0E,r3,r0,rV],[15,0x1dffc7083635780,0xc90990a35dda2000,0x35bb3064e3042400,w5i,w7q,0x55191ebad9abce00,0x2e28dc12533f480,0xaacc44c49884b200,0x711931adb0759800,w4c,w4d,w4e,w4f,0x694c79077df81200,w4g,-0x4c6c33c3952794c2]⟩,⟨[r2b,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,ro,rI,r0u,r0E,re,r0,rV],[1,w0t,w8C,w8D,w8E,w4h,wa,w6u,0xe479e94f9c5e400,w8F,w7,w9,w6,w8,w2j,wK,w1j]⟩,⟨[r2b,r1k,re,rn,rg,r1,r3,r7,rc,r4,ro,rI,r0u,r0E,r6,r0,rV],[3,w7r,w5j,waZ,0x79ec005082ffc00,w0d,0x1fbb994b0e9b5000,0x167fd54628a81a00,w29,w2H,w02,w03,w04,w05,wb0,w0f,w5k]⟩,⟨[r2b,r1y,re,rn,r6,r7,r1,r3,rg,r4,ro,rI,r0u,r0E,rc,r0,rV],[3,wb1,w5j,w0r,wb2,0x233145ca94e63a00,w0d,0x2614518d44ba6000,0x79ec005082ffc00,w2H,w02,w03,w04,w05,w29,w0f,w5k]⟩,⟨[r2b,r0i,r6,r3,re,r1,ru,rn,r4,r9,r2x,rI,r0u,r1F,r8,r0,rV],[1,w7,waX,wfS,w2j,wa,waY,w0r,w0z,w0H,w0t,w9,w6,w8,w5h,wK,w1j]⟩,⟨[r2b,r00,r8,r3,r6,r1,rc,r1v,r4,r7,ro,rI,r0u,r0E,rK,r0,rV],[5,wfT,0x236ff7833cbbfe00,0x5affa9170eaba940,0x7e63dbd45e6d3800,w12,wb3,wfU,w13,0x26af331fabff7700,w0I,w0Y,w0J,w0K,wfV,w2k,w3a]⟩,⟨[r2b,r1x,r7,r3,r8,r1,r6,rn,r4,r9,ro,rI,r0u,r0E,re,r0,rV],[1,w0t,0x8c42a00e8e1c600,0x13ac44e610076400,w5h,wa,0x1f1870aa48559400,w0r,w0z,w0H,w7,w9,w6,w8,w2j,wK,w1j]⟩,⟨[r2b,r00,r1K,r3,r8,r1,rc,r6,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[5,wfT,wfU,0x22f70a6646fa7640,0x2a8c8f5d6cd5e700,w12,wfW,wfX,w13,wfY,w0I,w0Y,w0J,w0K,wfV,w2k,w3a]⟩,⟨[r2b,rn,r1a,r8,re,r1,rc,r6,r4,r9,ro,rI,r0u,r0E,r3,r0,rV],[1,w0r,w0t,0x3bff8e106c6af00,w2j,wa,0x522ff62dcbdb500,w7s,0x963377f8436c300,0x27ad8e030140500,w7,w9,w6,w8,0x5c51b824a67e900,wK,w1j]⟩,⟨[r2b,r00,r1p,r3,r1,rc,r8,r6,r4,r7,ro,rI,r0u,r0E,re,r0,rV],[1,w7r,w7r,0x774dd5a33b80c00,wa,w0H,0x4717c21f1c23200,w7s,w0e,0x1c9559f45188200,w7,w9,w6,w8,0x2e8a259811fde00,wK,w1j]⟩,⟨[r2b,r1w,r8,r3,r6,r1,rc,r00,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[65,0x272338abac79080,0x1dfc13d7ca379cc00,0x1d8e409c21390bd00,0x3be29ca0c8145cc00,wfZ,0x3018a663b40de1000,wg0,wg1,0x224ecfa69ff3bac00,wg2,wg3,wg4,wg5,0x11455fd5977b19200,wg6,wg7]⟩,⟨[r2b,r1k,r6,re,r1,rc,rn,r3,r4,r9,ro,rI,r0u,r0E,r8,r0,rV],[3,w7r,wb0,w5j,w0d,0xf68fe2896391f00,waZ,wb4,0x1c29a67e8ca44900,0x7708aa0903c0f00,w02,w03,w04,w05,0xb3feaa314540d00,w0f,w5k]⟩,⟨[r2b,r1t,r8,r00,r3,r1,rc,r6,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[35,0x9c8ce2aeb1e420,0x11161e822ae0dac00,0x3c4a7d3ae5faa80,0xeea3c7f11de65280,0x1891c1baae7bca21,0x18406822282889200,0x21e46d2f06fd98200,0xf1c4efc880bffa00,0xf2e3e1ef83b84800,0x1754fa1bb093aeea,0x2818635bfcb9645e,0x9b29af4e0943064,0x263bbf70ee00a7e6,0x8981ae39bb01a000,0x22b52faa17f9df800,-0xb251ce1db15c5b1a]⟩,⟨[r2b,r1y,r6,rn,r3,r1,rc,re,r4,r9,ro,rI,r0u,r0E,r8,r0,rV],[3,wb1,wb2,w0r,wb4,w0d,wg8,w5j,wg9,wga,w02,w03,w04,w05,wgb,w0f,w5k]⟩,⟨[r2b,r00,r2N,rj,r6,r1,rr,r2,r4,r9,ro,rI,r0u,r0E,rx,r0,rV],[1,w0t,w4i,w4h,w5l,wa,wb5,0x9c8ce2aeb1e4200,w0z,w0H,w7,w9,w6,w8,w0h,wK,w1j]⟩,⟨[r2b,r0i,rx,r2,r6,r1,rr,rj,r4,r9,r00,rI,r0u,r1F,rn,r0,rV],[1,w7,w0h,wgc,w5l,wa,wb5,w4h,w0z,w0H,w0t,w9,w6,w8,w4i,wK,w1j]⟩,⟨[r2b,r00,r0j,rk,r6,r1,r2,re,ri,r4,ro,rI,r0u,r0E,r0r,r0,rV],[1,w0t,wb6,wb7,w5l,wa,wb8,wb9,w0h,w0e,w7,w9,w6,w8,w4i,wK,w1j]⟩,⟨[r2b,r0i,r0j,rk,r6,r1,r2,re,ri,r4,r00,rI,r0u,r1F,r0r,r0,rV],[1,w7,wb6,wb7,w5l,wa,wb8,wb9,w0h,w0e,w0t,w9,w6,w8,w4i,wK,w1j]⟩,⟨[r2b,r2y,re,rc,r6,r1,r0S,r4,r9,ro,rI,r0u,r0E,r7,r0,rV],[1,w0t,w2j,w8E,w6u,wa,w4h,w8F,w8C,w7,w9,w6,w8,w8D,wK,w1j]⟩,⟨[r2b,r0i,re,rc,r6,r1,r0S,r4,r9,r2y,rI,r0u,r1F,r7,r0,rV],[1,w7,w2j,w8E,w6u,wa,w4h,w8F,w8C,w0t,w9,w6,w8,w8D,wK,w1j]⟩,⟨[r2b,r02,r4,r3,rc,r1,ru,r1v,r6,r8,ro,rI,r0u,r0E,rK,r0,rV],[5,0x2e8a259811fde0,w13,0x51a7bd9ae48978e0,wb3,w12,0x18cbc9f7a81b7bc0,0x167a3eaf575c620,0x6cdda7bc79216740,0x236ff7833cbbfe00,w0I,w0Y,w0J,w0K,0x1c9792ed1c391340,w2k,w3a]⟩,⟨[r2b,rn,r1x,rk,r7,r1,r3,r8,r4,r9,ro,rI,r0u,r0E,r6,r0,rV],[1,w0r,w0t,w2j,0x8c42a00e8e1c600,wa,0x19c14360ac36ca00,w5h,w0z,w0H,w7,w9,w6,w8,0x1f1870aa48559400,wK,w1j]⟩]
theorem Q5:WidePrice73.allOkay73 17 C58=true:=by decide +kernel
abbrev C59:_L:=[⟨[r2b,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[5,wfU,wfX,wfT,0x2c0e05bdfa7e0c00,w12,0x2a8c8f5d6cd5e700,wfW,w13,wfY,w0I,w0Y,w0J,w0K,wfV,w2k,w3a]⟩,⟨[r2b,r1a,r6,r8,r3,r1,rn,rc,r4,r7,ro,rI,r0u,r0E,re,r0,rV],[1,w0t,w7s,91514555405085184,0x83ff4627a7bee00,wa,w0r,w0H,w0e,0x4f5b1c060280a00,w7,w9,w6,w8,w2j,wK,w1j]⟩,⟨[r2b,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,ro,rI,r0u,r0E,r0,rV],[11,w7t,0x289e34daf3fa000,0x3b53257bf4d08000,0x3961dae164daca00,0x7b8c7db95ec6419,0xe3cfe2a94d7e3c00,0x61c0aaeac6b04c00,0x47c144d09883a600,0x9fc45bba2a812800,0x53c84ae18d02fe00,0x75538a99de5459a,0xc99f3576caf4b6e,0x30c3f544694f944,0xc0426396f5f4ab6,0xae87cb1cd0563800,-0x380b14e4c2b6a04a]⟩,⟨[r2b,r1w,r8,r3,r6,r1,rc,r02,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[125,0x59e8fabd5d71880,0x3f623c9c4c2060400,0x42903813feeafed00,0x72050935bb6165400,0x57bf6abf4a9588bf,0x5da315355ab911800,wg0,0x35f7633cc14f6c600,0x4443d7530d2528c00,0x53540f8776a1b9d6,0x8f32876d18df41e2,0x22a2728f22113f1c,0x888c3e0108ddc55a,0x2bcc0f1fa2af92400,0x7bf4cecd310eb0800,-0x27cdb04b33049d7a6]⟩,⟨[r2b,r1k,r8,r3,re,r1,r6,rn,rr,r4,r9,ro,rI,r0u,r0E,r0,rV],[3,w7r,w29,0x512b07f640e2400,w5j,w0d,wb0,waZ,0x1ed1fc512c723e00,w1q,w1r,w02,w03,w04,w05,w0f,w5k]⟩,⟨[r2b,r1t,r8,r3,rc,r1,r02,r6,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[65,0x167a3eaf575c620,0x23c4ec791cbef1800,0x216b383b00b75ea80,0x2d09e5f64a946c600,wfZ,0x3c4a7d3ae5faa80,0x3ef15d0e318dd1600,wg1,0x1c314ecbcd00d1800,wg2,wg3,wg4,wg5,0x165a60edcd84c3d00,wg6,wg7]⟩,⟨[r2b,r1y,r8,rn,r3,r1,r6,re,rc,r4,r9,ro,rI,r0u,r0E,r0,rV],[3,wb1,wgb,w0r,wb4,w0d,wb2,w5j,wg8,wg9,wga,w02,w03,w04,w05,w0f,w5k]⟩,⟨[r2b,r0i,r0t,rk,rr,r1,rx,rj,r4,r9,r02,rI,r0u,r1F,rn,r0,rV],[25,w6v,w7u,wgd,wge,w6w,wgf,wgg,wgh,wgi,w7v,w6x,w6y,w6z,w7w,w6A,wba]⟩,⟨[r2b,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,ro,rI,r0u,r0E,r0r,r0,rV],[5,93361028803214208,0x591ba122c0d34200,0x28c97da5fff07700,0x736aae1461276580,w12,0x8851c5039d53be80,0x4a7eb41fd98880,0x9aaae98a421d8700,w13,w0I,w0Y,w0J,w0K,0x6a8fbfeb84f1ed00,w2k,w3a]⟩,⟨[r2b,r02,r1K,r0j,rk,r1,r2,r3,ri,r4,ro,rI,r0u,r0E,r0r,r0,rV],[5,82876798618138432,0x6fbe0e2fc64cc0,0xed2fb3e9c5fe7b00,0xbda2811dc50f5400,w12,0x10b1a561b8be54200,0x48091cc275086ec0,w8G,w13,w0I,w0Y,w0J,w0K,0x60606d4b2a344380,w2k,w3a]⟩,⟨[r2b,r02,r1p,rk,r0j,r1,r2,re,ri,r4,ro,rI,r0u,r0E,r0r,r0,rV],[5,93361028803214208,0x4a7eb41fd98880,0x736aae1461276580,0xea46c0e0877f2600,w12,0x10b1a561b8be54200,0x4a37d30963e7ee80,w8G,w13,w0I,w0Y,w0J,w0K,0x5eebf3c68af49900,w2k,w3a]⟩,⟨[r2b,r1w,r0j,rk,re,r1,r2,r02,ri,r4,ro,rI,r0u,r0E,r0r,r0,rV],[5,5242115092537888,0xea46c0e0877f2600,0x7424ead6b0c73ac0,0x497d964714481940,w12,0x109a5dc96eca59780,82876798618138432,w8G,w13,w0I,w0Y,w0J,w0K,0x5eebf3c68af49900,w2k,w3a]⟩,⟨[r2b,r1t,r0j,rk,r2,r1,r02,re,ri,r4,ro,rI,r0u,r0E,r0r,r0,rV],[65,0x6fbe0e2fc64cc0,0xc02b149c3526e4000,0x5f23df5ce43bb2500,0xd90565f661aa45a00,wfZ,0xf636e2cf2995b00,0x3af0298b4be0c1f00,0x3de27d20c82807400,wg1,wg2,wg3,wg4,wg5,0x4e088204346e86e00,wg6,wg7]⟩,⟨[r2b,r0i,r0t,rk,r2,r1,r0j,re,ri,r4,r02,rI,r0u,r1F,r0r,r0,rV],[25,w6v,w7u,wgj,wgk,w6w,wgl,wgm,wgn,wbb,w7v,w6x,w6y,w6z,w7w,w6A,wba]⟩,⟨[r2b,r09,r4,r3,rc,r1,r6,r1v,r8,ru,ro,rI,r0u,r0E,rK,r0,rV],[5,0x3e0d87756d5280,w13,0x4e52839455ea4a80,wb3,w12,0x6c4285e9d3901900,96863165175460224,0x2849061869467000,0x16fa647fb7679100,w0I,w0Y,w0J,w0K,wgo,w2k,w3a]⟩,⟨[r2b,r09,r1K,r3,r8,r1,rc,r6,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[5,0x3e0d87756d5280,96863165175460224,0x25feb38382d0fd80,0x31d2253d2fa59200,w12,wfW,wfX,w13,wfY,w0I,w0Y,w0J,w0K,wgo,w2k,w3a]⟩,⟨[r2b,r1a,r3,r8,rn,r1,rc,r6,r4,r7,ro,rI,r0u,r0E,re,r0,rV],[1,w0t,0x83ff4627a7bee00,91514555405085184,w0r,wa,w0H,w7s,w0e,0x4f5b1c060280a00,w7,w9,w6,w8,w2j,wK,w1j]⟩,⟨[r2b,r09,r1p,rc,r8,r1,r6,re,r4,r9,ro,rI,r0u,r0E,r3,r0,rV],[5,0x79da9e90dbee00,80030642421356032,0x9d13048c866e100,0x229da90aa92f1300,w12,0x6be0cd62d3c2ec00,wgo,0x3ecde2231c5f7700,0x1c44090677b1c100,w0I,w0Y,w0J,w0K,0x2729b4f70bfa0700,w2k,w3a]⟩,⟨[r2b,r1w,r6,r3,r8,r1,rc,r09,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[95,0x408619b484f5480,0x56f3d2eb41bae1000,0x300f3c58101205500,0x361f12368e3173c00,0x42b032686be24935,0x46ddddcc876379400,wg0,0x2903b1d2038e48200,0x3349537cd68c71c00,0x3f545db8df47b632,0x6cd47b6764d2a2b6,0x1a52800661923a34,0x67c6be7baa9410de,0x241ca6f7ff596da00,0x5e34ef16d35d15800,-0x1e4029d2c05faae22]⟩,⟨[r2b,r1k,re,rr,r8,r1,r6,rn,r4,r9,ro,rI,r0u,r0E,r3,r0,rV],[3,w7r,w5j,0x1ed1fc512c723e00,w29,w0d,wb0,waZ,w1q,w1r,w02,w03,w04,w05,0x512b07f640e2400,w0f,w5k]⟩,⟨[r2b,r1t,rc,r3,r8,r1,r09,r6,r4,rg,ro,rI,r0u,r0E,rK,r0,rV],[25,0x810c336909ea90,0x115293861caf3d600,0xc155d2e84a570f40,0xf91aba31ee3bda00,w6w,0x1e253e9d72fd540,0x1835728f4e22da600,wbb,0xad7e33ab14f15800,w6v,w6x,w6y,w6z,0x980cd9f940a0f600,w6A,-0x7f5f00f0a341f7ee]⟩,⟨[r2b,r1y,r6,r3,r8,r1,rn,re,r4,r9,ro,rI,r0u,r0E,rc,r0,rV],[3,wb1,wb2,wb4,wgb,w0d,w0r,w5j,wg9,wga,w02,w03,w04,w05,wg8,w0f,w5k]⟩,⟨[r2b,r0i,r0t,rk,rr,r1,rx,rj,r4,r9,r09,rI,r0u,r1F,rn,r0,rV],[15,w4c,w6B,wgp,wgq,w5i,wgr,wgs,wgt,wgu,w6C,w4d,w4e,w4f,w6D,w4g,w8H]⟩,⟨[r2b,r09,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r0u,r0E,r0r,r0,rV],[15,w6C,w6B,wbc,wbd,w5i,wbe,wbf,wbg,w7q,w4c,w4d,w4e,w4f,w6D,w4g,w8H]⟩,⟨[r2b,r0i,r0t,rk,r2,r1,r0j,re,ri,r4,r09,rI,r0u,r1F,r0r,r0,rV],[15,w4c,w6B,wbc,wbd,w5i,wbe,wbf,wbg,w7q,w6C,w4d,w4e,w4f,w6D,w4g,w8H]⟩,⟨[r2b,r14,ru,r8,r12,r01,r1,rb,r3n,r3,r0I,ro,rI,r0u,r1P,r6,r3j],[3,w58,w59,w28,w4b,w28,w0d,w0f,w5c,w5d,w5a,w02,w03,w04,w05,w5b,w5e]⟩,⟨[r2b,r14,ru,r0I,r12,r3,r1,r3n,r6,r8,r01,ro,rI,r0u,r1P,rb,r3j],[3,w58,w59,w5a,w4b,w5d,w0d,w5c,w5b,w28,w28,w02,w03,w04,w05,w0f,w5e]⟩,⟨[r2b,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,ro,rI,r0u,r1P,rr,r0,r3j],[3,wJ,w5f,waQ,w29,waR,w0d,w5g,w1q,w1r,w02,w03,w04,w05,waS,w0f,w7p]⟩,⟨[r2b,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,ro,rI,r0u,r1P,r0r,r0,r3j],[3,wJ,waT,waU,waV,waW,w0d,w5g,w8B,w2H,w02,w03,w04,w05,w5f,w0f,w7p]⟩,⟨[r2b,r2x,r6,r3,re,r1,ru,rn,r4,r9,ro,rI,r0u,r1P,r8,r0,r3j],[1,w0t,waX,wfS,w2j,wa,waY,w0r,w0z,w0H,w7,w9,w6,w8,w5h,wK,w1j]⟩,⟨[r2b,r00,rx,r2,r6,r1,rr,rj,r4,r9,ro,rI,r0u,r1P,rn,r0,r3j],[1,w0t,w0h,wgc,w5l,wa,wb5,w4h,w0z,w0H,w7,w9,w6,w8,w4i,wK,w1j]⟩,⟨[r2b,r00,r0j,rk,r6,r1,r2,re,ri,r4,ro,rI,r0u,r1P,r0r,r0,r3j],[1,w0t,wb6,wb7,w5l,wa,wb8,wb9,w0h,w0e,w7,w9,w6,w8,w4i,wK,w1j]⟩]
theorem Ql:WidePrice73.allOkay73 17 C59=true:=by decide +kernel
abbrev C60:_L:=[⟨[r2b,r2y,re,rc,r6,r1,r0S,r4,r9,ro,rI,r0u,r1P,r7,r0,r3j],[1,w0t,w2j,w8E,w6u,wa,w4h,w8F,w8C,w7,w9,w6,w8,w8D,wK,w1j]⟩,⟨[r2b,r02,r0t,rk,rr,r1,rx,rj,r4,r9,ro,rI,r0u,r1P,rn,r0,r3j],[25,w7v,w7u,wgd,wge,w6w,wgf,wgg,wgh,wgi,w6v,w6x,w6y,w6z,w7w,w6A,wba]⟩,⟨[r2b,r02,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r0u,r1P,r0r,r0,r3j],[25,w7v,w7u,wgj,wgk,w6w,wgl,wgm,wgn,wbb,w6v,w6x,w6y,w6z,w7w,w6A,wba]⟩,⟨[r2b,r09,r0t,rk,rr,r1,rx,rj,r4,r9,ro,rI,r0u,r1P,rn,r0,r3j],[15,w6C,w6B,wgp,wgq,w5i,wgr,wgs,wgt,wgu,w4c,w4d,w4e,w4f,w6D,w4g,w8H]⟩,⟨[r2b,r09,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r0u,r1P,r0r,r0,r3j],[15,w6C,w6B,wbc,wbd,w5i,wbe,wbf,wbg,w7q,w4c,w4d,w4e,w4f,w6D,w4g,w8H]⟩,⟨[r2b,r14,ru,r8,r12,r01,r1,rb,r3n,r3,r0I,ro,rI,r0u,r1P,r6,r6p],[3,w58,w59,w28,w4b,w28,w0d,w0f,w5c,w5d,w5a,w02,w03,w04,w05,w5b,w5m]⟩,⟨[r2b,r14,ru,r0I,r12,r3,r1,r3n,r6,r8,r01,ro,rI,r0u,r1P,rb,r6p],[3,w58,w59,w5a,w4b,w5d,w0d,w5c,w5b,w28,w28,w02,w03,w04,w05,w0f,w5m]⟩,⟨[r2b,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,ro,rI,r0u,r1P,rr,r0,r6p],[3,wJ,w5f,waQ,w29,waR,w0d,w5g,w1q,w1r,w02,w03,w04,w05,waS,w0f,0x1eac4554106e125a]⟩,⟨[r2b,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,ro,rI,r0u,r1P,r0r,r0,r6p],[3,wJ,waT,waU,waV,waW,w0d,w5g,w8B,w2H,w02,w03,w04,w05,w5f,w0f,0x1eac4554106e125a]⟩,⟨[r2b,r2x,r6,r3,re,r1,ru,rn,r4,r9,ro,rI,r0u,r1P,r8,r0,r6p],[1,w0t,waX,wfS,w2j,wa,waY,w0r,w0z,w0H,w7,w9,w6,w8,w5h,wK,w5n]⟩,⟨[r2b,r00,rx,r2,r6,r1,rr,rj,r4,r9,ro,rI,r0u,r1P,rn,r0,r6p],[1,w0t,w0h,wgc,w5l,wa,wb5,w4h,w0z,w0H,w7,w9,w6,w8,w4i,wK,w5n]⟩,⟨[r2b,r00,r0j,rk,r6,r1,r2,re,ri,r4,ro,rI,r0u,r1P,r0r,r0,r6p],[1,w0t,wb6,wb7,w5l,wa,wb8,wb9,w0h,w0e,w7,w9,w6,w8,w4i,wK,w5n]⟩,⟨[r2b,r2y,re,rc,r6,r1,r0S,r4,r9,ro,rI,r0u,r1P,r7,r0,r6p],[1,w0t,w2j,w8E,w6u,wa,w4h,w8F,w8C,w7,w9,w6,w8,w8D,wK,w5n]⟩,⟨[r2b,r02,r0t,rk,rr,r1,rx,rj,r4,r9,ro,rI,r0u,r1P,rn,r0,r6p],[25,w7v,w7u,wgd,wge,w6w,wgf,wgg,wgh,wgi,w6v,w6x,w6y,w6z,w7w,w6A,0x798d1ade26434dee]⟩,⟨[r2b,r02,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r0u,r1P,r0r,r0,r6p],[25,w7v,w7u,wgj,wgk,w6w,wgl,wgm,wgn,wbb,w6v,w6x,w6y,w6z,w7w,w6A,0x798d1ade26434dee]⟩,⟨[r2b,r09,r0t,rk,rr,r1,rx,rj,r4,r9,ro,rI,r0u,r1P,rn,r0,r6p],[15,w6C,w6B,wgp,wgq,w5i,wgr,wgs,wgt,wgu,w4c,w4d,w4e,w4f,w6D,w4g,0x4c063a5f193bff42]⟩,⟨[r2b,r09,r0t,rk,r2,r1,r0j,re,ri,r4,ro,rI,r0u,r1P,r0r,r0,r6p],[15,w6C,w6B,wbc,wbd,w5i,wbe,wbf,wbg,w7q,w4c,w4d,w4e,w4f,w6D,w4g,0x4c063a5f193bff42]⟩,⟨[r2b,rk,rr,rd,r0i,r1,ra,r0S,r20,r4,r9,r9j,rI,r0u,r51,rj,r0,r8s],[3,0x1dab7a4d692c8200,0x35a99a71a0c33600,0x130978f947e75c00,w02,w0d,0x130978f947e75c00,wgv,w21,w1q,w1r,0x77f400b3d874d800,w03,w04,w05,0x324b047592374e00,w0f,0x1aa831ca56b72900]⟩,⟨[r2b,r00,r2,rd,r0i,r1,ra,r0S,rr,r4,r9,r9j,rI,r0u,r51,rj,r0,r8s],[3,w7t,0xcb2d56cdcefe00,0xf3aa404c107ec00,w02,w0d,0xf3aa404c107ec00,wgv,0x62906891256d7800,w1q,w1r,0x966aa8580f705800,w03,w04,w05,0x4d1b5f0b963c3c00,w0f,0x1aa831ca56b72900]⟩,⟨[r2b,rj,rr,rd,r0i,r1,ra,r02,r0S,r4,r9,r9j,rI,r0u,r51,rk,r0,r8s],[3,0x446177ff12dca200,0x4d25110035cfbe00,w7s,w02,w0d,w7s,w7t,0x2d0fe8f186a4a000,w1q,w1r,0xa64874fd96be0000,w03,w04,w05,0x8b9e70c835f9a00,w0f,0x2035d30446125700]⟩,⟨[r2b,rj,r2,rd,r0i,r1,ra,r09,r0S,r4,r9,r9j,rI,r0u,r51,rk,r0,r8s],[1,94373103488183296,0x124f840828210200,0x7311ec252625400,w7,wa,0x7311ec252625400,w0t,0x1014170635e6b800,w0z,w0H,0x365eb2f4293a2800,w9,w6,w8,0x18648282c4506800,wK,0xb004e042ef21300]⟩,⟨[r2b,rj,r3n,raI,r0i,r2,r1,r8k,rb,r01,rr,rI,r0u,r51,r63,r0,r8s],[1,w6u,wJ,w5h,w7,0x92655577f4e5a00,wa,0x32229970eab2c400,0x97241ed03625e00,w0r,0x31fca16af2ca3000,w9,w6,w8,w4b,0x66b8ab883eb4a00,w0r]⟩,⟨[r3x,rd,r6Y,rf,r2,re,r1,ra,r1c,r5,ri,rb,rh,r1G,r0e,rcZ,r0,r0i],[1,w0n,72392568433062656,w1p,w2N,w2G,wa,w0n,w39,wJ,w0h,w0e,w7,w9,w6,w8,w0Q,w3b]⟩,⟨[r3x,rd,r2i,rf,r2,re,r1,ra,r1c,r5,ri,rb,rh,r1G,r0e,r2r,r0,r0i],[1,w0n,w6E,w1p,w2N,w2G,wa,w0n,w39,wJ,w0h,w0e,w7,w9,w6,w8,w0Q,w3b]⟩,⟨[r3x,rd,r2i,rf,r1c,r2,re,r1,ra,r5,ri,rb,rh,r1G,r0e,r2r,r0,r0i],[1,w0n,w6E,w1p,w39,w2N,w2G,wa,w0n,wJ,w0h,w0e,w7,w9,w6,w8,w0Q,w3b]⟩,⟨[r3x,rd,rf9,re,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r1G,r0e,rcZ,r0,r0i],[1,w0n,wgw,w2G,w2N,wa,w0n,w1p,0x113e11d6b54cda00,wJ,w0h,w0e,w7,w9,w6,w8,w0Q,w3b]⟩,⟨[r3x,rd,r2i,rf,r2,re,r1,ra,rf9,r5,ri,rb,rh,r1G,r0e,r2r,r0,r0i],[1,w0n,0x9b6af4daa97d0e2,w1p,w2N,w2G,wa,w0n,w39,wJ,w0h,w0e,w7,w9,w6,w8,w0Q,w3b]⟩,⟨[r3x,rd,rV,re,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r1G,r0e,r2r,r0,r0i],[1,w0n,w6E,w2G,w2N,wa,w0n,w1p,w39,wJ,w0h,w0e,w7,w9,w6,w8,w0Q,w3b]⟩,⟨[r3x,r5,rd,r1c,rf,r2,r1,ra,r0i,re,ri,rb,rh,rF,r0e,r2r,r0,r3j],[1,wJ,w0n,w39,w1p,w2N,wa,w0n,w3b,w2G,w0h,w0e,w7,w9,w6,w8,w0Q,w6E]⟩,⟨[r3x,r5,rd,r1c,rf,r2,r1,ra,r0i,re,ri,rb,rh,r1G,r0e,r2r,r0,rzE],[1,wJ,w0n,w39,w1p,w2N,wa,w0n,w3b,w2G,w0h,w0e,w7,w9,w6,w8,w0Q,w6E]⟩,⟨[r3x,rq,r5F,r3,rr,r0M,r8,r2,r5,ry,rh,reh,r9C,rcr,r1n,r04,r0],[1,w5o,wgw,w1p,w2i,w5p,0x2b7daf454586200,0x23dc85e2c18c200,wJ,w0e,w7,w6,w8,w9,w0z,wa,wK]⟩,⟨[r3x,rq,r5F,r3,rN,rr,r0M,r2,r5,rb,rg,rh,reh,r9C,rcr,r8,r04],[1,w5o,wgw,w1p,w0Q,w2i,w5p,w6s,wJ,wK,waP,w7,w6,w8,w9,0x113e11d6b54cda00,wa]⟩]
theorem Q6:WidePrice73.allOkay73 17 C60=true:=by decide +kernel
abbrev C61:_L:=[⟨[r3x,rd,rq,r0M,ra,r2,rf,r5,ri,r4,rh,reh,r9C,rcr,r0Z,r0w,r04,r0],[1,w0n,w5o,w5p,w0n,0x1e94bc7f3552b600,w1p,wJ,w0h,w0e,w7,w6,w8,w9,w39,-0x1e77610c3346e800,wa,wK]⟩,⟨[r3x,r2,rl9,rd,ra,r0M,r3,ri,r0I,r04,ry,rh,r1G,r1b,r35,r5,r0,r4W],[1,w6s,w39,w0n,w0n,w5p,0x21113065f93bbc00,wfR,w0n,wa,0xaed21408b758a00,w7,w9,w6,w8,wJ,wK,w6E]⟩,⟨[r3x,rb,rae,r5,r3,r2,r0M,ra,rg,rN,rr,r04,rh,r1G,r1b,r35,rd,r4W],[1,wK,w39,wJ,0x21113065f93bbc00,w6s,w5p,w0n,waP,w0Q,wfR,wa,w7,w9,w6,w8,w0n,w6E]⟩]
theorem Q09:WidePrice73.allOkay73 17 C61=true:=by decide +kernel
abbrev C62:_L:=[⟨[r2b,r4,rkF,r0i,rr,r1,ra,rd,r2,r5,r1H,r9,raI,rI,r0u,r51,rkG,r0,rhs],[5,0x489f126be4c65800,w8I,w0I,0xd993d42dad5f0800,w12,w0X,w0X,0x6bf08c0a0d32ea00,w0r,w8I,wb3,0x8871da10be0b3800,w0Y,w0J,w0K,w8I,w2k,0xf11d9dc8f767d00]⟩,⟨[r3x,ru2,rd,r1c,r2,rp,r1,ra,rf,re,r5,ri,rb,rh,r1G,r0e,rcZ,r0,r0i],[5,w0X,w8I,w8G,0x70e813887c557600,w0X,w12,w8I,0x4513b239495b6c00,0x30391f8e97e19000,w0r,0x27ff9af38e481800,w13,w0I,w0Y,w0J,w0K,w2l,0x749a9ee16b170448]⟩,⟨[r3x,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rh,r1G,r0e,rcZ,r0,r0i],[5,0x49a464a2353a100,w1s,w2m,w0p,w2n,w12,w0p,w2o,w1s,w0r,w13,w2I,w0I,w0Y,w0J,w0K,w2l,w3c]⟩,⟨[r3x,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r1G,r0e,r2r,r0,r0i],[5,w0p,w3H,w2m,w2o,w2n,w12,w0p,w1s,w1s,w0r,w13,w2I,w0I,w0Y,w0J,w0K,w2l,w3c]⟩,⟨[r3x,rd,rV,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r1G,r0e,r2r,r0,r0i],[5,w0p,w3H,w2m,w2o,w2n,w12,w0p,w1s,w1s,w0r,w13,w2I,w0I,w0Y,w0J,w0K,w2l,w3c]⟩,⟨[r3x,r5,rd,r1O,rp,rf,r2,r1,ra,r3,r0i,ry,rg,rh,rF,r0e,r2r,r0,r3j],[5,w0r,w0p,w1s,w1s,w2m,w2n,w12,w0p,w2o,w3c,w13,0x1c05e78a0f1b9000,w0I,w0Y,w0J,w0K,w2k,w3H]⟩,⟨[r3x,rN,rd,r1O,rb,rf,r2,r1,ra,r3,r0i,rg,r5,rh,rF,r0e,r2r,rp,r3j],[5,w2l,w0p,w1s,w2k,w2m,w2n,w12,w0p,w2o,w3c,0xbaafe60158242000,w0r,w0I,w0Y,w0J,w0K,w1s,w3H]⟩,⟨[r3x,r0q,r1O,rp,rf,r2,r1q,r7u,r04,rj,rg,rb,rh,r1G,r0e,r2r,r0,r6p],[2,wgx,w5p,wgy,wgz,wgA,wgB,wgC,wgD,wgE,wgF,w1p,wgG,wgH,wgI,w8J,wgJ,wgK]⟩,⟨[r3x,r1q,r0q,rf,rp,r2,r1,r1c,r0i,re,ri,rb,rh,r1G,r0e,r2r,r0,rfc],[1,0x13abf1ccb3b74400,wJ,0xe73361214156400,wJ,0x23a616fe864ac600,wa,0xcb1cd386a63d400,0xd6bd603748865a8,0x18bf089ab7c0b000,0xd54460bd633bc00,w0e,w7,w9,w6,w8,w0Q,0x330dd3d712c851e]⟩,⟨[r3x,r0q,r1O,rp,rf,r7u,rj,r1q,r04,r2,rb,rg,rh,r1G,r0e,r2r,r0,rfc],[2,wgx,w5p,wgy,wgz,wgC,wgE,wgB,wgD,wgA,w1p,wgF,wgG,wgH,wgI,w8J,wgJ,wgK]⟩,⟨[r3x,r1q,r0q,rf,rp,r2,r1,r1c,r0i,re,ri,rb,rh,r1G,r0e,r2r,r0,r5i],[1,0x13abf1ccb3b74400,wJ,0xe73361214156400,wJ,0x23a616fe864ac600,wa,0xcb1cd386a63d400,0xd6bd603748865a8,0x18bf089ab7c0b000,0xd54460bd633bc00,w0e,w7,w9,w6,w8,w0Q,0x330dd3d712c851e]⟩,⟨[r3x,r5i,r0q,rf,rg,r1q,r7u,rj,rp,r04,r1O,r2,rb,rh,r1G,r0e,r2r,r0],[2,wgK,wgx,wgz,wgF,wgB,wgC,wgE,wgy,wgD,w5p,wgA,w1p,wgG,wgH,wgI,w8J,wgJ]⟩,⟨[r3x,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rh,rht,rei,r2F,rbN,r0,r0i],[1,w0n,w5o,w2G,w2N,wgL,wa,w0n,w1p,wJ,w0h,w0e,w7,0x87af4e8cd255ef6,w6,w8,w9,w0Q,w3b]⟩,⟨[r3x,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rh,rhu,r0i,r35,rhv,r0,rd0],[1,w0n,w5o,w2G,w2N,wgL,wa,w0n,w1p,wJ,w0h,w0e,w7,0x9594b17a2107db4,w3b,w8,w6,w0Q,w9]⟩,⟨[r3x,rd,rq,re,r2,rcs,r1,ra,rf,r5,ri,rb,rh,r0i,rT,rhv,r35,rbN,r0],[1,w0n,w5o,w2G,w2N,0x834066cc6babcaa,wa,w0n,w1p,wJ,w0h,w0e,w7,w3b,wgL,w6,w8,w9,w0Q]⟩,⟨[r3x,r5W,rp,r7,rb,rf,rd,r1,ra,rX,r0i,rm,r5,rh,rF,r0e,r2r,r0,r3j],[3,0x2f932a830bdd6700,w0h,0x43bf012956132800,w2H,0x297237bbf8d07400,0x2aa30462db4b1a00,w0d,0x2aa30462db4b1a00,0x1cef5a747a774700,0x346ec8ad0777aef8,-0x2c2b0afa941abb00,w21,w02,w03,w04,w05,w7o,0xf8dbf6da0ff6da6]⟩,⟨[r3x,rf,rm,rp,rd,r3,r2,r1,ra,r5,r0i,rb,rg,rh,r1G,r0e,r6m,r0,r7j],[5,w2m,w7x,w1s,w0p,w2o,w2n,w12,w0p,w0r,w3c,w13,w2I,w0I,w0Y,w0J,w0K,w2l,w3H]⟩,⟨[r3x,ra,rm,rd,r3,r2,r1,rf,r5,rp,rb,rg,rh,rF,rei,r0R,r0i,r0,raJ],[5,w0p,w7x,w0p,w2o,w2n,w12,w2m,w0r,w1s,w13,w2I,w0I,w0Y,w0J,w0K,w3c,w2l,w3H]⟩,⟨[r3x,r1E,ra,rp,rg6,rm,r1,rj,r5,r0i,rhw,ry,rg,rh,r1G,r1b,r35,r0,r4W],[1,0x73491c90cc16780,0xe6923921982cf00,0x1856b667dad41a00,0x15fbdab96749af00,-0x1f8b4830e7958180,wa,0x13a0ff0af3bf4400,wJ,0x331ecbf46eebc0a8,0x28a64e12a8c62780,w0e,0x2bf7b572ce935e00,w7,w9,w6,w8,wK,0x72d53fc46a66a62]⟩,⟨[r3x,rm,rae,r5,r3,r2,r0M,rU,r04,rr,ry,rh,r1G,r1b,r35,r3G,r0,r4W],[1,w0X,w0p,wJ,w2i,w4a,0x23609f20b5d4bb6d,wgM,wa,w2i,w0e,w7,w9,w6,w8,w0X,wK,-0x1ebeb96998cb51e]⟩,⟨[r3x,ry,rm,r3,rd,r2,r1,ra,r0i,r5,rU,r9s,rh,r1G,r1b,r35,rr,r0,r4W],[5,w13,w7x,0x4513b239495b6c00,w0p,0x1a12a2ccce5f6200,w12,w0p,w3c,w0r,0x913e24d7c98cb000,w1s,w0I,w0Y,w0J,w0K,0x6c6bf286aeefa800,w2k,w3H]⟩,⟨[r3x,r0q,rj,rm,rd,re,r1,ra,r8S,r0i,rU,ry,rh,r1G,r1b,r35,r7,r0,r4W],[1,wJ,0x6b68351c07cf2c00,-0x3c4b3cc3a2226000,0x2ef6f6b7cbeea400,0x9e3d36f230ed600,wa,0x2ef6f6b7cbeea400,wgv,0x6c9eb519e4057da8,wgM,w0e,w7,w9,w6,w8,0x53a8fb2b36fd6600,wK,0x144a9e1e74cacce2]⟩,⟨[r3x,r04,rm,rae,r5,rf,r0M,r28,r2,ry,rh,r1G,r1b,r35,rU,r0,r4W],[1,wa,w0X,w0p,wJ,w2i,0x23609f20b5d4bb6d,w0X,wgN,w0e,w7,w9,w6,w8,wgM,wK,-0x1ebeb96998cb51e]⟩,⟨[r3x,rla,rm,riV,r3w,ri,r1,r5,rd,r0i,r7,ry,rh,r1G,r1b,r35,ra,r0,r4W],[3,0x297237bbf8d07400,-0x324bfdc1a727ae00,0xf5f94ef2a711200,0x324bfdc1a727ae00,0x5725494e45bad000,w0d,w21,w4a,0x40b0ae3b2d9194f8,0x2af36d3ae8442000,w2H,w02,w03,w04,w05,w4a,w0f,0x8a560ce4cdcafa6]⟩,⟨[r3x,r1E,ra,rp,rN,rg6,rm,r1,rj,r5,r0i,rb,rg,rh,r1G,r1b,r35,rhw,r4W],[1,0x73491c90cc16780,0xe6923921982cf00,0x1856b667dad41a00,w0Q,0x15fbdab96749af00,-0x1f8b4830e7958180,wa,0x13a0ff0af3bf4400,wJ,0x331ecbf46eebc0a8,wK,0x4bb34ebddd2eae00,w7,w9,w6,w8,0x28a64e12a8c62780,0x72d53fc46a66a62]⟩,⟨[r3x,r1C,r04,rm,rf,rb,r0M,rE,r6c,rH,rp,rh,rF,r0e,r6m,ri,r2,r4r],[189,wgO,wgP,wgQ,wgR,wgS,wgT,wgU,wgV,wgW,wgX,wgY,wgZ,wh0,wh1,wh2,wh3,-0x61aacf71151d08726]⟩,⟨[r3x,rm,rct,riW,re,rg7,r0M,r04,rhx,r4O,r4,r9,rh,rF,r0e,r6m,r0,r4r],[3,wgN,0xcd68c11c7a8f2000,0x7fcbb1b58fd58000,0x4d7fb3f3e8add200,0x14d17175f0858d200,0xc5c2b76cbf6a8647,w0d,w21,wgN,w1q,w1r,w02,w03,w04,w05,w0f,-0x25b6af31309b7f5a]⟩,⟨[r3x,r13,rct,r2,rp,rj,r0i,r1,rbO,rm,r4,rg,rh,rF,r0e,r6m,r0,r4r],[1,w0t,0x616f02d4382f0c00,wh4,w2i,0x539e45958fe99000,0x58017e6885551da8,wa,0x4abc59d30500b400,-0x31fca16af2ca3000,w0e,0x903f481e0fe9b400,w7,w9,w6,w8,wK,0xd96cebd0ca3efe2]⟩,⟨[r3x,r13,rm,rr,r3,r2,r0M,r1Q,r04,r4,r9,rh,rF,r0e,r6m,raK,r0,r4r],[1,w0t,0xdf60a4496a30600,w2i,0x16b3b5828bc9e000,wh4,0x273023e29729ff6d,0xac9ae237b937e00,wa,w0z,w0H,w7,w9,w6,w8,0x13aca6675f17e200,wK,w1j]⟩,⟨[r3x,r13,rf,r0w,rm,r0M,r2,r04,raK,ri,r4,rh,rF,r0e,r6m,r28,r0,r4r],[1,w0t,0x41da6e107a17d800,-0x1bed210a85e19400,0x18bfb86812368400,0x3cc380298e50fb6d,0x5158cbdcd50f6e00,wa,0x3409b0d1d1d25c00,w0h,w0e,w7,w9,w6,w8,w6u,wK,w1j]⟩,⟨[r3x,r29,rm,r8S,rj,r04,r1,rbO,rr,r4,r9,rh,rF,r0e,r6m,r2,r0,r4r],[1,w0t,-0x5b69c22c874dc00,w5h,0x3f533491ec34c00,0x8a8c27cf558a58,0x2928ec2705c493,0x27594ccebe2fc400,0x3e0bf5cff15e1c00,w0z,w0H,w7,w9,w6,w8,0x21444e5422005e00,wK,0x4be0b7bfaefb3e2]⟩,⟨[r3x,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rh,rF,r0e,r6m,rf,r0,r4r],[3,w21,w5q,w5r,w5s,w5t,w5u,w29,w0d,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5e]⟩]
theorem Qm:WidePrice73.allOkay73 18 C62=true:=by decide +kernel
abbrev C63:_L:=[⟨[r3x,r0K,r3,r04,r0L,rm,r0M,r2,rE,r4,r9,rh,rF,r0e,r6m,rf,r0,r4r],[3,w21,w5r,w0d,w29,w5s,w5u,w5q,w5t,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5e]⟩,⟨[r3x,r1C,r04,rf,rm,r0M,rb,r6c,rH,rE,rp,rh,r1G,r0e,r2r,ri,r2,r5i],[189,wgO,wgP,wgR,wgQ,wgT,wgS,wgV,wgW,wgU,wgX,wgY,wgZ,wh0,wh1,wh2,wh3,0x61aacf71151d08726]⟩,⟨[r3x,r13,rm,r2,r1Q,r3,r0M,r04,rf,r4,r9,rh,r1G,r0e,r2r,rH,r0,r5i],[1,w0t,wh5,0x31285ffd681b200,wh6,0x8e404c53c1fec00,wh7,wa,0xb1ec78659a0800,w0z,w0H,w7,w9,w6,w8,0xd1dc444ea0fec00,wK,w5n]⟩,⟨[r3x,r29,r04,rX,rE,r0M,r2,r40,rr,r4,r9,rh,r1G,r0e,r2r,rm,r0,r5i],[3,w7t,w0d,wh8,wh9,wha,whb,whc,whd,w1q,w1r,w02,w03,w04,w05,whe,w0f,whf]⟩,⟨[r3x,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rh,r1G,r0e,r2r,rf,r0,r5i],[3,w21,w5q,w5r,w5s,w5t,w5u,w29,w0d,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5m]⟩,⟨[r3x,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rh,r1G,r0e,r2r,rf,r0,r5i],[3,w21,w5q,w0d,w29,w5r,w5u,w5s,w5t,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5m]⟩,⟨[r3x,r1C,r04,rf,rm,r0M,rb,r6c,rH,rp,rE,rh,r1G,r0e,r2r,ri,r2,r7a],[189,wgO,wgP,wgR,wgQ,wgT,wgS,wgV,wgW,wgX,wgU,wgY,wgZ,wh0,wh1,wh2,wh3,0x61aacf71151d08726]⟩,⟨[r3x,r13,rm,rf,r1Q,r3,r0M,r04,r2,rH,r4,r9,rh,r1G,r0e,r2r,r0,r7a],[1,w0t,wh5,0xb1ec78659a0800,wh6,0x8e404c53c1fec00,wh7,wa,0x31285ffd681b200,0xd1dc444ea0fec00,w0z,w0H,w7,w9,w6,w8,wK,w5n]⟩,⟨[r3x,r29,r2,r04,rX,r0M,rE,r40,rr,r4,r9,rh,r1G,r0e,r2r,rm,r0,r7a],[3,w7t,whb,w0d,wh8,wha,wh9,whc,whd,w1q,w1r,w02,w03,w04,w05,whe,w0f,whf]⟩,⟨[r3x,r0K,rE,r3,rm,r0L,r0M,r2,r04,r4,r9,rh,r1G,r0e,r2r,rf,r0,r7a],[3,w21,w5t,w5r,w5s,w29,w5u,w5q,w0d,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5m]⟩,⟨[r3x,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rh,r1G,r0e,r2r,rf,r0,r7a],[3,w21,w5q,w0d,w29,w5r,w5u,w5s,w5t,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5m]⟩,⟨[r3x,rp,rm,r3,r0f,r2,riX,ra,rf,rd,r5,rb,rg,rh,r1G,r0e,r0R,r0,r5b],[5,w1s,w7x,w2o,-0x3828963cfc88a97,w2n,w3H,w0p,w2m,w0p,w0r,w13,w2I,w0I,w0Y,w0J,w0K,w2l,-0x3b2e662cd451bedf]⟩,⟨[r3x,rd,r2,rp,r0f,rm,r3,ra,r5,r5b,rf,rb,rg,rh,rF,r0e,r0R,r0,riY],[5,w0p,w2n,w1s,-0x3828963cfc88a97,w7x,w2o,w0p,w0r,-0x3b2e662cd451bedf,w2m,w13,w2I,w0I,w0Y,w0J,w0K,w2l,w3H]⟩,⟨[r3x,r1C,r0f,rH,rE,rp,rf,r5b,rm,rb,r2,rh,r1G,r0e,r0R,ri,r0q,r6H],[81,0x28506f1be6411d00,-0x38dc4b50f2e3f85b,0x17c740a03e0883000,0x419ce97829e629a00,0xd60d70e0684ae600,0x94d846faa922bb200,0xbc15f173858e9257d,0xc4c084cfc28a9c400,0x5052dc05fcf922800,0x34a4b743560e09d00,0x35ff2ce0ff0ca36e,0x5ccaba0f6622142a,0x1671753e07bd5a0c,0x587ba51b4b609a82,0xbc9630b5e54be000,0xb17cbc936874b00,0x244f97950011f067e]⟩,⟨[r3x,r6H,rp,r4O,r0f,rX,ree,ri6,r5b,r7,rm,r4,rH,rh,r1G,r0e,r0R,r0],[15,0x1cd2cdd2ff3e9cc2,w8G,0x63e987a1a1a56600,-0xa879c2b6f599fc5,0xaf518229c3952200,w4i,0x1970e25ef1f5d1000,-0x8627f4100fe6bc9d,0x134a98e7a3a3aba00,-0x97926d26a2210000,w7q,0xe87f1bdbba097600,w4c,w4d,w4e,w4f,w4g]⟩,⟨[r3x,r13,rm,rr,r0f,r2,r3,r1Q,r5b,r4,r9,rh,r1G,r0e,r0R,rds,r0,r6H],[1,w0t,0xdf60a4496a30600,w2i,-0xb3b513f65b4eeb,wh4,0x16b3b5828bc9e000,0xac9ae237b937e00,0x273023e29729ff6d,w0z,w0H,w7,w9,w6,w8,0x13aca6675f17e200,wK,w5n]⟩,⟨[r3x,r13,rm,rH,r0f,r2,r0w,rf,r5b,ri,r4,rh,r1G,r0e,r0R,r28,r0,r6H],[1,w0t,wh5,0x11589045f09b7400,-0xb3b513f65b4eeb,0xbf68ac512a19e00,-0x2d45b150767d0800,w1p,wh7,w0h,w0e,w7,w9,w6,w8,wh6,wK,w5n]⟩,⟨[r3x,r29,r0f,r5b,rX,rE,r2,r40,rr,r4,r9,rh,r1G,r0e,r0R,rm,r0,r6H],[3,w7t,whg,wha,wh8,wh9,whb,whc,whd,w1q,w1r,w02,w03,w04,w05,whe,w0f,whf]⟩,⟨[r3x,r0K,r2,r5b,rm,rE,r0L,r3,r0f,r4,r9,rh,r1G,r0e,r0R,rf,r0,r6H],[3,w21,w5q,w5u,w5s,w5t,w29,w5r,whg,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5m]⟩,⟨[r3x,r0K,r0f,r2,r0L,rm,r3,r5b,rE,r4,r9,rh,r1G,r0e,r0R,rf,r0,r6H],[3,w21,whg,w5q,w29,w5s,w5r,w5u,w5t,w1q,w1r,w02,w03,w04,w05,w5v,w0f,w5m]⟩,⟨[r3x,rp,r1Y,r3,riZ,r2,rm,ra,rf,rd,r5,rb,rg,rh,r1G,r0e,r0R,r0,r82],[5,w1s,84305196955654365,w2o,w3H,w2n,w7x,w0p,w2m,w0p,w0r,w13,w2I,w0I,w0Y,w0J,w0K,w2l,-0x3a02e30b8f0ee602]⟩,⟨[r3x,r5,r1Y,r2,rp,r3,rm,rH,ra,rf,rX,rb,rd,rh,rF,rei,r0R,r0,r82],[3,w21,wa,0x315c38bc797b0af0,w0h,0x17d53769e66c5e20,-0x128cc5574010b8f0,0x14210c6b661528d4,wbh,0x119d0052126415e0,0x35114d1266d44f0,w2H,wbh,w02,w03,w04,w05,w7o,-0x299a78e4c1a48ae]⟩,⟨[r3x,rj0,r82,r2,rE,rf,rm,r0q,r04,rH,rp,rb,rh,r1G,r0e,r0R,ri,r0],[9,0x1cb7c728fa90ae0e,0x8f41659e70f82ed5,0x3842a6088ae62600,0x3149fb8a90e4c000,0xb356e22d45a54400,0x778264d1fdc3d000,0x5b63f6eca4f2800,0x6515db3a935c643,0x39891b6053ad9400,0x2211cd3c7f399800,0x3e2b5399f538ae00,0x5ffe88ac701677e,0xa4f6a01b603c95a,0x27e625c39bfb4ac,0x9d4d974cf7c82f2,0x22e3cd0169124c00,0x50a0de37cc823a00]⟩,⟨[r3x,rp,rm,r3,rH,rd1,rf,ra,r2,rd,r5,rb,rg,rh,r1G,r0e,r0R,r0,rd2],[3,0x128cc5574010b8f0,-0x128cc5574010b8f0,0x1b264c3b0cd9a310,0x14210c6b661528d4,w0d,0xe4beb80ebf6d0f0,wbh,0x2e0b23eb530dc600,wbh,w21,w2H,0x9f33e737347ced0,w02,w03,w04,w05,w7o,86198852769786584]⟩]
theorem Qp:WidePrice73.allOkay73 18 C63=true:=by decide +kernel
abbrev C64:_L:=[⟨[r3x,rq,r3,rd,r2,r10,r1,ra,rf,rp,r5,rb,rg,rh,rhy,rei,r2F,rej,r0,r0i],[5,w8K,w2o,w0p,w2n,wbi,w12,w0p,w2m,w1s,w0r,w13,w2I,w0I,0x8b5ff07340beace,w0J,w0K,w0Y,w2l,w3c]⟩,⟨[r3x,rq,r3,rd,r2,r10,r1,ra,rf,rp,r5,rb,rg,rh,rhz,r0i,r35,rj1,r0,rd0],[5,w8K,w2o,w0p,w2n,wbi,w12,w0p,w2m,w1s,w0r,w13,w2I,w0I,0xd0dadf15ca38484,w3c,w0K,w0J,w2l,w0Y]⟩,⟨[r3x,rq,r3,rd,r2,rcs,r1,ra,rf,r0g,r5,rb,rg,rh,r0i,raG,rhv,r35,rbN,r0],[5,w8K,w2o,w0p,w2n,0x753569b13f6bf52,w12,w0p,w2m,w1s,w0r,w13,w2I,w0I,w3c,wbi,w0J,w0K,w0Y,w2l]⟩,⟨[r3x,rq,rx,rd,r2,r10,r1,ra,rf,rp,r5,rb,rg,rh,r0Z,r04,r9C,rj1,rej,r0],[3,0xc6f1def275b6548,0x1ca0abbfb7e5b3f8,wbj,0x674c7b6ac2d92df0,0x4449974a5412a02,0x589d98ec5d75c9,wbj,0x4612e37bb0b627f8,0x111265d29504a808,w21,w2H,0x5841fe572239c18,w02,0xacaeac97f54950,0x1c281a2f6b476f8,w05,w04,w03,w7o]⟩,⟨[r3x,rd,rq,re,r2,rT,rf,ra,r04,r5,ri,rb,rh,rlb,rd3,rhv,rbN,r1I,r0,r4d],[1,w0n,w5o,w2G,w2N,0x770eccf0898583c,w1p,w0n,wa,wJ,w0h,w0e,w7,w8,0x604b9a826d7f4e6,w6,w9,w8J,w0Q,0x329f0549ca8b8fb]⟩,⟨[r3x,r97,r3,rbN,r2,raG,r0g,ra,rf,r04,r5,rb,rg,rh,rd,rhv,rfd,rq,r0,r4d],[5,0x399293c0b772782,w2o,0x2212e1a3d359db0,w2n,wbi,w1s,w0p,w2m,w12,w0r,w13,w2I,w0I,w0p,w0J,w0K,w8K,w2l,0x49930b1d022e5ce7]⟩,⟨[r3x,rd,r97,r2,rhv,rf,ra,r04,r5,ri,rb,rh,r7R,rq,r0Z,rlb,r1n,r1I,r0,r4d],[1,w0n,w9,0x14c79777889e343c,w6,w1p,w0n,wa,wJ,0x45e99893fc58f88,w0e,w7,w6,w5o,0x9734e1fa441be3c,w8,0x56e8b7e6ceef23c,w8J,w0Q,0x329f0549ca8b8fb]⟩]
theorem QU:WidePrice73.allOkay73 19 C64=true:=by decide +kernel
abbrev C65:_L:=[⟨[r3x,rq,r3,rd,r2,r10,rp,ra,rf,r04,r5,rb,rg,rh,rg8,rei,rF,rej,r6b,r0,r4d],[5,w8K,w2o,w0p,w2n,0x383d6865d4ac92c,w1s,w0p,w2m,w12,w0r,w13,w2I,w0I,w0K,w0J,0x23680cfeb61fc06,0x383d6865d4ac92c,0xaec7fd71f6de6d4,w2l,0x3b2e662cd451bedf]⟩,⟨[r3x,r04,rq,rT,r3,r1D,rd,ra,rg,rf,r2,rb,rh,rfd,r5,r0Z,rno,r0g,rbP,r0,r4d],[3,w0d,0xc6f1def275b6548,0x68de64ddfa8574c,0x2691288394456c8,0x4449974a5412a02,wbj,wbj,0x5841fe572239c18,0x27092533bf8c1d38,0x3b26f087125e7498,w2H,w02,w05,w21,0x10318dd0908a4eb0,w04,0x111265d29504a808,w03,w7o,0x1a9036d06afed2f9]⟩,⟨[r3x,r04,rq,rT,r3,r1D,rd,ra,rg,rf,r2,rb,rh,rhv,r5,rbP,rg8,r0g,rbN,r0,r4d],[1,wa,0x73aab15ebb2b6d8,74081083262185436,0xcdb0d81316c798,0x2944f913537fb3e,0x7752cb828f2c5a8,0x7752cb828f2c5a8,0xfb80a4864fc52e8,0xd030c66952eb468,0x11676cadb485a1b8,w0e,w7,w6,wJ,0x6502cc9555337a,w8,0xa513e44d4dfecf8,0xc041de46008d90,w0Q,0xd7b2e997188a5f3]⟩]
theorem Q0a:WidePrice73.allOkay73 20 C65=true:=by decide +kernel
abbrev C66:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem QJ:WidePrice73.allOkay73 1 C66=true:=by decide +kernel
abbrev C67:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[ru3,r4w,rzF],[1,1,1]⟩,⟨[r24,r4w,rbm],[1,1,1]⟩,⟨[rzG,r4w,rzH],[1,1,1]⟩,⟨[ru4,ru5,r4w],[1,1,1]⟩,⟨[r75,ru6,ru7],[1,1,1]⟩]
theorem QZ:WidePrice73.allOkay73 2 C67=true:=by decide +kernel
abbrev C68:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rg4,rho],[-1,1]⟩,⟨[rat,rho],[1,1]⟩,⟨[r0s,r7h],[1,-1]⟩,⟨[r0s,r9R],[1,1]⟩,⟨[r99,r0s],[-1,1]⟩,⟨[r99,r7h],[1,-1]⟩,⟨[r99,r9R],[1,1]⟩,⟨[r0s,rbL],[1,1]⟩,⟨[r8B,rbL],[1,1]⟩,⟨[r0s,r9a],[1,1]⟩,⟨[r8B,r9a],[1,1]⟩,⟨[r7h,r9a],[1,1]⟩,⟨[r0s,r9b],[1,1]⟩,⟨[r8B,r9b],[1,1]⟩,⟨[r7h,r9b],[1,1]⟩,⟨[rpU,riQ],[1,-1]⟩,⟨[riQ,rpV],[1,1]⟩,⟨[r6h,r4w,rl2,rr],[2,3,1,1]⟩]
theorem Qo:WidePrice73.allOkay73 3 C68=true:=by decide +kernel
abbrev C69:_L:=[⟨[ru3,rn2,rn3,rcf,r9B,r4w],[2,1,1,1,2,2]⟩,⟨[rl3,rn4,r95,rg3,rzI,rzJ],[6,2,-6,12,10,1]⟩,⟨[rc0,r0w,r9S,rnp,rnq,rzK],[2,-1,2,-1,5,1]⟩,⟨[r92,rnr,ru8,r9B,rns,ru9],[-6,-6,10,12,2,1]⟩]
theorem Q07:WidePrice73.allOkay73 5 C69=true:=by decide +kernel
abbrev C70:_L:=[⟨[r6j,rpW,rg,rb5,rpX],[4,4,4,4,1]⟩,⟨[r6j,r1r,rpY,rc9,rpZ],[4,4,4,4,1]⟩,⟨[rhA,r8f,r47,r4w,rua,r9S,rub],[10,-6,-6,10,2,12,1]⟩,⟨[r5m,r7L,r7,ruc,rud,ra,rue],[12,4,4,12,4,28,-1]⟩,⟨[r2,r27,r7,rjZ,ruf,r0d,rug],[3,3,3,1,4,5,6]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rnc,rg,rnd,rco,r47,r5q],[1,1,1,2,-3,1]⟩]
theorem QV:WidePrice73.allOkay73 6 C70=true:=by decide +kernel
abbrev C71:_L:=[⟨[r1o,ra,rgQ,rfz,rgR,r47,rgS,rnt],[22,2,17,62,1,-62,2,-4]⟩,⟨[r2,r2m,riK,r7,rzL,rn5,r27,rzM],[14,2,2,2,2,6,4,1]⟩]
theorem Q0f:WidePrice73.allOkay73 7 C71=true:=by decide +kernel
abbrev C72:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rhp],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rhq,r9B],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rhr,r3,r6o,r6w,r6x,rbM],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2m,r2,r27,r7,rg,rg5,rzN,r8Q,ruh],[2,14,6,2,6,12,10,-6,1]⟩,⟨[r2m,r7,r27,rap,r8Q,rg5,r2,riF,ruh],[2,2,6,1,-1,2,14,5,1]⟩,⟨[r2,ra,rl5,r1r,rui,ruj,rfe,ruk,rul],[2,14,6,6,-6,2,12,10,1]⟩,⟨[r2m,r9g,r3,r5y,r7,r2,rum,rfe,ruo],[2,-6,6,6,2,8,10,12,1]⟩,⟨[rnu,r5t,rup,ruq,r3,rU,r9B,r8,rur],[10,-6,2,6,2,6,12,8,1]⟩,⟨[r5m,rck,reg,rus,r3,ra,rut,r9S,ruu],[6,-6,2,6,2,14,10,12,1]⟩,⟨[r1o,ruv,ruw,r9v,rux,riT,ruy,ruz],[4,12,24,28,4,36,36,-9]⟩]
theorem QF:WidePrice73.allOkay73 8 C72=true:=by decide +kernel
abbrev C73:_L:=[⟨[rlc,r8f,r4w,rg,r8,rd4,r2O,r9S,ra7,rek],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[rhA,rld,rnv,rhj,ruA,r8,r7,rbM,rnw,r4w],[10,2,-6,6,1,2,14,12,6,10]⟩,⟨[r2,r4w,ruB,ruC,r7,ruD,rnx,ruE,ruF],[2,6,2,1,5,3,6,-3,1]⟩]
theorem Q0d:WidePrice73.allOkay73 9 C73=true:=by decide +kernel
abbrev C74:_L:=[⟨[r39,r0F,rx,r6,rc,r1,r2,r5,rP,r7,ro,rh,rF,r1b,r2P,r0],[1,w8L,w0w,wu,w0w,wS,w6F,w0i,w0R,w7y,wL,wM,wN,wF,wO,wE]⟩,⟨[r39,r0F,rx,r6,rc,r1,r2,r5,rP,r7,rh,rF,r1b,r35,r0,r0i],[1,w8L,w0w,wu,w0w,wS,w6F,w0i,w0R,w7y,wM,wN,wF,wO,wE,wL]⟩,⟨[r39,r0F,rx,r6,rc,r1,r2,r5,rP,r7,rh,rF,r1F,r2P,r0,r0i],[1,w8L,w0w,wu,w0w,wS,w6F,w0i,w0R,w7y,wM,wN,wF,wO,wE,wL]⟩,⟨[r39,r0F,rx,r6,rc,r1,r2,r5,rP,r7,rh,rF,r1F,r35,r0,r0i],[1,w8L,w0w,wu,w0w,wS,w6F,w0i,w0R,w7y,wM,wN,wF,wO,wE,wL]⟩,⟨[r39,r0i,ru,rk,rc,r1,ri,re,r0d,rb,r1e,rI,r0u,r1F,r0R,r0,rV],[3,wT,w2p,w2p,w7z,w01,w7A,whh,whi,whj,w0i,wU,wV,wW,wX,whk,wno]⟩,⟨[r39,r0i,ru,rk,rc,r1,ri,re,r0d,rb,r1e,rI,r0u,r1F,r35,r0,rV],[3,wT,w2p,w2p,w7z,w01,w7A,whh,whi,whj,w0i,wU,wV,wW,wX,whk,wno]⟩,⟨[r39,r1e,ru,rc,r1,ri,re,r0d,rb,ro,rI,r0u,r1P,rk,r0R,r0,r6p],[3,w0i,w2p,w7z,w01,w7A,whh,whi,whj,wT,wU,wV,wW,w2p,wX,whk,0x292b3d18cc4ac42bfaa7c]⟩,⟨[r39,rk,r0n,r1,r2,r0b,r5,ri,r9,ro,rI,r1G,r0e,r0J,r0R,r0,r7i],[3,w22,w5w,w01,w6G,w1M,w0o,w7B,w0S,wT,wU,wV,wW,w7C,wX,w00,w8M]⟩,⟨[r39,r0i,rk,r0n,r1,r2,r0b,r5,ri,r9,rI,r1G,r0e,r0J,r35,r0,r7i],[3,wT,w22,w5w,w01,w6G,w1M,w0o,w7B,w0S,wU,wV,wW,w7C,wX,w00,w8M]⟩,⟨[r39,r0i,rk,r0n,r1,r2,r0b,r5,ri,r9,rI,r1G,r1F,r0J,r0R,r0,r7i],[3,wT,w22,w5w,w01,w6G,w1M,w0o,w7B,w0S,wU,wV,wW,w7C,wX,w00,w8M]⟩,⟨[r39,r0i,rk,r0n,r1,r2,r0b,r5,ri,r9,rI,r0u,r1F,r0J,r35,r0,r7i],[3,wT,w22,w5w,w01,w6G,w1M,w0o,w7B,w0S,wU,wV,wW,w7C,wX,w00,w8M]⟩,⟨[r39,rj,r0i,r9,r1,r2,r2z,r5,r4,rr,r0n,rI,r0u,r51,rbd,r0,rnm],[1,w1M,wL,w0w,wS,w7y,wu,w0i,w1t,w3I,w2a,wM,wN,wF,wO,wE,wbk]⟩,⟨[r39,r4,rny,r0i,rr,r1,r2z,r2,r5,r9,raI,rI,r0u,r51,rbd,r0],[1,w1t,wu,wL,w3I,wS,wu,w6F,w0i,w0w,w1M,wM,wN,wF,wO,wE]⟩,⟨[r39,rr,r0i,rny,r1,r4,r2,r5,r0b,r9,raI,rI,r0u,r51,rbd,r0],[1,w3I,wL,wu,wS,0x4024ec83bfcf49b89300,w6F,w0i,wu,0x51370c0e1f39f8569b00,w1M,wM,wN,wF,wO,wE]⟩,⟨[r39,r6a,rd,rk,r0i,r7,r1,ra,r5,r4,r9,rnz,rI,r0u,r51,rbd,r0,rhs],[3,0x1a7eb6c221ef9ff25b8200,wnp,w22,wT,0x263402cd002d60ef22a600,w01,wnp,w0o,w2b,w1N,0x14a410bcb2d0bf73f7f000,wU,wV,wW,wX,w00,0x2d3b7d36800503944bd00]⟩,⟨[r39,rr,rk,r0i,r2,r1,r7X,r5,r4,r9,raI,rI,r0u,r51,rbd,r0],[1,0x574394830e26066af6200,wu,wL,0x832797def116c0ac6a000,wS,wu,w0i,w1t,w0w,w2a,wM,wN,wF,wO,wE]⟩,⟨[r39,rN,r2z,r0i,rr,r1,r2,r5,rg,rb,raI,rI,r0u,r51,rj,rbd],[1,0x36a3f54712b0d9a8a4e00,wu,wL,w3I,wS,w6F,w0i,0x3b818d93166465ac84800,wE,w2a,wM,wN,wF,wu,wO]⟩,⟨[r39,r2O,rk,r0i,r2,r1,ra,rd,r5,ri,r9,rI,r0u,r51,r0w,rbd,r0,r8s],[1,w5x,w1M,wL,0x2ed5302b78f703f31c900,wS,wnq,wnq,w0i,w1O,w0R,wM,wN,wF,w8N,wO,wE,wbk]⟩,⟨[r39,ri,rk,r0i,r2,r1,r0J,ri7,r5,r0w,r9,rI,r0u,r51,rbd,r0,r8s],[1,w1O,w1M,wL,0x8d4e7960b4fdffb73d600,wS,wu,w2a,w0i,-0x8b2c356f6910a9e37c600,w0R,wM,wN,wF,wO,wE,wbk]⟩,⟨[r39,rk,r0n,r1,r2,r0b,r5,ri,r9,ro,rI,r0u,r51,r0J,rbd,r0,rnn],[3,w22,w5w,w01,w6G,w1M,w0o,w7B,w0S,wT,wU,wV,wW,w7C,wX,w00,0x2554c5bc4b3dfa3b93f00]⟩,⟨[r39,rk,r0n,r1,r2,r0b,r5,ri,r9,ro,rI,r0u,r3D,r0J,r8s,r0,raf],[3,w22,w5w,w01,w6G,w1M,w0o,w7B,w0S,wT,wU,wV,wW,w7C,w8M,w00,wX]⟩]
theorem Qs:WidePrice73.allOkay73 17 C74=true:=by decide +kernel
abbrev C75:_L:=[⟨[r39,r1C,ru,rk,r8Z,r8,r1,r6,re,rb,rc,ro,rI,r0u,r0E,r0R,r0I,rV],[1,w0i,whl,wE,w0s,w7D,wS,whm,whn,wE,w7D,wL,wM,wN,wF,wO,wbl,who]⟩,⟨[r39,r1e,r22,rk,rc,re,r1,rau,r4,r9,ro,rI,r0u,r0E,r2,r0R,r0,rV],[3,w0i,w2p,w2p,w7z,whp,w01,w2p,whq,whr,wT,wU,wV,wW,w7A,wX,w00,whs]⟩,⟨[r39,rca,rc,r7,r6,r1,ru,r6Q,rP,rg,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[1,w0Z,0x322110be39d621ce2f100,0x13c3bbbd4ce1543943a00,0x21e94c2e48910290a7a00,wS,0x377a38676d9132c1dd200,0x742e0a0d8833be2f9300,w0R,0x327bc48164aef5f798e00,wL,wM,wN,wF,w2O,wO,wE,w1y]⟩,⟨[r39,rcM,r6,re,r1,ru,r8,r3,r4,r9,ro,rI,r0u,r0E,r22,r0R,r0,rV],[1,w0Z,0x3d8a22e52bc7067f5b400,w2O,wS,0x2a5f22f23b61a6991be00,w7E,0x19b71dbf3e6dd8ff68800,w1t,w0w,wL,wM,wN,wF,w0s,wO,wE,w1y]⟩,⟨[r39,rmA,rP,r7,r1,rc,r22,re,r6,rg,ro,rI,r0u,r0E,r3,r0R,r0,rV],[1,w0Z,w0R,wht,wS,w2a,w8O,whu,wbm,w2a,wL,wM,wN,wF,w0s,wO,wE,w1y]⟩,⟨[r39,ri8,re,r7,rc,r4,r1,r6,r3,r6Q,r9,ro,rI,r0u,r0E,r0R,r0,rV],[1,w0Z,w2O,0x426e622e0bf11b3e78a00,w6H,0xb8c1040b8403562dff00,wS,w7F,0x303757c6950df6dee3f00,w8P,0xc9d32395e36e04cc0700,wL,wM,wN,wF,wO,wE,w1y]⟩,⟨[r39,rav,re,rP,r8,r1,r3,r6,rc,r7,ro,rI,r0u,r0E,r22,r0R,r0,rV],[3,w7G,w5y,w0S,wnr,w01,0x60c5e5825f0b0784e6200,wns,w1N,0xd2b089843d09f50967400,wT,wU,wV,wW,wbn,wX,w00,w5z]⟩,⟨[r39,raw,re,r22,r6,r7,r1,r3,rP,r8,ro,rI,r0u,r0E,rc,r0R,r0,rV],[3,wbo,w5y,w0s,wnt,0xfd8c65c2fa6bb4086ac00,w01,0x7633d3a1bdbbe70467e00,w0S,wnr,wT,wU,wV,wW,w1N,wX,w00,w5z]⟩,⟨[r39,r64,r8,r3,r6,r1,rc,rax,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[5,whv,0xa283ce67b6459259dc200,0xedf540489881b0a197e40,0x17654d0a4198ab3bedbe00,w1f,w5A,whw,w1d,0x12442dec920f7508e5f300,w0A,w0L,w0B,w0C,whx,w0D,w0E,w4j]⟩,⟨[r39,r64,ray,r3,r8,r1,rc,r6,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[5,whv,whw,0x196f75debbd51a7597740,wnu,w1f,w5A,wbp,w1d,wbq,w0A,w0L,w0B,w0C,whx,w0D,w0E,w4j]⟩,⟨[r39,r64,raz,r3,r8,r1,rc,r6,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[5,0x39619d806e6836c4f5e0,wnv,0x10948d6fa7f89433c21a0,0xc5ef702405b7ab6131880,w1f,w5A,wbp,w1d,wbq,w0A,w0L,w0B,w0C,0x367594b657d841264ce80,w0D,w0E,w4j]⟩,⟨[r39,raA,r8,r3,r6,r1,rc,r64,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[65,0x71586bf4316d1ce44480,0xb92c8a4ebb43ac7402f600,0xf21be7f8c33519665b600,0xb42c33723eb15a7167ba00,why,wnw,whz,whA,0x2f13cfaf3fc3aaec424800,whB,whC,whD,whE,0x449988059dfe2624293400,whF,whG,whH]⟩,⟨[r39,raB,r8,r64,r3,r1,rc,r6,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[35,wnv,0x61aa639a9b5402ccd05c00,wnx,0xa0566838fb1aacb379780,0x50debe3838b1f0a4afeba,0x3670f5b298650cec37be00,0x65c8c03e402502d6aabc00,0x2557a4feb0b95df9b1800,0x22e2b8e9ade0b18b097400,0x44e2e330a6b9179564ee0,0x886fd199b05f4c6d4060a,0x31f11e7ca480ba5dba824,0x7468345ca7a83e9181d84,0x22e5139a9f4244530c5600,0x2977acda2dbd6e3902bb,0x75312e3b8dd746414d9200,-0x25d4f0b2da2700868e12fc]⟩,⟨[r39,rcM,r3,r7,r8,r1,re,r22,r4,r9,ro,rI,r0u,r0E,r6,r0R,r0,rV],[1,w0Z,0x441640b179cf7f9884600,wny,w7E,wS,w2O,w0s,w1t,w0w,wL,wM,wN,wF,whI,wO,wE,w1y]⟩,⟨[r39,r22,rbw,r6,r1,r4,re,r3,r7,r9,ro,rI,r0u,r0E,r8,r0R,r0,rV],[1,w0s,w0Z,wbr,wS,w1t,w2O,0x3cc76535dbce119ff200,0x14747b865ab0aeb3b2800,w0w,wL,wM,wN,wF,0x1c586edbb04c6e2543800,wO,wE,w1y]⟩,⟨[r39,ri8,r3,r64,r1,r4,re,r6,r7,r9,ro,rI,r0u,r0E,r8,r0R,r0,rV],[1,w7G,0x11eb88f71e6c52a0ee80,w7G,wS,w1t,wnz,wbr,0x9bd8476ab583ef3f1a00,w0w,wL,wM,wN,wF,0x270f65eb5fa4dde504600,wO,wE,w1y]⟩,⟨[r39,rav,r6,r3,re,r1,r4,r22,r7,r9,ro,rI,r0u,r0E,r8,r0R,r0,rV],[3,w7G,wns,whJ,w5y,w01,w2b,wbn,0x3d5d729310120c1b17800,w1N,wT,wU,wV,wW,w2P,wX,w00,w5z]⟩,⟨[r39,raw,r6,r22,r3,r1,r4,re,r7,r9,ro,rI,r0u,r0E,r8,r0R,r0,rV],[3,wbo,wnt,w0s,whK,w01,w2b,w5y,0x68394ed1cd73cb1a1b000,w1N,wT,wU,wV,wW,w2P,wX,w00,w5z]⟩,⟨[r39,r64,rmB,r6,rc,r1,r2,rj,rP,rg,ro,rI,r0u,r0E,r7,r0R,r0,rV],[1,w0Z,w8O,wbm,w2a,wS,0x1c561afd0c5b473911200,w8P,w0R,w2a,wL,wM,wN,wF,0x90cc4ad9d88e47982c00,wO,wE,w1y]⟩,⟨[r39,rcb,re,r4,r6,r1,r6Q,rk,r7,r9,ro,rI,r0u,r0E,r8,r0R,r0,rV],[1,w0Z,whL,w1t,w7F,wS,w8P,w6H,whM,w0w,wL,wM,wN,wF,w6H,wO,wE,w1y]⟩,⟨[r39,r5P,r8,r3,rc,r1,ru,rax,r6,r9,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[5,0xe85c141b10677c5f260,0xa7d97842f416e8eb3ea00,0x8dbf9935d88c4412d9760,w8Q,w1f,0xa8068fe47e967248f38c0,wnA,0xf29ca3e3d5846ce4c6440,w1d,w0A,w0L,w0B,w0C,0x751c00cdd3367ac0c8c40,w0D,w0E,w4j]⟩,⟨[r39,r22,rcM,rk,r7,r1,r3,r8,r4,r9,ro,rI,r0u,r0E,r6,r0R,r0,rV],[1,w0s,w0Z,w2O,wny,wS,0x5d52f902da2e671e37a00,w7E,w1t,w0w,wL,wM,wN,wF,whI,wO,wE,w1y]⟩,⟨[r39,ray,r6,rmC,r3,r1,r8,rc,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[5,whw,wbp,whv,0x46d171cc050950c02ce00,w1f,wnu,w5A,w1d,wbq,w0A,w0L,w0B,w0C,whx,w0D,w0E,w4j]⟩,⟨[r39,rbw,r6,r8,r3,r1,r22,rc,rP,r7,ro,rI,r0u,r0E,re,r0R,r0,rV],[1,w0Z,wbr,wbs,wnB,wS,w0s,w0w,w0R,wnC,wL,wM,wN,wF,w2O,wO,wE,w1y]⟩,⟨[r39,r5P,raz,r3,r8,r1,r6,re,ru,r4,r9,ro,rI,r0u,r0E,r0R,r0,rV],[11,whN,0x8925f3fbf79f2ffcd800,0x246e14ceedc648bf29600,0x137ccc3709348bb99e6800,0x196a938e03309c16806ea,0x23f2554c3dfc521db43700,0xf5770650160aa37f71200,0xb625ed48e68a973abb700,0x1060689b5b0d7d2fd97600,0x111c2ff64d2712b0a3ce00,0x15a664a8e3f10769777e0,0x2ae15080c2671805143ba,0xfb22e272c62f8be5f304,0x2495c75051f30c599dd64,0xd085ae57c16f6c175e3,0x24d4f145eac00023270200,-0xbe3d69e9c556690b04f1c]⟩,⟨[r39,raA,r8,r3,r6,r1,rc,r5P,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[125,0x11cc7dcef26f418e05280,0x1836ba212270f20558e9e00,0x443ed3d88ffa4e26875e00,0x1554435e4c8548a7adb5200,0x120d25e368156edb9e2006,0xc26edb34b28d774ba28200,whz,0x855d9669097174329e800,0x5018354f7c9e9f56a72800,0xf605bdadc127543a1f520,0x1e74635b72cc210f3e5eb6,0xb25d23bd26f0507350f5c,0x19fbd4d4ae90fbae318dfc,0xb433cd994423bd8f08e400,0x9419202fc7edae3952e5,0x1a28b12d4b16e8d325e2e00,-0x871d127ec1f901e08db184]⟩,⟨[r39,rav,r8,r7,re,r1,r6,r22,ru,r4,r9,ro,rI,r0u,r0E,r0R,r0,rV],[3,w7G,w2P,wbt,w5y,w01,wbu,wbn,whJ,w2b,w1N,wT,wU,wV,wW,wX,w00,w5z]⟩,⟨[r39,raB,r8,r3,rc,r1,r5P,r6,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[65,wnA,0xc6c9ef7c5139bcbd963000,0x2b464b99df2c6eeb20f780,wnw,why,wnx,0xbd071be1528de0b33d1400,whA,0x40c9a08d677cb76fecfc00,whB,whC,whD,whE,0x5c5eccfee5bae17e725100,whF,whG,whH]⟩,⟨[r39,raw,r8,r22,r7,r1,r6,re,ru,r4,r9,ro,rI,r0u,r0E,r0R,r0,rV],[3,wbo,w2P,w0s,wbt,w01,wbu,w5y,whK,w2b,w1N,wT,wU,wV,wW,wX,w00,w5z]⟩,⟨[r39,r5P,r2,rk,rc,r1,r0j,rax,rg,rP,ro,rI,r0u,r0E,r28,r0R,r0,rV],[15,wnD,0x44c099eb47c360ba819d80,0x116c33723d4004d4ca6380,0x34b1a3ef0b87e2adc311c0,whO,0x67c4db4c2ab29cf3c11e40,wnE,0x3ab950b2b9024c910d3780,wbv,wbw,wbx,wby,wbz,0x42df19d080cd276d25f780,wbA,wbB,whP]⟩,⟨[r39,r5P,ray,r0j,rk,r1,r2,r3,ri,r9,ro,rI,r0u,r0E,r28,r0R,r0,rV],[5,0x3d0d6998a9c6ee1973a0,wnF,0x30f152cdf187f27968df80,0x18c3ad2bceedc920372c00,w1f,0x274e11c6fca9ee1a4f9000,0xe911d63e9637cfe67960,wnG,w1d,w0A,w0L,w0B,w0C,0x140ad814a5380806e1e3c0,w0D,w0E,w4j]⟩,⟨[r39,r5P,raz,rk,r0j,r1,r2,re,ri,r9,ro,rI,r0u,r0E,r28,r0R,r0,rV],[15,wnD,wnE,0x461dd76148c7e7828d7540,wnH,whO,0x75ea3554f5fdca4eeeb000,0x42d3022240173de180ec0,wnI,wbv,wbw,wbx,wby,wbz,wnJ,wbA,wbB,whP]⟩]
theorem Q7:WidePrice73.allOkay73 18 C75=true:=by decide +kernel
abbrev C76:_L:=[⟨[r39,raA,r0j,rk,re,r1,r2,r5P,ri,r9,ro,rI,r0u,r0E,r28,r0R,r0,rV],[15,0xc552772687e47f249b0,wnH,0x46992aebc0dcd652045620,0x3b1dc97abec850ea12de0,whO,0x74f38e4005d3ecb000ee40,0xb7283cc9fd54ca4c5ae0,wnI,wbv,wbw,wbx,wby,wbz,wnJ,wbA,wbB,whP]⟩,⟨[r39,raB,r0j,rk,r2,r1,r5P,re,ri,r9,ro,rI,r0u,r0E,r28,r0R,r0,rV],[65,wnF,0x27a53e64b639394ec77d600,0x134a7e8b8ec3394a5b46f80,0x1fef6e71ad4a117560a5000,why,0x33258aba57016a72f7280,0xd47e28095dfa1fd18cc80,0xc18aa5b7a870dec1214400,whA,whB,whC,whD,whE,0x1039651f773ae8aba8acf00,whF,whG,whH]⟩,⟨[r39,r6B,r8,r3,rc,r1,r6,rax,r9,ru,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[5,wnK,0xc00dba5b1b21b08a7d400,0x7d1babc53db4dad55e680,w8Q,w1f,0xef961ba0d0a313f0de700,wnL,w1d,0x9ef2f71b6ff2676d3c100,w0A,w0L,w0B,w0C,whQ,w0D,w0E,w4j]⟩,⟨[r39,r6B,ray,r3,r8,r1,rc,r6,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[5,wnK,wnL,0x28901f2dd43bd7391e980,0x10da975048fb9efd764e00,w1f,w5A,wbp,w1d,wbq,w0A,w0L,w0B,w0C,whQ,w0D,w0E,w4j]⟩,⟨[r39,rbw,r3,r8,r22,r1,rc,r6,rP,r7,ro,rI,r0u,r0E,re,r0R,r0,rV],[1,w0Z,wnB,wbs,w0s,wS,w0w,wbr,w0R,wnC,wL,wM,wN,wF,w2O,wO,wE,w1y]⟩,⟨[r39,r6B,raz,ru,r8,r1,r6,re,r4,r9,ro,rI,r0u,r0E,r3,r0R,r0,rV],[5,0x19b71dbf3e6dd8ff6880,0x3c009abe3c55a4fe9e80,0x68b6081e4f73e38002a00,0x8dba2a4a717e26ba51800,w1f,0xfe1fdb2b6e28f1be03e00,whQ,w8Q,w5A,w0A,w0L,w0B,w0C,0x2adbdc3ebd61beff0380,w0D,w0E,w4j]⟩,⟨[r39,raA,r6,r3,r8,r1,rc,r6B,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[95,0xc7102471ac309ae24b80,0x104b834ab8382f276218600,0x29b0492c0e16cfde768a00,0x140393af56aaccccfc7ca00,0xdb8128e1be75440826a42,0x93c4e409547ffe81299600,whz,0x655b9b4596896cca4f800,0x3f96027f5e31252174b800,0xbafa1f840dad400336860,0x172541458034bcf71aebd2,0x878e775250cb1e6c1ecf4,0x13bf644fb7ded3c1d3bdd4,0x95d886632c337ea9d84c00,0x708df9bde9dd98e3e2d7,0x13e17c6a1a591758cadfa00,-0x66afb1e574b3016d387cac]⟩,⟨[r39,rav,re,ru,r8,r1,r6,r22,r4,r9,ro,rI,r0u,r0E,r7,r0R,r0,rV],[3,w7G,w5y,whJ,w2P,w01,wbu,wbn,w2b,w1N,wT,wU,wV,wW,wbt,wX,w00,w5z]⟩,⟨[r39,raB,rc,r3,r8,r1,r6B,r6,rP,r7,ro,rI,r0u,r0E,r3G,r0R,r0,rV],[25,0x18e2048e3586135c4970,0x26e2f8a423b5e4a8ba1a00,0xd52ec875bb7866d9623c0,0x5444f4916cea1af34f8600,0x39c3ac714d1162bec6cce,0x81fe63c8e3888da2b1c0,0x48b3f707e4acb8e279f400,0x1aac51483516b0d6ec800,0x18eb165dc5575a3ebd9c00,0x31345922c03b10d86caa0,0x61747124a28d36972dfbe,0x23ac3a5907c9a9b0a9cac,0x5325dc422e9cbefa382cc,0x276edfff269449c0e81400,0x1d9ea0098e62bc71dd61,0x53b56a2a89e2e90a12d600,-0x1b05d07fc06500601c56b4]⟩,⟨[r39,raw,r6,r7,r8,r1,r22,re,r4,r9,ro,rI,r0u,r0E,ru,r0R,r0,rV],[3,wbo,wbu,wbt,w2P,w01,w0s,w5y,w2b,w1N,wT,wU,wV,wW,whK,wX,w00,w5z]⟩,⟨[r39,r6B,r1e,rk,r0j,re,r1,r2,r9,r4,ro,rI,r0u,r0E,r28,r0R,r0,rV],[5,whR,whS,0x1a536aedc3fbb5cf9c6f20,0x35b65f0ddecb7d1365e800,0xd538a1117e710c1ec10e0,w1f,0x356ae26abb921e9e14ab00,0x7d3f00a5020c2e3531880,0x7b25b78f36868808e0a80,w0A,w0L,w0B,w0C,whT,w0D,w0E,whU]⟩,⟨[r39,r0i,ru,rk,r8Z,r8,r1,r6,re,rb,rc,r1C,rI,r0u,r0E,r35,r0I,rV],[1,wL,whl,wE,w0s,w7D,wS,whm,whn,wE,w7D,w0i,wM,wN,wF,wO,wbl,who]⟩,⟨[r39,r0i,r22,rk,rc,re,r1,rau,r4,r9,r1e,rI,r0u,r0E,r2,r35,r0,rV],[3,wT,w2p,w2p,w7z,whp,w01,w2p,whq,whr,w0i,wU,wV,wW,w7A,wX,w00,whs]⟩,⟨[r39,r0i,r6,r7,re,r1,ru,r8,r4,r9,rca,rI,r0u,r0E,r22,r35,r0,rV],[1,wL,wnM,wnN,w2O,wS,wnO,w7E,w1t,w0w,w0Z,wM,wN,wF,w0s,wO,wE,w1y]⟩,⟨[r39,r0i,rc,rk,r6,r1,r7,rj,rP,rg,r64,rI,r0u,r0E,r22,r35,r0,rV],[1,wL,w2a,whu,wbm,wS,wht,wnP,w0R,w2a,w0Z,wM,wN,wF,w8O,wO,wE,w1y]⟩,⟨[r39,r0i,re,r4,r6,r1,r6Q,rk,r7,r9,rcb,rI,r0u,r0E,r8,r35,r0,rV],[1,wL,whL,w1t,w7F,wS,w8P,w6H,whM,w0w,w0Z,wM,wN,wF,w6H,wO,wE,w1y]⟩,⟨[r39,r0i,r1e,rk,rc,r4,r1,r22,ri,r3,r5P,rI,r0u,r0E,r2,r35,r0,rV],[75,wnQ,wnR,wnS,wnT,wnU,wnV,wnW,wnX,wnY,wnZ,wo0,wo1,wo2,wo3,wo4,wo5,wo6]⟩,⟨[r39,r0i,r1e,rk,rc,r3,r1,r22,rP,rg,r6B,rI,r0u,r0E,r2,r35,r0,rV],[5,w0A,whS,wo7,wo8,wo9,w1f,whT,woa,wob,whR,w0L,w0B,w0C,woc,w0D,w0E,whU]⟩,⟨[r39,r1C,ru,rk,r8Z,r8,r1,r6,re,rb,rc,ro,rI,r0u,r1P,r0R,r0I,r3j],[1,w0i,whl,wE,w0s,w7D,wS,whm,whn,wE,w7D,wL,wM,wN,wF,wO,wbl,who]⟩,⟨[r39,r1e,r22,rk,rc,re,r1,rau,r4,r9,ro,rI,r0u,r1P,r2,r0R,r0,r3j],[3,w0i,w2p,w2p,w7z,whp,w01,w2p,whq,whr,wT,wU,wV,wW,w7A,wX,w00,whs]⟩,⟨[r39,rca,r6,r7,re,r1,ru,r8,r4,r9,ro,rI,r0u,r1P,r22,r0R,r0,r3j],[1,w0Z,wnM,wnN,w2O,wS,wnO,w7E,w1t,w0w,wL,wM,wN,wF,w0s,wO,wE,w1y]⟩,⟨[r39,r64,rc,rk,r6,r1,r7,rj,rP,rg,ro,rI,r0u,r1P,r22,r0R,r0,r3j],[1,w0Z,w2a,whu,wbm,wS,wht,wnP,w0R,w2a,wL,wM,wN,wF,w8O,wO,wE,w1y]⟩,⟨[r39,rcb,re,r4,r6,r1,r6Q,rk,r7,r9,ro,rI,r0u,r1P,r8,r0R,r0,r3j],[1,w0Z,whL,w1t,w7F,wS,w8P,w6H,whM,w0w,wL,wM,wN,wF,w6H,wO,wE,w1y]⟩,⟨[r39,r5P,r1e,rk,rc,r4,r1,r22,ri,r3,ro,rI,r0u,r1P,r2,r0R,r0,r3j],[75,wnZ,wnR,wnS,wnT,wnU,wnV,wnW,wnX,wnY,wnQ,wo0,wo1,wo2,wo3,wo4,wo5,wo6]⟩,⟨[r39,r6B,r1e,rk,rc,r3,r1,r22,rP,rg,ro,rI,r0u,r1P,r2,r0R,r0,r3j],[5,whR,whS,wo7,wo8,wo9,w1f,whT,woa,wob,w0A,w0L,w0B,w0C,woc,w0D,w0E,whU]⟩,⟨[r39,rk,r2,rd,r0i,r1,ra,r6Q,r0q,r4,r9,rcN,rI,r0u,r51,rj,rbd,r0,r8s],[3,0x7fe12a52a51e93a91c000,0xd9854bfa65d1798e5800,wod,wT,w01,wod,woe,w0o,w2b,w1N,0x188e54b847f3158502ae00,wU,wV,wW,0x85e2979a99800ad32f400,wX,w00,wof]⟩,⟨[r39,r64,rk,rd,r0i,r1,ra,r6Q,r2,r4,r9,rcN,rI,r0u,r51,rj,rbd,r0,r8s],[3,whN,0xb34f65d121fa45a7ed000,wog,wT,w01,wog,woe,0xa7e3073b1cf02d9558800,w2b,w1N,0x1efc1c28178e8bc4dcce00,wU,wV,wW,0x48cfb0f4653b277497100,wX,w00,wof]⟩,⟨[r39,rj,rr,rd,r0i,r1,ra,r5P,r6Q,r4,r9,rcN,rI,r0u,r51,rk,rbd,r0,r8s],[1,0x45849baad160ac98e4500,0x1ef617447081b51d06200,woh,wL,wS,woh,w0Z,0x30b23cb93e39682dbf600,w1t,w0w,0xb71c31eff7364e5985c00,wM,wN,wF,wnz,wO,wE,0x23551d7cc2a61d3462080]⟩,⟨[r39,rj,rk,rd,r0i,r1,ra,r6B,r6Q,r4,r9,rcN,rI,r0u,r51,r2,rbd,r0,r8s],[3,0x9e876971dffea5729e100,0x5d97ad53a736c7a9e6000,w7F,wT,w01,w7F,whN,0x9ccdad3b6a04a848ff000,w2b,w1N,0x21a9d9ec0364a7b4cd0600,wU,wV,wW,0x11e1845f861a1118cc400,wX,w00,0x6cad163a33c8738d16500]⟩,⟨[r39,r3w,r3,r0i,r1C,r1,rb,r0b,r0n,rk,r9,rI,r0u,r51,r63,rbd,rr,r8s],[1,w0s,0x4e69327841b3bab4fc00,wL,w0i,wS,wE,0xa8331035833b4b96fc600,w7E,0x5395748c2ed6282a46000,wbl,wM,wN,wF,0xabfd32aa3d0705c4c9200,wO,0x2b4d9b702a65ecdaa2000,wbk]⟩,⟨[r3O,r2,r1c,rj,r2z,r1,re,r5,r9,rh,r1G,r0e,rcZ,ri,r5j,r0,r0i],[1,0x51613ae3e2197307a4c00,w2a,w1M,wu,wS,w2c,w0i,w0R,wL,wM,wN,wF,w1O,wO,wE,0x3b9296b6eb9e052c54a8a]⟩,⟨[r3O,rd,r2i,rj,r2,re,r1,ra,r1c,r5,ri,r9,rh,r1G,r0e,r2r,r5j,r0,r0i],[3,wu,w6I,w22,w6J,w2c,w01,wu,w1z,w0o,w2J,w0S,wT,wU,wV,wW,wX,w00,w7H]⟩]
theorem Q8:WidePrice73.allOkay73 18 C76=true:=by decide +kernel
abbrev C77:_L:=[⟨[r3O,rd,rV,re,r2,r1,ra,rj,r1c,r5,ri,r9,rh,r1G,r0e,r2r,r5j,r0,r0i],[3,wu,w6I,w2c,w6J,w01,wu,w22,w1z,w0o,w2J,w0S,wT,wU,wV,wW,wX,w00,w7H]⟩,⟨[r3O,r5,rd,r1c,rj,r2,r1,ra,r0i,re,ri,r9,rh,rF,r0e,r2r,r5j,r0,r3j],[3,w0o,wu,w1z,w22,w6J,w01,wu,w7H,w2c,w2J,w0S,wT,wU,wV,wW,wX,w00,w6I]⟩,⟨[r3O,r5,r7u,r04,ruG,rbD,rU,r0M,rnA,rr,ra,r9,rh,rF,r0e,r2r,r5j,r0,r2],[1,w0i,whV,wS,wu,wbC,w1O,w5B,0x6946fa879ddf6e4284d4,w1O,wbC,w0R,wL,wM,wN,wF,wO,wE,woi]⟩,⟨[r3O,r5,r7u,rr,ruH,r2,r0M,rU,r04,rj,r9,rh,rF,r0e,r2r,r5j,r0,r3j],[1,w0i,w2a,w3I,wu,wbD,w5B,w1O,wS,wu,w0R,wL,wM,wN,wF,wO,wE,wF]⟩,⟨[r3O,r04,rd,rr,rj,rky,r0M,ra,r2,r0I,r0d,rh,rF,r0e,r2r,r5,r5j,r0,r3j],[3,w01,wu,whW,w2c,w1z,w5C,wu,whX,w0S,w5w,wT,wU,wV,wW,w0o,wX,w00,w6I]⟩,⟨[r3O,rj,r04,r5,rf,rd,r0M,ra,rky,r2,ri,r9,rh,rF,r0e,r2r,r5j,r0,r3j],[3,woj,w01,w0o,w2c,wu,w5C,wu,w1z,whY,w2J,w0S,wT,wU,wV,wW,wX,w00,w6I]⟩,⟨[r3O,rx,r7,rq,r0M,ra,rd,rU,r5,r9,rh,reh,rbe,r9C,rcr,r6a,r04,r1o,r0],[1,w1M,0x1f9adde8d31c2562df800,w8L,w5B,wu,wu,w1O,w0i,w0R,wL,wN,wO,wF,wM,w2c,wS,0x1b5656063b4179bb5d800,wE]⟩,⟨[r3O,rd,rx,rU,rf,r0M,ra,rq,r5,r9,rh,reh,rbe,r9C,rcr,r6h,rj,r04,r0],[3,wu,w1z,w2J,whW,w5C,wu,w5D,w0o,w0S,wT,wV,wX,wW,wU,0x179e524d4f01bef1083400,0x12d6a3902758821dad4400,w01,w00]⟩,⟨[r3O,r0d,r8k,r0I,r0M,rj,rf,r5,rfx,r6a,rh,reh,rbe,r9C,rcr,rq,r04,r0],[1,w2a,0xa8a4cf66f03f79729ae00,w0R,w5B,0xd848e870b34f71439f200,w3I,w0i,w2a,w0M,wL,wN,wO,wF,wM,wok,wS,wE]⟩,⟨[r3O,rq,rx,rr,r0M,r2,r5,r9,rh,reh,rbe,r9C,rcr,r7X,rj,r04,r3M,r0],[1,wok,w7y,w3I,w5B,0x2be4035be2f0ba4173e00,w0i,w0R,wL,wN,wO,wF,wM,wu,wu,wS,w1O,wE]⟩,⟨[r3O,rb3,rf,r2,r0M,ra,rd,r5,ri,r9,rh,reh,rbe,r9C,rcr,rq,rj,r04,r0],[3,w1z,w2c,whY,w5C,wu,wu,w0o,w2J,w0S,wT,wV,wX,wW,wU,w5D,woj,w01,w00]⟩,⟨[r3O,rbQ,rd,r2,r04,r0M,ra,r7j,r5,ri,r9,rh,r1G,r0e,r6m,re,rj,r0,ruI],[3,w1z,wu,whY,w01,w5C,wu,w6I,w0o,w2J,w0S,wT,wU,wV,wW,w2c,w2c,w00,wX]⟩,⟨[r3O,rae,ra,r0I,r0M,rU,rr,r2,r5,r04,rni,rh,r1G,r1b,r35,rb,rle,rd,r4W],[3,w22,wu,0xa3ebdfd538128cf9eea00,w5C,w5w,whW,whX,w0o,w01,w2c,wT,wU,wV,wW,w00,wX,wu,w6I]⟩]
theorem QD:WidePrice73.allOkay73 18 C77=true:=by decide +kernel
abbrev C78:_L:=[⟨[r39,rr,rj,r0i,rp1,r1,rau,r2,r5,r4,r9,rnz,rI,r0u,r51,rp2,rbd,r0,rhs],[1,w3I,w1M,wL,wu,wS,wu,wbD,w0i,w1t,w0w,w0M,wM,wN,wF,wu,wO,wE,wbC]⟩,⟨[r3O,r2i,r6C,rj,rd,r2g,r1,ra,r2,r0g,r5,rP,rg,rh,r1G,r0e,rcZ,r5j,r0,r0i],[5,0xefb4f9f34b9232be6280,w1z,w2Q,w0M,w18,w1f,w0M,w18,w3J,w0s,w1d,w3K,w0A,w0L,w0B,w0C,w0D,w0E,w4k]⟩,⟨[r3O,rd,r2i,rj,r7,r2,r1,ra,r0g,r6C,r5,rP,rg,rh,r1G,r0e,r2r,r5j,r0,r0i],[5,w0M,w3d,w2Q,w18,w18,w1f,w0M,w1z,w1z,w0s,w1d,whZ,w0A,w0L,w0B,w0C,w0D,w0E,w4k]⟩,⟨[r3O,rd,rV,rj,r7,r2,r1,ra,r0g,r6C,r5,rP,rg,rh,r1G,r0e,r2r,r5j,r0,r0i],[5,w0M,w3d,w2Q,w18,w18,w1f,w0M,w1z,w1z,w0s,w1d,whZ,w0A,w0L,w0B,w0C,w0D,w0E,w4k]⟩,⟨[r3O,r5b,rd,rr,r2,r0f,r5,r2g,ra,rj,r6C,r0g,r9,rh,rF,r0e,r2r,r5j,r0,r3j],[15,-0x238aff8753e57d6543fcf8,wol,wom,0xd3c9b699eb95ad7718e00,-0x22a89aaa6170d4d8ddae2,w8O,won,wol,0x53cf7aed1472267acbae00,0x236d7b73f6829e698c4e00,wnG,wbv,wbw,wbx,wby,wbz,wbA,wbB,0x5ed5730553bca8e6a0f94]⟩,⟨[r3O,r6C,r1Y,rj,r7,r3j,rd,ra,r0g,r2,r5,rP,rg,rh,rF,r0e,r2r,r5j,r0,r82],[5,w1z,wi0,w2Q,w18,w3d,w0M,w0M,w1z,w18,w0s,w1d,whZ,w0A,w0L,w0B,w0C,w0D,w0E,wi1]⟩,⟨[r3O,r0g,r3j,rj,r2g,rd1,r6C,ra,rd,r2,r5,rP,rg,rh,rF,r0e,r2r,r5j,r0,rd2],[5,w3J,w3d,w2Q,w18,w1f,w1z,w0M,w0M,w18,w0s,w1d,w3K,w0A,w0L,w0B,w0C,w0D,w0E,w4k]⟩,⟨[r3O,r5b,rd,r0g,r2,r0f,rj,r91,ra,r5,r6C,ri,r9,rh,rF,r0e,r2r,r5j,r0,r3j],[5,wi2,w0M,woo,w18,wbE,w2Q,wop,w0M,w0s,w1z,w7I,w1d,w0A,w0L,w0B,w0C,w0D,w0E,w3d]⟩,⟨[r3O,r6C,r1Y,r0g,r91,r3j,rd,ra,r2,rj,r5,ri,r9,rh,rF,r0e,r2r,r5j,r0,r82],[5,w1z,wi0,woo,wop,w3d,w0M,w0M,w18,w2Q,w0s,w7I,w1d,w0A,w0L,w0B,w0C,w0D,w0E,wi1]⟩,⟨[r3O,r3j,rd,rj,r2,rd1,r6C,ra,r0g,r91,r5,rP,r0w,rh,rF,r0e,r2r,r5j,r0,rd2],[5,w3d,w0M,w2Q,w18,w1f,w1z,w0M,0x52f545a26e50d6bd48c00,-0x69fd4cc809bd20caf8e00,w0s,w1d,0x2364ba94bb35e6f89b400,w0A,w0L,w0B,w0C,w0D,w0E,w4k]⟩,⟨[r3O,r1q,r7Z,rf,rj,r7u,r33,r0g,r04,r2,ri,r9,rh,r1G,r0e,r2r,r5j,r0,r6p],[1,wi3,w0i,wi4,wi5,wi6,w5B,w0i,wS,wi7,wi8,w0R,wL,wM,wN,wF,wO,wE,wi9]⟩,⟨[r3O,r1q,r7Z,rf,r0g,rj,r7u,r33,r9,r04,ri,r2,rh,r1G,r0e,r2r,r5j,r0,rfc],[1,wi3,w0i,wi4,w0i,wi5,wi6,w5B,w0R,wS,wi8,wi7,wL,wM,wN,wF,wO,wE,wi9]⟩,⟨[r3O,r1q,r7Z,rf,r0g,rj,r7u,r33,ri,r04,r2,r9,rh,r1G,r0e,r2r,r5j,r0,r5i],[1,wi3,w0i,wi4,w0i,wi5,wi6,w5B,wi8,wS,wi7,w0R,wL,wM,wN,wF,wO,wE,wi9]⟩,⟨[r3O,rd,rq,re,r2,r1I,r1,ra,rj,r5,ri,r9,rh,rhy,rei,r2F,r0i,rej,r0,rbe],[3,wu,w5D,w2c,w6J,w5x,w01,wu,w22,w0o,w2J,w0S,wT,0x52c779121e47f5371b4b6,wV,wW,w7H,wU,w00,wX]⟩,⟨[r3O,rd,rq,re,r2,r1I,r1,ra,rj,r5,ri,r9,rh,rhz,rbe,r35,r0i,rj1,r0,rd0],[3,wu,w5D,w2c,w6J,w5x,w01,wu,w22,w0o,w2J,w0S,wT,0x5a316b2a8d0343903565c,wX,wW,w7H,wV,w00,wU]⟩,⟨[r3O,rd,rq,re,r2,rlf,r1,ra,rj,r5,ri,r9,rh,rbe,r1I,rj1,r35,r0i,rej,r0],[3,wu,w5D,w2c,w6J,0x4e7f9b076f443d032fe12,w01,wu,w22,w0o,w2J,w0S,wT,wX,w5x,wV,wW,w7H,wU,w00]⟩,⟨[r3O,rd,rq,re,rr,r1I,r0M,ra,rj,r5,r9,rh,reh,rbe,r9C,rcr,rlg,r0d,r04,r0],[3,wu,w5D,0x2138afa5674e0d1eaee00,w1z,w5x,w5C,wu,w22,w0o,w0S,wT,wV,wX,wW,wU,w5x,w2J,w01,w00]⟩,⟨[r3O,rd,rq,re,r1I,r0M,ra,r2,rj,r5,ri,r9,rh,reh,rbe,r9C,rcr,rlg,r04,r0],[3,wu,w5D,w2c,w5x,w5C,wu,w6J,w22,w0o,w2J,w0S,wT,wV,wX,wW,wU,w5x,w01,w00]⟩,⟨[r3O,r5,r1s,r2,rU,r7j,r1,ra,rr,r8a,r04,rj,r9,rh,r1G,r0e,r6m,ruJ,r0,ruI],[1,w0i,-0x13cfbdbca58b074cf8f00,woi,w1O,wF,0x1f4da01304986ad53588,wu,w1O,wbC,0x5aa7c5e746878343f76,wu,w0R,wL,wM,wN,wF,0x1df69f3e69724657cc500,wE,wO]⟩,⟨[r3O,ra,r1s,rd,r8a,r1,rj,r5,rbe,r0g,rP,rg,rh,rF,rei,r0R,r0i,r0,raJ],[5,wbF,w8N,w7I,w18,w1f,wbG,w0s,w0D,w3J,w1d,w3K,w0A,w0L,w0B,w0C,w4k,w0E,w3d]⟩,⟨[r3O,rae,r1s,r2,r04,r0M,rr,r3,r5,rU,r9,rh,r1G,r1b,r35,rsC,rle,r0,r4W],[1,w0M,wu,wbD,wS,wia,w3I,wu,w0i,w1O,w0R,wL,wM,wN,wF,wu,wO,wE,woq]⟩,⟨[r3O,r04,r1s,r6h,rg6,rj,r0M,ruK,rr,r5,r0g,r9,rh,r1G,r1b,r35,rle,r0,r4W],[3,w01,-0x2fa41909c30ff7d104400,w6G,wib,w22,0x11b7b254ca45a823d3168,wic,wor,w0o,w1O,w0S,wT,wU,wV,wW,wX,w00,0x15e353e3fb7aa43b3d904]⟩,⟨[r3O,rj,r5,r2,riV,r0M,ra,rr,r1s,r04,r0g,r9,rh,r1G,r1b,r35,rd,rle,r0,r4W],[9,0x324949c172aae3e3470200,w7J,0x144415d31e90fd7c9ab800,won,0x352716fe5ed0f86b79438,wib,wor,-0x8eec4b1d492fe7730cc00,w8R,w2J,wid,w7K,w7L,w7M,w7N,wib,w7O,w7P,0x180958ce895b63ca0238c]⟩,⟨[r3O,rj,r1s,r2,riV,r0M,r0w,r04,r5,ri,r9,rh,r1G,r1b,r35,r91,rle,r0,r4W],[1,w1M,wu,wbD,w0M,wia,w2c,wS,w0i,w1O,w0R,wL,wM,wN,wF,wu,wO,wE,woq]⟩,⟨[r3O,rcc,r0g,re,rH,r4u,r0M,rj,r04,r1s,rb,rh,rF,r0e,r6m,ri,r5j,r0I,r4r],[9,w7J,wie,wif,wig,wih,wii,wij,w8R,wik,w7P,w7K,w7L,w7M,w7N,wil,w7O,wim,-0xfc154c069d058980fa774]⟩,⟨[r3O,r7r,r4u,r0g,rpR,r1s,r0M,raD,r04,rpS,rP,rg,rh,rF,r0e,r6m,r5j,r0,r4r],[1,w0Z,0xf828d7252ead21bd5c00,w3I,0x95a87e0f84aa2303b6f00,0x513fb298edff60d583380,0x8a1fd0e0ab2001284df78,0x13ba51f1a786cc372280,wS,0x4b1ef02121a0f6e653880,w0R,0x14ae2d2f9fcb6f169f2c00,wL,wM,wN,wF,wO,wE,w1y]⟩,⟨[r3O,r7r,rj,r7,re,r1s,r0M,raD,r04,r4,r9,rh,rF,r0e,r6m,rq0,r5j,r0,r4r],[5,whV,0x635d77fb89214ebe495200,0x726888439a22e0c3453400,0x9a0f7d427605a754cdb400,wos,wot,wou,w1f,w8Q,w5A,w0A,w0L,w0B,w0C,wov,w0D,w0E,-0x2d8c339776ea923e637624]⟩,⟨[r3O,r1s,re,riW,r04,raD,r0M,riN,rhx,raC,r4,r9,rh,rF,r0e,r6m,r5j,r0,r4r],[1,wu,0x3614abdbaed27d5272a00,w0M,wS,0x3836efccfabfd32633a00,wia,w1M,w0i,0x48ce6420aa6997b275600,w1t,w0w,wL,wM,wN,wF,wO,wE,-0x26d5c4a3e328519a528d4]⟩,⟨[r3O,r7r,r1s,raC,rr,rbO,r04,r0M,riN,rj,r4,r9,rh,rF,r0e,r6m,r5j,r0,r4r],[1,w0Z,wow,wox,woy,woz,wS,woA,woB,woC,w1t,w0w,wL,wM,wN,wF,wO,wE,-0x488b042eb8917989bd94]⟩,⟨[r3O,r7r,rj,rH,r0w,r1s,r0M,re,r04,ri,r9,rh,rF,r0e,r6m,r91,r5j,r0,r4r],[1,w0Z,w1M,woD,woE,win,w8S,woF,wS,w1O,w0R,wL,wM,wN,wF,wio,wO,wE,w1y]⟩,⟨[r3O,rcP,r2,r1s,r2g,rbO,r0M,rr,rj,r4,r9,rh,rF,r0e,r6m,r04,r5j,r0,r4r],[1,w0Z,0x59638495b622355284c00,-0xe2c376dd8263712a1c00,wbs,0x76157d453f4ee42b18e00,0x952329c6a8019c75b078,0x9450fe1bb7ecf48469c00,0x8441b4b317751b3dbaa00,w1t,w0w,wL,wM,wN,wF,wS,wO,wE,0xc39f899269d5266dd0ac]⟩,⟨[r3O,r8q,r7,rj,r1s,r4u,r0M,r8r,r04,r4,r9,rh,rF,r0e,r6m,rf,r5j,r0,r4r],[3,w0o,w7Q,w7R,w7S,w7T,w7U,w2P,w01,w2b,w1N,wT,wU,wV,wW,w7V,wX,w00,woG]⟩]
theorem Qn:WidePrice73.allOkay73 19 C78=true:=by decide +kernel
abbrev C79:_L:=[⟨[r3O,r8q,rj,r04,r8r,r1s,r0M,r7,r4u,r4,r9,rh,rF,r0e,r6m,rf,r5j,r0,r4r],[3,w0o,w7R,w01,w2P,w7S,w7U,w7Q,w7T,w2b,w1N,wT,wU,wV,wW,w7V,wX,w00,woG]⟩,⟨[r3O,rcc,r0g,re,rH,rj,r0M,r4u,r04,r1s,rb,rh,r1G,r0e,r2r,ri,r5j,r0I,r5i],[9,w7J,wie,wif,wig,wij,wii,wih,w8R,wik,w7P,w7K,w7L,w7M,w7N,wil,w7O,wim,woH]⟩,⟨[r3O,r7r,r1s,rj,r7,raC,r0M,r04,rf,r4,r9,rh,r1G,r0e,r2r,rH,r5j,r0,r5i],[1,w0Z,win,0x55afef929f3af94c74600,0x5419f6c38c5ec541c0400,wio,w8S,wS,w2O,w1t,w0w,wL,wM,wN,wF,0x2ad1bf753de813613e800,wO,wE,wbH]⟩,⟨[r3O,rcP,re,r04,r5u,rH,r0M,rj,r4,ri,r9,rh,r1G,r0e,r2r,r1s,r5j,r0,r5i],[1,w0Z,w2O,wS,0x11f39f5c7626425dbe600,0x18de2018c7c1d10380200,w8S,0x605a75fa2b2896823de00,0xc0429d14544977027200,0x179bc5673886c8f0b6000,0xd154bc9eb3b425a07a00,wL,wM,wN,wF,-0xab6f70faf586fbfc0e00,wO,wE,wbH]⟩,⟨[r3O,r8q,r7,rj,r1s,r4u,r0M,r8r,r04,r4,r9,rh,r1G,r0e,r2r,rf,r5j,r0,r5i],[3,w0o,w7Q,w7R,w7S,w7T,w7U,w2P,w01,w2b,w1N,wT,wU,wV,wW,w7V,wX,w00,wbI]⟩,⟨[r3O,r8q,r7,r04,r8r,rj,r0M,r1s,r4u,r4,r9,rh,r1G,r0e,r2r,rf,r5j,r0,r5i],[3,w0o,w7Q,w01,w2P,w7R,w7U,w7S,w7T,w2b,w1N,wT,wU,wV,wW,w7V,wX,w00,wbI]⟩,⟨[r3O,r7a,r7Z,r4u,re,r1s,r0M,rj,r04,rH,r0g,r9,rh,r1G,r0e,r2r,ri,r5j,r0],[9,woI,w7J,woJ,woK,woL,woM,woN,w8R,woO,woP,wid,w7K,w7L,w7M,w7N,woQ,w7O,w7P]⟩,⟨[r3O,r0g,r1s,r8a,r0f,riX,ra,rj,rd,r5,rP,rg,rh,r1G,r0e,r0R,r5j,r0,r5b],[5,w3J,w8N,w18,wbE,w3d,wbF,wbG,w7I,w0s,w1d,w3K,w0A,w0L,w0B,w0C,w0D,w0E,wi2]⟩,⟨[r3O,rd,r0g,r0f,r1s,r8a,ra,r5,r5b,rj,rP,rg,rh,rF,r0e,r0R,r5j,r0,riY],[5,w7I,w3J,wbE,w8N,w18,wbF,w0s,wi2,wbG,w1d,w3K,w0A,w0L,w0B,w0C,w0D,w0E,w3d]⟩,⟨[r3O,rcc,r0f,re,rH,r4u,r0g,rj,r5b,r1s,rb,rh,r1G,r0e,r0R,ri,r5j,r0I,r6H],[9,w7J,-0x14cb8fffd4107fb551cee,wif,wig,wih,wie,wij,wii,wik,w7P,w7K,w7L,w7M,w7N,wil,w7O,wim,woH]⟩,⟨[r3O,r7r,raC,r0f,r7,r1s,rj,r5b,rf,r4,r9,rh,r1G,r0e,r0R,rpz,r5j,r0,r6H],[5,whV,wou,wbE,0x148b175492114a683557c00,wos,0xb5ff50e6d22bb42866ee00,wot,0x128eac5f0cffc2b2a2de400,w8Q,w5A,w0A,w0L,w0B,w0C,wov,w0D,w0E,0x2d8c339776ea923e637624]⟩,⟨[r3O,rzO,r4u,r0f,re,ree,rH,r5b,r1s,rj,r0g,r9,rh,r1G,r0e,r0R,r5j,r0,r6H],[3,0xe0ef4d2ffaf454a525400,0x7077a697fd7a2a5292a00,wip,wom,w0o,wic,0xf2a6ff84c539fcc8f8568,0x121c2dabe355e8726b3a00,whX,w1O,w0S,wT,wU,wV,wW,wX,w00,0x4bf922456c56f9d5c237c]⟩,⟨[r3O,r7r,rr,raC,r0f,r2g,rzP,r5b,rj,r1s,r4,r9,rh,r1G,r0e,r0R,r5j,r0,r6H],[1,w0Z,woy,wox,wiq,woB,woz,woA,woC,wow,w1t,w0w,wL,wM,wN,wF,wO,wE,0x488b042eb8917989bd94]⟩,⟨[r3O,r7r,r0w,r5b,r0f,rH,rj,r1s,re,ri,r9,rh,r1G,r0e,r0R,r91,r5j,r0,r6H],[1,w0Z,woE,w8S,wiq,woD,w1M,win,woF,w1O,w0R,wL,wM,wN,wF,wio,wO,wE,wbH]⟩,⟨[r3O,rcP,r0f,r5b,r2g,r4u,rj,r40,rr,r4,r9,rh,r1G,r0e,r0R,r1s,r5j,r0,r6H],[1,w0Z,wiq,w8S,wbs,0x275c7f17151a4c0e5da00,0x87f02aa3501dd5743b300,0xe58fc57c496576c4a100,0xa2a9fa737c834bf0b3d00,w1t,w0w,wL,wM,wN,wF,whI,wO,wE,wbH]⟩,⟨[r3O,r8q,r7,r5b,r1s,r4u,r8r,rj,r0f,r4,r9,rh,r1G,r0e,r0R,rf,r5j,r0,r6H],[3,w0o,w7Q,w7U,w7S,w7T,w2P,w7R,wip,w2b,w1N,wT,wU,wV,wW,w7V,wX,w00,wbI]⟩,⟨[r3O,r8q,r0f,r7,r8r,r1s,rj,r5b,r4u,r4,r9,rh,r1G,r0e,r0R,rf,r5j,r0,r6H],[3,w0o,wip,w7Q,w2P,w7S,w7R,w7U,w7T,w2b,w1N,wT,wU,wV,wW,w7V,wX,w00,wbI]⟩,⟨[r3O,r0g,r1Y,r8a,riZ,r1s,ra,rj,rd,r5,rP,rg,rh,r1G,r0e,r0R,r5j,r0,r82],[5,w3J,wi0,w18,w3d,w8N,wbF,wbG,w7I,w0s,w1d,w3K,w0A,w0L,w0B,w0C,w0D,w0E,wi1]⟩,⟨[r3O,r5,r1Y,r0g,r8a,r1s,rH,ra,rj,r82,rd,r9,rh,rF,rei,r0R,r5j,r0,rnB],[3,w0o,wS,w1O,wic,-0x65aefde769e7f11d4b800,wir,0x7ab0fa29e3587eda21580,0xd626a47f67621b6fde200,-0x580e959f6bda3c442419a,wir,w0S,wT,wU,wV,wW,wX,w00,0xe95bbacb0a65e1a74244]⟩,⟨[r3O,rj0,r82,r4u,rj,r9,r7Z,r0g,r04,rH,r1s,re,rh,r1G,r0e,r0R,ri,r5j,r0],[9,woI,woM,woJ,woN,wid,w7J,woP,w8R,woO,woL,woK,w7K,w7L,w7M,w7N,woQ,w7O,w7P]⟩,⟨[r3O,r0g,r1s,r8a,rH,rd1,r4u,ra,rj,rd,r5,r2,r9,rh,r1G,r0e,r0R,r5j,r0,rd2],[3,w1O,-0x2b580f34a74e78b37aef0,0x18df6d84458b3d175ef78,0x2bc6a7c7f6f548767b208,w01,0x9b927c875c43ebc4d6d8,0x405a0b7720bf067050c70,0xe998f41052ea98e878fb0,wir,w0o,0x3a56eeb2c2997869d0910,w0S,wT,wU,wV,wW,wX,w00,0x5a653cd8e982a008a0de]⟩]
theorem Qt:WidePrice73.allOkay73 19 C79=true:=by decide +kernel
abbrev C80:_L:=[⟨[r3O,rq,r2,rd,r2g,r1D,r1,ra,rj,r0g,r5,rP,rg,rh,rzQ,rei,r2F,r0i,rbP,r0,rbe],[5,wbJ,w18,w0M,w18,wis,w1f,w0M,w2Q,w3J,w0s,w1d,w3K,w0A,0x1bbef460171a72f70735a,w0B,w0C,w4k,w0L,w0E,w0D]⟩,⟨[r3O,rq,r2,rd,r2g,r1D,r1,ra,rj,r0g,r5,rP,rg,rh,rzR,rbe,r35,r0i,rno,r0,rd0],[5,wbJ,w18,w0M,w18,wis,w1f,w0M,w2Q,w3J,w0s,w1d,w3K,w0A,0x281a3288cfa7f58b880c4,w0D,w0C,w4k,w0B,w0E,w0L]⟩,⟨[r3O,rq,r2,rd,r2g,rzS,r1,ra,rj,r0g,r5,rP,rg,rh,rbe,r1D,rno,r35,r0i,rbP,r0],[5,wbJ,w18,w0M,w18,0x149c824e48beeaa07ed9e,w1f,w0M,w2Q,w3J,w0s,w1d,w3K,w0A,w0D,wis,w0B,w0C,w4k,w0L,w0E]⟩,⟨[r3O,rq,r2,rd,r0Z,r1D,r1,ra,rj,r0g,r5,rP,rg,rh,rx,rbe,r9C,rno,r0i,rbP,r0],[3,woR,0x5bd32a0dddb4ef65cf048,wbK,woS,wit,w01,wbK,0xde47f4561f5f9d093dddc,woT,w0o,w0S,woU,wT,0x2de99506eeda77b2e7824,wX,wW,wV,0x7df07b0cf0033afe5f0e,wU,w00]⟩,⟨[r3O,rd,rq,r2,r1I,rj,ra,r04,r5,r3M,r9,rh,rg8,r0Z,rj1,rej,ri,ruL,r5Y,r0,r4d],[3,wu,w5D,0x2038f7d906a5479616f5c,wit,0xd88d3152c87f88867d748,wu,w01,w0o,0x33a4580a45ba8c35a7eb8,w0S,wT,wW,0x4171a77e6df354b4c5d5c,wV,wU,0x5b47f31303755b3d64d48,wX,woV,w00,0x1eb9415b385a9575cc270]⟩]
theorem Q01:WidePrice73.allOkay73 20 C80=true:=by decide +kernel
abbrev C81:_L:=[⟨[r3O,rq,r2,rd,r2g,r1D,r0g,ra,rj,r04,r5,rP,rg,rh,rnC,rei,rF,rbP,rzT,r5r,r0,r4d],[5,wbJ,w18,w0M,w18,woW,w3J,w0M,w2Q,w1f,w0s,w1d,w3K,w0A,w0C,w0B,0x58363ba61f10ca04275e,woW,w0D,0x2142581a790b7f9749ab8,w0E,0xbd8ffd7c6a1d47716a9a8]⟩,⟨[r3O,r04,rq,r1I,r0Z,riP,rd,ra,rP,rj,r2,rg,rh,rlb,r5,rx,rzU,rg2,rzV,ruM,r0,r4d],[3,w01,woR,woV,woS,wit,wbK,wbK,w0S,0x106312adc4a3a36252fdec,0x33e9f387b2da5649dd038,woU,wT,wW,w0o,0x6005e80c3ffde96f5814,wV,woT,wX,wU,w00,0x5e9ffa126b6590798fe28]⟩,⟨[r3O,r04,rq,r1I,r7,riP,rd,ra,r2,rj,rP,rg,rh,rj1,r5,ruM,rnC,rg2,ruL,rej,r0,r4d],[7,0x102c8c71a4f06354232f2,0x9cc95e7ef9b26f1292a40,0x194bab98609929ed95a34,0x1c01b90392aa0ec079b08,0x3a8affc459d6f07536e0a,woX,woX,0x4e99103453dc629ba4f70,0x271c8eb2e768785b701e00,0x777edcc89beac6523800,0x162177256cd2625fd2dc78,0xdc6fa3cee2504b77a960,0x9fd0618edb35879254d4,0xf0026af8f15693fa7a00,0xbfaead27d2d3dd49c8a2,0x17480a78ee54d9504d2b4,0xea2bff11675bc1d4db828,0x84b22920925e2d833bf,0xf4ea57f72e5d17470560,0x17703c724f91747375ea00,0x131dc423b958473e7b7dd8]⟩]
theorem Q0c:WidePrice73.allOkay73 21 C81=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0Y4
end
open ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0Y4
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
theorem G128Boost73psiex301a0n0Y4:JRulesB72 .e .psi 128 ⟨2043881110420335100783702201856,2043881110420335100783702201856,-3088720442715767921047566219776,467846895809766833321618557072,1496026356308900995096964677488,-1963873252118667828418583234560,-338880354599664975442304950896,0,78788799615716657570523714178,3088720442715767921047566219776,46340578803798744807465459712,-562423595298550046314491492608,-838109084775745742113622345134,0,81323512507669239404503888610,0,12383588996758333314973587958⟩ 47569321659641243915655473850 28986700954099080291727913993:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have u4:=h.q.hv.1
  have u5:=h.q.he.1
  have u6:=h.q.hr
  have v0:=h.q.hi
  have v1:=h.limit
  have v2:=h.q.hv.2
  have v6:=hz.hw
  have y1:=h.q.he.2
  have y2:=h.pay.pos
  have y4:=hz.hv
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v5 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,m,d4,e0⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,b1,b9,c0⟩|⟨a3,b1,b9,c0,c9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3,b7⟩|⟨d,n,b3,b7,c7⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qz 0 j ue v0 erz u4 s ezr y2 l m e0 c0 b7 y;exact p16 Qz 1 j re erz ezr s v0 y2 v5 un m e0 c0 b7 l;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qz 2 j ue v0 erz u4 s ezr y2 l m e0 c0 c7 y;exact p16 Qz 3 j re erz ezr s v0 y2 v5 un l m e0 c0 c7
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3,b7⟩|⟨d,n,b3,b7,c7⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qz 4 j ue v0 erz u4 s ezr y2 l m e0 c9 b7 y;exact p16 Qz 5 j re erz ezr s v0 y2 v5 un l m e0 c9 b7;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Qz 6 j ue v0 erz u4 s ezr y2 l m e0 c9 c7 y;exact p16 Qz 7 j re erz ezr s v0 y2 v5 un l m e0 c9 c7
  ·rcases h.noGPay with a3|⟨a3,b1⟩|a3
   ·exact vd8 QM 0 v6 u5 az a3 h.b0 u4 v2 h.so j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 QA 0 a3 d
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩|⟨l,a5,b5⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;exact p17 Q9 0 b1 v6 u6 az a3 s v5 erz n u4 av x m a5 o j;exact p17 Q9 1 v6 u6 az a3 s v5 erz n u4 av b1 x m a5 c2 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;exact p17 Q9 2 v6 u6 az a3 s v5 erz n u4 av b1 x m b5 o j;exact p17 Q9 3 v6 u6 az a3 s v5 erz n u4 av b1 x m b5 c2 j
   ·have mixZ:=pickZero73_1 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d,n⟩|⟨d,n,b3⟩
    ·rcases h.zeros60 with ⟨l,a5⟩|⟨l,a5⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩
     ·rcases h.cash67 with a6|⟨a6,o⟩
      ·exact vd1 QA 0 l a6
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Q9 4 a5 v6 l az av s o erz u4 u6 x m n v5 t j;exact p17 Q9 5 v6 l az av s o erz u4 u6 a5 x m n v5 c1 j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Q9 6 a3 v1 ez re y1 s a5 l ut x m n a6 t y j;exact p17 Q9 7 v1 ez re y1 s a5 l ut a3 x m n a6 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Q9 8 a3 vr ez u5 s v0 a5 uv l x m n o t y j;exact p17 Q9 9 vr ez u5 s v0 a5 uv l a3 x m n o c1 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;rcases h.zero67plus with a7|a7|a7|a7|⟨a7,t⟩|a7|a7|a7;exact vd1 QA 0 a7 l;exact vd3 Q3 0 a7 a5;exact p17 Q9 10 b8 ezr u4 erz s v6 b5 l un x m n a7 o y j;exact p17 Q9 11 a7 erz v2 s v6 u6 u5 l ut x m n v1 o y j;exact p17 Q9 12 a7 un v2 s ezr v1 t l erz x m n u5 o y j;exact p17 Q9 13 a7 v2 u4 ezr l s erz u5 b5 ut x m n o y j;exact p17 Q9 14 a7 v2 un s u5 erz u4 ezr l x m n v1 o y j;exact p17 Q9 15 a7 l v1 erz u4 s u5 un v2 x m n ezr o y j;exact p17 Q9 16 erz u4 v2 s v6 v1 l ut b8 x m n u6 c2 y j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;rcases h.zero66 with a8|a8|a8|a8;exact vd1 QA 0 a8 l;exact vd3 Q3 1 a5 a8;rcases h.alignedZero73 l a5 with ⟨b4,alignedPay⟩|⟨⟨b4,c6⟩,alignedPay⟩|⟨b4,alignedPay⟩|⟨b4,alignedPay⟩|⟨b4,alignedPay⟩;rcases alignedPay with c3|c3;exact p17 Q9 17 b8 u6 u5 erz s ezr b4 l u4 x m n c3 t y j;exact p17 Q9 18 c3 u4 u5 u6 erz s v1 l ut x m n v2 t y j;rcases alignedPay with c3|⟨c3,d5⟩;exact p17 Q9 19 b8 c6 u5 u6 s ezr erz l u4 x m n c3 t y j;exact p17 Q9 20 v1 d5 u6 v2 s ezr erz l ut x m n u5 t y j;exact p17 Q9 21 b8 b4 u5 s ezr u6 erz l ut x m n v2 t y j;rcases alignedPay with c3|c3;exact p17 Q9 22 b4 u6 u5 erz s ezr b8 l u4 x m n c3 t y j;exact p17 Q9 23 c3 erz v2 s ezr v1 u5 l ut x m n u6 t y j;rcases alignedPay with c3|c3;exact p17 Q9 24 b4 u6 b8 u5 s ezr erz l u4 x m n c3 t y j;exact p17 Q9 25 c3 u5 v1 erz s u4 v2 l ut x m n u6 t y j;exact p17 Q9 26 b8 a8 y1 erz s a6 v0 l ut x m n re t y j;exact p17 Q9 27 re v0 erz s a6 y1 l ut b8 x m n v1 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Q9 28 b8 vr ez erz s v0 ut uv l x m n o t y j;exact p17 Q9 29 vr ez erz s v0 ut uv l b8 x m n o c1 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;exact p17 Q9 30 b8 v2 u4 erz s b5 ez l ut x m n u6 o y j;exact p17 Q9 31 v2 u4 erz s b5 ez l ut b8 x m n u6 c2 y j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;rcases h.alignedZero73 l a5 with ⟨a8,alignedPay⟩|⟨⟨a8,c4⟩,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Qa 0 b8 l ezr u5 s v6 a8 u6 erz x m n b4 t y j;exact p17 Qa 1 v1 b4 u6 u4 u5 s v2 l ut x m n erz t y j;rcases alignedPay with b4|⟨b4,c6⟩;exact p17 Qa 2 c4 erz a8 u5 s u6 ezr l u4 x m n b4 t y j;exact p17 Qa 3 c6 erz u6 u5 s v1 ezr l u4 x m n v2 t y j;exact p17 Qa 4 b8 a8 u5 u4 s erz u6 l ut x m n v2 t y j;rcases alignedPay with b4|b4;exact p17 Qa 5 a8 u6 u5 erz s ezr b8 l u4 x m n b4 t y j;exact p17 Qa 6 b4 u6 ezr v2 s erz v1 l ut x m n u5 t y j;rcases alignedPay with b4|b4;exact p17 Qa 7 a8 u6 u5 erz s ezr b8 l u4 x m n b4 t y j;exact p17 Qa 8 b4 u6 v6 erz s v1 v2 l ut x m n u5 t y j;exact p17 Qa 9 a3 ez a6 s re y1 l ut b8 x m n v1 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Qa 10 b8 a3 ez v0 s vr u5 uv l x m n o t y j;exact p17 Qa 11 a3 ez v0 s vr u5 uv l b8 x m n o c1 y j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;rcases h.alignedZero73 l a5 with ⟨a8,alignedPay⟩|⟨⟨a8,c4⟩,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Qa 12 b8 l ezr v6 s b4 a8 u6 u5 x m n erz t y j;exact p17 Qa 13 v1 b4 ez u4 u5 s u6 l ut x m n erz t y j;rcases alignedPay with b4|⟨b4,c6⟩;exact p17 Qa 14 b8 c4 u6 u5 s ezr erz l u4 x m n b4 t y j;exact p17 Qa 15 c6 u5 u6 v1 s ezr erz l u4 x m n v2 t y j;exact p17 Qa 16 b8 a8 u5 u4 s erz u6 l ut x m n v2 t y j;rcases alignedPay with b4|b4;exact p17 Qa 17 a8 erz u5 u6 s ezr b8 l u4 x m n b4 t y j;exact p17 Qa 18 b4 u6 u5 ezr s erz v1 l ut x m n v2 t y j;rcases alignedPay with b4|b4;exact p17 Qa 19 a8 erz u5 u6 s ezr b8 l u4 x m n b4 t y j;exact p17 Qa 20 b4 u6 v2 u4 s erz v1 l ut x m n u5 t y j;exact p17 Qa 21 a3 ez a6 s re y1 l ut b8 x m n v1 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Qa 22 b8 a3 ez v0 s vr u5 uv l x m n o t y j;exact p17 Qa 23 a3 ez v0 s vr u5 uv l b8 x m n o c1 y j
    ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨l,a5⟩|⟨l,a5,b5⟩;exact p17 Qa 24 u6 ez az v6 s erz v2 v5 a3 x m b3 ezr a5 y j;exact p17 Qa 25 u6 ez az v6 s erz v2 v5 a3 x m b3 ezr b5 y j
  ·rcases h.noGPay with a3|⟨a3,b1⟩|a3
   ·exact vd8 QM 1 h.so v6 u5 az a3 h.b0 u4 v2 j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 QA 0 a3 d
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qa 26 b1 v6 u6 az a3 s v5 erz n u4 av x m a5 o j
   ·rcases h.zeros60 with ⟨d,n⟩|⟨d,n⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩
    ·rcases h.cash67 with l|⟨l,a5⟩
     ·exact vd1 QA 0 d l
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qa 27 n v6 v5 az av s a5 erz d u6 x m o u4 t j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qa 28 a3 v1 ez re y1 s n d ut x m o l t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qa 29 a3 v0 ez vr u5 s n uv d x m o a5 t y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qa 30 b7 erz u4 v2 s v6 v1 d ut x m a5 u6 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qa 31 b7 re v0 erz s l y1 d ut x m o v1 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 0 b7 vr ez erz s v0 ut uv d x m o a5 t y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qb 1 b7 v2 u4 erz s b3 ez d ut x m a5 u6 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 2 b7 a3 ez l s re y1 d ut x m o v1 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 3 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 4 b7 a3 ez l s re y1 d ut x m o v1 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 5 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
  ·rcases h.noGPay with a3|⟨a3,b1⟩|a3
   ·exact vd8 QM 2 h.so v6 u5 az a3 h.b0 u4 v2 j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 QA 0 a3 d
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qb 6 b1 v6 u6 az a3 s v5 n u4 av x m a5 o erz j
   ·rcases h.zeros60 with ⟨d,n⟩|⟨d,n⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩
    ·rcases h.cash67 with l|⟨l,a5⟩
     ·exact vd1 QA 0 d l
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 7 n v6 d az u4 s a5 erz u6 av x m o v5 t j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 8 a3 v1 ez re y1 s n d ut x m o l t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 9 a3 v0 ez vr u5 s n uv d x m o a5 t y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qb 10 b7 erz u4 v2 s v6 v1 d ut x m a5 u6 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 11 b7 re v0 erz s l y1 d ut x m o v1 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 12 b7 vr ez erz s v0 ut uv d x m o a5 t y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qb 13 b7 v2 u4 erz s b3 ez d ut x m a5 u6 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 14 b7 a3 ez l s re y1 d ut x m o v1 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 15 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 16 b7 a3 ez l s re y1 d ut x m o v1 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qb 17 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,b1,b9⟩|⟨a3,b1,b9⟩|⟨a3,b1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3⟩|⟨d,n,b3⟩|⟨d,n⟩;exact p16 Qz 8 ez kwz s v0 uk y2 uv v5 x m b9 kz b3 y j;exact p16 Qz 9 ez kwz s v0 uk y2 uv v5 x m b9 kz b3 y j;exact vd3 Q3 2 a3 d
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3⟩|⟨d,n,b3⟩|⟨d,n⟩;exact p16 Qz 10 ez kwz s v0 uk y2 uv v5 x m b9 kz b3 y j;exact p16 Qz 11 ez kwz s v0 uk y2 uv v5 x m b9 kz b3 y j;exact vd3 Q3 2 a3 d
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3⟩|⟨d,n,b3⟩|⟨d,n⟩;exact vd3 Q3 2 d a3;exact vd3 Q3 2 d a3;exact p16 Qz 12 ez kwz s v0 uk y2 uv v5 x m b1 kz n y a3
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
  have v0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,o⟩|⟨l,o⟩|⟨l,o,d4⟩|⟨l,o,d4⟩|⟨l,o⟩;rcases hf with m|m;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact p17 Qb 18 u1 m ie u9 u4 uk u5 y u3 o s uv jetCost x hg;exact p17 Qb 19 h.so j ie u1 u4 h.b0 m u5 uv y u3 o d u7 jetCost x hg;exact vd3 Q3 3 l j;exact vd3 Q3 4 l j;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact p18 Qc 0 l m ie h.so u1 u4 h.b0 u7 av u5 y un u3 o s jetCost x hg;exact p18 Qc 1 h.so l ie u7 u1 u4 h.b0 av m u5 y un u3 o d jetCost x hg;exact vd3 Q3 3 l j;exact vd3 Q3 4 l j;rcases hf with m|m;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact vd3 Q3 5 l j;exact p17 Qb 20 h.so l u1 u4 h.b0 ie m u5 uv y u3 o d u7 jetCost x hg;exact vd3 Q3 6 l j;exact vd3 Q3 7 l j;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact vd3 Q3 5 l j;exact p18 Qc 2 h.so l ie u7 u1 u4 h.b0 av m u5 y un u3 o d jetCost x hg;exact vd3 Q3 6 l j;exact vd3 Q3 7 l j;rcases hf with m|m;rcases id hp with j|⟨j,s⟩|j;exact vd3 Q3 8 j l;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q3 9 n l;exact vd3 Q3 8 t l;exact p17 Qb 21 u5 h.so m ie u1 u4 h.b0 hg uv y s d4 b5 u7 jetCost x l;exact vd3 Q3 10 j n;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q3 4 n j;exact vd3 Q3 11 t j;exact vd3 Q3 10 n j;exact p17 Qb 22 u5 h.so m ie u1 u4 h.b0 hg uv y u3 d4 t u7 jetCost x j;rcases id hp with j|⟨j,s⟩|j;exact vd3 Q3 8 j l;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q3 9 n l;exact vd3 Q3 8 t l;exact p18 Qc 3 u5 h.so m av ie u1 u4 h.b0 u7 hg y un s d4 b5 jetCost x j;exact vd3 Q3 10 j n;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q3 4 n j;exact vd3 Q3 11 t j;exact vd3 Q3 10 n j;exact p18 Qc 4 v0 m av ie u1 u9 her cm hw y u3 d4 t un jetCost x j;rcases costs53 mix hp with ⟨m,b1⟩|⟨m,b1,b9⟩|⟨m,b1,b9⟩|⟨m,b1⟩;exact vd3 Q3 12 m l;exact vd3 Q3 13 b1 l;exact vd3 Q3 14 m l;exact p18 Qc 5 hw v0 ie av u9 her gr y cm uv u1 u3 d4 b1 jetCost x l;rcases costs53 mix hp with ⟨m,b1⟩|⟨m,b1,b9⟩|⟨m,b1,b9⟩|⟨m,b1⟩;exact vd3 Q3 15 m l;exact vd3 Q3 16 b1 l;exact vd3 Q3 17 m l;exact p18 Qc 6 hw v0 ie av u9 her gr uv cm u1 y u3 o b1 jetCost x l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hi
  have o:=h.pay.pos
  have u1:=h.q.he.1
  have u5:=h.q.ha
  have u6:=h.q.hr
  have v4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u6;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have d : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9⟩:=mixCell
     obtain ⟨a7,b2⟩:=jetCell
     exact p19 Q02 0 hk u1 h.so u5 j v4 h.b0 ie x o av d wax0 wax1 a9 lmu b2 s hg
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2⟩:=mixCell
      obtain ⟨a8,c4⟩:=jetCell
      exact p18 Qc 7 h.so hk x j v4 h.b0 ie o uv d wax0 wax1 b2 lmu u1 c4 s hg
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2⟩:=mixCell
      obtain ⟨a8,c4⟩:=jetCell
      exact vd2 QN 0 a8 a4 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2,d2⟩:=mixCell
     obtain ⟨a7,b2,c1,c5⟩:=jetCell
     exact p19 Q02 1 hk u1 h.so u5 v4 h.b0 ie x o av d wax3 wax0 hg d2 l c5 s wax1
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact p18 Qc 8 h.so hk x v4 h.b0 ie o uv d wax3 wax0 hg c5 m u1 d1 s wax1
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact vd2 QN 1 a4 a8 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2,d2⟩:=mixCell
     obtain ⟨a7,b2,c1,c5⟩:=jetCell
     exact p19 Q02 2 hk u1 h.so u5 wax0 v4 h.b0 ie x o av d hg j d2 lmu c5 s wax3
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact p18 Qc 9 h.so hk x wax0 v4 h.b0 ie o uv d hg j c5 lmu u1 d1 s wax3
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact vd2 QN 2 a4 hg a8
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2⟩:=mixCell
     obtain ⟨a7,b2,c1⟩:=jetCell
     exact p19 Q02 3 hk re h.so uk j g0x0 h.b0 ie x o av d c1 cm c2 lmu u6 s wax2
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2⟩:=mixCell
     obtain ⟨a7,b2,c1⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a8|a8
     ·rcases h.vCases with b4|⟨b4,c6,e2,e7,g5,g6⟩
      ·exact p17 Qb 23 h.q.hK hk u1 b4 g0x0 u6 x o a8 c1 cm c2 wax0 ur s wax2
      ·have vr:=hv b4
       exact p17 Qb 24 h.so hk uv g0x0 h.b0 x ie o b4 a8 c1 cm c2 wax0 rv s wax2
     ·exact p17 Qb 25 h.q.hK hk u1 a8 x g0x0 un ie o d c1 cm c2 wax0 rv wax2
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
   ·rcases nu2 with n|n;rcases nu with l|l;exact p21 QG 0 hk u1 h.so u5 j x h.b0 ie cm o av d y2 u6 y lmu3 l y3 n s g0x0;exact p21 QG 1 cm hk l u5 j h.so h.b0 u1 ie x d y o u6 lmu3 y2 av y3 n s g0x0;rcases nu with l|l;exact p21 QG 2 cm hk n u5 j h.so h.b0 u1 ie x d y2 o lmu3 u6 y av y3 l s g0x0;exact p21 QG 3 cm hk n uk j h.so h.b0 re ie x d y2 o u6 y l av y3 lmu3 s g0x0
   ·rcases nearDiv53 nuq3 with n|⟨n,a4⟩
    ·rcases nu2 with l|l;rcases nu with m|m;exact p21 QG 4 cm hk j u5 l h.so h.b0 u1 ie x d n o lmu2 y y2 m av y3 s g0x0;exact p21 QG 5 cm hk j u5 l h.so h.b0 u1 ie x d y o n lmu2 y2 av y3 m s g0x0;rcases nu with m|m;exact p21 QG 6 cm hk j u5 m h.so h.b0 u1 ie x d y2 o lmu n y av y3 l s g0x0;exact p20 QW 0 h.so hk x j ie h.b0 cm o uv d y2 n y lmu3 m u1 y3 l s g0x0
    ·rcases nu2 with l|l
     ·rcases nu with m|m;exact p21 QG 7 u6 u1 lmu2 u5 l x h.b0 ie cm o av d h.so y y2 m y3 hk s g0x0;exact p21 QG 8 cm u6 m u5 l h.so h.b0 u1 lmu2 x d ie o y y2 av y3 hk s g0x0
     ·rcases nu with m|m
      ·exact p21 QG 9 cm u6 l u5 m h.so h.b0 u1 lmu x d ie o y y2 av y3 hk s g0x0
      ·rcases h.bucket hg with a7|⟨a7,b2⟩|⟨a7,b2⟩|⟨a7,b2⟩
       ·exact vd1 QA 1 a7 g0x0
       ·rcases splitGap53 h.modT (by decide) (0) with a8|a8
        ·rcases h.vCases with b4|⟨b4,c6,e2,e7,g5,g6⟩
         ·exact p20 QW 1 uk n u1 b4 hk u6 x o a8 b2 y2 ur y m y3 l s g0x0
         ·have vr:=hv b4
          exact p20 QW 2 h.so n uv hk h.b0 x ie o b4 a8 b2 y2 rv y m y3 l s g0x0
        ·exact p20 QW 3 h.q.hK n h.q.hs a8 x hk un ie o d b2 y2 rv y m y3 l g0x0
       ·exact p20 QW 4 h.so n x b2 h.b0 u1 ie o ur d hk y2 rv y m y3 l s a7
       ·exact p20 QW 5 h.so n x b2 h.b0 u1 ie o ur d hk y2 rv y m y3 l s a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have u1:=h.q.hv.1
  have u2:=h.q.hL
  have u3:=h.q.hi
  have u6:=h.q.he.1
  have u8:=h.pay.pos
  have v3:=h.q.ha
  have v4:=high.w2
  have v9:=h.q.hv.2
  have y0:=h.q.hc
  have y1:=h.q.hp
  have y4:=h.q.he.2
  have k1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have d : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QM 3 hw j h.b0 v9 u1 h.so v3 wax0 hg
   ·exact vd8 QM 4 u1 v3 v9 wax0 h.b0 hw h.so j hg
   ·obtain ⟨l,s,b9⟩:=mixCell
    obtain ⟨x,t,b3⟩:=jetCell
    exact p18 Qc 10 hw u1 v1 av ie h.so y0 h.b0 v3 hg j u8 wax1 wax2 b9 b3 d wax0
   ·obtain ⟨l,s⟩:=mixCell
    obtain ⟨x,t⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with n|n;rcases splitGap53 y1 (by decide) (57) with a6|a6;rcases step53 k (69) with m|m;exact vd8 QM 5 m j v9 u1 v3 h.so h.b0 hg wax0;exact p18 Qc 11 j la h.pay.pole.1 v3 u8 y0 h.b0 m hg a6 av n u2 wax1 s t d wax0;rcases h.uCases with m|⟨m,b2,c1,c5,d8⟩;rcases h.highCash64 high with ⟨o,c4⟩|o|⟨o,c4,d3,d1⟩|⟨o,c4,d3,d1⟩;exact vd2 QN 3 o m n;exact p18 Qc 12 a6 j u3 o g0x0 wax0 u8 ie n u6 u2 wax1 s m t d cm;exact p18 Qc 13 wax0 c4 h.so ie y0 h.b0 j hg u8 m n u2 wax1 s u6 t d u3;exact vd9 QI 0 v9 j h.so y4 hw h.b0 d3 hg u1 wax0;rcases splitGap53 y1 (by decide) (58) with o|o;rcases step53 r (116) with b4|b4;exact vd9 QI 1 h.so u1 j a6 c1 ie h.b0 wax0 b4 hg;exact p18 Qc 14 hg h.so u1 o u8 y0 h.b0 wax0 c1 b4 j n u2 wax1 s uv t d;exact p17 Qb 26 o cm h.so u6 g0x0 h.b0 wax0 uv u3 u1 n u2 wax1 s u8 t d;rcases splitGap53 y1 (by decide) (57) with a6|a6;rcases step53 k (69) with m|m;exact vd8 QM 6 j u1 v3 h.b0 hg v9 m h.so wax0;exact p18 Qc 15 j v1 av v3 n y0 h.b0 un hg a6 la u8 u2 wax1 s t m wax0;rcases step53 k (70) with m|m;exact p17 Qb 27 a6 v1 ie h.so m g0x0 n u1 un u8 u2 wax1 s h.b0 t cm wax0;rcases h.vCases with o|⟨o,c4,d3,d1,e3,g1⟩;exact p17 Qb 28 n a6 u3 wax0 g0x0 o u8 v1 un u6 u2 wax1 s m t cm;exact vd2 QN 4 n e3 un
   ·obtain ⟨l,s,b9,c0⟩:=mixCell
    obtain ⟨x,t,b3,b7⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with n|n;rcases step53 r (102) with a6|a6;rcases splitGap53 y1 (by decide) (50) with m|m;exact vd9 QI 2 h.b0 j v9 u1 v3 h.so m hg y4 wax0;exact vd9 QI 3 a6 m j h.b0 v3 u1 h.so hg ie wax0;rcases h.uCases with m|⟨m,b2,c1,c5,d8⟩;rcases h.vCases with o|⟨o,c4,d3,d1,e3,g1⟩;rcases splitGap53 y1 (by decide) (51) with b4|b4;exact p17 Qb 29 u3 u8 h.so m cm g0x0 h.b0 o b4 a6 n wax1 wax3 c0 b7 d wax0;exact p17 Qb 30 cm b4 u8 m u3 g0x0 h.b0 o u6 n wax1 wax3 c0 h.so b7 d wax0;rcases splitGap53 y1 (by decide) (51) with b4|b4;exact vd6 Q03 0 y4 c4 b4 d1 hg j wax0;exact p18 Qc 16 j k1 b4 uv u3 g0x0 o ie cm n wax1 wax3 c0 c4 b7 d wax0;rcases step53 k (77) with o|o;rcases step53 e (0) with b4|b4;exact vd9 QI 4 h.so u1 hg o b4 h.b0 c1 j ie wax0;rcases splitGap53 y1 (by decide) (51) with c3|c3;exact vd9 QI 5 h.so c3 u1 y4 hg h.b0 c1 j v9 wax0;exact p17 Qb 31 h.so cm b4 um o u8 g0x0 h.b0 c3 uv n wax1 wax3 c0 b7 d wax0;rcases h.fix with b4|⟨b4,c6,e2⟩;exact vd1 QA 0 b2 b4;exact p18 Qc 17 e2 u3 o m v1 j g0x0 ie uv av wax1 wax3 c0 cm b7 n wax0;rcases step53 r (102) with a6|a6;rcases splitGap53 y1 (by decide) (50) with m|m;exact vd9 QI 6 h.b0 j v9 v3 h.so hg y4 m u1 wax0;exact vd9 QI 7 a6 m j h.b0 v3 u1 hg ie h.so wax0;rcases h.vCases with m|⟨m,b2,c1,c5,d8,e9⟩;rcases splitGap53 y1 (by decide) (51) with o|o;exact p17 QO 0 u3 u8 un h.so v1 g0x0 h.b0 m o n a6 wax1 wax3 c0 b7 cm wax0;exact p17 QO 1 cm o u8 un u3 g0x0 h.b0 m v1 n u6 wax1 wax3 c0 h.so b7 wax0;exact vd2 QN 5 un n d8
   ·obtain ⟨l,s,b9⟩:=mixCell
    obtain ⟨x,t,b3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with n|n;rcases step53 r (89) with a6|a6;exact p18 Qc 18 u1 h.so a6 v3 j y0 h.b0 u8 hg ie av n u2 wax2 b9 b3 d wax0;rcases h.uCases with m|⟨m,b2,c1,c5,d8⟩;rcases h.vCases with o|⟨o,c4,d3,d1,e3,g1⟩;rcases step53 k (83) with b4|b4;exact p17 QO 2 ie u8 u1 b4 g0x0 h.b0 cm a6 h.so m n u2 wax2 b9 b3 d wax0;exact p17 QO 3 u6 u3 a6 m g0x0 o cm u8 b4 n u2 wax2 b9 b3 d wax0;exact p18 Qc 19 ie j u3 h.so c4 u8 y0 o h.b0 hg m n u2 wax2 b9 b3 d wax0;rcases step53 r (91) with o|o;exact p18 Qc 20 j h.so c1 u1 y0 o ie hg h.b0 um n u2 wax2 b9 u8 b3 d wax0;exact p17 QO 4 o u1 h.so uv g0x0 cm u3 u6 h.b0 n u2 wax2 b9 u8 b3 d wax0;rcases step53 r (89) with a6|a6;exact p18 Qc 21 u1 h.so v1 v3 j y0 h.b0 u8 hg n un ie u2 wax2 b9 b3 a6 wax0;rcases h.vCases with m|⟨m,b2,c1,c5,d8,e9⟩;rcases step53 k (83) with o|o;exact p17 QO 5 ie n v1 o g0x0 h.b0 cm a6 h.so un u8 u2 wax2 b9 b3 u1 wax0;exact p17 QO 6 v1 u3 a6 o g0x0 m cm n un u8 u2 wax2 b9 b3 u6 wax0;exact vd2 QN 6 n un d8
   ·rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b9,c0⟩|⟨l,s,b9,c0⟩|⟨l,s,b9,c0,c9⟩|⟨l,s,b9,c0,c9⟩
    ·rcases h.cash67 with x|⟨x,t⟩
     ·exact vd1 QA 0 l x
     ·obtain ⟨n,a5,b5,_⟩:=mixCell
      obtain ⟨a6,a9,c2,_⟩:=jetCell
      exact p18 Qc 22 s cm j ie v1 g0x0 lm t v4 u6 av wax1 wax2 b5 c2 u3 wax0
    ·obtain ⟨x,t,b3,_⟩:=mixCell
     obtain ⟨n,a5,b5,_⟩:=jetCell
     rcases splitGap53 y1 (by decide) (42) with a6|a6;rcases step53 p (373) with m|m;exact vd9 QI 8 c0 u1 v9 s m j g0x0 y4 a6 wax0;exact p18 Qc 23 av b9 a6 v3 j y0 hg m v9 l u1 wax1 wax2 b3 b5 d wax0;rcases h.vCases with m|⟨m,b2,c1,c5,d8,e9⟩;rcases step53 p (399) with o|o;exact p18 Qc 24 c0 j m o ie g0x0 s cm l ut wax1 wax2 b3 a6 b5 d wax0;exact p18 Qc 25 j u6 m a6 g0x0 cm o u3 l ut wax1 wax2 b3 s b5 d wax0;exact p18 Qc 26 c0 j v4 m u3 g0x0 ie cm uv l wax1 wax2 b3 b2 b5 d wax0
    ·rcases h.vCases with x|⟨x,t,b3,b7,c7,e6⟩
     ·obtain ⟨n,a5,b5,_⟩:=mixCell
      obtain ⟨a6,a9,c2,_⟩:=jetCell
      exact p18 Qc 27 c0 cm v3 lm g0x0 u3 s x l ut wax1 wax2 b5 j c2 d wax0
     ·exact vd6 Q03 1 u3 b9 v4 y4 x t
    ·obtain ⟨x,t,b3,_⟩:=mixCell
     obtain ⟨n,a5,b5,_⟩:=jetCell
     exact p18 Qc 28 c0 u1 cm j lm s g0x0 u6 l ut wax1 wax2 b3 ie b5 d wax0
    ·obtain ⟨x,t,b3,_⟩:=mixCell
     obtain ⟨n,a5,b5,_⟩:=jetCell
     exact p18 Qc 29 c0 u6 u1 s j g0x0 cm lm l ut wax1 wax2 b3 ie b5 d wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b9,c0⟩|⟨l,s,b9,c0⟩|⟨l,s,b9,c0,c9⟩|⟨l,s,b9,c0,c9⟩
     ·rcases h.cash67 with x|⟨x,t⟩
      ·exact vd1 QA 0 l x
      ·obtain ⟨n,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qc 30 s cm j ie v1 g0x0 lm t v4 u6 av u2 y7 a5 a9 u3 wax0
     ·obtain ⟨x,t⟩:=mixCell
      obtain ⟨n,a5⟩:=jetCell
      exact p18 Qc 31 c0 j u3 s u6 g0x0 cm u1 l ut u2 y7 t v4 a5 d wax0
     ·rcases h.vCases with x|⟨x,t,b3,b7,c7,e6⟩
      ·obtain ⟨n,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qv 0 c0 cm v3 lm g0x0 u3 s x l ut u2 y7 a5 j a9 d wax0
      ·exact vd6 Q03 1 u3 b9 v4 y4 x t
     ·obtain ⟨x,t⟩:=mixCell
      obtain ⟨n,a5⟩:=jetCell
      exact p18 Qv 1 c0 u1 u6 j lm g0x0 s cm l ut u2 y7 t ie a5 d wax0
     ·obtain ⟨x,t⟩:=mixCell
      obtain ⟨n,a5⟩:=jetCell
      exact p18 Qv 2 c0 u1 cm s u6 g0x0 j lm l ut u2 y7 t ie a5 d wax0
    ·rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b9,c0⟩|⟨l,s,b9,c0⟩|⟨l,s,b9,c0,c9⟩|⟨l,s,b9,c0,c9⟩
     ·rcases h.cash67 with x|⟨x,t⟩
      ·exact vd1 QA 0 l x
      ·obtain ⟨n,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qv 3 s cm u6 ie j g0x0 v1 t v4 lm av u2 wax1 a5 a9 u3 ge8
     ·obtain ⟨x,t⟩:=mixCell
      obtain ⟨n,a5⟩:=jetCell
      exact p18 Qv 4 c0 j u1 s u6 g0x0 cm u3 v4 l ut u2 wax1 t a5 d ge8
     ·rcases h.vCases with x|⟨x,t,b3,b7,c7,e6⟩
      ·obtain ⟨n,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qv 5 c0 u3 cm v3 g0x0 lm s x l ut u2 wax1 a5 j a9 d ge8
      ·exact vd6 Q03 2 v4 b9 u3 y4 x t
     ·obtain ⟨x,t⟩:=mixCell
      obtain ⟨n,a5⟩:=jetCell
      exact p18 Qv 6 c0 lm u6 j s g0x0 u1 cm l ut u2 wax1 t ie a5 d ge8
     ·obtain ⟨x,t⟩:=mixCell
      obtain ⟨n,a5⟩:=jetCell
      exact p18 Qv 7 c0 u1 cm s u6 g0x0 j lm l ut u2 wax1 t ie a5 d ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with l|⟨l,s⟩|l;exact p18 Qv 8 av j u6 g0x1 u3 l h.b0 ie h.so u8 v1 un u2 y y2 y3 d g0x0;exact p18 Qv 9 h.so u3 av g0x1 j u6 h.b0 u8 g0x0 ie v1 un s y y2 y3 d l;rcases h.mains60 high with ⟨x,t⟩|⟨x,t,b3,b7⟩|⟨x,t,b3,b7⟩|⟨x,t,b3,b7,c7⟩|⟨x,t,b3,b7,c7⟩;exact p18 Qv 10 t g0x1 u3 k1 u6 lm v4 ie g0x0 v1 av u2 y y2 y3 j l;exact p18 Qv 11 b7 u3 g0x1 u6 j t g0x0 u1 x ut u2 y y2 v4 y3 d l;exact p18 Qv 12 b7 g0x1 g0x0 high.w5 v4 u3 ie y4 x ut u2 y y2 j y3 d l;exact p18 Qv 13 b7 lm u1 j t g0x0 g0x1 ie u6 x ut u2 y y2 y3 d l;exact p18 Qv 14 b7 g0x1 u6 t ie j g0x0 u1 lm x ut u2 y y2 y3 d l
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with l|⟨l,s,b9⟩|l;exact p18 Qv 15 av g0x1 u6 l u3 j h.b0 ie h.so u8 v1 un u2 y y2 y3 d g0x0;exact p18 Qv 16 u8 g0x1 u3 av u6 j v4 h.b0 u1 g0x0 v1 h.so s y y2 y3 d v3;exact p18 Qv 17 l g0x0 u3 lm ie j k1 u6 cm v4 av v1 u2 y y2 y3 d
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qv 18 av j u6 v4 g0x1 lm h.b0 u3 h.so u8 v1 un u2 y y2 y3 d g0x0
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
theorem G128Boost73psiex301a0n0LowY1J64:JRulesB72 .e .psi 128 ⟨9490926361675367502140083632811520,9490926361675367502140083632811520,-18245848939507835579716766270832640,2178665367326306278075682890225472,6944259102427611511782700245190848,-9122924469753917789858383135416320,-1569080899166754918322572353671360,0,422560847888099814790037975212559,18245848939507835579716766270832640,215350470252353259217115888779264,-2687589101630428296730063945759744,-3899710055687003787020698724944994,0,377819481908413767489093260497742,0,60495497925550440776086048868366⟩ 210783731015037407252384941812742 144817565158292576641310398065570:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have u4:=h.q.he.1
  have u5:=h.q.hv.2
  have u7:=h.q.hr
  have v0:=h.q.hi
  have v2:=h.limit
  have v6:=hz.hw
  have v8:=h.q.hv.1
  have y1:=h.q.he.2
  have y2:=h.pay.pos
  have y4:=hz.hv
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,m,d4,e0⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,b1,b9,c0⟩|⟨a3,b1,b9,c0,c9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3,b7⟩|⟨d,n,b3,b7,c7⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 QB 0 j erz ezr s v0 y2 l m e0 c0 b7 y;exact p16 QB 1 j erz ezr s v0 y2 v4 un m e0 c0 b7 l;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 QB 2 j erz ezr s v0 y2 l m e0 c0 c7 y;exact p16 QB 3 j erz ezr s v0 y2 v4 un l m e0 c0 c7
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3,b7⟩|⟨d,n,b3,b7,c7⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 QB 4 j erz ezr s v0 y2 l m e0 c9 b7 y;exact p16 QB 5 j erz ezr s v0 y2 v4 un l m e0 c9 b7;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 QB 6 j erz ezr s v0 y2 l m e0 c9 c7 y;exact p16 QB 7 j erz ezr s v0 y2 v4 un l m e0 c9 c7
  ·rcases h.noGPay with a3|⟨a3,b1⟩|a3
   ·exact vd8 Q00 0 v6 u4 az a3 h.b0 v8 u5 h.so j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 Qx 0 a3 d
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩|⟨l,a5,b5⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;exact p17 Qd 0 b1 v6 u7 az a3 s v4 erz n u4 av x m a5 o j;exact p17 Qd 1 v6 u7 az a3 s v4 erz n u4 av b1 x m a5 c2 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;exact p17 Qd 2 v6 u7 az a3 s v4 erz n u4 av b1 x m b5 o j;exact p17 Qd 3 v6 u7 az a3 s v4 erz n u4 av b1 x m b5 c2 j
   ·have mixZ:=pickZero73_1 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d,n⟩|⟨d,n,b3⟩
    ·rcases h.zeros60 with ⟨l,a5⟩|⟨l,a5⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩|⟨l,a5,b5,b8⟩
     ·rcases h.cash67 with a6|⟨a6,o⟩
      ·exact vd1 Qx 0 l a6
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Qd 4 a5 v6 l az av s o erz u4 u7 x m n v4 t j;exact p17 Qd 5 v6 l az av s o erz u4 u7 a5 x m n v4 c1 j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Qd 6 a3 v2 ez re y1 s a5 l ut x m n a6 t y j;exact p17 Qd 7 v2 ez re y1 s a5 l ut a3 x m n a6 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Qd 8 a3 vr ez u5 s v0 a5 uv l x m n o t y j;exact p17 Qd 9 vr ez u5 s v0 a5 uv l a3 x m n o c1 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;rcases h.zero67plus with a7|a7|a7|a7|⟨a7,t⟩|a7|a7|a7;exact vd1 Qx 0 a7 l;exact vd3 Q2 0 a7 a5;exact p17 Qd 10 b8 ezr u4 erz s v6 b5 l un x m n a7 o y j;exact p17 Qd 11 a7 erz u5 s v6 u7 u4 l ut x m n v2 o y j;exact p17 Qd 12 a7 erz u5 s l v2 t ezr un x m n u4 o y j;exact p17 Qd 13 a7 ut v8 ezr b5 s erz u4 l x m n u5 o y j;exact p17 Qd 14 a7 u5 un s u4 v8 erz ezr l x m n v2 o y j;exact p17 Qd 15 a7 u5 v2 erz v8 s u4 un l x m n ezr o y j;exact p17 Qd 16 erz u4 u5 s v6 v2 l ut b8 x m n u7 c2 y j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;rcases h.zero66 with a8|a8|a8|a8;exact vd1 Qx 0 a8 l;exact vd3 Q2 1 a5 a8;rcases h.alignedZero73 l a5 with ⟨b4,alignedPay⟩|⟨⟨b4,c6⟩,alignedPay⟩|⟨b4,alignedPay⟩|⟨b4,alignedPay⟩|⟨b4,alignedPay⟩;rcases alignedPay with c3|c3;exact p17 Qd 17 b8 u7 u4 erz s ezr b4 l v8 x m n c3 t y j;exact p17 Qd 18 c3 v8 u4 u7 erz s v2 l ut x m n u5 t y j;rcases alignedPay with c3|⟨c3,d5⟩;exact p17 Qd 19 b8 c6 u4 u7 s ezr erz l un x m n c3 t y j;exact p17 Qd 20 v2 d5 u7 u5 s ezr erz l ut x m n u4 t y j;exact p17 Qd 21 b8 b4 u4 s ezr u7 erz l un x m n u5 t y j;rcases alignedPay with c3|c3;exact p17 Qd 22 b4 u7 u4 erz s ezr b8 l un x m n c3 t y j;exact p17 Qd 23 c3 erz u5 s ezr v2 u4 l ut x m n u7 t y j;rcases alignedPay with c3|c3;exact p17 Qd 24 b4 u7 b8 u4 s ezr erz l un x m n c3 t y j;exact p17 Qd 25 c3 u4 v2 erz s ezr u5 l ut x m n u7 t y j;exact p17 Qd 26 b8 a8 y1 erz s a6 v0 l ut x m n re t y j;exact p17 Qd 27 re v0 erz s a6 y1 l ut b8 x m n v2 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Qd 28 b8 vr ez erz s v0 u5 uv l x m n o t y j;exact p17 Qd 29 vr ez erz s v0 u5 uv l b8 x m n o c1 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩|⟨a6,o,c2⟩;exact p17 Qd 30 b8 u5 ezr erz s b5 l ut x m n v8 o y j;exact p17 Qd 31 u5 ezr erz s b5 l ut b8 x m n v8 c2 y j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;rcases h.alignedZero73 l a5 with ⟨a8,alignedPay⟩|⟨⟨a8,c4⟩,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Qe 0 b8 l ezr u4 s v6 a8 u7 erz x m n b4 t y j;exact p17 Qe 1 v2 b4 u7 v8 u4 s u5 l ut x m n erz t y j;rcases alignedPay with b4|⟨b4,c6⟩;exact p17 Qe 2 c4 erz a8 u4 s u7 ezr l un x m n b4 t y j;exact p17 Qe 3 c6 erz u7 u4 s v2 ezr l v8 x m n u5 t y j;exact p17 Qe 4 b8 a8 u4 a6 s erz u7 l ut x m n u5 t y j;rcases alignedPay with b4|b4;exact p17 Qe 5 a8 u7 u4 erz s ezr b8 l un x m n b4 t y j;exact p17 Qe 6 b4 u7 a6 u5 s erz v2 l ut x m n u4 t y j;rcases alignedPay with b4|b4;exact p17 Qe 7 a8 u7 u4 erz s ezr b8 l un x m n b4 t y j;exact p17 Qe 8 b4 u7 a6 erz s v2 u5 l ut x m n u4 t y j;exact p17 Qe 9 a3 ez a6 s re y1 l ut b8 x m n v2 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;rcases h.zero67 with a8|a8|a8|⟨a8,c4⟩|a8|a8|a8;exact vd1 Qx 0 a8 l;exact vd3 Q2 0 a8 a5;exact p17 Qe 10 b8 v0 a6 ezr s vr a8 un l x m n o t y j;exact p17 Qe 11 b8 c4 vr ez s v0 u4 uv l x m n o t y j;exact p17 Qe 12 b8 a8 ez vr s v0 u5 uv l x m n o t y j;exact p17 Qe 13 a8 vr ez u5 s v0 b8 uv l x m n o t y j;exact p17 Qe 14 a8 vr ez u5 s v0 b8 uv l x m n o t y j;exact p17 Qe 15 a3 ez v0 s vr u5 uv l b8 x m n o c1 y j
     ·rcases h.vCases with a6|⟨a6,o,c2,d2,d7,e1⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;rcases h.alignedZero73 l a5 with ⟨a8,alignedPay⟩|⟨⟨a8,c4⟩,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Qe 16 b8 l ezr v6 s b4 a8 u7 u4 x m n erz t y j;exact p17 Qe 17 v2 b4 ez v8 u4 s u7 l ut x m n erz t y j;rcases alignedPay with b4|⟨b4,c6⟩;exact p17 Qe 18 b8 c4 u7 u4 s ezr erz l un x m n b4 t y j;exact p17 Qe 19 c6 u4 u7 v2 s ezr erz l v8 x m n u5 t y j;exact p17 Qe 20 b8 a8 u4 a6 s erz u7 l ut x m n u5 t y j;rcases alignedPay with b4|b4;exact p17 Qe 21 a8 erz u4 u7 s ezr b8 l un x m n b4 t y j;exact p17 Qe 22 b4 u7 u4 a6 s erz v2 l ut x m n u5 t y j;rcases alignedPay with b4|b4;exact p17 Qe 23 a8 erz u4 u7 s ezr b8 l un x m n b4 t y j;exact p17 Qe 24 b4 u7 u5 a6 s erz v2 l ut x m n u4 t y j;exact p17 Qe 25 a3 ez a6 s re y1 l ut b8 x m n v2 c1 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a6
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩|⟨a7,t,c1⟩;exact p17 Qe 26 b8 a3 ez v0 s vr u5 uv l x m n o t y j;exact p17 Qe 27 a3 ez v0 s vr u5 uv l b8 x m n o c1 y j
    ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨l,a5⟩|⟨l,a5,b5⟩;exact p17 Qe 28 u7 v8 az h.q.ha s erz u5 v4 a3 x m b3 ezr a5 y j;exact p17 Qe 29 u7 v8 az h.q.ha s erz u5 v4 a3 x m b3 ezr b5 y j
  ·rcases h.noGPay with a3|⟨a3,b1⟩|a3
   ·exact vd8 Q00 1 h.so v6 u4 az a3 h.b0 v8 u5 j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 Qx 0 a3 d
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qe 30 b1 v6 u7 az a3 s v4 erz n u4 av x m a5 o j
   ·rcases h.zeros60 with ⟨d,n⟩|⟨d,n⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩
    ·rcases h.cash67 with l|⟨l,a5⟩
     ·exact vd1 Qx 0 d l
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qe 31 n v6 v4 az av s a5 erz d u7 x m o u4 t j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 0 a3 v2 ez re y1 s n d ut x m o l t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 1 a3 v0 ez vr u5 s n uv d x m o a5 t y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qf 2 b7 erz u4 u5 s v6 v2 d ut x m a5 u7 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 3 b7 re v0 erz s l y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 4 b7 vr ez erz s v0 u5 uv d x m o a5 t y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qf 5 b7 u5 ezr erz s b3 d ut x m a5 v8 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 6 b7 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 7 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 8 b7 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 9 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
  ·rcases h.noGPay with a3|⟨a3,b1⟩|a3
   ·exact vd8 Q00 2 h.so v6 u4 az a3 h.b0 v8 u5 j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 Qx 0 a3 d
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qf 10 b1 v6 u7 az a3 s v4 n u4 av x m a5 o erz j
   ·rcases h.zeros60 with ⟨d,n⟩|⟨d,n⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩|⟨d,n,b3,b7⟩
    ·rcases h.cash67 with l|⟨l,a5⟩
     ·exact vd1 Qx 0 d l
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 11 n v6 d az u4 s a5 erz u7 av x m o v4 t j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 12 a3 v2 ez re y1 s n d ut x m o l t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 13 a3 v0 ez vr u5 s n uv d x m o a5 t y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qf 14 b7 erz u4 u5 s v6 v2 d ut x m a5 u7 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 15 b7 re v0 erz s l y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 16 b7 vr ez erz s v0 u5 uv d x m o a5 t y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,a5⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,o⟩
      ·exact p17 Qf 17 b7 u5 ezr erz s b3 d ut x m a5 v8 o y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 18 b7 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 19 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
    ·rcases h.vCases with l|⟨l,a5,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 20 b7 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,t⟩
       ·exact p17 Qf 21 b7 a3 ez v0 s vr u5 uv d x m o a5 t y j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,b1,b9⟩|⟨a3,b1,b9⟩|⟨a3,b1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3⟩|⟨d,n,b3⟩|⟨d,n⟩;exact p16 QB 8 ez kwz s v0 kz y2 uv v4 x m b9 uk b3 y j;exact p16 QB 9 ez kwz s v0 kz y2 uv v4 x m b9 uk b3 y j;exact vd3 Q2 2 a3 d
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3⟩|⟨d,n,b3⟩|⟨d,n⟩;exact p16 QB 10 ez kwz s v0 kz y2 uv v4 x m b9 uk b3 y j;exact p16 QB 11 ez kwz s v0 kz y2 uv v4 x m b9 uk b3 y j;exact vd3 Q2 2 a3 d
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b3⟩|⟨d,n,b3⟩|⟨d,n⟩;exact vd3 Q2 2 d a3;exact vd3 Q2 2 d a3;exact p16 QB 12 ez kwz s v0 kz y2 uv v4 x m b1 uk n y a3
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
  have v0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,o⟩|⟨l,o⟩|⟨l,o,d4⟩|⟨l,o,d4⟩|⟨l,o⟩;rcases hf with m|m;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact p17 Qf 22 u1 m ie u9 u4 uk u5 y u3 o s uv jetCost x hg;exact p17 Qf 23 h.so j ie u1 u4 h.b0 m u5 uv y u3 o d u7 jetCost x hg;exact vd3 Q2 3 l j;exact vd3 Q2 4 l j;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact p18 Qg 0 l m ie h.so u1 u4 h.b0 u7 av u5 y un u3 o s jetCost x hg;exact p18 Qg 1 h.so l ie u7 u1 u4 h.b0 av m u5 y un u3 o d jetCost x hg;exact vd3 Q2 3 l j;exact vd3 Q2 4 l j;rcases hf with m|m;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact vd3 Q2 5 l j;exact p17 Qf 24 h.so l u1 u4 h.b0 ie m u5 uv y u3 o d u7 jetCost x hg;exact vd3 Q2 6 l j;exact vd3 Q2 7 l j;rcases costs53 mix hp with ⟨j,s⟩|⟨j,s,d⟩|⟨j,s,d⟩|⟨j,s⟩;exact vd3 Q2 5 l j;exact p18 Qg 2 h.so l ie u7 u1 u4 h.b0 av m u5 y un u3 o d jetCost x hg;exact vd3 Q2 6 l j;exact vd3 Q2 7 l j;rcases hf with m|m;rcases id hp with j|⟨j,s⟩|j;exact vd3 Q2 8 j l;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q2 9 n l;exact vd3 Q2 8 t l;exact p17 Qf 25 u5 h.so m ie u1 u4 h.b0 hg uv y s d4 b5 u7 jetCost x l;exact vd3 Q2 10 j n;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q2 4 n j;exact vd3 Q2 11 t j;exact vd3 Q2 10 n j;exact p17 Qf 26 u5 h.so m ie u1 u4 h.b0 hg uv y u3 d4 t u7 jetCost x j;rcases id hp with j|⟨j,s⟩|j;exact vd3 Q2 8 j l;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q2 9 n l;exact vd3 Q2 8 t l;exact p18 Qg 3 u5 h.so m av ie u1 u4 h.b0 u7 hg y un s d4 b5 jetCost x j;exact vd3 Q2 10 j n;rcases costs53 mix hp with ⟨n,t⟩|⟨n,t,b5⟩|⟨n,t,b5⟩|⟨n,t⟩;exact vd3 Q2 4 n j;exact vd3 Q2 11 t j;exact vd3 Q2 10 n j;exact p18 Qg 4 v0 m av ie u1 u9 her cm hw y u3 d4 t un jetCost x j;rcases costs53 mix hp with ⟨m,b1⟩|⟨m,b1,b9⟩|⟨m,b1,b9⟩|⟨m,b1⟩;exact vd3 Q2 12 m l;exact vd3 Q2 13 b1 l;exact vd3 Q2 14 m l;exact p18 Qg 5 hw v0 ie av u9 her gr y cm uv u1 u3 d4 b1 jetCost x l;rcases costs53 mix hp with ⟨m,b1⟩|⟨m,b1,b9⟩|⟨m,b1,b9⟩|⟨m,b1⟩;exact vd3 Q2 15 m l;exact vd3 Q2 16 b1 l;exact vd3 Q2 17 m l;exact p18 Qg 6 hw v0 ie av u9 her gr uv cm u1 y u3 o b1 jetCost x l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have u3:=h.q.he.1
  have u5:=h.q.ha
  have u8:=h.q.hr
  have v4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u8;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have o : 0 ≤ max (T-2) 0:=le_max_right _ _
  have d : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9⟩:=mixCell
     obtain ⟨a7,b2⟩:=jetCell
     exact p19 Q04 0 hk u3 h.so u5 j v4 h.b0 ie s x av d wax0 wax1 a9 lmu b2 o hg
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2⟩:=mixCell
      obtain ⟨a8,c4⟩:=jetCell
      exact p18 Qg 7 h.so hk s j v4 h.b0 ie x uv d wax0 wax1 b2 lmu u3 c4 o hg
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2⟩:=mixCell
      obtain ⟨a8,c4⟩:=jetCell
      exact vd2 QP 0 a8 a4 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2,d2⟩:=mixCell
     obtain ⟨a7,b2,c1,c5⟩:=jetCell
     exact p19 Q04 1 hk u3 h.so u5 v4 h.b0 ie s x av d wax3 wax0 hg d2 l c5 o wax1
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact p18 Qg 8 h.so hk s v4 h.b0 ie x uv d wax3 wax0 hg c5 m u3 d1 o wax1
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact vd2 QP 1 a4 a8 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2,d2⟩:=mixCell
     obtain ⟨a7,b2,c1,c5⟩:=jetCell
     exact p19 Q04 2 hk u3 h.so u5 wax0 v4 h.b0 ie s x av d hg j d2 lmu c5 o wax3
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact p18 Qg 9 h.so hk s wax0 v4 h.b0 ie x uv d hg j c5 lmu u3 d1 o wax3
     ·have l:=j
      have m:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact vd2 QP 2 a4 hg a8
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2⟩:=mixCell
     obtain ⟨a7,b2,c1⟩:=jetCell
     exact p19 Q04 3 hk re h.so uk j g0x0 h.b0 ie s x av d c1 cm c2 lmu u8 o wax2
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c2⟩:=mixCell
     obtain ⟨a7,b2,c1⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a8|a8
     ·rcases h.vCases with b4|⟨b4,c6,e2,e7,g5,g6⟩
      ·exact p17 Qf 27 h.q.hK hk u3 b4 g0x0 s x a8 c1 cm c2 wax0 ur o wax2
      ·have vr:=hv b4
       exact p17 Qf 28 h.so hk uv g0x0 h.b0 s ie x b4 a8 c1 cm c2 wax0 rv o wax2
     ·exact p17 Qf 29 h.q.hK hk u3 a8 s g0x0 un ie x d c1 cm c2 wax0 rv wax2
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
   ·rcases nu2 with n|n;rcases nu with l|l;exact p21 QH 0 hk u3 h.so u5 j s h.b0 ie cm x av d y2 u8 y lmu3 l y3 n o g0x0;exact p21 QH 1 cm hk l u5 j h.so h.b0 u3 ie s d y x u8 lmu3 y2 av y3 n o g0x0;rcases nu with l|l;exact p21 QH 2 cm hk n u5 j h.so h.b0 u3 ie s d y2 x lmu3 u8 y av y3 l o g0x0;exact p21 QH 3 cm hk n uk j h.so h.b0 re ie s d y2 x u8 y l av y3 lmu3 o g0x0
   ·rcases nearDiv53 nuq3 with n|⟨n,a4⟩
    ·rcases nu2 with l|l;rcases nu with m|m;exact p21 QH 4 cm hk j u5 l h.so h.b0 u3 ie s d n x lmu2 y y2 m av y3 o g0x0;exact p21 QH 5 cm hk j u5 l h.so h.b0 u3 ie s d y x n lmu2 y2 av y3 m o g0x0;rcases nu with m|m;exact p21 QH 6 cm hk j u5 m h.so h.b0 u3 ie s d y2 x lmu n y av y3 l o g0x0;exact p20 QQ 0 h.so hk s j ie h.b0 cm x uv d y2 n y lmu3 m u3 y3 l o g0x0
    ·rcases nu2 with l|l
     ·rcases nu with m|m;exact p21 QH 7 u8 u3 lmu2 u5 l s h.b0 ie cm x av d h.so y y2 m y3 hk o g0x0;exact p21 QH 8 cm u8 m u5 l h.so h.b0 u3 lmu2 s d ie x y y2 av y3 hk o g0x0
     ·rcases nu with m|m
      ·exact p21 QH 9 cm u8 l u5 m h.so h.b0 u3 lmu s d ie x y y2 av y3 hk o g0x0
      ·rcases h.bucket hg with a7|⟨a7,b2⟩|⟨a7,b2⟩|⟨a7,b2⟩
       ·exact vd1 Qx 1 a7 g0x0
       ·rcases splitGap53 h.modT (by decide) (0) with a8|a8
        ·rcases h.vCases with b4|⟨b4,c6,e2,e7,g5,g6⟩
         ·exact p20 QQ 1 uk n u3 b4 hk u8 s x a8 b2 y2 ur y m y3 l o g0x0
         ·have vr:=hv b4
          exact p20 QQ 2 h.so n uv hk h.b0 s ie x b4 a8 b2 y2 rv y m y3 l o g0x0
        ·exact p20 QQ 3 h.q.hK n h.q.hs a8 s hk un ie x d b2 y2 rv y m y3 l g0x0
       ·rcases splitGap53 h.modT (by decide) (0) with a8|a8;exact p20 QQ 4 h.so n s b2 h.b0 ie x ur a8 hk y2 rv y m uv y3 l o a7;exact p20 QQ 5 h.q.hK n h.q.hs a8 s b2 un ie x d hk y2 rv y m y3 l a7
       ·exact p20 QQ 6 h.so n s b2 h.b0 u3 ie x ur d hk y2 rv y m y3 l o a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have x:=h.q.hi
  have u3:=h.q.hL
  have u4:=h.q.he.1
  have u7:=h.pay.pos
  have v2:=h.q.hv.1
  have v3:=h.q.ha
  have v4:=high.w2
  have v8:=h.q.hp
  have y4:=h.q.hc
  have y5:=h.q.he.2
  have y8:=h.q.hv.2
  have k3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have o : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q00 3 hw m h.b0 y8 v2 h.so v3 wax0 hg
   ·exact vd8 Q00 4 v2 v3 y8 wax0 h.b0 hw h.so m hg
   ·obtain ⟨j,n,b9⟩:=mixCell
    obtain ⟨d,s,b3⟩:=jetCell
    exact p18 Qg 10 hw v2 v0 av ie h.so y4 h.b0 v3 hg m u7 wax1 wax2 b9 b3 o wax0
   ·obtain ⟨j,n⟩:=mixCell
    obtain ⟨d,s⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases splitGap53 v8 (by decide) (57) with a6|a6;exact p18 Qg 11 a6 m ie h.b0 h.so y4 v3 av hg u7 v2 l u3 wax1 n s o wax0;rcases h.uCases with a7|⟨a7,b2,c1,c5,d8⟩;rcases h.highCash64 high with ⟨t,c4⟩|t|⟨t,c4,d3,d1⟩|⟨t,c4,d3,d1⟩;exact vd2 QP 3 t a7 l;exact p18 Qg 12 a6 m x t g0x0 wax0 u7 ie l u4 u3 wax1 n a7 s o cm;exact p18 Qg 13 wax0 c4 h.so ie y4 h.b0 m hg u7 a7 l u3 wax1 n u4 s o x;exact vd9 QR 0 y8 m h.so y5 hw h.b0 d3 hg v2 wax0;rcases splitGap53 v8 (by decide) (58) with t|t;exact p18 Qg 14 hg m t c1 uv y4 h.b0 wax0 h.so ie v2 l u3 wax1 n u7 s o;exact p17 Qf 30 t cm h.so u4 g0x0 h.b0 wax0 uv x b2 l u3 wax1 n u7 s o;rcases splitGap53 v8 (by decide) (57) with a6|a6;exact p18 Qg 15 l m v0 h.b0 h.so y4 v3 un hg u7 ie a6 u3 wax1 n s av wax0;rcases step53 k (70) with a7|a7;exact p17 Qf 31 a6 v0 ie h.so a7 g0x0 l v2 un u7 u3 wax1 n h.b0 s cm wax0;rcases h.vCases with t|⟨t,c4,d3,d1,e3,g1⟩;exact p17 QC 0 l a6 x wax0 g0x0 t u7 v0 un u4 u3 wax1 n a7 s cm;exact vd2 QP 4 l e3 un
   ·obtain ⟨j,n,b9,c0⟩:=mixCell
    obtain ⟨d,s,b3,b7⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases step53 r (102) with a6|a6;rcases splitGap53 v8 (by decide) (50) with a7|a7;exact vd9 QR 1 h.b0 m y8 v2 v3 h.so a7 hg y5 wax0;exact vd9 QR 2 a6 a7 m h.b0 v3 v2 h.so hg ie wax0;rcases h.uCases with a7|⟨a7,b2,c1,c5,d8⟩;rcases h.vCases with t|⟨t,c4,d3,d1,e3,g1⟩;rcases splitGap53 v8 (by decide) (51) with b4|b4;exact p17 QC 1 x u7 h.so a7 cm g0x0 h.b0 t b4 a6 l wax1 wax3 c0 b7 o wax0;rcases step53 k (77) with c3|c3;exact p17 QC 2 h.b0 u7 a7 c3 g0x0 h.so ie cm b4 l wax1 wax3 c0 v2 b7 o wax0;exact p17 QC 3 cm b4 u7 a7 x g0x0 t u4 l wax1 wax3 c0 c3 b7 o wax0;rcases splitGap53 v8 (by decide) (51) with b4|b4;exact vd6 Q05 0 y5 c4 b4 d1 hg m wax0;exact p18 Qg 16 m k3 b4 uv x g0x0 t ie cm l wax1 wax3 c0 c4 b7 o wax0;rcases step53 k (77) with t|t;rcases step53 e (0) with b4|b4;exact vd9 QR 3 h.so v2 hg t b4 h.b0 c1 m ie wax0;rcases splitGap53 v8 (by decide) (51) with c3|c3;exact vd9 QR 4 h.so c3 v2 y5 hg h.b0 c1 m y8 wax0;exact p17 QC 4 h.so cm b4 v2 t u7 g0x0 h.b0 c3 uv l wax1 wax3 c0 b7 o wax0;rcases h.fix with b4|⟨b4,c6,e2⟩;exact vd1 Qx 0 b2 b4;rcases step53 r (104) with c3|c3;exact vd5 Q0g 0 c1 c3 m t hg wax0;rcases splitGap53 v8 (by decide) (52) with d9|d9;exact p18 Qg 17 e2 c3 t m x cm g0x0 d9 c6 uv wax0 wax1 wax3 c0 v0 b7 l;exact p18 Qg 18 e2 x m d9 ie g0x0 u4 cm uv v0 wax1 wax3 c0 t b7 l wax0;rcases step53 r (102) with a6|a6;rcases splitGap53 v8 (by decide) (50) with a7|a7;exact vd9 QR 5 h.b0 m y8 v3 h.so hg y5 a7 v2 wax0;exact vd9 QR 6 a6 a7 m h.b0 v3 v2 hg ie h.so wax0;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases splitGap53 v8 (by decide) (51) with t|t;exact p17 QC 5 x u7 un h.so v0 g0x0 h.b0 a7 t l a6 wax1 wax3 c0 b7 cm wax0;rcases step53 k (77) with b4|b4;exact p17 QC 6 h.b0 u7 un b4 g0x0 h.so ie v0 l t wax1 wax3 c0 v2 b7 cm wax0;exact p17 QC 7 cm t u7 un x g0x0 a7 v0 l u4 wax1 wax3 c0 b4 b7 wax0;exact vd2 QP 5 un l d8
   ·obtain ⟨j,n,b9⟩:=mixCell
    obtain ⟨d,s,b3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases step53 r (89) with a6|a6;exact p18 Qg 19 v2 h.so a6 v3 m y4 h.b0 u7 hg ie av l u3 wax2 b9 b3 o wax0;rcases h.uCases with a7|⟨a7,b2,c1,c5,d8⟩;rcases h.vCases with t|⟨t,c4,d3,d1,e3,g1⟩;rcases step53 k (83) with b4|b4;exact p17 QC 8 ie u7 v2 b4 g0x0 h.b0 cm a6 h.so a7 l u3 wax2 b9 b3 o wax0;exact p17 QC 9 u4 x a6 a7 g0x0 t cm u7 b4 l u3 wax2 b9 b3 o wax0;exact p18 Qg 20 ie m x h.so c4 u7 y4 t h.b0 hg a7 l u3 wax2 b9 b3 o wax0;rcases step53 r (91) with t|t;exact p18 Qg 21 m h.so c1 v2 y4 t ie hg h.b0 um l u3 wax2 b9 u7 b3 o wax0;exact p17 QC 10 t b2 h.so uv g0x0 cm x u4 h.b0 l u3 wax2 b9 u7 b3 o wax0;rcases step53 r (89) with a6|a6;exact p18 Qg 22 v2 h.so v0 v3 m y4 h.b0 u7 hg l un ie u3 wax2 b9 b3 a6 wax0;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases step53 k (83) with t|t;exact p17 QC 11 ie l v0 t g0x0 h.b0 cm a6 h.so un u7 u3 wax2 b9 b3 v2 wax0;exact p17 QC 12 v0 x a6 t g0x0 a7 cm l un u7 u3 wax2 b9 b3 u4 wax0;exact vd2 QP 6 l un d8
   ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0,c9⟩|⟨j,n,b9,c0,c9⟩
    ·rcases h.cash67 with d|⟨d,s⟩
     ·exact vd1 Qx 0 j d
     ·obtain ⟨l,a5,b5,_⟩:=mixCell
      obtain ⟨a6,a9,c2,_⟩:=jetCell
      exact p18 Qg 23 n cm m ie v0 g0x0 lm s v4 u4 av wax1 wax2 b5 c2 x wax0
    ·obtain ⟨d,s,b3,_⟩:=mixCell
     obtain ⟨l,a5,b5,_⟩:=jetCell
     rcases splitGap53 v8 (by decide) (42) with a6|a6;exact p18 Qg 24 c0 av y8 n lm y4 hg y5 j un wax1 wax2 b3 a6 b5 o wax0;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases step53 p (399) with t|t;exact p18 Qg 25 c0 m a7 t ie g0x0 n cm j ut wax1 wax2 b3 a6 b5 o wax0;exact p18 Qg 26 m u4 a7 a6 g0x0 cm t x j ut wax1 wax2 b3 n b5 o wax0;exact p18 Qg 27 c0 m v4 a7 x g0x0 ie cm uv j wax1 wax2 b3 b2 b5 o wax0
    ·rcases h.vCases with d|⟨d,s,b3,b7,c7,e6⟩
     ·obtain ⟨l,a5,b5,_⟩:=mixCell
      obtain ⟨a6,a9,c2,_⟩:=jetCell
      exact p18 Qg 28 c0 cm v3 lm g0x0 x n d j ut wax1 wax2 b5 m c2 o wax0
     ·exact vd6 Q05 1 x b9 v4 y5 d s
    ·obtain ⟨d,s,b3,_⟩:=mixCell
     obtain ⟨l,a5,b5,_⟩:=jetCell
     exact p18 Qg 29 c0 x cm m lm n g0x0 u4 j ut wax1 wax2 b3 ie b5 o wax0
    ·obtain ⟨d,s,b3,_⟩:=mixCell
     obtain ⟨l,a5,b5,_⟩:=jetCell
     exact p18 Qg 30 c0 u4 x n m g0x0 cm lm j ut wax1 wax2 b3 ie b5 o wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0,c9⟩|⟨j,n,b9,c0,c9⟩
     ·rcases h.cash67 with d|⟨d,s⟩
      ·exact vd1 Qx 0 j d
      ·obtain ⟨l,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qg 31 n cm m ie v0 g0x0 lm s v4 u4 av u3 y7 a5 a9 x wax0
     ·obtain ⟨d,s⟩:=mixCell
      obtain ⟨l,a5⟩:=jetCell
      exact p18 Qu 0 c0 m x n u4 g0x0 cm ie j ut u3 y7 s v4 a5 o wax0
     ·rcases h.vCases with d|⟨d,s,b3,b7,c7,e6⟩
      ·obtain ⟨l,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qu 1 c0 cm v3 lm g0x0 x n d j ut u3 y7 a5 m a9 o wax0
      ·exact vd6 Q05 1 x b9 v4 y5 d s
     ·obtain ⟨d,s⟩:=mixCell
      obtain ⟨l,a5⟩:=jetCell
      exact p18 Qu 2 c0 x u4 m lm g0x0 n cm j ut u3 y7 s ie a5 o wax0
     ·obtain ⟨d,s⟩:=mixCell
      obtain ⟨l,a5⟩:=jetCell
      exact p18 Qu 3 c0 x cm n u4 g0x0 m lm j ut u3 y7 s ie a5 o wax0
    ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0,c9⟩|⟨j,n,b9,c0,c9⟩
     ·rcases h.cash67 with d|⟨d,s⟩
      ·exact vd1 Qx 0 j d
      ·obtain ⟨l,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qu 4 n cm u4 ie m g0x0 v0 s v4 lm av u3 wax1 a5 a9 x ge8
     ·obtain ⟨d,s⟩:=mixCell
      obtain ⟨l,a5⟩:=jetCell
      exact p18 Qu 5 c0 m ie n u4 g0x0 cm x v4 j ut u3 wax1 s a5 o ge8
     ·rcases h.vCases with d|⟨d,s,b3,b7,c7,e6⟩
      ·obtain ⟨l,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p18 Qu 6 c0 x cm v3 g0x0 lm n d j ut u3 wax1 a5 m a9 o ge8
      ·exact vd6 Q05 2 v4 b9 x y5 d s
     ·obtain ⟨d,s⟩:=mixCell
      obtain ⟨l,a5⟩:=jetCell
      exact p18 Qu 7 c0 lm u4 m n g0x0 x cm j ut u3 wax1 s ie a5 o ge8
     ·obtain ⟨d,s⟩:=mixCell
      obtain ⟨l,a5⟩:=jetCell
      exact p18 Qu 8 c0 x cm n u4 g0x0 m lm j ut u3 wax1 s ie a5 o ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,n⟩|j;exact p18 Qu 9 av m u4 g0x1 x j h.b0 ie h.so u7 v0 un u3 y y2 y3 o g0x0;exact p18 Qu 10 h.so x av g0x1 m u4 h.b0 u7 g0x0 ie v0 un n y y2 y3 o j;rcases h.mains60 high with ⟨d,s⟩|⟨d,s,b3,b7⟩|⟨d,s,b3,b7⟩|⟨d,s,b3,b7,c7⟩|⟨d,s,b3,b7,c7⟩;exact p18 Qu 11 s g0x1 x k3 u4 lm v4 ie g0x0 v0 av u3 y y2 y3 m j;exact p18 Qu 12 b7 x g0x1 u4 m s g0x0 ie d ut u3 y y2 v4 y3 o j;exact p18 Qu 13 b7 g0x1 g0x0 high.w5 v4 x ie y5 d ut u3 y y2 m y3 o j;exact p18 Qu 14 b7 lm x m s g0x0 g0x1 ie u4 d ut u3 y y2 y3 o j;exact p18 Qu 15 b7 g0x1 u4 s ie m g0x0 x lm d ut u3 y y2 y3 o j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,n,b9⟩|j;exact p18 Qu 16 av g0x1 u4 j x m h.b0 ie h.so u7 v0 un u3 y y2 y3 o g0x0;exact p18 Qu 17 u7 g0x1 x av u4 m v4 h.b0 ie g0x0 v0 h.so n y y2 y3 o v3;exact p18 Qu 18 j g0x0 x lm ie m k3 u4 cm v4 av v0 u3 y y2 y3 o
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qu 19 av m u4 v4 g0x1 ie h.b0 x h.so u7 v0 un u3 y y2 y3 o g0x0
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
private theorem CJet73x10geFarG128Boost73psidx301a0n0Floor {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT)∧(k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w)∨a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G128Boost73psidx301a0n0Floor:JRulesB72 .d .psi 128 ⟨4380759006037805925190656,3725538405855895378951936,-4393844880418191679968768,1092831966709782497502136,2474708590331172504558664,-3567540557040955002060800,-546690805664305103535688,0,72733034972305213339531,0,83906193137450379509760,-586903131407931525861632,-1558885940592790902596528,108482316327304346280286,154997963412946725009458,23346259512036255381180,0⟩ 136672701416076275883922 24409549954218790555812:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hX
  have u0:=h.q.hv.1
  have u4:=h.q.hr
  have u7:=h.q.hi
  have v0:=h.limit
  have v1:=hz.hw
  have v2:=h.q.he.1
  have v3:=h.q.hv.2
  have v7:=h.pay.pos
  have y1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 128≤z∨4*(k-r+w)≤ -3*128∨(4*(k-r+w)= -2*128∧4*128≤yJ)∨(4*(k-r+w)= -128∧2*128≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,b6,d4,e0⟩|⟨j,b6⟩|⟨j,b6⟩|⟨j,b6⟩|⟨j,b6⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d,b1,b9,c0⟩|⟨d,b1,b9,c0,c9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,m,b3,b7⟩|⟨a1,m,b3,b7,c7⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p17 Qq 0 l j re erz ezr n h.bi u7 v7 u0 h.cz b6 d4 c0 b7 y;exact p17 Qq 1 j re erz ezr n h.bi u7 v7 v4 un h.cz b6 d4 c0 b7 l;exact p17 Qq 2 v4 j re erz ezr n h.bi u7 v7 u0 b6 d4 c0 c7 y b7
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,m,b3,b7⟩|⟨a1,m,b3,b7,c7⟩;exact p17 Qq 3 v4 j re erz ezr n h.bi u7 v7 u0 b6 d4 c9 b7 y c0;exact p17 Qq 4 v4 j re erz ezr n h.bi u7 v7 u0 b6 d4 c9 c7 y c0
  ·rcases h.noGPay with d|⟨d,b1⟩|d
   ·exact vd8 QE 0 v1 v2 az d h.b0 u0 v3 h.so j
   ·rcases h.cash67 with a1|⟨a1,m⟩
    ·exact vd1 Qw 0 d a1
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,o⟩|⟨l,o,b5⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c2⟩;exact p18 Q4 0 b1 v1 u4 az d n v4 erz m u0 av h.cz s x o t h.bi j;exact p18 Q4 1 t v1 u4 az d n v4 erz m u0 av b1 s x o c2 h.bi j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c2⟩;exact p18 Q4 2 o v1 u4 az d n v4 erz m u0 av b1 s x b5 t h.bi j;exact p18 Q4 3 o v1 u4 az d n v4 erz m u0 av b1 s x b5 c2 h.bi j
   ·have mixZ:=pickZero73_1 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a1,m⟩|⟨a1,m,b3⟩
    ·rcases h.zeros60 with ⟨l,o⟩|⟨l,o⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩
     ·rcases h.cash67 with a6|⟨a6,t⟩
      ·exact vd1 Qw 0 l a6
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩|⟨a7,b2,c1⟩;exact p18 Q4 4 o v1 l az av n h.bi t erz u0 u4 h.cz s x m v4 b2 j;exact p18 Q4 5 b2 v1 l az av n h.bi t erz u0 u4 o s x m v4 c1 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c2⟩;exact p18 Q4 6 d v0 ez ezr l n h.bi o un re h.cz s x m u7 t y j;exact p18 Q4 7 t v0 ez ezr l n h.bi o un re d s x m u7 c2 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c2⟩;rcases h.zero67plus with a7|a7|a7|a7|⟨a7,b2⟩|a7|a7|a7;exact vd1 Qw 0 a7 l;exact vd3 Q0 0 a7 o;exact p18 Q4 8 b8 ezr u0 erz n h.bi v1 b5 l un h.cz s x m a7 t y j;exact p18 Q4 9 a7 erz v3 n h.bi v1 u4 v2 l ut h.cz s x m v0 t y j;exact p18 Q4 10 a7 un erz n h.bi ezr v0 v3 l u4 h.cz s x m u0 t y j;exact p18 Q4 11 a7 v3 u0 ezr l n h.bi erz v2 b5 ut h.cz s x m t y j;exact p18 Q4 12 a7 u4 l n h.bi v2 erz u0 ezr v3 h.cz s x m v0 t y j;exact p18 Q4 13 a7 l v0 erz v3 n h.bi v2 u0 u4 h.cz s x m ezr t y j;exact p18 Q4 14 t erz u0 v3 n h.bi v1 v0 l ut b8 s x m u4 c2 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c2⟩;rcases h.zero66 with a7|a7|a7|a7;exact vd1 Qw 0 a7 l;exact vd3 Q0 1 o a7;rcases h.zero67plus with a8|a8|a8|a8|⟨a8,c4⟩|a8|a8|a8;exact vd1 Qw 0 a8 l;exact vd3 Q0 1 o a8;rcases h.zero67 with b4|b4|b4|⟨b4,c6⟩|b4|b4|b4;exact vd1 Qw 0 b4 l;exact vd3 Q0 0 b4 o;exact p18 Q4 15 b8 u4 v2 erz n h.bi ezr b4 l u0 h.cz s x m a8 t y j;exact p18 Q4 16 b8 c6 v2 u4 n h.bi ezr erz l u0 h.cz s x m a8 t y j;exact p18 Q4 17 b8 b4 v2 u4 n h.bi ezr erz l u0 h.cz s x m a8 t y j;exact p18 Q4 18 b4 u4 v2 erz n h.bi ezr b8 l u0 h.cz s x m a8 t y j;exact p18 Q4 19 b4 u4 b8 v2 n h.bi ezr erz l u0 h.cz s x m a8 t y j;exact p18 Q4 20 a8 erz ez u4 v2 n h.bi u0 l ut h.cz s x m v0 t y j;exact p18 Q4 21 v0 c4 ut u4 n h.bi v2 erz u0 l h.cz s x m ez t y j;exact p18 Q4 22 a8 v2 b8 n h.bi l v3 erz u0 ut h.cz s x m u4 t y j;exact p18 Q4 23 a8 erz v3 n h.bi u0 v0 v2 l ut h.cz s x m u4 t y j;exact p18 Q4 24 a8 v2 v0 erz n h.bi ut v3 u0 l h.cz s x m u4 t y j;exact p18 Q4 25 b8 a7 ez erz n h.bi u7 l un re h.cz s x m ezr t y j;exact p18 Q4 26 t ezr ez erz n h.bi u7 l un re b8 s x m v0 c2 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c2⟩;exact p18 Q4 27 b8 v3 u0 erz n h.bi b5 ez l ut h.cz s x m u4 t y j;exact p18 Q4 28 t v3 u0 erz n h.bi b5 ez l ut b8 s x m u4 c2 y j
     ·rcases h.alignedZero73 l o with ⟨a6,alignedPay⟩|⟨⟨a6,t⟩,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩|⟨a7,b2,c1⟩;rcases alignedPay with a8|a8;exact p18 Q4 29 b8 u4 l v2 n h.bi v1 a6 ut erz h.cz s x m a8 b2 y j;exact p18 Q4 30 v0 a8 ez erz u0 n h.bi u4 l ut h.cz s x m v2 b2 y j;exact p18 Q4 31 b2 u0 ez n h.bi u4 a6 erz l ut v0 s x m v2 c1 y j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩|⟨a7,b2,c1⟩;rcases alignedPay with a8|⟨a8,c4⟩;exact p18 Qh 0 t erz a6 v2 n h.bi u4 ezr l u0 h.cz s x m a8 b2 y j;exact p18 Qh 1 c4 erz u4 v2 n h.bi v0 ezr l u0 h.cz s x m v3 b2 y j;exact p18 Qh 2 b2 t erz u4 v2 n h.bi v0 ezr l u0 s x m v3 c1 y j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩|⟨a7,b2,c1⟩;exact p18 Qh 3 b8 a6 u0 v1 n h.bi erz u4 l ut h.cz s x m v3 b2 y j;exact p18 Qh 4 b2 a6 u0 v1 n h.bi erz u4 l ut b8 s x m v3 c1 y j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩|⟨a7,b2,c1⟩;rcases alignedPay with a8|a8;exact p18 Qh 5 a6 u4 v2 erz n h.bi ezr b8 l u0 h.cz s x m a8 b2 y j;exact p18 Qh 6 a8 u4 v1 v3 n h.bi erz v0 l ut h.cz s x m u0 b2 y j;exact p18 Qh 7 b2 u4 v1 v3 n h.bi erz v0 l ut a6 s x m u0 c1 y j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩|⟨a7,b2,c1⟩;rcases alignedPay with a8|a8;exact p18 Qh 8 a6 u4 v2 erz n h.bi ezr b8 l u0 h.cz s x m a8 b2 y j;exact p18 Qh 9 a8 u4 v1 erz n h.bi v0 v3 l ut h.cz s x m u0 b2 y j;exact p18 Qh 10 b2 u4 v1 v3 n h.bi erz v0 l ut a6 s x m u0 c1 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c2⟩;rcases h.alignedZero73 l o with ⟨a7,alignedPay⟩|⟨⟨a7,b2⟩,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩;rcases alignedPay with a8|a8;exact p18 Qh 11 b8 u4 l v2 n h.bi v1 a7 ut erz h.cz s x m a8 t y j;exact p18 Q4 30 v0 a8 ez erz u0 n h.bi u4 l ut h.cz s x m v2 t y j;rcases alignedPay with a8|⟨a8,c4⟩;exact p18 Qh 12 b8 b2 u4 v2 n h.bi ezr erz l u0 h.cz s x m a8 t y j;exact p18 Qh 13 c4 v2 u4 v0 n h.bi ezr erz l u0 h.cz s x m v3 t y j;exact p18 Qh 14 b8 a7 u0 v1 n h.bi erz v3 l ut h.cz s x m u4 t y j;rcases alignedPay with a8|a8;exact p18 Qh 15 a7 erz v2 u4 n h.bi ezr b8 l u0 h.cz s x m a8 t y j;exact p18 Qh 16 a8 v3 u0 v1 n h.bi erz v0 l ut h.cz s x m u4 t y j;rcases alignedPay with a8|a8;exact p18 Qh 17 a7 erz v2 u4 n h.bi ezr b8 l u0 h.cz s x m a8 t y j;exact p18 Qh 18 a8 v3 u4 v1 n h.bi erz v0 l ut h.cz s x m u0 t y j;exact p18 Qh 19 t d ez u7 n h.bi ezr l un y1 b8 s x m v0 c2 y j
    ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨l,o⟩|⟨l,o,b5⟩;exact p18 Qh 20 m u4 ez az v1 n h.bi erz u0 v4 d s x b3 ezr o y j;exact p18 Qh 21 m u4 ez az v1 n h.bi erz u0 v4 d s x b3 ezr b5 y j
  ·rcases h.noGPay with d|⟨d,b1⟩|d
   ·exact vd8 QE 1 h.so v1 v2 az d h.b0 u0 v3 j
   ·rcases h.cash67 with a1|⟨a1,m⟩
    ·exact vd1 Qw 0 d a1
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,o⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 22 b1 v1 u4 az d n v4 erz m u0 av h.cz s x o t h.bi j
   ·have mixZ:=pickZero73_2 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a1,m⟩
    ·rcases h.zeros60 with ⟨l,o⟩|⟨l,o⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩
     ·rcases h.cash67 with a6|⟨a6,t⟩
      ·exact vd1 Qw 0 l a6
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩
       ·exact p18 Qh 23 o v1 v4 az av n h.bi t erz l u4 h.cz s x m u0 b2 j
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 24 d v0 ez ezr l n h.bi o un re h.cz s x m u7 t y j
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 25 b8 erz u0 v3 n h.bi v1 v0 l ut h.cz s x m u4 t y j
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 26 b8 ezr ez erz n h.bi u7 l un re h.cz s x m v0 t y j
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 27 b8 v3 u0 erz n h.bi b5 ez l ut h.cz s x m u4 t y j
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 28 b8 d ez u7 n h.bi ezr l un y1 h.cz s x m v0 t y j
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 29 b8 d ez u7 n h.bi ezr l un y1 h.cz s x m v0 t y j
  ·rcases h.noGPay with d|⟨d,b1⟩|d
   ·exact vd8 QE 2 h.so v1 v2 az d h.b0 u0 v3 j
   ·rcases h.cash67 with a1|⟨a1,m⟩
    ·exact vd1 Qw 0 d a1
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,o⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qh 30 b1 v1 u4 az d n h.bi v4 m u0 av h.cz s x o t erz j
   ·have mixZ:=pickZero73_3 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a1,m⟩
    ·rcases h.zeros60 with ⟨l,o⟩|⟨l,o⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩|⟨l,o,b5,b8⟩
     ·rcases h.cash67 with a6|⟨a6,t⟩
      ·exact vd1 Qw 0 l a6
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a7,b2⟩
       ·exact p18 Qh 31 o v1 l az u0 n h.bi t erz u4 av h.cz s x m v4 b2 j
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qi 0 d v0 ez ezr l n h.bi o un re h.cz s x m u7 t y j
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qi 1 b8 erz u0 v3 n h.bi v1 v0 l ut h.cz s x m u4 t y j
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qi 2 b8 ezr ez erz n h.bi u7 l un re h.cz s x m v0 t y j
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qi 3 b8 v3 u0 erz n h.bi b5 ez l ut h.cz s x m u4 t y j
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qi 4 b8 d ez u7 n h.bi ezr l un y1 h.cz s x m v0 t y j
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p18 Qi 5 b8 d ez u7 n h.bi ezr l un y1 h.cz s x m v0 t y j
  ·rcases cashZ with d|d|⟨d,b1⟩|⟨d,b1⟩|d
   ·have mixZ:=pickZero73_4 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a1,m,b3⟩|⟨a1,m,b3⟩|⟨a1,m⟩
    ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨l,o,b5⟩|⟨l,o,b5⟩|⟨l,o⟩;exact p17 Qq 5 d ez kwz n h.bi u7 uk v7 uv v4 s m b3 kz b5 y j;exact p17 Qq 6 d ez kwz n h.bi u7 uk v7 uv v4 s m b3 kz b5 y j;exact vd3 Q0 2 a1 l
    ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨l,o,b5⟩|⟨l,o,b5⟩|⟨l,o⟩;exact p17 Qq 7 d ez kwz n h.bi u7 uk v7 uv v4 s o b3 kz b5 y j;exact p17 Qq 8 d ez kwz n h.bi u7 uk v7 uv v4 s x b3 kz b5 y j;exact vd3 Q0 2 a1 l
    ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨l,o,b5⟩|⟨l,o,b5⟩|⟨l,o⟩
     ·exact vd3 Q0 2 l a1
     ·exact vd3 Q0 2 l a1
     ·rcases h.vCases with a6|⟨a6,t,c2,d2,d7,e1⟩
      ·rcases h.fix with a7|⟨a7,b2,c1⟩;rcases splitGap53 h.q.hp (by decide) (31) with a8|a8;exact vd6 QK 0 kwz a8 u0 ez a1;rcases splitMultiple53 hb0 (by decide) (-3) with b4|b4;exact p17 Qq 9 y1 d ut n h.bi u7 h.q.hK v7 a7 a6 kwz s x m o y b4;rcases h.zeros60 with ⟨c3,d5⟩|⟨c3,d5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩;exact vd1 Qw 0 c3 a7;rcases splitGap53 (remAeps73 a) (by decide) (0) with d9|d9;rcases step53 r (64) with c8|c8;exact p17 Qq 10 a7 c8 d a6 n h.bi u7 v7 h.q.hK ut a8 s x m o y;exact p19 Qj 0 a6 y1 d ay n h.bi d5 u7 v7 a7 ut c8 s x m d9 o y b4;rcases step53 k (0) with c8|c8;exact p17 Qq 11 h.so c8 d u0 n h.b0 a8 ez v7 a7 ut s x m o y b4;exact p17 Qq 12 a6 ez d u7 n h.bi c8 v7 a7 ut a8 s x m o y;exact p18 Qi 6 ez u7 h.so d n h.b0 e4 h.pay.floor a7 ut d5 s x m y1 o y a1;exact p18 Qi 7 e5 ez h.so d n h.b0 e4 u7 a7 ut d5 s x m y1 o y a1;exact p18 Qi 6 ez u7 h.so d n h.b0 e4 h.pay.floor a7 ut d5 s x m y1 o y a1;exact p18 Qi 8 y1 a6 h.so d n h.b0 e5 e4 a7 ut d5 s x m u7 o y a1;exact p18 Qi 9 y1 ez h.so d n h.b0 e5 e4 a7 ut d5 s x m u7 o y a1;rcases h.uCases with a8|⟨a8,c4,d3,d1,e3⟩;rcases splitGap53 h.q.hp (by decide) (31) with b4|b4;exact vd6 QK 1 kwz u0 b4 ez a1;rcases splitGap53 h.modT (by decide) (0) with c3|c3;exact vd2 QS 0 a7 a8 c3;exact p17 Qq 13 c3 un h.q.hK d a6 n h.bi u7 v7 v4 b4 s x m y1 o;rcases h.cash67 with b4|⟨b4,c6⟩;exact vd1 Qw 0 a7 b4;rcases splitGap53 h.q.hp (by decide) (31) with c3|c3;exact vd6 QK 2 kwz u0 ez c3 a1;exact p18 Qi 10 y1 c6 c3 d u7 n h.bi e3 v4 av a6 s x m a8 o y a1
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.neg hz with a7|⟨a7,b2⟩;exact p17 Qq 14 a7 ez d u7 n h.b0 h.so v7 uv d7 s x m a6 o y a1;exact p17 Qq 15 uv ez d u7 n h.bi kz b2 v7 a6 d7 s x m o y a1
   ·have mixZ:=pickZero73_4 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a1,m,b3⟩|⟨a1,m,b3⟩|⟨a1,m⟩
    ·exact vd3 Q0 3 a1 d
    ·exact vd3 Q0 3 a1 d
    ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨l,o,b5⟩|⟨l,o,b5⟩|⟨l,o⟩;exact vd3 Q0 3 l d;exact vd3 Q0 3 l d;exact p17 Qq 16 ez kwz n h.bi u7 uk v7 uv v4 h.cz s x m kz o y d
   ·have mixZ:=pickZero73_4 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a1,m,b3⟩|⟨a1,m,b3⟩|⟨a1,m⟩
    ·exact vd3 Q0 4 a1 d
    ·exact vd3 Q0 4 a1 d
    ·rcases h.vCases with l|⟨l,o,b5,b8,d0,d6⟩
     ·exact p17 Qq 17 y1 kwz v4 n h.bi u7 uk v7 l h.cz s x m um d y b1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact p17 Qq 18 d0 ez kwz u7 n h.bi kz v7 uv h.cz s x m l d y b1
   ·have mixZ:=pickZero73_4 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a1,m,b3⟩|⟨a1,m,b3⟩|⟨a1,m⟩;exact p17 Qq 19 ez kwz n h.bi u7 uk v7 uv v4 h.cz s m b3 kz j y b1;exact p17 Qq 20 m ez kwz n h.bi u7 uk v7 uv v4 s x b3 kz j y b1;exact vd3 Q0 2 d a1
   ·exact vd3 Q0 5 d j
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.he.2
  have d:=h.q.hX
  have u0:=h.q.hi
  have u2:=h.pay.pos
  have u4:=h.q.hL
  have u6:=h.q.hc
  have u9:=h.q.hv.2
  have v2:=h.q.hv.1
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,b6⟩|⟨m,b6⟩|⟨m,b6,d4⟩|⟨m,b6,d4⟩|⟨m,b6⟩
  ·rcases hf with t|t;rcases CJet73x10geFarG128Boost73psidx301a0n0Floor more with j|j|j;rcases costs53 mix hp with ⟨n,s⟩|⟨n,s,x⟩|⟨n,s,x⟩|⟨n,s⟩;exact p18 Qi 11 h.so j o u0 u9 u6 h.bi t u2 uv u1 h.cz u4 d s jetCost y hg;exact p18 Qi 12 h.so m o u0 u9 u6 h.bi t u2 uv u1 h.cz u4 d x jetCost y hg;exact vd3 Q0 6 m n;exact vd3 Q0 7 m n;rcases costs53 mix hp with ⟨n,s⟩|⟨n,s,x⟩|⟨n,s,x⟩|⟨n,s⟩;exact p19 Qj 1 j h.so t u0 u9 u6 h.b0 o u2 uv u1 h.cz u4 d s av jetCost y hg;exact p18 Qi 13 h.so m o t u0 u9 u6 h.bi u2 uv u1 h.cz u4 d x jetCost y hg;exact vd3 Q0 6 m n;exact vd3 Q0 7 m n;rcases costs53 mix hp with ⟨n,s⟩|⟨n,s,x⟩|⟨n,s,x⟩|⟨n,s⟩;exact p18 Qi 14 h.so j o u0 u9 u6 h.bi t u2 uv u1 h.cz u4 d s jetCost y hg;exact p18 Qi 15 h.so m o u0 u9 u6 h.bi j u2 uv u1 h.cz u4 d x jetCost y hg;exact vd3 Q0 6 m n;exact vd3 Q0 7 m n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,b3⟩|⟨j,l,b3⟩|⟨j,l⟩;exact p19 Qj 2 m t o h.so h.q.ha u6 h.b0 u0 v2 u2 av u1 h.cz u4 d l jetCost y hg;exact p19 Qj 3 h.so m o v2 u0 u6 h.b0 av t u2 u1 un h.cz u4 d b3 jetCost y hg;exact vd3 Q0 6 m j;exact vd3 Q0 7 m j
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,b3⟩|⟨j,l,b3⟩|⟨j,l⟩;exact vd3 Q0 8 m j;exact p18 Qi 16 h.so m u9 u0 u6 h.bi o t u2 uv u1 h.cz u4 d b3 jetCost y hg;exact vd3 Q0 9 m j;exact vd3 Q0 10 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,b3⟩|⟨j,l,b3⟩|⟨j,l⟩;exact vd3 Q0 8 m j;exact p19 Qj 4 h.so m o v2 u0 u6 h.b0 av t u2 u1 un h.cz u4 d b3 jetCost y hg;exact vd3 Q0 9 m j;exact vd3 Q0 10 m j
  ·rcases hf with t|t;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 11 j m;rcases costs53 mix hp with ⟨n,s⟩|⟨n,s,x⟩|⟨n,s,x⟩|⟨n,s⟩;exact vd3 Q0 12 n m;exact vd3 Q0 11 s m;exact p18 Qi 17 u2 h.so t o u0 u6 h.bi hg u9 uv u1 h.cz l d x jetCost y j;exact vd3 Q0 13 j n;rcases costs53 mix hp with ⟨n,s⟩|⟨n,s,x⟩|⟨n,s,x⟩|⟨n,s⟩;exact vd3 Q0 7 n j;exact vd3 Q0 14 s j;exact vd3 Q0 13 n j;exact p18 Qi 18 u2 h.so t o u0 u6 h.bi hg u9 uv u1 h.cz u4 d s jetCost y b6;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 11 j m;rcases costs53 mix hp with ⟨n,s⟩|⟨n,s,x⟩|⟨n,s,x⟩|⟨n,s⟩;exact vd3 Q0 12 n m;exact vd3 Q0 11 s m;rcases h.vCases with a6|⟨a6,a9,c2,d2,d7,e1⟩;rcases h.bucket hg with a7|⟨a7,b2⟩|⟨a7,b2⟩|⟨a7,b2⟩;rcases h.uCases with a8|⟨a8,c4,d3,d1,e3⟩;rcases splitGap53 h.modT (by decide) (0) with b4|b4;rcases step53 k (64) with c3|c3;exact p18 Qi 19 u2 her cm c3 m ef h.b0 v2 a7 a8 b4 h.cz l d x jetCost y h.so;exact p18 Qi 20 u2 her a6 c3 u0 a7 h.bi a8 cm o b4 h.cz l d x jetCost y j;exact p18 Qi 21 b4 her a6 ef u0 a7 h.bi cm u1 un u2 h.cz l d x o jetCost m;rcases splitGap53 h.q.hp (by decide) (64) with b4|b4;exact vd5 Q08 0 b4 t hw d3 hg o;exact p18 Qi 22 cm h.so a6 o b4 a7 h.bi u0 u1 um h.cz l d x u2 jetCost y j;exact p19 Qj 5 a7 h.so v2 u0 b2 u2 h.q.ha h.b0 o t av u1 h.cz l d x jetCost y j;exact p19 Qj 6 t b2 o v2 j h.so h.b0 av u0 u2 u1 un h.cz l d x jetCost y a7;exact p19 Qj 7 v2 j o h.q.ha b2 t h.b0 h.so u0 u2 av u1 h.cz l d x jetCost y a7;rcases step53 r (129) with a7|a7;exact vd5 Q08 1 t d2 a9 hg a7 j;rcases h.bucket hg with a8|⟨a8,c4⟩|⟨a8,c4⟩|⟨a8,c4⟩;rcases splitGap53 h.q.hp (by decide) (64) with b4|b4;exact vd2 QS 1 b4 o a7;exact p18 Qi 23 o cm u2 ie h.so a8 h.bi b4 u0 uv d7 h.cz l d x jetCost y j;exact p19 Qj 8 a8 h.so ut u0 c4 o a9 h.b0 u2 t uv d7 h.cz l d x jetCost y j;exact p19 Qj 9 t c4 ut a9 j h.so h.b0 u0 o u2 uv d7 h.cz l d x jetCost y a8;exact p19 Qj 10 j h.so o u0 c4 t h.b0 av a9 u2 d7 ut h.cz l d x jetCost y a8;exact vd3 Q0 13 j n;rcases costs53 mix hp with ⟨n,s⟩|⟨n,s,x⟩|⟨n,s,x⟩|⟨n,s⟩;exact vd3 Q0 7 n j;exact vd3 Q0 14 s j;exact vd3 Q0 13 n j;exact p19 Qj 11 v8 t av ie u0 hw h.bi her cm o u1 un h.cz u4 d s jetCost y j
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,b3⟩|⟨j,l,b3⟩|⟨j,l⟩;exact vd3 Q0 15 j m;exact vd3 Q0 16 l m;exact vd3 Q0 17 j m;exact p19 Qj 12 hw v8 o av u0 u6 h.bi t hg u9 uv u1 h.cz u4 d l jetCost y m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,b3⟩|⟨j,l,b3⟩|⟨j,l⟩;exact vd3 Q0 15 j m;exact vd3 Q0 16 l m;exact vd3 Q0 17 j m;exact p19 Qj 13 v8 t av ie her o h.bi hw cm u0 u1 un h.cz u4 d l jetCost y m
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,b3⟩|⟨j,l,b3⟩|⟨j,l⟩;exact vd3 Q0 18 j m;exact vd3 Q0 19 l m;exact vd3 Q0 20 j m;exact p19 Qj 14 hw v8 o av u0 u6 h.bi t hg u9 uv u1 h.cz u4 d l jetCost y m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,b3⟩|⟨j,l,b3⟩|⟨j,l⟩;exact vd3 Q0 18 j m;exact vd3 Q0 19 l m;exact vd3 Q0 20 j m;exact p19 Qj 15 m v8 ie u1 hw her o h.bi av cm t u0 un h.cz u4 d l jetCost y
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have x:=h.pay.pos
  have o:=h.q.hi
  have v5:=h.q.hv.1
  have v7:=h.q.hc
  have y0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have l : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have m:=j
     have s:=j
     obtain ⟨a6,a9⟩:=mixCell
     obtain ⟨a7,b2⟩:=jetCell
     exact p20 QX 0 hk o h.so h.q.ha j v7 h.b0 n v5 x av u0 h.cz wax0 hX a9 lmu hg l b2
    ·rcases nearDiv53 nuq with m|⟨m,a4⟩
     ·have s:=j
      have a6:=j
      obtain ⟨a7,b2⟩:=mixCell
      obtain ⟨a8,c4⟩:=jetCell
      exact p19 Qj 16 h.so hk y0 o j v7 h.bi n x uv u0 h.cz wax0 hX b2 lmu hg l c4
     ·have s:=j
      have a6:=j
      obtain ⟨a7,b2⟩:=mixCell
      obtain ⟨a8,c4⟩:=jetCell
      exact vd2 QS 2 a8 a4 hg
   ·rcases nu with j|j
    ·have m:=j
     have s:=j
     obtain ⟨a6,a9,c2,d2⟩:=mixCell
     obtain ⟨a7,b2,d,c5⟩:=jetCell
     exact p20 QX 1 hk o h.so h.q.ha j v7 h.b0 n v5 x av u0 h.cz wax0 c5 d2 xmu hg l wax1
    ·rcases nearDiv53 nuq with m|⟨m,a4⟩
     ·have s:=j
      have a6:=j
      obtain ⟨a7,b2,d,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact p19 Qj 17 h.so hk y0 o j v7 h.bi n x uv u0 h.cz wax0 d1 c5 xmu hg l wax1
     ·have s:=j
      have a6:=j
      obtain ⟨a7,b2,d,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact vd2 QS 3 a4 a8 hg
   ·rcases nu with j|j
    ·have m:=j
     have s:=j
     obtain ⟨a6,a9,c2,d2⟩:=mixCell
     obtain ⟨a7,b2,d,c5⟩:=jetCell
     exact p20 QX 2 hk o h.so h.q.ha wax0 v7 h.b0 n v5 x av u0 h.cz c5 j xmu d2 lmu hg l
    ·rcases nearDiv53 nuq with m|⟨m,a4⟩
     ·have s:=j
      have a6:=j
      obtain ⟨a7,b2,d,c5⟩:=jetCell
      obtain ⟨a8,c4,d3,d1⟩:=mixCell
      exact p19 Qj 18 h.so hk y0 o wax0 v7 h.bi n x uv u0 h.cz c5 j xmu d1 lmu hg l
     ·have s:=j
      have a6:=j
      obtain ⟨a7,b2,d,c5⟩:=mixCell
      obtain ⟨a8,c4,d3,d1⟩:=jetCell
      exact vd2 QS 4 a4 a8 hg
   ·rcases nu with j|j
    ·have m:=j
     have s:=j
     obtain ⟨a6,a9,c2⟩:=mixCell
     obtain ⟨a7,b2,d⟩:=jetCell
     exact p20 QX 3 hk o h.so rv j g0x0 h.b0 n un x av u0 h.cz re d c2 xmu lmu cm l
    ·have m:=j
     have s:=j
     obtain ⟨a6,a9,c2⟩:=mixCell
     obtain ⟨a7,b2,d⟩:=jetCell
     rcases h.vCases with a8|⟨a8,c4,d3,d1,e3,g1⟩
     ·rcases nearDiv53 nuq with b4|⟨b4,c6⟩
      ·exact p19 Qj 19 h.so hk o a8 j g0x0 h.bi n x u0 h.cz wax1 d c2 wax0 b4 um cm l
      ·have c3:=b4
       have d5:=c6
       have d9:=b4
       have g2:=c6
       rcases splitGap53 h.modT (by decide) (0) with c8|c8;rcases h.uCases with e8|⟨e8,g4,g8,g9,g7⟩;rcases step53 k (0) with g0|g0;rcases step53 i (0) with g3|g3;exact p18 Qi 24 hk re v5 e8 h.b0 g0x0 g3 h.so x c8 h.cz wax1 d c2 wax0 g0 cm l;exact p18 Qi 25 h.so re e8 ie g0x0 h.bi hk x c8 h.cz wax1 d c2 wax0 g3 n cm l;exact p18 Qi 26 hk a8 g0x0 h.bi o x n c8 h.cz wax1 d c2 wax0 g0 e8 cm ue l;rcases h.fix with g0|⟨g0,h4,h1⟩;exact vd1 Qw 0 g4 g0;rcases h.cash67 with g3|⟨g3,h2⟩;exact vd1 Qw 0 g4 g3;exact p19 Qj 20 g4 n g7 h1 g0x0 h.bi uv h2 ur hk h.cz wax1 d c2 wax0 g8 c8 cm l;exact p18 Qi 27 re a8 hk g0x0 h.bi h.so o x u0 un h.cz wax1 d c2 wax0 c8 n cm
     ·have vr:=hv a8
      rcases nearDiv53 nuq with b4|⟨b4,c6⟩
      ·exact p19 Qj 21 h.so hk y0 j g0x0 h.bi o n x uv e3 h.cz wax1 d c2 wax0 b4 cm l
      ·have c3:=b4
       have d5:=c6
       have d9:=b4
       have g2:=c6
       rcases splitGap53 h.q.hp (by decide) (0) with c8|c8;exact vd2 QS 5 vr n c8;exact p18 Qi 28 c8 ie o g0x0 h.bi h.so x uv e3 h.cz wax1 d c2 wax0 hk n cm l
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with m|m;exact p21 Q06 0 hk o h.so h.q.ha j v5 h.b0 n cm x av u0 h.cz y2 hX hL lmu3 y3 m l g0x0;exact p21 Q06 1 cm hk m rv j h.so h.b0 un n o u0 h.cz y2 x re xmu3 av y3 lmu3 l g0x0;rcases nearDiv53 nuq3 with m|⟨m,a4⟩;rcases nu2 with s|s;exact p21 Q06 2 cm hk j v5 s h.so h.b0 un n o u0 h.cz xmu3 x lmu2 y2 av y3 lmu3 l g0x0;exact p20 QX 4 h.so hk y0 o j n h.bi cm x uv u0 h.cz y2 m xmu3 lmu3 y3 s l g0x0;rcases nu2 with s|s;exact p21 Q06 3 m o lmu2 h.q.ha s v5 h.b0 n cm x av u0 h.cz h.so xmu2 y2 y3 hk l g0x0;exact p20 QX 5 h.so m o xmu3 n h.bi cm x uv u0 h.cz a4 hk rv y2 ue y3 s l g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have s:=h.q.he.2
  have o:=h.q.hX
  have u1:=h.q.hv.1
  have u3:=h.q.hL
  have v1:=h.q.hi
  have v3:=h.q.hv.2
  have v4:=h.pay.pos
  have v5:=high.w2
  have v8:=h.q.ha
  have y0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QE 3 hw m h.b0 v3 u1 h.so v8 wax0 hg
   ·exact vd8 QE 4 u1 v8 v3 wax0 h.b0 hw h.so m hg
   ·obtain ⟨j,t,b9⟩:=mixCell
    obtain ⟨n,l,b3⟩:=jetCell
    rcases h.uCases with d|⟨d,a5,b5,b8,d0⟩;rcases splitGap53 h.modT (by decide) (0) with a6|a6;rcases step53 r (127) with a7|a7;exact vd8 QE 5 h.so u1 v3 h.b0 v8 hg a7 m wax0;rcases splitGap53 h.q.hp (by decide) (63) with a8|a8;exact vd2 QS 6 a8 s a7;exact vd7 Q0h 0 u1 h.so ie h.b0 a8 hw v3 wax0;rcases step53 r (127) with a7|a7;exact vd8 QE 6 u1 v3 h.b0 v8 hg m h.so a7 wax0;exact p18 Qi 29 a6 h.b0 v0 un cm a7 g0x0 s u1 v4 hw h.cz wax1 o b9 b3 h.so wax0;exact vd8 QE 7 h.b0 u1 h.so b5 hg v3 m hw wax0
   ·obtain ⟨j,t⟩:=jetCell
    obtain ⟨n,l⟩:=mixCell
    rcases h.uCases with d|⟨d,a5,b5,b8,d0⟩;rcases splitGap53 h.modT (by decide) (0) with a6|a6;rcases step53 r (115) with a7|a7;rcases step53 i (0) with a8|a8;exact vd8 QE 8 m u1 a8 v8 h.so h.b0 a7 hg wax0;rcases step53 r (114) with b4|b4;exact vd8 QE 9 m u1 h.b0 v8 h.so v3 b4 hg wax0;exact p19 Qj 22 v4 a8 h.so v3 la g0x0 b4 wax0 d cm m a6 h.cz u3 o l s x t;rcases h.vCases with a8|⟨a8,c4,d3,d1,e3,g1⟩;exact p18 Qi 30 v4 a7 v1 a6 s g0x0 h.bi a8 wax0 d h.cz u3 o l h.so cm x t;rcases step53 r (116) with b4|b4;exact vd5 Q08 2 d1 b4 wax0 c4 hg m;exact p19 Qj 23 cm b4 v1 uv v4 s g0x0 h.bi wax0 m a6 h.cz u3 o l c4 ie x t;exact p19 Qj 24 a6 m v0 u1 la v1 y0 h.b0 un hg v4 s h.cz u3 o l wax0 av t;exact p19 Qj 25 s m h.so b5 v1 y0 v4 hg uv v0 u1 h.cz u3 o l h.b0 wax0 x t
   ·obtain ⟨j,t,b9,c0⟩:=jetCell
    obtain ⟨n,l,b3,b7⟩:=mixCell
    exact p19 Qj 26 h.b0 m h.so la v1 y0 s v4 c0 av v0 u1 h.cz wax1 wax2 b7 hg x wax0
   ·rcases h.uCases with j|⟨j,t,b9,c0,c9⟩
    ·obtain ⟨n,l,b3⟩:=mixCell
     obtain ⟨d,a5,b5⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a6|a6;rcases splitGap53 h.q.hp (by decide) (44) with a7|a7;exact p19 Qj 27 la u1 s v3 m y0 h.b0 v4 hg a7 av a6 h.cz u3 wax1 b3 b5 x wax0;exact p19 Qj 28 hg m a7 s av la y0 v1 h.b0 v4 a6 j h.cz u3 wax1 b3 b5 x wax0;exact p19 Qj 29 u1 v1 v0 la m y0 h.b0 v4 hg a6 un s h.cz u3 wax1 b3 b5 av wax0
    ·obtain ⟨n,l,b3⟩:=mixCell
     obtain ⟨d,a5,b5⟩:=jetCell
     exact p19 Qj 30 uv h.so v4 v1 b9 m y0 hg s v0 u1 h.cz u3 wax1 b3 h.b0 b5 x wax0
   ·rcases h.mains60 high with ⟨j,t⟩|⟨j,t,b9,c0⟩|⟨j,t,b9,c0⟩|⟨j,t,b9,c0,c9⟩|⟨j,t,b9,c0,c9⟩
    ·rcases h.cash67 with n|⟨n,l⟩
     ·exact vd1 Qw 0 j n
     ·obtain ⟨d,a5,b5,_⟩:=mixCell
      obtain ⟨a6,a9,c2,_⟩:=jetCell
      exact p19 Qj 31 t cm m s v0 g0x0 h.bi lm l v5 j h.cz wax1 o b5 uv c2 av wax0
    ·obtain ⟨n,l,b3,_⟩:=mixCell
     obtain ⟨d,a5,b5,_⟩:=jetCell
     rcases step53 p (373) with a6|a6;exact p19 Qk 0 c0 u1 t s m g0x0 h.bi cm ie j ut h.cz wax1 o b3 a6 b5 x wax0;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases step53 b (0) with a8|a8;exact p19 Qk 1 c0 av lm a7 m g0x0 a8 cm a6 b9 j un h.cz wax1 o b3 b5 x wax0;exact p19 Qk 2 lm h.bi v3 a8 v8 m g0x0 cm a6 s av j h.cz wax1 o b3 b5 x wax0;exact p19 Qk 3 c0 a7 cm m v5 v3 g0x0 h.bi s uv j h.cz wax1 o b3 b2 b5 x wax0
    ·rcases h.vCases with n|⟨n,l,b3,b7,c7,e6⟩
     ·obtain ⟨d,a5,b5,_⟩:=mixCell
      obtain ⟨a6,a9,c2,_⟩:=jetCell
      exact p19 Qk 4 c0 cm v8 lm g0x0 h.bi s t n j ut h.cz wax1 o b5 m c2 x wax0
     ·exact vd6 QK 3 v1 b9 v5 s n l
    ·obtain ⟨n,l,b3,_⟩:=mixCell
     obtain ⟨d,a5,b5,_⟩:=jetCell
     exact p19 Qk 5 c0 u1 cm m lm t g0x0 h.bi s j ut h.cz wax1 o b3 ie b5 x wax0
    ·obtain ⟨n,l,b3,_⟩:=mixCell
     obtain ⟨d,a5,b5,_⟩:=jetCell
     exact p19 Qk 6 c0 s u1 t m g0x0 h.bi cm lm j ut h.cz wax1 o b3 ie b5 x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,t⟩|⟨j,t,b9,c0⟩|⟨j,t,b9,c0⟩|⟨j,t,b9,c0,c9⟩|⟨j,t,b9,c0,c9⟩
     ·rcases h.cash67 with n|⟨n,l⟩
      ·exact vd1 Qw 0 j n
      ·obtain ⟨d,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p19 Qk 7 t cm m s v0 g0x0 h.bi lm l v5 j h.cz u3 o a5 uv a9 av wax0
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨d,a5⟩:=jetCell
      exact p19 Qk 8 c0 m t s b9 g0x0 h.bi cm u1 j ut h.cz u3 o l v5 a5 x wax0
     ·rcases h.vCases with n|⟨n,l,b3,b7,c7,e6⟩
      ·obtain ⟨d,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p19 Qk 9 c0 cm v8 lm g0x0 h.bi s t n j ut h.cz u3 o a5 m a9 x wax0
      ·exact vd6 QK 3 v1 b9 v5 s n l
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨d,a5⟩:=jetCell
      exact p19 Qk 10 c0 u1 s m lm g0x0 h.bi t cm j ut h.cz u3 o l ie a5 x wax0
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨d,a5⟩:=jetCell
      exact p19 Qk 11 c0 u1 cm t s g0x0 h.bi m lm j ut h.cz u3 o l ie a5 x wax0
    ·rcases h.mains60 high with ⟨j,t⟩|⟨j,t,b9,c0⟩|⟨j,t,b9,c0⟩|⟨j,t,b9,c0,c9⟩|⟨j,t,b9,c0,c9⟩
     ·rcases h.cash67 with n|⟨n,l⟩
      ·exact vd1 Qw 0 j n
      ·obtain ⟨d,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p19 Qk 12 t cm j s m g0x0 h.bi v0 l v5 lm h.cz u3 o a5 uv a9 av ge8
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨d,a5⟩:=jetCell
      exact p19 Qk 13 c0 m v5 t s b9 g0x0 h.bi cm u1 j ut h.cz u3 o l a5 x ge8
     ·rcases h.vCases with n|⟨n,l,b3,b7,c7,e6⟩
      ·obtain ⟨d,a5⟩:=mixCell
       obtain ⟨a6,a9⟩:=jetCell
       exact p19 Qk 14 c0 s cm v8 g0x0 h.bi lm t n j ut h.cz u3 o a5 m a9 x ge8
      ·exact vd6 QK 4 v5 b9 v1 s n l
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨d,a5⟩:=jetCell
      exact p19 Qk 15 c0 lm s m t g0x0 h.bi u1 cm j ut h.cz u3 o l ie a5 x ge8
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨d,a5⟩:=jetCell
      exact p19 Qk 16 c0 u1 cm t s g0x0 h.bi m lm j ut h.cz u3 o l ie a5 x ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,t⟩|j;exact p19 Qk 17 u1 m la g0x1 v1 j h.b0 s h.so v4 av v0 h.cz u3 o y2 y3 x g0x0;exact p19 Qk 18 h.so v1 av g0x1 m la h.b0 v4 g0x0 s v0 u1 h.cz t o y2 y3 x j;rcases h.mains60 high with ⟨n,l⟩|⟨n,l,b3,b7⟩|⟨n,l,b3,b7⟩|⟨n,l,b3,b7,c7⟩|⟨n,l,b3,b7,c7⟩;exact p19 Qk 19 l g0x1 v3 n u1 lm v5 h.bi s g0x0 v0 av h.cz u3 o y2 y3 m j;rcases splitGap53 h.q.hp (by decide) (84) with d|d;exact vd6 QK 5 u1 v3 s d g0x0 lm v8;rcases h.vCases with a6|⟨a6,a9,c2,d2,d7,e1⟩;rcases step53 a (0) with a7|a7;exact p19 Qk 20 b7 m g0x1 lm a7 av h.bi l g0x0 d n un h.cz u3 o y2 y3 x j;rcases step53 p (158) with a8|a8;exact p19 Qk 21 b7 m u1 g0x1 s v3 h.bi l g0x0 n ut h.cz u3 o y2 a8 y3 x j;rcases step53 b (0) with b4|b4;exact p19 Qk 22 b7 m b3 a8 g0x0 a6 b4 a7 l g0x1 n ut h.cz u3 o y2 y3 x j;exact p19 Qk 23 j m a8 b4 h.bi a6 g0x0 a7 s g0x1 n ut h.cz u3 o y2 y3 x l;exact p19 Qk 24 b7 v5 g0x1 s m a6 h.bi v3 g0x0 uv n h.cz u3 o y2 a9 y3 x j;rcases h.vCases with d|⟨d,a5,b5,b8,d0,d6⟩;rcases step53 b (0) with a6|a6;rcases step53 i (0) with a7|a7;rcases step53 k (181) with a8|a8;exact vd8 QE 10 g0x0 l a7 m lm d a8 j;exact p19 Qk 25 b7 g0x1 m v8 a8 v1 h.bi d s n ut h.cz u3 o y2 g0x0 y3 x lm;exact vd3 Q0 21 a7 s l d;exact vd4 Q0i 0 h.bi s l d a6;exact vd6 QK 6 d b3 v1 s v5 a5;exact p19 Qk 26 b7 lm u1 m l g0x0 h.bi g0x1 ie s n ut h.cz u3 o y2 y3 x j;exact p19 Qk 27 b7 g0x1 s l ie m g0x0 h.bi u1 lm n ut h.cz u3 o y2 y3 x j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,t,b9⟩|j;exact p19 Qk 28 u1 g0x1 la j v1 m h.b0 s h.so v4 av v0 h.cz u3 o y2 y3 x g0x0;exact p19 Qk 29 v4 g0x1 v1 av la m lm h.b0 s g0x0 v0 h.so h.cz t b9 y2 y3 x j;exact p19 Qk 30 j g0x0 u1 lm s v0 h.pay.floor h.bi av cm v5 m v3 h.cz u3 o y2 y3 x
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p19 Qk 31 av m la v5 g0x1 lm h.b0 s h.so v4 v1 v0 h.cz u3 o y2 y3 x g0x0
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
private theorem CJet73x16geFarG256Psi73psidx319a0n0T {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT)∧(k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w)∨a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G256Psi73psidx319a0n0T:JRulesB72 .d .psi 256 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ 78714459680498658 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hX
  have u5:=h.q.hi
  have u6:=h.q.he.1
  have u7:=h.q.hv.2
  have u9:=h.q.hr
  have v1:=h.limit
  have v2:=h.q.he.2
  have v4:=h.pay.pos
  have v6:=h.q.hv.1
  have v8:=hz.hw
  have y0:=hz.hv
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have o : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v5 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 256≤z∨4*(k-r+w)≤ -3*256∨(4*(k-r+w)= -2*256∧4*256≤yJ∧-4*256≤yW)∨(4*(k-r+w)= -256∧2*256≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,b6,d4,e0⟩|⟨l,b6⟩|⟨l,b6⟩|⟨l,b6⟩|⟨l,b6⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d,b1,b9,c0⟩|⟨d,b1,b9,c0,c9⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qr 0 l re erz ezr n u5 v4 j h.cz b6 d4 c0 o;exact p16 Qr 1 l re erz ezr n u5 v4 v5 un h.cz b6 d4 c0 j;exact p16 Qr 2 l re erz ezr n u5 v4 v5 un b6 d4 c9 o c0
  ·rcases h.noGPay with d|⟨d,b1⟩|d
   ·exact vd8 QL 0 h.so v8 u6 az d h.b0 v6 u7 l
   ·rcases h.cash67 with j|⟨j,a4⟩
    ·exact vd1 Qy 0 d j
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩|⟨m,s,b5⟩;exact p17 Q5 0 b1 v8 u9 az d n v5 erz a4 u6 av h.cz t y s l;exact p17 Q5 1 s v8 u9 az d n v5 erz a4 u6 av b1 t y b5 l
   ·rcases h.zeros60 with ⟨j,a4⟩|⟨j,a4⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩
    ·rcases h.cash67 with m|⟨m,s⟩
     ·exact vd1 Qy 0 j m
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;exact p17 Q5 2 a4 v8 v5 az av n s erz j u9 h.cz t y x u6 l;exact p17 Q5 3 x v8 v5 az av n s erz j u9 a4 t y c2 u6 l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;exact p17 Q5 4 d v1 ez re v2 n a4 j ut h.cz t y x m o l;exact p17 Q5 5 x v1 ez re v2 n a4 j ut d t y c2 m o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;exact p17 Q5 6 d u5 ez vr u7 n a4 uv j h.cz t y x s o l;exact p17 Q5 7 x u5 ez vr u7 n a4 uv j d t y c2 s o l
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩|⟨m,s,b5⟩;rcases h.zero67plus with a6|a6|a6|a6|⟨a6,x⟩|a6|a6|a6;exact vd1 Qy 0 a6 j;exact vd3 Q1 0 a6 a4;exact p17 Q5 8 b7 ezr u6 erz n v8 b3 j un h.cz t y s a6 o l;exact p17 Q5 9 a6 erz u7 n v8 u9 u6 j ut h.cz t y s v1 o l;exact p17 Q5 10 a6 erz u7 n j v1 x ezr un h.cz t y s u6 o l;exact p17 Q5 11 a6 ut v6 ezr b3 n erz u6 j h.cz t y s u7 o l;exact p17 Q5 12 a6 u7 v1 un n u6 v6 ezr j h.cz t y s erz o l;exact p17 Q5 13 a6 u7 v1 erz v6 n u6 un j h.cz t y s ezr o l;exact p17 Q5 14 s erz u6 u7 n v8 v1 j ut b7 t y b5 u9 o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;rcases h.zero66 with a7|a7|a7|a7;exact vd1 Qy 0 a7 j;exact vd3 Q1 1 a4 a7;rcases h.alignedZero73 j a4 with ⟨a8,alignedPay⟩|⟨⟨a8,c4⟩,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Q5 15 b7 u9 u6 erz n ezr a8 j v6 h.cz t y x b4 o l;exact p17 Q5 16 b4 v6 u6 u9 n erz v1 j ut h.cz t y x u7 o l;rcases alignedPay with b4|⟨b4,c6⟩;exact p17 Q5 17 b7 c4 u6 u9 n ezr erz j un h.cz t y x b4 o l;exact p17 Q5 18 v1 c6 u9 u7 n ezr erz j ut h.cz t y x u6 o l;exact p17 Q5 19 b7 a8 u6 n ezr u9 erz j v6 h.cz t y x u7 o l;rcases alignedPay with b4|b4;exact p17 Q5 20 a8 u9 u6 erz n ezr b7 j un h.cz t y x b4 o l;exact p17 Q5 21 b4 erz u7 n ezr v1 u6 j ut h.cz t y x u9 o l;rcases alignedPay with b4|b4;exact p17 Q5 22 a8 u9 b7 u6 n ezr erz j un h.cz t y x b4 o l;exact p17 Q5 23 b4 erz v1 u6 n ezr u7 j ut h.cz t y x u9 o l;exact p17 Q5 24 b7 a7 v2 erz n m u5 j ut h.cz t y x re o l;exact p17 Q5 25 x re u5 erz n m v2 j ut b7 t y c2 v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;exact p17 Q5 26 b7 vr ez erz n u5 u7 uv j h.cz t y x s o l;exact p17 Q5 27 x vr ez erz n u5 u7 uv j b7 t y c2 s o l
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩|⟨m,s,b5⟩;exact p17 Q5 28 b7 u7 ezr erz n b3 j ut h.cz t y s v6 o l;exact p17 Q5 29 s u7 ezr erz n b3 j ut b7 t y b5 v6 o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;rcases h.alignedZero73 j a4 with ⟨a7,alignedPay⟩|⟨⟨a7,b2⟩,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩;rcases alignedPay with a8|a8;exact p17 Q5 30 b7 j u6 ezr n v8 a7 erz u9 h.cz t y x a8 o l;exact p17 Q5 31 v1 a8 ez v6 n u6 u9 j ut h.cz t y x erz o l;rcases alignedPay with a8|⟨a8,c4⟩;exact p17 Ql 0 b2 erz a7 u6 n u9 ezr j un h.cz t y x a8 o l;exact p17 Ql 1 c4 erz u9 u6 n v1 ezr j v6 h.cz t y x u7 o l;exact p17 Ql 2 b7 a7 u6 u7 n erz u9 m j ut h.cz t y x o l;rcases alignedPay with a8|a8;exact p17 Ql 3 a7 u9 u6 erz n ezr b7 j un h.cz t y x a8 o l;exact p17 Ql 4 a8 u9 u6 u7 n erz v1 m j ut h.cz t y x o l;rcases alignedPay with a8|a8;exact p17 Ql 5 a7 u9 u6 ezr n b7 erz j un h.cz t y x a8 o l;exact p17 Ql 6 a8 u9 v1 u6 n erz u7 ezr j ut h.cz t y x o l;exact p17 Ql 7 x d ez m n re v2 j ut b7 t y c2 v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;rcases h.zero67 with a7|a7|a7|⟨a7,b2⟩|a7|a7|a7;exact vd1 Qy 0 a7 j;exact vd3 Q1 0 a7 a4;exact p17 Ql 8 b7 u5 m ezr n vr a7 un j h.cz t y x s o l;exact p17 Ql 9 b7 b2 vr ez n u5 u6 uv j h.cz t y x s o l;exact p17 Ql 10 b7 a7 ez vr n u5 u7 uv j h.cz t y x s o l;exact p17 Ql 11 a7 vr ez u7 n u5 b7 uv j h.cz t y x s o l;exact p17 Ql 12 a7 vr ez u5 n b7 u7 uv j h.cz t y x s o l;exact p17 Ql 13 x d ez u5 n vr u7 uv j b7 t y c2 s o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;rcases h.alignedZero73 j a4 with ⟨a7,alignedPay⟩|⟨⟨a7,b2⟩,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩|⟨a7,alignedPay⟩;rcases alignedPay with a8|a8;exact p17 Ql 14 b7 j u6 ezr n erz a7 u9 v8 h.cz t y x a8 o l;exact p17 Q5 31 v1 a8 ez v6 n u6 u9 j ut h.cz t y x erz o l;rcases alignedPay with a8|⟨a8,c4⟩;exact p17 Ql 15 b7 b2 u6 u9 n ezr erz j un h.cz t y x a8 o l;exact p17 Ql 16 c4 u6 u9 v1 n ezr erz j v6 h.cz t y x u7 o l;exact p17 Ql 17 b7 a7 ezr u9 n erz u7 j ut h.cz t y x u6 o l;rcases alignedPay with a8|a8;exact p17 Ql 18 a7 erz u6 u9 n ezr b7 j un h.cz t y x a8 o l;exact p17 Ql 19 a8 u7 m u9 n erz v1 j ut h.cz t y x u6 o l;rcases alignedPay with a8|a8;exact p17 Ql 20 a7 ezr u6 u9 n b7 erz j un h.cz t y x a8 o l;exact p17 Ql 21 a8 erz u6 u9 n v1 u7 j ut h.cz t y x ezr o l;exact p17 Ql 22 x d ez m n re v2 j ut b7 t y c2 v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_1 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩|⟨a6,x,c2⟩;exact p17 Ql 23 b7 d ez u5 n vr u7 uv j h.cz t y x s o l;exact p17 Ql 24 x d ez u5 n vr u7 uv j b7 t y c2 s o l
  ·rcases h.noGPay with d|⟨d,b1⟩|d
   ·exact vd8 QL 1 h.so v8 az d h.b0 v6 u7 u6 l
   ·rcases h.cash67 with j|⟨j,a4⟩
    ·exact vd1 Qy 0 d j
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩
     ·exact p17 Ql 25 b1 v8 u9 az av n v5 a4 u6 d h.cz t y s erz l
   ·rcases h.zeros60 with ⟨j,a4⟩|⟨j,a4⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩
    ·rcases h.cash67 with m|⟨m,s⟩
     ·exact vd1 Qy 0 j m
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Ql 26 a4 v8 j az u6 n s erz u9 av h.cz t y x v5 l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Ql 27 d v1 ez re v2 n a4 j ut h.cz t y x m o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Ql 28 d u5 ez vr u7 n a4 uv j h.cz t y x s o l
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩
     ·exact p17 Ql 29 b7 erz u6 u7 n v8 v1 j ut h.cz t y s u9 o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Ql 30 b7 re u5 erz n m v2 j ut h.cz t y x v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Ql 31 b7 vr ez erz n u5 u7 uv j h.cz t y x s o l
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩
     ·exact p17 Q6 0 b7 u7 ezr erz n b3 j ut h.cz t y s v6 o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 1 b7 d ez m n re v2 j ut h.cz t y x v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 2 b7 d ez u5 n vr u7 uv j h.cz t y x s o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 3 b7 d ez m n re v2 j ut h.cz t y x v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_2 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 4 b7 d ez u5 n vr u7 uv j h.cz t y x s o l
  ·rcases h.noGPay with d|⟨d,b1⟩|d
   ·exact vd8 QL 2 h.so v8 az d h.b0 v6 u7 u6 l
   ·rcases h.cash67 with j|⟨j,a4⟩
    ·exact vd1 Qy 0 d j
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩
     ·exact p17 Q6 5 b1 v8 u9 az av n v5 a4 u6 d h.cz t y s erz l
   ·rcases h.zeros60 with ⟨j,a4⟩|⟨j,a4⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩|⟨j,a4,b3,b7⟩
    ·rcases h.cash67 with m|⟨m,s⟩
     ·exact vd1 Qy 0 j m
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 6 a4 v8 j az u6 n s erz u9 av h.cz t y x v5 l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 7 d v1 ez re v2 n a4 j ut h.cz t y x m o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 8 d u5 ez vr u7 n a4 uv j h.cz t y x s o l
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩
     ·exact p17 Q6 9 b7 erz u6 u7 n v8 v1 j ut h.cz t y s u9 o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 10 b7 re u5 erz n m v2 j ut h.cz t y x v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 11 b7 vr ez erz n u5 u7 uv j h.cz t y x s o l
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s⟩
     ·exact p17 Q6 12 b7 u7 ezr erz n b3 j ut h.cz t y s v6 o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 13 b7 d ez m n re v2 j ut h.cz t y x v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 14 b7 d ez u5 n vr u7 uv j h.cz t y x s o l
    ·rcases h.vCases with m|⟨m,s,b5,b8,d0,d6⟩
     ·have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 15 b7 d ez m n re v2 j ut h.cz t y x v1 o l
     ·obtain ⟨ve,vr,vw,_⟩:=y0 m
      have mixZ:=pickZero73_3 (by decide) l mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,x⟩
      ·exact p17 Q6 16 b7 d ez u5 n vr u7 uv j h.cz t y x s o l
  ·rcases cashZ with d|d|⟨d,b1,b9⟩|⟨d,b1⟩|d
   ·rcases h.vCases with j|⟨j,a4,b3,b7,c7,e6⟩
    ·have mixZ:=pickZero73_4 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s,b5⟩|⟨m,s,b5⟩|⟨m,s⟩;exact p16 Qr 3 d v2 kwz n u5 uk v4 v5 j t s b5 um o l;exact p16 Qr 4 d v2 kwz n u5 uk v4 v5 j t y b5 um o l;rcases h.fix with a6|⟨a6,x,c2⟩;rcases splitGap53 h.q.hp (by decide) (63) with a7|a7;exact vd6 QT 0 kwz a7 v6 ez m;rcases splitMultiple53 hb0 (by decide) (-3) with a8|a8;exact p16 Qr 5 v2 d ut n u5 h.q.hK v4 a6 j kwz t y s o a8;rcases h.zeros60 with ⟨b4,c6⟩|⟨b4,c6⟩|⟨b4,c6,e2,e7⟩|⟨b4,c6,e2,e7⟩|⟨b4,c6,e2,e7⟩|⟨b4,c6,e2,e7⟩|⟨b4,c6,e2,e7⟩;exact vd1 Qy 0 b4 a6;rcases splitGap53 (remAeps73 a) (by decide) (0) with c3|c3;exact p18 Qm 0 a6 ay d j n h.b0 h.so u5 v4 c6 ut a7 t y s c3 o a8;rcases step53 k (0) with d9|d9;exact p16 Qr 6 h.so d9 d j n h.b0 a7 ez v4 a6 ut t y s o a8;exact p16 Qr 7 j ez d u5 n d9 v4 a6 ut a7 t y s o;exact p17 Q6 17 ez j h.so d n h.b0 e2 h.pay.floor a6 ut c6 t y s v2 o m;exact p17 Q6 18 e7 u5 h.so d n h.b0 e2 j a6 ut c6 t y s v2 o m;exact p17 Q6 17 ez j h.so d n h.b0 e2 h.pay.floor a6 ut c6 t y s v2 o m;exact p17 Q6 19 v2 j h.so d n h.b0 e7 e2 a6 ut c6 t y s ez o m;exact p17 Q6 20 v2 u5 h.so d n h.b0 e7 e2 a6 ut c6 t y s ez o m;rcases h.uCases with a7|⟨a7,b2,c1,c5,d8⟩;rcases splitGap53 h.q.hp (by decide) (63) with a8|a8;exact vd6 QT 1 kwz v6 a8 ez m;rcases splitGap53 h.modT (by decide) (0) with b4|b4;exact vd2 QY 0 a6 a7 b4;rcases splitMultiple53 hb0 (by decide) (-3) with c3|c3;exact p16 Qr 8 j v2 d n u5 b4 v4 v5 kwz t y s h.q.hK un c3;exact p16 Qr 9 b4 un d j n h.b0 h.so u5 v4 v5 a8 t y s v2 c3;rcases h.cash67 with a8|⟨a8,c4⟩;exact vd1 Qy 0 a6 a8;rcases splitGap53 h.q.hp (by decide) (63) with b4|b4;exact vd6 QT 2 kwz v6 ez b4 m;exact p17 Q6 21 v2 c4 b4 d u5 n d8 v5 av j t y s a7 o m
    ·obtain ⟨ve,vr,vw,_⟩:=y0 j
     have mixZ:=pickZero73_4 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s,b5⟩|⟨m,s,b5⟩|⟨m,s⟩;exact p16 Qr 10 d ez kwz u5 n kz v4 c7 j ut t s b5 o l;exact p16 Qr 11 d ez kwz u5 n kz v4 c7 j ut t y b5 o l;rcases h.neg hz with a6|⟨a6,x⟩;exact p16 Qr 12 a6 ut ez d u5 n h.b0 h.so v4 j c7 t y s o m;rcases splitGap53 h.q.hp (by decide) (64) with a7|a7;exact vd5 Q0j 0 j x ve a7 m;exact p16 Qr 13 ez ut d u5 n j v4 c7 a7 t y s o kz
   ·rcases h.vCases with j|⟨j,a4,b3,b7,c7,e6⟩
    ·have mixZ:=pickZero73_4 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s,b5⟩|⟨m,s,b5⟩|⟨m,s⟩;exact vd3 Q1 2 m d;exact vd3 Q1 2 m d;exact p16 Qr 14 v2 kwz n u5 uk v4 v5 j h.cz t y s um o d
    ·obtain ⟨ve,vr,vw,_⟩:=y0 j
     have mixZ:=pickZero73_4 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s,b5⟩|⟨m,s,b5⟩|⟨m,s⟩;exact vd3 Q1 2 m d;exact vd3 Q1 2 m d;exact p16 Qr 15 ut ez kwz u5 n kz v4 c7 j h.cz t y s o d
   ·exact p16 Qr 16 ez kwz n u5 kz v4 uv v5 h.cz t y b9 uk d o
   ·rcases h.vCases with j|⟨j,a4,b3,b7,c7,e6⟩
    ·have mixZ:=pickZero73_4 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s,b5⟩|⟨m,s,b5⟩|⟨m,s⟩;exact p16 Qr 17 v2 kwz n u5 uk v4 v5 j h.cz t s b5 um l o;exact p16 Qr 18 s v2 kwz n u5 uk v4 v5 j t y b5 um l o;exact vd3 Q1 3 d m
    ·obtain ⟨ve,vr,vw,_⟩:=y0 j
     have mixZ:=pickZero73_4 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,s,b5⟩|⟨m,s,b5⟩|⟨m,s⟩;exact p16 Qr 19 ut ez kwz u5 n kz v4 c7 j h.cz t s b5 l o;exact p16 Qr 20 s ez kwz u5 n kz v4 c7 j ut t y b5 l o;exact vd3 Q1 3 d m
   ·exact vd3 Q1 4 d l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d:=h.q.hi
  have u0:=h.q.hX
  have u2:=h.q.hc
  have u3:=h.q.hL
  have u4:=h.pay.pos
  have u5:=h.q.hv.2
  have u7:=h.q.he.1
  have u9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have o : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,b6⟩|⟨l,b6⟩|⟨l,b6,d4⟩|⟨l,b6,d4⟩|⟨l,b6⟩
  ·rcases hf with t|t;rcases CJet73x16geFarG256Psi73psidx319a0n0T more with j|j|j;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact p17 Q6 22 h.so j ie d u5 u2 h.b0 t u4 uv o h.cz u3 u0 s y hg;exact p17 Q6 23 h.so l ie d u5 u2 h.b0 t u4 uv o h.cz u3 u0 x y hg;exact vd3 Q1 5 l m;exact vd3 Q1 6 l m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact p18 Qm 1 j h.so t d av u2 h.b0 ie u5 u4 uv o h.cz u3 u0 s y hg;exact p17 Q6 24 h.so l ie t d u5 u2 h.b0 u4 uv o h.cz u3 u0 x y hg;exact vd3 Q1 5 l m;exact vd3 Q1 6 l m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact p17 Q6 25 h.so j u5 d u2 h.b0 ie t u4 uv o h.cz u3 u0 s y hg;exact p17 Q6 26 h.so l ie d u5 u2 h.b0 j u4 uv o h.cz u3 u0 x y hg;exact vd3 Q1 5 l m;exact vd3 Q1 6 l m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b3⟩|⟨j,n,b3⟩|⟨j,n⟩;exact p18 Qm 2 l t ie h.so d u2 h.b0 u7 av u4 o un h.cz u3 u0 n y hg;exact p18 Qm 3 h.so l ie u7 d u2 h.b0 av t u4 o un h.cz u3 u0 b3 y hg;exact vd3 Q1 5 l j;exact vd3 Q1 6 l j
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b3⟩|⟨j,n,b3⟩|⟨j,n⟩;exact vd3 Q1 7 l j;exact p17 Q6 27 h.so l u5 d u2 h.b0 ie t u4 uv o h.cz u3 u0 b3 y hg;exact vd3 Q1 8 l j;exact vd3 Q1 9 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b3⟩|⟨j,n,b3⟩|⟨j,n⟩;exact vd3 Q1 7 l j;exact p18 Qm 4 h.so l ie u7 d u2 h.b0 av t u4 o un h.cz u3 u0 b3 y hg;exact vd3 Q1 8 l j;exact vd3 Q1 9 l j
  ·rcases hf with t|t;rcases id hp with j|⟨j,n⟩|j;exact vd3 Q1 10 j l;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q1 11 m l;exact vd3 Q1 10 s l;exact p17 Q6 28 u4 h.so t ie d u2 h.b0 hg u5 uv o h.cz n u0 x y j;exact vd3 Q1 12 j m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q1 6 m j;exact vd3 Q1 13 s j;exact vd3 Q1 12 m j;exact p17 Q6 29 u4 h.so t ie d u2 h.b0 hg u5 uv o h.cz u3 u0 s y b6;rcases id hp with j|⟨j,n⟩|j;exact vd3 Q1 10 j l;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q1 11 m l;exact vd3 Q1 10 s l;rcases splitGap53 h.modT (by decide) (0) with a6|a6;exact p18 Qm 5 u4 h.so t av ie d u2 h.b0 u7 hg a6 un h.cz n u0 x y j;exact p18 Qm 6 a6 h.so t o ie d u2 h.b0 u7 hg un u4 h.cz n u0 x av j;exact vd3 Q1 12 j m;rcases costs53 mix hp with ⟨m,s⟩|⟨m,s,x⟩|⟨m,s,x⟩|⟨m,s⟩;exact vd3 Q1 6 m j;exact vd3 Q1 13 s j;exact vd3 Q1 12 m j;exact p18 Qm 7 u9 t av ie d hw her cm h.q.he.2 un o h.cz u3 u0 s y j
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b3⟩|⟨j,n,b3⟩|⟨j,n⟩;exact vd3 Q1 14 j l;exact vd3 Q1 15 n l;exact vd3 Q1 16 j l;exact p18 Qm 8 hw u9 ie av d u2 t hg u5 uv o h.cz u3 u0 n y l;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b3⟩|⟨j,n,b3⟩|⟨j,n⟩;exact vd3 Q1 14 j l;exact vd3 Q1 15 n l;exact vd3 Q1 16 j l;exact p18 Qm 9 u9 t av ie her h.q.he.2 hw cm d o un h.cz u3 u0 n y l
  ·rcases hf with t|t;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b3⟩|⟨j,n,b3⟩|⟨j,n⟩;exact vd3 Q1 17 j l;exact vd3 Q1 18 n l;exact vd3 Q1 19 j l;exact p18 Qm 10 hw u9 ie av d u2 t hg u5 uv o h.cz u3 u0 n y l;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,b3⟩|⟨j,n,b3⟩|⟨j,n⟩;exact vd3 Q1 17 j l;exact vd3 Q1 18 n l;exact vd3 Q1 19 j l;exact p18 Qm 11 l u9 ie un hw her h.q.he.2 av cm t d o h.cz u3 u0 n y
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hi
  have o:=h.pay.pos
  have u0:=h.q.he.1
  have u6:=h.q.hc
  have v2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have l:=j
     have m:=j
     obtain ⟨d,a9⟩:=mixCell
     exact p19 QU 0 hk u0 h.so x j u6 h.b0 ie av o s un h.cz wax0 hX a9 lmu n hg
    ·rcases nearDiv53 nuq with l|⟨l,a4⟩
     ·have m:=j
      have d:=j
      obtain ⟨a7,b2⟩:=mixCell
      exact p18 Qm 12 h.so hk v2 x j u6 h.b0 ie o uv s h.cz wax0 hX b2 lmu n hg
     ·have m:=j
      have d:=j
      obtain ⟨a7,b2⟩:=mixCell
      exact vd2 QY 1 a4 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have m:=j
     obtain ⟨d,a9,c2,d2⟩:=mixCell
     exact p19 QU 1 hk u0 h.so x j u6 h.b0 ie av o s un h.cz wax0 hg d2 xmu n wax1
    ·rcases nearDiv53 nuq with l|⟨l,a4⟩
     ·have m:=j
      have d:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      exact p18 Qm 13 h.so hk v2 x j u6 h.b0 ie o uv s h.cz wax0 hg c5 xmu n wax1
     ·have m:=j
      have d:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      exact vd2 QY 2 a4 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have m:=j
     obtain ⟨d,a9,c2,d2⟩:=mixCell
     exact p19 QU 2 hk u0 h.so x wax0 u6 h.b0 ie av o s un h.cz hg j xmu d2 lmu n
    ·rcases nearDiv53 nuq with l|⟨l,a4⟩
     ·have m:=j
      have d:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      exact p18 Qm 14 h.so hk v2 x wax0 u6 h.b0 ie o uv s h.cz hg j xmu c5 lmu n
     ·have m:=j
      have d:=j
      obtain ⟨a7,b2,c1,c5⟩:=mixCell
      exact vd2 QY 3 a4 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have m:=j
     obtain ⟨d,a9,c2⟩:=mixCell
     exact p19 QU 3 hk re h.so x j u6 h.b0 ie av o s un h.cz rv cm c2 xmu lmu n
    ·have l:=j
     have m:=j
     obtain ⟨d,a9,c2⟩:=mixCell
     obtain ⟨a7,b2,c1⟩:=jetCell
     rcases h.vCases with a8|⟨a8,c4,d3,d1,e3,g1⟩
     ·rcases splitGap53 h.modT (by decide) (0) with b4|b4;exact p17 Q6 30 hk h.q.hs u0 a8 g0x0 h.q.hr x o b4 h.cz wax1 c2 wax0 ur cm n;exact p17 Q6 31 hk h.q.hs u0 b4 a8 g0x0 x o s un h.cz wax1 c2 wax0 h.q.hr cm
     ·have vr:=hv a8
      exact p17 Q09 0 h.so hk g0x0 h.b0 x ie o uv e3 h.cz wax1 c2 wax0 rv a8 cm n
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with l|l;exact p20 Q0a 0 hk u0 h.so x j av h.b0 ie cm o s un h.cz y2 hX hL lmu3 l n g0x0;exact p20 Q0a 1 cm hk l u0 j h.so h.b0 un ie x s h.cz y2 o rv xmu3 av lmu3 n g0x0;rcases nearDiv53 nuq3 with l|⟨l,a4⟩;rcases nu2 with m|m;exact p20 Q0a 2 cm hk j u0 m h.so h.b0 un ie x s h.cz xmu3 o lmu2 y2 av lmu3 n g0x0;exact p19 QU 4 h.so hk v2 x j ie h.b0 cm o uv s h.cz y2 l xmu3 lmu3 m n g0x0;rcases nu2 with m|m;exact p19 QU 5 l u0 lmu2 x m av h.b0 ie cm o s un h.cz h.so xmu2 y2 hk n g0x0;exact p19 QU 6 h.so l x xmu3 ie h.b0 cm o uv s h.cz a4 hk rv y2 ur m n g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have s:=h.q.hi
  have u1:=h.q.hX
  have u2:=h.q.hL
  have u4:=h.q.he.1
  have u7:=h.pay.pos
  have u9:=high.w2
  have v1:=h.q.he.2
  have v3:=h.q.hv.1
  have v5:=h.q.ha
  have v6:=h.q.hv.2
  have v7:=h.q.hc
  have k0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u6 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*256∨4*(k-r+w)=3*256∧-3*256≤yW∨4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QL 3 hw m h.b0 v6 v3 h.so v5 wax0 hg
   ·exact vd8 QL 4 v3 v5 v6 wax0 h.b0 hw h.so m hg
   ·obtain ⟨j,n,b9⟩:=mixCell
    exact p18 Qm 15 hw av v3 u6 ie h.so v7 h.b0 v5 hg m u7 h.cz wax1 u1 b9 x wax0
   ·rcases fresh73 with j|⟨j,n⟩|j;exact vd3 Q1 20 j wax0;exact p18 Qm 16 ie m av h.so u4 s v7 h.b0 u7 hg u6 un h.cz u2 u1 n x wax0;exact vd3 Q1 21 wax0 j
   ·obtain ⟨j,n,b9,c0⟩:=jetCell
    obtain ⟨l,t,b3,b7⟩:=mixCell
    exact p18 Qm 17 h.b0 m h.so u4 s v7 ie u7 av u6 un h.cz wax1 wax2 b7 hg x wax0
   ·obtain ⟨j,n,b9⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases splitGap53 h.q.hp (by decide) (89) with d|d;rcases step53 k (165) with o|o;exact vd8 QL 5 m v3 v6 v5 h.so h.b0 hg o wax0;exact p18 Qm 18 la h.b0 av o m v7 v1 u7 hg d l un h.cz u2 wax1 b9 x wax0;rcases h.uCases with o|⟨o,a9,c2,d2,d7⟩;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases h.highCash64 high with ⟨a8,c4⟩|a8|⟨a8,c4,d3,d1⟩|⟨a8,c4,d3,d1⟩;exact vd2 QY 0 a8 o l;exact p18 Qm 19 m d u7 u4 s g0x0 o cm a7 l h.cz u2 wax1 b9 a8 x wax0;exact p18 Qm 20 l m u4 h.so s v7 h.b0 hg u7 o c4 h.cz u2 wax1 b9 a7 x wax0;exact p18 Qm 21 k0 v1 m h.so v6 v7 h.b0 d3 hg o l h.cz u2 wax1 b9 v3 x wax0;exact p18 Qm 22 cm m d u7 ie g0x0 b2 s l h.cz u2 wax1 b9 o x wax0;rcases splitGap53 h.q.hp (by decide) (90) with a7|a7;rcases step53 r (180) with a8|a8;exact vd9 Q0b 0 h.b0 m v3 c2 ie h.so d hg a8 wax0;exact p18 Qm 23 a7 m a8 c2 uv v7 u7 h.so hg v3 l h.cz u2 wax1 b9 h.b0 x wax0;exact p17 Q09 1 s a7 h.so h.b0 g0x0 u4 uv a9 cm l h.cz u2 wax1 b9 u7 x wax0;rcases splitGap53 h.q.hp (by decide) (89) with d|d;rcases step53 k (165) with o|o;exact vd8 QL 6 m v3 v6 v5 h.b0 hg o h.so wax0;exact p18 Qm 24 la h.b0 av l o m v7 v1 u7 hg u6 un h.cz u2 wax1 b9 d wax0;rcases h.vCases with o|⟨o,a9,c2,d2,d7,e1⟩;exact p17 Q09 2 u6 d u7 u4 s g0x0 h.b0 un l o cm h.cz u2 wax1 b9 h.so wax0;exact vd2 QY 4 l un d7
   ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0,c9⟩|⟨j,n,b9,c0,c9⟩
    ·rcases h.cash67 with l|⟨l,t⟩
     ·exact vd1 Qy 0 j l
     ·obtain ⟨d,a5,b5,_⟩:=mixCell
      exact p18 Qm 25 n cm m ie u6 g0x0 lm t u9 av h.cz wax1 u1 b5 uv s wax0
    ·obtain ⟨l,t,b3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with d|d;rcases step53 r (170) with o|o;exact vd7 Q0e 0 v3 v6 n o lm hg m v5;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases step53 p (798) with a8|a8;exact vd9 Q0b 1 c0 m v6 v3 g0x0 n v1 a8 d wax0;rcases step53 k (213) with b4|b4;exact p18 Qm 26 m d b4 v6 o g0x0 cm a8 b9 j ut h.cz wax1 u1 b3 x wax0;exact p18 Qm 27 c0 d s av v1 hg v7 b4 m j un h.cz wax1 u1 b3 x wax0;exact vd7 Q0e 1 m a7 b2 u9 hg v6 d v1;rcases h.vCases with o|⟨o,a9,c2,d2,d7,e1⟩;exact p18 Qm 28 c0 m o u4 s g0x0 n cm j ut h.cz wax1 u1 b3 d x wax0;exact p18 Qm 29 c0 ie o m g0x0 s cm d uv j h.cz wax1 u1 b3 a9 x wax0
    ·rcases h.vCases with l|⟨l,t,b3,b7,c7,e6⟩
     ·obtain ⟨d,a5,b5,_⟩:=mixCell
      rcases step53 k (213) with o|o;exact vd8 QL 7 lm l g0x0 v1 n o m wax0;exact p18 Qm 30 c0 m b9 v1 cm v7 o l j ut h.cz wax1 u1 b5 s x wax0
     ·exact vd6 QT 3 s b9 u9 v1 l t
    ·obtain ⟨l,t,b3,_⟩:=mixCell
     exact p18 Qm 31 c0 s u4 m lm g0x0 n cm j ut h.cz wax1 u1 b3 ie x wax0
    ·obtain ⟨l,t,b3,_⟩:=mixCell
     exact p18 Qp 0 c0 u4 cm n m g0x0 s lm j ut h.cz wax1 u1 b3 ie x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0,c9⟩|⟨j,n,b9,c0,c9⟩
     ·rcases h.cash67 with l|⟨l,t⟩
      ·exact vd1 Qy 0 j l
      ·obtain ⟨d,a5⟩:=mixCell
       exact p18 Qp 1 n cm ie m g0x0 u6 t u9 lm av h.cz u2 u1 a5 uv s wax0
     ·obtain ⟨l,t⟩:=mixCell
      exact p18 Qp 2 c0 m s n u4 g0x0 cm ie j ut h.cz u2 u1 t u9 x wax0
     ·rcases h.vCases with l|⟨l,t,b3,b7,c7,e6⟩
      ·obtain ⟨d,a5⟩:=mixCell
       exact p18 Qp 3 c0 cm v5 lm g0x0 s n l j ut h.cz u2 u1 a5 m x wax0
      ·exact vd6 QT 3 s b9 u9 v1 l t
     ·obtain ⟨l,t⟩:=mixCell
      exact p18 Qp 4 c0 s u4 m lm g0x0 n cm j ut h.cz u2 u1 t ie x wax0
     ·obtain ⟨l,t⟩:=mixCell
      exact p18 Qp 5 c0 s cm n u4 g0x0 m lm j ut h.cz u2 u1 t ie x wax0
    ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0⟩|⟨j,n,b9,c0,c9⟩|⟨j,n,b9,c0,c9⟩
     ·rcases h.cash67 with l|⟨l,t⟩
      ·exact vd1 Qy 0 j l
      ·obtain ⟨d,a5⟩:=mixCell
       exact p18 Qp 6 n cm ie m g0x0 u6 t u9 av lm h.cz u2 u1 a5 uv s ge8
     ·obtain ⟨l,t⟩:=mixCell
      exact p18 Qp 7 c0 m ie n u4 g0x0 cm s u9 j ut h.cz u2 u1 t x ge8
     ·rcases h.vCases with l|⟨l,t,b3,b7,c7,e6⟩
      ·obtain ⟨d,a5⟩:=mixCell
       exact p18 Qp 8 c0 s cm v5 g0x0 lm n l j ut h.cz u2 u1 a5 m x ge8
      ·exact vd6 QT 4 u9 b9 s v1 l t
     ·obtain ⟨l,t⟩:=mixCell
      exact p18 Qp 9 c0 lm u4 m n g0x0 s cm j ut h.cz u2 u1 t ie x ge8
     ·obtain ⟨l,t⟩:=mixCell
      exact p18 Qp 10 c0 s cm n u4 g0x0 m lm j ut h.cz u2 u1 t ie x ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,n⟩|j;exact p18 Qp 11 av m u4 g0x1 s j h.b0 ie h.so u7 u6 un h.cz u2 u1 y2 x g0x0;exact p18 Qp 12 h.so s av g0x1 m u4 h.b0 u7 g0x0 ie u6 un h.cz n u1 y2 x j;rcases h.mains60 high with ⟨l,t⟩|⟨l,t,b3,b7⟩|⟨l,t,b3,b7⟩|⟨l,t,b3,b7,c7⟩|⟨l,t,b3,b7,c7⟩;exact p18 Qp 13 t g0x1 u9 lm av ie g0x0 m u6 s h.cz u2 u1 y2 uv k0 j;rcases splitGap53 h.q.hp (by decide) (170) with d|d;rcases step53 p (373) with o|o;exact vd9 Q0b 2 b7 v3 v6 o m t g0x0 v1 d j;exact p18 Qp 14 j av b3 g0x1 v5 o d g0x0 v3 m l u9 h.cz u2 u1 y2 x;rcases h.vCases with o|⟨o,a9,c2,d2,d7,e1⟩;exact p18 Qp 15 b7 m o g0x1 s u4 t g0x0 l ut h.cz u2 u1 y2 d x j;exact p18 Qp 16 b7 m u9 g0x1 s o ie g0x0 uv l h.cz u2 u1 y2 a9 x j;rcases h.vCases with d|⟨d,a5,b5,b8,d0,d6⟩;exact p18 Qp 17 b7 g0x1 g0x0 v5 lm s t d l ut h.cz u2 u1 y2 m x j;exact vd6 QT 5 b3 s u9 v1 d a5;exact p18 Qp 18 b7 s g0x0 m lm t u4 g0x1 l ut h.cz u2 u1 y2 ie x j;exact p18 Qp 19 b7 g0x1 s t m u4 g0x0 lm l ut h.cz u2 u1 y2 ie x j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,n,b9⟩|j;exact p18 Qp 20 av g0x1 u4 j s m h.b0 ie h.so u7 u6 un h.cz u2 u1 y2 x g0x0;exact p18 Qp 21 u7 g0x1 s av u4 m u9 h.b0 ie v5 u6 h.so h.cz n b9 y2 x g0x0;exact p18 Qp 22 j g0x0 s lm ie m k0 cm u9 av u6 h.cz u2 u1 y2 uv x
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qp 23 av m u4 u9 g0x1 ie h.b0 s h.so u7 u6 un h.cz u2 u1 y2 x g0x0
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
theorem G256Psi73psidx351a0n0R:JRulesB72 .d .psi 256 ⟨6915938453748637455843840,6915938453748637455843840,-9587307834240426411196416,1988631221430746828378960,4766078143645921621139120,-6754709365076668449518080,-1005196336404980139625136,0,174582035465937342788862,0,161916079650425523877376,80614544335984503162880,-3020584298470906373823862,148711431206287369040800,294539215341349587918190,107814317620099500271500,0⟩ 251299084101245034906284 5594989818869655949449:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have u1:=h.q.hv.1
  have u4:=h.q.hr
  have u5:=h.q.hv.2
  have u7:=h.q.he.1
  have u8:=h.q.hi
  have v0:=h.pay.pole.1
  have v1:=h.limit
  have v5:=hz.hw
  have v6:=h.pay.pos
  have y1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y3 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 256≤z∨4*(k-r+w)≤ -3*256∨(4*(k-r+w)= -2*256∧4*256≤yJ∧-4*256≤yW)∨(4*(k-r+w)= -256∧2*256≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,b6,d4,e0⟩|⟨l,b6⟩|⟨l,b6⟩|⟨l,b6⟩|⟨l,b6⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,m,b9,c0⟩|⟨a3,m,b9,c0,c9⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j,b3,b7⟩|⟨a1,j,b3,b7,c7⟩;exact p17 Qs 0 l re erz ezr n u8 v6 v0 u1 h.cz b6 d4 c0 b7 t;exact p17 Qs 1 l re erz ezr n u8 v6 v0 u1 b6 d4 c0 c7 t b7
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j,b3,b7⟩|⟨a1,j,b3,b7,c7⟩;exact p17 Qs 2 l re erz ezr n u8 v6 v0 u1 b6 d4 c9 b7 t c0;exact p17 Qs 3 l re erz ezr n u8 v6 v0 u1 b6 d4 c9 c7 t c0
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,m⟩|⟨a3,m,b9⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j⟩|⟨a1,j,b3⟩
    ·rcases h.zeros60 with ⟨s,a5⟩|⟨s,a5⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩
     ·exact p18 Q7 0 a5 v5 ez az u4 n erz u5 y3 ezr h.cz x y m j s l
     ·exact p18 Q7 1 rb v1 ez ezr u5 n a5 s ut h.cz x y m u8 j t l
     ·rcases h.zero67plus with a6|a6|a6|a6|⟨a6,a9⟩|a6|a6|a6;exact vd1 QJ 0 a6 s;exact vd3 Qo 0 a5 a6;exact p18 Q7 2 b8 ezr u1 erz n v5 b5 v0 un h.cz x y m a6 j t l;exact p18 Q7 3 a6 erz u5 n v5 u4 u7 s ut h.cz x y m v1 j t l;exact p18 Q7 4 a6 v0 u1 n ezr v1 u5 erz un h.cz x y m u7 j t l;exact p18 Q7 5 a6 u5 u1 ezr s n erz u7 b5 ut h.cz x y m j t l;exact p18 Q7 6 a6 u5 v0 u4 n u7 erz ezr u1 h.cz x y m v1 j t l;exact p18 Q7 7 a6 u5 v1 erz u1 n u7 v0 u4 h.cz x y m ezr j t l
     ·rcases h.zero66 with a6|a6|a6|a6;exact vd1 QJ 0 a6 s;exact vd3 Qo 0 a5 a6;rcases h.zero67plus with d|d|d|d|⟨d,b2⟩|d|d|d;exact vd1 QJ 0 d s;exact vd3 Qo 0 a5 d;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QJ 0 o s;exact vd3 Qo 0 a5 o;exact p18 Q7 8 b8 u4 u7 erz n ezr o v0 u1 h.cz x y m d j t l;exact p18 Q7 9 b8 c4 u7 u4 n ezr erz v0 u1 h.cz x y m d j t l;exact p18 Q7 10 b8 o u7 u4 n ezr erz v0 u1 h.cz x y m d j t l;exact p18 Q7 11 o u4 u7 erz n ezr b8 v0 u1 h.cz x y m d j t l;exact p18 Q7 12 o u4 b8 u7 n ezr erz v0 u1 h.cz x y m d j t l;exact p18 Q7 13 d u7 u1 u4 n u5 v1 s ut h.cz x y m erz j t l;exact p18 Q7 14 v1 b2 erz n s u5 u7 u1 ut h.cz x y m u4 j t l;exact p18 Q7 15 d u7 b8 n s u5 erz u1 ut h.cz x y m u4 j t l;exact p18 Q7 16 d erz u7 u5 n s v1 u1 ut h.cz x y m u4 j t l;exact p18 Q7 17 d erz v1 u7 n s u5 u1 ut h.cz x y m u4 j t l;exact p18 Q7 18 b8 a6 erz ezr n u8 y1 v0 un h.cz x y m u1 j t l
     ·exact p18 Q7 19 b8 u5 s erz n b5 ez u1 ut h.cz x y m u4 j t l
     ·rcases h.vCases with a6|⟨a6,a9,c2,d2,d7,e1⟩
      ·rcases h.noGPay with d|⟨d,b2⟩|d;exact vd8 QF 0 h.so v5 u7 d u5 h.b0 az u1 l;exact vd1 QJ 0 d s;rcases h.alignedZero73 s a5 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b4|b4;exact p18 Q7 20 b8 u4 u7 ezr n v5 o erz ut h.cz x y m b4 j t l;exact p18 Q7 21 v1 b4 ez u1 n u7 u4 s ut h.cz x y m erz j t l;rcases alignedPay with b4|⟨b4,c6⟩;exact p18 Q7 22 c4 erz o u7 n u4 ezr v0 u1 h.cz x y m b4 j t l;exact p18 Q7 23 c6 erz u4 u7 n v1 ezr v0 u1 h.cz x y m u5 j t l;exact p18 Q7 24 b8 o u7 u4 n erz u5 v5 s ut h.cz x y m j t l;rcases alignedPay with b4|b4;exact p18 Q7 25 o u4 u7 erz n ezr b8 v0 u1 h.cz x y m b4 j t l;exact p18 Q7 26 b4 u4 u1 u5 n erz v1 v5 s ut h.cz x y m j t l;rcases alignedPay with b4|b4;exact p18 Q7 27 o u4 u7 ezr n b8 erz v0 u1 h.cz x y m b4 j t l;exact p18 Q7 28 b4 u4 v1 u1 n erz u5 v5 s ut h.cz x y m j t l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.noGPay with d|⟨d,b2⟩|d;exact vd7 Q0f 0 vw u7 vr u5 b5 a6 d l;exact vd1 QJ 0 d s;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QJ 0 o s;exact vd3 Qo 1 o a5;exact p18 Q7 29 b8 u8 ez ezr n vr o un v0 h.cz x y m a9 j t l;exact p18 Q7 30 b8 c4 vr ez n u8 u7 uv ut h.cz x y m a9 j t l;exact p18 Q7 31 b8 o ez vr n u8 u5 uv ut h.cz x y m a9 j t l;exact p18 Q8 0 o vr ez u5 n u8 b8 uv ut h.cz x y m a9 j t l;exact p18 Q8 1 o vr ez u8 n b8 u5 uv ut h.cz x y m a9 j t l
     ·rcases h.vCases with a6|⟨a6,a9,c2,d2,d7,e1⟩
      ·rcases h.noGPay with d|⟨d,b2⟩|d;exact vd8 QF 0 h.so v5 u7 d u5 h.b0 az u1 l;exact vd1 QJ 0 d s;rcases h.alignedZero73 s a5 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b4|b4;exact p18 Q8 2 b8 u4 u7 ezr n erz o ut v5 h.cz x y m b4 j t l;exact p18 Q7 21 v1 b4 ez u1 n u7 u4 s ut h.cz x y m erz j t l;rcases alignedPay with b4|⟨b4,c6⟩;exact p18 Q8 3 b8 c4 u7 u4 n ezr erz v0 u1 h.cz x y m b4 j t l;exact p18 Q8 4 c6 u7 u4 v1 n ezr erz v0 u1 h.cz x y m u5 j t l;exact p18 Q8 5 b8 o v5 u4 n erz u5 s ut h.cz x y m u7 j t l;rcases alignedPay with b4|b4;exact p18 Q8 6 o erz u7 u4 n ezr b8 v0 u1 h.cz x y m b4 j t l;exact p18 Q8 7 b4 u5 v5 u4 n erz v1 s ut h.cz x y m u1 j t l;rcases alignedPay with b4|b4;exact p18 Q8 8 o ezr u7 u4 n b8 erz v0 u1 h.cz x y m b4 j t l;exact p18 Q8 9 b4 erz u1 u4 n v1 u5 s ut h.cz x y m v5 j t l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       exact p18 Q8 10 b8 rb ez vr u5 n u8 ut s h.cz x y m a9 j t l
    ·rcases h.zeros60 with ⟨s,a5⟩|⟨s,a5⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩;exact p18 Q8 11 j v5 ez az u4 n erz u5 y3 ezr a5 x y m b3 s l;exact p18 Q8 12 j v1 ez ezr u5 n a5 s ut rb x y m u8 b3 t l;exact p18 Q8 13 j erz u1 u5 n v5 u4 s ut b8 x y m v1 b3 t l;exact p18 Q8 14 j ezr ez erz n u1 y1 v0 un b8 x y m v1 b3 t l;exact p18 Q8 15 j u5 s erz n b5 ez u1 ut b8 x y m u4 b3 t l;exact p18 Q8 16 j rb ez ezr s n v1 uv u7 b8 x y m u8 b3 t l;exact p18 Q8 17 j rb ez ezr u7 n v1 v0 un b8 x y m u8 b3 t l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j⟩|⟨a1,j,b3⟩;exact p17 Qs 4 m v5 ez ezr n uv u5 um y3 rb x y b9 j t l;exact p17 Qs 5 m v5 ez ezr n uv u5 um y3 rb x y b9 b3 t l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,m⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j⟩
    ·rcases h.zeros60 with ⟨s,a5⟩|⟨s,a5⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩|⟨s,a5,b5,b8⟩;exact p18 Q8 18 a5 v5 ez az u4 n erz u5 y3 ezr h.cz x y m j s l;exact p18 Q8 19 rb v1 ez ezr u5 n a5 s ut h.cz x y m u8 j t l;exact p18 Q8 20 b8 erz u1 u5 n v5 u4 s ut h.cz x y m v1 j t l;exact p18 Q8 21 b8 ezr ez erz n u1 y1 v0 un h.cz x y m v1 j t l;exact p18 Q8 22 b8 u5 s erz n b5 ez u1 ut h.cz x y m u4 j t l;exact p18 Q8 23 b8 rb ez ezr s n v1 uv u7 h.cz x y m u8 j t l;exact p18 Q8 24 b8 rb ez ezr u7 n v1 v0 un h.cz x y m u8 j t l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,m⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j⟩
    ·exact p17 Qs 6 rb v5 ezr n uv u5 um y3 h.cz x y m ez j t l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,m,b9⟩|⟨a3,m,b9⟩|⟨a3,m⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j,b3⟩|⟨a1,j,b3⟩|⟨a1,j⟩;exact p17 Qs 7 ez kwz n u8 uk v6 uv ut h.cz x m b9 kz b3 t l;exact p17 Qs 8 j ez kwz n u8 uk v6 uv ut x m b9 kz b3 t l;exact vd3 Qo 2 a3 a1
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j,b3⟩|⟨a1,j,b3⟩|⟨a1,j⟩;exact p17 Qs 9 m ez kwz n u8 uk v6 uv ut x j b9 kz b3 t l;exact p17 Qs 10 m ez kwz n u8 uk v6 uv ut x y b9 kz b3 t l;exact vd3 Qo 2 a3 a1
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a1,j,b3⟩|⟨a1,j,b3⟩|⟨a1,j⟩
    ·exact vd3 Qo 2 a1 a3
    ·exact vd3 Qo 2 a1 a3
    ·rcases cashZ with s|s|⟨s,a5,b5⟩|⟨s,a5⟩|s
     ·rcases h.vCases with a6|⟨a6,a9,c2,d2,d7,e1⟩
      ·rcases h.fix with d|⟨d,b2,c1⟩;rcases splitGap53 h.q.hp (by decide) (63) with o|o;exact vd6 QV 0 kwz o u1 ez a3;rcases splitMultiple53 hb0 (by decide) (-3) with b4|b4;exact p17 Qs 11 y1 s ut n u8 h.q.hK v6 d a6 kwz x y m j t b4;rcases h.zeros60 with ⟨c3,d5⟩|⟨c3,d5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩|⟨c3,d5,e4,e5⟩;exact vd1 QJ 0 c3 d;rcases splitGap53 (remAeps73 a) (by decide) (0) with d9|d9;rcases step53 r (128) with c8|c8;exact p17 Qs 12 d c8 s a6 n h.q.hK u8 v6 ut o x y m j t;exact p19 Qn 0 a6 y1 s ay n d5 u8 v6 d ut c8 x y m d9 j t b4;rcases step53 k (0) with c8|c8;rcases step53 r (128) with e8|e8;exact p17 Qs 13 a6 s e8 n d u8 v6 uk ut o x y m j t;exact p17 Qs 14 c8 h.so ez s u1 n h.b0 v6 d ut e8 x y m j t b4;exact p17 Qs 15 a6 ez s u8 n c8 v6 d ut o x y m j t;exact p18 Q8 25 ez u8 h.so s n h.b0 e4 h.pay.floor d ut d5 x y m y1 j t a3;exact p18 Q8 26 e5 ez h.so s n h.b0 e4 u8 d ut d5 x y m y1 j t a3;exact p18 Q8 25 ez u8 h.so s n h.b0 e4 h.pay.floor d ut d5 x y m y1 j t a3;exact p18 Q8 27 y1 a6 h.so s n h.b0 e5 e4 d ut d5 x y m ez j t a3;exact p18 Q8 28 y1 ez h.so s n h.b0 e5 e4 d ut d5 x y m u8 j t a3;rcases h.uCases with o|⟨o,c4,d3,d1,e3⟩;rcases splitGap53 h.q.hp (by decide) (63) with b4|b4;exact vd6 QV 1 kwz u1 b4 ez a3;rcases splitGap53 h.modT (by decide) (0) with c3|c3;exact vd2 QZ 0 d o c3;exact p17 Qs 16 c3 h.q.hK s a6 n u8 v6 un y3 b4 x y m y1 j;exact p18 Q8 29 d3 u7 s c1 n y3 uk kwz ez ut x y m o j a6 a3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.neg hz with d|⟨d,b2⟩;exact p17 Qs 17 d ez s u8 n h.b0 h.so v6 uv ut x y m a6 j t a3;exact p17 Qs 18 uv ez s u8 n kz b2 v6 a6 ut x y m j t a3
     ·exact p17 Qs 19 ez kwz n u8 uk v6 uv ut h.cz x y m kz j t s
     ·exact p17 Qs 20 ez kwz n u8 uk v6 uv ut h.cz x y b5 kz a3 t a5
     ·exact vd3 Qo 2 s a3
     ·exact vd3 Qo 3 s a3
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.he.2
  have y:=h.q.hi
  have o:=h.q.hX
  have d:=h.pay.pos
  have u3:=h.q.hL
  have u6:=h.q.hc
  have u9:=h.pay.pole.1
  have v1:=h.q.hv.2
  have v5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v6 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,b6⟩|⟨m,b6⟩|⟨m,b6,d4⟩|⟨m,b6,d4⟩|⟨m,b6⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with s|s;exact p18 Q8 30 y s x h.q.hK u6 v1 d ut h.cz u3 o l uv jetCost t hg;exact p19 Qn 1 m s x h.so h.q.ha u6 h.b0 y av d u9 un h.cz u3 o l jetCost t hg;rcases hf with s|s;exact p18 Q8 31 h.so m x y v1 u6 h.b0 s d uv ut h.cz u3 o n jetCost t hg;exact p19 Qn 2 h.so m x h.q.hv.1 y u6 h.b0 av s d u9 un h.cz u3 o n jetCost t hg;exact vd3 Qo 4 m j;exact vd3 Qo 5 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 6 m j;rcases hf with s|s;exact p18 QD 0 h.so m v1 y u6 h.b0 x s d uv ut h.cz u3 o n jetCost t hg;exact p19 Qn 3 h.so m x h.q.hv.1 y u6 h.b0 av s d u9 un h.cz u3 o n jetCost t hg;exact vd3 Qo 7 m j;exact vd3 Qo 8 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 9 j m;exact vd3 Qo 10 l m;rcases hf with s|s;exact p18 QD 1 d h.so s x y u6 h.b0 hg v1 uv ut h.cz l o n jetCost t j;rcases h.vCases with a0|⟨a0,a5,b5,b8,d0,d6⟩;rcases h.bucket hg with a6|⟨a6,a9⟩|⟨a6,a9⟩|⟨a6,a9⟩;rcases h.uCases with a7|⟨a7,b2,c1,c5,d8⟩;rcases step53 k (128) with a8|a8;exact p18 QD 2 d her cm a8 ef a7 a6 m a0 h.b0 ut h.cz l o n jetCost t y;exact p18 QD 3 d her a0 a8 y a6 a7 cm x ut h.cz l o n jetCost t j;rcases splitGap53 h.q.hp (by decide) (128) with a8|a8;exact vd5 Q07 0 a8 s hw c1 hg x;exact p18 QD 4 cm h.so a0 x a8 a6 h.b0 y b2 um h.cz l o n d jetCost t j;exact p19 Qn 4 a6 h.so a0 y a9 d h.q.ha h.b0 x s av ut h.cz l o n jetCost t j;exact p19 Qn 5 s a9 x h.q.hv.1 j h.so h.b0 av y d u9 un h.cz l o n jetCost t a6;exact p19 Qn 6 av j x h.q.ha a9 s h.b0 h.so y d u9 un h.cz l o n jetCost t a6;rcases step53 r (257) with a6|a6;exact vd5 Q07 1 s b8 a5 hg a6 j;rcases h.bucket hg with a7|⟨a7,b2⟩|⟨a7,b2⟩|⟨a7,b2⟩;rcases splitGap53 h.q.hp (by decide) (128) with a8|a8;exact vd2 QZ 1 a8 x a6;exact p18 QD 5 x cm d ie h.so a7 h.b0 a8 y uv ut h.cz l o n jetCost t j;exact p19 Qn 7 a7 h.so av y b2 x a5 h.b0 d s uv ut h.cz l o n jetCost t j;exact p19 Qn 8 s b2 av a5 j h.so h.b0 y x d uv ut h.cz l o n jetCost t a7;exact p19 Qn 9 j h.so x y b2 s h.b0 av a5 d u9 a0 h.cz l o n jetCost t a7;exact p19 Qn 10 hw v5 ie x her gr av cm y uv ut h.cz u3 o l jetCost t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 11 j m;exact vd3 Qo 12 l m;exact vd3 Qo 13 j m;exact p19 Qn 11 hw v5 ie av x her gr ut cm uv y h.cz u3 o l jetCost t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 14 j m;exact vd3 Qo 15 l m;exact vd3 Qo 16 j m;exact p19 Qn 12 hw v5 ie av x her gr uv cm y ut h.cz u3 o l jetCost t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.pay.pos
  have x:=h.q.hi
  have u5:=h.q.hc
  have u6:=h.pay.pole.1
  have v1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have j : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a3,b1⟩:=mixCell
    obtain ⟨m,a4⟩:=jetCell
    rcases nu with l|l;exact p20 Q01 0 hk x h.so h.q.ha l u5 h.b0 n av s u6 un h.cz m hX b1 hg lmu j a4;exact p19 Qn 13 h.so hk v1 x l u5 h.b0 n s uv ut h.cz m hX b1 hg lmu j a4
   ·obtain ⟨a3,b1,o,c0⟩:=mixCell
    obtain ⟨m,a4,d,b7⟩:=jetCell
    rcases nu with l|l;exact p20 Q01 1 hk x h.so h.q.ha l u5 h.b0 n av s u6 un h.cz m b7 c0 hg xmu j wax1;exact p19 Qn 14 h.so hk v1 x l u5 h.b0 n s uv ut h.cz m b7 c0 hg xmu j wax1
   ·obtain ⟨a3,b1,o,c0⟩:=mixCell
    obtain ⟨m,a4,d,b7⟩:=jetCell
    rcases nu with l|l;exact p20 Q01 2 hk x h.so h.q.ha m u5 h.b0 n av s u6 un h.cz b7 l xmu c0 hg lmu j;exact p19 Qn 15 h.so hk v1 x m u5 h.b0 n s uv ut h.cz b7 l xmu c0 hg lmu j
   ·obtain ⟨a3,b1,o⟩:=mixCell
    obtain ⟨m,a4,d⟩:=jetCell
    rcases nu with l|l
    ·exact p20 Q01 3 hk x h.so rv l u5 h.b0 n av s u6 un h.cz re d o xmu hg lmu j
    ·have a6:=l
     have a7:=l
     rcases h.vCases with a8|⟨a8,c4,d3,d1,e3,g1⟩
     ·rcases nearDiv53 nuq with b4|⟨b4,c6⟩
      ·exact p19 Qn 16 h.so hk v1 a8 l g0x0 h.b0 n s ut h.cz wax1 d o wax0 b4 um cm j
      ·have c3:=b4
       have d5:=c6
       have d9:=b4
       have g2:=c6
       rcases step53 k (0) with c8|c8;rcases h.uCases with e8|⟨e8,g4,g8,g9,g7⟩;rcases step53 i (0) with g0|g0;exact p18 QD 6 re h.q.hv.1 hk g0x0 h.b0 h.so e8 s ut h.cz wax1 d o wax0 c8 cm g0 j;exact p18 QD 7 h.so re e8 ie g0x0 h.b0 hk s ut h.cz wax1 d o wax0 g0 n cm j;exact p18 QD 8 um g7 g4 g0x0 n ie s g9 c8 h.cz wax1 d o wax0 hk cm j;exact p18 QD 9 hk re a8 g0x0 x s ut h.cz wax1 d o wax0 c8 n cm ue j
     ·have vr:=hv a8
      rcases nearDiv53 nuq with b4|⟨b4,c6⟩
      ·exact p19 Qn 17 h.so hk v1 l g0x0 h.b0 x n s uv ut h.cz wax1 d o wax0 b4 cm j
      ·have c3:=b4
       have d5:=c6
       have d9:=b4
       have g2:=c6
       rcases splitGap53 h.q.hp (by decide) (0) with c8|c8;exact vd2 QZ 2 vr n c8;exact p18 QD 10 c8 ie x g0x0 h.b0 h.so s uv ut h.cz wax1 d o wax0 hk n cm j
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with a3|a3;rcases nu2 with m|m;exact p21 Q0c 0 hk x h.so h.q.ha a3 av h.b0 n cm s u6 un h.cz y2 hX hL lmu3 y3 m j g0x0;exact p21 Q0c 1 cm hk m rv a3 h.so h.b0 u6 n x un h.cz y2 s re xmu3 av y3 lmu3 j g0x0;rcases nu2 with m|m;exact p21 Q0c 2 cm hk a3 h.q.hv.1 m h.so h.b0 x n u6 un h.cz xmu3 s lmu2 y2 av y3 lmu3 j g0x0;exact p20 Q01 4 h.so hk x a3 n h.b0 cm s ue ut h.cz y2 rv xmu3 lmu3 uv y3 m j g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.he.2
  have t:=h.q.hX
  have u1:=h.q.hL
  have u2:=h.q.hv.2
  have u3:=h.q.hv.1
  have v2:=high.w2
  have v4:=h.pay.pos
  have v6:=h.q.ha
  have v7:=h.q.hi
  have y6:=h.q.hp
  have w1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*256∨4*(k-r+w)=3*256∧-3*256≤yW∨4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QF 1 hw j h.b0 u2 u3 h.so v6 wax0 hg
   ·exact vd8 QF 2 u3 v6 u2 wax0 h.b0 hw h.so j hg
   ·obtain ⟨o,b1,b9⟩:=mixCell
    obtain ⟨a1,a4,d⟩:=jetCell
    rcases h.vCases with l|⟨l,x,b5,b8,d0,d6⟩;rcases step53 r (255) with s|s;exact vd8 QF 3 h.so u3 u2 h.b0 v6 hg s j wax0;rcases h.uCases with a7|⟨a7,b2,c1,c5,d8⟩;rcases splitGap53 y6 (by decide) (127) with a8|a8;exact vd2 QZ 3 a8 m s;exact vd7 Q0f 1 u3 h.so ie h.b0 a8 hw u2 wax0;exact vd8 QF 4 h.so h.b0 u2 c1 j hg u3 hw wax0;exact vd5 Q07 2 b8 x hg j hw wax0
   ·obtain ⟨o,b1⟩:=mixCell
    obtain ⟨a1,a4⟩:=jetCell
    rcases fresh73 with l|⟨l,x⟩|l;exact vd3 Qo 17 l wax0;rcases splitGap53 y6 (by decide) (115) with s|s;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases splitGap53 y6 (by decide) (114) with a8|a8;exact vd9 Q0d 0 a8 j m u3 v6 h.so h.b0 hg u2 wax0;rcases h.uCases with b4|⟨b4,c6,e2,e7,g5⟩;exact p19 Qn 18 v4 j v7 b4 wax0 h.q.hc h.b0 a7 la cm m ut h.cz u1 t x a8 n a4;exact vd9 Q0d 1 s h.so j e2 wax0 h.b0 u3 hg u2 m;exact vd6 QV 2 s j b2 m c5 hg wax0;exact p18 QD 11 s h.so v7 cm g0x0 h.b0 wax0 v4 uv ut h.cz u1 t x u2 m n a4;exact vd3 Qo 18 wax0 l
   ·obtain ⟨o,b1,b9,c0⟩:=mixCell
    obtain ⟨a1,a4,d,b7⟩:=jetCell
    exact p19 Qn 19 h.b0 j h.so la h.q.hc m v4 b7 av w1 un h.cz wax1 wax2 c0 hg n wax0
   ·obtain ⟨o,b1,b9⟩:=mixCell
    obtain ⟨a1,a4,d⟩:=jetCell
    rcases step53 r (180) with l|l;rcases h.vCases with s|⟨s,a9,c2,d2,d7,e1⟩;rcases step53 r (178) with a7|a7;exact vd8 QF 5 h.b0 u3 u2 v6 j h.so hg a7 wax0;rcases h.uCases with a8|⟨a8,c4,d3,d1,e3⟩;rcases step53 i (0) with b4|b4;rcases step53 r (179) with c3|c3;exact vd8 QF 6 h.so j v6 b4 h.b0 u3 c3 hg wax0;rcases h.highCash64 high with ⟨d9,g2⟩|d9|⟨d9,g2,h0,h3⟩|⟨d9,g2,h0,h3⟩;rcases splitGap53 y6 (by decide) (89) with c8|c8;exact vd2 QZ 4 c8 c3 m;exact p18 QD 12 c8 h.b0 d9 g0x0 a8 s v7 v4 cm l h.cz u1 wax1 b9 y4 d h.so wax0;rcases splitGap53 y6 (by decide) (89) with c8|c8;exact vd2 QZ 5 m c3 c8;exact p19 Qn 20 c8 j v7 cm g0x0 s h.q.he.1 v4 a8 ut h.cz u1 wax1 b9 d9 d n wax0;exact vd8 QF 7 l j h.so g2 h.b0 b4 hg u3 wax0;exact vd9 Q0d 2 h.b0 m h.so l u3 h0 hg j wax0;rcases step53 k (165) with c3|c3;exact vd6 QV 3 u2 h.so h.b0 c3 a7 u3 wax0;exact p19 Qn 21 cm j b4 c3 m g0x0 a7 s v4 av ut h.cz u1 wax1 b9 d n wax0;exact vd8 QF 8 u2 j h.so d3 h.b0 u3 l hg wax0;exact vd5 Q07 3 a9 j l hg d2 wax0;rcases h.vCases with s|⟨s,a9,c2,d2,d7,e1⟩;exact p19 Qn 22 m v4 v7 l g0x0 h.b0 s j cm av ut h.cz u1 wax1 b9 h.so d n wax0;exact p19 Qn 23 m j v7 l g0x0 s cm v4 uv ut h.cz u1 wax1 b9 a9 d n wax0
   ·obtain ⟨o,b1,b9,_⟩:=mixCell
    obtain ⟨a1,a4,d,_⟩:=jetCell
    rcases h.mains60 high with ⟨l,x⟩|⟨l,x,b5,b8⟩|⟨l,x,b5,b8⟩|⟨l,x,b5,b8,d0⟩|⟨l,x,b5,b8,d0⟩;exact p19 Qn 24 x av u2 v2 lm g0x0 m cm j y4 h.cz wax1 t b9 uv d l wax0;rcases splitGap53 y6 (by decide) (84) with s|s;exact vd6 QV 4 u3 u2 v6 lm hg m s;rcases h.vCases with a7|⟨a7,b2,c1,c5,d8,e9⟩;rcases step53 a (0) with a8|a8;exact p19 Qn 25 b8 lm av a8 j g0x0 x cm s w1 un h.cz wax1 t b9 d n wax0;rcases step53 p (798) with b4|b4;exact p19 Qn 26 b8 m u3 u2 j g0x0 x cm l ut h.cz wax1 t b9 b4 d n wax0;rcases step53 k (213) with c3|c3;exact p19 Qn 27 j u2 c3 cm x g0x0 a8 b4 b5 l ut h.cz wax1 t b9 d n wax0;exact p19 Qn 28 b8 j b5 a7 c3 cm g0x0 a8 m l ut h.cz wax1 t b9 d n wax0;exact p19 Qn 29 b8 m v2 a7 j g0x0 u2 cm uv ut h.cz wax1 t b9 b2 d n wax0;rcases h.vCases with s|⟨s,a9,c2,d2,d7,e1⟩;rcases step53 i (0) with a7|a7;rcases step53 k (213) with a8|a8;exact vd8 QF 9 s lm g0x0 a7 x a8 j wax0;exact p19 Qn 30 b8 v7 j v6 a8 g0x0 s m l ut h.cz wax1 t b9 cm d n wax0;exact vd3 Qo 19 a7 m x s;exact vd6 QV 5 v7 b5 v2 m s a9;exact p19 Qn 31 b8 u3 m j lm g0x0 x cm l ut h.cz wax1 t b9 ie d n wax0;exact p19 Qt 0 b8 m cm x j g0x0 u3 lm l ut h.cz wax1 t b9 ie d n wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,b1⟩:=mixCell
     obtain ⟨a1,a4⟩:=jetCell
     rcases h.mains60 high with ⟨l,x⟩|⟨l,x,b5,b8⟩|⟨l,x,b5,b8⟩|⟨l,x,b5,b8,d0⟩|⟨l,x,b5,b8,d0⟩;exact p19 Qt 1 x av u2 v2 m g0x0 lm cm j y4 h.cz u1 t b1 uv a4 l wax0;exact p19 Qt 2 b8 j m u3 b5 g0x0 cm ie l ut h.cz u1 t b1 v2 a4 n wax0;exact p19 Qt 3 b8 u2 cm high.w5 v2 g0x0 m l uv ut h.cz u1 t b1 j a4 n wax0;exact p19 Qt 4 b8 u3 m j lm g0x0 x cm l ut h.cz u1 t b1 ie a4 n wax0;exact p19 Qt 5 b8 u3 cm x m g0x0 j lm l ut h.cz u1 t b1 ie a4 n wax0
    ·obtain ⟨o,b1⟩:=mixCell
     obtain ⟨a1,a4⟩:=jetCell
     exact p19 Qt 6 ge8 h.pay.floor lm u2 j g0x0 m cm v2 av ut h.cz u1 t b1 uv a4 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with o|⟨o,b1⟩|o;exact p19 Qt 7 av j la g0x1 o h.b0 m h.so v4 w1 un h.cz u1 t y2 y3 n g0x0;exact p19 Qt 8 h.so av g0x1 j la h.b0 v4 g0x0 m w1 un h.cz b1 t y2 y3 n o;rcases h.mains60 high with ⟨a1,a4⟩|⟨a1,a4,d,b7⟩|⟨a1,a4,d,b7⟩|⟨a1,a4,d,b7,c7⟩|⟨a1,a4,d,b7,c7⟩;exact p19 Qt 9 a4 g0x1 u2 v2 lm av m g0x0 j y4 h.cz u1 t y2 uv y3 a1 o;rcases step53 p (373) with l|l;exact p19 Qt 10 b7 d g0x1 u3 j m g0x0 ie a1 ut h.cz u1 t y2 l y3 n o;rcases h.vCases with s|⟨s,a9,c2,d2,d7,e1⟩;rcases step53 k (362) with a7|a7;exact p19 Qt 11 a7 lm g0x1 u2 l v2 g0x0 j m av ut h.cz u1 t y2 y3 n o;exact p19 Qt 12 b7 s d g0x1 v6 a7 g0x0 m j a1 ut h.cz u1 t y2 y3 n o;exact p19 Qt 13 b7 s g0x0 g0x1 v2 m j u2 uv ut h.cz u1 t y2 a9 y3 n o;rcases h.vCases with l|⟨l,x,b5,b8,d0,d6⟩;exact p19 Qt 14 b7 g0x1 g0x0 v6 lm m a4 l a1 ut h.cz u1 t y2 j y3 n o;exact vd6 QV 6 d v7 v2 m l x;exact p19 Qt 15 b7 u3 g0x0 j lm a4 m g0x1 a1 ut h.cz u1 t y2 ie y3 n o;exact p19 Qt 16 b7 g0x1 u3 a4 j m g0x0 lm a1 ut h.cz u1 t y2 ie y3 n o
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with o|⟨o,b1,b9⟩|o;exact p19 Qt 17 av g0x1 la o j h.b0 m h.so v4 w1 un h.cz u1 t y2 y3 n g0x0;exact p19 Qt 18 v4 g0x1 av la j v2 h.b0 m g0x0 h.so ut h.cz b1 b9 y2 y3 n o;exact p19 Qt 19 o g0x0 lm m ut h.pay.floor av cm v2 j u2 h.cz u1 t y2 uv y3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p19 Qt 20 av j la v2 g0x1 lm h.b0 m h.so v4 v7 ut h.cz u1 t y2 y3 n g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
