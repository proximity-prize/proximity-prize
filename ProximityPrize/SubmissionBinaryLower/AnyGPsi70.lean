import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psizx169a0n0sb
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x2e530433eaad0d822d3c939982e645fc
def w1:_I:=0x151a3ad688ef5616925eadbebe12ed82
def w2:_I:=0x274485c530b700ba7e94c2ca28991c6
def w3:_I:=0x4cf699d5b7f524f4911c88e67dae69c
def w4:_I:=0xc59ee6b501c187878ac1870786fb9300
def w5:_I:=0x693cc4d0bbb66757d737032bb5c78c20
def w6:_I:=-0x3845d2f6ee73cfb826e29085732e0697
def w7:_I:=0xe6e3cd8127df6eddb3559ab3790b3d4
def w8:_I:=0x18135b8bca6097f222fea367785a84e0
def w9:_I:=0x31250f67534e4f6ec8a8bac10ffb2320
def wa:_I:=0x3f3d16a0527b5e91c6007d2120f4580
def wb:_I:=0x3f4eb0839ace0243b71c093c3a38c886
def wc:_I:=0x75cd914f9225022f7bbe485e79cb552
def wd:_I:=0x27862e24338d1b1b1bc04e34b498b700
def we:_I:=0x8af90c9bc007288687b5bacc88b2d1f4
def wf:_I:=0x1fa75841cd670121db8e049e1d1c6443
def wg:_I:=0xbdb743e0f7721bb55201776362dd080
def wh:_I:=0x2275f6b94e5c3622bcafc356ce54b0e0
def wi:_I:=0x17b6e87c1eee4376aa402eec6c5ba100
def wj:_I:=0x44ebed729cb86c45795f86ad9ca961c0
def wk:_I:=0x7e7a2d40a4f6bd238c00fa4241e8b00
def wl:_I:=0x15c516486b0dda73aa12d13b2a4e1dbc0
def wm:_I:=0x8150205c8616ff49fa35a6932e221100
def wn:_I:=0x250dcb41f05449696a044951694f2b900
def wo:_I:=0x7371e6c093efb76ed9aacd59bc859ea
def wp:_I:=0x3ae6c8a7c9128117bddf242f3ce5aa9
def wq:_I:=0x93f849bb03d2a27bb0e0231705dacfc0
def wr:_I:=0x2bc588a5702fed85484a999b3df56aa80
def ws:_I:=0x483a12a35f21c7d668fbea36690f8ea0
def wt:_I:=0x13bb64e723323360785a509832156a460
def wu:_I:=0x241d0951af90e3eb347df51b3487c750
def wv:_I:=0x3460d110a93862433f6ccd84992c3c40
def ww:_I:=0x836d2d591052987976ed69ee025daa40
def wx:_I:=0xe79f15039561438ae22ee1ff8e7f5dec
def wy:_I:=0x69832630acacae70dbd964b9b65ea38a
def wz:_I:=0xc4569cd9f39303a478e7cdf2cafd8de
def wA:_I:=0x180d1012c97c9b8c6d58eac80746810c
def wB:_I:=0x1045150bdd31167601ba4557015f19530
def wC:_I:=0x17298219f55686c1169e49ccc17322fe
def wD:_I:=0x1a306888549c31219fb666c24c961e20
def wE:_I:=0x20e2fd813aa9004b734130fda8ce5bca0
def wF:_I:=0x457c864de003944343dadd66445968fa
def wG:_I:=0xa8d1d6b4477ab0b492f56df5f0976c1
def wH:_I:=0x13a242e2985b805d3f4a6165144c8e3
def wI:_I:=0x267b4ceadbfa927a488e44733ed734e
def wJ:_I:=0x7860c9baf3e2f7baaef9310559c49860
def wK:_I:=0x3dc1a818908c7a5a5b5c7a325a2e9df00
def wL:_I:=0x183f061159244fdddeea0f3b98a663300
def wM:_I:=0x208a2a17ba622cec03748aae02be32a60
def wN:_I:=-0x1f91ef7dc4afcf68c96e0736dad67bca
def wO:_I:=0xb0b459f75b378347399d6c8db6b0ffb
def wP:_I:=0x62cf735a80e0c3c3c560c383c37dc980
def wQ:_I:=0xad8b8b293760ef9567c2e3a00ea10e20
def wR:_I:=-0x1195d1ed2a8430e98c26cd29b3fe620f3
def wS:_I:=0x20a7a16ca094c7ad7f1c39d8bf752c9a0
def wT:_I:=0xd378555f6f328996e33b806a821c1440
def wU:_I:=0x3b4945364d53a8a8a9a0754f0ee51280
def wV:_I:=0xa8a2e700dbf3a6da10014dadad3640
def wW:_I:=0x1a597418225e12121280342323107a00
def wX:_I:=0x545173806df9d36d0800a6d6d69b20
def wY:_I:=0xd2cba0c112f090909401a1191883d00
def wZ:_I:=0x5a6a7a25b1ed4c8c18eb3e4599865fed
def w00:_I:=0xd27989a1776cceafae6e06576b8f1840
def w01:_I:=0x13211024bd2070ee81fe15be9d83dabc0
def w02:_I:=0x41b696ac88294c3cbb76b4f7012ed520
def w03:_I:=0x1752be8d4d69035c43d544632592b3860
def w04:_I:=0x2dab5b778c67e77bcc52b986b8c7e8520
def w05:_I:=0x1dccca5bb9c516a517715bff0363b61e0
def w06:_I:=0x363b9b7ce14e4adeb06ce7220492546a0
def w07:_I:=0x200df16dea80342acce22f284ba9fd9ae
def w08:_I:=0x55f62b16fce301e6ca9ba66983bd3eb0a
def w09:_I:=0x647ddcf061683bae42cd8de4777fdd8a
def w0a:_I:=0x75b6eb350fee6d10992cbc2a02283470
def w0b:_I:=0x5c6221e4460b202fb38a83dbd13406e0
def w0c:_I:=0xbb7e77df375fbd96cca0714bba7386c0
def w0d:_I:=0xae51bdd32630b48dc360573a28eb49c0
def w0e:_I:=0x76928a6c9aa751515340ea9e1dca2500
def w0f:_I:=0x2b3bf0a57745726c813d690b55459f220
def w0g:_I:=0x133dc2863f8268a759d0d918b6c4d84
def w0h:_I:=0x128f3ae9b5ce670318431988cee00dfc
def w0i:_I:=0xddac19dcd1248a58bb0696666b71a150
def w0j:_I:=-0xfc8f7bee257e7b464b7039b6d6b3de5
def w0k:_I:=0x418a9eeddb3dc7f8f25d6ad6684388640
def w0l:_I:=-0x217f49a575cd693a164484a17d2a9f2e
def w0m:_I:=0xc09adc5e5304bf9117f51b3bc2d4270
def w0n:_I:=0x56c5c5949bb077cab3e171d007508710
def w0o:_I:=0x2a28b9c036fce9b68400536b6b4d900
def w0p:_I:=0xe304a6036aecd8b1e860bf806f0c3dc0
def w0q:_I:=0x11765771414253af527cd8d0508387a00
def w0r:_I:=0xa9f42cceddab8e27c42150490890ac80
def w0s:_I:=0x23183472181934f5dc4cba4b50b0724160
def w0t:_I:=0x1c43c26fc916344848f06efd54a24f0260
def w0u:_I:=0x9479d74dae733818c218cc4677006fe0
def w0v:_I:=0x7c7f1b4b86b1144dd992ccac8fcadc154
def w0w:_I:=0x25c588cf4c307a3294ef2c6562867d7fe0
def w0x:_I:=0x5424379bb2ef9b5b9299aecc2392b2fc0
def w0y:_I:=0x40b40607afe3985abe0c57261373451a0
def w0z:_I:=0x2830a7807951adada791ddba15fbf1ed00
def w0A:_I:=0x38b67e209003375ca95e72f09ed2de4d6
def w0B:_I:=0x69882781f2ebd1f5342fcb7f4d1b7c42
def w0C:_I:=0xced6bd6e5e62d35145fcafeb71c4bc34
def w0D:_I:=0x13562368f04ba7709039ce9c4889f3c720
def w0E:_I:=0x2131b0c0674b81c3c44e81ae43ac41b100
def w0F:_I:=-0xa9cae1e156a5a54200c3fdef746bbfb1d
def w0G:_I:=0xfecbbdf7c5bae734cd7a13168cfc00
def w0H:_I:=0x1f9e8b50293daf48e3003e90907a2c0
def w0I:_I:=0xee23e0972d145d89db4f4f4f52214600
def w0J:_I:=0x5a9d7ec0be372569a6448fbca38c80
def w0K:_I:=0x1039054257fc4821545f1e6756886dc0
def w0L:_I:=0x2cb6b91394de91783c3c99ed3a8cc7c60
def w0M:_I:=0x223168f6c9685c0b113cc9ece35ffdb0
def w0N:_I:=0x482730385c75d2a5480ac05815d38324
def w0O:_I:=0x1f4218407dcb5acd6a41ca15847b4820
def w0P:_I:=0x7d2832af50616f57f00a66d75a188420
def w0Q:_I:=0x83192b96acf92567026d361f87b31440
def w0R:_I:=0x2776c9ce466466c0f0b4a130642ad48c0
def w0S:_I:=0x13944d4ff8d1da54c8642f49c6099cbc0
def w0T:_I:=0x363ffe2cb34010844e5cfd945ef720b02
def w0U:_I:=0x189b8254711f57fdd9bcd9f554688780a
def w0V:_I:=0x1286e5a0f82a24b4b50224a8b4a795c80
def w0W:_I:=0x307e0c22b2489fbbbdd41e77314cc6600
def w0X:_I:=0xa3c78f6318717a202260425f4e17e5c0
def w0Y:_I:=0xaf162295c0bfb615212a666cf7d5aaa0
def w0Z:_I:=0x2e6ffcf2c955e6cbaedb5834cf2487b0a
def w10:_I:=0x3544e0c53078b7f32dcbf6c341d093b00
def w11:_I:=0x18a47880b30f7c96c64c83dca0718fec0
def w12:_I:=0x7e7e9cd7a46f8de0cb7f1d13c428ee000
def w13:_I:=0x75c9291b131150bafbd9200c82c748ee0
def w14:_I:=0x2fe8a43b2f46dc762987db6cd63f49340
def w15:_I:=0x297409520a70a244e5008a433e79c7b00
def w16:_I:=0x21e7edce22b8fcb48958375a199263f8e
def w17:_I:=0x44810933529bdb39b27c164a152bdc7b0
def w18:_I:=0x20c54f76ed9ee3fc792eb56b3421c4320
def w19:_I:=0x106a133e0a11f911fb1bf99a373c07ff0
def w1a:_I:=0x15b6e9f856011e550534652ff55bf0ce2
def w1b:_I:=0x236ce5d067ea10dec913129843a49170
def w1c:_I:=0x2cb32f8996a7a1f7a32a09fe8515912d0
def w1d:_I:=0xb4912e986dd473980675c98806a6e490
def w1e:_I:=0x12681eb46ed5c8576b55bb4ec307c54d
def w1f:_I:=0x2413981c2e3ae952a405602c0ae9c192
def w1g:_I:=0x9e44b949030305a949c61716918df54f
def w1h:_I:=0x5159693b51f5704e08a35ab306db7e9f0
def w1i:_I:=0x4caa6c66603ae24fe16d1ed44a7a8be4
def w1j:_I:=0x5fe812dbce382b8d05b4410de9e62654
def w1k:_I:=0x5b641e90527f8295d0e4e7e019b3f688
def w1l:_I:=0x40a8102e430b7fa4fd1ad34997110880
def w1m:_I:=0x4cdc3c238babc3e0674085d2d1fa69e0
def w1n:_I:=0xca893af088797714c08d0732363e1020
def w1o:_I:=0xe37d87b930e982864478792eceff60c0
def w1p:_I:=0x8d8d9c2edab4626a350e7fa9cee5b680
def w1q:_I:=0xe04a71ecbfa35b7a82d555ec5700c4c0
def w1r:_I:=0x83bf4478abd65a5a5c8104afaf526200
def w1s:_I:=0x9e18b890ce346c6c6f0138d2d262dc00
def w1t:_I:=0xbc314112e95f06e0d7c6179fa3c77c4fc
def w1u:_I:=0x55ba8f078c4c4dbbb2a0a1d6e42ce4e02
def w1v:_I:=0x9f865f7115e772f5a23c575544ee0346
def w1w:_I:=0x138a9d0f43b53e6218d83ec285e948d9c
def w1x:_I:=0x322d5893f57223696a3b2348e945e05300
def w1y:_I:=-0xe49ba90b28b67bdc1df86b1e23eafac57
def w1z:_I:=-0xa8d178e4cb5b6f2874a7b190598a13c5
def w1A:_I:=0x2b6dd3f0ac023caa0a68ca5feab7e19c4
def w1B:_I:=0x38e18ce585635b93be665a2bf80c7778
def w1C:_I:=0x13c89729206060b52938c2e2d231bea9e
def w1D:_I:=0x24d03d68ddab90aed6ab769d860f8a9a
def w1E:_I:=-0x5fcc011b2200ead342a2deba27c6bd97
def w1F:_I:=0x419eb0e12da8eaa4ef4cefe38bc16957
def w1G:_I:=0xdb3683d76ebf8a523b26adb9dd5927f0
def w1H:_I:=0x1b66d07aedd7f14a4764d5b73bab24fe0
def w1I:_I:=0x956c9326005fe273b8ad9fcce1d1c460
def w1J:_I:=0x14a985b08303c9abf97546640abd396
def w1K:_I:=0xb19065f645fee2cc0bd673609a6918aa
def w1L:_I:=0x5e9ffee069f77856718e2b96bdeb4d6
def w1M:_I:=0xd0b99f557d571a658524b9ee2318ba00
def w1N:_I:=0xbac2a125587e8b39042dd76aff337740
def w1O:_I:=0x418c95cb567c92b381369b0fc3d98a20
def w1P:_I:=0x3e941957a830b7abf805336bad0c4210
def w1Q:_I:=0x9ca26a7fc68ed2a643217a4e304ce5e0
def w1R:_I:=0x1b1fff1659a00842272e7eca2f7b90581
def w1S:_I:=0x4e51353fe34769532190bd27182672f0
def w1T:_I:=-0x2bc588a5702fed85484a999b3df56aa80
def w1U:_I:=-0x11f6403516602c079c7e89c2e775438c5
def w1V:_I:=0x11f6403516602c079c7e89c2e775438c5
def w1W:_I:=0x16df53cea63d753dea70bd0755d169325
def w1X:_I:=-0x5eb5ce794e0f6e3a5c4a15a49083735e
def w1Y:_I:=0x1087fad224f5b174b60a80d2c7fe3653a
def w1Z:_I:=0x25cac1b063bd0846a1e912513842ff20e
def w20:_I:=0x10857d4b2401149e52e908c8cd4554a93
def w21:_I:=0x1d27319dac53f8f8ce9d95e59d49670af
def w22:_I:=0x3014ea24dfc04e40335346bc717efc685
def w23:_I:=0x13c3171219c68d8d8de0271a5a4c5b80
def w24:_I:=-0x87dd627d8107a60c4efbad15ba94145
def w25:_I:=0x1a30a23f71387ecff8c769d2c8398f70
def w26:_I:=0x2894b4a278aae7b2da1c2fe21eb683a0
def w27:_I:=0x35ad05c23147271ad67fe4cb82d34b58
def w28:_I:=0x338fbf0e8a6f403d00b71e6032f440c8
def w29:_I:=0xab6e4475908908b791fa1d34bec20390
def w2a:_I:=0x2dbcdfdd510049fd47153c6a9bdc1997
def w2b:_I:=0x3104666ddc8e879582e478726de3574380
def w2c:_I:=0x83153ddbb67b8ff1e4bad5acd08710c80
def w2d:_I:=0x2ceb37b2e12e3ed217555faa7f54f39b20
def w2e:_I:=0x948b954cf7bde3a13737ae7d210a98680
def w2f:_I:=-0x3e39035eb69b9e56ee7058c7600bfb757
def w2g:_I:=0xbaff12003b7ce0233239b4422f2d08c0
def w2h:_I:=0x7711f04b968a2ec4eda7a7a7a910a300
def w2i:_I:=0x693881a129192cb5952dae44adf021c0
def w2j:_I:=0x698edbf0573a2938bcca9ded62bc43e0
def w2k:_I:=0x1082b3d8fb3eeadbb083be8b0c83d0840
def w2l:_I:=0x83e8500879983b4acf4ad21085ccbde0
def w2m:_I:=0x5280965b3927d968ec9a704ea40dd920
def w2n:_I:=0x99ee1431fc13453ace86c8c5b626c20
def w2o:_I:=0x52171f9b83c1e0e5939ac1acf4b7c0
def w2p:_I:=0x1aab8b37bde1d3f2f813cee4d00531c0
def w2q:_I:=0x35b1b3ee3c81df0b59cde2595cadf000
def w2r:_I:=0x16fed8bb6fb0a06204a439dde37d74a0
def w2s:_I:=0x500b28065edff11d6c4e167c7fbe6a00
def w2t:_I:=0xde2badfcdc95f6b68478af4c540cd744
def w2u:_I:=0x2320b38670e86cf82901e5593548914ba0
def w2v:_I:=0x1140eecc2534cb6b5e3be010060f44890
def w2w:_I:=0x81b3d1f065d0574583b83b21ffd0dd660
def w2x:_I:=0xd82bb33b545b3c1e86330d38aa5c1baa0
def w2y:_I:=0x859d4d7debc10acf472d80849994ae60
def w2z:_I:=0x12e423106e28ea360728880dabde460
def w2A:_I:=0x56be1ce3158852a4704295a20681d40
def w2B:_I:=-0x63da426bb7fffcdb97baa653fd68d907
def w2C:_I:=0x59a203edbdc973f43de528e15a75c2180
def w2D:_I:=0x17fbfc333fc35d7c6a4d42156af8473dc
def w2E:_I:=0x25657718b18b90d2ac4e23df73a47e790
def w2F:_I:=0x251e75d36b9cce06308633119dc01bf8
def w2G:_I:=0x203a5251ec802cdfad37695bd4f58f1c40
def w2H:_I:=0x1ab86df8ffa9503d4da4f7ce1927aa9420
def w2I:_I:=0x61cea3e7e6286947ae2a77d458efbbce0
def w2J:_I:=0x1e87b3f6e0245600b95c4515feec5df220
def w2K:_I:=0x9ce8cb5f46abafa439a17a4834b441960
def w2L:_I:=0x9479d74dae733818c218cc4677006fe
def w2M:_I:=0x1afa4004719774cc4f8e78839ed62c98
def w2N:_I:=0x28690a1ce9e72fc71e30c40dfe6aa5500
def w2O:_I:=0xd6b41708c51c9c6b59ff932e0b4d2d60
def w2P:_I:=0x62d33a53b084530ce8376855f5dfaca0
def w2Q:_I:=0x132928fde7ca7a485311a051949634be
def w2R:_I:=0x267b850c7f04d14eb3a1b2316d89b08
def w2S:_I:=0x62a8f883affb00e259c392f8fa6b135e0
def w2T:_I:=0x2e12be70de196a77dc1e2f14fefb70ee0
def w2U:_I:=0xb944f849b1a56f0f12156e970e8bd9d00
def w2V:_I:=-0x34c175c77f8c92bca474677d1bfb262d9
def w2W:_I:=0x169225d30dba8e7300ceb93100d4dc920
def w2X:_I:=0x21f3617250755b18ac663312613d1f5c0
def w2Y:_I:=0x1386a63736c838a35fd44a432a52ca00
def w2Z:_I:=0x335ddb691360ad8d4e09c0d8b864a460
def w30:_I:=0xeedc53484ac06b241aaa322472d82b20
def w31:_I:=0x20da2ad97270299fdf9883416ed97240
def w32:_I:=0x34d9b2c66f350c179b848732f91f5f40
def w33:_I:=0x2953f860c98154eacc2be28f05bb2b460
def w34:_I:=0xae28b243586ed39d509689d95270ede0
def w35:_I:=0x25df82fdcdbed81d4beab12d24415ddb
def w36:_I:=0xa53de958ca2071a8a06588f53d5bbf60
def w37:_I:=0x3cb82764d87eb1e78c8586287268be0
def w38:_I:=0xc1f8308ac9227eeef75079dcc5331980
def w39:_I:=0x49122bf27a3fd8c613b78f3df4730d50
def w3a:_I:=0x2f494cf93b6a7db66fb5479dd9cc5cce0
def w3b:_I:=0x2c249833e5f968e63970c68fc0cf13aa0
def w3c:_I:=0x414f42d941298f5afe3873b17eea59340
def w3d:_I:=0x208eea7acf858c417ca2619906d26597
def w3e:_I:=0x8f6eca53f358b4f3459c61cedab9465d
def w3f:_I:=0x1e00924407350528649742e4c3ca19a0
def w3g:_I:=0xa20c60661ae03e68cbb4f6d907d70690
def w3h:_I:=0x14e103c72b8289950c90a34184d515d9d
def w3i:_I:=0x17a4a67c9db53edb37daa3ceece62e670
def w3j:_I:=0x4ac85b9e0ad401598809f35c8c2196281
def w3k:_I:=0x16db794b4858f9a72a49838b66a6dc1e0
def w3l:_I:=0x17d42e43d899fc8bb06dba492e5302e80
def w3m:_I:=0x1c27e1bc1b114f7f2d3281d7d89dfe540
def w3n:_I:=0xae01d5e79dda5db65337391a716831380
def w3o:_I:=0x13059c3dcbc954666abb8ff01a0f9caa0
def w3p:_I:=0x239667fad5bf1e2ac661997e8606813e0
def w3q:_I:=0x5dc648c1796210683ec55e408d71d860
def w3r:_I:=0x15b0f23ff0aa14b757206328e42d6c300
def w3s:_I:=0x273ec604087479d634ec9f9ebee3957a0
def w3t:_I:=0x5b5de3afd2ddc92f044728e577db8ce0
def w3u:_I:=0x234c9929abd0a411ae942187bfc5b060
def w3v:_I:=0xaea3d4f2c1b4766ea8f3f1fbd5e00180
def w3w:_I:=0x19f0c3967ac344a780be7239fff692ae0
def w3x:_I:=0x657317558be0c95347d6bf9800cdb240
def w3y:_I:=0x5fe1a404e83d7f365a2f0e80f96e3a20
def w3z:_I:=0x101593d5bcf3d971f257e8d953733e260
def w3A:_I:=0xfd041736e3e6a6001875770ec4f2eee0
def w3B:_I:=0x6dea0f25d552a8d2cb845d5207427900
def w3C:_I:=0xb9c6bb9408fb0aa884435429e49ef1c0
def w3D:_I:=0xa8d178e4cb5b6f2874a7b190598a13c5
def w3E:_I:=0x685c7a979e1c8b7667f9828ce2328aa1
def w3F:_I:=0xe674e8ae1f2fab2ef49609ff6757ba20
def w3G:_I:=0x34d6fbdc5f0d88f1800cafc41d753a3e
def w3H:_I:=0x72fab792969cb4ab27a8e1ecb55539b0
def w3I:_I:=0x15609c3679e59d2f97010f4cbeaa04ec
def w3J:_I:=0x683bcc44d822d5a7137dcbcd2803ee40
def w3K:_I:=0x5b5248c73b081b6bc89af4375c4c6f1e
def w3L:_I:=0xadfd1467e4fe273c8ba650ada743a17e
def w3M:_I:=0x4f198f96c3dd78e703d675f99cecd43c
def w3N:_I:=0xbff151684e91d99fb8c56ad33303a370
def w3O:_I:=0x1b45326f202db0b2826142e6aa558480
def w3P:_I:=0x14db2d4016ccb0adee0aaab4aefdea06
def w3Q:_I:=0xd7fdaca94cfae160b69b7dc36fd0c49f
def w3R:_I:=0x524a60304396c97d5efc41dbbbe80f86
def w3S:_I:=0xc6d2d4070d75c88c2e1abb29a057a860
def w3T:_I:=0x418db2b450b37e0165686a702c5644d8
def w3U:_I:=0xade1803a5faf35c2e588061bf23ae440
def w3V:_I:=0x2d55039d0f10548f559ea79deb1e43b0
def w3W:_I:=0x24a9044847d3000f26e062d507ad9150
def w3X:_I:=0xca71cfc6d9d0e67b182d7239ff3a353b
def w3Y:_I:=0x17bc85ac4101287a89061baec6b7b022c
def w3Z:_I:=0x178cfde5061c6aca10730534854adba1c
def w40:_I:=0x17a8979798d41127679e9a679b52c54
def w41:_I:=0x9d995a78f307224ecc09a58e7754922c
def w42:_I:=0x8741a78af828657427b3a75f14d5ace5
def w43:_I:=0x2e06237c15b5406a4424df6ef97090d4
def w44:_I:=0x2c90ede82d122923704031ccac346e058
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r1o,r24],[1,1]⟩,⟨[r24,r1o],[1,1]⟩,⟨[rbC,roo],[1,1]⟩,⟨[rwW,roo],[1,1]⟩,⟨[rol,rom],[1,1]⟩]
theorem Q5:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[rfu,rps,rpt],[1,1,1]⟩]
theorem Qd:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[r0s,r6z],[1,-1]⟩,⟨[r0s,ren],[1,1]⟩,⟨[ran,r0s],[-1,1]⟩,⟨[ran,r6z],[1,-1]⟩,⟨[ran,ren],[1,1]⟩,⟨[r0s,rcx],[1,1]⟩,⟨[r9V,rcx],[1,1]⟩,⟨[r0s,rbg],[1,1]⟩,⟨[r9V,rbg],[1,1]⟩,⟨[r6z,rbg],[1,1]⟩,⟨[r0s,r7x],[1,1]⟩,⟨[r9V,r7x],[1,1]⟩,⟨[r6z,r7x],[1,1]⟩]
theorem Q4:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r44,r0w,r54,rhG,r9q,rjt,rhH],[-6,-6,10,2,12,10,1]⟩]
theorem Qe:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL],[14,5,6,1,2,2,1,-1,2]⟩,⟨[r2m,r9g,r2,r3,rjx,r7,r27,rfn,rjy],[2,-6,14,6,10,2,6,12,1]⟩]
theorem Qc:WidePrice73.allOkay73 8 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r2m,r2,r27,rCr,r7,rCs,rc6,rwe,rCt,rj],[2,14,6,10,2,1,6,12,-6,10]⟩,⟨[rgh,rhZ,rwY,rwZ,rg1,ri0,r1r,rx0,ra,rx1],[12,2,-6,6,6,6,2,16,14,1]⟩,⟨[r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[rfm,rjz,ra,rjA,rg,rjB,r2O,rdf,rjC,rjD],[6,-6,14,16,6,2,2,12,6,1]⟩,⟨[r44,r9v,rx2,r3,rx3,r1,r9q,r9M,rx4,rhH],[-4,24,20,56,8,8,8,4,24,-1]⟩]
theorem Qa:WidePrice73.allOkay73 9 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2M,r0F,r7,rx,r6,r2,r1,rc,r5,ry,ro,rh,rF,r0],[1,w0l,w25,w26,wh,w0a,wC,w1l,wa,w0m,wG,wH,wI,wP]⟩,⟨[r2M,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,rN],[1,w0l,w27,wh,w28,wC,w0a,wa,wP,w29,wG,wH,wI,w0n]⟩,⟨[r2M,r0F,r7,rx,r6,r2,r1,rc,r5,ry,ro,rh,r0W,r0],[1,w0l,w25,w26,wh,w0a,wC,w1l,wa,w0m,wG,wH,wI,wP]⟩,⟨[r2M,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r0W],[1,w0l,w27,wh,w28,wC,w0a,wa,wP,w29,w0n,wG,wH,wI]⟩,⟨[r2M,r1e,ru,rk,rc,r1,r7,re,r0d,rb,rs,rlF,r57,r0,r9G],[2,w0o,w0p,w0p,wv,w0,0x5bc0349eb24c956ae4a8fccc9ac68800,0x6810c399581cd1b1730a291efe859860,0x895672d04e39b9721294a9dec9b0cbc0,0x5750722c1cdbf683e8ff2088994edce0,w1,w2,w3,0x6e4e7488e4e59103a1c2667eedacb620,0x2b1918eadd44c6af1da27673e1a5c997]⟩,⟨[r2M,rj,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r23,ri,r0,r6X],[2,w1m,w00,w1n,w0,w1o,wj,wk,w8,w1,w2,w3,w1p,wQ,w2a]⟩,⟨[r2M,rj,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r0W,ri,r0,r6X],[2,w1m,w00,w1n,w0,w1o,wj,wk,w8,w1,w2,w3,w1p,wQ,w2a]⟩,⟨[r2M,rk,r0n,r1,r2,r0b,r5,ri,rb,rs,r1V,rgs,rj,r0,r9r],[2,w1n,w00,w0,w1o,wj,wk,w1p,w8,w1,w2,w3,w1m,wQ,0x28ed763ff580f7adfe0373dc340132fb]⟩]
theorem Q6:WidePrice73.allOkay73 15 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r2M,r7,rd,r0A,re,r1,ra,r8L,r5,r4,r9,rs,rC,rJ,r5o,r0,rt],[2,w2b,wl,w2c,w2d,w0,wl,w2e,wk,wm,w5,w1,w2,w3,w0q,w4,w2f]⟩,⟨[r2M,rag,rc,r7,r6,r1,ru,r68,r4,rg,rs,rC,rJ,r26,r0,rt],[2,wa,0x91db7f3dbff466f6fa4a0cc08b714c70,0x60218c9c2a754b1a06bea88fed830860,0x71c6e0c43a6a46709fa3592a227ad210,w0,0xb6ab404477db9423d35596335a606d90,0x4cf70a18fe09a29d67436462db13610,w8,0x513d74da087bff3e46261329ab5380a0,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r7J,r6,re,r1,ru,r3,r8,r4,r9,rs,rC,rJ,r0A,r0,rt],[2,wa,w2g,w9,w0,w2h,w2i,wv,wm,w5,w1,w2,w3,wd,w4,w6]⟩,⟨[r2M,r0A,re,r7,r1,rc,r6,r74,r4,r8,rs,rC,rJ,r3,r0,rt],[2,wd,w9,wT,w0,w5,wq,wa,w8,wD,w1,w2,w3,w0b,w4,w6]⟩,⟨[r2M,rgt,re,r7,rc,r6,r1,r3,r68,r4,r9,rs,rC,rJ,r0,rt],[2,wa,w9,0xe052f84be4ddd0bf06e7ffba66af9980,0x4823e822c2feefd0cd4cf49ef37897c0,w0c,w0,0xb1dbcfa2e7faf9f9fce15fed2caf3780,wU,0x392c3839c3180f792ce8b1f43aa97940,0x2118dcadf8b7778709ea0e8cc24ef460,w1,w2,w3,w4,w6]⟩,⟨[r2M,r7k,r7,rc,r0A,r1,r3,r6,r4,r8,rs,rC,rJ,re,r0,rt],[2,wV,wT,w5,wW,w0,w2j,wq,w8,wD,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r7l,r7,rc,r0A,r1,r3,r6,r4,r8,rs,rC,rJ,re,r0,rt],[2,wX,w2k,w5,wY,w0,w2l,w0d,w8,wD,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r3K,r8,r7,r5o,r1,rc,r6,r4,rg,rs,rC,rJ,r26,r0,rt],[86,w0r,w0s,w0t,w0u,w0v,w0w,w0x,w0y,w0z,w0A,w0B,w0C,w0D,w0E,w0F]⟩,⟨[r2M,r7J,ru,r0A,r8,r9,r1,re,r6,r4,rs,rC,rJ,r3,r0,rt],[2,wa,w2h,wd,wv,w5,w0,w9,w2g,wm,w1,w2,w3,w2i,w4,w6]⟩,⟨[r2M,r3K,r6,r7,r8,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[86,w0r,w0x,w0t,w0s,w0v,w0w,w0u,w0y,w0z,w0A,w0B,w0C,w0D,w0E,w0F]⟩,⟨[r2M,r0A,r74,re,rx,r1,r6,r7,r4,r9,rs,rC,rJ,r8,r0,rt],[2,wd,wa,w9,0xcdaa2ec75ab472823ac7f4fe4938540,w0,wq,w0G,wm,w5,w1,w2,w3,w0e,w4,w6]⟩,⟨[r2M,r3K,r6N,r7,r8,r1,r6,rc,r4,r9,rs,rC,rJ,re,r0,rt],[2,w0H,w0H,0x6f0fa84c955bba9ee4651988567ab00,0x94372d07c15125a5a8112545a53cae40,w0,wq,0x16bc2e75828e8deeea9c92dd11b9b300,0x6a93f1e70388715b0f9913b61c685e00,w2m,w1,w2,w3,w2n,w4,w6]⟩,⟨[r2M,r6,r8,r7,r5o,r1,rc,r3K,r4,rg,rs,rC,rJ,r26,r0,rt],[86,w0x,w0s,w0t,w0u,w0v,w0w,w0r,w0y,w0z,w0A,w0B,w0C,w0D,w0E,w0F]⟩,⟨[r2M,r7k,r3,r7,r8,r1,r6,r0A,r4,r9,rs,rC,rJ,re,r0,rt],[2,wV,w2o,w0G,ww,w0,wq,wW,wm,w5,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r6,r7,r3K,r8,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[86,w0x,w0t,w0r,w0s,w0v,w0w,w0u,w0y,w0z,w0A,w0B,w0C,w0D,w0E,w0F]⟩,⟨[r2M,r7l,r3,r0A,r8,r1,r6,r7,r4,r9,rs,rC,rJ,re,r0,rt],[2,wX,w2p,wY,ww,w0,w0d,w2q,wm,w5,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r3K,r7I,r7,r5o,r1,rk,r68,rc,r4,rg,rs,rC,rJ,r0,rt],[6,wg,0x240331cfb0351e50025ec7e1efcce3368,0xbbff9571a95ee1cd92fdf423e86ed288,0x16ce40edb03a4cfcf20cd16800d22c78,we,0x123eda360aadb082943a637f81a0a37a8,0x79a4df5171cb1f048f1b47d65220f870,0x1d02b3bb79406b3109815285feee7f760,ws,0x128e9da8ac1c6fa1224e03db99b22a600,wb,wc,w7,wn,-0xd66dfac02bd0092258c154605b2e6cb5]⟩,⟨[r2M,rah,rx,rk,r7,r1,r6,r68,r4,r9,rs,rC,rJ,r8,r0,rt],[2,wa,w2r,w9,w2s,w0,w0c,wU,wm,w5,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r5d,r6y,r7,r26,r1,r4,rc,r5o,rg,rs,rC,rJ,r8,r0,rt],[150,0xe8f428598cc097172a48f3e33275b148,0x3f7a31b5f5e1b43425d956a81803ab38,0x14cab3547bc05be0a039f3e7fd331c2550,0x49a67347f1f8267789d1b0912643d49b50,0xd92523b35c0b2f52340bf3df9597680d4,0x70dabd1f44a4c83f04099df504284eda0,0x3f47781e728236567291bf97ca4a705b48,0x1a09f45259ed9c9bcdf99086a71177b60,0x40e554ea97078c1f6d094353f811f49bd0,0x62eaf3cda1e1e389ce1bce6e1af8b9516,0xb811330c5459d36a315951139e4db502,0x168c3f119ce4d1d3a6835c1b86d218fb4,0x724fa04e06c2f39caa3502bd462c3164f8,0x39e58d970783b2b4b5a6b28f348bb41100,-0x13bdb358a319a16e6d239267eda0aae4fd]⟩,⟨[r2M,r0A,r7J,r3,r1,r4,r8,r7,r9,r6,rs,rC,rJ,re,r0,rt],[2,wd,wa,w1q,w0,wm,wv,w0I,w5,w01,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r5d,r26,r5o,rhI,r7,r1,rc,r4,rg,rs,rC,rJ,r8,r0,rt],[310,0xa8486f3765df36b725335d98472565f8,0x65f5207e3c148fc53a987fc4c49a585f50,w0f,0x1bc575bf9b92bed6d08f15e98a819ae88,0xde03df6ef0ea09eb9c97d27bc018bb150,0x1c0c438b6f16c72dd163ad5df2416c5f94,0x6f1b091b780db1a74c3f53e7798f1a7a18,0xe93b86da3887bff9b302cefa5dece73a0,0x5ec67be22ccc822a39e209f804fe914570,0xcc6e19fe4e8e91faa9f53327d1575cdb6,0x17c67cfe647ecd70eaa411f06694b42e2,0x2e994f2466616d6013dc46e38e189a074,0xc9b1a770c08c3073a87e9907ad8d9a17a8,0x77a735af98102d0f11032cc18eba520100,-0x2779c4d03148cd120fb2daa2376591e1ad]⟩,⟨[r2M,r6,re,r0A,r3,r1,rc,r74,r4,r7,rs,rC,rJ,r8,r0,rt],[2,wq,w9,wd,w0b,w0,w5,wa,w8,wT,w1,w2,w3,wD,w4,w6]⟩,⟨[r2M,r5d,r6N,r3,ru,r1,rc,re,r6,r4,rg,rs,rC,rJ,r0,rt],[2,0x113f34b75c5031107bd1967d6614180,0x2dfde1e8f62b2d814a2ee6a3bae0400,0x16944fb28ec396f143e167d67a252ec0,0x9b477ff059376308b8fff816b28a08c0,w0,ww,0x265d8e74b99c30c47b45bcb2b02e9420,0x156f76fc44763be3c63d7b26a81cef00,w8,wv,w1,w2,w3,w4,w6]⟩,⟨[r2M,r5d,r6q,r7,r8,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[1830,0x8eb6f6a03416b67e95067d80c94485ce8,w2t,0x12c46aebb8656213dee8ea1b1b5df091df0,0x473b18db2d65277a2b489fb0a247938a958,0xa592b8058fc8874847af838daedd0c23b4,0x2fd1028d05ae980cf5b34c25b0e1ef405e8,0xf6432cccc7b4f24bbfe9c820db3760a70,0x560d3034a4573f167314220ad32b88eca0,0x309d7eab497f91ae0c9f6440ba6cd745f10,0x4b6cc04ccb6f70b2ad286700c15da6e7a6,0x8c59ea1fcd1e179a926db4388f1b406b2,0x1131567d6e081331622a8fd4fd33663f94,0x2dce57183ba6dafe0b1d4b265cdc528a0b0,0x2c256f298f546b76974f1b59fe7752e6900,-0xe7e9f6a22f3e8db8aaf9039116146da295]⟩,⟨[r2M,r7k,ru,r7,re,r1,rc,r0A,r6,r4,rg,rs,rC,rJ,r0,rt],[2,wV,w1r,w0J,w9,w0,ww,wW,w0K,w8,wv,w1,w2,w3,w4,w6]⟩,⟨[r2M,r5d,r6r,r4,rg,r1,r7,r5o,rc,r8,rs,rC,rJ,r26,r0,rt],[4030,0x14b21129a43c894548223556e83599f350,w2t,0xbd805d914dee4bfae172482b6c507bdf20,0x6ea2613dcac9dcda6f94eca251c7c79df60,0x16c9f6e14a4281d53a20fcdc54d5280da84,0x2ce74eeea89f95991780fa39167a33159c0,w2u,0x6b1685b154bcf9e3fe3a167079a0be4df90,0xa01458f26a2cd7469a634c574f1355056f0,0xa619751e9fd3d69baa1739905a16fb723e,0x1351458eb1a706ebbea54e935358d2657a,0x25dc904d932f28de1022f998e373fd25e4,0x6773b7cac6479e73ae661a13348998c6000,0x6137db9eab8d249c3dd2945d43f762a0d00,-0x2012efe9280b269eacc151a3cd0286875c9]⟩,⟨[r2M,r7l,ru,re,r1,rc,r0A,r6,r4,rg,rs,rC,rJ,r7,r0,rt],[2,wX,w1s,w9,w0,ww,wY,w0K,w8,wv,w1,w2,w3,w0J,w4,w6]⟩,⟨[r2M,r4A,r6y,r7,r26,r1,rg,rc,r5o,r4,rs,rC,rJ,r8,r0,rt],[1790,0xcbd5a34e5b28843444ffd566cc26fb1f0,w2v,0x1cbd62135d2b0a70e85cc8a238ef9f1a980,0x37590c49382ddb5c45ac92fe2c23514fc20,0xa1f43bb18173023a1c26c805b0a30eac04,0x3b4883da03c6a8a1f656f76872b7bd4f660,0x34a2f92e5de77f85bcc210f5966428d5f10,0x10fe7b22e3348bc36dfb81c8febf008120,0x542bad0db887b33788583d46bdc4768b20,0x49c6b3b408bcbdf8e9b9016dda842c597e,0x89488fac654fcb8c008a1500c3ef4a33a,0x10d1223d22e220c330752c29dd164c3b64,0x534de8706926920707e777a1d335bfc2170,0x2b2e68892d12398d2de1a971350e986ed00,-0xe6b912d3120ffabbabe91ad48b2bea0c29]⟩,⟨[r2M,r0A,r7J,r3,r7,r1,r4,r8,r6,r9,rs,rC,rJ,re,r0,rt],[2,wd,wa,w1q,w0I,w0,wm,wv,w01,w5,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r4A,r6W,r8,rx,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[930,0x619d074d109d4b5b6a6b033926cc8f4f0,w2v,0x28572471e95cdcd1c45eb3e94d0f3ec0930,0x7c087fc595b351a5450f645949c9fc95c0,0x5424caa24d445589742b0819d6c4451ebc,0x13880be6001932407ce0fbffad2aafde450,w2w,0x2bbb2948ea9973fed19086cef19c6b5ae0,0xf2b2b9c1b939a4a28049a670daf710bc60,0x2654a4dfaebabb5effddf9977740616922,0x475376fb2d7c6852bfec35d133be1c8a6,0x8bcbed6d332448203b94d4aaaa49ce15c,0x1adbc5811b994235eb43e1671ed8b6ff8e0,0x166f5a10ec830872d33098644ac2ef60300,-0x766d4e7093da67362f188fe6a630b5a507]⟩,⟨[r2M,r74,r8,r0A,r3,r1,rc,re,r4,r7,rs,rC,rJ,r6,r0,rt],[2,wa,wD,wd,w0b,w0,w5,w9,w8,wT,w1,w2,w3,wq,w4,w6]⟩,⟨[r2M,r4A,r6N,r3,r1,rc,re,r6,r4,rg,rs,rC,rJ,ru,r0,rt],[2,0x12f8b9fce58b692bbb668bf056afb40,0x2c445ca36ceff5660a99f130ca44a40,0xc56c865aff3f9cf7a5cf67c05894080,w0,ww,w9,0x100bb682f79d2c8e9f8bfc1f7836a780,w8,wv,w1,w2,w3,0xab72c15c3fc291082d14752c423cdf40,w4,w6]⟩]
theorem Q0:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r2M,r4A,r6q,r7,r8,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[2730,0x11d6ded40682d6cfd2a0cfb0192890b9d0,0x8a07766129a65b5af1df0080307a2448,0x2bfd852cf219a8672c4124069350c4f5b40,0x75659284bf375742e49a10ba5a9f54dbe50,0xf700a568d24cb9071b33ff0186f5d328ac,0x4f5450decbeb6ff925bd4433e2e3a08b730,0x1772c761479b5a5ca74c76d902f0d9d180,0x805f37205e150a2e1497bd46b4baa67e60,0x5884810ff8ba6d515fa97deac3bf2152120,0x7084dbb9e82426065a72d46a0b7aec662a,0xd1605d446cbfc6e264ef329fea78644be,0x19a5ee2408dde1e0c09bd25f4fc22f9dcc,0x4dedf5117aead60bd26772b61e5b9cea8a0,0x41db84423225ce7a5b6d9e4fb22bb66cf00,-0x15af1dca134a6374a35eefa4995061cc623]⟩,⟨[r2M,r0A,r7k,r7,r1,rc,re,r6,r4,rg,rs,rC,rJ,ru,r0,rt],[2,wW,wV,w0J,w0,ww,w9,w0K,w8,wv,w1,w2,w3,w1r,w4,w6]⟩,⟨[r2M,r4A,r6r,r7,r8,r1,rc,r5o,r4,rg,rs,rC,rJ,r26,r0,rt],[1550,0xa590894d21e44a2a4111aab741accf9a8,0x2281dd984a6996d6bc77c0200c1e8912,0x19ba591080475904bb70d11d29fffb2cf90,0x434a482f8464715c7617086a3873caa4bc8,0x8c3d51b92b71e3e516f262d5bb471ddde4,0x2d6a95b2404daaedd884b738b59c7808ef8,w2x,0x48e29a2431aa6bfe07f0e0ae3d5a084220,0x33024c6a0392af8053787d1e40cf0ceb430,0x3fe2681f788c8d9e551c9ffc716b4d048e,0x76e070f7f67a0334953459b200e784e6a,0xe8fe8bb5ffe722e0634d6271c67b02244,0x2cc39e81d8aa1904881bcd01336930ff420,0x256440c6df850e14b550fdfc7c9a39a0500,-0xc560d810f66c015a4e7e452b14fbd96861]⟩,⟨[r2M,r0A,r7l,r7,r1,rc,re,r6,r4,rg,rs,rC,rJ,ru,r0,rt],[2,wY,wX,w0J,w0,ww,w9,w0K,w8,wv,w1,w2,w3,w1s,w4,w6]⟩,⟨[r2M,r5c,r0A,rk,rc,r4,r1,r8L,rj,rx,rs,rC,rJ,r2,r0,rt],[2,w0o,w0c,w2y,w5,w8,w0,w0p,w2z,wD,w1,w2,w3,w2A,w4,w2B]⟩,⟨[r2M,rjG,rg,r6,r1,rc,r0A,r74,r4,r8,rs,rC,rJ,r3,r0,rt],[10,0xc4943d9d4d393dbb22a2eb043fec8c8,0xab44d639f6a911df2850bac604fa08e0,0xf866d69dd20e12169dc963e87d76af80,wx,0x263d24330a5e48da6c83b6d3d8f62c110,0x1bb5833b9a24914b1760d2cccd6e342a0,0x779d33844f2f9b1dbb5f86a164d92b8,wJ,0x12308ec914c3ff9e275b34a2dcc5941d0,wy,wz,wA,0x381a7a89187d0f8a3f45a52378b1c790,wK,wR]⟩,⟨[r2M,r7k,r8,r4,r1,r3,r6,r7,rc,re,rs,rC,rJ,r0A,r0,rt],[2,wV,wD,w8,w0,w2j,wq,wT,w5,w9,w1,w2,w3,wW,w4,w6]⟩,⟨[r2M,r7l,r4,r0A,r6,re,r1,r3,r7,r8,rs,rC,rJ,rc,r0,rt],[2,wX,w8,wY,w0d,w9,w0,w2l,w2k,wD,w1,w2,w3,w5,w4,w6]⟩,⟨[r2M,r3K,r8,r3,r6,r1,rc,r6y,r4,r7,rs,rC,rJ,r26,r0,rt],[10,w0g,0xe326d748e49900ecdfa43f4710c6cfe0,0x5d95191fa9895fc80548e1d672c07baec,w2C,wx,wE,w0h,wJ,0x724fd5fffea493c3d73839ae4254fc370,wy,wz,wA,w0i,wK,wR]⟩,⟨[r2M,r7J,r6,r8,rk,r1,r3,r7,r4,r9,rs,rC,rJ,r0A,r0,rt],[2,wa,w01,wv,w9,w0,0x1116f815412f1aae94b7e10ad66fbe7e0,w0I,wm,w5,w1,w2,w3,wd,w4,w6]⟩,⟨[r2M,r3K,r6W,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[10,w0g,w0h,w2D,w2E,wx,wE,w0f,wJ,w0L,wy,wz,wA,w0i,wK,wR]⟩,⟨[r2M,r0A,r74,r6,rk,r1,r3,r8,r7,r4,rs,rC,rJ,r9,r0,rt],[2,wd,wa,wq,w9,w0,0x244a6c7adda30846a4fc3b712b679de0,ww,w0G,wm,w1,w2,w3,w5,w4,w6]⟩,⟨[r2M,r3K,r6N,r3,r6,r1,r7,re,rc,r4,rs,rC,rJ,r8,r0,rt],[2,w0H,w0H,w2m,wq,w0,0xabf2273b3ba56e7bc77b3235cd835d40,w2n,w5,w8,w1,w2,w3,w02,w4,w6]⟩,⟨[r2M,r6q,r8,r3,r6,r1,rc,r3K,r4,r7,rs,rC,rJ,r26,r0,rt],[130,w2F,0x1cef4029ce0d459eee1a3f26ddcc25aaa0,0x11acc028d10d93e5c90038330ab5d88490,w2G,w1t,w2H,w0M,w2I,w2J,w1u,w1v,w1w,w2K,w1x,w1y]⟩,⟨[r2M,r7k,r6,r3,re,r1,r9,r0A,r7,r4,rs,rC,rJ,r8,r0,rt],[2,wV,wq,w2o,w9,w0,w5,wW,w0G,wm,w1,w2,w3,ww,w4,w6]⟩,⟨[r2M,r6r,r3,r3K,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[70,w2L,0xa21722fdb5870e35f087d69b2c23ee518,w2M,0xee933808b78ef4fed7cf1b3126e763d40,0x65559931915a8d8cc2f482dfce57b9174,0xe634ee889a9f021026c856ef9da482860,0x12ea3948642e620f788addf4f54e759ee0,0x34aa5841cab34c61ac8d0572574602aa0,0x138ff0f891215fa49a5a8357c99d9766a0,0x2e2960b54b8b8c51602f1c113fc9678c6,0x55e5e49f5a905197f4e56a1a38ceee12,0xa85b7083826840d6fd6e6b7832ed8754,0x49c841ac783dfbc2f37f01e1cc69a5180,0x1b04b98abf3d758787f875760774651900,-0x7b18bd7c299d5662d50f9c23ebf4ae6a5]⟩,⟨[r2M,r7l,r3,r0A,r6,r1,r4,re,r7,r9,rs,rC,rJ,r8,r0,rt],[2,wX,w2p,wY,w0d,w0,wm,w9,w2q,w5,w1,w2,w3,ww,w4,w6]⟩,⟨[r2M,r3K,r6,r7,r8,r1,r7I,r6y,r4,r9,rs,rC,rJ,r3,r0,rt],[10,w0g,w2C,0x3089dafd8952932cf0b5d7b2f0b844a30,0x135fe7ba2ecdff0f29daa2254c6c949e0,wx,w0i,w0h,w2N,wE,wy,wz,wA,0x3cb21b9e6ee05f7c9207b0d8c9f21fe4c,wK,wR]⟩,⟨[r2M,r3K,r6W,r7I,rc,r8,r1,r3,r4,r7,rs,rC,rJ,r6,r0,rt],[10,w0g,w0h,w0i,wE,0x9aff3dd1766ff8794ed5112a6364a4f0,wx,w2D,wJ,w0L,wy,wz,wA,w0f,wK,wR]⟩,⟨[r2M,r3K,r6N,r7I,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r0,rt],[10,0xa7b799d3edf5a0c01be9a55f2dc5482,w2L,0x2413ccbbb7148439c867970e56b11578,0x15159afebb5b1d63ee82c6180aa5450e6,0x154978af2907ffe9841741082782530c8,wx,wE,w0f,wJ,w0L,wy,wz,wA,wK,wR]⟩,⟨[r2M,r6q,r7I,rc,r7,r1,r3K,r3,r4,rx,rs,rC,rJ,r6,r0,rt],[130,w2F,w2K,w2H,w2J,w1t,w0M,0x1afee6e6b64563902fe64810e1eb75fc70,w2I,0x95226bde537cfaa66e60fddd7359d77e0,w1u,w1v,w1w,w2G,w1x,w1y]⟩,⟨[r2M,r6r,r7I,r2,r3,r68,r1,r4,rc,r9,rs,rC,rJ,r6,r0,rt],[6,0xfcf45a8149ed7a471801f48483d160,0x132ed2d5d3d65dbaa9ac049a90606d860,0x9f7dff27437aed5e40c61965d6156f00,0x492faadcdbd8246e0e83b149fd0361f0,0x85b37f9c84ec6047bf7ffdba28b710b0,we,0x7f5c58a6e63994b94958b3a9ac0444f0,0x10494086eac0b6924a548400fde61ee10,0x372246038717cce2e05cc97342f4b650,wb,wc,w7,0xff8e3a4068b95d19cb210a3a2953bbe0,wn,w1z]⟩,⟨[r2M,rc,r8,r3,r2,rg,r1,r65,r6y,r0A,r4,rs,rC,rJ,r0,rt],[2,0xd39199b3e52407da968e11a2b72a9a50,0x92e039a8961b6950c8c017cbba3f4db0,0x81cb0954d2c0546cf9820ba535edb350,0x100ebf2e47eb8bf795738a128c84288a0,0xd4a9a9c652db41057eae1cee02c61c60,w0,w01,wa,wd,w8,w1,w2,w3,w4,w6]⟩,⟨[r2M,rc,r6W,r65,r3,r1,r0A,r7,r2,r4,rg,rs,rC,rJ,r0,rt],[2,w0q,wa,wq,w0e,w0,wd,w2O,w2P,w8,wl,w1,w2,w3,w4,w6]⟩,⟨[r2M,rc,r6N,r3,r65,r1,r4I,r7,r2,r4,rg,rs,rC,rJ,r0,rt],[2,0xc8591acbad0b04bef04cf09b9f070c00,wa,w0e,w01,w0,w0e,0xaf2de8e4918f81503e3f44f956b47660,0x8a596877e4116e2803f7b68aaa7863a0,w8,0x221f04b3bb29f2ec22bee9aba2bdd6ec0,w1,w2,w3,w4,w6]⟩,⟨[r2M,r6q,r65,r7,r3,r1,r0A,rc,r2,r4,rg,rs,rC,rJ,r0,rt],[2,wV,wq,w2O,w1r,w0,wW,w0q,w2P,w8,wl,w1,w2,w3,w4,w6]⟩,⟨[r2M,r6r,r3,rc,r65,r1,r0A,r7,r2,r4,rg,rs,rC,rJ,r0,rt],[2,wX,w1s,0x131beeb2c36834d073a4dc1282b48f400,w0d,w0,wY,0x10b66ff3909d8c08f7efffb74516e2160,0x7d2cae6bd2e2651efab79c7918f026a0,w8,0x191044cb6f599cb5ec62d7bf8eb02cfc0,w1,w2,w3,w4,w6]⟩,⟨[r2M,r5d,ru,r9,r3,r1,r6y,r8,r4,r6,rs,rC,rJ,r26,r0,rt],[10,0x99ee1431fc13453ace86c8c5b626c2,0x19658be4a261edb8469e2891eb11aafd4,wE,0x267e50851609982413d2b451793822ce2,wx,w2Q,0x2f156af5c8f2905a413b74f219dac8c80,w2N,0x41bd4b3b985db6690a4b51455dab77ffc,wy,wz,wA,0xefb6003aacaecc759f3a61ed96ca2c0c,wK,wR]⟩,⟨[r2M,r0A,r7J,r8,r7,r3,r1,re,r6,r4,r9,rs,rC,rJ,r0,rt],[2,wd,wa,wv,w0I,w1q,w0,w9,w01,wm,w5,w1,w2,w3,w4,w6]⟩,⟨[r2M,r26,r6W,r8,rhI,r6,r1,rc,r4,r7,rs,rC,rJ,r3,r0,rt],[10,w0i,w0h,w2E,w0g,w0f,wx,wE,wJ,w0L,wy,wz,wA,0x19dd04325bf719b4c212a748d4d1805c0,wK,wR]⟩,⟨[r2M,re,r74,r0A,r8,r6,r1,rc,r4,r7,rs,rC,rJ,r3,r0,rt],[2,w9,wa,wd,wD,wq,w0,w5,w8,wT,w1,w2,w3,w0b,w4,w6]⟩,⟨[r2M,r5d,r6q,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[250,w0M,0x4ca4a3f79f29e9214c4681465258d2f8,0x2512834e9606e72d5a8e35a9aa52f8c990,0x3a1bf7e230ee965ebd9816c6e73d0d3120,0x169e890d59967f9890169411f4ea702c0c,0x3362ac19eba81075e415dc8c57c26f6ba0,0x3d90cb3331ed3c92effa720836cdd829c0,0xbc173b341d12a313b1655c985c432e160,0x39e3c78fe7bd36deaa33ac4fae9e172ea0,0xa4dcebac0dcdd0905783ad622cf3df87a,0x132c755148c95b5b0fcea31cb5d2c2dae,0x2594691d5ad2b30b6adaeed88b5e29a2c,0x16a92a6bcfcf2930a94e034d03ebe03dc0,0x607e96a661db7f2d2ec07eeeace8d6c700,-0x1b7a1802926e8c6ceafca091293d7937bb]⟩]
theorem Q1:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r2M,r5d,r6r,r4,r9,r1,r3,r6,rc,r8,rs,rC,rJ,r26,r0,rt],[130,w2M,w2Q,0x1847256e72dcf1ad535b4605a5582ce550,0x122a3b2ff47a6b18d8789e885fc9312870,w1t,0x3355660335e327d5e6c60aab1d5950528,w2u,0x88e32c90b2ee524752c5945b95e796bb0,0x2fa9ca8cb16402c8adb47c0b76f01b28f0,w1u,w1v,w1w,0xb6ca2690fb6f79b25d746b5e0da662d30,w1x,w1y]⟩,⟨[r2M,r4A,ru,r9,r3,r1,r6y,r8,r4,r6,rs,rC,rJ,r26,r0,rt],[30,w2R,0x4b100548096d250705973cfd4e7f784c0,w2S,0x7169cf29d64a462e41522da24406432f8,w1A,w1B,0x9041e74654c41168e9bb00c22a1f1c220,0x793b1e56bdb58f555a924c29fb3feff00,0xc4d7ace629db972fda20df929d708fc60,w1C,w1D,w0N,w2T,w2U,w2V]⟩,⟨[r2M,r4A,r6W,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[30,w2R,w1B,0x74b2dee18b8542ff3df75e8025c39e1a0,0x49d4fc98db7dd4ad96ad2b73aac20ed78,w1A,w2S,w2w,w2W,0x86242b3abe9bb468b4b5cdc7afa657520,w1C,w1D,w0N,w2T,w2U,w2V]⟩,⟨[r2M,r74,r0A,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,re,r0,rt],[2,wa,wd,wD,w0b,w0,w5,wq,w8,wT,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r4A,r6q,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[190,w0M,w1B,0x1b5fa1bbb38a3d8991c736ee5a8468a710,0x2e317839473a152fb331eabd6448193fa0,0x1130ce8f441638034ec97ac5f79373f884,0x270d8d0975a8b05998dd6a2d38750cffe0,0x2ee58ec28f36b4b94e98edb205e1b3a300,0x8ef2ef8e019d862dafc7ea365a9974f20,0x2c35bdc363f0c66fb1c7f8b2d6c53a9060,0x7d4bbd59cd0d0f260512279c88906233e,0xe926da42d13e94534f934490510d187a,0x1c8f83164f43f8b6c1d996cd88a3b93e4,0x123cc0b757ea0f7a1c769d4da4ee3208e0,0x4955f79d2ba6d14b4c7dd11bcb175b8d00,-0x14e1e949a27cfa15566e13a185be147209]⟩,⟨[r2M,r4A,r6r,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,r26,r0,rt],[50,0xd7d200238cbba6627c73c41cf6b164c,0x71c319cb0ac6b7277cccb457f018eef,0x7e040f000cc439e657b5f2731184144ac,0xc27f7377e888c4febc9c482ae99b5cd60,0x4861b6911eae651b66aea69fdc87cd59c,0xa46ef386254d01794045f4f44c07caf20,w2x,0x259e3f0a6c36ed6a56addf51ac0d6f9e0,0xdf919d61e858d7592d2f01a224bfe6de0,0x20f8fbef35f5f68344b3ef7a08fd931b2,0x3d5b11041c1df12365c8705bdf6f3c56,0x7841505def6f09be22bc95e82460853c,0x4cc9e811722a5c1d1987a3cda8f866e20,0x134c8487ad2be63c3c8ce62fbc2e915b00,-0x57ed19a1d494f48fbcc201d083f7ea4bf]⟩,⟨[r2M,r7U,ru,rx,r3,rk,r1,rb,rc,r0I,rg,r4I,rs,rC,rJ,rt],[2,wk,w2X,w2Y,w2Z,w30,w0,w4,w31,w0O,w32,wd,w1,w2,w3,w1E]⟩,⟨[r2M,r7,rd,r0A,re,r1,ra,r8L,r5,r4,r9,rs,rC,r0W,r5o,r0,rt],[2,w2b,wl,w2c,w2d,w0,wl,w2e,wk,wm,w5,w1,w2,w3,w0q,w4,w2f]⟩,⟨[r2M,r6,r7,re,r1,ru,r8,r4,r9,rag,rs,rC,r0W,r0A,r0,rt],[2,0x103a26001fa5ead6799ed65eaadec1e80,0x91469c037dc39a88cf676350fd7e2b80,w9,w0,0x2e6ea249d7a8618085f3f5ff2a518d40,wv,wm,w5,wa,w1,w2,w3,wd,w4,w6]⟩,⟨[r2M,r5o,r7,r1,rc,r6,rk,r4,rg,r3K,rs,rC,r0W,r0A,r0,rt],[106,0x59309217611f8f70187856f7681b5d60,0x1b210b05e68a7fe5a2a11c0cf386e5f5c0,0x9972fdebf95d3cbf35d8a8ec819ac7d2c,0x2ae0c85a3ef747ab7eebd6a22a74694a80,0x2158fe6d5a73bea69c8ca93b7891dd740,0x871150d3cd5f6c11a110c8cbc9c3fd160,0x4fc01f3f0e5ff75213eb7d46beabd8260,0x2a2e67361035088c9ebae5f43ba4328fc0,0xd17a5af31138a942dfe19e7dbd296380,0x45e6e2e6a598cd2ac4d99f87d59eb2bea,0x8212fb1d315e3269c34cc53da67b2dfe,0xfef0dd93f15c0a6a20ae857b8051be4c,0x1833261664a384466623f83bc4c2be4ba0,0x28e9e5c3795d110f0fba10f48ef2156f00,-0xc58d5d14e203920003dd8998fa8be1803]⟩,⟨[r2M,rx,rk,r7,r1,r6,r68,r4,r9,rah,rs,rC,r0W,r8,r0,rt],[2,w2r,w9,w2s,w0,w0c,wU,wm,w5,wa,w1,w2,w3,w9,w4,w6]⟩,⟨[r2M,r0A,rk,r7,r5o,r1,r4,r8,re,r9,r5d,rs,rC,r0W,r0,rt],[6,0x38a86098b2f14fcf34ebec14d46966df0,0x2e0d8d62c48f67a9f827f9e1c6209a170,0x2faf03c2077e34b507fcee9ea875e7720,0x2a0e49d9a6258d974b4893a3a7baba10,we,wL,0x1362af457e4acae3dce371682b7a38aa0,0x4225beb5258765d2dde21e06234c02990,wt,wg,wb,wc,w7,wn,-0xfcee0c9817a68a570b38d8d7a8ff87e5]⟩,⟨[r2M,rk,r0A,re,r1,r5o,r8,r4,r7,r4A,rs,rC,r0W,r9,r0,rt],[6,0x2f49bed3e62bd082d105fc536bc55fcf0,0x327b69630ae34392f895dfdc98318a470,0x1472995b49ec3e7b85cbc399327b6f010,we,0x164b32c78c5f0009bd686c894d6e5e90,0x15db1227c1839c958e9f764b76c3c41a0,wL,0x3380fd94d7f763688c496a35d4a19920,wg,wb,wc,w7,wt,wn,-0xd567de73e4196f3bef788aa2f466d0e5]⟩,⟨[r2M,r0A,rk,rc,r4,r1,r8L,rj,rx,r5c,rs,rC,r0W,r2,r0,rt],[2,w0c,w2y,w5,w8,w0,w0p,w2z,wD,w0o,w1,w2,w3,w2A,w4,w2B]⟩,⟨[r2M,rj,r7,r5c,r1,r2,r4,rc,rg,r3K,rs,rC,r0W,r0A,r0,rt],[90,0x948bcb8091d3937dc76fd6e0e65fce050,0xc52e99531d5bbc43bde76fa0cf1132ce0,0x510376ae530e4f85f108adde6440620,0x82497bd20406b5fe1f3a5f1fc027a4d4c,0x411db8682c361e6d834121e95b699b9e0,0x43b67179292fab59026c2b93027e95b60,0x246776b2db22657fc68566d75cec2e8b80,0x23cf90345446aaaaab6176915bf035d3c0,0xaa437c829031a2856e488fa053492e50,0x3b59c57b6121221f7baa48a876953bfda,0x6e70b83a9902b20c840263d8922e9fce,0xd87590a9156177efd8204108417a896c,0x13a7f5580977f3a1155a88b1c944971180,0x22bcee8dd14f04d2d36404bc52ba38d700,-0x9caf5005170670a84fa80b11fbfc309eb]⟩,⟨[r2M,r5c,rk,r7,r1,rc,r6,r4,rx,r5d,rs,rC,r0W,r0A,r0,rt],[770,0x23d9ef198c5c22def4673bbfdde2de0c0,0x734ce13dcd84b1c4e66be34ab57d151de0,0x5095aa4fdec31ed3512ee507d0e3afb000,0x45aad95213ee4150c60819f9dddc4f3ffc,0x9e4463fdea4d516b1aa9bbc4bc6119bc20,0x531d2d4e3865df2812673802432f9a6840,0x24351cad3b5b448326a0f3be9c0021d4e0,0x2762cd35073ee5e39131508a352dc34e20,w33,0x1fbc727ca3eff077f220634bdbda773082,0x3b0e0d2d8e433818785db8f2070e43ac6,0x73bedd5a69a7ac93ce3be9e2a3034d09c,0xad0789bbfbf047e4f7baa4c73ca32832c0,0x12933f8f637a40cd2d7ad0c125200581300,-0x496ce78d60bf607e461a78acbce1528557]⟩,⟨[r2M,r5c,rk,r7,r1,rc,r6,r4,rx,r4A,rs,rC,r0W,r0A,r0,rt],[590,0x15079dcbf90738b4c9ff1e6c1a29996c0,0x600ffc9e83ecc7dba3f8c83f2a78652460,0x3404bb266aa1dea4d4cb78ea241c95c840,0x3561a9d7d36d6a910220ce15e5d75aa564,0x794506cc884f3116390064a75e78f278e0,0x36f6816a00b0451f05ec0fe1e34f42ca40,0x1bbe4e7e16354f1806536e4c3bb04f1e20,0x1e2dc875197ffc9dbf0b3069e640fcb6e0,w33,0x185139cd37cbcc3402ab1a36cd07cfb0ce,0x2d3ff6263b22e1d6e7dd6c76f4c86fb2a,0x58b02b4546fb7d95d337e1c19ad3fbdc4,0xa1183ab8381f0e59bfe0d2ac608bdd7d00,0xe3ba1bda9506032d30e50299ac8be66500,-0x3a4614cacef532a4b5af5b07ff8d09a641]⟩,⟨[r2M,ru,rx,r3,rk,r1,rb,rc,r0I,rg,r4I,r7U,rs,rC,r0W,rt],[2,w2X,w2Y,w2Z,w30,w0,w4,w31,w0O,w32,wd,wk,w1,w2,w3,w1E]⟩,⟨[r2M,r7,rk,r7V,ru,r1,r5o,re,r5,r0d,rb,rs,r8i,r57,r0,r4m],[2,0xf69b061860498a820fe4889277f1059e0,w34,w5,0x4614b9d99f1d875b3e185a662b674db00,w0,w5,0x10139e86620f57ae02a34d862a31c332a0,wk,w00,w8,w1,w2,w3,wQ,-0xe3392e743253834cb99048a82a2467d7]⟩,⟨[r2M,r7U,ru,rk,r7V,r8,r1,r7,re,rb,rc,rs,r8i,r57,r0I,r4m],[2,wk,0x1d029badca03b7b548ee294bcaaa087c0,w34,wd,w02,w0,0x1a32a981f7e52a1e9bfc153670120ec0,0x40b3a104f2519786ca13a84b20673d40,w4,w02,w1,w2,w3,w0O,w1E]⟩,⟨[r2M,r5c,r8,rk,r7V,ru,r1,r7,re,rb,rs,r8i,r57,rc,r0,r4m],[2,w0o,wD,0xa0fbf837473fca9447566fc7c0e8b0e0,wd,wq,w0,0x221a4c56023495f0d4bc24da943099c0,0x6bba19ca6b5d62bd49335976cdc9740,w8,w1,w2,w3,w5,wQ,-0x2b1918eadd44c6af1da27673e1a5c997]⟩,⟨[r4n,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,rS,r9W,r8j,r3,r0,r0H],[6,wj,0x344dbfd5e03ccf0b27200ad85bd211af,w0P,w0Q,we,wj,wr,wi,w0R,ws,wb,wc,w7,w0S,wM,w0T]⟩,⟨[r4n,rd,rf9,r2,r1,ra,rf,r2i,r5,ri,rb,rS,r9W,r8j,r3,r0,r0H],[6,wj,wr,w0Q,we,wj,w0P,0x129de8555a1429d1f1b34c20193d94391,wi,w0R,ws,wb,wc,w7,w0S,wM,w0T]⟩,⟨[r4n,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,rS,r9W,r2j,r3,r0,r0H],[6,wj,w35,w0P,w0Q,we,wj,wr,wi,w0R,ws,wb,wc,w7,w0S,wM,w0T]⟩,⟨[r4n,rd,rt,r2,r1,ra,rf,r1c,r5,ri,rb,rS,r6t,r2j,r3,r0,r0H],[6,wj,w0j,w0Q,we,wj,w0P,wr,wi,w0R,ws,wb,wc,w7,w0S,wM,w0T]⟩,⟨[r4n,r5,rd,rf,r7m,r33,ra,ri,r08,r2,rb,rh,rdg,r2j,r0d,r0,raS],[6,wi,wj,0x2e90d6cbece886d1b5f2955d253808256,0x132a0650ff1095876e8dbfa5e98ce3276,w0U,wj,0xb8762d4e81f6e4b9c2b240b49454a8a,we,0x5ab56effd2e1efb7ef635bece6071bcf6,ws,wb,wc,w7,0x26be53a0f7e26fdc36f1eeefaf967fe36,wM,w35]⟩,⟨[r4n,r7,rq,rf,rlY,r0Q,ra,rd,r5,r0d,raR,r08,rao,r0N,rb,r0,r7y],[1,0x3407913ef77018ba9921c7bc5da737300,-0xa4473c44f191a4bff9fa4a3fec31adae,0x1578cda1c0016b1c68b541b5ee79658d0,0x1cd43c55110051ed72480d788e9be8d40,w1F,w36,w36,wa,w5,0x10e7aae2985d6d900779c8c20f3234b80,wC,wG,wI,w0m,w0n,wH]⟩,⟨[r4n,rd,rq,r2,r0Q,ra,r5F,rf,r5,r1n,ry,r08,rbV,rop,r0Z,r0,r7y],[3,w37,wN,0x17a6314ebd56852950f5c685b1e9eabc0,0xc4dc12a388fabfeecde6cfaaa3443c05,w37,0xf553a21806a258221f3b57a23971280,w1G,wg,w38,wu,wF,wo,wf,0x8cdeda7f37f2c7b929109d8306e12940,w0V,wp]⟩,⟨[r4n,r2z,r5F,r3,rN,r2,r0Q,r7,r5,rb,rg,r08,rbV,rop,r0Z,r7y],[1,0x1f91ef7dc4afcf68c96e0736dad67bca,0x7b5689ec47667453359f5aa89508d9,w39,w0n,w0a,w1F,0x2764cb259e64aed8da0b819eba2746a2,wa,wP,0x444ec6587baa883d908be07458d98200,wC,wI,wG,0x69b81b5aa7fdcdcc2a6ca2865e5c94f9,wH]⟩,⟨[r4n,rdN,r08,r3,r2,rd,r0Q,ra,r69,r5,ry,rS,r57,r3E,rU,r0,rf],[6,wr,we,0x17e30c27229d61191ffa27b49fd432d80,0x5b6de52d2163e69ca9260e2d9a9b70780,wj,w0U,wj,w0j,wi,ws,wb,wc,w7,w0W,wn,w3a]⟩,⟨[r4n,r2,rjH,r3,ry,r08,ri,r0Q,ra,r69,rd,r5,r7,rS,r57,r3E,r0],[6,w3b,wr,w1H,ws,we,w0W,w0U,wj,w0j,wj,wi,0x134bf2976de22054e1ed6d9578069920,wb,wc,w7,wn]⟩,⟨[r4n,r08,r8O,r5,r2,r0Q,ra,rr,r3,rU,ry,rS,r0W,r0N,rd,r0,r5k],[6,we,wr,wi,w3b,w0U,wj,w3a,0x472c59205e07decf8faf6f5279a08fa60,w0W,ws,wb,wc,w7,wj,wn,w0j]⟩]
theorem Q2:WidePrice73.allOkay73 16 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r4n,rd,r2i,r7,r3,r2,r1,ra,r01,r9X,r5,rb,rg,rS,r9W,r8j,r0,r0H],[10,wl,0x1d8d2caa0ac52050d4e6dce00c305447,w03,w04,w05,wx,wl,wr,wr,wd,wJ,w0k,wy,wz,wA,w06,w07]⟩,⟨[r4n,r2i,rrx,r7,rd,r2P,r1,ra,r3,r01,r5,rb,r2,rS,r9W,r8j,r0,r0H],[30,0x265e9edbf628e8331e233c9e70c11fcb5,0x835099f0508fc88fd8dfccd1b9e03ff80,0x46d9cba0cfd421bd92262530874922e0,w3c,w0k,w1A,w3c,0x89021266a537b67364f82c942a57b8f60,0x41c5fb0275520096e68261fb519cb7940,w0e,w2W,0x59665f132d4f43ef465413fd0a2b225a0,w1C,w1D,w0N,0xa2b2d276a3eae09c1146b5660db6fd3e0,0x6029d449bf809c8066a68d78e2fdf8d0a]⟩,⟨[r4n,rd,r2i,r7,r3,r2,r1,ra,r01,r9X,r5,rb,rg,rS,r9W,r2j,r0,r0H],[10,wl,0x359a3cbcd441bbdd423fc7a81376d553,w03,w04,w05,wx,wl,wr,wr,wd,wJ,w0k,wy,wz,wA,w06,w07]⟩,⟨[r4n,rd,rt,r7,r3,r2,r1,ra,r01,r9X,r5,rb,rg,rS,r6t,r2j,r0,r0H],[10,wl,wZ,w03,w04,w05,wx,wl,wr,wr,wd,wJ,w0k,wy,wz,wA,w06,w07]⟩,⟨[r4n,r1q,r20,rf,r7m,r33,r01,r3,r2,ri,rb,rS,rdg,r2j,r1,r0,r9G],[2,w0X,wk,w1I,w1J,w1K,wk,w1L,w1M,w1N,w8,w1,w2,w3,w0,wQ,0x27ebc38fc8a7dc64745e461eee6f1ae9]⟩,⟨[r4n,r1q,r20,rf,r01,r7m,r33,rb,r3,ri,r2,rS,rQ,r2j,r1,r0,rgu],[2,w0X,wk,w1I,wk,w1J,w1K,w8,w1L,w1N,w1M,w1,w2,w3,w0,wQ,w3d]⟩,⟨[r4n,r1q,r20,rf,r01,r7m,r33,ri,r3,r2,rb,rS,r6t,r2j,r1,r0,r52],[2,w0X,wk,w1I,wk,w1J,w1K,w1N,w1L,w1M,w8,w1,w2,w3,w0,wQ,w3d]⟩,⟨[r4n,rd,rq,r2,r4b,r1,ra,rf,r5,ri,rb,rrc,rgv,r3E,r8P,r3,r0,r0H],[3,wh,wN,w1O,w0Y,wF,wh,w1P,wg,wt,wu,w3e,wp,wo,wf,w1Q,wB,w1R]⟩,⟨[r4n,rd,rq,r2,r1,ra,rf,r5,ri,rb,reo,rrd,r0H,r0N,r3,r4b,r0,rao],[3,wh,wN,w1O,wF,wh,w1P,wg,wt,wu,wp,w0Y,w1R,wo,w1Q,w0Y,wB,wf]⟩,⟨[r4n,rq,rf,rd,rgw,r1,rlY,r8P,r5,r4,r9,r0H,r4b,r0N,ra,r7,r0,r7y],[1,-0x1d09e5302ea6383fbe2c042f72a007ee,w39,w3f,0x39118e1f1cfe0b34d4b7cc28ddbf5c1f,wC,0x378bc012c742d956711605577d099c00,wG,wa,w1l,0x349e62685ddb33abeb9b8195dae3c610,0xb5b27b2e62d7679a71b15270a5eebf2b,0x439eab8a6175b6401de723083cc8d2e0,wI,w3f,0x15090972e57d00a82b46d76301099080,wP,wH]⟩,⟨[r4n,r0d,rq,rj,r8P,rgw,r1,ra,re,rd,r5,r0H,r4b,r0N,rb,roq,r0,r7y],[3,wt,wN,w3g,wf,w3h,wF,wh,w3i,wh,wg,w3j,w3k,wo,wu,w3l,wB,wp]⟩,⟨[r4n,rq,rj,roq,rgw,r1,ra,re,r5,r8P,r0d,r0H,r4b,r0N,rd,rb,r0,r7y],[3,wN,w3g,w3l,w3h,wF,wh,w3i,wg,wf,wt,w3j,w3k,wo,wh,wu,wB,wp]⟩,⟨[r4n,rd,rq,r2,rgw,r1,ra,rf,r5,ri,r9,r0H,r4b,r0N,r8P,r4,r0,r7y],[3,wh,wN,0xde2f004b1d0b6559c458155df4267000,w3e,wF,wh,w1G,wg,0x9f13e3f26c94636142838f34f109be80,w1S,w1R,w0Y,wo,wf,0x726e3e9192d84d3e560eb2424cae3a40,w0V,wp]⟩,⟨[r4n,r5W,r16,rb,r7,r2P,rd,r1,ra,r01,r0H,rf,r5,rh,rlH,r2j,r0,r4m],[6,0x25bc12e9a3167f1071e20ac2de15cf380,-0x21cf55c530badb200ef391841e6469700,ws,0x58a9a7af8efb636a29089432d3e55a940,0x14a7bd2b19440e35140cb11ea7ab77ec0,w3m,we,w3m,w00,0x2253986c3455ebb9dbaeed661fd51e402,w1H,wi,wb,wc,w7,wM,0xaf001f68a7d65e22482d47cc893003db]⟩,⟨[r4n,r0H,r5,ry,r01,rep,r1,ra,r69,req,rU,r16,r7,rS,r57,r3E,r0,r83],[2,0x8d1e64ef9b702e4302fffdc69dbad3c6,wk,w8,0x5340f47bc19236eddc7cf8d333d38390,0xbe1bf88ee8c812601ce3332cecce2bc0,w0,0x982ce1ee5e4aa33355dc7f80d07ce550,0x154b93a8dcabf42fca54dd8f7589e9bd,0xde3ac8dc23a50325d25d5e3c51248d48,0x8dd6345c77759ca5ef462acc0c99750,-0x9f576572f0b78887876b38939c11f638,0x2b83e1391af9a3d5929a70f8cfa98790,w1,w2,w3,w4,0x4c1670f72f255199aaee3fc0683e72a8]⟩,⟨[r4n,rN,r16,rb,rd,r3,r2,r1,ra,rg,r0H,r5,r7,rS,r57,r3E,r01,r69],[10,w06,w1T,wK,wl,w04,w05,wx,wl,w3n,w07,wd,w03,wy,wz,wA,wr,wZ]⟩,⟨[r4n,r01,r16,ra,rd,r3,r2,r1,r7,r5,r0H,rb,rg,rh,rJ,rB,r0,r86],[10,wr,w1T,wl,wl,w04,w05,wx,w03,wd,w07,wJ,w0k,wy,wz,wA,w06,wZ]⟩,⟨[r4n,r2,r16,r5,rU,r08,r0Q,ra,rr,ros,rcz,rd,ry,rS,r0W,r0N,r0,r83],[1,0x5624fbb74b3e9da7cfbeb4f32751b8a6,w0j,wa,wm,wC,0x220cc16368f91b3c25dee8acb0eaed8d,0x20889c919d3e9c516fd945ec2c008d7c,0x690cd844c5fc1a4b4e44ba2b083ca4f4,0x58db23b15c97c07a786e92d961de4b35,0xb3459dd70e850d069159d11efb64ab22,0xf6ad13d88ecce8a66b3eb5512a11b2,w0m,wG,wH,wI,wP,0xfc8f7bee257e7b464b7039b6d6b3de5]⟩,⟨[r4n,r16,r20,r0w,ri,r08,r2,r0Q,r8O,rf,ry,rS,r0W,r0N,r0r,r0,r5k],[2,w0X,wk,-0x23eff816a26e1561a6f2d40efdb69b8c0,0x102a040b90c2dfe93f46b4d265c442200,w0,0x2cfc323fffad868f73cd494c6c5905300,0x1cacc80888c34c98a235a6485b3b29e2e,0x1fa6a1d177f1213a7102e4c857744b7c0,0x2947617d07de13105705d7aa584495d60,w8,w1,w2,w3,0x9bdfec8f0e220e4de9a032bb29f95ac0,w4,-0x208eea7acf858c417ca2619906d26597]⟩,⟨[r4n,r16,r8p,rdb,r7,r5,ra,r1,rd,r0H,r9c,r0d,ry,rS,r0W,r0N,r0,r5k],[6,-0x1d3e33060916dd93adb818903f1d389b0,w1H,0xee6652ddce28b528bb8adff81b1db0f0,0xb9228a14c8cb8d1dce116772747bd6a0,wi,w3o,we,w3o,0x193152ede50df0a11937fb7e6146bc962,0x1d3e33060916dd93adb818903f1d389b0,w0W,ws,wb,wc,w7,wn,0x2a545ebeba0c5812059300908df58a4f]⟩,⟨[r4n,r14,r63,rb,rdc,r16,r0Q,r2,r08,ri,rf,rS,r0W,r0N,r5k,r01,r9],[2,wk,0xdcf0819736b7c27286efae56709b8540,w4,w3p,-0x1a306888549c31219fb666c24c961e20,0x4edc90b1b21973069f2d12427e56966e,0x1ea0449e5e4a2130deee86bb23e789c40,w0,0x5cb5ba69b2f7c09af6f5653466761fe0,0xb9aa8609280ccca7432f6cb09d7ed1a0,w1,w2,w3,0x2e8d9ed034fb8dd7d6e3873ff0534761,w02,w0O]⟩,⟨[r4n,rN,rd,r2,rb,r3,r16,r1,ra,r5,r0H,r7,rg,rS,r0W,r0N,r01,r5k],[10,w06,wl,w05,wK,w04,w1T,wx,wl,wd,w07,w03,w3n,wy,wz,wA,wr,wZ]⟩,⟨[r4n,r14,rH,r0I,r7,r4f,r0Q,rf,rb,r3,r08,r01,rh,rQ,r1i,r16,r6n],[6,wi,ww,w3q,0x1624cfa247dfff676e57b92cf39850600,0x1f7afe900d3c8966faaa2e2f15f393ec0,w08,0x2d96f9cc555ec889473ab15bd3d1c06a0,wn,0x14b3fde56f60273d100861345fa99ad00,we,ww,wb,wc,w7,0x5da35181605ae7c26dc3c298439183700,w1U]⟩,⟨[r4n,r8h,r3,r7,rak,r2P,r16,r0Q,r08,r4,r9,rh,rQ,r1i,rH,r0,r6n],[6,wg,w3r,w3s,w3t,w3u,w3v,w0Z,we,wL,wt,wb,wc,w7,w3w,wn,w1z]⟩,⟨[r4n,ral,r4f,r08,r5u,r0Q,rf,rH,r2,r4,r9,rh,rQ,r1i,r16,r0,r6n],[6,wg,w3x,we,w3y,w0Z,w3z,w3A,w3B,wL,wt,wb,wc,w7,w3C,wn,w1z]⟩,⟨[r4n,r70,r7,r71,r16,rf,r0Q,r4f,r08,r3,r4,r9,rh,rQ,r1i,r0,r6n],[6,wi,w10,w11,w12,w13,w08,w14,we,w15,wL,wt,wb,wc,w7,wn,w1U]⟩,⟨[r4n,r70,r7,r08,r3,r16,r0Q,rf,r71,r4f,r4,r9,rh,rQ,r1i,r0,r6n],[6,wi,w10,we,w15,w12,w08,w13,w11,w14,wL,wt,wb,wc,w7,wn,w1U]⟩,⟨[r4n,r14,r2,r3,r0I,rf,r0Q,r4f,r08,r2P,rb,r01,rS,r5T,r2j,r16,r52],[6,wi,0x69b124933b211f323ac35ff1cec2cde0,0xe18eb9c3bae1549ec5c2b3542bd6df20,w3q,0x384d758051936f40369e52aa60d0da9a0,w08,w3p,we,w02,wn,ww,wb,wc,w7,0x65da2456f160114a0532993723b75e140,w1V]⟩,⟨[r4n,r8h,r3,r7,r16,r2P,rak,r0Q,r08,r4,r9,rS,r5T,r2j,rH,r0,r52],[6,wg,w3r,w3s,w3v,w3u,w3t,w0Z,we,wL,wt,wb,wc,w7,w3w,wn,w3D]⟩,⟨[r4n,ral,r2,r08,r5u,rH,r0Q,rf,r4f,r4,r9,rS,r5T,r2j,r16,r0,r52],[6,wg,w3B,we,w3y,w3A,w0Z,w3z,w3x,wL,wt,wb,wc,w7,w3C,wn,w3D]⟩,⟨[r4n,r70,r7,r08,r16,rf,r71,r0Q,r3,r4f,r4,r9,rS,r5T,r2j,r0,r52],[6,wi,w10,we,w12,w13,w11,w08,w15,w14,wL,wt,wb,wc,w7,wn,w1V]⟩,⟨[r4n,r70,r08,r3,r71,r16,r0Q,r7,r4f,r4,r9,rS,r5T,r2j,rf,r0,r52],[6,wi,we,w15,w11,w12,w08,w10,w14,wL,wt,wb,wc,w7,w13,wn,w1V]⟩]
theorem Q3:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r4n,r8u,r20,rf,r4f,r7,r16,r0Q,r3,r08,rH,r01,rb,rS,r6t,r2j,r0],[6,0x61acbf706e90a4c475e724cb147730c5,wi,0x1f4322ac02aed51c405e9502525a647a0,0xabaf323722c0e5f25b205203723670c0,0x14a9611a85f11b3003b3b63e2cd296500,0x1484af5800fc4269e0d331e9f576fdb00,0x16b91476aa67a355049b294862c8e6b0a,0x85a0f7a1f440ec4975c48c3e739e1a00,we,0xa30bb8a9399047c259eda87e92d7d640,w00,ws,wb,wc,w7,wM]⟩,⟨[r4n,r01,r16,r3,r0f,r2,r4f,ra,rf,rd,r5,rb,rg,rS,rJ,rB,r0,r4Y],[6,w1W,w1X,w1Y,-0x8af90c9bc007288687b5bacc88b2d1f4,w1Z,wZ,w09,w20,w09,wi,ws,w21,wb,wc,w7,wM,-0x9d5d604251de8ec78073850a4097ee66]⟩,⟨[r4n,r01,r1Y,r3,r2,r4f,r16,ra,rf,rd,r5,rb,rg,rS,rJ,rB,r0,r5C],[6,w1W,w0,w1Y,w1Z,wZ,w1X,w09,w20,w09,wi,ws,w21,wb,wc,w7,wM,-0x6f0a5c0e673181455336f170bdb1a86a]⟩,⟨[r4n,r01,r16,r3,r2,rbi,r4f,ra,rf,rd,r5,rb,rg,rS,rJ,rB,r0,rer],[6,w1W,w1X,w1Y,w1Z,we,wZ,w09,w20,w09,wi,ws,w21,wb,wc,w7,wM,0x126453a691d76640f8bdca3db7e51c72]⟩]
theorem Qb:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r4n,rq,r3,rd,r2P,r6P,r1,ra,r7,r2,r5,r01,rb,rhJ,rgv,r3E,r61,r0,r0H],[15,w16,w17,wS,w18,w19,w1a,wS,w1b,w1c,wU,wE,w1d,w3E,w1e,w1f,w1g,w1h,w22]⟩,⟨[r4n,rq,r3,rd,r2P,r1,ra,r7,r2,r5,r01,rb,reo,rhK,r0H,r0N,r6P,r0,rao],[15,w16,w17,wS,w18,w1a,wS,w1b,w1c,wU,wE,w1d,w1e,w19,w22,w1f,w19,w1h,w1g]⟩,⟨[r4n,rq,r3,rd,r2P,rdh,r1,ra,r7,r2,r5,r01,rb,r0H,r6P,r0N,r61,r0,r7y],[15,w16,w17,wS,w18,w3E,w1a,wS,w1b,w1c,wU,wE,w1d,w22,w19,w1f,w1g,w1h,w1e]⟩,⟨[r4n,rCu,rq,r7,rf,ra,r0Q,rCv,raR,r3n,r0d,rb,r08,rao,r0N,rlY,rd,r0,r7y],[1,w23,-0x9671df51df86a81016aa2ee0acfc3a6e,0x44b42cb63d2fa02a08d6e8ba99d7a4640,0x15d7a943b07d242a435e4271a02ad4110,w3F,w1F,w23,0x100a5513673cbdc50944c70c1b3edd840,wa,w02,0x1bd8f36df9cf239d82ff70fc046a5870,wC,wG,wI,0x1a3c3ae77d9e428c77a90856b2c1e3380,w3F,0x46f67fec8711a02642615287bf137110,wH]⟩,⟨[r4n,r14,rq,rr,rb,rf,rdh,r0Q,r01,r2,r0I,r08,rT,r0N,ror,r0d,r61,r7y],[1,wa,0x5003095c3fa9031eddebdb1eba5b7fb2,0x3b73117903c9f8de4b55e5fb59861f00,wP,0x5cd5430494066653a197b6584ebf68d0,0x28b16d8e5d66d8586abdc81c741984f,0xd3ddfd084708861afe0225ef2952d17,w23,0xdad1bc6a9db4d86557bdcf16d2a63000,0xfa10c203ee5ad66b520e50ac23da410,wC,0xd1834442a4e1890cfdb3361264b0f10,wI,0x10f9b0b9283aad8c56331989309e8fae0,0x66d51763ad5a39411d63fa7f249c2a0,wG,wH]⟩,⟨[r4n,rq,r3,rd,r2P,r6P,r1,ra,rf,r2,r5,r01,rb,r8,r08,rbV,r61,r0,r7y],[3,w3G,w3H,w1i,w3I,wf,0x385eaf6ae23d49200e895546459ee613,w1i,w3J,0x14ac32cdcd252185170cbedd2ba0afa84,wg,w5,wu,0x8b25f8ca28260f488aa2036682ee0e2c,0xd1dd6e2fdc64b233551881ffeba82e7,wo,wf,wB,wp]⟩,⟨[r4n,rd,r2v,r2,r1Y,ra,r3,rf,r5,r1n,ry,rq,rjM,r0Z,rjK,rT,r4b,r0,r5C],[3,wh,wf,0x11401d48be1a5b9c45975b27de0af7a5e,wC,wh,0x336e3b70e35fba8c184854f517f7a9c4,0xa7c848668b5fcfc622de58c4c5617e2c,wg,w38,wu,wN,wo,0x69410fb1a7fa0ef6ad65f2150480b422,wp,wO,w7,w0V,w24]⟩,⟨[r4n,r2z,r2v,r3,rN,r2,r1Y,r7,r5,rb,rg,r5F,rjM,r0Z,rjK,rT,r4b,r5C],[3,0x5eb5ce794e0f6e3a5c4a15a49083735e,wf,w1G,wB,0x12e31bcb01f6868ed2de7d395e08115b2,wC,0x10485792ba68500152e5c30be286c4aa,wg,w0V,0xccec530972ff98b8b1a3a15d0a8c8600,0x172039dc4d6335cf9a0de0ff9bf1a8b,wo,0x10a354d20e7968b1fe1a786aaf51e374d,wp,wO,w7,w24]⟩]
theorem Q7:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r4n,r08,rq,r2,r2P,r6P,rd,ra,r3,rf,rb,rdi,r8,r61,r5,rbk,r01,r1I,r0,r4M],[3,wF,w3K,w3L,w3M,0x2e159519dfe4f80fb6c35e4954ad1817,w1j,w1j,w3N,w3O,wu,wp,w3P,wf,wg,wo,w5,wO,wB,w3Q]⟩,⟨[r4n,r08,rq,r2,r2P,r6P,rd,ra,r3,rf,rb,rbj,r61,r8,rjK,r5,r01,r1I,r0,r4M],[3,wF,w3R,w3S,w3T,0x2ab29de1431a79564f27db66f887743e,w1k,w1k,w3U,w3V,wu,wo,wf,w3W,wp,wg,w5,w7,wB,w3X]⟩,⟨[r4n,rd,rq,r2,r4b,rf,ra,r0f,r5,ri,rb,rbk,r1n,rdi,r8P,r1I,r3M,rT,r0,r4M],[3,wh,wN,w3Y,wf,w3Z,wh,-0x457c864de003944343dadd66445968fa,wg,w40,wu,wo,w1S,wp,wf,wO,w41,w7,wB,wf]⟩,⟨[r4n,rd,r1Y,r2,r4b,rq,ra,rf,r5,ri,rb,rbk,rrI,rdi,r8P,r1I,r3,rT,r0,r5C],[3,wh,wC,w1O,0x959ca01e388e46f2d25b35f8e4d9e6d1,wN,wh,w1P,wg,wt,wu,wo,0x75f547dc6b2745d0f6cd315ac7bd828e,wp,wf,wO,w1Q,w7,wB,w24]⟩,⟨[r4n,rd,rq,r2,rbi,r4b,ra,rf,r5,ri,rb,rbk,r1n,rdi,r8P,r1I,r3M,rT,r0,r08],[3,wh,wN,w3Y,wf,wf,wh,w3Z,wg,w40,wu,wo,w1S,wp,wf,wO,w41,w7,wB,0x25d52e0c129c9321684cd8c8273d04b7]⟩]
theorem Q9:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r4n,rq,r3,rd,r2P,r6P,r2,ra,r7,r08,r5,r01,rb,rbj,r9Y,rh,r61,rrg,rjL,r0,r4M],[15,w16,w17,wS,w18,w42,w1c,wS,w1b,w1a,wU,wE,w1d,w1f,w1e,0x170311be0adaa03522126fb77cb8486a,w42,0x37385c1d4c815906420131ec49174fe7,w0N,w1h,0x45cbd41d35c16c953887abec66daed367]⟩,⟨[r4n,r08,rq,r2,r4b,rX,r10,rd,ra,r3,rf,rb,rvS,r8,r7z,r5,rhL,rp,r6b,r0,r4M],[3,wF,w3K,w3L,wO,w3M,wf,w1j,w1j,w3N,w3O,wu,wp,w3P,wf,wg,wo,w5,w7,wB,w3Q]⟩,⟨[r4n,r08,rq,r2,r4b,rX,r10,rd,ra,r3,rf,rb,rjM,r7z,r8,r9Y,r5,rp,r6b,r0,r4M],[3,wF,w3R,w3S,w7,w3T,wf,w1k,w1k,w3U,w3V,wu,wo,wf,w3W,wp,wg,w5,wO,wB,w3X]⟩,⟨[r4n,r08,rq,r2,r4b,rX,r10,rd,ra,r3,rf,rb,rjM,r8,r9Y,r5,r5Y,rp,r7z,r0,r4M],[3,wF,w3G,0x117d027edc1ef3a0cd32d8cea941372e6,w7,w3I,wf,w1i,w1i,w3H,w3J,wu,wo,0x5832f3db17c33103ed03a27e5cf6868e,wp,wg,wO,w5,wf,wB,w1g]⟩,⟨[r4n,r08,rq,r2,r4b,rX,r10,rd,ra,rb,rf,r8P,r3,r7z,r9Y,rbj,r6b,rp,r5,r0,r4M],[21,0x1e667ac2120190dd6dafc0dcbde71ded6,0x2d2acb272f86b82aa34675856420eb1ea,0x3dc809d1648277b2e9716defc0df05c30,w43,0x2a6d5fc9fe3da7264af1d3a0f646d49c8,0x11490f039098d8803bb32b492574b17cd,w44,w44,0xfccb413bccf63b6e6f71b3be6fb67330,0x180af7092ada4f7220537ea930674f50,w43,0x5e672a3dadc6278cd7dbb416bdd08c840,0xaf8d4650881bc782bcbd40e3d2562d01,0x19c4f7c967f8187a63119fd4aaa47a9f,0x3281d4f440b8e0407f3ab9d7427a7566,0x4d4ee75c37e8496f2934df7dffed6fdd,0x2e0a961b521fcd366e2811631f874d4e0,0x53002db26c41ec1f53e0a43b7b40b380,0x71e393530c579d3a0c17e5610999b1450,0x66512c821a3a84db89280709428a8dc7d]⟩]
theorem Q8:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psizx169a0n0sb
end
open ProximityPrize.SubmissionBinaryLower.GPayG32Psi73psizx169a0n0sb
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
private theorem geFarG32Psi73psizx169a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT)∧(k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w)∨a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G32Psi73psizx169a0n0sb:JRulesB72 .z .psi 32 ⟨202275698848728067244357285105842840912,202275698848728067244357285105842840912,-228686512142865547133891578635909981008,44525439286942101202320439913048874798,141165284715180068715699561228915547602,-185690724002122169918020001141964422400,-1280815456417484348818949325672026546,0,30787766844133961968997397681132479230,282818720392537298220985601009799613008,5253659547366532648123828971219404160,-16000991156885705432976136761473057392,-118011557018359837932445474496175180885,0,14024990503384114922629177835971507905,0,1631115037671684551276843983765293283⟩ 3196929776501664572529801937743082318 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have d:=h.q.hv.1
  have u1:=h.q.hr
  have u2:=h.q.he.1
  have u3:=h.limit
  have u4:=h.q.hv.2
  have v0:=hz.hw
  have v2:=h.q.hi
  have v8:=h.pay.pos
  have y1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v4 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c4,c5⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,x,b1,b7⟩|⟨a8,x,b1,b7,c9⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p15 Q6 0 l d re erz v2 n ezr v8 j m c5 b7 s;exact p15 Q6 1 l re erz ezr n v2 v8 v4 un m c5 b7 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p15 Q6 2 l d re erz v2 n ezr v8 j m c5 c9 s;exact p15 Q6 3 l re erz ezr n v2 v8 v4 un j m c5 c9
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,x⟩|⟨a8,x,b1⟩
   ·rcases h.fix with j|⟨j,b5,c1⟩
    ·rcases h.noGPay with a6|⟨a6,d2⟩|a6
     ·rcases h.zeros60 with ⟨a9,b2⟩|⟨a9,b2⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩;exact vd1 Q5 0 j a9;exact p16 Q0 0 d h.so u3 u4 n h.b0 b2 v8 j ut t m x a6 s l;rcases h.zero67plus with o|o|o|o|⟨o,b6⟩|o|o|o;exact vd1 Q5 1 o j;exact vd3 Q4 0 o b2;exact p16 Q0 1 a7 ezr d erz n v0 b4 j un t m x o s l;exact p16 Q0 2 o erz u4 n v0 u2 u1 j ut t m x u3 s l;exact p16 Q0 3 u3 u4 d n ezr erz b6 j u1 t m x u2 s l;exact p16 Q0 4 o u4 d ezr erz n u2 b4 j ut t m x s l;exact p16 Q0 5 o d ezr u3 n u2 erz j u1 t m x u4 s l;exact p16 Q0 6 o d ezr u3 n u2 erz j u1 t m x u4 s l;rcases h.zero66 with o|o|o|o;exact vd1 Q5 1 o j;exact vd3 Q4 1 b2 o;rcases h.alignedZero73 a9 b2 with ⟨y,alignedPay⟩|⟨⟨y,c0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with b3|b3;exact p16 Q0 7 a7 u1 d a6 n ezr erz j un t m x b3 s l;exact p16 Q0 8 b3 v0 u3 u1 ut n u4 erz j t m x u2 s l;rcases alignedPay with b3|⟨b3,c2⟩;exact p16 Q0 9 a7 erz d u1 n ezr a6 j un t m x b3 s l;exact p16 Q0 10 u3 c2 u4 re n erz d j ut t m x u1 s l;exact p16 Q0 11 a7 y d u1 n erz ezr j ut t m x u4 s l;rcases alignedPay with b3|b3;exact p16 Q0 12 erz u1 d a6 n ezr a7 j un t m x b3 s l;exact p16 Q0 13 b3 u2 d u1 n erz u3 j ut t m x u4 s l;rcases alignedPay with b3|b3;exact p16 Q0 14 erz d a7 u1 n ezr a6 j un t m x b3 s l;exact p16 Q0 15 b3 u2 u3 u1 n erz d j ut t m x u4 s l;exact p16 Q0 16 a7 o d a6 n ez b4 ezr j un t m x s l;exact p16 Q0 17 a7 re ez d n erz b4 j ut t m x u1 s l;rcases h.alignedZero73 a9 b2 with ⟨o,alignedPay⟩|⟨⟨o,b6⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q0 18 a7 o d y n j ezr a6 un t m x u1 s l;exact p16 Q0 19 u3 y u2 n j u1 d ut erz t m x u4 s l;rcases alignedPay with y|⟨y,c0⟩;exact p16 Q0 20 a7 y a6 o d n ezr j un t m x u1 s l;exact p16 Q0 21 erz u4 u3 u2 n ezr c0 j d t m x u1 s l;exact p16 Q0 22 a7 o u2 v0 n ezr u4 erz j un t m x s l;rcases alignedPay with y|y;exact p16 Q0 23 a7 o d u1 n ezr a6 j un t m x y s l;exact p16 Q0 24 y v0 d u4 n ezr u3 erz j un t m x s l;rcases alignedPay with y|y;exact p16 Q0 25 a7 o j un n d a6 ezr u1 t m x y s l;exact p16 Q0 26 y v0 u4 n ezr u3 erz j un t m x d s l;rcases h.alignedZero73 a9 b2 with ⟨o,alignedPay⟩|⟨⟨o,b6⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q0 27 a7 o d y n un ezr a6 j t m x u1 s l;exact p16 Q0 28 u3 y u2 d n j u1 erz ut t m x u4 s l;rcases alignedPay with y|⟨y,c0⟩;exact p16 Q0 29 a7 b6 u1 re n ezr a6 j un t m x y s l;exact p16 Q0 30 c0 u1 u3 u2 n ezr u4 j d t m x erz s l;exact p16 Q0 31 a7 o u2 n ezr u4 erz j un t m x v0 s l;rcases alignedPay with y|y;exact p16 Q1 0 a7 o d u1 n ezr a6 j un t m x y s l;exact p16 Q1 1 u3 y d n ezr u4 erz j un t m x v0 s l;rcases alignedPay with y|y;exact p16 Q1 2 a7 o d u1 n ezr a6 j un t m x y s l;exact p16 Q1 3 u3 y d n ezr u4 erz j un t m x v0 s l
     ·exact vd1 Q5 0 j a6
     ·rcases h.zeros60 with ⟨a9,b2⟩|⟨a9,b2⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩
      ·exact vd1 Q5 0 j a9
      ·exact p16 Q1 4 a6 u3 ez ezr j n b2 y1 re t m x v2 s l
      ·rcases h.zero67plus with o|o|o|o|⟨o,b6⟩|o|o|o;exact vd1 Q5 1 o j;exact vd3 Q4 1 b2 o;exact p16 Q0 1 a7 ezr d erz n v0 b4 j un t m x o s l;exact p16 Q0 2 o erz u4 n v0 u2 u1 j ut t m x u3 s l;exact p16 Q1 5 o un erz n ezr u3 b6 j u1 t m x u2 s l;exact p16 Q0 4 o u4 d ezr erz n u2 b4 j ut t m x s l;exact p16 Q1 6 o u1 j n u2 erz d ezr u4 t m x u3 s l;exact p16 Q1 7 o j u3 erz u4 n u2 d u1 t m x ezr s l
      ·rcases h.neg hz with o|⟨o,b6⟩;rcases h.zero66 with y|y|y|y;exact vd1 Q5 1 y j;exact vd3 Q4 1 b2 y;rcases h.alignedZero73 a9 b2 with ⟨b3,alignedPay⟩|⟨⟨b3,c2⟩,alignedPay⟩|⟨b3,alignedPay⟩|⟨b3,alignedPay⟩|⟨b3,alignedPay⟩;rcases alignedPay with b8|b8;exact p16 Q1 8 a7 u1 u2 erz n ezr b3 j d t m x b8 s l;exact p16 Q1 9 b8 erz u1 ez n u2 d j ut t m x u3 s l;rcases alignedPay with b8|⟨b8,d3⟩;exact p16 Q1 10 a7 c2 u2 u1 n ezr erz j d t m x b8 s l;exact p16 Q1 11 u3 d3 erz ez n u2 u1 d j t m x ut s l;exact p16 Q1 12 a7 b3 u2 erz n d u4 ezr j t m x u1 s l;rcases alignedPay with b8|b8;exact p16 Q1 13 b3 u1 u2 erz n ezr a7 j d t m x b8 s l;exact p16 Q1 14 b8 erz u2 u4 n ut u3 d j t m x u1 s l;rcases alignedPay with b8|b8;exact p16 Q1 15 b3 u2 a7 u1 n ezr erz j d t m x b8 s l;exact p16 Q1 16 b8 u2 u3 erz n j u4 d ut t m x u1 s l;rcases h.zero67 with b3|b3|b3|⟨b3,c2⟩|b3|b3|b3;exact vd1 Q5 1 b3 j;exact vd3 Q4 0 b3 b2;exact p16 Q1 17 a7 erz d u1 n y b3 j ut t m x u2 s l;exact p16 Q1 18 a7 c2 y ezr u1 n u2 j d t m x erz s l;exact p16 Q1 19 a7 b3 y u2 u1 n ezr erz j d t m x s l;exact p16 Q1 20 b3 y ezr d n a7 u2 j re t m x erz s l;exact p16 Q1 21 b3 y v2 u2 b4 n j ezr ut t m x erz s l;rcases h.zero67 with y|y|y|⟨y,c0⟩|y|y|y;exact vd1 Q5 1 y j;exact vd3 Q4 0 y b2;exact p16 Q1 22 ezr u1 u2 v2 un n o y u3 j t m x s l;exact p16 Q1 23 ezr c0 o u2 n u3 d v2 j un t m x s l;exact p16 Q1 24 ezr y u2 o n av d v2 j un t m x s l;exact p16 Q1 25 y o d u2 n u3 ezr v2 j un t m x s l;exact p16 Q1 26 y u2 ezr o n u3 d v2 j un t m x s l
      ·exact p16 Q0 17 a7 re ez d n erz b4 j ut t m x u1 s l
      ·rcases h.alignedZero73 a9 b2 with ⟨o,alignedPay⟩|⟨⟨o,b6⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q1 27 a7 v0 ut u2 n o u1 j erz t m x y s l;exact p16 Q1 28 u3 y u1 d u2 n u4 erz j ut t m x s l;rcases alignedPay with y|⟨y,c0⟩;exact p16 Q1 29 y b6 u1 o erz n ezr j d t m x u2 s l;exact p16 Q1 30 u4 c0 u3 u1 erz n ezr j d t m x u2 s l;exact p16 Q0 22 a7 o u2 v0 n ezr u4 erz j un t m x s l;rcases alignedPay with y|y;exact p16 Q1 31 a7 o u2 u1 n ezr erz j d t m x y s l;exact p16 Q0 24 y v0 d u4 n ezr u3 erz j un t m x s l;rcases alignedPay with y|y;exact p16 Q2 0 a7 o j ut n u2 erz ezr u1 t m x y s l;exact p16 Q0 26 y v0 u4 n ezr u3 erz j un t m x d s l
      ·rcases h.alignedZero73 a9 b2 with ⟨o,alignedPay⟩|⟨⟨o,b6⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q2 1 a7 v0 ut u2 n o u1 j erz t m x y s l;exact p16 Q1 28 u3 y u1 d u2 n u4 erz j ut t m x s l;rcases alignedPay with y|⟨y,c0⟩;exact p16 Q2 2 a7 b6 u1 u2 n ezr erz j d t m x y s l;exact p16 Q2 3 c0 u3 u1 u2 n ezr erz j d t m x u4 s l;exact p16 Q0 31 a7 o u2 n ezr u4 erz j un t m x v0 s l;rcases alignedPay with y|y;exact p16 Q2 4 a7 o u2 u1 n ezr erz j d t m x y s l;exact p16 Q1 1 u3 y d n ezr u4 erz j un t m x v0 s l;rcases alignedPay with y|y;exact p16 Q2 5 a7 o u2 u1 n ezr erz j d t m x y s l;exact p16 Q1 3 u3 y d n ezr u4 erz j un t m x v0 s l
    ·exact p16 Q2 6 c1 v0 re u2 ez n v4 ezr j un av t m x l
   ·rcases h.fix with j|⟨j,b5,c1⟩;rcases h.noGPay with a6|⟨a6,d2⟩|a6;rcases h.zeros60 with ⟨a9,b2⟩|⟨a9,b2⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩;exact vd1 Q5 0 j a9;exact p16 Q2 7 d h.so u3 u4 n h.b0 b2 v8 j ut t m b1 a6 s l;exact p16 Q2 8 erz d u4 n v0 u1 j ut a7 t m b1 u3 s l;exact p16 Q2 9 a6 d n ezr erz ez j un a7 t m b1 u3 s l;exact p16 Q2 10 re ez d n erz b4 j ut a7 t m b1 u1 s l;exact p16 Q2 11 u3 ez d a6 n j u1 u4 ut a7 t m b1 s l;exact p16 Q2 12 ez u3 u4 n a6 u1 j d a7 t m b1 ut s l;exact vd1 Q5 0 j a6;rcases h.zeros60 with ⟨a9,b2⟩|⟨a9,b2⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩|⟨a9,b2,b4,a7⟩;exact vd1 Q5 0 j a9;exact p16 Q2 13 u3 ez ezr j n b2 y1 re a6 t m b1 v2 s l;exact p16 Q2 8 erz d u4 n v0 u1 j ut a7 t m b1 u3 s l;exact p16 Q2 14 y1 d a6 n v2 j ezr un a7 t m b1 u3 s l;exact p16 Q2 10 re ez d n erz b4 j ut a7 t m b1 u1 s l;exact p16 Q2 15 a6 ez d n ezr erz j re a7 t m b1 u3 s l;exact p16 Q2 16 a6 ez d n ezr erz j re a7 t m b1 u3 s l;exact p16 Q2 17 v0 re u2 ez n v4 ezr j un av c1 t m b1 l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,x⟩
   ·rcases h.noGPay with j|⟨j,b5⟩|j;exact p16 Q2 18 d ez az v0 n j u4 v8 um v4 t m x s l;exact p16 Q2 19 b5 v0 ez az u1 n d u4 v4 ezr t m x j l;exact p16 Q2 20 j u1 ez az v0 n d u4 v4 t m x ezr s l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,x⟩
   ·exact p15 Q6 4 rb v0 ez ezr n d u4 um v4 t m x s l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,x,b1⟩|⟨a8,x,b1⟩|⟨a8,x⟩;exact p15 Q6 5 y1 kwz ez n v2 uk v8 v4 t m b1 uv s l;exact p15 Q6 6 y1 kwz ez n v2 uk v8 v4 t m b1 uv s l;exact p15 Q6 7 ez kwz n v2 uk v8 uv v4 t m x y1 s a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hc
  have u0:=h.q.hL
  have u1:=h.q.he.1
  have u2:=h.pay.pos
  have u5:=h.q.hv.1
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,c4⟩|⟨m,s,c4⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases geFarG32Psi73psizx169a0n0sb more with t|t|t;rcases hf with a6|a6;exact p16 Q2 21 h.so t ie o d h.b0 a6 u2 uv y u0 s l u1 x hg;exact p17 Q3 0 h.so m u5 u1 o d h.b0 av a6 u2 y un u0 s l x hg;exact p17 Q3 1 m t u5 h.so h.q.ha d h.b0 u1 av u2 y o u0 s l x hg;exact p16 Q2 22 h.so t o d h.b0 ie m u2 uv y u0 s l u1 x hg;rcases hf with t|t;exact p16 Q2 23 h.so j ie o d h.b0 t u2 uv y u0 s n u1 x hg;exact p17 Q3 2 h.so m u5 u1 o d h.b0 av t u2 y un u0 s n x hg;exact vd3 Q4 2 m j;exact vd3 Q4 3 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q4 4 m j;rcases hf with t|t;exact p16 Q2 24 h.so m o d h.b0 ie t u2 uv y u0 s n u1 x hg;exact p17 Q3 3 h.so m u5 u1 o d h.b0 av t u2 y un u0 s n x hg;exact vd3 Q4 5 m j;exact vd3 Q4 6 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q4 7 j m;exact vd3 Q4 8 l m;exact p16 Q2 25 u2 h.so ie her gr h.b0 uv cm o y l c4 n um x m;exact p17 Q3 4 hw u6 ie her gr av u1 o uv y u0 c4 l d x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q4 9 j m;exact vd3 Q4 10 l m;exact vd3 Q4 11 j m;exact p17 Q3 5 hw u6 ie av her gr y u1 uv o u0 c4 l d x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Q4 12 j m;exact vd3 Q4 13 l m;exact vd3 Q4 14 j m;exact p17 Q3 6 hw u6 ie av her gr uv u1 o y u0 s l d x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.hi
  have u0:=h.q.he.1
  have u3:=h.q.ha
  have u5:=h.q.hc
  have u6:=h.q.hv.1
  have u9:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u9;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0∨(2*32≤L∧L<4*32)∨6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨o,a1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 Q7 0 hk u0 h.so u3 j u5 h.b0 u6 x s av n o wax1 a1 lmu m hg
    ·have l:=j
     exact p17 Q3 7 h.so hk x j u5 h.b0 ie s uv n o wax1 a1 lmu u0 m hg
   ·obtain ⟨o,a1,b1,b7⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 Q7 1 hk u0 h.so u3 u5 h.b0 u6 x s av n wax3 o hg b7 l m wax1
    ·have l:=j
     exact p17 Q3 8 h.so hk x u5 h.b0 ie s uv n wax3 o hg b7 u0 l m wax1
   ·obtain ⟨o,a1,b1,b7⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 Q7 2 hk u0 h.so u3 o u5 h.b0 u6 x s av n hg j b7 lmu m wax3
    ·have l:=j
     have a9:=j
     rcases step53 k (5) with d|d;rcases h.fix with a4|⟨a4,c0,c6⟩;exact p17 Q3 9 hk ie h.so wax0 u5 d lmu s a4 ut hg j b7 h.b0 u6 m wax3;rcases h.cash67 with b3|⟨b3,c2⟩;exact vd1 Q5 1 a4 b3;rcases step53 a (5) with b8|b8;rcases splitGap53 h.q.hp (by decide) (7) with c3|c3;exact p17 Q3 10 um hk h.q.he.2 lmu wax0 u5 h.b0 h.q.hv.2 h.so s hg j b7 n c3 m wax3;exact p16 Q2 26 u6 hk ie d g0x0 h.b0 h.so s um c3 cm wax1 b7 n m wax3;rcases splitGap53 (remAeps73 a) (by decide) (2) with c3|c3;exact vd2 Qd 0 ay b8 c3;rcases splitGap53 h.q.hp (by decide) (7) with c7|c7;exact p17 Q3 11 hk h.q.he.2 c7 wax0 u5 h.b0 h.q.hv.2 s lmu um hg j b7 h.so n m wax3;exact p18 Q7 3 c3 hk u6 ie h.b0 g0x0 ya c7 c2 um n cm wax1 b7 d h.so m wax3;rcases h.fix with a4|⟨a4,c0,c6⟩;exact p17 Q3 12 h.so hk x wax0 u5 h.b0 ie s uv ut hg j b7 lmu a4 m wax3;exact p18 Q7 4 c6 hk c0 n ie wax0 g0x0 av x a4 cm j b7 d um lmu wax3
   ·obtain ⟨o,a1,b1⟩:=mixCell
    rcases nu with j|j
    ·exact p18 Q7 5 hk u0 h.so u3 j u5 h.b0 ie x s av n u9 cm b1 lmu m wax2
    ·have l:=j
     have a9:=j
     rcases jlz with d|⟨d,b6⟩|d;exact vd1 Q5 2 d wax0;exact vd1 Q5 3 b6 wax0;rcases splitGap53 h.modT (by decide) (0) with a4|a4;exact p16 Q2 27 h.so hk x g0x0 h.b0 h.q.hs ie s ur a4 cm b1 d rv m wax2;exact p16 Q2 28 h.q.hK h.q.hs u0 a4 x g0x0 u6 s n un cm b1 d rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with o|o;rcases nu2 with j|j;rcases nu with l|l;exact p20 Q8 0 hk u0 h.so u3 o x h.b0 u6 cm s av n y2 y hL lmu3 l j m g0x0;exact p20 Q8 1 cm hk x l u3 o h.so h.b0 u0 ie n y u9 lmu3 s y2 av j m g0x0;rcases nu with l|l;exact p20 Q8 2 cm hk x j u3 o h.so h.b0 u0 ie n y2 lmu3 u9 y s av l m g0x0;exact p20 Q8 3 cm hk x j u3 o h.so h.b0 u0 ie n y2 u9 y s l av lmu3 m g0x0;rcases nu2 with j|j;rcases nu with l|l;exact p20 Q8 4 cm hk x o u3 j h.so h.b0 n ie lmu3 u0 lmu2 y y2 l av s m g0x0;exact p19 Q9 0 cm hk x u3 j h.so h.b0 u0 ie n y u9 lmu2 s y2 av l m g0x0;rcases nu with l|l;exact p19 Q9 1 cm hk x u3 l h.so h.b0 u0 ie n y2 lmu u9 y s av j m g0x0;rcases h.bucket hg with a9|⟨a9,b2⟩|⟨a9,b2⟩|⟨a9,b2⟩;exact vd1 Q5 4 a9 g0x0;exact p19 Q9 2 h.so hk x o ie h.b0 b2 s uv n y2 ur y lmu3 l ue j m g0x0;rcases nearDiv53 nuq3 with d|⟨d,b6⟩;exact p19 Q9 3 h.so b2 x o hk h.b0 ie s uv n y2 d y lmu3 l u0 j m a9;rcases splitGap53 h.modT (by decide) (0) with a4|a4;exact p18 Q7 6 h.so d x b2 h.b0 u0 ie s ur a4 hk y2 rv y l j m a9;exact p18 Q7 7 h.q.hK d u0 a4 x b2 u6 s n un h.q.hs y2 rv y l j a9;exact p19 Q9 4 h.so hk x b2 o h.b0 ie s uv n y2 ur y lmu3 l ue j m cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have n:=h.q.hv.1
  have s:=h.q.hL
  have d:=h.q.he.1
  have u4:=h.q.hi
  have u6:=h.pay.pos
  have u8:=h.q.ha
  have v1:=h.q.hc
  have v3:=high.w2
  have v4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u5 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz : L<0∨(2*32≤L∧L<4*32)∨6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Qc 0 hw l h.b0 v4 n h.so u8 wax0 hg
   ·exact vd8 Qc 1 n hw v4 u8 h.so h.b0 wax0 l hg
   ·obtain ⟨a8,x,b1⟩:=mixCell
    exact p17 Q3 13 hw l u5 n u8 h.so v1 h.b0 av hg ie u6 wax1 wax2 b1 m wax0
   ·obtain ⟨a8,x⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 h.q.hp (by decide) (14) with a6|a6;rcases step53 r (28) with a9|a9;exact vd8 Qc 2 h.so l n u8 a9 h.b0 v4 hg wax0;rcases h.uCases with o|⟨o,b6,d0,d1,d4⟩;exact p17 Q3 14 hg u6 j av a9 v1 h.b0 wax0 a6 o l n s wax1 x m la;exact vd9 Qa 0 h.so n v4 a6 h.b0 wax0 d0 hg l h.q.he.2;rcases h.uCases with a9|⟨a9,b2,b4,a7,d5⟩;exact p16 Q2 29 a6 cm d u4 h.so g0x0 h.b0 wax0 u6 j s wax1 x a9 m ie;rcases step53 r (30) with o|o;exact vd9 Qa 1 hg h.so l a6 b4 ie h.b0 o n wax0;exact p16 Q2 30 u4 o d j cm uv g0x0 h.b0 wax0 h.so u6 n s wax1 x m;exact p17 Q3 15 j l u5 h.so d u4 v1 h.b0 un hg u6 n s wax1 x av wax0
   ·obtain ⟨a8,x,b1,b7⟩:=mixCell
    exact p17 Q3 16 av l h.b0 h.so d u4 v1 n u6 hg u5 un wax1 wax3 b7 m wax0
   ·obtain ⟨a8,x,b1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (22) with a6|a6;rcases splitGap53 h.q.hp (by decide) (10) with a9|a9;exact vd9 Qa 2 v4 n a9 u8 l h.q.he.2 h.b0 hg h.so wax0;exact vd9 Qa 3 ie l n a6 u8 h.so h.b0 hg a9 wax0;rcases h.uCases with a9|⟨a9,b2,b4,a7,d5⟩;rcases h.vCases with o|⟨o,b6,d0,d1,d4,d6⟩;rcases splitGap53 h.q.hp (by decide) (11) with a4|a4;exact p17 Q3 17 u4 l u6 a9 cm g0x0 h.b0 o a4 a6 h.so j s wax2 b1 m la;exact p16 Q2 31 cm a4 u6 u4 g0x0 h.b0 o d a9 j s wax2 b1 h.so m wax0;rcases splitGap53 h.q.hp (by decide) (11) with a4|a4;exact vd6 Qe 0 l b6 h.q.he.2 d1 hg a4 wax0;exact p17 Q3 18 l h.pay.floor o uv cm u4 g0x0 a4 ie j s wax2 b1 b6 m wax0;rcases step53 k (21) with o|o;rcases step53 e (0) with a4|a4;exact vd9 Qa 4 l a4 o n h.so h.b0 hg b4 ie wax0;exact p17 Q3 19 l a4 o n u6 h.b0 v1 h.so hg b4 um j s wax2 b1 m wax0;rcases h.fix with a4|⟨a4,c0,c6⟩;exact vd1 Q5 1 b2 a4;exact p17 Q3 20 c6 a9 u5 o l g0x0 u4 cm uv ie s wax2 b1 wax0 av ut;exact p17 Q3 21 j h.so u4 u5 d l v1 h.b0 u6 hg n un s wax2 b1 av wax0
   ·obtain ⟨a8,x,b1,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,t⟩|⟨j,t,c1,b9⟩|⟨j,t,c1,b9⟩|⟨j,t,c1,b9,c8⟩|⟨j,t,c1,b9,c8⟩;exact p17 Q3 22 t v3 j n lm g0x0 ie u5 d cm av wax1 wax2 b1 l wax0;exact p17 Q3 23 b9 d n t u8 l g0x0 cm j ut wax1 wax2 b1 v3 m wax0;exact p17 Q3 24 b9 lm cm high.w5 g0x0 ie v3 u4 j ut wax1 wax2 b1 l m wax0;exact p17 Q3 25 b9 n t l ie g0x0 lm cm d j ut wax1 wax2 b1 m wax0;exact p17 Q3 26 b9 n cm d l g0x0 ie t lm j ut wax1 wax2 b1 m wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,x⟩:=mixCell
     rcases h.mains60 high with ⟨j,t⟩|⟨j,t,c1,b9⟩|⟨j,t,c1,b9⟩|⟨j,t,c1,b9,c8⟩|⟨j,t,c1,b9,c8⟩;exact p17 Q3 27 t u4 d j ie g0x0 lm cm u8 u5 av s y7 x l wax0;exact p17 Q3 28 b9 d n l u8 t g0x0 cm j ut s y7 x v3 m wax0;exact p17 Q3 29 b9 u4 cm high.w5 v3 g0x0 ie lm j ut s y7 x l m wax0;exact p17 Q3 30 b9 n cm l ie t g0x0 d lm j ut s y7 x m wax0;exact p17 Q3 31 b9 cm d t l g0x0 n lm j ut s y7 x ie m wax0
    ·obtain ⟨a8,x⟩:=mixCell
     exact p17 Qb 0 ge8 h.pay.floor ie lm n l g0x0 d cm v3 av u5 s wax1 x m
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p17 Qb 1 av l d g0x1 u4 lm h.b0 ie h.so u6 u5 un s y y2 m g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p17 Qb 2 av g0x1 d u4 lm l h.b0 ie h.so u6 u5 un s y y2 m g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p17 Qb 3 av l d u4 g0x1 lm h.b0 ie h.so u6 u5 un s y y2 m g0x0
