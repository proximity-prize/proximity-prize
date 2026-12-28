import ProximityPrize.SubmissionBinaryLower.GCell75
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG512Psi73psidx403a0n0R
open GCell73
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def w1:Int:=0x5b390bdb2538cf4c5d8d1905e85
def w2:Int:=0x7921be2c3a4193c8a6f024d35f4
def w3:Int:=0x1ae79a28d850344891f34b54c6e0
def w4:Int:=0x5ee665292a0c48918a176c8ca9
def w5:Int:=0x275ed829ba37eb37eff2b6eccda
def w6:Int:=0x15707b3b6ef833abee8899e5b5d
def w7:Int:=0xcaed4c73cee835afdcd1e
def w8:Int:=0x527c7637f3ffee7a7237ee88eb7ebe3
def wl:Int:=0x111ab23916faa6de518a74b11b8f
def wn:Int:=0x11cb32f7b7e24d9b49e4645a5fb
def wo:Int:=0x7476fe3e7acdd5e7533887e66c345d
def wp:Int:=0x45f3dc8daf89291b0f94351b067c3ef
def wr:Int:=0x761c887d2ea7c1a7cfd824c668e
def ws:Int:=0x405171b24ce89b03cb99cdb1217
def wv:Int:=0x50b6ce7a88f09cd9b5d9e1fe54a0
def wB:Int:=0x39375b34beaa807ab7c8bd7c7d40
def wN:Int:=0x3c3389c65cd6e69fab9ed2a57aa7340
def wQ:Int:=0x55b759e0c5e6e11dd7e4c7e98139eb4
def wR:Int:=0x2c0a1015eeca5abf3db3239e786cb640
def wT:Int:=0x9c530e9d2b404b7675c1113176d5d40
def wV:Int:=0x16b653a84aec4bb59f4d06e7a1dc
def w00:Int:=0x5814202bdd94b57e7b66473cf0d96c80
def w02:Int:=0x249e4eda13a0523a0f38cb30f40
def w03:Int:=0x15d64fabb706981b5f9a997b3449d17
def w04:Int:=0x3e02b26a8287d678b6ccd4fbbee0
def w05:Int:=0x35cf3451b0a0689123e696a98dc0
def w0f:Int:=0xaba6119e3bff8170275a387577c0
def w0h:Int:=0x6ddaec8e3ae0f6ae2daa6192dc0
def w0l:Int:=0x5e108745f10fc8597c2829228fa54140
def w0r:Int:=0xf77562a7dbffcb6f56a7cb9ac27c3a9
def w0s:Int:=0xd1db95a90e9b7b512ebc9f511374bcd
def w0x:Int:=0x3206773002456d9a3e75058417388b00
def w0A:Int:=0x11a3195d1d32f590c74787b67aeefc3c0
def w0E:Int:=0x1e4fc10be65a4c3225d57227b660
def w0F:Int:=0x101260da251b4a35987ae57bc83adc1c
def w0J:Int:=-0x14bdd1175d75f63af0e09eccca48
def w0K:Int:=0x841e3041cc5f103db9196adb694622c0
def w0R:Int:=0x5aef4323b30ee496718056772320
def w0S:Int:=0x12d01b0dfd032811e5a1a1d3b6544040
def w0T:Int:=0x1083c608398be207b7232d5b6d28c4580
def w0Y:Int:=0xb7178a4262219b224c1bf7f4c40
def w0Z:Int:=0xa16d9cf511e139b36bb3c3fca940
def w13:Int:=0x92b345a6cdccd1cae78eadaf7d699c00
def w1e:Int:=0x124f276d09d0291d079c65987a0
def w1q:Int:=0x5cc4c91c2d149f868f294700dfc0
def w1v:Int:=0x19c6e4f17c3ffa8643b17a8ac9979b6f
def w1w:Int:=0x24652f73866052d84a01aa7801d05d1
def w1x:Int:=0x15dc34ec46dadcd874de50987206d3ab
def w1C:Int:=0x73d1e6bc33283f09dab36ba54ca0
def w1H:Int:=0xdc32506da9f3c5bc347fb2185a1f8f40
def w1N:Int:=0xb49a9d531684b3df02dc77f06ff59c0
def w1O:Int:=0x18e1df72c779ef335df45d8f3760
def w1P:Int:=0x15b75b4349978bd1d901a42efe5e0
def w1T:Int:=0x1ac94c163dd8265953777e78f8621984
def w1U:Int:=0xd71768d814fed741f17b1c832fa08b40
def w1X:Int:=0x1d4f92bd781c0e2636143339464817c0
def w21:Int:=-0x3e3973461861e2b0d2a1dc665ed8
def w22:Int:=0x6ab2c24a6d03401b2419c060a080
def w27:Int:=-0x16ea475424cd3d506c4322adfb1b224a
def w28:Int:=0x37e6d85c4346374b551b3da5fc78577d
def w29:Int:=0x1258bf34110da2ea1a84708f018d45d40
def w2j:Int:=0x975bbe2faaab301010690ac08c92c400
def w2k:Int:=0x1e19c4e32e6b734fd5cf6952bd539a0
def w2l:Int:=0x30eca88ad8245d1af1612c28042364e0
def w2u:Int:=0x398251f7e4aec9cf444b6b9eeda0
def w2y:Int:=-0x44bed5fc6e67b7f144c96809f15166de
def w2z:Int:=0x321b0bb063fb474b4321ebd1bbf3258
def w2A:Int:=0x8be7b91b5f1252361f286a360cf87de
def w2I:Int:=0xb31417d2b7bd0a24b7676e5e6740
def w2J:Int:=0x484e6e4dc5578c83083dda73d67a0
def w2K:Int:=0x5040fb4e0ed1d45624002b851720
def w2O:Int:=0x92fe158db84de7e299e208d1b96be680
def w2P:Int:=0x155f4aff663fa1b53319e2a227b12ac40
def w2Q:Int:=0x125668b4d9b99a395cf1d5b5efad33800
def w2R:Int:=0x1b83f38e7dea7006c8fd5b69f963df940
def w2S:Int:=0xfa2053f00b5b240338491b94741ab700
def w31:Int:=0x92793b684e8148e83ce32cc3d0
def w32:Int:=0x4aa59e58566dcd9a19dd18ada620
def w33:Int:=0x1458aaf16dc903d2b40a562f80ffc
def w34:Int:=0xf5294fdcf408ad1d3b6b333fe057
def w35:Int:=0xff0b2fdea1010307231ef3ba063
def w36:Int:=0x69cee4f02476482654dc4b9c689e
def w37:Int:=0x399e4b2fba3b0ade110f1d99589f
def w38:Int:=0x7415d182ed26aacae144c58651e3
def w3r:Int:=0xdf704f5f9469102c228098f86820
def w3s:Int:=0x54e5a3b2cecc09dd005053fa5760
def w3t:Int:=0x99c4c51dc06a3949cdeb7d3e909c0
def w3u:Int:=0x26b1f080f9b78e43a06c41d770a1
def w3G:Int:=0x5a4d4ea98b4259ef816e3bf837face0
def w3H:Int:=0x4e4eef420ae0b0c7140a3629d96c0f40
def w3I:Int:=0xb0284057bb296afcf6cc8e79e1b2d900
def w3Y:Int:=-0x253161ccdd4f7223307b7d35f820
def w3Z:Int:=0x142db39ea23c27366d76787f95280
def w40:Int:=0x778504626736a047fb18409aac80
def w41:Int:=0x3134b9f50a5f6e7e04745109c7e0
def w42:Int:=0x9acbfb30dfab929ed97822a190
def w43:Int:=0x31c4fdb9b4855a1f709cc956558
def w44:Int:=0x4e724e5f88ca4a709c99396aa860
def w45:Int:=0x2390eb6e24566ab3b6b340203580
def w46:Int:=0x356198e727a6e8d1ddad2d0f1f1
def w4B:Int:=0x61b3b5eebf4e139d4000a20cf87f0700
def w4C:Int:=0x25c0400f9195734a0224b7e75b792e00
def w4D:Int:=0x7140c02eb4c059de066e27b6126b8a00
def w4E:Int:=0x1d652a45db54ee9bf6cc8cdacce3a4640
def w4F:Int:=0x4e29541b19e60a2e71487fe6c9a44c80
def w4G:Int:=0x118cc609e937d2271538e5f294aeceb8b
def w4H:Int:=0x15f2d1f17cf13d84fcec7ae26058a60f7
def w4I:Int:=0x1512890771e5b91a0744c2e7d2448b280
def w4J:Int:=0xfb134c9e2892104227c523f6cb8645c0
def w4K:Int:=0x3948e445fa770fd06fd60663203441440
def w4L:Int:=0x28c2ecff79f46596e28e1cb616ace64f7
def w4M:Int:=0x3637ac5ddc2627babae67691043771800
def w4N:Int:=0x150c8729c57ae282dcfa7d1bd57d6aa00
def w56:Int:=0xac86f5e7ae0c5d6dcce242dcc8e0
def w57:Int:=0x80951c1181801c890df98ac5cc0
def w58:Int:=0x1af18f2705a5991021a14906db0
def w59:Int:=0xc713f6e6d215687dc2732559560
def w5a:Int:=0x2676c647ee9a208684fb80ae2400
def w5b:Int:=0x357b5bfea2d104f621b2d5dead00
def w5c:Int:=0x2cb00fdfea7b69a26d4ceb64e1a0
def w5s:Int:=0xf0ce2719735b9a7eae7b4a95ea9cd0
def w5t:Int:=-0x729364a4b80232921d4fad65e787ab72
def w5u:Int:=0xcd77d315334579232ce0c1b327faf0c0
def w5v:Int:=0x61d95115b048ba35e2c258500846c9c0
def w5Q:Int:=0x16e2f1484c44336449837efe9880
def w5R:Int:=0x493c9db42740a4741e719661e8
def w5S:Int:=0x6b9e68a36140d12247cd2d531b80
def w5T:Int:=0x90930fb8257fa3f17cd92174c370
def w5U:Int:=0x6bb39e7781ed115317bed85128e0
def w5V:Int:=0x2b2c1d7711177bffddeceb3dad560
def w5W:Int:=0x216d27ff443c9755aaa599a9e8ba0
def w5X:Int:=0x1f2abe2395538bcde9f4932143c23
def w5Y:Int:=0xf9bb678aeeb75b79ffe63ec9f020
def w5Z:Int:=0x1adc6b44b04adab76e6fa220b5020
def w60:Int:=-0x16b653a84aec4bb59f4d06e7a1dc
def w6q:Int:=0x139affce0447a0b4965d02f985ecb4a40
def w6r:Int:=0x7563b2e955b0c3a4b17a7a7637218440
def w6s:Int:=0x4b09b2c8036824675daf884622d4d080
def w6t:Int:=0x9ebbe44606caa2170183c56a5266de1c0
def w6u:Int:=0x8b32077e6bbfe26ea0be62870d65e0f1
def w6v:Int:=0xc488cd096f3b58f65c6f6554d6985cf
def w6w:Int:=0x760b842f1837755daa4a199d9af1aa35
def w6x:Int:=0xc86c2ec18fed1d2d0c87af46efcc96
def w6y:Int:=0xce6e1a4d8f3b92c1b8e2fd0332c8f98
def w6z:Int:=-0x1258bf34110da2ea1a84708f018d45d40
def w6A:Int:=0xbf8ce3426f625b60183c3cb3d97a980
def w6B:Int:=0x34d6c5749ff3feacd29fd29466d263ce
def w6C:Int:=0xbaa7b80736425111473f1fdf71a6b080
def w6D:Int:=0x44bed5fc6e67b7f144c96809f15166de
def w6E:Int:=0x7d2f272665713026f5ae4d85144e279e
def w6F:Int:=0x1c92734aeca24b09f2a197f88068a3c
def w78:Int:=0x181bf54348480559b29eca051640
def w79:Int:=0x6a1cbaab2a68f4d1519d5b68fda0
def w7a:Int:=0x404a8e08c0c00e4486fcc562e60
def w7b:Int:=0xdc20e132b290ea1a340786c02e0
def w7c:Int:=0x1eec4309645c352cda6317aaf540
def w7d:Int:=0x225469ec72664d166e453e7de4c0
def w7e:Int:=0x32e95977e65cb2be559e561b9f40
def w7f:Int:=0x2142de9a4080e24d09eaabb9e140
def w7g:Int:=0x1288c5abcb31c0a5f3a7becd446a0
def w7h:Int:=0x134147993f0bf29d7c46f6582dc81
def w7i:Int:=0xa8619c61e1bbb2f8d8b2d4917ea0
def w7j:Int:=0xec3910fa5d4f834f9fb0498cd1c
def w7H:Int:=0x267b1bdbbc983fa4ae9f3fca46994280
def w7I:Int:=0x7f0348ac376a21c37614d5463ec71ec0
def w7J:Int:=0x138a61d3a568096eceb822262edaba80
def w7K:Int:=0x6d2f8e5a9320f888de04ff680571173
def w7L:Int:=0x163bc17ae809a93fd7b090d7f2b28ba0
def w7M:Int:=0xc8cf5a8c56671ade040664a218d1c8c0
def w7N:Int:=0x25a0361bfa065023cb4343a76ca88080
def w7O:Int:=0x7867138cb9adcd3f573da54af54e68
def w7P:Int:=0xee6f90a8506d6b01cf49a849857a4940
def w7Q:Int:=0x5789525853954e8aa3faf1942ca899e0
def w7R:Int:=0x90a567ab4df59be25c52115a0a11bcfc
def w7S:Int:=0x8670543110eccf0e92eb267b7c019d4f
def w7T:Int:=0x1fc328aa452e91219b17d02aa191da040
def w7U:Int:=0x22d57824fd6a85b533234bbddbc095a80
def w7V:Int:=0x5f3d2f9993212be564d90bb2c97b9f82
def w7W:Int:=0x27b5b3b43ff93bee900bb858175e5e440
def w7X:Int:=0xace0335cdccaf0b72f1c37dc96eda0c0
def w7Y:Int:=0x234bf9d78b97210136d6151ee513ec80
def w7Z:Int:=0xba479a2c6f94e79ea29ac31fa534a800
def w80:Int:=0x5bbc4b0182a09936e7bafa9a0810ad40
def w81:Int:=0x2aa8cc7f9d9217db98c1fd784843b100
def w82:Int:=-0x35ea02ed075da3707f9656906b161a7
def w8y:Int:=0x59442cf97b070766848896862300
def w8z:Int:=0x2ca2167cbd8383b342444b431180
def w8A:Int:=0x92d1dd4f31ce4dde1a24b667c40
def w8B:Int:=0x192a8970024df98eeb08e472d780
def w8C:Int:=0x1470e952543c8f79774ce8f19d00
def w8D:Int:=0x128b6e0c59f80e5ff5efb5562f25
def w8E:Int:=0xb95bd492e02e1d8f85b067b1e40
def w8F:Int:=0x326cf5215484f49fbe71ce80a0a0
def w8G:Int:=0x3623f305c1b73f16574c828ed20
def w8H:Int:=0xb1d49926b5b01582918040a10b80
def w8I:Int:=0xfeb0eb186c641d9700f0fbef0620
def w8J:Int:=0x11593dc60b8a850fb4a747aed9ea0
def w8K:Int:=0x28b60ce543b1ec17cc36d2efbc9a0
def w8L:Int:=0xf125ebe40ae198f51777df523ff20
def w8M:Int:=0x4e1b5e528fb8f80fecdb5dea76e0
def w8N:Int:=0x1315780f437f306866ce55357d8b40
def w8O:Int:=-0x41818db91d2424c064f71683ae7d8
def w8P:Int:=0x78f65a325e95266d0a4141bb3960
def w8Q:Int:=0x82ab8643675470a5935751f78860
def w8R:Int:=0x36ed76471d707b5716d530c96e0
def w8S:Int:=0x38ca5c38e66c70f16429f3270d10
def w8T:Int:=0x11db421f70015ca8b5b325869910
def w8U:Int:=0xb03ca19235b74b36bc5ed4cfde50
def w8V:Int:=0x47753ce42d74345bc71db5ea6c40
def w8W:Int:=0x365a0d9b203f5a9b8143c1b9f000
def w8X:Int:=0x86b7cbc31c3bfd50a8266d22470
def w8Y:Int:=0x2b8786da707e342d39d1663ac7a0
def w8Z:Int:=0x23ae603942de1cd49b29adbe84e00
def w90:Int:=0x11f3b7fbb6b07f21f1c3a108b77e0
def w91:Int:=0xad5438b417d708d91efed7443a40
def w92:Int:=0x6d04dc61c142fd327c44da5df00
def w93:Int:=0x1b417a8ef87f30edcdbbc18a6420
def w94:Int:=0x81543a1446d1834e0f3bb7ef5601
def w95:Int:=0x2c941d19908b9dc4173bab214160
def w96:Int:=0xcd24217fa33602cd6fe803a0c00
def w97:Int:=0xeb56eb1e9a5edf51d5cbac3ff920
def w98:Int:=0x4ebdb053746fd66fdfe56dd99b4
def w99:Int:=0x608ddd328ac82fc740e71ae44398
def w9a:Int:=0x37ca12b34bf72b34c8b93bd0f430
def w9b:Int:=0x65d15f2e421829ccb6c1091f58a0
def w9c:Int:=0x21840be7efdc8f39d1f9b08ba938
def w9d:Int:=0x1c45a7206e9cae1944bab3bf12fc
def w9e:Int:=0x6880617628f1ffe7c62976b39fc4
def w9f:Int:=0x1dc140b51344df3b8ae3117145a0
def waI:Int:=-0x1068b1189f2854fa1a860369131b8828
def waJ:Int:=0x3037228e6f51dea0c970b07358b09454
def waK:Int:=0x34e94c175798e0b255d6972370ccf4b40
def waL:Int:=0x2e66027f793ff624e03f762d04774afb
def waM:Int:=0x4182ef032513c8521ecfcc719cdd745
def waN:Int:=0x27592c0fb2bd271f38c35ddf33a5e367
def waO:Int:=0x8d9c1e793162aecb14ed3bb0961c7c0
def waP:Int:=0xcd3b3f3e9881536e4dfbfee17886b80
def waQ:Int:=0x505be442b988730bfa667b6ae9264c8c
def waR:Int:=0x4d54aed474bfef92cb146fa05cc6d24d
def waS:Int:=0x41949ec4d49096895e9af1c956147b01
def waT:Int:=0x8e303511662efe9197ddfe2f8c419940
def waU:Int:=0x42efc8d972225e4a015776e0b2f09840
def waV:Int:=0x9613659006d048cebb5f108c45a9a100
def waW:Int:=0x1fc0d22b0dda8870dd8535518fb1c7b0
def waX:Int:=-0x22d57824fd6a85b533234bbddbc095a80
def waY:Int:=0x3a2e81ab0be62c68ecc9cd94dba6ed26d
def waZ:Int:=0x1a8d45b6b94280c613ec7b311c255740
def wb0:Int:=0x1280c45beb0e63ae86c88648e8105dacaf
def wb1:Int:=-0x101260da251b4a35987ae57bc83adc1c
def wb2:Int:=0x834588c4f942a7d0d4301b4898dc414
def wb3:Int:=0xd35b15d27fcffab34a7f4a519b498f38
def wb4:Int:=0x4962fcd044368ba86a11c23c06351750
def wb5:Int:=0x1c4d8a30c44adf70c8cec32301774cec
def wb6:Int:=0xf2f6827172f4a69d98026aad1bd13a0
def wcJ:Int:=0x60571c56f4ee238f25121379a3a0
def wcK:Int:=0x112a34f63933268b37229f3ef260
def wcL:Int:=0x5a66d2aa6073caff559435a0da60
def wcM:Int:=0x256169afa5fa3c9aeb841b5d3a64c
def wcN:Int:=0x109af12535818044ca14287e52be40
def wcO:Int:=0x84d78929ac0c022650a143f295f20
def wcP:Int:=0x1c269aa8a07c87f890de8ab8d2b0b
def wcQ:Int:=0x1d491937b3f9ca64e99d3a7f6827
def wcR:Int:=0xc2644b4e0774196430be67313746
def wcS:Int:=0x69db607573e97f20e9c277de31b3
def wcT:Int:=0x11a8152546d69da5deb6f2796aa6c0
def wcU:Int:=0x4810fabbf2d6b216706ca3ceb900
def wcV:Int:=0xc762d8db02301fd2c3caf62512480
def wcW:Int:=0xfa4bdf32c990db4a4f594f2acb700
def wcX:Int:=0x163fae1ca08729d8e8e36e96de9ec0
def wcY:Int:=0x550dc06157760faa1aa598fd04120
def wcZ:Int:=0xd3d326bf692a371c9947649c0c8e0
def wd0:Int:=0x37386d0a4374c4aba357deebde60
def wd1:Int:=0x12477d93b8d0ca99e038b5be8a2ec0
def wd2:Int:=-0x3ea52f90139b9e53dbc6a6a3db6d8
def wd3:Int:=0x14359bef15130b7c3dd7b78eacfa0
def wd4:Int:=0x271fc1223643a3146d4955fd2660
def wd5:Int:=0x560291f73bcbbcd4a143f39914
def wd6:Int:=0xceefe4d96136d4fbd88265ee8c
def wd7:Int:=0x1229ac0b76ce0472c15b0e8741d0
def wd8:Int:=0x52d114e676a8f6bc808f5c4b490
def wd9:Int:=0x2c2d240835f703bc82acb2564b8
def wda:Int:=0x774ee978305ff2aa9867039e0f90
def wdb:Int:=0xe72d6535380a9c79ad931538940
def wdc:Int:=0x16856485f9983f1f740897b1bba0
def wdd:Int:=0x1ae6a84c43cd6220877dd5931bb0
def wde:Int:=0x8128e32a6179557d92f665e3260
def wdf:Int:=-0x1a2351eb9adb5c32e123acf1c6e8
def wdg:Int:=0x1913fc5f280f93988a8fb79fc2b84
def wdh:Int:=0x591f2ea74c89ad306375e988d2c60
def wdi:Int:=0x3ca6329930818830293610891420
def wdj:Int:=0x12e2cf745eb4c2eacf5e362e39189
def wdk:Int:=0x13a5b2f185b48b062196d9791efd
def wdl:Int:=0x826a2c0a38d93b294ad3fdf06922
def wdm:Int:=0x47049834df962b2986247dc8ea41
def wdn:Int:=0xbd875e1eb794c99680c8f3ac5ee40
def wdo:Int:=0x58ea4c935ad80ac148c0205085c0
def wdp:Int:=0x24f83ad94d18e8e70ee1c90544e0
def wdq:Int:=0x1f0159354143eb3c5b666a7ddf70
def wdr:Int:=0x15f9b0dba65c967928449b13b3020
def wds:Int:=0x8e5fa07eeb4976ad30de40c47640
def wdt:Int:=0x105e4a4e1528016f52bf6815f22c0
def wdu:Int:=0x2b1c135c179b2bc4afbe92a51cab
def wdv:Int:=0x59796d8e1140142442376d6075e0
def wdw:Int:=0x7c117bc4066309ec7b531a5e3bff
def wdx:Int:=0x5f5b01a3200c5beffac2205e01f
def wdy:Int:=0x10043fcd43ac679d149799b32b01
def wdz:Int:=0xaca3c75fe7930ae3f8ed514a0fbf
def wdA:Int:=0x1eed45bb8945f1892c7456dd34ff
def wdB:Int:=0x6fb827afca34881611404c7c3410
def wdC:Int:=0x13b9457f6f31721bc532d3a1f7823
def wdD:Int:=0x3e3973461861e2b0d2a1dc665ed8
def wdE:Int:=0xc87b85917e44af77fbaf37072648
def wdF:Int:=0x4850c736ace4581199e61ec45e48
def wfP:Int:=0x4489be58382cac0facae2516c1feb200
def wfQ:Int:=0x83b0bd61eb16187d476b6cc9fc4dc1c0
def wfR:Int:=0x578e9a5da1a6c0fffd983cec06663ec0
def wfS:Int:=0x29496f148fddb51349d7f16490e5eadc0
def wfT:Int:=0x582f7ed191fecbd3e465a69066aaed2c0
def wfU:Int:=0x1c382894fb84bc1ad87272bd917e6060
def wfV:Int:=0x55bfe3e76f25865be6f918b46944d880
def wfW:Int:=0x25e04a032924967039062c274a49db8
def wfX:Int:=0x70a08e6cbef4aa1ef406e2766858268
def wfY:Int:=0x8d68e3c9e47d8465c36fe053ac8193a0
def wfZ:Int:=0x111ad5c7dac5d4f7e780c003e9ef90560
def wg0:Int:=0xeffe333753d05f597825e40144fa5480
def wg1:Int:=0x6af6182004d3138487189c4c89b2ec40
def wg2:Int:=0x25d045095d5d04dd1d95720752e184c0
def wg3:Int:=0xd23cbe0221a9dc3f0d066682d485ae0
def wg4:Int:=0xfb1894a376a382b781626f4ea543eaa0
def wg5:Int:=0x76fa6461aa447279c84904733bfdc7e0
def wg6:Int:=0x8a37f24f8890924c1f98a4585f4a6920
def wg7:Int:=0x38705129f7097835b0e4e57b22fcc0c0
def wg8:Int:=0x85ee7c6f3538bfbea155785cd9ea7f94
def wg9:Int:=0x44cfb922451c2dcad067e7a79c29dcc40
def wga:Int:=0x80e278b76d3fe49f527764b5eff6092b
def wgb:Int:=0xb5f9ed419fe19e39720854580911d15
def wgc:Int:=0x6d4d089d6246503a485792fa3a222257
def wgd:Int:=0x92f9d35d48a8a90bd1fec046007235f40
def wge:Int:=0xbcc1404dd7eb40720ab79784c95de600
def wgf:Int:=0x21078c107317c40f6e465ab6da5188b00
def wgg:Int:=0x4a763a123dbd3b1df6cb513562457ec0
def wgh:Int:=0x7cea2422214ba078a6ee54cae6766ac0
def wgi:Int:=0x1120655e0318c48b3b6354ed95b74803
def wgj:Int:=0x874991de04d56366c07f71f0879994c0
def wgk:Int:=0x4cca7656ac2c6a408b387fbde9da12c0
def wgl:Int:=0xff265fbdad0b804f56acb76083b42fd
def wgm:Int:=0x9b0f71bf0deccaad2f79221db6e14cdb
def wgn:Int:=0x3923e32a3c6e6ab2e03bce024d594aa8e
def wgo:Int:=0xa5c1b39eed6de08af64129063afee3c0
def wgp:Int:=0x4a164e15bcd508b64c4ff00a9586b700
def wgq:Int:=0x709169f1796d485afaef2fd4dc1ff980
def wgr:Int:=0x5c5abbc66bebe957b57030dcdbc3bd40
def wgs:Int:=-0x38705129f7097835b0e4e57b22fcc0c0
def wgt:Int:=-0x55b759e0c5e6e11dd7e4c7e98139eb4
def wgu:Int:=0x43dc5f12fad198344b8de6c6c8b12296
def whX:Int:=0x13f884daab9adf37e5fa8e78505e0
def whY:Int:=0x7c0564d5050facf16d99a9f77dc0
def whZ:Int:=-0x39c9b2d73218eb26d1063b8c99
def wi0:Int:=0x14ffe04d046b626d2bb246ff3f5c60
def wi1:Int:=0x32289d10c94324b5d6801b332e740
def wi2:Int:=0x12c6ed88e87feb8dce9d243d7fa4a0
def wi3:Int:=0x3965bb7c8c75a8a6742b51ed833e0
def wi4:Int:=-0x17d9cc74a74a2f2750972ddfd9e80
def wi5:Int:=0x4630592a3809dd6f0e36b119ebb0
def wi6:Int:=0x3c7b2d192f4a93368520a0dd9cb0
def wi7:Int:=0xb95cda2c38c1edfeb4c02f11c50
def wi8:Int:=0x726eb6697d5500f56f917af8fa80
def wi9:Int:=0x344d865979c88c402db6c4bf6fe0
def wia:Int:=0x2a5dbbad8a7e4edeff24d72a4180
def wib:Int:=0xd7066cea157d58139329e0feb20
def wic:Int:=0x15a9ed4d5040616ee06833f81ac0
def wid:Int:=0x9ce8930c6d59a4c089244e3e4fa0
def wie:Int:=0x2c8cde959c8494d329ebb2f6b340
def wif:Int:=0xcaae759d05e20b891c2b4c3b80a0
def wig:Int:=0x1b447bb54bf6412af9402957a82680
def wih:Int:=0x1a350d3e699b5353287877cb0c1e0
def wii:Int:=0x68717b6c3f7063ab4c0dbf5ed6500
def wij:Int:=0x511f78d8d57321ce209c857857920
def wik:Int:=-0x9ad352e030ad16695645ffa93eff8
def wil:Int:=0xb1fd15f9c50e091bab3e5233480
def wim:Int:=0x4b3077a1c60cbfa4773a43be0860
def win:Int:=0x4e74498636acd2604492271f27d0
def wio:Int:=0x65573ace82f105c48e15a61dc050
def wip:Int:=0x43e8a1f6deba36972d8e672e48b40
def wiq:Int:=0x121055504deca6aad6f363a6ceae0
def wir:Int:=0xf1954f4467b324fa7448344ba340
def wis:Int:=0x1aa232fde8edeea67e7082416a0
def wit:Int:=0x6246dd132c78bd337de09ea233a0
def wiu:Int:=-0x839e6a5e468bf6efa53efb21c680
def wiv:Int:=0x1feee2a7b35bbcf1470de909ee0
def wiw:Int:=0xc0dfaa1a42402acd94f65028b20
def wix:Int:=0x2f10345eca53f48a67bf386ca790
def wiy:Int:=0x6777f26cb09b6a7dec4132f746
def wiz:Int:=0x15dc2d412fc12a7af695ad34e1960
def wiA:Int:=0xbc55371dea316dfbfda70f517020
def wiB:Int:=0x2a09e0dfd1fd51b1640c25b476be0
def wiC:Int:=0xac0523ee779779a94287e73228
def wiD:Int:=0x1ff3071080df3e162d50e974ac2a0
def wiE:Int:=0x25da8b6dd2347e2eb42b0b820dc4
def wiF:Int:=0x868602cc3991056ad9c078a7e260
def wiG:Int:=0x1c81d3b47ba1c0c7dd3c17d1d899
def wiH:Int:=0x1da7ff9cdd23d6ad7b2751ebf4d
def wiI:Int:=0xc4da38d0a3179817afbd92a0042
def wiJ:Int:=0x6b3268292ad9025ba8ab017c8d1
def wiK:Int:=0x11e14c807b954826596ebb36e7240
def wiL:Int:=0xf2b46cbbdfd6abc22b1c0ae5380
def wiM:Int:=0x817a95e49101fb9d3e62da87fd160
def wiN:Int:=0x2cae8c89413b6bedfe572a074de0
def wiO:Int:=0x20594e1b70a25184966a6c8965aa0
def wiP:Int:=0x42ea369e87e7299799d6c85cf0330
def wiQ:Int:=0xd1c8fcf82a5027bfde7f0d1bc3320
def wiR:Int:=0x28e721f23010132cc49d3674a220
def wiS:Int:=-0x202d77f4a14739e98d1c659420698
def wiT:Int:=-0x1b58e9e1fc9ab3581ed69d370a08
def wiU:Int:=0x50d4ad7510f0cb3064e3db14910
def wiV:Int:=0xa86cdd548b1d620b7db90f3fb6c
def wiW:Int:=0x39c9b2d73218eb26d1063b8c99
def wiX:Int:=0x187d1ebc17624c324fb336d89e6c0
def wiY:Int:=0x8fc722176c0569422000199aeb40
def wiZ:Int:=0x844182b1396ab301c07fd0143620
def wj0:Int:=-0xd683f7078e47986c591f8693868
def wj1:Int:=0x13a342ac609484b8c7b7323c39dd0
def wj2:Int:=0xc6624409d6200c82a0bfb81e5130
def wj3:Int:=0x173b67cbdedf7155bbfbe8f628b70
def wj4:Int:=0x2ee20c927b3fd64a53df968d23550
def wj5:Int:=-0x1df06fc6a011cfe6fda1f26bbf2c
def wj6:Int:=0x6345427694e1915619455f171b0
def wj7:Int:=0x75f6a145f5933f75a9c7a7cf6bd
def wj8:Int:=0x87c1d43dad758d10f3ac0c29cb8
def wj9:Int:=0xde0224e79c7e6d00e05f8b39c88
def wja:Int:=0x2d61edb33a6f9db02c7945659ad8
def wjb:Int:=0x59c66c35a733da0e868938378278
def wjc:Int:=0xf2246b6f9ad1d68d218da5fafde0
def wjd:Int:=0x4422faf8e0c4e320dde714b6e594
def wje:Int:=0x335016ab44eff49af49f5e1352ad
def wjf:Int:=0x1625599778bf744f76f886e533aa
def wjg:Int:=0xc0f45516e6b9d10b62cd6913645
def wjh:Int:=0x202f234dab3fe8450760ea9606740
def wji:Int:=0x7378065612f942649eeaf56faf60
def wjj:Int:=0x59e066202efca53bc876359d40
def wjk:Int:=0xeafd0ab87a2fe2ac9a03360a5be0
def wjl:Int:=0x78b27edf344c110f90b5284e72b
def wjm:Int:=-0x1ae79a28d850344891f34b54c6e0
def wjn:Int:=0xcee3ab19f622627861128c6a368
def wjo:Int:=0x1deccebc8d1148af822dbd67d628
def wjp:Int:=0x12c64650472526a3213226a63cdeb
def wjq:Int:=-0xad5438b417d708d91efed7443a40
def wjr:Int:=0xd666eeb6f6435eb07d7dde743e60
def wjs:Int:=0xae257a96fba104f2b4a726f5c20
def wjt:Int:=0x3d94e1c945fbc1a7e9efc0d60921
def wju:Int:=0x9e2fa269bda68de8d9d842cf8e20
def wjv:Int:=0xbbe2e17825fef1204b200f7405a0
def wjw:Int:=0x34b0f25c43d055cb30f7fc89ad80
def wjx:Int:=0x59aeae22a77920e1ffe6443ac8c0
def wjy:Int:=0xec96ea285e7ac5afd25a590eae0
def wjz:Int:=0x33aa0f70c327c5c3aefedc4b8ef0
def wjA:Int:=0x58e932906a47b3e8e4c295e3f40
def wjB:Int:=0x3bb8613f11be1444a21cf1f56b40
def wjC:Int:=0x8c6ca18af720fbda662f0aebd161
def wjD:Int:=0x820ce2367c41290ad692fdc2b4a0
def wjE:Int:=0x3683ae7c2b4895ab4f993eccc940
def wjF:Int:=0xc52be486f084da25a4b4301c1a0
def wjG:Int:=0xaa4e1b032230df54a71b487506e0
def wjH:Int:=-0x608ddd328ac82fc740e71ae44398
def wjI:Int:=0x29a066eb6d57b4702a11ea1ad598
def wjJ:Int:=0xe45871ea4a7bf2b16874fdaa2f60
def wjK:Int:=0x5bc3527bb27a1947e32afa138520
def wjL:Int:=0x2b5966cc0f0841dc670b6dd8c5a0
def wjM:Int:=0xd500522b6c2ad488f5ef01c70c00
def wjN:Int:=0xcdb96b68b8362b0e2582d88c9c23
def wjO:Int:=0xe916634dc37611476030e1558cc0
def wjP:Int:=0x2813d6bfe94449bb5e314a773240
def wjQ:Int:=-0x86102f9fbf723ce747e6c22ea4e0
def wjR:Int:=0x197457cb90860a732db04247d628
def wjS:Int:=0x56dd6d0d265e2f47640690bbf978
def wjT:Int:=0x106959aed8e1e85b806f3bda8da9
def wjU:Int:=0x1359ec73ffe9ea0f58f9ea482dd8
def wjV:Int:=0x6d5725b5cb9fb494d423401e9c64
def wjW:Int:=0x67ac10667888a7506902b86b03c
def wjX:Int:=0xe9b9492ab4a32e822433c1ae07c
def wjY:Int:=0x16ce42f6c94e33d3176346417a14
def wjZ:Int:=0xf6a6149d78d2877ba23d921ea2b
def wk0:Int:=0x616c9d85b9f5a965fae075c55728
def wk1:Int:=0x2661b5a7d5d904066316b8134252
def wk2:Int:=0x49a9d8d1429e13bc0a2f4e7e14ec
def wk3:Int:=0x2cb1d8ad928c0428a9f1af2aaa10
def wk4:Int:=0x44fb1086f6163e699fbcabf1fca
def wk5:Int:=0x9834aefcc3400803f252500cbb39
def wk6:Int:=0x16511f9d493a4c53e54aa5ac9320
def wk7:Int:=0x14698c38beda07c75e725e8ba838
def wk8:Int:=0x3e6720a1910cd7ae48a6458b240
def wk9:Int:=0x1040a4ae2a0184abec0f5a549180
def wka:Int:=0x13369f92e6c9be8adf143baf7bf8
def wkb:Int:=0x175a9daa9e35f9bf0551faff5fc0
def wkc:Int:=0x237f9afd51f1f5cc2b45d84f1a2f
def wkd:Int:=0x10e329587a46f001ea021397ede8
def wke:Int:=0x2e4220c4bfd60c7239f19d4679df0
def wms:Int:=0xea7c95ebc0e07131b0a199ca3240be0
def wmt:Int:=0x496c56cd2186ae6b605c2da04db560a0
def wmu:Int:=0x9ed17bce6a03828cc23c1f0bd9026ac0
def wmv:Int:=0x17e15b797231b228efc3742b95bce1ef
def wmw:Int:=0x19033b980122b6cd1f3a82c20b9c4580
def wmx:Int:=0x5aaa0a263c8e78ce71f6329123086d3c0
def wmy:Int:=0x1f2fe3a85a349316492dec6b4c0a013c0
def wmz:Int:=0x85e9ebdf98c3bcee4d736185436f2340
def wmA:Int:=0xfd96e2fe394348de2c8a0b51ef017d40
def wmB:Int:=0x984ebd0167ba53bfcdd47325ea596280
def wmC:Int:=0x1f705e99b9bd42be9470fbcbbcef58480
def wmD:Int:=0x10f4a66cd5f6f9eb78f27b2c801c50cc0
def wmE:Int:=-0x130bf663697a2390f56944ab6f1dc38da
def wmF:Int:=0x1013fabb64d709313b4eb4a1d3bce8980
def wmG:Int:=-0x805aba26828312b1b89bd21c52aff92e
def wmH:Int:=0xbc210e8be21f90b2f85052451f4a8280
def wmI:Int:=0xe1c144a7dc25e0d6c39395ec8bf30300
def wmJ:Int:=0x4f08a10130a7a72639bcaeebdf58ef40
def wmK:Int:=0x134c059e981d3701ec6ca89856bdb1040
def wmL:Int:=0x15c38dd2123f9f2893d116c249cfb4bb4
def wmM:Int:=0xb2e8e1591a1610a8eaa7c0b3c939a4640
def wmN:Int:=0x14f19a0434f3fb8d17003390c3cb2e4a3
def wmO:Int:=0x1d92368ddd2e434fbc215a8181794b9d
def wmP:Int:=0x11c2eafff991d36fdef4a17bdca58bfaf
def wmQ:Int:=0x17e23258c23501deb8863271c678f59140
def wmR:Int:=-0x5d17c1c5d581c916b7d0bce2cc1e3b4ca
def wmS:Int:=0x32c401fc1c20ede7bc13aa0f99f0db60
def wmT:Int:=0xd5785e877c9d3293b61f2ba7389b6a20
def wmU:Int:=0x515a2e45b03e2255fd05c0cbcf554760
def wmV:Int:=0x6497bc338e8a4228545560b0f2a1e8a0
def wmW:Int:=0x179c29482def4c73083321789705d270
def wmX:Int:=0x4e6bff38111e82d259740be617b2d290
def wmY:Int:=0x42851af40f520feca97883713303460
def wmZ:Int:=0xf113acc82c995923ef337240bb72e5a4
def wn0:Int:=0x7bdc4d3daf991f39dd87d42db2b1c0940
def wn1:Int:=0xe7fe0c7d5e3fceb8613d4ee1165476e7
def wn2:Int:=0x1478eab0fb962e99a9a0efe381053459
def wn3:Int:=0xc4bddc4e7db1c39c1bd0d55c023d7103
def wn4:Int:=0x8f24b1f4d333665b89cb869bca7219b40
def wn5:Int:=0x1088e7c74b5fc637bad30f3b13400c7840
def wn6:Int:=-0x3f264f15e334a222912d76f81c3d40122
def wn7:Int:=0xf847e94a98bca0a2a74270f68c6a260
def wn8:Int:=0x3c834c93c9b06dea336279d0607ee40
def wn9:Int:=0x8390b36e5386f5571089f88a0d7d144
def wna:Int:=0x669d9f9f4c40a9b726fdff70bc435c0
def wnb:Int:=0x17532ba364a0fb4b35525153a77c4300
def wnc:Int:=0xa40a0a301ef2ba3b1c1f1d1d861a0a40
def wnd:Int:=0x26867793f99d06b6986a2451977f0d240
def wne:Int:=0x1a23ffbd5b0a2b9b7326aea207e64630
def wnf:Int:=0xded829913a925b631f3994a2a9d91a0
def wng:Int:=0x75a5544344c446ae70ed09749f8ba66a0
def wnh:Int:=-0x1f73d6a3a35bd404b98cc648ab092811a
def wni:Int:=0x1940315770c30ef57b5972c4dc313d0
def wnj:Int:=0x7d40a71877563199b1b39bd8d670c50
def wnk:Int:=0x1b864a0db53e78b7868ff6430b43f1e80
def wnl:Int:=0x139affce0447a0b4965d02f985ecb4a4
def wnm:Int:=0x5be1b2f4f7e12442c0e4a82b2611d28
def wnn:Int:=0x5063e5a8f8332df62889872922b08af80
def wno:Int:=-0x13b03a6019a903c617ba793a43ab1708e
def wnp:Int:=0x116a16fe063fc0a9cdaddb67fb0229d840
def wnq:Int:=0x6317c429ca8b9416ca5b0996c9fb208c0
def wnr:Int:=0x1fbf2da79af5539e3380c11543ae2c6c0
def wns:Int:=0x2245a7b44e1b5d469e63a486cebd9bdc0
def wnt:Int:=0x660fa577cdeb2dcad877eca6df0397a00
def wnu:Int:=0x15eb720295224f82719cb6cad4e76ca80
def wnv:Int:=0x32ddf34681e4edc26ad771858054f2640
def wnw:Int:=-0x3b5a53a42133f56e0c8f82f10fb1bc98e
def wnx:Int:=0x1d0d9a041ca5d9c53ab56e83cc2ae4f0
def wny:Int:=0x6206ff0615662386efd10edf9d9f87340
def wnz:Int:=0x94f8cbf9e07c6488ed21e86c54d081
def wnA:Int:=0x99f95c2e1b95e1ec49a5ad007a59a80
def wnB:Int:=0xb9c7d61a9ce2c91bbb66e949e9587380
def wnC:Int:=0x1df53c95badbcf7bd63adf23a022cd0c0
def wnD:Int:=0xa7b48914c9d2a5e1ff51b8f1f5690677
def wnE:Int:=-0x2c18b0fa6288eaef67b42344a586b71e
def wnF:Int:=0x339b869363cee4b06e38bf40ccb23e6
def wnG:Int:=0x23ea6a9c74e27122048b4b61b8c6fc80
def wnH:Int:=0xa6630f6de87566458f707d66ca457bc0
def wnI:Int:=0x10816c55ca7c379e2cf711f73c2c482c0
def wnJ:Int:=0xb9ed71418ddd6fb45e289f8cf9203640
def wnK:Int:=0x282ea5a602c0dc8600f60f556e13d20
def wnL:Int:=0xba09d7ef364f2127c155b2ef41bc88a
def wnM:Int:=0x2bc4e12758e45e334a3dad3f756b78fd
def wnN:Int:=0x57ee8504ec9a0ee5d8a490f9e111a9c0
def wnO:Int:=0x6bc41d2673f76585ece01fa62f7be9c0
def wnP:Int:=-0x41f2e3c3b1738b2c627b6cbb68cd3f50
def wnQ:Int:=0x3f81a4561bb510e1bb0a6aa31f638f60
def wnR:Int:=0x77d4f256eb6f3def58eb7c8e808b3430
def wnS:Int:=0x46a3798d134270fb925d4f523d0e886f
def wnT:Int:=0x22321198a39902bb84f63769d91b77a0
def wnU:Int:=0xbc63ccf5f232ef9e82119ce831201ce
def wnV:Int:=0x1e97a422d4c5a3be2f6766f2dcb3f6b00
def wnW:Int:=0x63be097339e084d300357fb3e10dd9c0
def wnX:Int:=0x56b8680f366a03002c5ab81deba514bc0
def wnY:Int:=0x6da8ccf13ef91f36e9d48a5337112e900
def wnZ:Int:=0xc4ae3765fb1ec1e8dc3c0cb51e7fd7880
def wo0:Int:=0x21e94cd9abedf3d6f1e4f6590038a1980
def wo1:Int:=0x1402cf633fda21d3a7a1e4ae9a19fc0b40
def wo2:Int:=0x10ee7ebfca1c70dce844ab3e8a7f06a0
def wo3:Int:=0x39b8a9c99ae45f7705eedfaf69e5e3c0
def wo4:Int:=0x1f63e7e4c07e293bccfce7feeeb0e2dc0
def wo5:Int:=0x41d875d476d3b88ef6c570a72109f22e5
def wo6:Int:=0xe4fa1946ff774b623e428b788be21c0
def wo7:Int:=0x959bd98afac38846257d2eff3ceb24d00
def wo8:Int:=0x318b5218aca3a61725698812477a4d080
def wo9:Int:=0x18c5a90c5651d30b92b4c40923bd26840
def woa:Int:=0xcde545f5148e70e39e8ebfc494f351c0
def wob:Int:=0x4ffb1dd9c97a6f31e56cdefabee4e6340
def woc:Int:=-0xce3c81f54b3727d3ce5c381dd3f4349a
def wod:Int:=-0x7d2f272665713026f5ae4d85144e279e
def woe:Int:=0x31351eeb1650c5b60998a9d26e929cf00
def wof:Int:=0x12d5c3debb72012ce27db40939a0e480
def wog:Int:=0x558b0bd14ab2e2ed5e32dcdd580b06740
def woh:Int:=0x129851548b03476b552229d0be4e4d9540
def woi:Int:=0x7cf49f02a95bf11601883dcca56b29e80
def woj:Int:=0x15ec49a56d267c0f8a985b1dc7e53b7640
def wok:Int:=0x2de376343f28759d471b1a6c4b0df2080
def wol:Int:=0x1170273cda22e3a68fcaf50bc4d6a6dc0
def wom:Int:=-0x1ac94c163dd8265953777e78f8621984
def won:Int:=-0x13395acb4d15548caa705dda2434f050f
def woo:Int:=0x446423314732057709ec6ed3b236ef40
def wop:Int:=0x1e874fdfe1431b197e1f5e47459821b0
def woq:Int:=0x56dc6309746da88b335b1c2ef1896290
def wor:Int:=-0x1e874fdfe1431b197e1f5e47459821b0
def wos:Int:=0x2339d8f86aa2a9c88c6a8c62ef36ed34
def wot:Int:=0x137bd2269270cf3480b2b0dff5009f0
def wou:Int:=0x33ae3a8d1e6f2a365acd96095bb2d1
def wov:Int:=0x2f9c17dec7f69122266047b13c9d7be1
def wow:Int:=0x4c2577cd5bb0cc67785e8331c1622528
def wox:Int:=0x241673b87abff85591f8785be7077335
def woy:Int:=0x1a568c46c89e04e5db157c2865a926c0
def woz:Int:=0x13446709987887b3aafe5f9554af8fbc0
def woA:Int:=0x258037525695027d0e741776288956ec
def woB:Int:=0x1e9ab07dfccc01fbd6d0d73bd2d65b89
def woC:Int:=0x15e2d42500fe5ff37b533269ca28bcd00
def woD:Int:=0x32f40f3b55ba0d953468bb74cf56e8b
def woE:Int:=0x4d7bf4d5dc8af65310284196d056bd16
def woF:Int:=0xa5901501ba1fabd18b8e88d3c1302996
def woG:Int:=-0x4cf430b7902a891051c9b989e6d0f06c
def woH:Int:=0x4da18ffccd859cebb2e9f7d9e01e7fd6
def woI:Int:=0x26d0c7fe66c2ce75d974fbecf00f3feb
def woJ:Int:=0x28326348e96d69e7771782dcefd311b0
def woK:Int:=0x1a3d011b8ae853aca5e0a91b6dd55584
def woL:Int:=0x192e80930556f69df037ff2a1f0428f0
def woM:Int:=0x3ee59f98d83dbee08b2e4812d1d54390
def woN:Int:=0x274c8bd8175a1938f918ad10f8be136
def woO:Int:=0x66457fbd4be66f4e3ae380c0a5ad415e
def woP:Int:=0x1d5c0ab949dc3c7f7e776d1450487980
def woQ:Int:=0x3cc0d33854048f13cb7b95184cd5bae7
def woR:Int:=0x17cc2af6ac861067b682ab2669619fe0
def woS:Int:=0x9d60bc11d4fd08e1e086139d90300c8
def woT:Int:=0x1e9160d40e31f857d7053dc9e83b11d8
def woU:Int:=0x76a580ffebc6add6526b8506d9147e58
def woV:Int:=0x30bcd69a52c79fed112ded508d816bc
def woW:Int:=0xacc78e525470d5875a1277cc080251b4
def woX:Int:=0x1a14b178eac1a1a57474a20107f223e8
def woY:Int:=0x1f3c78dc6a01a08d1b9820e996aa0fcb
def woZ:Int:=0x16d79a120d4ec26ef274d114a1d05e87
def wp0:Int:=0x10a4e56e7c5eadec46360f9e806297c4
def wp1:Int:=0x5de95bedde2702ea27952ec4f8e79d0
def wp2:Int:=0xcb0858d060f75f3c9cca6b97295adce0
abbrev C16:List FQ.C:=[_c [r1o,r24] [1,1],_c [r24,r1o] [1,1],_c [rol,rom] [1,1]]
theorem Qv:ucx.ucv 1 C16=true:=by decide +kernel
abbrev C17:List FQ.C:=[_c [r76,r1o,ra] [1,1,2]]
theorem Q0w:ucx.ucv 2 C17=true:=by decide +kernel
abbrev C18:List FQ.C:=[_c [r5U,r5V] [1,1],_c [r5L,r5M] [1,1],_c [rgg,rjr] [-1,1],_c [r0s,r6z] [1,-1],_c [r0s,ren] [1,1],_c [ran,r0s] [-1,1],_c [ran,r6z] [1,-1],_c [ran,ren] [1,1],_c [r0s,rcx] [1,1],_c [r9V,rcx] [1,1],_c [r0s,rbg] [1,1],_c [r9V,rbg] [1,1],_c [r6z,rbg] [1,1],_c [r0s,r7x] [1,1],_c [r9V,r7x] [1,1],_c [r6z,r7x] [1,1]]
theorem Qj:ucx.ucv 3 C18=true:=by decide +kernel
abbrev C19:List FQ.C:=[_c [r44,rD8,rD9,r9M,r9q,rri] [-4,8,4,4,8,1]]
theorem Q0v:ucx.ucv 5 C19=true:=by decide +kernel
abbrev C20:List FQ.C:=[_c [ro3,r7,ro4,ro5,ro6] [4,4,4,4,1],_c [r44,rw9,r0w,r0d,rDa,r9q,rri] [-6,2,-6,10,10,12,1],_c [rba,r7,r5q,r54,rbb,r3B] [1,1,-3,2,1,1]]
theorem Q0i:ucx.ucv 6 C20=true:=by decide +kernel
abbrev C21:List FQ.C:=[_c [r1o,ra,rlI,r3B,rdK,rlJ,ra4,rlK] [22,2,2,-62,17,1,62,-4],_c [r2,rju,r3B,rdK,rr,rjv,ra4,rjw] [2,2,-62,17,22,1,62,-4]]
theorem Q0o:ucx.ucv 7 C21=true:=by decide +kernel
abbrev C22:List FQ.C:=[_c [r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM] [5,-1,2,6,14,2,1,1,2],_c [r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL] [14,5,6,1,2,2,1,-1,2],_c [r2m,r9g,r2,r3,rjx,r7,r27,rfn,rjy] [2,-6,14,6,10,2,6,12,1],_c [r44,ra4,r7,rwJ,r3,r9q,rkm,rg,rwK] [-6,6,6,10,2,12,2,14,1]]
theorem Q07:ucx.ucv 8 C22=true:=by decide +kernel
abbrev C23:List FQ.C:=[_c [rgh,rhZ,rwY,rwZ,rg1,ri0,r1r,rx0,ra,rx1] [12,2,-6,6,6,6,2,16,14,1],_c [r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr] [6,14,10,6,-6,10,2,12,2,1],_c [rfm,rjz,ra,rjA,rg,rjB,r2O,rdf,rjC,rjD] [6,-6,14,16,6,2,2,12,6,1],_c [r44,r9v,rx2,r3,rx3,r1,r9q,r9M,rx4,rhH] [-4,24,20,56,8,8,8,4,24,-1],_c [r44,r54,rg,rjt,r3,rDb,r9q,r9M,rDc,rDd] [-6,10,14,10,2,2,12,6,6,1],_c [rlC,r7,rjE,r4w,rg,rdf,rlD,rdY,r3,rlE] [10,6,-6,10,2,12,2,6,14,1],_c [r44,r8,r7,rbp,r3,r9q,rra,rkh,rjF,rrb] [-6,14,6,2,2,12,6,6,16,1],_c [r9N,rDe,rDf,rDg,rf8,rDh,rf7,r0w,rDi] [3,6,40,-326,80,160,166,50,-30]]
theorem QO:ucx.ucv 9 C23=true:=by decide +kernel
abbrev C24:List FQ.C:=[_c [r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,rF,r1b,r0] [1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB],_c [r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN] [1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w1,w4,w5,w6,w0E],_c [r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,rF,r0N,r0] [1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB],_c [r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r0N] [1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w0E,w1,w4,w5,w6],_c [r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,r0W,r1b,r0] [1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB],_c [r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r0W,r1b] [1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w0E,w1,w4,w5,w6],_c [r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,r0W,r0N,r0] [1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB],_c [r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r0W,r0N] [1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w0E,w1,w4,w5,w6],_c [r2D,r1e,ru,rk,rc,r1,ri,r6,r0d,rb,rs,rlF,r57,r3E,r0,r9G] [3,w02,whX,whX,w78,wV,0x33bbc6be4898dd4ad20f23f29ce0,0x3d171469782c4457dd29165c9c0,0x58f0a6d3c7708f60bfd1a46496e0,0x87a444c1a6611830ccaf12c7c2a0,wl,wn,wr,ws,0x2401ccdc959e693f5aab25adb520,0x32c7faa1f23fc8feade01ce71298],_c [r2D,rU,rcy,rr,r1,ra,rd,r2,r5,ry,rs,r1V,r23,rj,r3E,r0,rfo] [3,w3Z,w3r,w2I,wV,w04,w04,w56,w0h,wv,wl,wn,wr,whY,ws,w0f,whZ],_c [r2D,rg,rcy,rr,r1,ra,rN,r2,r5,rb,rd,rs,r1V,r23,rj,r3E,rfo] [3,w8C,w3r,w2I,wV,w04,w0R,w56,w0h,w0f,w04,wl,wn,wr,whY,ws,whZ],_c [r2D,r0J,rk,r2,r1,r0n,r5,ri,r4,rs,r1V,r23,r0w,r3E,r0,r6X] [1,w04,w1C,w40,w2,w05,w02,w05,w3,w1,w4,w5,-0x9746df63fd8edddf3b556b81e1e0,w6,wB,w8D],_c [r2D,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r23,ri,r0N,r0,r6X] [1,w8E,w05,w1C,w2,w40,w8F,w02,w3,w1,w4,w5,w8G,w6,w0E,w8D],_c [r2D,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r0W,ri,r3E,r0,r6X] [1,w8E,w05,w1C,w2,w40,w8F,w02,w3,w1,w4,w5,w8G,w6,w0E,w8D],_c [r2D,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r0W,ri,r0N,r0,r6X] [1,w8E,w05,w1C,w2,w40,w8F,w02,w3,w1,w4,w5,w8G,w6,w0E,w8D],_c [r2D,rk,r0n,r1,r2,r0b,r5,ri,rb,rs,r1V,rgs,r0J,rrD,r0,r9r] [1,w1C,w05,w2,w40,w8F,w02,w8G,w3,w1,w4,w5,w8E,w6,w0E,0x10158089be548fac76f089e7624b]]
theorem Qw:ucx.ucv 16 C24=true:=by decide +kernel
abbrev C25:List FQ.C:=[_c [r2D,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,rC,rJ,r21,rB,r0,rt] [1,wi0,w8H,wi1,wi2,w2,w8H,wi3,w02,w05,w3,w1,w4,w5,w1C,w6,wB,wi4],_c [r2D,r2x,rc,r7,r6,r1,ru,r0S,r4,rg,rs,rC,rJ,rK,rB,r0,rt] [1,w1e,0x3314dd3f565ff56eb02f04c2d5f0,0x36efc30d08a0ba50164358083e40,0x3b044d2ac9b73cc218238722d090,w2,0x3a36d249fc455e6242012cc4ccb0,0x6b8336750abeac09c994f07f590,w3,0x305a862cfc1f824c3c7772dc1e20,w1,w4,w5,w1O,w6,wB,w0J],_c [r2D,r1x,r6,re,r1,ru,r3,r8,r4,r9,rs,rC,rJ,rn,rB,r0,rt] [1,w1e,wi5,w1O,w2,wi6,wi7,w57,w05,w3,w1,w4,w5,w0Y,w6,wB,w0J],_c [r2D,rn,re,r7,r1,rc,r6,r1a,r4,r8,rs,rC,rJ,r3,rB,r0,rt] [1,w0Y,w1O,w79,w2,w3,w3s,w1e,w3,w7a,w1,w4,w5,w0E,w6,wB,w0J],_c [r2D,r3u,re,r7,rc,r6,r1,r3,r0S,r4,r9,rs,rC,rJ,rB,r0,rt] [1,w1e,w1O,0x66b493c81c5edce7bdbb34960e20,w7b,wcJ,w2,0x337e9ee2ab9973a1a567ddbcd720,wcK,0x280d263e857759ef80a61e3d8ae0,0xd258c15ad2725a6eeb2d2e8c400,w1,w4,w5,w6,wB,w0J],_c [r2D,r1k,r7,rc,rn,r1,r3,r6,r4,rg,rs,rC,rJ,re,rB,r0,rt] [3,w31,0x156722544c782e3cda776dc400f20,w1q,w5Q,wV,wi8,w8I,wv,w78,wl,wn,wr,w32,ws,w0f,w21],_c [r2D,r1y,r7,rc,rn,r1,r3,r6,r4,rg,rs,rC,rJ,re,rB,r0,rt] [3,w5R,0x1843807d5600b4a963a7dda3d4020,w1q,w0Y,wV,0x8951a7b1c9993459b914f9f79300,w8J,wv,w78,wl,wn,wr,w32,ws,w0f,w21],_c [r2D,r00,r8,r4,r1,rc,r6,rg,r21,r7,rs,rC,rJ,rK,rB,r0,rt] [43,w41,0x9c94609e4837b87a8f0e99e0f9740,w2J,w33,0xa478d663ab911a923bac32f00f900,0x816573dd6b3a333c69145f0a4b8a0,0xb854d02bcc731c1e66dcb0f8722c0,0x20557bc1f730914759d45fed45e0,0xcd1b952d15412cabd62bd5e4b8680,w34,w35,w36,0x5a3d84ef53ffe617d2bcd1f382660,w37,w3t,-0x3bc8d1670a1317e7529636c4085d8],_c [r2D,r1x,ru,rn,r8,r9,r1,re,r6,r4,rs,rC,rJ,r3,rB,r0,rt] [1,w1e,wi6,w0Y,w57,w3,w2,w1O,wi5,w05,w1,w4,w5,wi7,w6,wB,w0J],_c [r2D,rn,r1a,re,r3,r1,r6,r7,r4,r9,rs,rC,rJ,r8,rB,r0,rt] [1,w0Y,w1e,w1O,0x36826e30e0a17e993e226d2ef80,w2,w3s,wi9,w05,w3,w1,w4,w5,w7c,w6,wB,w0J],_c [r2D,r3u,r3,r00,r8,r1,r6,r7,r4,r9,rs,rC,rJ,re,rB,r0,rt] [1,w31,0x8bc8ba0481917d0ab1b6f31c70,w31,wia,w2,w3s,0x28dc0db553a6728e08f5054023a0,w05,w3,w1,w4,w5,wib,w6,wB,w0J],_c [r2D,r1k,r3,r7,r8,r1,r6,rn,r4,r9,rs,rC,rJ,re,rB,r0,rt] [3,w31,wic,wid,w1q,wV,w8I,w5Q,w0Z,wv,wl,wn,wr,w32,ws,w0f,w21],_c [r2D,r1y,r3,rn,r8,r1,r6,r7,r4,r9,rs,rC,rJ,re,rB,r0,rt] [3,w5R,wie,w0Y,w1q,wV,w8J,wif,w0Z,wv,wl,wn,wr,w32,ws,w0f,w21],_c [r2D,r00,r2N,rk,r21,r1,re,r0S,r4,r9,rs,rC,rJ,r6,rB,r0,rt] [79,wcL,0x239d5ad6e1500849838a09d60b4a60,wig,wih,wcM,wii,0xd544f7d684e15da65051984f13a80,wcN,wcO,wcP,wcQ,wcR,wij,wcS,wcT,wik],_c [r2D,r2y,re,rk,r7,r1,r6,r0S,r4,r9,rs,rC,rJ,r8,rB,r0,rt] [1,w1e,wil,w7b,wim,w2,wcJ,wcK,w05,w3,w1,w4,w5,w7b,w6,wB,w0J],_c [r2D,r02,r6,rx,rK,r1,rc,rr,r21,r4,rs,rC,rJ,r8,rB,r0,rt] [43,w41,w8K,0xb1fd70e504394ec7471b74b6f4f60,w8L,w33,w2J,0x9c9808ef06427dbbca6bf348d7a40,w8M,w2J,w34,w35,w36,w8N,w37,w3t,w8O],_c [r2D,rn,r1x,r3,r7,r1,r4,r8,r6,r9,rs,rC,rJ,re,rB,r0,rt] [1,w0Y,w1e,wcU,w8P,w2,w05,w57,w8Q,w3,w1,w4,w5,w1O,w6,wB,w0J],_c [r2D,r02,rK,r21,r6,r7,r1,rc,r4,rg,rs,rC,rJ,r8,rB,r0,rt] [43,w41,w8L,w8M,w8K,wcV,w33,wcW,w2J,wcX,w34,w35,w36,w8N,w37,w3t,w8O],_c [r2D,r6,re,rn,r3,r1,rc,r1a,r4,r7,rs,rC,rJ,r8,rB,r0,rt] [1,w3s,w1O,w0Y,w0E,w2,w3,w1e,w3,w79,w1,w4,w5,w7a,w6,wB,w0J],_c [r2D,r02,r1p,rk,ru,r1,r6,re,r8,r4,r9,rs,rC,rJ,rB,r0,rt] [11,w8R,0x92793b684e8148e83ce32cc3d00,0x87c200c1060afb6231241413a250,0x16a0bf31715acaa66ea5896d856f0,0x534732be680d1599f2c51951517c,0x2975ddab8fe288fa93f2900e3cc30,0x679e2f4119cbfebc6a16b295da10,0x15426e1674ff648ed6242045889c0,0x24fe73f8296e47e3c8ae879491740,0x127f39fc14b723f1e45743ca48ba0,0x3eb73826a9970e84805101340fb7,0x413e658c4ce871e40ef01aa0b43,0x1b11349cb00671b674f6ddc2cd5e,0xebd54b8dc4aa38633fde9cdecff,0x27560eb4431538545e5a0245961c0,-0xe427fc010411948859a6d2ccb118],_c [r2D,r02,r6,r7,r8,r1,rc,r21,r4,rg,rs,rC,rJ,rK,rB,r0,rt] [43,w41,w8K,wcV,w8N,w33,wcW,w8M,w2J,wcX,w34,w35,w36,w8L,w37,w3t,w8O],_c [r2D,r1k,ru,rk,re,r1,r6,rn,r8,r4,r9,rs,rC,rJ,rB,r0,rt] [3,w31,win,w8S,w8T,wV,w8U,w5Q,w1q,w0Z,wv,wl,wn,wr,ws,w0f,w21],_c [r2D,r02,r6,r4,rg,r1,r7,r21,rc,r8,rs,rC,rJ,rK,rB,r0,rt] [43,w41,w8K,w2J,wcX,w33,wcV,w8M,wcW,w8N,w34,w35,w36,w8L,w37,w3t,w8O],_c [r2D,r1y,ru,re,r1,r6,rn,r8,r4,r9,rs,rC,rJ,rk,rB,r0,rt] [3,w5R,wio,w8T,wV,w8U,w0Y,w1q,w0Z,wv,wl,wn,wr,w8S,ws,w0f,w21],_c [r2D,r02,rk,re,r21,r1,r0S,r2N,r6,r4,r9,rs,rC,rJ,rB,r0,rt] [79,wcL,wig,wii,wih,wcM,0x644470818c509fe72558554602b00,0x27255f1189148e377ce1d3ee53d220,wij,wcN,wcO,wcP,wcQ,wcR,wcS,wcT,wik],_c [r2D,r09,r6,rK,rr,r1,r4,rx,r21,rc,rs,rC,rJ,r8,rB,r0,rt] [43,w41,wcY,wcZ,wip,w33,w2J,0x8713ec7d75396e6b3d44e69997060,wd0,w2J,w34,w35,w36,wd1,w37,w3t,wd2],_c [r2D,rn,r1x,r9,r1,r4,r8,r6,r7,r3,rs,rC,rJ,re,rB,r0,rt] [1,w0Y,w1e,w3,w2,w05,w57,w8Q,w8P,wcU,w1,w4,w5,w1O,w6,wB,w0J],_c [r2D,r09,r6,r8,rx,r1,rc,r21,r4,rg,rs,rC,rJ,rK,rB,r0,rt] [43,w41,wcY,wd1,0x651f9b8205dc531fa67db30272ac0,w33,0x6a42bf4934b4a7ce9f050e0afad40,wd0,w2J,wip,w34,w35,w36,wcZ,w37,w3t,wd2],_c [r2D,r1a,r8,rn,r3,r1,rc,re,r4,r7,rs,rC,rJ,r6,rB,r0,rt] [1,w1e,w7a,w0Y,w0E,w2,w3,w1O,w3,w79,w1,w4,w5,w3s,w6,wB,w0J],_c [r2D,r09,r1p,rk,r1,r6,re,r8,r4,r9,rs,rC,rJ,ru,rB,r0,rt] [1,0x57e256d82f1a5ef1be21e7a8b0,0xcd101ff86de832debba471def0,0xf4e744562dd9d82b7e1b246d6e0,w2,0x3abee08611e7c3bce974f19a9f70,0x9936b2d649c51b0a612ab486080,w7c,w05,w3,w1,w4,w5,0x25983bd0e3065fd23b9d21df0430,w6,wB,w0J],_c [r2D,r09,r6,r7,r8,r1,rc,r21,r4,rg,rs,rC,rJ,rK,rB,r0,rt] [43,w41,wcY,0xca3f37040bb8a63f4cfb6604e5580,wd1,w33,0xcf625acb3a90faee4582c10d6d800,wd0,w2J,0x10e27d8faea72dcd67a89cd332e0c0,w34,w35,w36,wcZ,w37,w3t,wd2],_c [r2D,rn,r1k,rk,r1,r6,re,r8,r4,r9,rs,rC,rJ,ru,rB,r0,rt] [3,w5Q,w31,w8S,wV,w8U,w8T,w1q,w0Z,wv,wl,wn,wr,win,ws,w0f,w21]]
theorem Q0:ucx.ucv 17 C25=true:=by decide +kernel
abbrev C26:List FQ.C:=[_c [r2D,rn,r1y,rk,r1,r6,re,r8,r4,r9,rs,rC,rJ,ru,rB,r0,rt] [3,w0Y,w5R,w8S,wV,w8U,w8T,w1q,w0Z,wv,wl,wn,wr,wio,ws,w0f,w21],_c [r2D,r09,rk,re,r21,r1,r6,r2N,r0S,r4,r9,rs,rC,rJ,rB,r0,rt] [79,wcL,0x18c3a951639ecb8c0135c773cf7880,0x37cf3ab29d5f76762fd65181d2400,0x15ea8000db4e89b05aafcffb4f860,wcM,0x7d772c54e93745606f0b4b859f0a0,0x24f4a6fa1dc8074c63d8be46f639e0,0x6cd98afca8ea332cc0e9a4e57be00,wcN,wcO,wcP,wcQ,wcR,wcS,wcT,-0x923e386514138323bab4b009c5cf8],_c [r2D,r0t,rn,rk,rc,r4,r1,r1H,rg,rj,rs,rC,rJ,r2,rB,r0,rt] [3,w02,wiq,wir,w1q,wv,wV,wd3,w78,wis,wl,wn,wr,wit,ws,w0f,wiu],_c [r2D,r7K,rg,r6,r1,rc,rn,re,r4,r8,rs,rC,rJ,r7,rB,r0,rt] [1,w1e,w7c,wd4,w2,wia,w7d,wiv,w3,w0Y,w1,w4,w5,0x169a474b11702908bc6ef81af860,w6,wB,w0J],_c [r2D,r1k,r8,r4,r1,r3,r6,r7,rc,re,rs,rC,rJ,rn,rB,r0,rt] [3,w31,wiw,wv,wV,0x6660bbc7d930fe48964215f66f60,w8I,0x13e5630017f3ade73f4d8123af8e0,wv,w32,wl,wn,wr,w5Q,ws,w0f,w21],_c [r2D,r1y,r4,rc,rn,re,r1,r3,r6,r8,rs,rC,rJ,r7,rB,r0,rt] [3,w5R,wv,wv,w0Y,w32,wV,0x7d43ad10257531acdfc594f507e0,w8J,wiw,wl,wn,wr,0x16c1c129217c3453c87df103829e0,ws,w0f,w21],_c [r2D,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [1,wd5,0x1ee5767dcebbabe6bad5087604a0,0x38f9539f12f46b2b2fa1c131c11c,0x67cab8a624a4c5a320f215d7b220,w2,w3,wd6,w3,0x66da473e130834868802519dd8d0,w1,w4,w5,wd7,w6,wB,w0J],_c [r2D,r00,r1K,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [1,wd5,wd6,0x87919fc202b914028e3314dd84c,wix,w2,w3,w8V,w3,w8W,w1,w4,w5,wd7,w6,wB,w0J],_c [r2D,r00,r1p,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [1,0xbd7a8463ec6727528d8526905a,wiy,0x673c24000b8882bb345eb4f03ee,0x26fad56e4c87d038914a20715618,w2,w3,w8V,w3,w8W,w1,w4,w5,0xa144d1af901e020eae5f68bf058,w6,wB,w0J],_c [r2D,r1w,r8,r3,r6,r1,rc,r00,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [13,0x19ddfc9b2c26da9f7b104cbdd18,0x253a7eaef4aab226397cbad8ddf60,0x59f0e47467b805757b64c4ffb030,0x3809e9bd457b61761c2addcfa3960,0x626b6a83ef55481307a31debbd64,wiz,wd8,wiz,0x281e7b95cb4d67756dcc81696a440,0x4a1e59a20e3e286e0c02a454ccc1,0x4d1b32317229faf640330832495,0x1ffd0fa1e74d6f1d72f534a06712,0xdbf2feb40cddf13024b58ce7b4a0,0x116b64204a29a9fbb1cefd0aa3b9,0x2e7cfa1adaea8863b55319f525c40,-0x10da39e2fbefd80fe3b68106645a8],_c [r2D,r1t,r3,r00,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [7,wiy,0x3745066ca24ae69832fbcd234158,0x32901e29c03c8fecc415e0f1e18,0x13946b0b68cb3672529505b01f200,0x34fec333597cb0a7c909101c79ac,wiA,0x1f434aa3d3e2d6e8271cff968f5c0,wiA,0x17c765f3de1bb7a4088da4c159000,0x27e8f52fe048dab168edbaf295a3,0x2984cc4202655fbfac6a3f7d89f,0x11397e92417876e878fa300799f6,0x6ef8f66f4409d67f9c9335bc29c0,0x96135ea008c969b385bc3547f8b,0x190837e7136a9835b067d2e676cc0,-0x9130b7a38e39bb9c9624579987f8],_c [r2D,r1x,r6,r8,rk,r1,r3,r7,r4,r9,rs,rC,rJ,rn,rB,r0,rt] [1,w1e,w8Q,w57,w1O,w2,0x60f2da2eba50a149ce61015df060,w8P,w05,w3,w1,w4,w5,w0Y,w6,wB,w0J],_c [r2D,rn,r1a,r6,rk,r1,r3,r8,r7,r4,rs,rC,rJ,r9,rB,r0,rt] [1,w0Y,w1e,w3s,w1O,w2,0x1c4a0655d584071cf1d6846226e0,w7c,wi9,w05,w1,w4,w5,w3,w6,wB,w0J],_c [r2D,r3u,r6,r3,r00,r1,r7,re,rc,r4,rs,rC,rJ,r8,rB,r0,rt] [1,w31,w3s,0x1b7362e2dcd1c5c59ca50247e350,w31,w2,0x5eab42070446db1f2cdb9be9b160,wib,w3,w3,w1,w4,w5,0xf762184b22e1a966d318bd57aa0,w6,wB,w0J],_c [r2D,r1k,r6,r3,re,r1,r9,rn,r7,r4,rs,rC,rJ,r8,rB,r0,rt] [3,w31,w8I,wic,w32,wV,wv,w5Q,wid,w0Z,wl,wn,wr,w1q,ws,w0f,w21],_c [r2D,r1y,r3,rn,r6,r1,r9,re,r7,r4,rs,rC,rJ,r8,rB,r0,rt] [3,w5R,wie,w0Y,w8J,wV,wv,w32,wif,w0Z,wl,wn,wr,w1q,ws,w0f,w21],_c [r2D,r00,r2N,rk,r6,r1,r2,r4,rj,rx,rs,rC,rJ,rc,rB,r0,rt] [1,w1e,w7d,0xa50e9e8ce21c7f33264fe209bc0,wd4,w2,0x2aa665aac552593a8c395e0de1a0,w3,0x6d94b0d6b115e9804bda11e56a0,w3,w1,w4,w5,w3,w6,wB,w0J],_c [r2D,r02,ru,r9,r3,r1,r1v,r8,r4,r6,rs,rC,rJ,rK,rB,r0,rt] [1,0x2b0148fb9de5de6a50a1f9cc8a,0x1d8fb003adb4d60b2780d8c01db4,w3,0xec976ae185cb3b0c2f3650dc65a,w2,0xf9f12dd4ff1cb36629245fbb16,0x39cd10a6a70be02f4cc853cacb80,w05,0x50f33c09c79bda58960a8c1f89fc,w1,w4,w5,0x1733d298f34ef48336ce09cd39fc,w6,wB,w0J],_c [r2D,rn,r1x,r7,r3,r1,re,r8,r6,r4,r9,rs,rC,rJ,rB,r0,rt] [1,w0Y,w1e,w8P,wcU,w2,w1O,w57,w8Q,w05,w3,w1,w4,w5,w6,wB,w0J],_c [r2D,rK,r1K,r8,r7B,r6,r1,rc,r4,r7,rs,rC,rJ,r3,rB,r0,rt] [1,wd7,wd6,wix,wd5,w8V,w2,w3,w3,w8W,w1,w4,w5,0x10df5a3d450276b0eca2d417cb40,w6,wB,w0J],_c [r2D,re,r1a,rn,r8,r6,r1,rc,r4,r7,rs,rC,rJ,r3,rB,r0,rt] [1,w1O,w1e,w0Y,w7a,w3s,w2,w3,w3,w79,w1,w4,w5,w0E,w6,wB,w0J],_c [r2D,r02,r1w,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [25,wd8,0x3e7c4b753fc72cd98a4917eec58,0x124691f53a3d595c09306b61d3730,0x4d90cc8388ea999e7cbf207053ce0,0xbd44b9251b0676e984d7398a44d4,wiB,0x6ac5793f5e0a024e6850b65fa1b60,wiB,0x4b294978106bde90fc5e72f538240,0x8e8922866a28c3e7522c77193afd,0x9447fe1051b3316367c4999bc81,0x3d8431c132f75f8766eb3dd2014a,0x23a4c252570bec1ce5c83894d5ac0,0x217fc08cdd63d0bca4b57076ec15,0x59667e8269ea68bfbf29a81283b40,-0x206896b4820850bc185ef81ffc108],_c [r2D,r02,r1t,r4,r7,r1,r3,r6,rc,r8,rs,rC,rJ,rK,rB,r0,rt] [1,0x3e3b38d0ec994ead401aed7878,0x1339efd54eb37042ef78f3abee,w3,w8W,w2,0xdcc9f2a3233878c76cb18f9e4b8,w8V,w3,0x30ebc755c883e5257b566ce733c0,w1,w4,w5,0x16738f3a9e3bf2209973504882b0,w6,wB,w0J],_c [r2D,r09,ru,r9,r3,r1,r1v,r8,r4,r6,rs,rC,rJ,rK,rB,r0,rt] [3,wiC,0x53a4e97d8c9d9211010f8efa60f0,wv,0x231f1d5c3a29b8497187627e6168,wV,wd9,0xbad798c2967b760f1f8b99704da0,w0Z,0xf12ba74382a894599af9509ca090,wl,wn,wr,w32,ws,w0f,w21],_c [r2D,r09,r1K,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [3,wiC,wd9,0xa159375250ff9de10d09965dd760,0x21d18e35855999313e6936b37bd8,wV,wv,0xd65fb6ac885c9d13555921bf44c0,wv,0xa30e28d160be0fd283cb452dd000,wl,wn,wr,w32,ws,w0f,w21],_c [r2D,r1a,rn,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,re,rB,r0,rt] [1,w1e,w0Y,w7a,w0E,w2,w3,w3s,w3,w79,w1,w4,w5,w1O,w6,wB,w0J],_c [r2D,r09,r1w,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [19,wd8,wd9,0xbf2d01e405c6cd9b0735bd8e73b0,0x3fddfb3b400fd929152920da7a960,0x8fd811d4852ddf7e463d2bbb011c,wiD,0x5167b17e51c2b1e2423dca17a2a60,wiD,0x39a3e286eddca30335157a2f51340,0x6c53be143c33762aaf178db703df,0x70b19820e1ee962cd3fbd0e708b,0x2ec0a0b18d2267526cf03939342e,0x1d8c39584ce0cc0cff922f1a11c20,0x1975925693c6bd5c2b4236c0c7e7,0x43f1bc4ea26a7891ba3e6103d4bc0,-0x18a1684bbefc1465fe0abc9330358],_c [r2D,r09,r1t,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt] [5,0x19480f14e01e47f6620af078f0c,0x585a48106bee0779055964ac97,0x3aaa46e44bba322e8ed30474f7ac,0x10cea06de86ff5c7715baa54711a0,wiE,wiF,0x1654a3074e34505cae3948d941d40,wiF,0x10fc24407a13cc5098652c8a1b000,wiG,wiH,wiI,0x7c695d3de561ac00d5c5d3cc14e0,wiJ,wiK,-0x67b51574d34dcf26b46319fff368],_c [r2D,r14,ru,rx,r12,rk,r1,rb,rc,r5,r6,rg,rs,rC,rJ,rB,rt] [1,w58,wda,wdb,w8X,w8Y,w2,wB,wdc,w42,wdd,wde,w1,w4,w5,w6,wdf],_c [r2D,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,rC,rJ,r21,r0N,r0,rt] [1,wi0,w8H,wi1,wi2,w2,w8H,wi3,w02,w05,w3,w1,w4,w5,w1C,w6,wB,wi4],_c [r2D,r6,r7,re,r1,ru,r8,r4,r9,r2x,rs,rC,rJ,rn,r0N,r0,rt] [1,0x6e192a6a20173230c8528be5a680,0x4fd1a27fd01aa9837437b59775a0,w1O,w2,0x14925bd9473d3e74cb04c611e1e0,w57,w05,w3,w1e,w1,w4,w5,w0Y,w6,wB,w0J],_c [r2D,r21,r7,r1,rc,r6,rk,r4,rg,r00,rs,rC,rJ,rn,r0N,r0,rt] [53,wiL,0xd1767dbda69b6fc22a23f52833760,wdg,0xb058f4752153ad0942959afbdb1c0,0x8cf9a4da223e1c40c4083d594dbe0,0x2e6e0ec38adb364bcec87b08a9760,wdh,0xae738b9ba993ffb1be3f62e610ac0,wdi,wdj,wdk,wdl,0x70c4ea727f1308ae8b1a42f620840,wdm,wdn,-0x469a2d76dd566cfac23e461c287e8]]
theorem Q1:ucx.ucv 17 C26=true:=by decide +kernel
abbrev C27:List FQ.C:=[_c [r2D,re,rk,r7,r1,r6,r0S,r4,r9,r2y,rs,rC,rJ,r8,r0N,r0,rt] [1,wil,w7b,wim,w2,wcJ,wcK,w05,w3,w1e,w1,w4,w5,w7b,w6,wB,w0J],_c [r2D,rn,rk,r21,r1,rc,r4,r6,r7,rg,r02,rs,rC,rJ,r0N,r0,rt] [53,0x12ab8d2ddeabd2a3d6066aacab7940,0xea873dcdbdabbcac0af936c51ed20,0x4862a2007ca7eb36da7a7e2ad0c0,wdg,0x5d6249cf0cdc72bdb818eea0f24c0,wdh,0x2043aac2b7fa282466d7a21ff95e0,0xe36634cdbf5995296fa21bc2e720,0x886364f80a58b1aa9460a303f0c0,wdi,wdj,wdk,wdl,wdm,wdn,-0x4dc118dd752bbd0a19375dcbb8268],_c [r2D,rk,rn,r7,r1,rc,r21,r6,r4,r09,rs,rC,rJ,rg,r0N,r0,rt] [53,0xb6518760cfb0276f43453d1052ee0,0x106f639dcf39299f0ad89345ce94c0,0x46b6a6f7583df8322c76c340b6ee0,wdg,0x61acd70c9b293c6085e19670aee40,0x260e38140a419e206c353facec00,0x52541a90decf588fc7a747ece6f60,wdh,wdi,wdj,wdk,wdl,0x111b50ca9d3f1e6044d759cfb83c0,wdm,wdn,-0x49768b9fe6def3674b6eb5fbfb8e8],_c [r2D,rn,rk,rc,r4,r1,r1H,rg,rj,r0t,rs,rC,rJ,r2,r0N,r0,rt] [3,wiq,wir,w1q,wv,wV,wd3,w78,wis,w02,wl,wn,wr,wit,ws,w0f,wiu],_c [r2D,rj,rk,r6,r1,r7,r4,rc,rg,r00,rs,rC,rJ,rn,r0N,r0,rt] [1,wiL,wiv,wd4,w2,0x2d7d38935db45c6d05f2771990e0,w3,w05,w05,w1e,w1,w4,w5,w7d,w6,wB,w0J],_c [r2D,r0t,rk,r7,r1,r6,rc,r4,rx,r02,rs,rC,rJ,rn,r0N,r0,rt] [77,0x1cf440ccfea991492430ff445380,0x921be502f4b39c1b990d669cc6620,0xc6c999a67f7b90aa15fac53bfed60,0x246f26334d85b9735a363b1393a64,0xef725e9e9a8ac43abdaaa0a05bae0,wiM,wiM,0x13566cb8a1f9c44a9c9a075ebf2e0,wiN,0x1b702890ea321659f8237086c6e01,0x1c8b4c6d61a5b1d3c6890ba64ed5,0xbd787048d02d1bfd32c010539d92,0xc443c1ee176a237165c5e2d477180,0x672d510e060a78ab6bf164a17af9,0x1135a66edd5948a4e94760fe71ac40,-0x5ac52a006232b394cbe9ac7433628],_c [r2D,r0t,rk,r7,r1,rc,r6,r4,rg,r09,rs,rC,rJ,rn,r0N,r0,rt] [59,0xf38e33b374d72735e7bb311f800,0x784b92064742d8a5bb9d08c1cd320,0xab6f2df6e31187a77316d81d08320,0x1beac6d4316d1d0f3e79587cb6f3c,0x72073732a2140415654d6746685c0,0xae0ae6afada2c63ac88947d16f2a0,0x633608769da7c0cb9a3125c89d5a0,0x1da25d7808d88693963882fb96040,wiN,0x150625bb819417c6998f84c45c8a7,0x15df19507cb0d4b98ad366046af3,0x912dbd19deae335e44cf0289363e,0xb53651d0f98b5ce510295fff1c340,0x4f0ec66b29333e89ff97b77f0e6f,0xd2fc20527f14b9c485b43abb0ddc0,-0x47ba2c03a75ac8354ab5a19d8c698],_c [r2D,ru,rx,r12,rk,r1,rb,rc,r5,r6,rg,r14,rs,rC,rJ,r0N,rt] [1,wda,wdb,w8X,w8Y,w2,wB,wdc,w42,wdd,wde,w58,w1,w4,w5,w6,wdf],_c [r2D,r8,r9,r6,r20,r1,r01,rx,r4,r7,r5,rs,rC,r0W,rB,r0,rt] [43,wiO,wiP,wiQ,w2u,w33,w2u,0x61e2fa0220e1150da8fe6d768be20,0x8b38a4ec4d3eb61aa214a2d0c6ad0,0x28891fbaba95cd2b3ded82e177720,wiR,w34,w35,w36,w37,w3t,wiS],_c [r2D,ru,rx,r12,rk,r1,rb,rc,r5,r6,rg,r14,rs,rC,r0W,rB,rt] [1,wda,wdb,w8X,w8Y,w2,wB,wdc,w42,wdd,wde,w58,w1,w4,w5,w6,wdf],_c [r2D,r8,rc,r6,r20,r1,r01,rx,rb,r7,r5,rs,rC,r0W,r0N,r0,rt] [43,wiO,wiP,wiQ,w2u,w33,w2u,0x1ef8c36398f9eb760f27a5199baf0,w2J,0xae5d8cf7ca64205a719b139b57d80,wiR,w34,w35,w36,w37,0x517656cffb12acc6c5ada2caba220,wiS],_c [r2D,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rs,r8i,r57,r3E,r0,r4m] [1,0x3bd04f265858087b40eb3fada03c0,wdo,w3,0x14b0eb802f5a9e14e6a4dc64b83a0,w2,w3,0x3f27a465115f1f39ff6d21b4df440,w02,w05,w3,w1,w4,w5,w6,w0E,-0x3f1b8cc4e7f44519f00575f70bc8],_c [r2D,r14,ru,rk,r12,r8,r1,r6,r7,rb,rc,rs,r8i,r57,r3E,r20,r4m] [1,w58,0x8579d307d901af2492d576698180,0x4587ca0ba61005cde858940bead0,0x90648b762a36b67a95bdef4c600,0x1146857644cd1d4e49bdf43d5f50,w2,0x12c7b68c83e85960c18e1421f960,0x1afd17f0fb02ac949784490ac30,wB,0x127c1d6ca68c74738770e482a270,w1,w4,w5,w6,w42,wiT],_c [r2D,r0t,r8,rk,r12,ru,r1,r6,r7,r4,r9,rs,r8i,r57,r3E,r0,r4m] [3,w02,w1q,0xb1a2dc1dada0b4dd64acd4275460,w7d,0x604f8ba5a6ae2f08fa454ca5c0e0,wV,0x9e615f72c5b5ee8e06abaf494540,0x4346b98677302df1df69706c7c20,w0Z,wv,wl,wn,wr,ws,w0f,-0x32c7faa1f23fc8feade01ce71298],_c [r2D,r14,ru,rk,r12,r8,r1,r6,re,rb,rs,r8i,r57,rc,r3E,r0t,r4m] [3,wiU,0x19a36c31c6d09587b18e66bb51988,0xd92b103172750551dbbcd4571258,w7d,0x255070d6396f422bf8d69978f870,wV,0x2e8dd9a0a9b4c114e44433ed5718,0x5ef6d7e14b321d6c1b02b0bd398,w0f,wl,wn,wr,0x37745845f3a55d5a9652ad87e750,ws,w42,-0x5475ed92b94ec852d7e9b82fa458],_c [r2D,rb,r9c,rcy,r1,r8k,r14,r5,rr,rk,rs,r1V,r23,r0d,r3E,rj,r6X] [1,wB,w8X,0x14214160e991693cf9dcfb60fc00,w2,0xa30c8b3cd7b4d47534e9a6d57420,w58,w42,0x62d819a47acb427ff70cda89aea0,w8Y,w1,w4,w5,wdp,w6,0x2bbda1c4a754e1ca9c82a3376490,0xd831db41f93b410b778767df025],_c [r3s,r2,r1c,rf,r3,rd,r1,ra,r5,r0b,rb,rS,r9W,r8j,r0d,r2K,r0,r0H] [1,0x5d70b8fab3dea947b9f940f5ed04,0x40560226f9523eb1dbc2279d892c,0x64446929c8821e2a516ffcf48890,0xf8d7d926aa620df89436eb0c410,wiV,w2,wiV,w02,0x1e6e48eaa87254168f3a221fcc9c,w3,w1,w4,w5,0x1760eb67082e147a94ac7489c124,w6,w0E,0x5267f7ea3548d5e38ca90b166bc3],_c [r3s,rd,r6Y,rf,r7,r1,ra,r1c,r5,ri,rb,rS,r9W,r2j,r3,r2K,r0,r0H] [3,w04,wiW,w7e,w7f,wV,w04,w3r,w0h,w0Z,wv,wl,wn,wr,w7g,ws,w0R,w7h],_c [r3s,rd,rt,r7,r1,ra,rf,r1c,r5,ri,rb,rS,r6t,r2j,r3,r2K,r0,r0H] [3,w04,w43,w7f,wV,w04,w7e,w3r,w0h,w0Z,wv,wl,wn,wr,w7g,ws,w0R,w7h],_c [r3s,r5,rd,r1c,rf,r7,r1,ra,r0H,ri,rb,rh,rdg,r2j,r3,r2K,r0,raS] [3,w0h,w04,w3r,w7e,w7f,wV,w04,w7h,w0Z,wv,wl,wn,wr,w7g,ws,w0R,wiW],_c [r3s,rd,r3,r2,r0Q,rq,ra,rf,r5,ry,ra0,r08,rbV,rbh,r1n,r8,r0,r7y] [3,w04,w7i,0xbe2d70c553e82ddf1895ed3e86e0,w38,w59,w04,w2I,w0h,wv,ws,wV,wr,wl,w0Z,w04,w0f,wn],_c [r3s,rq,r5F,r3,rN,r2,r0Q,rg,rf,r5,rb,ra0,r08,rbV,rbh,r0Z,r7y] [3,w59,wdq,0x13134bf0c7de6a2f58bb3dd979480,w0R,0xd6c7eb0fc99e7795d148a8351a40,w38,w8C,0x2a40f5281b921a28046665585160,w0h,w0f,ws,wV,wr,wl,0xc06ef62a532524efc71a2e7a88b0,wn],_c [r3s,rdN,rU,r3,r2,r08,r0Q,ra,r69,r5,ry,rS,r57,r3E,rd,r1g,r0,rf] [3,w3r,w3Z,wiX,wdr,wV,w38,w04,w43,w0h,wv,wl,wn,wr,w04,ws,w0f,w2I],_c [r3s,r2,rjH,ry,r08,ri,r0Q,ra,r69,rd,r5,r7,rS,r57,r3E,rDj,r1g,r0] [3,w56,w8Z,wv,wV,w3Z,w38,w04,w43,w04,w0h,wiY,wl,wn,wr,w1P,ws,w0f],_c [r3s,r2,rir,r3,ry,rd,r08,r0Q,ra,r69,ri,r7,rS,r57,r3E,r5,r1g,r0] [3,w56,w3r,w8Z,wv,w04,wV,w38,w04,w43,w3Z,wiY,wl,wn,wr,w0h,ws,w0f],_c [r3s,rN,r3,rg,r2,r0Q,rb,ra,r69,r5,rdN,rS,r57,r3E,rd,r1g,r08,rf] [3,w0R,wiX,w8C,wdr,w38,w0f,w04,w43,w0h,w3r,wl,wn,wr,w04,ws,wV,w2I],_c [r3s,r5,r7,rd,rU,rxj,ron,r0Q,ra,rf,r08,ry,rh,rJ,rB,r2K,r0,r86] [1,w02,w90,w44,w5S,w91,wiZ,w3u,w44,w1C,w2,w3,w1,w4,w5,w6,wB,wj0],_c [r3s,rx6,rf,r0d,r5,r2,r0Q,ra,r3,rd,r08,ry,rh,rJ,rB,r2K,r0,r86] [3,w3r,w2I,w3Z,w0h,wdr,w38,w04,w7i,w04,wV,wv,wl,wn,wr,ws,w0f,w43],_c [r3s,rN,rb,rd,rg,rxj,ron,r0Q,ra,rf,r08,r5,rh,rJ,rB,r2K,r7,r86] [1,w0E,wB,w44,w92,w91,wiZ,w3u,w44,w1C,w2,w02,w1,w4,w5,w6,w90,wj0],_c [r3s,r2,r5,rd,r08,r0Q,ra,rr,ros,rcz,rU,ry,rS,r0W,r0N,r6f,r0,r5k] [3,w56,w0h,w04,wV,w38,w04,w2I,w1P,w8Z,w3Z,wv,wl,wn,wr,ws,w0f,w43],_c [r3s,r08,rU,r5,rf,r0Q,rd,r8O,ra,rdb,ry,rS,r0W,r0N,r7,r6f,r0,r5k] [1,w2,w5S,w02,wj1,w3u,w5T,wj2,w5T,wj3,w3,w1,w4,w5,wj4,w6,wB,wj5],_c [r3s,rf,r3,rdc,r5,r2,r0Q,r8O,r08,ry,rS,r0W,r0N,rU,r6f,r0,r5k] [1,wds,w93,w04,w02,wdt,w3u,w05,w2,w3,w1,w4,w5,w5S,w6,wB,wj6]]
theorem Q5:ucx.ucv 17 C27=true:=by decide +kernel
abbrev C28:List FQ.C:=[_c [r3s,r08,rdb,r0d,r8O,r0Q,rd,r8p,r7,r5,ra,ry,rS,r0W,r0N,r6f,r0,r5k] [3,wV,w56,w3Z,0x118f2a1577917d9fb66cc049755c0,w38,w40,0x27468558c12909718f6e647873ba0,0x32f5300cdafe1d1859c6401d4f40,w0h,w40,wv,wl,wn,wr,ws,w0f,-0xb4444a25de35cd1da090e525610],_c [r3s,rN,r5,rd,rb,r0Q,ra,rr,ros,rcz,rg,r2,rS,r0W,r0N,r6f,r08,r5k] [3,w0R,w0h,w04,w0f,w38,w04,w2I,w1P,w8Z,w8C,w56,wl,wn,wr,ws,wV,w43],_c [r3s,rb,rg,r5,rN,r0Q,rd,r8O,ra,rdb,rf,rS,r0W,r0N,r7,r6f,r08,r5k] [1,wB,w92,w02,w0E,w3u,w5T,wj2,w5T,wj3,wj1,w1,w4,w5,wj4,w6,w2,wj5],_c [r3s,rN,r3,r5,r2,r0Q,r8O,rg,rb,rf,rS,r0W,r0N,rdc,r6f,r08,r5k] [1,w0E,w93,w02,wdt,w3u,w05,w92,wB,wds,w1,w4,w5,w04,w6,w2,wj6]]
theorem Q08:ucx.ucv 17 C28=true:=by decide +kernel
abbrev C29:List FQ.C:=[_c [r3s,r2i,r1O,r2,rd,rX,r1,ra,r3,r7,r5,rp,rb,rS,r9W,r8j,r2K,r0,r0H] [3,0xebc75b54b211fcb92d7ed2a7da9,0x86102f9fbf723ce747e6c22ea4e0,w5a,w22,w2K,wV,w22,w1P,w5b,w0h,w05,wv,wl,wn,wr,ws,w0R,w94],_c [r3s,rd,r2i,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rS,r9W,r2j,r2K,r0,r0H] [1,w45,wj7,w95,w1C,w96,w2,w45,w5c,w5c,w02,w3,w2K,w1,w4,w5,w6,w0E,wdu],_c [r3s,rd,rt,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rS,r6t,r2j,r2K,r0,r0H] [1,w45,wj8,w95,w1C,w96,w2,w45,w5c,w5c,w02,w3,w2K,w1,w4,w5,w6,w0E,wdu],_c [r3s,r5,rd,r1O,r7,r3,r2,r1,ra,rp,r0H,rg,rb,rh,rdg,r2j,r2K,r0,r4m] [1,w02,w45,w5c,w95,w1C,w96,w2,w45,w5c,wdu,w2K,w3,w1,w4,w5,w6,w0E,wj7],_c [r3s,r1q,r0q,rf,r7m,r33,ri,r08,r2,rp,rb,rS,rdg,r2j,r0d,r2K,r0,r9G] [1,wdv,w02,wdw,wdx,w3u,wdy,w2,wdz,w02,w3,w1,w4,w5,wdA,w6,w0E,0xefcd57df5460ba9c2a43ef94283],_c [r3s,r1q,r0q,rf,ri,r7m,r33,rb,r08,rp,r2,rS,rQ,r2j,r0d,r2K,r0,rgu] [1,wdv,w02,wdw,wdy,wdx,w3u,w3,w2,w02,wdz,w1,w4,w5,wdA,w6,w0E,wj9],_c [r3s,r1q,r0q,rf,ri,r7m,r33,rp,r08,r2,rb,rS,r6t,r2j,r0d,r2K,r0,r52] [1,wdv,w02,wdw,wdy,wdx,w3u,w02,w2,wdz,w3,w1,w4,w5,wdA,w6,w0E,wj9],_c [r3s,rd,rq,r7,rT,r1,ra,rf,r5,ri,rb,rhJ,rgv,r3E,r3,r2K,r61,r0,r0H] [3,w04,w59,w7f,wdB,wV,w04,w7e,w0h,w0Z,wv,0x5e9d7576b339e137bfb5d7cb1881,wn,wr,w7g,ws,wl,w0R,w7h],_c [r3s,rd,rq,r7,rT,r1,ra,rf,r5,ri,rb,reo,rhK,r0H,r0N,r3,r1g,r0,rao] [3,w04,w59,w7f,wdB,wV,w04,w7e,w0h,w0Z,wv,wn,wdB,w7h,wr,w7g,ws,w0R,wl],_c [r3s,rq,rf,rd,rdh,r1,rlY,r61,r5,r0d,rb,r0H,rT,r0N,ra,r7,r1g,r0,r7y] [1,-0x14909d159537395aa627ed9fd418,w1C,wja,0x2be50044c334762be2571c7735c7,w2,0x4a2316af2cc70297ce9efb3511a8,w1,w02,w05,w3,0x981e37a618c4650275e473f9aa9b,0x3198910275880320a82fee07944c,w5,wja,0x9af9fd0a319d3f1d5bba407741c0,w6,w0E,w4],_c [r3s,ror,rq,r2,rdh,r1,rf,r5,ri,rb,r0H,rT,r0N,r61,r3,r1g,r0,r7y] [1,w04,0x18d1509da5386455865157c5c6c0,0x9a463c3df13f45d2e429540c0740,0x1534096b25fca753cc1a79c4685b,w2,0x58906c2d3aa90e1c0cf7aa1ae880,w02,w05,w3,0x3d5a5c3fa3e529a21cf1e92e74eb,w3,w5,w1,w93,w6,w0E,w4],_c [r3s,r5W,rm,rb,r7,rX,rd,r1,ra,rp,r0H,rf,r5,rh,rlH,r2j,r1g,r0,r4m] [3,0x1419a661271650e08bc3ccdae5d90,-0xc6624409d6200c82a0bfb81e5130,wv,0x39381b383f1b83eee7894c84bf560,w5T,w97,wV,w97,w05,0x101f862e8742d2284c0eda3ceaea1,w1P,w0h,wl,wn,wr,ws,w0R,wjb],_c [r3s,r0H,r5,ry,rp,rep,r1,ra,r69,req,rd,rm,r7,rS,r57,r3E,r1g,r0,r1E] [9,0x1a80bac1f85aea82ebc58eb45d1e3,0x14990c5aab0a2e40a88ff24b8940,wjc,w3Z,0x455b172475695c5e62bb99b8fb320,wjd,0x1a7779a6b826f6d23765dd759b2e0,0x4f5e473595ac4c89ea4941cc2920,0x473bdf0843f9b89c9f7ee691e35b0,0xe4bdf29e9c0cc840e71e96bcaac0,-0x1a4380dd096f3c5d81f072847d690,0x159e9af881b25b218da901d3de580,wje,w46,wjf,wjg,wjh,0x615cd3e673315271479fa04e8410],_c [r3s,r0H,r5,rg,rp,rN,r1,ra,r69,rb,re,rm,rep,rS,r57,r3E,r1g,req,r1E] [5,0x7846cfc7b2ff2211ae015c83ef37,w0Y,0x4b9f168465872656b91f0c8dd0c0,0xdd9db374860bd1250c32d702740,0x978ec53b7fc37cfabd2b3ac68fe0,wiE,0x143e7574bd507ed6de2c3565ae1a0,0x227c1b92e09eacaf7c1679134240,wiK,0x323598aba5feb973de0d69b064c0,-0xafcd86dd32e4b3c94224d89d9810,0x33471d0d6e229cbe2577bb0a9f560,wiG,wiH,wiI,wiJ,0x2e50d2d52ea4d31e836e2c567eff0,0xa1f3aba5ea83f6b6f161ab2d70d0],_c [r3s,rlX,rm,ra,r7,rX,r1,rd,r5,r0H,rf,rp,ry,rh,rJ,rB,r2K,r0,r86] [3,0x28334cc24e2ca1c1178799b5cbb20,-0x207fcaa1c47851a8b5cfc85ccaec0,w97,0x3c950e7d5a258a77f9c7b5ef58320,0x19c5e4178e6444969152f58799340,wV,w97,w0h,0x3852d2f0d56f73e9639673f2b69c1,w1P,w5S,wv,wl,wn,wr,ws,w0f,wjb],_c [r3s,rf,r3,rxk,ry,r2,rp,r1,r0H,r5,rm,rU,rh,rJ,rB,r2K,r0,r86] [1,wji,wjj,wdo,w3,wjk,w3,w2,wjl,w02,wjm,w3,w1,w4,w5,w6,wB,wjn],_c [r3s,rd,r86,r0d,r3w,r1,rf,r7,r0H,ra,rm,ry,rh,rJ,rB,r5,r2K,r0,rx7] [1,w44,wjo,w5S,w91,w2,w1C,w90,wjp,w44,wjq,w3,w1,w4,w5,w02,w6,wB,wjr],_c [r3s,rb,rm,ra,r7,rX,rN,r1,rd,r5,r0H,rf,rg,rh,rJ,rB,r2K,rlX,r86] [1,wB,wjq,w44,w90,w91,w0E,w2,w44,w02,wjp,w1C,w92,w1,w4,w5,w6,wjr,wjo],_c [r3s,rf,r3,rxk,rg,rb,rp,r1,r0H,rN,rm,r5,rh,rJ,rB,r2K,r2,r86] [1,wji,wjj,wdo,0x57871c40a504ccacdd9e2fa433a0,wB,w3,w2,wjl,w0E,wjm,w02,w1,w4,w5,w6,wjk,wjn],_c [r3s,r1C,rm,ry,rb,r08,r0Q,rDk,rdc,ri,rDl,r2,rS,r0W,r0N,rr,r6f,r5k] [1,w02,w0Y,wjs,wB,w2,wjt,wju,wjv,wjw,0x7f435f60594a58bbff752b2498e0,w40,w1,w4,w5,wjx,w6,wjy],_c [r3s,r1C,rm,rb,ry,rx5,rf,r0Q,r2,ri,rdc,rS,r0W,r0N,r08,r6f,r3,r5k] [1,w02,w0Y,wB,wjs,w7c,wjx,wjt,0xd133b2850eafc129fafe84d57540,wjw,wjv,w1,w4,w5,w2,w6,0x4480f447162d6d06d9f1fe94c560,wjy],_c [r3s,r1C,r2,r0q,rX,rE,r0Q,rf,rb,r3,r08,rp,rh,rQ,r1i,r1g,rm,r6n] [1,w58,wjz,w42,wjA,wjB,wjC,wjD,wB,wjE,w2,wjF,w1,w4,w5,w6,wjG,wiT],_c [r3s,r13,rp,rE,r1Q,rDm,rm,r1,re,rj,r4,rg,rh,rQ,r1i,r1g,r0,r6n] [2,w02,0x11aa570a5e2ec5051d4568d27c59f,0x3056c3601a2fac955e8b2011ffcb,0xa527af99bf1cc8d8016ca9f286bf,0x1524aab9f3e036d71f27a410719ff,0x32697a5c7703b1aa923afbff5901,0xf2437c58748327914de049a6be8,0x219d057f3a69d088d65f46126e1,0xdf77ca607ca00ba0dff4f39d07b3,w05,0x2e451e94e47841fd335367a24355d,0xb67217b64a719e98bb1a320bd0a,0xbdccca5254189123142ed91952,w98,0x2ae0f676ddf06757dd1133cb6ba,wi8,-0x297ba22ebaebec75e1c13d999490],_c [r3s,r13,rm,rr,rDn,rfp,r0Q,r08,rf,r4,r9,rh,rQ,r1i,r1Q,r1g,r0,r6n] [31,w5T,0x11df86566e90b07ee4429b29a52480,0x7fe8f6312d691e211d73a2d5d24e0,0xda3366a9c4f8a8927c34393aae20,0x77261d4be8f27f22afa157c7e67a0,0x286e98cc7b5e9b37f8f2524c60ec7f,0xeab16075b0df0e54c3714759888c,0x93f050c4ba7537ce713afaa6d2ce0,0x6841755e4636ca99358ec3e882a40,0x3420baaf231b654c9ac761f441520,0xb0be86f8981e11a3f541607b721b,0xb7de63ffc177cc99fb8d6250877,0x4c47c2d0d8cc57bc60e6426ace66,0xc39c7b93d19b41775621fdb158220,0x2989eec32700e41d1e28aa2d1043,0x6edb40b6316a58edc414ef2132ac0,-0x6c5fd53252a241bff983858f1e558],_c [r3s,r3,rm,r2,rfp,r0Q,r08,rDo,rf,r4,r9,rh,rQ,r1i,r1Q,r1g,r0,r6n] [1,w93,wdq,wdt,0x54d08d86f1e453cd7f4d01276d30,0x64b4a2eb7c3f64bc573916d32f81,w2,w02,wds,w05,w3,w1,w4,w5,wdq,w6,wB,-0x94c58733753dc88cc1edf4d7e08],_c [r3s,r29,rm,r08,rX,r0Q,r2,r40,rE,r4,r9,rh,rQ,r1i,rr,r1g,r0,r6n] [9,0xa4c862d558517205447f925c4a0,0x49807b85ea1f7f5d22e11e1b3cb60,wjd,0x2429efe4ec6c08068bee2f07a160,0x3b2bd07e4d9456534f987ae5e6869,0x1c4709da7e30eb72ad596d47a1800,0x16445b44ae96213ffd78e26c555e0,0x1b664f7584c87a1b4019a99670900,0x1e448d6df35a3ad1a431b4bf5fbc0,wjc,wje,w46,wjf,0x7339cd44bdd5d0e9d24fde4a0daa0,wjg,wjh,-0xbaac59d24925a81277e595331c88],_c [r3s,r0K,r7,r0L,rm,rf,r0Q,rE,r08,r3,r4,r9,rh,rQ,r1i,r1g,r0,r6n] [3,w0h,w5U,w1q,w5V,w5W,w5X,w5Y,wV,w5Z,w0Z,wv,wl,wn,wr,ws,w0f,wjH],_c [r3s,r0K,r7,r08,r3,rm,r0Q,rf,r0L,rE,r4,r9,rh,rQ,r1i,r1g,r0,r6n] [3,w0h,w5U,wV,w5Z,w5V,w5X,w5W,w1q,w5Y,w0Z,wv,wl,wn,wr,ws,w0f,wjH],_c [r3s,r1C,r2,r3,r0q,rf,r0Q,rE,r08,rX,rb,rp,rS,r5T,r2j,r2K,rm,r52] [1,w58,wjz,wjE,w42,wjD,wjC,wjB,w2,wjA,wB,wjF,w1,w4,w5,w6,wjG,0x1b58e9e1fc9ab3581ed69d370a08],_c [r3s,r13,r2,rm,r3,r1Q,r0Q,r08,r7,r4,r9,rS,r5T,r2j,rH,r2K,r0,r52] [3,w8R,0x38301442cab60f2a7b80deefb6a0,0x63bf433a02f83b78b8f43a4c9320,0x11a0adae708e6cebb456b47213780,0x416ad94d9091ee624aaefbceae60,wdC,wV,0xcd9fa82a34bdd39bd4c648f0d5c0,w0Z,wv,wl,wn,wr,wju,ws,w0f,wdD],_c [r3s,r29,r2,r08,r5u,rH,r0Q,rf,rE,r4,r9,rS,r5T,r2j,rm,r2K,r0,r52] [3,w8R,0x10d921b50eed043b8e461a91524a0,wV,0xdc809a7d012b5dea99ad55c8220,0x25e3feeb185abb385c399f619860,wdC,0x15837b9a9453e1152fe3ec1c2cac0,0x6a8399d6d5391cd1d403ce1173a0,w0Z,wv,wl,wn,wr,0x11d3663980d45095f0dc62bb67620,ws,w0f,wdD],_c [r3s,r0K,r7,r08,rm,rf,r0L,r0Q,r3,rE,r4,r9,rS,r5T,r2j,r2K,r0,r52] [3,w0h,w5U,wV,w5V,w5W,w1q,w5X,w5Z,w5Y,w0Z,wv,wl,wn,wr,ws,w0f,w99]]
theorem Qa:ucx.ucv 18 C29=true:=by decide +kernel
abbrev C30:List FQ.C:=[_c [r3s,r0K,r08,r3,r0L,rm,r0Q,r7,rE,r4,r9,rS,r5T,r2j,rf,r2K,r0,r52] [3,w0h,wV,w5Z,w1q,w5V,w5X,w5U,w5Y,w0Z,wv,wl,wn,wr,w5W,ws,w0f,w99],_c [r3s,r8u,r0q,rm,rE,r2,rf,r0Q,r3,r08,rH,rp,rb,rS,r6t,r2j,r2K,r0] [3,wjI,w0h,wjJ,wjK,wjL,wjM,wjN,wjO,wV,wjP,w05,wv,wl,wn,wr,ws,w0R],_c [r3s,r7,rm,r3,r0f,rX,rgx,ra,r2,rd,r5,rp,rb,rS,rJ,rB,r1g,r0,r4Y] [3,w5b,wjQ,w1P,w60,w2K,wjR,w22,w5a,w22,w0h,w05,wv,wl,wn,wr,ws,w0R,-0x980a8dbc91bdcf03ae88bed6f7dd],_c [r3s,rd,r2,rp,r0f,rm,r3,ra,r5,r4Y,r7,rb,rg,rh,rJ,rB,r1g,r0,rgy] [1,w45,w96,w5c,-0x7921be2c3a4193c8a6f024d35f4,-0x2cb00fdfea7b69a26d4ceb64e1a0,w1C,w45,w02,-0x32ae2f3edb3f45013a2d94f2529f,w95,w3,w2K,w1,w4,w5,w6,w0E,wj8],_c [r3s,r13,rp,r3,r0f,rm,r2,r4Y,rf,rE,r4,r9,rS,rJ,rB,r1g,r0,r87] [3,w8R,0x2e62648e168a4fc34794a3806fe0,0x4e8675219542e6fed757c3721140,w60,wd3,0x103b47a083e59f6e6e994629edce0,wdC,0x17cbc7ceeab5214444b061eccf2e0,0x6fcd3ddba71c3e2592439f4f1e40,0x5bda061ff011c20e8054cebc0170,0xb2337a567212534ca7aecbdacd0,wl,wn,wr,ws,w0f,wdD],_c [r3s,r29,r0f,r4Y,rE,rH,rm,r40,r5,r4,r9,rS,rJ,rB,r2,r1g,r0,r87] [805,0x960ec25c92ccaea698ce33d6d7e0,-0x17ce71b01133035b5f4f123ccaa844,0xaa21e41b8d315478d29361d22fca05,0x1e16c1029bb58fe19787896a41bea0,0x91c2412669786d865e03dfa99901c0,0x5467af703564b0d2449e8e3860cd20,0x7b9d29bb508bb645d97480efd35240,0x6063f5a82d5d8cbbbec3d07614480,0xa9348f84e06868d065e417c32abcc0,0x549a47c27034346832f20be1955e60,0x11eda62481c0ba3db222cafaf93839,0x12a6a7c1a7138a031a73ba8564f6d,0x7bcd3dbb3691d6a6e5863936a2982,0x181dcf88d19e77c0599b02cb5fb25a0,0x436ab381e3f27a7ba5138bef54b71,0xb3eb11ccdb8e2601e3ea3bd875da40,0x2319a5b9eab6b34cabd5223511bde8],_c [r3s,r0K,r7,r4Y,r3,rf,rE,r0f,rm,r4,r9,rS,rJ,rB,r0L,r1g,r0,r87] [3,w0h,w5U,w5X,w5Z,w5W,w5Y,w60,w5V,w0Z,wv,wl,wn,wr,w1q,ws,w0f,w99],_c [r3s,r0K,r0f,rm,r4Y,rE,r7,rf,r0L,r3,r4,r9,rS,rJ,rB,r1g,r0,r87] [3,w0h,w60,w5V,w5X,w5Y,w5U,w5W,w1q,w5Z,w0Z,wv,wl,wn,wr,ws,w0f,w99],_c [r3s,r1C,r0f,r3,r4Y,r2,rE,rH,rf,rb,r5,rm,rp,rS,rJ,rB,r1g,r87] [3,wiU,w60,0x11d137dab945539b891d6e2369880,0x191ec653ac96d813b575e1c6f4223,0x63f9620a37179194ab630df3dbf0,0x9aa10e80a5f114a02a6740034fb0,wdp,0xf245bb3e405fd7844831d5330a60,w0f,0x1d063f1929f02b7dc8c6867e4b0,0x1c42d66dd3a0594788fdb2b7b1780,wdp,wl,wn,wr,ws,0x4e69f5c2d0921498a36b06d554b8],_c [r3s,r7,r1Y,r3,rjI,rX,rm,ra,r2,rd,r5,rp,rb,rS,rJ,rB,r1g,r0,r5C] [3,w5b,w2,w1P,wjR,w2K,wjQ,w22,w5a,w22,w0h,w05,wv,wl,wn,wr,ws,w0R,-0x907871d9ce19b5c72419bc89c1e9],_c [r3s,r5,r1Y,r2,rp,r3,rm,rH,ra,r7,r5C,ry,rd,rh,rJ,rB,r1g,r0,r9H] [3,w0h,w2,0x40e88d444ccb8c4b85151589ad60,w5S,w1P,-0x6b9e68a36140d12247cd2d531b80,0x210e38bb75bdc6b6401ffa126bb8,wjS,0xa02e1e490fd4451145cc963f4d80,-0x5b94e3e111b6de3d23e692d2af29,wv,wjS,wl,wn,wr,ws,w0f,0xf89ad2ced3382094da6aa7582a4],_c [r3s,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,rJ,rB,r1g,r7,r5C] [3,w0R,w2,0x6a57b066c554e70efed186c309c0,0x422f4580e8b7765ece10bc19bf20,w1P,-0x422f4580e8b7765ece10bc19bf20,0x54d924a68c69782a984b879a1f30,w9a,w0f,w9a,0xdafeb9d50e62f295e17f1d3eda60,w0h,wl,wn,wr,ws,0xc99d416b885d9fd4bf890778a9e0,-0x8b69d9c20a428b6306db05ff669],_c [r3s,rjJ,r5C,r2,rE,rm,rf,r0q,r3,r08,rH,rp,rb,rS,rJ,rB,r1g,r0] [3,wjI,wjN,wjL,wjK,wjJ,wjM,w0h,wjO,wV,wjP,w05,wv,wl,wn,wr,ws,w0R],_c [r3s,r2,rm,r3,rX,rbi,rE,ra,rf,rd,r5,rp,rb,rS,rJ,rB,r1g,r0,r08] [3,0xd6128071607f799cfe7aff55fe68,0x12a9df25a3b201cbca3acb806010,0xefbae429fe4e2a8f9070ca5cf138,0x36cca3827e4bc9e2f64fe93d40f8,0x1048b97ee44841f2badcb2ad2c5d,0x2a6c92534634bc154c25c3cd0f98,w9a,0x9627625de15f4ea34bcf3c600440,w9a,w0h,w05,wv,wl,wn,wr,ws,w0R,0x66d9a2966a409c2e470543a757f]]
theorem QC:ucx.ucv 18 C30=true:=by decide +kernel
abbrev C31:List FQ.C:=[_c [r3s,rq,r3,rd,rX,r10,r1,ra,r2,r7,r5,rp,rb,rlL,rgv,r3E,r2K,r7z,r0,r0H] [3,w9b,w1P,w22,w2K,w9c,wV,w22,w5a,w5b,w0h,w05,wv,wjT,wn,wr,ws,wl,w0R,w94],_c [r3s,rq,r3,rd,rX,r10,r1,ra,r2,r7,r5,rp,rb,reo,rlN,r0H,r0N,r1g,r0,rao] [3,w9b,w1P,w22,w2K,w9c,wV,w22,w5a,w5b,w0h,w05,wv,wn,w9c,w94,wr,ws,w0R,wl],_c [r3s,rq,r3,rd,rX,roe,r1,ra,r2,r7,r5,rp,rb,r0H,r10,r0N,r1g,r7z,r0,r7y] [3,w9b,w1P,w22,w2K,wjT,wV,w22,w5a,w5b,w0h,w05,wv,w94,w9c,wr,ws,wl,w0R,wn],_c [r3s,rq,r3,rd,rf,r10,r1,ra,r2,rg,r5,rp,rb,ra0,r08,rbV,r8,r7z,r0,r7y] [1,wjU,wjV,w9d,wjW,w1,0x6ea956c98e4d9628e5a4aab8387,w9d,0x292ed00782e92071337850e423c8,wjX,w02,wjY,w3,w6,0xa786762abf3fd9fc14b7a1b26d,w5,0x247855848ca0af0439dabde5ac94,w1,w0E,w4]]
theorem Q06:ucx.ucv 19 C31=true:=by decide +kernel
abbrev C32:List FQ.C:=[_c [r3s,rd,r3,r2,rT,rf,rq,ra,r0f,r5,rb,rbj,r1n,r9Y,r61,r5Y,r8,rcB,r1I,r0,r4M] [3,w04,w7i,wdE,wl,w2I,w59,w04,w60,w0h,wv,wr,wv,wn,wl,w46,wdF,ws,w7j,w0R,0x18bba1d9d0018bb6c43c6ae5188d],_c [r3s,rd,r1Y,r2,rT,r3,rq,ra,rf,r5,rb,rbj,r1n,r9Y,r61,r5Y,r8,rcB,r1I,r0,r5C] [3,w04,w2,wdE,wl,w7i,w59,w04,w2I,w0h,wv,wr,wv,wn,wl,w46,wdF,ws,w7j,w0R,-0x112985f70c5d727a39cd6897e299],_c [r3s,rd,r3,r2,rbi,rT,rq,ra,rf,r5,rb,rbj,r1n,r9Y,r61,r5Y,r8,rcB,r1I,r0,rer] [3,w04,w7i,wdE,wV,wl,w59,w04,w2I,w0h,wv,wr,wv,wn,wl,w46,wdF,ws,w7j,w0R,0x2054e318515400124ef63fd76b1]]
theorem Q0j:ucx.ucv 20 C32=true:=by decide +kernel
abbrev C33:List FQ.C:=[_c [r3s,rq,r3,rd,rX,r10,r7,ra,r2,r08,r5,rp,rb,rhL,rgI,rh,r7z,rb7,rog,r6b,r0,r4M] [3,w9b,w1P,w22,w2K,wjZ,w5b,w22,w5a,wV,w0h,w05,wv,wr,wn,0x1b050ef3f6d7e6697669b8f3164,wjZ,w46,ws,w7j,w0R,0x980a8dbc91bdcf03ae88bed6f7dd],_c [r3s,r08,rq,r2,rT,r2g,r1D,rd,ra,r3,r7,rb,rjK,r8,rcC,r5,rrE,r0g,rbX,r5r,r0,r4M] [3,wV,wk0,wk1,w46,wk2,wl,w9e,w9e,w1P,wk3,wv,wn,wk4,wl,w0h,wr,w05,ws,w7j,w0R,wk5],_c [r3s,r08,rq,r2,rT,r2g,r1D,rd,ra,r3,rg,rb,rbk,rcC,r8,rgI,r5,r0g,rbX,r5r,r0,r4M] [1,w2,wk6,wk7,w98,wk8,w1,w9f,w9f,w1C,wk9,w3,w5,w1,wka,w4,w02,wkb,w6,wn,w0E,wkc],_c [r3s,r08,rq,r2,rT,rf,r1D,rd,ra,r3,rg,rb,rbk,r8,rgI,r5,r7e,r0g,rbX,rcC,r0,r4M] [1,w2,wjU,0x1d1db39e1d5edbefce3f169da46a,w98,wjW,w1,w9d,w9d,wjV,wjX,w3,w5,0x1867391b27166a82d4a1839f2d36,w4,w02,wn,wjY,w6,w1,w0E,0x1f0cce3f63f9626558ccbf388243],_c [r3s,r08,rq,r2,rT,r2g,r1D,rd,ra,r3,r7,r61,rb,rcC,rgI,rhL,r5r,r0g,rcB,r5,r0,r4M] [21,0x9efc499a0c7611f75b1b30556d04,0x2bb3712c9d33d316444126361e140,0xffbce47d8acaf078e7aba84970e0,wkd,0x21d8313eb6e9ae18be331e5ed5130,0xce30ada4af66698526a43d6d6ec5,wke,wke,0x98037ed70324d2bcef0b7d48f4920,0x15b5a75027cdf3c51757a2023a4c0,wkd,0x234ffa559be9449f3f8f52df45060,0x66d7b6372693a01250c71d3fd301,0x7c8e64c607301f3f053ebe789dd,0x33ac7bb6c46964b96aee9016cde2,0x175ab2e5215905dbd0fbc3b69d97,0x178aa6e3bd462dbf7fb4e1ea2e040,0x1c23a1be01a5c3d1a91349fd7ea1,0x300fc77e39c26bec33fa8ab04040,0x27c8ad5f9e568401d1a825d41f5e0,0x4434eef1bf3088f833c26f0d3dd4b],_c [r3s,r08,rq,r2,rX,r10,rd,ra,r3,r7,rb,r9Y,r8,r7z,r5,rbj,rp,rrF,r5Y,r0,r4M] [3,wV,wk0,wk1,wk2,0x1fde4348bccf9f134b857949e8ab,w9e,w9e,w1P,wk3,wv,wn,wk4,wl,w0h,wr,w05,ws,w46,w0R,wk5],_c [r3s,r08,rq,r2,rX,r10,rd,ra,r3,rg,rb,rhL,r7z,r8,rdi,r5,rp,rrF,r5Y,r0,r4M] [1,w2,wk6,wk7,wk8,0x6d043ed2dd1b1ce7a7717d60480,w9f,w9f,w1C,wk9,w3,w5,w1,wka,w4,w02,wkb,w6,w98,w0E,wkc]]
theorem QR:ucx.ucv 21 C33=true:=by decide +kernel
abbrev C67:List FQ.C:=[_c [r24,r1o] [1,1],_c [r1o,r24] [1,1],_c [rbC,roh] [1,1],_c [rwj,roh] [1,1],_c [rrv,rrw] [1,1],_c [rbC,r2] [1,1],_c [r2,rbC] [1,1]]
theorem QL:ucx.ucv 1 C67=true:=by decide +kernel
abbrev C68:List FQ.C:=[_c [r76,ra,r1o] [1,2,1],_c [r76,r1o,ra] [1,1,2]]
theorem Q0q:ucx.ucv 2 C68=true:=by decide +kernel
abbrev C69:List FQ.C:=[_c [r5U,r5V] [1,1],_c [r0s,r9i] [1,-1],_c [r0s,rih] [1,1],_c [reJ,r0s] [-1,1],_c [reJ,r9i] [1,-1],_c [reJ,rih] [1,1],_c [r0s,rfP] [1,1],_c [rdv,rfP] [1,1],_c [r0s,reK] [1,1],_c [rdv,reK] [1,1],_c [r9i,reK] [1,1],_c [r0s,raF] [1,1],_c [rdv,raF] [1,1],_c [r9i,raF] [1,1]]
theorem QB:ucx.ucv 3 C69=true:=by decide +kernel
abbrev C70:List FQ.C:=[_c [r75,r4D,r5q,rc4,r94,rfQ,rii] [10,-6,-6,2,12,10,1],_c [r2,r95,rpk,r54,rpl,r3B] [1,-3,1,2,1,1]]
theorem Q0r:ucx.ucv 6 C70=true:=by decide +kernel
abbrev C71:List FQ.C:=[_c [r93,r1r,rby,rbz,r3,r2O,rbA,rbB,rkB] [4,1,1,1,2,51,43,2,-1],_c [r5D,r5t,r8,r48,r3,r5E,r1r,rij,r94] [5,-1,2,6,14,2,1,1,2],_c [r2,ra,r6g,rik,r3,r6o,r6w,r6x,rcQ] [14,1,6,1,2,5,2,-1,2],_c [r5m,ra,r7L,ril,r3,rim,r7,rcQ,rin] [6,14,2,10,6,-6,2,12,1],_c [r5m,ra,r7L,rg,r8Q,rfR,r7,rio,reL] [6,14,2,6,-6,12,2,10,1]]
theorem Q02:ucx.ucv 8 C71=true:=by decide +kernel
abbrev C72:List FQ.C:=[_c [r4z,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r0] [1,waI,w4B,w1X,w1X,wQ,w00,wN,wR,w8,wo,wp,w0l],_c [r4z,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,rN] [1,waI,wms,w1X,wmt,wQ,w4B,wN,w0l,wmu,w8,wo,wp,w0x],_c [r4z,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,r7W,r0] [1,waI,w4B,w1X,w1X,wQ,w00,wN,wR,w8,wo,wp,w0l],_c [r4z,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r7W] [1,waI,wms,w1X,wmt,wQ,w4B,wN,w0l,wmu,w0x,w8,wo,wp],_c [r4z,r1e,ru,rk,rc,r1,ri,re,r0d,rb,rW,rxl,r6A,r0,r8b] [3,wN,w6q,w6q,w7H,w0F,0x1797d7fadf026bf6573f7d1c34149780,0xca296cacfd2374e06c5418d057de6b80,0xd0d4f826062c62337e6bf7022d429000,0xde6b7eeb57a16a2d3a87a6d3a140f0c0,w0r,w03,w0s,0x3bc616e67b8deedf39f0d4940daed300,0x31eebaee71648fdf5f27c6363afd269e],_c [r4z,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r2h,r0J,r0,rb6] [1,w6r,w00,wQ,w7I,w7J,wN,wfP,wR,w8,wo,wp,wT,w0x,wmv],_c [r4z,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r7W,r0J,r0,rb6] [1,w6r,w00,wQ,w7I,w7J,wN,wfP,wR,w8,wo,wp,wT,w0x,wmv],_c [r4z,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,rxm,r0J,r0,rdw] [1,w6r,w00,wQ,w7I,w7J,wN,wfP,wR,w8,wo,wp,wT,w0x,0x13821db097391f973eca30d9e5551e00]]
theorem QQ:ucx.ucv 15 C72=true:=by decide +kernel
abbrev C73:List FQ.C:=[_c [r4z,r7,rk,r7V,ru,r1,r5o,re,r5,r0d,rb,rW,r2l,r1N,r0,rZ] [1,0x636852aab2969b15ef03597de19c8a500,0x4959a2d366e668e573c756d7beb4ce00,wR,0x1d5b43398cc03999e9f139769fa873640,wQ,wR,0x6baa35aecf5c8c19ca94f02b9830ec7c0,wN,w00,wR,w8,wo,wp,w0x,-0x5c2e4c72055ecabd0207c81735a04e8a],_c [r4z,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rW,r2l,r1N,r8M,rZ] [9,wmw,wmx,wmy,wmz,wmA,waJ,wmB,wmC,waK,wmD,waL,waM,waN,waO,wmE],_c [r4z,r5c,r0A,rk,rc,r4,r1,r8L,rg,r3,rW,r2l,r1N,r2,r0,rZ] [3,wN,wmF,w6q,w2j,w0K,w0F,w6q,w7H,wfQ,w0r,w03,w0s,wfR,w0A,wmG],_c [r4z,rag,rc,r3,r6,r1,ru,r68,r4,rg,rW,r2l,r1N,r26,r0,rZ] [1,w2k,0x4edc21924269d62edae7a4b2fbe850a0,0xd905f363f76b507bd685920ee5a5480,0x2aafe306543c0e74a12a5dfa4e696800,wQ,0x50902d097d60a4e4da308a2198b34380,0x9781280ca49259c0e418b09d29276e0,wR,0x45a422f8a73ef6df3a69022906f734c0,w8,wo,wp,w4C,w0l,w27],_c [r4z,r7J,r6,re,r1,ru,r8,r3,r4,r9,rW,r2l,r1N,r0A,r0,rZ] [1,w2k,0x66abe490cddb2afe7affa6b99c9521a0,w4C,wQ,0x278450809853d3931cde5775efac77a0,waP,0x4f58b8ed693a2fb345ad5565f518dea0,w00,wR,w8,wo,wp,w0S,w0l,w27],_c [r4z,rjG,rg,re,r1,rc,r0A,r74,r4,r6,rW,r2l,r1N,r3,r0,rZ] [15,0x10c3f4b3426c605c0e0e3ac828705170,0x35f05c74d0fe84c999b556e39b28b0600,0xe6f4a2e8574a3a25070a2eeb33535540,waQ,0x44419d4ef85cf77816b29cd65e7a430c0,0x26980b3d303a6e03d8d95130ad7b62080,0xb7433e1b9185bbeca6437f5690e0ef0,wfS,0x14d6e88bb4f1477f3e1e6c7e42a8c3240,waR,w7K,waS,0x1ff45a374491683f4444cda93e408ee80,wfT,-0x157ba2dee280697b657ef0831b6970256],_c [r4z,rgt,r7,rc,r68,r1,r6,r3,r4,r9,rW,r2l,r1N,re,r0,rZ] [1,w2k,0x303fb7bf0cae595e5297494ceb6d0580,w7L,wfU,wQ,wfV,0x54a879bef28e345089575838b47b2120,0x41d85eb0f58b0c3ea3b5b664fe26e0e0,0x15ce4e9b06c0b17f660292c685ba2aa0,w8,wo,wp,w4C,w0l,w27],_c [r4z,r7k,re,r4,r1,r3,r6,r7,rc,rg,rW,r2l,r1N,r0A,r0,rZ] [3,w5s,w4D,w0K,w0F,wmH,w7M,0xc92f78671d148450a8aac161e543d140,w2j,w7H,w0r,w03,w0s,w7N,w0A,w2y],_c [r4z,r7l,r4,r0A,r6,r7,r1,r3,rg,re,rW,r2l,r1N,rc,r0,rZ] [3,w7O,w0K,w0S,w7P,0x1146fe49f112124983f3148b0be94d240,w0F,wmI,w7H,w4D,w0r,w03,w0s,w2j,w0A,w2y],_c [r4z,r3K,r8,r3,r6,r1,rc,r6y,r4,r7,rW,r2l,r1N,r26,r0,rZ] [5,wfW,0xdd72b3f1958b253a594e3c97ae465640,0x2069b3d5b004bfecf63b9d970dd993ba8,0x2098f9747313408a6da371a2949d6b4c0,w1T,w1H,wfX,w1H,0x13b63fdf7c7426a6f8c0134ef7d97a420,w1v,w1w,w1x,wfY,w4E,w5t],_c [r4z,r7J,r7,r8,re,r1,r6,r0A,r4,r9,rW,r2l,r1N,r3,r0,rZ] [1,w2k,wmJ,waP,w4C,wQ,waT,w0S,w00,wR,w8,wo,wp,0x76dd096e018e0346628bacdbe4c55640,w0l,w27],_c [r4z,r3K,r6W,r3,r8,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ] [5,wfW,wfX,0x95bc335336a00a9d942c565b1b282168,wmK,w1T,wfZ,wg0,w1H,wg1,w1v,w1w,w1x,wfY,w4E,w5t],_c [r4z,r0A,r74,r8,r3,r1,rc,r6,r4,r9,rW,r2l,r1N,re,r0,rZ] [1,w0S,w2k,0x2187e96684d8c0b81c1c759050e0a2e0,0x16e867c37230b77d94c86fead21c1de0,wQ,0x10ec00a95eb5a4a294068e0533504920,waU,0x47281f827edf10dbe75fb937bd892360,0x1b1e0f6c9014b61ca9ac9599451c6d20,w8,wo,wp,w4C,w0l,w27],_c [r4z,r3K,r6N,r3,r1,rc,r8,r6,r4,r9,rW,r2l,r1N,re,r0,rZ] [1,w5s,w5s,0x1b9c6e86f17181820e30d85fbfb12df0,wQ,0x1a540e305d3738ab86d75eef0e7a6940,0x2aeff6ed835a54c10eed467a2c0ac300,waU,0x3dc011fb805d7cd2f48ee84de25f0340,0x11b601e591932213b6dbc4af69f24d00,w8,wo,wp,0x12f0250194924b381c831613a524edc0,w0l,w27],_c [r4z,r6q,r8,r3,r6,r1,rc,r3K,r4,rg,rW,r2l,r1N,r26,r0,rZ] [65,0xe1411cd97de9543de80dc4ecd0b04d0,0xe076a7ac3cba7339c052f2a8a72d542e0,0x8042520bfb925e97d8b06d6ef62dc5660,0xb165735bf64312e3db7db5de87bd9ea40,wmL,0xeff5f16719e20b2b97aad39561781a620,wg2,wmM,0x7a1a201bff97f5055a0625c3307cebfc0,wmN,wmO,wmP,0x6a18adf38abade4843ba5c92bc0264f00,wmQ,wmR],_c [r4z,r7k,r6,re,r1,rc,r0A,r3,r4,r9,rW,r2l,r1N,r8,r0,rZ] [3,w5s,w7M,w4D,w0F,wmS,w7N,w7Q,wmT,wmU,w0r,w03,w0s,wmV,w0A,w2y],_c [r4z,r6r,r8,r3K,r3,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ] [35,0x385047365f7a550f7a03713b342c134,0x7e479c35a9e163c30be812791f08f41a0,wmW,0x3f4f33ac482b3d52560f435b8bd7d5dd0,0xbb81149bb0e90c714844754ecaaeb29c,0x77bbd876fb68d2c75485401b658cf25a0,0x68ff366834ab29b7249093c08e2d84f80,0x6056032ffa5aa68256f7ddeaa76dceac0,0x2ecbaa8e021c5889fb1ac4617c3e475c0,0xb470429a65bfd9abd9da59cb83254009,0xfec44c28aca243ea060ba9480cb28b7,0x99057275effc09eb3214342b1e2fc9ad,0x35115887d50bcca21a7068735b51cd940,0xcdc427e8ff528643bf97d9fb9a397ebc0,-0x32207c081080f61fecd2dbdc954b5b01e],_c [r4z,r7l,r3,r0A,r6,r1,rc,re,r4,r9,rW,r2l,r1N,r8,r0,rZ] [3,w7O,w7Q,w0S,w7P,w0F,wg3,w4D,wg4,wg5,w0r,w03,w0s,wg6,w0A,w2y],_c [r4z,r3K,r0j,rk,r5c,r1,r2,r3,ri,r4,rW,r2l,r1N,r9T,r0,rZ] [45,wmX,0x20e36653c6bcd6d4d12ca962bb64d525c0,0x14a2867304101263f3328786c7b0e43f40,wmY,wmZ,0x1c95bcad6c65abe03cae1a945ede0b1480,0x19ce594849a623315b439e491d66f22b0,0xf7b89a7b5f323e73bb0fa85b656381280,wn0,wn1,wn2,wn3,wn4,wn5,wn6],_c [r4z,rah,re,r7,r68,r1,r6,rk,r4,r9,rW,r2l,r1N,r8,r0,rZ] [1,w2k,wn7,wn8,wfU,wQ,wfV,w7L,w00,wR,w8,wo,wp,w7L,w0l,w27],_c [r4z,r5d,rc,r9,r3,r1,r6y,r8,r4,r6,rW,r2l,r1N,r26,r0,rZ] [5,0x12f0250194924b381c831613a524edc,0x1afe0c0ecfc0437b39094e3bc5ae7f68,0xc134445eda338240fb7663dc94710fd8,0x1aa02bd948b61ac287fbbdadca67c5adc,w1T,wn9,0x19ea6f8506fbea77b54c4a07442b76618,0x19d6694cc842747fd2ff615f4ee909f18,0x238e7f3cb24a1c4b3217ed15a66b30720,w1v,w1w,w1x,0xb0eb292cdb0fd16ef8e5a9b88226d168,w4E,w5t],_c [r4z,r0A,r7J,r7,rk,r1,r3,r8,r4,r9,rW,r2l,r1N,r6,r0,rZ] [1,w0S,w2k,wmJ,w4C,wQ,0x9c9d497d9323769064b064c3403e8440,waP,w00,wR,w8,wo,wp,waT,w0l,w27],_c [r4z,r6W,r8,rhI,r3,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ] [5,wfX,wmK,wfW,0xd0eaa6f826e935aced45fb587f3b8860,w1T,wfZ,wg0,w1H,wg1,w1v,w1w,w1x,wfY,w4E,w5t],_c [r4z,r74,r0A,r8,r3,r1,rc,r6,r4,r7,rW,r2l,r1N,re,r0,rZ] [1,w2k,w0S,wna,w0x,wQ,wR,waU,wR,0x363c1ed920296c3953592b328a38da40,w8,wo,wp,w4C,w0l,w27],_c [r4z,r5d,r6N,r3,rc,r1,r6,r8,r4,r9,rW,r2l,r1N,re,r0,rZ] [11,w3G,0xf0ce2719735b9a7eae7b4a95ea9cd00,0x1b81d83f1ca3773185ced215c267fcb20,0x3fdb576c25398e8807ad7e59134f82c0,0x3aee0dca880ebac4846d497088d7d1bc,0x376ce79c7cf934dbd3bcf2a4562f88cc0,0x1eb1fb742a1e4cc5d89d3a9139acaa140,0x389020a76602a3de745b79145460826c0,0x1a49359851d7857af9f050976195c5200,0x38b5914677bff3f42e8673fe21e722c1,0x5011cecaf46d830f0936dd6e6a63fff,0x3017a7a168ae4c429ab5e48294756b45,0x166d26f814a627bf866af0175cb383940,0x40ab5d0015bad9bd855b9c47c2c19cdc0,-0xfc11109d94d1a274a6e27d79ca2a792e],_c [r4z,r6q,r8,r3,r6,r1,rc,r5d,r4,rg,rW,r2l,r1N,r26,r0,rZ] [125,0x20e42cdb94e1bd55c4227e22835f4510,0x1d4050eacd8676243abd698e8e9cd8dd60,0x134767117950538efe9aef439f983bbfe0,0x14ddff7f3f8db685096901696d7900db40,0x29da86e2c0a1bbeb926ab59d041947de4,0x1d4bc1896d76bf8e0d0bdde0cfc9c2eba0,wg2,0x1580e9dab598ce4f6120786460cd14fd40,0xf95af5d6fbbe27d57d6caf8ddf95bdcc0,0x2846c5b95223f771c9c54f78dafce2dd7,0x38de1a2481f68171f3a29a5b82d59169,0x222812b12eb5f912369b5dee322aaabb3,0x10f4bc953c70571a7fe41757ae6d5c4680,0x2dee120d26b4b4d3b19f9c15e023b0dc40,-0xb3064d415f836f044dcc7eef39c3fbe22],_c [r4z,r7k,rc,r3,re,r1,r6,r0A,r4,r9,rW,r2l,r1N,r8,r0,rZ] [3,w5s,wmS,w7Q,w4D,w0F,w7M,w7N,wmT,wmU,w0r,w03,w0s,wmV,w0A,w2y],_c [r4z,r6r,r8,r3,r6,r1,rc,r5d,r4,rg,rW,r2l,r1N,r26,r0,rZ] [65,wn9,0x103d0e09eb5d9d453312eeabd924db9160,0x9969433214e4aa7e5e8e86c10d82d1290,0xc2fe899cf4194d78b19ec941080b64a80,wmL,0xde5cdb261c0bd096c189c032e12a545e0,wmW,wmM,0x56e7f39a03eb7fdbadc3fefe2fe15ff40,wmN,wmO,wmP,0x8a9b6a7222b99494c39536308538a75a0,wmQ,wmR],_c [r4z,r7l,rc,r3,re,r1,r6,r0A,r4,r9,rW,r2l,r1N,r8,r0,rZ] [3,w7O,wg3,w7Q,w4D,w0F,w7P,w0S,wg4,wg5,w0r,w03,w0s,wg6,w0A,w2y],_c [r4z,r0A,r4,r2,rx,r9,r1,rr,r6y,r8,r65,rW,r2l,r1N,r0,rZ] [1,w0S,w00,0x686ff501d4998b4795b9464830c86b40,wnb,wR,wQ,0xf31809312d4bc946f824055a94a37140,w2k,wfQ,waT,w8,wo,wp,w0l,w27],_c [r4z,r8,r6W,rx,r0A,r1,r65,r2,rr,r4,r9,rW,r2l,r1N,r0,rZ] [1,wg7,w2k,0x3cf361bf5ea74b6f009594fb1424c380,w0S,wQ,waU,0x1d2f88c9e08ceaffff32bef957776a40,w5u,w00,wR,w8,wo,wp,w0l,w27],_c [r4z,r8,r6N,rx,r65,r1,r4I,r2,rr,r4,rg,rW,r2l,r1N,r0,rZ] [1,wg7,w2k,wnb,waT,wQ,wg7,0x2fffa3d7dd901311e4d460cd0dcbaa80,0x950781eb3c3c00ed7bfbdc3804fe3000,wR,0x513cd3520787b32297486934781cd5c0,w8,wo,wp,w0l,w27]]
theorem Q3:ucx.ucv 16 C73=true:=by decide +kernel
abbrev C74:List FQ.C:=[_c [r4z,r6q,rx,r2,r65,r1,r0A,r8,rr,r4,r9,rW,r2l,r1N,r0,rZ] [3,w5s,wnc,wfR,w7M,w0F,w7N,wmH,wnd,w0T,w0K,w0r,w03,w0s,w0A,w2y],_c [r4z,r6r,rx,r2,r65,r1,r0A,r8,rr,r4,r9,rW,r2l,r1N,r0,rZ] [3,w7O,wnc,0x7d2ed0799bad1123c8db8093730ebf40,w7P,w0F,w0S,wmI,wnd,w0T,w0K,w0r,w03,w0s,w0A,w2y],_c [r4z,r5d,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r2l,r1N,r9T,r0,rZ] [25,wne,wnf,0xb76bc78c95e431b1554f5f58b6245ea40,0xc8578bb0298096983983679cfc933710,wg8,0xe84de2aedb3828c7ad32772e0bcb28000,0x13a1fc63f5d170bba9510c882dda3bd940,0x899f72448a385b95a0cfcf4f3853b9880,wg9,wga,wgb,wgc,wng,wgd,wnh],_c [r4z,r4A,r6,r9,r8,r1,r6y,rc,r4,r3,rW,r2l,r1N,r26,r0,rZ] [5,wni,0x2291fd4f47e27db59b466e99f5d144100,0xb55e2d3ddd58133de9a476104d39fb40,0x1b2611edcbfd70b2b1d22821e0ebdddc0,w1T,wnj,0x26d4232fcc9bb27e4adb3c080ce59400,0x191907dab874bd8fa1e242828a7598a80,0x1944f932d667a0b4d89bafc3b79420a70,w1v,w1w,w1x,wge,w4E,w5t],_c [r4z,r4A,r6W,r8,r3,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ] [5,wni,wnj,0x16418b66d75412c2b0e1240b688b762a0,0xa97659df86b86e4d5c8a3804e72e9910,w1T,wfZ,wg0,w1H,wg1,w1v,w1w,w1x,wge,w4E,w5t],_c [r4z,r4A,r6N,r3,ru,r1,r6,re,r4,r9,rW,r2l,r1N,r8,r0,rZ] [5,0x2d26a754c5a12cf7c0b71dfc1bfd670,0x695a311b227813976c55f0a196a49b0,0xafae5ebeb13dd7ae12377d862b1e6630,0x97483f71783912c980763088f13d3a0,w1T,0x1a34aef8e14380e9eead6187d7f4466e0,wge,wnk,w1H,w1v,w1w,w1x,0xfc43924f71c7fac570af11eb94f49c00,w4E,w5t],_c [r4z,r6q,r6,r3,r8,r1,rc,r4A,r4,rg,rW,r2l,r1N,r26,r0,rZ] [95,0x177c1f549660294cd151ad38a83524f0,0xffa2b5a7f78f3d9a3906e63aafa6d62c0,0xda5c6191c84bcbc3e12fb0d477d8c0b20,0x1898231783f4530d31b0f9451f01756f20,0x1fcf0a5a6970ad8a131de62fa6f47e4cc,0x1625904fef8a70206343458d12f0a248e0,wg2,0x1057bbf8239d17acf7e57a37ceb057a1c0,0xb9ba8af97dab0e6d6bb96aa8880954e40,0x1e9c2fdec38bf97f7062c184cf640893d,0x2b3828592f926260d7e1fa6e82276e83,0x19f57ed89423e6410ac7ffb507681b5b1,0xe0257c5c70675c876cba03edaf1f81200,0x22e82232f474db593512e743d34e5336c0,-0x880f07839a829c0d82ce9de902f11b976],_c [r4z,r7k,re,r3,rr,r1,r6,r0A,r4,r9,rW,r2l,r1N,r8,r0,rZ] [3,w5s,w4D,0x24c5505c377460a2e7e7478492b7be80,0x658803f83841dbcf7827541f33e1b6c0,w0F,w7M,w7N,w0T,w0K,w0r,w03,w0s,w2j,w0A,w2y],_c [r4z,r6r,r6,r3,r8,r1,rc,r4A,r4,rg,rW,r2l,r1N,r26,r0,rZ] [25,0x2ef83ea92cc05299a2a35a71506a49e,0x4aff70014a311dcbf58bd740658e3a680,0x362e1db79743f9f42d2772872656a9c18,0x6f47b90234a45dcd7465b4390ab94ed20,wg8,0x55862ce745dd28d78583c01391add1ae0,0xbce14a416f7a639841990bc4b82e938,wg9,0x216ce78a0181f6196a37b0d7eb07e9d40,wga,wgb,wgc,0x3afc641853798423a3595f597eed57e00,wgd,-0x23ce0f737980afcda928e62fd85a6593a],_c [r4z,r7l,re,r8,rc,r1,r6,r0A,r4,r9,rW,r2l,r1N,r3,r0,rZ] [3,w7O,w4D,wg6,wg3,w0F,w7P,w0S,wg4,wg5,w0r,w03,w0s,w7Q,w0A,w2y],_c [r4z,r4A,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r2l,r1N,r9T,r0,rZ] [15,wnl,wnm,0x6e0d77bac055b76a6662d2ced3af6bfc0,0x7ebd86f2a2dc7edbcc18836d198518fc,waQ,0x9048ae5c6b00670b5a4f21da022845290,0xd01476c0d5bbdaf15633e1ae714ef3300,0x5292de291fbb6a2693afe2c921cbd5b80,wfS,waR,w7K,waS,wnn,wfT,wno],_c [r4z,r7U,ru,rk,r7V,r8,r1,re,rb,r6,rW,r2l,r1N,rc,r5c,rZ] [27,w6s,wnp,wnq,wnr,wns,w7R,wnt,w6t,wnu,w6u,w6v,w6w,wnv,waO,wnw],_c [r4z,ru,rk,r7V,r8M,r1,r7,re,rc,rb,r1e,rW,r2l,r7W,r0,rZ] [15,0x4fde7ec3837e7b6bab1fa9cd3e04b81e0,0x3f86d821336130ecba199ba31b2c97570,wnx,wnx,waQ,0x5f17318d21b4212bfa4a638ed4d39960,0x2d9f64e8e876e0f44e61ffa6d01b97470,0x2cb5c5f94b2a28e1589de0437bc026560,0x36facaa77d0f844b84eface03c4ed8c40,0x920e7b748cbdf7ad20fd2527245f3f0,waR,w7K,waS,0x2134b42a14ef47885f75f9b02a5c14680,-0xd2ecd94d6619ad008d7fa10a16b88fd6],_c [r4z,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rW,raW,r6A,r8M,r50] [9,wmw,wmx,wmy,wmz,wmA,waJ,wmB,wmC,waK,wmD,waL,waM,waN,waO,wmE],_c [r4z,r7U,ru,rk,r7V,r8,r1,re,rb,r6,rW,raW,r6A,rc,r5c,r50] [27,w6s,wnp,wnq,wnr,wns,w7R,wnt,w6t,wnu,w6u,w6v,w6w,wnv,waO,wnw],_c [r4z,r5c,r0A,rk,rc,r4,r1,r8L,rg,r3,rW,raW,r6A,r2,r0,r50] [3,wN,wmF,w6q,w2j,w0K,w0F,w6q,w7H,wfQ,w0r,w03,w0s,wfR,w0A,wmG],_c [r4z,rag,r6,r7,re,r1,ru,r0A,r4,r9,rW,raW,r6A,r8,r0,r50] [1,w2k,0x6bfba562572f2f9bbea9a98c5bf76420,0xa9f81a312a8093a875405a57ec48500,w4C,wQ,0x22348faf0effcef5d93454a3304a3520,w0S,w00,wR,w8,wo,wp,waP,w0l,w27],_c [r4z,r3K,rc,rk,r5c,r1,r2,r4,rg,r3,rW,raW,r6A,r0A,r0,r50] [45,wmX,0xefed0152c566a095ff3388f421691ef40,wny,wmY,wmZ,0x5215b0b7c78c54effdbeb91d45ffdad40,wn0,0xe821682a2b9b02b84357698cdd6ebcc00,0x2199f270e371c10f171fbdb06161545f0,wn1,wn2,wn3,wn4,wn5,wn6],_c [r4z,rah,re,r7,r68,r1,r6,rk,r4,r9,rW,raW,r6A,r8,r0,r50] [1,w2k,wn7,wn8,wfU,wQ,wfV,w7L,w00,wR,w8,wo,wp,w7L,w0l,w27],_c [r4z,r5d,r5c,rk,r2,r1,rc,r4,rg,r3,rW,raW,r6A,r0A,r0,r50] [25,wne,wnf,0xa360fe5f78ff908b8fb1c374b15f36ac0,0x5e9dc53e798f40f376a7d1d5677a599e0,wg8,0x4ed51db8d38e7e5db336b5999e8c70c00,wg9,0x140ac92d1ce4a125c59d9be404c527f80,0x474fcd46b941e6a17131502f69907c390,wga,wgb,wgc,wng,wgd,wnh],_c [r4z,r4A,r5c,rk,r2,r1,rc,r4,rg,r3,rW,raW,r6A,r0A,r0,r50] [15,wnl,wnm,wny,0x33de4ffec7dda531bb33d6c1a967d5690,waQ,0x2f4cab6ee5557f050520d35c2beddd400,wfS,0xc0678b4aaef93e37691c3ef360fe4c80,0x2b320b296493b30f4b5097a3c7764a07c,waR,w7K,waS,wnn,wfT,wno],_c [r2W,r6Y,rf,r2,r1,ra,r3,r1c,r5,ri,rb,r0c,rgK,r3S,rd,r0,r1l] [1,wnz,w3H,w4F,wQ,wT,wT,w5v,wN,w00,wR,w8,wo,wp,wT,w0x,w7S],_c [r2W,rZ,r2,r3,r1,ra,rf,r1c,r5,ri,rb,r0c,r6K,r3S,rd,r0,r1l] [1,w6x,w4F,wT,wQ,wT,w3H,w5v,wN,w00,wR,w8,wo,wp,wT,w0x,w7S],_c [r2W,r5,rd,rf,r8z,r33,ra,ri,r0k,r2,rb,rh,rou,r3S,r0d,r0,rlS] [1,wN,wT,0x820698e54a973869090d61e6fca7dec3,0x29f278b96d0282ea8da71aaa0bce7243,w28,wT,0x245c76889dde2ddc86631b7fcd9d9cfd,wQ,0xe3ba4ed409e54c06490e03f3f526e5c3,wR,w8,wo,wp,0x33b7a9a33fb687a1f5032bbd233bcf83,w0x,wnz],_c [r2W,r2z,rq,r3,rr,r18,r2,r5,ry,r0k,rgL,rgD,r1n,r0,raX] [1,w1X,w6y,w00,w5u,w28,wnA,wN,wR,wQ,wp,w8,w00,w0l,wo],_c [r2W,rd,rq,ri,r18,ra,r2,rf,r5,r0w,ry,r0k,rgL,rgD,r0Z,r0,raX] [1,wT,w2z,w3I,w28,wT,wnB,w00,wN,w6z,wR,wQ,wp,w8,w5v,w0l,wo],_c [r2W,r2z,rq,r3,rN,r2,r18,rf,r5,rb,rg,r0k,rgL,rgD,r0Z,raX] [1,w1X,w6y,0x3ac48d6e6578a75845521403aa9154c0,w0x,w7I,w28,w1X,wN,w0l,w6A,wQ,wp,w8,w00,wo],_c [r2W,r5,r7,rd,rU,rgE,ra1,r18,ra,rf,r0k,ry,r0c,r6A,r5g,r0,r5R] [3,w1N,w7T,w1U,wgf,w7U,wnC,wnD,w1U,w0T,w0F,w0K,w0r,w03,w0s,w0A,wnE],_c [r2W,r0k,r2,rgF,r5,ra1,r18,rr,rU,r5R,ry,r0c,r6A,r5g,r0,rf] [1,wQ,w1U,w1X,wN,w00,w28,w6r,w3I,wnF,wR,w8,wo,wp,w0l,w00],_c [r2W,r5,r3,r0k,rlT,rd,r18,ra,r5R,ry,ri,r0c,r6A,r5g,r2,r0,r7] [1,wN,w00,wQ,w5v,wT,w28,wT,w6x,wR,w3I,w8,wo,wp,w4B,w0l,wT],_c [r2W,rN,rb,rd,rg,rgE,ra1,r18,ra,rf,r0k,r5,r0c,r6A,r5g,r7,r5R] [3,waV,w0A,w1U,wnG,w7U,wnC,wnD,w1U,w0T,w0F,w1N,w0r,w03,w0s,w7T,wnE],_c [r2W,r0k,ra1,r2,rgF,r5,rN,r18,rg,rr,r5R,rb,r0c,r6A,r5g,rf] [1,wQ,w00,w1U,w1X,wN,w0x,w28,w6A,w6r,wnF,w0l,w8,wo,wp,w00]]
theorem Qf:ucx.ucv 16 C74=true:=by decide +kernel
abbrev C75:List FQ.C:=[_c [r2W,rcg,rf,r0k,r3,r18,ra,rU,r2,r5,ry,r0c,r7W,r2o,rd,r0,r6e] [1,w5v,wnH,wQ,w7J,w28,wT,w3I,wnI,wN,wR,w8,wo,wp,wT,w0l,w6x],_c [r2W,r7,rit,r0k,ri,r2,ris,r18,ra,rd,r5,ry,r0c,r7W,r2o,r0,r6e] [1,wT,w00,wQ,w3I,w4B,wnJ,w28,wT,wT,wN,wR,w8,wo,wp,w0l,w6x],_c [r2W,r7,r3,r0k,ri,r2,r18,ra,riu,r5,ry,r0c,r7W,r2o,rd,r0,r6e] [1,wT,wnJ,wQ,w3I,w4B,w28,wT,w5v,wN,wR,w8,wo,wp,wT,w0l,w6x],_c [r2W,rcg,rN,r18,rb,ra,r5,rg,r2,r3,rf,r0c,r7W,r2o,rd,r0k,r6e] [1,w5v,w0x,w28,w0l,wT,wN,w6A,wnI,w7J,wnH,w8,wo,wp,wT,wQ,w6x]]
theorem Q0f:ucx.ucv 16 C75=true:=by decide +kernel
abbrev C76:List FQ.C:=[_c [r2W,r2,r1c,rf,rj,r20,r1,r01,r0b,r5,rb,r0c,rgK,r9P,ri,r0,r1l] [1,0x5d89f8964b38d7584aa8908a09103e60,0x4e0876c25ce47e5cfb28c36795547800,0xb5dc1698103592c02865fb1a3dbaf3c0,0x5b450c11d274cf794cf052e7f6004a20,wnK,wQ,wnK,0x3b728ef9fa2cb38ab6ccbeb958d6f540,0x1404e4205a160a19aaa8c3500c93620,wR,w8,wo,wp,0x1518d222c2e3d89aa46b65a3935ebfe0,w0x,0x5ece9f8a6a24575cc3b7fcaa961cf9cf],_c [r2W,r2i,r9X,rf,rd,r2,r1,ra,r3,r01,r5,rb,rg,r0c,rgK,r9P,r0,r1l] [5,0x182797a2afe7124bcfe1320574747eb0,w29,w2O,w13,w2P,w1T,w13,w2Q,w29,w0S,w1H,w2R,w1v,w1w,w1x,w2S,w4G],_c [r2W,rd,r2i,rf,r3,r2,r1,ra,r01,r9X,r5,rb,rg,r0c,rgK,r3S,r0,r1l] [5,w13,0x2e03cc8ef6c1ef2444bf829de67b525b,w2O,w2Q,w2P,w1T,w13,w29,w29,w0S,w1H,w2R,w1v,w1w,w1x,w2S,w4G],_c [r2W,rd,rZ,rf,r3,r2,r1,ra,r01,r9X,r5,rb,rg,r0c,r6K,r3S,r0,r1l] [5,w13,w6B,w2O,w2Q,w2P,w1T,w13,w29,w29,w0S,w1H,w2R,w1v,w1w,w1x,w2S,w4G],_c [r2W,r1q,r20,rf,r8z,r33,r01,r0k,r2,ri,rb,r0c,rou,r3S,rj,r0,r8b] [1,wgg,wN,wgh,wgi,w28,wN,wQ,wgj,wgk,wR,w8,wo,wp,wgl,w0x,0xcfe0279aed55b94320f04c6a76065a1],_c [r2W,r1q,r20,rf,r01,r8z,r33,rb,r0k,ri,r2,r0c,r0m,r3S,rj,r0,riv] [1,wgg,wN,wgh,wN,wgi,w28,wR,wQ,wgk,wgj,w8,wo,wp,wgl,w0x,wnL],_c [r2W,r1q,r20,rf,r01,r8z,r33,ri,r0k,r2,rb,r0c,r6K,r3S,rj,r0,r66] [1,wgg,wN,wgh,wN,wgi,w28,wgk,wQ,wgj,wR,w8,wo,wp,wgl,w0x,wnL],_c [r2W,rq,r2,r4b,r1,ra,r3,rf,r5,ri,rb,roi,rm1,r5g,rbl,rd,r0,r1l] [1,w2z,w4F,w2l,wQ,wT,wT,w3H,wN,w00,wR,wnM,wo,wp,w8,wT,w0x,w7S],_c [r2W,r2v,r2,rq,r1,ra,r3,r5,ri,rb,rf,rm1,r5g,roi,rd,r4b,r0,r1l] [1,w8,w4F,w2z,wQ,wT,wT,wN,w00,wR,w3H,wo,wp,w2l,wT,w2l,w0x,wgm],_c [r2W,rq,r2,r1,ra,r3,rf,r5,ri,rb,rh9,rry,r1l,r2o,rd,r4b,r0,res] [1,w2z,w4F,wQ,wT,wT,w3H,wN,w00,wR,wo,w2l,w7S,wp,wT,w2l,w0x,w8],_c [r2W,r2,rq,r1,ra,r3,rf,r5,ri,rb,rh9,rry,r1l,r2o,r2v,rd,r4b,r0] [1,w4F,w2z,wQ,wT,wT,w3H,wN,w00,wR,wo,w2l,wgm,wp,w8,wT,w2l,w0x],_c [r2W,rq,r2,rlU,r1,ra,r9,rf,r5,ri,r4,r1l,r4b,r2o,rbl,rd,r0,raX] [1,w2z,wnN,wnM,wQ,wT,0x4e29874e95a025bb3ae08898bb6aea0,w00,wN,w3H,w2l,w7S,w2l,wp,w8,wT,w0l,wo],_c [r2W,rq,rd,rwo,r18,rbl,ra,ri,rf,r5,r7,rhM,r0k,r4b,r2o,rb,r0,raX] [1,-0x12d9f08634e6cf44c1f705815c853818,waW,0x41f2e3c3b1738b2c627b6cbb68cd3f50,0x2347bace46463bacb88d4203c198a7f1,w8,waW,w00,w00,wN,w4B,0x36c2b1c7f677a01005523f5eb18dae35,wQ,0x3bea792b75b79ef7ac75be4740459a18,wp,wR,w0x,wo],_c [r2W,rb,rq,rr,rf,rlU,r1,r2,r5,rU,r1l,r4b,r2o,rbl,rrz,r0,raX] [1,wR,w6y,w6r,w00,0x26e248b26f8a5bd7968fa4b5e9b4ca5d,wQ,w7I,wN,w00,0x72e5f25d6b84c59fc43304554d26e2cf,wR,wp,w8,w1X,w0x,wo],_c [r2W,r2,rlU,r1,ra,r3,rf,r5,ri,rb,r1l,rq,r2o,r2v,rd,r4b,r0,raX] [1,w4F,w2l,wQ,wT,wT,w3H,wN,w00,wR,wgm,w2z,wp,w8,wT,w2l,w0x,wo],_c [r2W,r5W,r7,rb,r01,rf,rd,r1,ra,r2P,r1l,r16,r5,rh,rxo,r3S,r0,r50] [3,0x13dad9da1ffc9df74805dc2c0baf2f220,0x25446aad0307dc7982ce349e709f70cc0,w0K,w00,w0T,w1U,w0F,w1U,0x9795c481f949c6603670b1e0103cfbe0,0x1278cdf6cbecf07a5cbe153cc4488ee2d,-0xefa9e4add6de7bdeb1d6f91d01166860,w1N,w0r,w03,w0s,waV,w7V],_c [r2W,rf,r16,r7,r2P,rd,r1,ra,ret,r1l,r5,r01,ry,r0c,r6A,r5g,r0,r5R] [3,w0T,waX,0x2ac5acafc0e127d16a8499123fad07940,0x17d2f41f81b7ef0563b682d63da568180,w1U,w0F,w1U,w7W,waY,w1N,w3I,w0K,w0r,w03,w0s,w0A,w7V],_c [r2W,r01,r1l,rU,r2,r5,r1,ra,rd,r0r,r5R,r16,ry,r0c,r6A,r5g,r0,rf] [5,0x2567f375408b0bd929ad911e012540,w4G,0x3705909dc480d75cd4681bfae0e7acd40,w7W,w0S,w1T,w13,w13,-0x125668b4d9b99a395cf1d5b5efad33800,w6B,w6z,w1H,w1v,w1w,w1x,w4E,wnk],_c [r2W,rf,r16,rd,r9c,r1,rlV,r5,r1l,r7,r0d,ry,r0c,r6A,r5g,ra,r0,r5R] [3,w0T,waX,w1U,w7U,w0F,w7W,w1N,waY,w7T,wgf,w0K,w0r,w03,w0s,w1U,w0A,w7V],_c [r2W,rN,r16,rb,r2P,rd,r1,ra,rg,r1l,r5,r7,rf,r0c,r6A,r5g,ret,r5R] [3,waV,waX,w0A,w7U,w1U,w0F,w1U,wnG,waY,w1N,w7T,w0T,w0r,w03,w0s,w7W,w7V],_c [r2W,rf,r16,ra,rd,r3,r2,r1,r01,r5,r1l,rb,rg,rh,r1N,r1j,r0,r9y] [5,w2O,w6z,w13,w13,w2Q,w2P,w1T,w29,w0S,w4G,w1H,w2R,w1v,w1w,w1x,w2S,w6B],_c [r2W,rcS,r16,r5,rU,r83,r1,ra,rr,rcT,r1l,r01,ry,r0c,r7W,r2o,r0,r6e] [1,wnO,wnP,wN,0x49920b8dd05e62ca67e9e83c56607220,waW,wQ,wnQ,0x2c4278d0584254a431d5b50310185a60,wnR,wnS,wnT,wR,w8,wo,wp,w0l,wnU],_c [r2W,ra,rd,r5,riq,r9c,r16,r1,rf,r1l,r7,r0d,ry,r0c,r7W,r2o,r0,r6e] [3,w1U,w1U,w1N,w7W,w7U,waX,w0F,w0T,waY,w7T,wgf,w0K,w0r,w03,w0s,w0A,w7V],_c [r2W,rcS,r16,r5,r2P,r83,r1,ra,rr,rcT,rN,rg,rb,r0c,r7W,r2o,r1l,r6e] [1,wnO,wnP,wN,wnT,waW,wQ,wnQ,0x4e748a68fbdb575fb6cbec6ce933d200,wnR,w0x,w6A,w0l,w8,wo,wp,wnS,wnU],_c [r2W,r14,rH,r7,r20,r3,r4f,r18,rf,r0k,rb,r01,rh,r0m,r2n,r16,r7N] [27,w6s,wnV,wnW,waZ,wnX,wnY,wb0,wnZ,w7R,w6t,wo0,w6u,w6v,w6w,wo1,-0x3923e32a3c6e6ab2e03bce024d594aa8e],_c [r2W,r8h,r7,rak,r3,r16,r18,r0k,res,r4,r9,rf,r0m,r2n,rH,r0,r7N] [3,w3G,w7X,w7Y,w7Z,w80,w4H,w0F,w0r,w0T,w0K,w81,w03,w0s,w6C,w0A,w2y],_c [r2W,rgD,r7,rak,r3,r16,r18,r0k,rf,r4,r9,r8h,r0m,r2n,rH,r0,r7N] [3,w0r,w7X,w7Y,w7Z,w80,w4H,w0F,w81,w0T,w0K,w3G,w03,w0s,w6C,w0A,w2y],_c [r2W,ral,r0k,r2P,r4f,r18,r2,res,rr,r4,r9,r40,r0m,r2n,r16,r0,r7N] [9,wo2,waJ,wo3,wo4,wo5,wo6,waL,wo7,wo8,wo9,woa,waM,waN,wob,waK,woc],_c [r2W,rgD,r0k,r2P,r4f,r18,r2,r40,rr,r4,r9,ral,r0m,r2n,r16,r0,r7N] [9,waL,waJ,wo3,wo4,wo5,wo6,woa,wo7,wo8,wo9,wo2,waM,waN,wob,waK,woc],_c [r2W,r70,r4f,r7,r16,r71,r18,r0k,rf,r3,r4,r9,rh,r0m,r2n,r0,r7N] [3,w1N,w4I,w4J,w4K,w2j,w4L,w0F,w4M,w4N,w0T,w0K,w0r,w03,w0s,w0A,wod],_c [r2W,r70,r0k,r3,r71,rf,r16,r18,r7,r4f,r4,r9,rh,r0m,r2n,r0,r7N] [3,w1N,w0F,w4N,w2j,w4M,w4K,w4L,w4J,w4I,w0T,w0K,w0r,w03,w0s,w0A,wod],_c [r2W,r14,r01,r3,r2,rf,r18,r4f,r0k,r16,rb,rg,r0c,r6D,r3S,r20,r66] [27,w6s,woe,wof,wog,woh,wb0,woi,w7R,woj,w6t,wok,w6u,w6v,w6w,waZ,wgn]]
theorem Qg:ucx.ucv 17 C76=true:=by decide +kernel
abbrev C77:List FQ.C:=[_c [r2W,r8h,r16,r7,rak,r3,r18,r0k,rf,r4,r9,r0c,r6D,r3S,rH,r0,r66] [3,w3G,w80,w7X,w7Y,w7Z,w4H,w0F,w81,w0T,w0K,w0r,w03,w0s,w6C,w0A,w6D],_c [r2W,ral,r2,r0k,r5u,rH,r18,rf,rj,r4,r9,r0c,r6D,r3S,r16,r0,r66] [3,w3G,wgo,w0F,wgp,wgq,w4H,wol,wgr,w0T,w0K,w0r,w03,w0s,wgs,w0A,w6D],_c [r2W,r70,r7,r0k,r16,r71,r18,r3,r4f,r4,r9,r0c,r6D,r3S,rf,r0,r66] [3,w1N,w4J,w0F,w4K,w2j,w4L,w4N,w4I,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E],_c [r2W,r70,r3,r0k,r71,r16,r18,r7,r4f,r4,r9,r0c,r6D,r3S,rf,r0,r66] [3,w1N,w4N,w0F,w2j,w4K,w4L,w4J,w4I,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E],_c [r2W,r14,r01,r3,r2,rf,r18,r0k,r16,r4f,rb,rg,r0c,r6K,r3S,r20,r80] [27,w6s,woe,wof,wog,woh,wb0,w7R,woj,woi,w6t,wok,w6u,w6v,w6w,waZ,wgn],_c [r2W,r8h,r16,rf,rak,r3,r18,r0k,r7,rH,r4,r9,r0c,r6K,r3S,r0,r80] [3,w3G,w80,w81,w7Y,w7Z,w4H,w0F,w7X,w6C,w0T,w0K,w0r,w03,w0s,w0A,w6D],_c [r2W,ral,rf,r0k,r5u,r2,r18,rH,rj,r4,r9,r0c,r6K,r3S,r16,r0,r80] [3,w3G,wol,w0F,wgp,wgo,w4H,wgq,wgr,w0T,w0K,w0r,w03,w0s,wgs,w0A,w6D],_c [r2W,r70,r4f,r3,r16,r71,r18,r7,r0k,r4,r9,r0c,r6K,r3S,rf,r0,r80] [3,w1N,w4I,w4N,w4K,w2j,w4L,w4J,w0F,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E],_c [r2W,r70,r7,r0k,r71,r3,r18,r16,r4f,r4,r9,r0c,r6K,r3S,rf,r0,r80] [3,w1N,w4J,w0F,w2j,w4N,w4L,w4K,w4I,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E],_c [r2W,r01,r16,r3,r0f,r2,rmK,ra,rf,rd,r5,rb,rg,r0c,r1N,r1j,r0,r7O] [5,w29,w6z,w2Q,wom,w2P,w6B,w13,w2O,w13,w0S,w1H,w2R,w1v,w1w,w1x,w2S,won],_c [r2W,rd,r2,r01,r0f,r16,r3,ra,r5,r7O,rf,rb,rg,rh,r1N,r1j,r0,rmL] [5,w13,w2P,w29,wom,w6z,w2Q,w13,w0S,won,w2O,w1H,w2R,w1v,w1w,w1x,w2S,w6B],_c [r2W,r14,r0f,r20,r7,r4f,rH,rf,rb,r3,r7O,r01,r0c,r1N,r1j,r16,ra8] [27,w6s,-0x90a567ab4df59be25c52115a0a11bcfc,waZ,wnW,wnY,wnV,wnZ,w6t,wnX,wb0,wo0,w6u,w6v,w6w,wo1,wgn],_c [r2W,r8h,r7,r0f,r3,r16,rak,r7O,rf,r4,r9,r0c,r1N,r1j,rH,r0,ra8] [3,w3G,w7X,wb1,w7Z,w80,w7Y,w4H,w81,w0T,w0K,w0r,w03,w0s,w6C,w0A,w6D],_c [r2W,ral,r0f,r7O,r5u,re,rf,rH,r2,r4,r9,r0c,r1N,r1j,r16,r0,ra8] [3,w3G,wb1,w4H,wgp,wgr,w6C,wgq,wgo,w0T,w0K,w0r,w03,w0s,wgs,w0A,w6D],_c [r2W,r70,r4f,r7,r16,rf,r71,r0f,r7O,r3,r4,r9,r0c,r1N,r1j,r0,ra8] [3,w1N,w4I,w4J,w4K,w4M,w2j,wb1,w4L,w4N,w0T,w0K,w0r,w03,w0s,w0A,w6E],_c [r2W,r70,r0f,r7O,r3,r16,r7,rf,r71,r4f,r4,r9,r0c,r1N,r1j,r0,ra8] [3,w1N,wb1,w4L,w4N,w4K,w4J,w4M,w2j,w4I,w0T,w0K,w0r,w03,w0s,w0A,w6E],_c [r2W,r01,r1Y,r3,rkH,r2,r16,ra,rf,rd,r5,rb,rg,r0c,r1N,r1j,r0,r7d] [5,w29,0x8edc40769f2b7731bd27f7da820b32c,w2Q,w6B,w2P,w6z,w13,w2O,w13,w0S,w1H,w2R,w1v,w1w,w1x,w2S,-0x12aa7e8ad676291578b335e249b2e51e3],_c [r2W,r5,r1Y,ruG,rd,r4f,rf,r2,ra,r7d,r3,r01,ry,rh,r1N,r1j,r0,riz] [3,w1N,wQ,0xb04da84b3069f608cff63c0affb3fe40,w00,0x3ab8157293b878fefceeda28a090f300,0x57eeb83868542a72a23c99abd2d84740,0x1c93f161baab04449b7bb54ddaee8500,w00,-0x3dd0571778b0d00816eb6331f4c726d5,0xeb05bdbdc4226f07cce51633a044f140,w3I,w0K,w0r,w03,w0s,w0A,-0xc57decf54ae627e8a2eedf315d4ef6e],_c [r2W,r5,r1Y,r2,r01,r16,ruH,ra,rf,r7d,ry,rd,rh,r1N,r1j,ri,r0,riz] [1,wN,w6F,wnB,w2l,-0x30eca88ad8245d1af1612c28042364e0,w2l,wT,w00,-0x28295184be385e39ee7d012a83c7e807,wR,wT,w8,wo,wp,0x1d6246b732bc53ac22a90a01d548aa60,w0l,0xd03965177990463e964d2b947f8a5ce],_c [r2W,rN,r1Y,r2,r01,r3,r16,rH,ra,rb,rd,rg,r5,rh,r1N,r1j,rf,r7d] [1,w0x,w6F,woo,wop,woq,wor,wos,wb2,w0l,wb2,0x678ebdd3cabf77027be1dea10e600e90,wN,w8,wo,wp,wot,w82],_c [r2W,rkI,r7d,r7,r4f,rf,r16,r20,r3,r0k,rH,r01,rb,r0c,r1N,r1j,r0] [3,0x22e1d87cda2ed6377440118cdc53599e,0xaa9281c4b88f2470cbeb36359594c4f7,0x2beb44be99b98ef83d5ff0c31948f40,0x4e3972aea38aa987f1853e5fb9eff200,0x10d0edb59bac6d2d022e71bed2d411100,0x9de1e1b53e73925749573b6143f5c340,w1N,0x54b0a1adb2ea427130febfa8663a8040,w0F,0x4180cc817ac41f029b0ab83ee2dab900,w00,w0K,w0r,w03,w0s,waV],_c [r2W,r01,r16,r3,rH,reP,rf,ra,r2,rd,r5,rb,rg,r0c,r1N,r1j,r0,r0k] [1,wop,wor,woq,wos,w8,wot,wb2,woo,wb2,wN,wR,0x381cf73c6349bcdfef7d398dfeef890,w8,wo,wp,w0x,wou]]
theorem Qq:ucx.ucv 17 C77=true:=by decide +kernel
abbrev C78:List FQ.C:=[_c [r2W,rq,r3,rd,r2,r6P,r1,ra,rf,r01,r5,rb,rg,riw,rm1,r5g,r8E,r0,r1l] [5,wb3,w2Q,w13,w2P,wb4,w1T,w13,w2O,w29,w0S,w1H,w2R,wov,w1w,w1x,w1v,w2S,w4G],_c [r2W,rq,r3,rd,r2,r1,ra,rf,r01,r5,rb,rg,rh9,rix,r1l,r2o,r6P,r0,res] [5,wb3,w2Q,w13,w2P,w1T,w13,w2O,w29,w0S,w1H,w2R,w1w,wb4,w4G,w1x,wb4,w2S,w1v],_c [r2W,rq,r3,rd,r2,rlU,r1,ra,rf,rp,r5,rb,rg,r1l,rDU,r2o,rbl,r0,raX] [5,wb3,w2Q,w13,w2P,wov,w1T,w13,w2O,w29,w0S,w1H,w2R,w4G,wb4,w1x,w1v,w2S,w1w],_c [r2W,rb,rq,r3,r9c,r3n,riy,r18,ri,r2,r8E,r0k,rT,r2o,rrz,r63,r0,raX] [1,0x3b16f28786001467289ad847d7168340,0x58274ddccd005973b214b71f0c7d9098,0x6ae43b39da97dd906107e910a72dacc0,w0S,wN,0x142129675840bb3cb4c610e7d0c49dd,0x1e3f707470360cdd8b5bbdc9cd67807d,w5u,0x126ca320b6466c06b94118d4897344f40,w8,wQ,wna,wp,0xff10d7655441eefcf9a7c925d23b1ac0,0x9b03e9054fb713c87cbdbe1da3ca04c0,0x22f994be6b0fb3f2538d50dab88ebe00,wo],_c [r2W,rq,rx,rd,r2,r6P,r18,ra,rf,r01,r5,rb,r0b,r1n,r0k,rgL,r8E,r0,raX] [7,0x9e8482967df925239066acef40f394d4,0x174ca3649fe12468cb0fd6b04e0443c4c,wow,0x5d9b2bd2fc6962b54f182a2a266bd5144,wox,0x669c4cc200ebc062c3faecaaaf0ecac3,wow,0x3dd57177d0d233d0210c95daf763633cc,0x9059cee1eaffe15647e1e16f9c1dccd4,woy,woz,0x79166aa820b1df2b5953be6b43f0039c,0x1f3484f296afb9a3976947f83ed446b4,woA,woB,wox,woC,woD],_c [r2W,r0b,r2v,r3,rr,rq,r2,r5,ry,r0f,rex,r1n,rew,rT,r0d,r4b,r0,r5H] [1,w1X,w8,w00,w5u,w6y,wnA,wN,wR,wgt,wp,wgu,wo,w03,0xb1fef744d6a2c6e299c8db30a087c14,w2A,w0l,w8],_c [r2W,r2z,r2v,r3,rN,rr,rq,r2,r5,rb,rg,r0f,rex,r8,rew,rT,r4b,r5H] [1,w1X,w8,w00,w0x,w5u,w6y,woE,wN,w0l,w6A,wgt,wp,wgu,wo,w03,w2A,w8],_c [r2W,rd,r2v,r9,rq,ra,r2,rf,r5,r0w,r4,r0f,rex,r0Z,rew,rT,r4b,r0,r5H] [1,wT,w8,wR,w2z,wT,woF,w00,wN,woG,w00,wgt,wp,woH,wo,w03,w2A,w0l,w8],_c [r2W,rd,r2v,r3,rr,r1Y,ra,rf,r5,ry,rq,rex,rhM,rew,rT,r0d,r4b,r0,r7d] [1,wT,w8,wnN,0xa63d7446f77abfacecaec723ba7db900,w6F,wT,0x259b26f0faa698a2c1b6430fc7c2c0,wN,wR,w2z,wp,woI,wo,w03,w3I,0x2f8f43901cb3f3993b67829050dec7c9,w0l,w82],_c [r2W,r2z,r2v,r3,rr,rgG,r5F,r2,r5,ry,rq,r1n,r1Y,rew,rT,rex,r0,r7d] [1,0xceed6fcaed71c11ae60401cdf10baac,w8,w00,w5u,w2A,0x2bac9f576e0d3036bf3532f66893a2e,0x6e4cbcd6ad88b1b58a707a0a11c6052,wN,wR,0x7714db9eb32132543a78971661a1b3c,w00,w6F,wo,w03,wp,w0l,w82],_c [r2W,r2z,r2v,r3,rN,rr,r1Y,r2,r5,rb,rg,rq,rex,r8,rew,rT,r4b,r7d] [1,w1X,w8,w00,w0x,w5u,w6F,woE,wN,w0l,w6A,w6y,wp,wgu,wo,w03,w2A,w82],_c [r2W,rd,r2v,r9,r1Y,ra,r2,rf,r5,r0w,r4,rq,rex,r0Z,rew,rT,r4b,r0,r7d] [1,wT,w8,wR,w6F,wT,woF,w00,wN,woG,w00,w2z,wp,woH,wo,w03,w2A,w0l,w82],_c [r2W,rd,r2v,r2,reP,ra,rf,r5,r1n,rb,rq,rex,r0Z,rew,rT,ri,r4b,r0,r0k] [1,wT,w8,0x7c4e00c8deafdc2dd84288a20b45925b,w8,wT,w00,wN,0x29421438db6fcfa3b34c0031b5ea973b,wR,w2z,wp,0x245f7bc3f215cd47ff9df7a82a33e89b,wo,w03,0x58ff7ba26b5163714ce46d985043e0a,w2A,w0x,wou]]
theorem QE:ucx.ucv 18 C78=true:=by decide +kernel
abbrev C79:List FQ.C:=[_c [r2W,r0k,rq,r2P,r6P,rd,ra,r3,rf,r8,rb,rjS,r2,r5,r8E,rhN,r01,r1I,r0,r5H] [1,wQ,woJ,woK,0xde642f53531240b0916058bef8773c1,wb5,wb5,woL,woM,woN,wR,wo,woO,wN,w8,wp,woP,w03,w0x,woQ],_c [r2W,r0k,rq,r0b,r6P,rd,ra,rx,rf,r8,rb,rm2,r2,r8E,r5,rew,r01,r1I,r0,r5H] [1,wQ,woR,woS,0x6852c5e3ab068695d1d288041fc88fa,wb6,wb6,woT,woU,woV,wR,wp,woW,w8,wN,wo,woX,w2A,w0x,woY],_c [r2W,rq,r2,r4b,rf,ra,r3,r0k,r5,ri,rb,rhN,rhM,rjS,rbl,r1I,rd,rT,r0,r5H] [1,w2z,w4F,woI,w3H,wT,wT,wQ,wN,w00,wR,wp,0x21a9009ae782cf8e32517d0461575408,wo,w8,w03,wT,w2A,w0x,w8]]
theorem Q0m:ucx.ucv 19 C79=true:=by decide +kernel
abbrev C80:List FQ.C:=[_c [r2W,rq,r3,rd,r2,r6P,r01,ra,rf,r0k,r5,rb,rg,rm2,rjR,rh,r8E,rrg,rjL,r0,r5H] [5,wb3,w2Q,w13,w2P,woZ,w29,w13,w2O,w1T,w0S,w1H,w2R,w1x,w1w,0x2ef4adf6ef13817513ca97627c73ce8,woZ,w7K,0x2bb869d88db5b9b0e9bca130e40da756,w2S,0x13395acb4d15548caa705dda2434f050f],_c [r2W,r0k,rq,r4b,rX,r10,rd,ra,r3,rf,r8,rb,rDV,r2,r5,ra2,rox,rp,r6b,r0,r5H] [1,wQ,woJ,w03,woK,w8,wb5,wb5,woL,woM,woN,wR,wo,woO,wN,w8,wp,woP,w2A,w0x,woQ],_c [r2W,r0k,rq,r4b,r0b,r10,rd,ra,rx,rf,r8,rb,rex,r2,ra2,r5,rjR,rp,r6b,r0,r5H] [1,wQ,woR,w2A,woS,w8,wb6,wb6,woT,woU,woV,wR,wp,woW,w8,wN,wo,woX,w03,w0x,woY],_c [r2W,r0k,rq,r1n,r4b,r3,r10,rd,ra,rf,r0Z,rb,rex,r2,r5,rjR,r5Y,rp,ra2,r0,r5H] [1,wQ,0x10e119c4599506de71e61bd3eda9a760,0xd1b63c0f34a615152de2a2b201d2eee,w2A,0x1e1e4ba7ac95cacf0f7f69916bb6e304,w8,wp0,wp0,0x39f5d48430feeaaf6be6ddab8522897c,0x1e27a5a489e5ed9205c9d4f5b3372c54,wR,wp,0x65b7480b1d3f84128ca2f974fa7c6818,wN,wo,w03,0x149f1d8dfcfffb9e9c8dfba23adfaf8c,w8,w0x,w1v],_c [r2W,r0k,rq,r2,r4b,rX,r10,rd,ra,r3,rf,rb,r5,ra2,rjR,rm2,r6b,rp,rbl,r0,r5H] [7,woA,0x12333d9f467d46ba27feabf4eccf500a8,0x2b0e1de08833f19cc70f78e48dcba1c40,wp1,0xc667bc31d51c132de68de0a65e1c9de0,0x5b6d3ef596758c1e9d20d3e73d25b077,wp2,wp2,0xc3ebc9f1310dcaee0e1450af557c2840,0x1a4a11741de032b8751b7a1fb4075cf40,woz,woy,0x1e37ddf99cdd8826ef7f256f9778f965,woD,woB,0x98dc2db2012e28bf9d3a325e6e04ba1,0xcd844b110505a77c7543fb8e31fb5280,wp1,woC,0x1b8027afb54e1b2ffedca5490771f6395]]
theorem Q03:ucx.ucv 20 C80=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG512Psi73psidx403a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG512Psi73psidx403a0n0R
open ProximityPrize.SubmissionBinaryLower.ucx
open ProximityPrize.SubmissionBinaryLower.GPrice73
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem YTF:JRulesB72 .e .psi 32 ⟨0x778504626736a047fb18409aac80,0x778504626736a047fb18409aac80,-0x8e5fa07eeb4976ad30de40c47640,0x253161ccdd4f7223307b7d35f820,0x4ea084ef55d8cce6aa37ee6f5480,-0x73d1e6bc33283f09dab36ba54ca0,-0x18d1509da5386455865157c5c6c0,0,0x7921be2c3a4193c8a6f024d35f4,0xe7a3cd7866507e13b566d74a9940,0x249e4eda13a0523a0f38cb30f40,-0x1ae79a28d850344891f34b54c6e0,-0x2e440c63bd5ba7802adb4424a695,0,0x5b390bdb2538cf4c5d8d1905e85,0,0x5ee665292a0c48918a176c8ca9⟩ 0x275ed829ba37eb37eff2b6eccda 0x15707b3b6ef833abee8899e5b5d:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have u0:=h.q.hr
  have u1:=h.q.hv.1
  have u3:=h.q.hv.2
  have u5:=h.limit
  have u6:=h.q.he.1
  have v2:=hz.hw
  have v5:=h.pay.pos
  have v7:=h.q.hi
  have y8:=h.q.he.2
  have w7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x:0<=max (T-2) 0:=le_max_right _ _
  have v6:T-2<=max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,d3,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=uo5 (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s,b2,c1⟩|⟨a8,s,b2,c1,d7⟩
   ·have jetCostZ:=uo5 (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3,b6⟩|⟨a5,y,b3,b6,c8⟩;obtain j|j:=h.byT74 0;exact p16 Qw 0 j l erz ezr n v7 v5 u1 m d1 c1 b6 x;exact p16 Qw 1 l re erz ezr n v7 v5 v6 un m d1 c1 b6 j;obtain j|j:=h.byT74 0;exact p16 Qw 2 j l erz ezr n v7 v5 u1 m d1 c1 c8 x;exact p16 Qw 3 l re erz ezr n v7 v5 v6 un j m d1 c1 c8
   ·have jetCostZ:=uo5 (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3,b6⟩|⟨a5,y,b3,b6,c8⟩;obtain j|j:=h.byT74 0;exact p16 Qw 4 j l erz ezr n v7 v5 u1 m d1 d7 b6 x;exact p16 Qw 5 l re erz ezr n v7 v5 v6 un j m d1 d7 b6;obtain j|j:=h.byT74 0;exact p16 Qw 6 j l erz ezr n v7 v5 u1 m d1 d7 c8 x;exact p16 Qw 7 l re erz ezr n v7 v5 v6 un j m d1 d7 c8
  ·have mixZ:=ukU (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩|⟨a8,s,b2⟩
   ·have jetCostZ:=ukU (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩|⟨a5,y,b3⟩
    ·rcases h.fix with j|⟨j,b5,b8⟩
     ·rcases h.noGPay with a6|⟨a6,c2⟩|a6
      ·rcases h.ucJ with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩
       ·exact vd1 Qv 0 j b1
       ·exact p17 Q0 0 u1 h.so u5 u3 n h.b0 b7 v5 j ut t m s a6 y x l
       ·rcases h.ucM with o|o|o|o|⟨o,c4⟩|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 0 o b7;exact p17 Q0 1 c0 ezr u1 erz n v2 c3 j un t m s o y x l;exact p17 Q0 2 o erz u3 n v2 u6 u0 j ut t m s u5 y x l;exact p17 Q0 3 u5 u3 u1 n ezr erz c4 j u0 t m s u6 y x l;exact p17 Q0 4 o u3 u1 ezr erz n u6 c3 j ut t m s y x l;exact p17 Q0 5 o u1 ezr u5 n u6 erz j un t m s u3 y x l;exact p17 Q0 6 o u1 ezr u5 n u6 erz j un t m s u3 y x l
       ·rcases h.zero66 with o|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 1 b7 o;rcases h.ucM with d|d|d|d|⟨d,c6⟩|d|d|d;exact vd1 Qv 1 d j;exact vd3 Qj 1 b7 d;exact p17 Q0 7 c0 u0 j n ezr erz un a6 u1 t m s d y x l;exact p17 Q0 8 d v2 u5 u0 ut n u3 erz j t m s u6 y x l;exact p17 Q0 9 u5 c6 u3 u6 n erz u1 j ut t m s u0 y x l;exact p17 Q0 10 d u6 c0 u0 n erz u1 j ut t m s u3 y x l;exact p17 Q0 11 d u6 u1 u0 n erz u5 j ut t m s u3 y x l;exact p17 Q0 12 d u6 u5 u0 n erz u1 j ut t m s u3 y x l;exact p17 Q0 13 c0 o ez a6 n u3 c3 j ut t m s erz y x l
       ·exact p17 Q0 14 c0 u3 ez u1 n erz c3 j ut t m s u0 y x l
       ·rcases h.zero66 with o|o|o|o
        ·exact vd1 Qv 1 o j
        ·exact vd3 Qj 1 b7 o
        ·rcases h.vCases with d|⟨d,c6,d9,e4,e5,g0⟩
         ·rcases h.ufO b1 b7 with ⟨b9,alignedPay⟩|⟨⟨b9,e1⟩,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩;rcases alignedPay with c5|c5;exact p17 Q0 15 c0 erz re c5 n ezr d a6 j t m s u0 y x l;exact p17 Q0 16 u5 c5 u6 u1 n j u0 erz ut t m s u3 y x l;rcases alignedPay with c5|⟨c5,e8⟩;exact p17 Q0 17 c0 c5 a6 erz u1 n ezr j un t m s u0 y x l;exact p17 Q0 18 erz u3 u5 u6 n ezr e8 j u1 t m s u0 y x l;exact p17 Q0 19 c0 b9 ez v2 n erz u3 u0 j ut t m s y x l;rcases alignedPay with c5|c5;exact p17 Q0 20 c0 erz u1 u0 n ezr a6 j un t m s c5 y x l;exact p17 Q0 21 c5 v2 ez u3 n erz u5 u0 j ut t m s y x l;rcases alignedPay with c5|c5;exact p17 Q0 22 c0 erz j un n u1 a6 ezr u0 t m s c5 y x l;exact p17 Q0 23 c5 v2 u3 n erz u5 u0 j ut t m s ez y x l
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact vd7 Q0o 0 vw u6 a6 d vr c3 u3 l
        ·exact p17 Q0 24 c0 ez u3 a6 n c3 o erz j ut t m s y x l
       ·rcases h.zero66 with o|o|o|o
        ·exact vd1 Qv 1 o j
        ·exact vd3 Qj 1 b7 o
        ·rcases h.vCases with d|⟨d,c6,d9,e4,e5,g0⟩
         ·rcases h.ufO b1 b7 with ⟨b9,alignedPay⟩|⟨⟨b9,e1⟩,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩;rcases alignedPay with c5|c5;exact p17 Q0 25 c0 erz c5 d n j re a6 ezr t m s u0 y x l;exact p17 Q0 26 u5 c5 ut n j u0 erz u1 u6 t m s u3 y x l;rcases alignedPay with c5|⟨c5,e8⟩;exact p17 Q0 27 c0 erz u0 re n ezr a6 j un t m s c5 y x l;exact p17 Q0 28 e8 u0 u5 u6 n ezr u3 j u1 t m s erz y x l;exact p17 Q0 29 c0 b9 ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with c5|c5;exact p17 Q0 30 c0 erz u1 u0 n ezr a6 j un t m s c5 y x l;exact p17 Q0 31 u5 c5 ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with c5|c5;exact p17 Q0 30 c0 erz u1 u0 n ezr a6 j un t m s c5 y x l;exact p17 Q1 0 u5 c5 ez n erz u3 u0 j ut t m s v2 y x l
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact vd7 Q0o 1 u6 a6 d vr vw c3 u3 l
        ·exact p17 Q1 1 c0 ez u3 a6 n erz o c3 j ut t m s y x l
      ·exact vd1 Qv 0 j a6
      ·rcases h.ucJ with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩;exact vd1 Qv 0 j b1;exact p17 Q1 2 a6 u5 ez ezr j n b7 un y8 t m s v7 y x l;rcases h.ucM with o|o|o|o|⟨o,c4⟩|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 1 b7 o;exact p17 Q0 1 c0 ezr u1 erz n v2 c3 j un t m s o y x l;exact p17 Q0 2 o erz u3 n v2 u6 u0 j ut t m s u5 y x l;exact p17 Q1 3 o un erz n ezr u5 u3 j u0 t m s u1 y x l;exact p17 Q0 4 o u3 u1 ezr erz n u6 c3 j ut t m s y x l;exact p17 Q1 4 o u0 j n u6 erz u1 ezr u3 t m s u5 y x l;exact p17 Q1 5 o j ezr u5 u3 n u6 erz u0 t m s u1 y x l;rcases h.zero66 with o|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 1 b7 o;rcases h.ucM with d|d|d|d|⟨d,c6⟩|d|d|d;exact vd1 Qv 1 d j;exact vd3 Qj 1 b7 d;rcases h.zero67 with b9|b9|b9|⟨b9,e1⟩|b9|b9|b9;exact vd1 Qv 1 b9 j;exact vd3 Qj 0 b9 b7;exact p17 Q1 6 c0 u0 u6 erz n ezr b9 j u1 t m s d y x l;exact p17 Q1 7 c0 e1 u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 8 c0 b9 u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 9 b9 u0 u6 erz n ezr c0 j u1 t m s d y x l;exact p17 Q1 10 b9 u6 c0 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 11 d erz u0 ez n u6 u1 j ut t m s u5 y x l;exact p17 Q1 12 u5 c6 erz ez n u6 u0 u1 j t m s ut y x l;exact p17 Q1 13 d erz u6 c0 n u1 u3 ezr j t m s u0 y x l;exact p17 Q1 14 d erz u6 u3 n ut u5 u1 j t m s u0 y x l;exact p17 Q1 15 d u6 u5 erz n ut u3 u1 j t m s u0 y x l;exact p17 Q1 16 c0 o ez erz n v7 j y8 re t m s ezr y x l;exact p17 Q0 14 c0 u3 ez u1 n erz c3 j ut t m s u0 y x l;rcases h.ufO b1 b7 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Q1 17 c0 v2 ut u6 n o u0 j erz t m s d y x l;exact p17 Q1 18 u5 d u1 u6 n u3 u0 erz j ut t m s y x l;rcases alignedPay with d|⟨d,c6⟩;exact p17 Q1 19 d c4 u0 o erz n ezr j u1 t m s u6 y x l;exact p17 Q1 20 u3 c6 u5 u0 erz n ezr j u1 t m s u6 y x l;exact p17 Q0 19 c0 o ez v2 n erz u3 u0 j ut t m s y x l;rcases alignedPay with d|d;exact p17 Q1 21 c0 o u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q0 21 d v2 ez u3 n erz u5 u0 j ut t m s y x l;rcases alignedPay with d|d;exact p17 Q1 22 c0 o j u1 n u6 erz ezr u0 t m s d y x l;exact p17 Q0 23 d v2 u3 n erz u5 u0 j ut t m s ez y x l;rcases h.ufO b1 b7 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Q1 23 c0 v2 ut u6 n o u0 j erz t m s d y x l;exact p17 Q1 18 u5 d u1 u6 n u3 u0 erz j ut t m s y x l;rcases alignedPay with d|⟨d,c6⟩;exact p17 Q1 24 c0 c4 u0 u6 n ezr erz j u1 t m s d y x l;exact p17 Q1 25 c6 u5 u0 u6 n ezr erz j u1 t m s u3 y x l;exact p17 Q0 29 c0 o ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with d|d;exact p17 Q1 26 c0 o u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q0 31 u5 d ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with d|d;exact p17 Q1 27 c0 o u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 0 u5 d ez n erz u3 u0 j ut t m s v2 y x l
     ·exact p17 Q1 28 b8 v2 re az ez n v6 ezr v5 erz un t m s y l
    ·rcases h.fix with j|⟨j,b5,b8⟩;rcases h.noGPay with a6|⟨a6,c2⟩|a6;rcases h.ucJ with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩;exact vd1 Qv 0 j b1;exact p17 Q1 29 u1 h.so u5 u3 n h.b0 b7 v5 j ut t m s a6 b3 x l;exact p17 Q1 30 erz u1 u3 n v2 u0 j ut c0 t m s u5 b3 x l;exact p17 Q1 31 a6 u1 n ezr erz ez j un c0 t m s u5 b3 x l;exact p17 Q5 0 u3 ez u1 n erz c3 j ut c0 t m s u0 b3 x l;exact p17 Q5 1 u5 ez a6 n ezr j erz u1 un c0 t m s b3 x l;exact p17 Q5 2 ez u5 u1 n ezr a6 erz j c0 t m s un b3 x l;exact vd1 Qv 0 j a6;rcases h.ucJ with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩;exact vd1 Qv 0 j b1;exact p17 Q5 3 u5 ez ezr j n b7 un y8 a6 t m s v7 b3 x l;exact p17 Q1 30 erz u1 u3 n v2 u0 j ut c0 t m s u5 b3 x l;exact p17 Q5 4 y8 ez erz n u1 j ezr un c0 t m s u5 b3 x l;exact p17 Q5 0 u3 ez u1 n erz c3 j ut c0 t m s u0 b3 x l;exact p17 Q5 5 a6 ez u1 n erz ezr j re c0 t m s u5 b3 x l;exact p17 Q5 6 a6 ez u1 n ezr erz j un c0 t m s u5 b3 x l;exact p17 Q5 7 v2 re az ez n v6 ezr v5 erz un b8 t m s b3 l
   ·have jetCostZ:=ukU (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩|⟨a5,y,b3⟩;rcases h.fix with j|⟨j,b5,b8⟩;exact p17 Q5 8 u0 ut erz w7 n av re j u1 v5 t m b2 y x l;exact p17 Q5 9 v2 re az ez n v6 ezr v5 erz un b8 t m b2 y l;exact p17 Q5 10 u0 ezr erz w7 n av re v6 u1 v5 t m b2 b3 x l
  ·have mixZ:=uih (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩
   ·have jetCostZ:=uih (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩
    ·rcases h.noGPay with j|⟨j,b5⟩|j;exact p17 Q5 11 u1 ez az v2 n j u3 v5 um v6 t m s y x l;exact p17 Q5 12 b5 v2 ez az u0 n erz u1 v6 ezr t m s y w7 l;rcases h.fix with a6|⟨a6,c2,d0⟩;exact p17 Q5 13 j u0 ez az v2 n erz u1 a6 ut t m s y x l;exact p17 Q5 14 d0 v2 ez az u0 n erz u3 v6 t m s ezr y j l
  ·have mixZ:=uiS (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩
   ·have jetCostZ:=uiS (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩
    ·exact p16 Qw 8 rb v2 ez ezr n uv erz um v6 t m s y x l
  ·have mixZ:=ums (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s,b2⟩|⟨a8,s,b2⟩|⟨a8,s⟩
   ·have jetCostZ:=ums (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3⟩|⟨a5,y,b3⟩|⟨a5,y⟩
    ·rcases h.vCases with j|⟨j,b5,b8,b4,d6,g2⟩
     ·obtain a6|a6:=h.byR74 3;exact vd6 Q0i 0 a6 u1 kwz ez l;rcases h.uCases with b1|⟨b1,b7,c3,c0,d4⟩;obtain o|o:=h.byT74 0;exact p16 Qw 9 b1 a6 j n h.b0 h.so v7 v5 o t m b2 y8 b3 x a8;exact p16 Qw 10 un a6 j n h.b0 o v7 v5 v6 h.so t m b2 y8 b3 a8;rcases h.fix with o|⟨o,c4,c9⟩;exact vd1 Qv 1 b7 o;exact p17 Q5 15 v6 c3 a6 n d4 c9 v5 j ez t m b2 um b3 y8 l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact p16 Qw 11 kz ez v7 n kwz v5 uv d6 t m b2 j b3 x l
    ·exact p16 Qw 12 kz kwz ez n v7 uk v5 v6 t m b2 uv b3 x l
    ·exact vd3 Qj 2 a8 a5
   ·have jetCostZ:=ums (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3⟩|⟨a5,y,b3⟩|⟨a5,y⟩;exact p16 Qw 13 kz kwz ez n v7 uk v5 v6 t m b2 uv b3 x l;exact p16 Qw 14 kz kwz ez n v7 uk v5 v6 t m b2 uv b3 x l;exact vd3 Qj 2 a8 a5
   ·have jetCostZ:=ums (by decide) l jetCost
    try simp only[urn,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3⟩|⟨a5,y,b3⟩|⟨a5,y⟩;exact vd3 Qj 2 a5 a8;exact vd3 Qj 2 a5 a8;exact p16 Qw 15 ez kwz n v7 uk v5 uv v6 t m s kz y x a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hL
  have d:=h.q.hi
  have u0:=h.q.he.1
  have u1:=h.q.hc
  have u2:=h.pay.pos
  have u4:=h.q.hv.1
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,aj,lf⟩:=h.outside hg hw hf
  have t:0<=max (T-2) 0:=le_max_right _ _
  have x:T-2<=max (T-2) 0:=le_max_left _ _
  simp only[urn,eSpec] at jetCost
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,y⟩|⟨m,y⟩|⟨m,y,d3⟩|⟨m,y,d3⟩|⟨m,y⟩;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with s|s;exact p17 Q5 16 d s ie u0 h.so u1 h.b0 u2 uk x o y l um jetCost t hg;exact p18 Qa 0 m s d h.so h.q.ha u1 h.b0 u0 u4 u2 av x o y l jetCost t hg;rcases hf with s|s;exact p17 Q5 17 h.so j ie u4 u1 h.b0 s u2 uv x o y n u0 jetCost t hg;exact p18 Qa 1 h.so m u4 u0 d u1 h.b0 av s u2 x un o y n jetCost t hg;exact vd3 Qj 3 m j;exact vd3 Qj 4 m j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 5 m j;rcases hf with s|s;exact p17 Q5 18 h.so m u4 u1 h.b0 ie s u2 uv x o y n u0 jetCost t hg;exact p18 Qa 2 h.so m u4 u0 d u1 h.b0 av s u2 x un o y n jetCost t hg;exact vd3 Qj 6 m j;exact vd3 Qj 7 m j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 8 j m;exact vd3 Qj 9 l m;rcases hf with s|s;exact p17 Q5 19 u2 h.so s ie u4 u1 h.b0 hg uv x l d3 n u0 jetCost t m;exact p18 Qa 3 u2 h.so s u4 u0 d u1 h.b0 av hg un x l d3 n jetCost t j;exact p18 Qa 4 hw u5 ie aj gr uv cm d av x o d3 l um jetCost t j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 10 j m;exact vd3 Qj 11 l m;exact vd3 Qj 12 j m;exact p18 Qa 5 hw u5 ie uv aj gr x cm av d o d3 l um jetCost t m;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 13 j m;exact vd3 Qj 14 l m;exact vd3 Qj 15 j m;exact p18 Qa 6 hw u5 ie uv aj gr av cm d x o y l um jetCost t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.he.1
  have o:=h.q.hi
  have u0:=h.q.hr
  have u1:=h.q.hv.1
  have u3:=h.q.ha
  have u5:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=u0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have m:0<=max (T-2) 0:=le_max_right _ _
  have n:T-2<=max (T-2) 0:=le_max_left _ _
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,urn,eSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d,a1⟩:=mixCell
    obtain ⟨l,a3⟩:=jetCell
    rcases nu with j|j;exact p19 Q06 0 hk x h.so u3 j u5 h.b0 o u1 s av n l wax1 a1 a3 lmu m hg;exact p18 Qa 7 h.so hk u1 j u5 h.b0 ie s uv n l wax1 a1 x a3 lmu m hg
   ·obtain ⟨d,a1,b2,c1⟩:=mixCell
    obtain ⟨l,a3,b3,b6⟩:=jetCell
    rcases nu with j|j;exact p19 Q06 1 hk x h.so u3 j u5 h.b0 o u1 s av n wax3 l hg c1 b6 m wax1;exact p18 Qa 8 h.so hk u1 j u5 h.b0 ie s uv n wax3 l hg c1 x b6 m wax1
   ·obtain ⟨d,a1,b2,c1⟩:=mixCell
    obtain ⟨l,a3,b3,b6⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Q06 2 hk x h.so u3 l u5 h.b0 o u1 s av n hg j c1 b6 lmu m wax3
    ·have a6:=j
     have b1:=j
     obtain a4|a4:=step53 k 5;exact p18 Qa 9 hk ie h.so wax0 u5 a4 lmu s um n hg j c1 h.b0 u1 b6 m wax3;exact p18 Qa 10 a4 hk o wax0 u5 ie s uv n hg j c1 lmu x b6 m wax3
   ·obtain ⟨d,a1,b2⟩:=mixCell
    obtain ⟨l,a3,b3⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Q06 3 hk x h.so ie j u5 h.b0 o un s av n b3 cm b2 u0 lmu m wax2
    ·have a6:=j
     have b1:=j
     obtain a4|a4:=h.byT74 0;exact p17 Q5 20 h.so x o g0x0 hk h.b0 ie s a4 b3 cm b2 wax0 ur u0 m wax2;exact p17 Q5 21 hk h.q.hs x a4 o g0x0 un ie s n b3 cm b2 wax0 rv wax2
  ·obtain ⟨N,am,a7,xmu3,nuq3,ak,eqn3⟩:=jetCost
   obtain ⟨R,al,ab,xmu2,nuq2,ai,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=ai (by omega)
   simp only[ubq,psiSpec] at y2
   have y3:=ak (by omega)
   simp only[urn,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain d|d:=am;obtain l|l:=al;rcases nu with j|j;exact p21 QR 0 hk x h.so u3 d u1 h.b0 o cm s av n y2 y hL a7 j y3 l m g0x0;exact p21 QR 1 cm hk o j u3 d h.so h.b0 x u1 n y u0 a7 s y2 av y3 l m g0x0;rcases nu with j|j;exact p21 QR 2 cm hk o l u3 d h.so h.b0 x un n y2 a7 u0 y s av y3 j m g0x0;exact p21 QR 3 cm hk o l ie d h.so h.b0 x un n y2 u0 y s j av y3 a7 m g0x0;obtain l|l:=al;rcases nu with j|j;exact p21 QR 4 cm hk o d u3 l h.so h.b0 x u1 a7 n ab y y2 j av y3 s m g0x0;exact p21 QR 5 cm hk o u3 l h.so h.b0 x u1 n y u0 ab s y2 av y3 j m g0x0;rcases nu with j|j;exact p21 QR 6 cm hk o u3 j h.so h.b0 x un n y2 lmu u0 y s av y3 l m g0x0;rcases h.bucket hg with a6|⟨a6,c2⟩|⟨a6,c2⟩|⟨a6,c2⟩;exact vd1 Qv 2 a6 g0x0;exact p20 Q0j 0 h.so x o d ie hk h.b0 c2 s n y2 ur y a7 j u0 y3 l m g0x0;exact p20 Q0j 1 h.so c2 o d x hk h.b0 ie s n y2 ur y a7 j u0 y3 l m a6;exact p20 Q0j 2 h.so x o c2 d hk h.b0 ie s n y2 ur y a7 j u0 y3 l m a6
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have t:=h.q.hv.1
  have o:=h.q.hi
  have d:=h.pay.pos
  have u0:=h.q.hL
  have u2:=h.q.he.1
  have v2:=h.q.ha
  have v4:=h.q.hv.2
  have v5:=h.q.hp
  have v8:=high.w2
  have v9:=h.q.hc
  have y5:=h.q.he.2
  have w7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n:0<=max (T-2) 0:=le_max_right _ _
  have u7:T-2<=max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,ap,ao,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=unV (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[urn,eSpec,ubq,psiSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q07 0 hw l h.b0 v4 t h.so v2 wax0 hg
   ·exact vd8 Q07 1 t hw v4 v2 h.so h.b0 wax0 l hg
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    exact p18 Qa 11 hw l u7 t v2 h.so v9 h.b0 av hg ie d wax1 wax2 b2 b3 n wax0
   ·obtain ⟨a8,a1⟩:=mixCell
    obtain ⟨a5,a3⟩:=jetCell
    obtain j|j:=h.byT74 0;obtain x|x:=ubS v5 (by decide) 14;obtain m|m:=step53 r 28;exact vd8 Q07 2 h.so l t v2 m h.b0 v4 hg wax0;exact p18 Qa 12 hg d j av m v9 h.b0 wax0 x h.so l t u0 wax1 a1 a3 n la;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;exact p17 Q5 22 x m u2 o cm g0x0 h.b0 wax0 d j u0 wax1 a1 h.so a3 n ie;obtain s|s:=step53 r 30;exact vd9 QO 0 hg h.so l x c3 ie h.b0 s t wax0;obtain a9|a9:=ubS v5 (by decide) 15;exact p17 Q5 23 o s j cm uv g0x0 h.b0 wax0 h.so d t u0 wax1 a1 a9 a3 n;exact p17 Q5 24 o a9 u2 j h.so cm g0x0 h.b0 wax0 uv t u0 wax1 a1 d a3 n;obtain x|x:=ubS v5 (by decide) 14;obtain m|m:=step53 r 28;exact vd8 Q07 3 l v4 v2 m h.b0 hg h.so t wax0;exact p18 Qa 13 hg d un av j v9 h.b0 wax0 u7 v4 l m u0 wax1 a1 a3 x la;exact p17 Q5 25 j u2 un o g0x0 u7 h.b0 wax0 d x u0 wax1 a1 h.so a3 cm ie
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    obtain ⟨a5,a3,b3,b6⟩:=jetCell
    obtain j|j:=h.byT74 0;obtain x|x:=step53 r 25;exact p18 Qa 14 x l h.b0 t v2 v9 h.so d hg ie av j wax1 wax3 c1 b6 n wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;obtain s|s:=step53 k 19;exact p17 Q5 26 d t h.so m s x g0x0 h.b0 ie cm j wax1 wax3 c1 b6 n wax0;exact p18 Qa 15 ie u2 s j o av v9 hg d l m wax1 wax3 c1 b6 n wax0;obtain s|s:=step53 r 27;exact p18 Qa 16 h.so wax0 um c3 v9 ie t hg h.b0 l j wax1 wax3 c1 d b6 n s;exact p17 Q5 27 s ie um d o g0x0 h.b0 u2 h.so cm j wax1 wax3 c1 b6 n wax0;obtain x|x:=step53 r 25;exact p18 Qa 17 u7 l h.b0 t v2 j v9 h.so d hg ie un wax1 wax3 c1 b6 x wax0;obtain m|m:=step53 k 19;exact p17 Q5 28 j u7 h.so un m x g0x0 h.b0 ie cm d wax1 wax3 c1 b6 t wax0;exact p18 Qa 18 ie u2 m un u7 av v9 hg j l d wax1 wax3 c1 b6 o wax0
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    obtain j|j:=h.byT74 0;obtain x|x:=step53 r 22;obtain m|m:=ubS v5 (by decide) 10;exact vd9 QO 1 v4 t m v2 l y5 h.b0 hg h.so wax0;exact vd9 QO 2 ie l t x v2 h.so h.b0 hg m wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;obtain s|s:=ubS v5 (by decide) 11;rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩;exact p17 Q5 29 o d h.so cm g0x0 h.b0 a9 s x m j u0 wax2 b2 b3 n wax0;exact vd6 Q0i 1 l e4 c6 y5 s hg wax0;obtain a9|a9:=step53 k 21;exact p17 Q5 30 cm m d ie g0x0 h.so s h.b0 a9 j u0 wax2 b2 t b3 n wax0;exact p17 Q5 31 ie u2 a9 d o g0x0 s cm j u0 wax2 b2 m b3 n wax0;obtain s|s:=step53 k 21;obtain a9|a9:=step53 e 0;exact vd9 QO 3 l a9 s t h.so h.b0 hg c3 ie wax0;obtain b9|b9:=ubS v5 (by decide) 11;exact vd9 QO 4 l y5 t b9 h.b0 h.so hg c3 v4 wax0;exact p17 Q08 0 cm s um b9 g0x0 h.so a9 t d h.b0 j u0 wax2 b2 b3 n wax0;rcases h.fix with a9|⟨a9,c6,d9⟩;exact vd1 Qv 1 b7 a9;obtain b9|b9:=step53 r 24;exact vd5 Q0v 0 l b9 s c3 hg wax0;obtain c5|c5:=ubS v5 (by decide) 12;exact p18 Qa 19 d9 l j u7 cm g0x0 b9 s uv c5 o u0 wax2 b2 c6 b3 wax0;exact p18 Qa 20 d9 l u7 j c5 ie g0x0 o uv s u0 wax2 b2 cm b3 u2 wax0;obtain x|x:=step53 r 22;obtain m|m:=ubS v5 (by decide) 10;exact vd9 QO 5 m v2 l y5 h.b0 hg h.so v4 t wax0;exact vd9 QO 6 l t v2 h.so h.b0 hg m ie x wax0;obtain m|m:=ubS v5 (by decide) 11;rcases h.vCases with s|⟨s,c4,c9,d2,d5,e2⟩;exact p17 Q08 1 j d h.so u7 g0x0 h.b0 s m x un o u0 wax2 b2 b3 cm wax0;exact vd2 Q0w 0 j d5 un;obtain s|s:=step53 k 21;exact p17 Q08 2 u7 un d j g0x0 h.so m h.b0 s ie u0 wax2 b2 t b3 cm wax0;exact p17 Q08 3 j u2 d o g0x0 m un u7 ie u0 wax2 b2 s b3 cm wax0
   ·obtain ⟨a8,a1,b2,_⟩:=mixCell
    obtain ⟨a5,a3,b3,_⟩:=jetCell
    rcases h.ubv high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qa 21 b5 o w7 v2 lm g0x0 ie u7 u2 cm av wax1 wax2 b2 b3 l wax0;obtain x|x:=ubS v5 (by decide) 10;exact p18 Qa 22 b4 av lm b5 x l v9 v4 y5 j un wax1 wax2 b2 b3 n wax0;obtain m|m:=step53 p 79;rcases h.vCases with s|⟨s,c4,c9,d2,d5,e2⟩;exact p18 Qa 23 b4 l s m x g0x0 cm ie j ut wax1 wax2 b2 b5 b3 n wax0;exact vd9 QO 7 b4 m v8 s l g0x0 v4 c4 wax0;exact p18 Qa 24 u2 l o x g0x0 cm m ie j ut wax1 wax2 b2 b5 b3 n wax0;rcases h.vCases with x|⟨x,c2,d0,c7,d8,e0⟩;exact p18 Qa 25 b4 l cm v2 g0x0 o b5 lm j ut wax1 wax2 b2 x b3 n wax0;exact vd6 Q0i 2 v8 o x y5 b8 c2;exact p18 Qa 26 b4 t b5 l ie g0x0 lm cm u2 j ut wax1 wax2 b2 b3 n wax0;exact p18 Qa 27 b4 t cm u2 l g0x0 ie b5 lm j ut wax1 wax2 b2 b3 n wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     rcases h.ubv high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qa 28 b5 o u2 w7 ie g0x0 lm cm v2 u7 av u0 y7 a1 a3 l wax0;exact p18 Qa 29 b4 o l u2 b5 g0x0 cm t j ut u0 y7 a1 v8 a3 n wax0;exact p18 Qa 30 b4 o cm high.w5 v8 g0x0 ie lm j ut u0 y7 a1 l a3 n wax0;exact p18 Qa 31 b4 t cm l ie b5 g0x0 u2 lm j ut u0 y7 a1 a3 n wax0;exact p18 QC 0 b4 cm u2 b5 l g0x0 t lm j ut u0 y7 a1 ie a3 n wax0
    ·obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     exact p18 QC 1 ge8 w7 l lm o ie g0x0 u2 cm v8 av u7 u0 wax1 a1 a3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,eSpec] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases ap g0x0 with a8|⟨a8,a1⟩|a8;exact p18 QC 2 t l u2 g0x1 v2 a8 h.b0 o h.so d av u7 u0 y y2 y3 n g0x0;exact p18 QC 3 h.so o av g0x1 l u2 h.b0 d g0x0 t u7 un a1 y y2 y3 n a8;rcases h.fix with a5|⟨a5,a3,b3⟩;rcases h.ubv high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact vd1 Qv 1 j a5;exact p18 QC 4 b4 av u2 g0x1 l o g0x0 ie lm a5 ut u0 y y2 y3 n a8;exact p18 QC 5 b4 g0x1 g0x0 lm v8 l b5 d a5 ut u0 y y2 o y3 n a8;exact p18 QC 6 b4 t g0x0 u2 ie lm g0x1 l a5 ut u0 y y2 b5 y3 n a8;exact p18 QC 7 b4 g0x1 l g0x0 lm t ie b5 u2 a5 ut u0 y y2 y3 n a8;exact p18 QC 8 b3 g0x1 u2 g0x0 o lm v8 ie u7 d l av u0 y y2 y3 a8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,eSpec] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases ao g0x0 with a8|⟨a8,a1,b2⟩|a8;exact p18 QC 9 t g0x1 u2 a8 v2 l h.b0 o h.so d av u7 u0 y y2 y3 n g0x0;obtain a5|a5:=h.byT74 0;exact p18 QC 10 d g0x1 o av u2 l v8 h.b0 t g0x0 a5 h.so a1 y y2 y3 n a8;exact p18 QC 11 a5 g0x1 o av u2 l v8 h.b0 u7 h.so un d a1 y y2 y3 t g0x0;exact p18 QC 12 a8 g0x0 o lm l ie w7 u2 cm v8 av u7 u0 y y2 y3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,eSpec] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact p18 QC 13 o l u2 v2 g0x1 lm h.b0 ie h.so d av u7 u0 y y2 y3 n cm
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem YTY:JRulesB72 .z .psi 64 ⟨0x7f0348ac376a21c37614d5463ec71ec0,0x7f0348ac376a21c37614d5463ec71ec0,-0xcd77d315334579232ce0c1b327faf0c0,0x1068b1189f2854fa1a860369131b8828,0x64fb01d0b6886eaa96f4770d2405fc18,-0x7563b2e955b0c3a4b17a7a7637218440,-0xce6e1a4d8f3b92c1b8e2fd0332c8f98,0,0x55b759e0c5e6e11dd7e4c7e98139eb4,0xcd77d315334579232ce0c1b327faf0c0,0x3c3389c65cd6e69fab9ed2a57aa7340,-0x2c0a1015eeca5abf3db3239e786cb640,-0x3d424dfa4fa4a55d32998a24948bf631,0,0x527c7637f3ffee7a7237ee88eb7ebe3,0,0x7476fe3e7acdd5e7533887e66c345d⟩ 0x45f3dc8daf89291b0f94351b067c3ef 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.hL
  have o:=h.q.he.1
  have d:=h.q.hr
  have u1:=h.q.hv.2
  have u3:=h.limit
  have u6:=h.q.hi
  have u7:=h.q.hv.1
  have v1:=hz.hw
  have y1:=h.pay.pos
  have w1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t:0<=max (T-2) 0:=le_max_right _ _
  have u9:T-2<=max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,d3,d1⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·have mixZ:=uo5 (by decide) j mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m,b2,c1⟩|⟨a8,m,b2,c1,d7⟩;obtain a5|a5:=h.byT74 0;exact p15 QQ 0 j u6 erz u7 n ezr y1 a5 l d1 c1 t;exact p15 QQ 1 j re erz ezr n u6 y1 u9 un l d1 c1 a5;obtain a5|a5:=h.byT74 0;exact p15 QQ 2 j u6 erz u7 n ezr y1 a5 l d1 d7 t;exact p15 QQ 3 j re erz ezr n u6 y1 u9 un a5 l d1 d7
  ·have mixZ:=ukU (by decide) j mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m⟩|⟨a8,m,b2⟩
   ·rcases h.noGPay with a5|⟨a5,a3⟩|a5
    ·exact p16 Q3 0 u7 ez az v1 n a5 u1 y1 um u9 x l m t j
    ·exact p16 Q3 1 a3 v1 ez az d n erz u1 u9 ezr x l m w1 j
    ·rcases h.fix with s|⟨s,b5,b8⟩
     ·rcases h.ucJ with ⟨a6,c2⟩|⟨a6,c2⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩
      ·exact vd1 QL 0 a6 s
      ·exact p16 Q3 2 a5 u3 ez ezr s n c2 un o x l m u6 t j
      ·rcases h.ucM with b1|b1|b1|b1|⟨b1,b7⟩|b1|b1|b1;exact vd1 QL 0 b1 s;exact vd3 QB 0 b1 c2;exact p16 Q3 3 c7 ezr o erz n v1 d0 s un x l m b1 t j;exact p16 Q3 4 b1 erz u1 n v1 d o s ut x l m u3 t j;exact p16 Q3 5 b1 un u1 n ezr u3 b7 s erz x l m o t j;exact p16 Q3 6 b1 u7 ezr d0 n erz o s ut x l m u1 t j;exact p16 Q3 7 b1 u1 s n o erz u7 ezr un x l m u3 t j;exact p16 Q3 8 b1 s u3 erz u7 n o un u1 x l m ezr t j
      ·rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩
       ·rcases h.ufO a6 c2 with ⟨a4,alignedPay⟩|⟨⟨a4,c4⟩,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q3 9 c7 d o erz n ezr a4 s u7 x l m y t j;exact p16 Q3 10 y u7 d u1 n erz u3 s ut x l m o t j;rcases alignedPay with y|⟨y,c6⟩;exact p16 Q3 11 c7 c4 o d n ezr erz s un x l m y t j;exact p16 Q3 12 u3 c6 d o n ezr erz s ut x l m u1 t j;exact p16 Q3 13 c7 a4 o n ezr d erz s ut x l m u1 t j;rcases alignedPay with y|y;exact p16 Q3 14 a4 d o erz n ezr c7 s un x l m y t j;exact p16 Q3 15 y erz u1 n ezr u3 o s ut x l m d t j;rcases alignedPay with y|y;exact p16 Q3 16 a4 d c7 o n ezr erz s un x l m y t j;exact p16 Q3 17 y o u3 erz n ezr u1 s ut x l m d t j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
        exact p16 Q3 18 c7 vr ez a5 n u6 o uv s x l m b7 t j
      ·exact p16 Q3 19 c7 u1 u7 d0 n erz ez s ut x l m d t j
      ·rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩
       ·rcases h.neg hz with a4|⟨a4,c4⟩;rcases h.ufO a6 c2 with ⟨y,alignedPay⟩|⟨⟨y,c6⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with b9|b9;exact p16 Q3 20 c7 ezr ut o n y d s erz x l m b9 t j;exact p16 Q3 21 u3 b9 u7 ez n o d s ut x l m erz t j;rcases alignedPay with b9|⟨b9,e1⟩;exact p16 Q3 22 c6 d y o n ezr erz s un x l m b9 t j;exact p16 Q3 23 e1 u3 d o n ezr erz s u7 x l m u1 t j;exact p16 Q3 24 c7 y o ezr n erz d s ut x l m u1 t j;rcases alignedPay with b9|b9;exact p16 Q3 25 y d o erz n ezr c7 s un x l m b9 t j;exact p16 Q3 26 b9 ezr o u1 n erz u3 s ut x l m d t j;rcases alignedPay with b9|b9;exact p16 Q3 27 y d o erz n ezr c7 s un x l m b9 t j;exact p16 Q3 28 b9 ezr o u1 n erz u3 s ut x l m d t j;rcases h.zero67 with y|y|y|⟨y,c6⟩|y|y|y;exact vd1 QL 1 s y;exact vd3 QB 0 y c2;exact p16 Q3 29 u3 s u6 re ut n b1 y d a4 x l m t j;exact p16 Q3 30 d c6 re u3 n a4 u6 b1 s ut x l m t j;exact p16 Q3 31 d y re a4 n av u6 b1 s un x l m t j;exact p16 Qf 0 y re u6 a4 n u3 d b1 s ut x l m t j;exact p16 Qf 1 y re u6 a4 n u3 d b1 s ut x l m t j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
        exact p16 Qf 2 c7 a5 ez o n u6 vr uv s x l m b7 t j
      ·rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩
       ·rcases h.ufO a6 c2 with ⟨a4,alignedPay⟩|⟨⟨a4,c4⟩,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩;rcases alignedPay with y|y;exact p16 Qf 3 c7 erz ut d n a4 ezr s o x l m y t j;exact p16 Q3 21 u3 y u7 ez n o d s ut x l m erz t j;rcases alignedPay with y|⟨y,c6⟩;exact p16 Qf 4 c7 c4 d o n ezr erz s un x l m y t j;exact p16 Q3 23 c6 u3 d o n ezr erz s u7 x l m u1 t j;exact p16 Qf 5 c7 a4 o v1 n erz u1 s ut x l m d t j;rcases alignedPay with y|y;exact p16 Qf 6 a4 erz o d n ezr c7 s un x l m y t j;exact p16 Qf 7 y u1 o b1 n erz u3 s ut x l m d t j;rcases alignedPay with y|y;exact p16 Qf 8 a4 erz o d n ezr c7 s un x l m y t j;exact p16 Qf 9 y u1 d ezr n erz u3 s ut x l m o t j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
        exact p16 Qf 10 c7 a5 ez o n u6 vr uv s x l m b7 t j
     ·exact p16 Qf 11 b8 v1 ez az d n u1 u9 erz x l m ezr a5 j
   ·exact p16 Qf 12 v1 ez az w1 n u7 u1 ezr u9 rb x l b2 t j
  ·have mixZ:=uih (by decide) j mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m⟩
   ·rcases h.noGPay with a5|⟨a5,a3⟩|a5;exact vd8 Q02 0 v1 o az a5 h.b0 u7 u1 h.so j;exact p16 Qf 13 a3 v1 ez az d n erz u1 u9 ezr x l m w1 j;rcases h.ucJ with ⟨s,b5⟩|⟨s,b5⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩;exact p16 Qf 14 b5 v1 ez az d n u1 u9 erz x l m ezr a5 j;exact p16 Qf 15 a5 u3 ez ezr s n b5 un o x l m u6 t j;exact p16 Qf 16 b4 erz u7 u1 n v1 u3 s ut x l m d t j;exact p16 Qf 17 b4 ezr ez a5 n u6 s un o x l m u3 t j;exact p16 Qf 18 b4 u1 u7 b8 n erz ez s ut x l m d t j;exact p16 Qf 19 b4 a5 ez u6 n ezr s un o x l m u3 t j;exact p16 Qf 20 b4 a5 ez u6 n ezr s un o x l m u3 t j
  ·have mixZ:=uiS (by decide) j mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m⟩
   ·exact p15 QQ 4 rb v1 ez ezr n uv u1 um u9 x l m t j
  ·have mixZ:=ums (by decide) j mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m,b2⟩|⟨a8,m,b2⟩|⟨a8,m⟩;exact p15 QQ 5 ez kwz n u6 uk y1 uv u9 x l b2 kz t j;exact p15 QQ 6 ez kwz n u6 uk y1 uv u9 x l b2 kz t j;exact p15 QQ 7 ez kwz n u6 uk y1 uv u9 x l m kz t a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hL
  have u0:=h.pay.pos
  have u2:=h.q.hc
  have u3:=h.q.he.1
  have u4:=h.q.he.2
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,ab,lf⟩:=h.outside hg hw hf
  have x:0<=max (T-2) 0:=le_max_right _ _
  have y:T-2<=max (T-2) 0:=le_max_left _ _
  simp only[urn,ujE] at jetCost
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,d3⟩|⟨m,s,d3⟩|⟨m,s⟩;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Qg 0 o t ie u4 u5 u2 av uk u0 y d s l uv x hg;exact p17 Qg 1 m t ie h.so o u2 h.b0 u3 av u0 y un d s l x hg;rcases hf with t|t;exact p16 Qf 21 j ie o u2 h.b0 u3 t u0 uv y d s n h.so x hg;exact p17 Qg 2 h.so m ie u3 o u2 h.b0 av t u0 y un d s n x hg;exact vd3 QB 1 m j;exact vd3 QB 2 m j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 3 m j;rcases hf with t|t;exact p16 Qf 22 m o u3 u2 h.b0 ie t u0 uv y d s n h.so x hg;exact p17 Qg 3 h.so m ie u3 o u2 h.b0 av t u0 y un d s n x hg;exact vd3 QB 4 m j;exact vd3 QB 5 m j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 6 j m;exact vd3 QB 7 l m;exact p16 Qf 23 u0 h.so ie ab gr h.b0 uv cm o y l d3 n um x m;exact p17 Qg 4 hw u5 ie ab gr av cm o uv y d d3 l u4 x j;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 8 j m;exact vd3 QB 9 l m;exact vd3 QB 10 j m;exact p17 Qg 5 hw u5 ie av ab gr y cm uv o d d3 l u4 x m;rcases ucN mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 11 j m;exact vd3 QB 12 l m;exact vd3 QB 13 j m;exact p17 Qg 6 hw u5 ie av ab gr uv cm o y d s l u4 x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  have s:=h.q.hi
  have u0:=h.q.he.1
  have u6:=h.q.hc
  have u9:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=u9;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have m:0<=max (T-2) 0:=le_max_right _ _
  have x:T-2<=max (T-2) 0:=le_max_left _ _
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz:L<0\/(2*64<=L/\L<4*64)\/6*64<=L:=by
     have hh:=jlog rfl g0x0
     clear*- hh
     omega
   simp only[ubq,psiSpec,urn,ujE,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a8,a1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 QE 0 hk u0 h.so s j u6 h.b0 ie av n x un a8 wax1 a1 lmu m hg
    ·rcases uca nuq with l|⟨l,b5⟩
     ·have o:=j
      exact p17 Qg 7 hk s j u6 h.b0 u0 ie n uv x a8 wax1 a1 lmu h.so m hg
     ·have o:=j
      exact p17 Qg 8 l s hk u6 h.b0 u0 n uv x ie wax1 a1 a8 h.so o m hg
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 QE 1 hk u0 h.so s u6 h.b0 ie av n x un wax3 a8 hg c1 l m wax1
    ·rcases uca nuq with l|⟨l,b5⟩
     ·have o:=j
      exact p17 Qg 9 hk s u6 h.b0 u0 ie n uv x wax3 a8 hg c1 h.so o m wax1
     ·have o:=j
      exact p17 Qg 10 s hk u6 h.b0 u0 ie n uv x wax3 a8 hg c1 l h.so o m
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 QE 2 hk u0 h.so s a8 u6 h.b0 ie av n x un hg j c1 lmu m wax3
    ·rcases uca nuq with l|⟨l,b5⟩
     ·have o:=j
      have b1:=j
      rcases h.fix with d|⟨d,c4,c9⟩;exact p17 Qg 11 hk s wax0 u6 h.b0 ut ie n uv d hg j c1 lmu h.so m wax3;obtain a9|a9:=step53 k 10;exact p17 Qg 12 hk h.so a9 g0x0 lmu h.b0 uv ie n h.q.hv.1 l cm j c1 x m wax3;rcases h.cash67 with b9|⟨b9,e1⟩;exact vd1 QL 0 d b9;rcases h.uCases with c5|⟨c5,e8,g4,g8,g9⟩;exact p17 Qg 13 x hk c4 ie wax0 u6 s n c5 hg j c1 lmu a9 m wax3;exact p18 QE 3 x hk u0 g4 e1 wax0 g0x0 uv s lmu cm j c1 a9 c5 m wax3
     ·have o:=j
      exact p17 Qg 14 s a8 u6 h.b0 u0 ie n uv x hg hk c1 l h.so o m wax3
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    rcases nu with j|j
    ·exact p18 QE 4 hk re h.so s j g0x0 h.b0 ie av n x uk ur cm b2 lmu m wax2
    ·have l:=j
     have o:=j
     rcases jlz with b1|⟨b1,b7⟩|b1
     ·exact vd1 QL 2 b1 wax0
     ·exact vd1 QL 3 b7 wax0
     ·obtain d|d:=h.byT74 0
      ·rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩
       ·exact p16 Qf 24 h.q.hK hk u0 a9 g0x0 s n d cm b2 b1 ur m wax2
       ·have vr:=hv a9
        exact p16 Qf 25 h.so hk uv g0x0 h.b0 s ie n a9 d cm b2 b1 rv m wax2
      ·exact p16 Qf 26 h.q.hK hk u0 d s g0x0 ie n x un cm b2 b1 rv wax2
  ·obtain ⟨N,ap,a7,xmu3,am,ak,eqn3⟩:=jetCost
   obtain ⟨R,al,ai,xmu2,ao,aj,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=aj (by omega)
   simp only[ubq,psiSpec] at y2
   have y3:=ak (by omega)
   simp only[urn,ujE] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain a8|a8:=ap
   ·obtain j|j:=al;rcases nu with l|l;exact p20 Q03 0 hk u0 h.so s a8 av h.b0 ie cm n x un y2 y hL a7 l j m g0x0;exact p20 Q03 1 cm hk l h.q.ha a8 h.so h.b0 u0 ie u9 x y s n a7 y2 av j m g0x0;rcases nu with l|l;exact p20 Q03 2 cm hk j uk a8 h.so h.b0 re ie u9 x y2 s a7 n y av l m g0x0;exact p20 Q03 3 cm hk ur j u0 a8 h.so h.b0 ie rv x y2 s n y l av a7 m g0x0
   ·obtain j|j:=al
    ·rcases nu with l|l;exact p20 Q03 4 cm hk s a8 h.q.ha j h.so h.b0 u0 ie x n ai y y2 l av a7 m g0x0;exact p19 Q0m 0 cm hk h.q.ha j h.so h.b0 u0 ie u9 x y s n ai y2 av l m g0x0
    ·rcases nu with l|l
     ·exact p19 Q0m 1 cm hk uk l h.so h.b0 re ie u9 x y2 s lmu n y av j m g0x0
     ·rcases uca am with o|⟨o,c2⟩
      ·exact p19 Q0m 2 hk s a8 ie h.b0 u0 cm n uv x y2 o y a7 l h.so j m g0x0
      ·rcases h.bucket hg with b1|⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7⟩
       ·exact vd1 QL 4 b1 g0x0
       ·rcases h.vCases with d|⟨d,c4,c9,d2,d5,e2⟩
        ·obtain a9|a9:=h.byT74 0;exact p18 QE 5 uk o u0 d hk s n a9 b7 y2 ur y l um j m g0x0;exact p18 QE 6 h.q.hK o u0 a9 d hk s n x un b7 y2 u9 y l j g0x0
        ·have vr:=hv d
         exact p18 QE 7 h.so o ut hk h.b0 s ie n d d5 b7 y2 rv y l j m g0x0
       ·rcases h.vCases with d|⟨d,c4,c9,d2,d5,e2⟩
        ·obtain a9|a9:=h.byT74 0;rcases uca ao with b9|⟨b9,e1⟩;exact p18 QE 8 h.so o u0 d b7 h.b0 ie n a9 hk y2 b9 y l um j m b1;exact p18 QE 9 h.q.hK o u0 d e1 h.q.hs s n a9 hk ur b7 y l y2 m b1;exact p18 QE 10 h.q.hK o u0 a9 d b7 s n x un hk y2 u9 y l j b1
        ·have vr:=hv d
         exact p18 QE 11 h.so o ut b7 h.b0 s ie n d d5 hk y2 rv y l j m b1
       ·exact p18 QE 12 h.so o s b7 h.b0 ie n ur x hk y2 rv y l uv j m cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have s:=h.q.hL
  have d:=h.q.hv.1
  have u0:=h.q.he.1
  have u3:=h.pay.pos
  have u4:=h.q.hi
  have u9:=high.w2
  have v0:=h.q.ha
  have v1:=h.q.hc
  have v6:=h.q.hv.2
  have v9:=h.pay.floor
  have y1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have m:0<=max (T-2) 0:=le_max_right _ _
  have u6:T-2<=max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,aw,aq,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz:L<0\/(2*64<=L/\L<4*64)\/6*64<=L:=by
     have hh:=jlog rfl g0x0
     clear*- hh
     omega
   have oneAll:=unV (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[urn,ujE,ubq,psiSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q02 1 hw l h.b0 v6 d h.so v0 wax0 hg
   ·exact vd8 Q02 2 d v0 v6 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a8,x,b2⟩:=mixCell
    exact p17 Qg 15 hw d u6 av ie h.so v1 h.b0 v0 hg l u3 wax1 wax2 b2 m wax0
   ·obtain ⟨a8,x⟩:=mixCell
    obtain j|j:=h.byT74 0;obtain o|o:=step53 r 59;rcases h.uCases with a6|⟨a6,c2,d0,c7,d8⟩;obtain b1|b1:=step53 r 57;exact p17 Qg 16 ie l d v0 h.so v1 h.b0 b1 hg u3 av j s wax1 x m wax0;rcases h.vCases with a4|⟨a4,c4,c9,d2,d5,e2⟩;obtain a9|a9:=step53 k 35;exact p16 Qf 27 u3 d h.so a6 a9 b1 g0x0 h.b0 ie cm j s wax1 x m wax0;exact p16 Qf 28 cm u4 a9 u3 b1 g0x0 a4 a6 wax0 j s wax1 x m ie;exact p17 Qg 17 av hg a6 u4 u3 v1 h.b0 h.so c4 wax0 l j s wax1 x m ie;exact p17 Qg 18 ie l h.so d0 v1 o u3 hg d um j s wax1 x h.b0 m wax0;exact p16 Qf 29 u3 u0 cm o h.so g0x0 h.b0 wax0 j uv s wax1 x u4 m d;obtain o|o:=step53 r 57;exact p17 Qg 19 j l u6 v0 h.so v1 h.b0 un hg u3 d ie s wax1 x o wax0;rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩;obtain b1|b1:=step53 k 35;exact p16 Qf 30 j u6 h.so un b1 o g0x0 h.b0 ie cm u3 s wax1 x d wax0;exact p16 Qf 31 cm o u4 b1 u3 j g0x0 un a6 wax0 u6 s wax1 x ie;exact vd2 Q0q 0 j un d8
   ·obtain ⟨a8,x,b2,c1⟩:=mixCell
    exact p17 Qg 20 ie l h.b0 h.so u0 u4 v1 av u3 hg u6 un wax1 wax3 c1 m wax0
   ·obtain ⟨a8,x,b2⟩:=mixCell
    obtain j|j:=h.byT74 0;obtain o|o:=step53 r 46;rcases h.uCases with a6|⟨a6,c2,d0,c7,d8⟩;obtain b1|b1:=h.byR74 22;obtain a4|a4:=step53 r 44;exact vd8 Q02 3 v6 d h.so a4 v0 l h.b0 hg wax0;rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩;exact p17 Qg 21 a4 l u3 a6 la v1 h.b0 a9 b1 hg av j s wax2 b2 m wax0;exact vd6 Q0r 0 y1 l c6 e4 hg b1 wax0;exact p16 Q0f 0 b1 ie cm u0 g0x0 h.b0 a6 u4 u3 j s wax2 b2 h.so m wax0;exact p17 Qg 22 h.b0 h.so u3 o d0 l v1 ie hg d um j s wax2 b2 m wax0;obtain a6|a6:=h.byR74 23;exact p16 Q0f 1 d a6 cm uv u4 o g0x0 h.b0 h.so u3 j s wax2 b2 m wax0;exact p16 Q0f 2 d u0 cm uv u4 g0x0 h.b0 a6 u3 j s wax2 b2 h.so m wax0;obtain o|o:=h.byR74 22;obtain a6|a6:=step53 r 44;exact vd8 Q02 4 v6 d h.so v0 l hg h.b0 a6 wax0;rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩;exact p17 Qg 23 a6 l u3 v0 la v1 h.b0 b1 o j un u6 s wax2 b2 hg wax0;exact vd2 Q0q 1 j d4 un;exact p16 Q0f 3 o j g0x0 u6 h.b0 u3 un u4 u0 ie s wax2 b2 h.so cm wax0
   ·obtain ⟨a8,x,b2,_⟩:=mixCell
    rcases h.ubv high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qg 24 n u9 d v9 u0 lm g0x0 ie cm u6 av wax1 wax2 b2 l wax0;rcases jlz with o|⟨o,b5⟩|o;exact vd1 QL 5 o wax1;exact p17 Qg 25 t d n u0 l g0x0 cm o j ut ie wax2 b2 u9 m wax0;exact p17 Qg 26 o d n u0 l g0x0 cm ie j ut t wax2 b2 u9 m wax0;rcases h.vCases with o|⟨o,b5,b8,b4,d6,g2⟩;rcases jlz with a6|⟨a6,c2⟩|a6;exact vd1 QL 6 wax1 a6;exact p17 Qg 27 t cm v0 lm g0x0 u4 a6 o j ut n wax2 b2 l m wax0;exact p17 Qg 28 a6 cm v0 lm g0x0 u4 n o j ut t wax2 b2 l m wax0;exact vd6 Q0r 1 u4 o b3 y1 u9 b5;exact p17 Qg 29 t lm d l n g0x0 cm ie u0 j ut wax1 wax2 b2 m wax0;exact p17 Qg 30 t cm u0 n ie l g0x0 d lm j ut wax1 wax2 b2 m wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,x⟩:=mixCell
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qg 31 n av u0 u4 ie g0x0 lm cm l u6 un s y7 x v9 wax0;exact p17 Qq 0 t l d n u0 g0x0 cm ie j ut s y7 x u9 m wax0;exact p17 Qq 1 t u4 cm high.w5 u9 g0x0 ie y1 j ut s y7 x l m wax0;exact p17 Qq 2 t d cm l n g0x0 u0 lm j ut s y7 x ie m wax0;exact p17 Qq 3 t u0 cm n l g0x0 d lm j ut s y7 x ie m wax0
    ·obtain ⟨a8,x⟩:=mixCell
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qq 4 n av u0 u4 ie g0x0 cm l lm u6 un s wax1 x v9 ge8;exact p17 Qq 5 t l ie n u0 g0x0 cm d u9 j ut s wax1 x m ge8;exact p17 Qq 6 t ie cm high.w5 u4 g0x0 u9 y1 j ut s wax1 x l m ge8;exact p17 Qq 7 t lm u0 l n g0x0 d cm j ut s wax1 x ie m ge8;exact p17 Qq 8 t d cm n u0 g0x0 l lm j ut s wax1 x ie m ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases aw g0x0 with a8|⟨a8,x⟩|a8;exact p17 Qq 9 av l u0 g0x1 u4 a8 h.b0 ie h.so u3 u6 un s y y2 m g0x0;exact p17 Qq 10 h.so u4 av g0x1 l u0 h.b0 u3 g0x0 ie u6 un x y y2 m a8;rcases h.ubv high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qq 11 n g0x1 v9 d lm u9 ie u6 u0 g0x0 av s y y2 l a8;exact p17 Qq 12 t d g0x1 u0 l n g0x0 ie j ut s y y2 u9 m a8;exact p17 Qq 13 t g0x1 g0x0 high.w5 v6 ie u9 u4 j ut s y y2 l m a8;exact p17 Qq 14 t lm d l ie n g0x1 g0x0 u0 j ut s y y2 m a8;exact p17 Qq 15 t g0x1 g0x0 u0 l d ie n lm j ut s y y2 m a8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases aq g0x0 with a8|⟨a8,x,b2⟩|a8;exact p17 Qq 16 av g0x1 u0 a8 u4 l h.b0 ie h.so u3 u6 un s y y2 m g0x0;obtain j|j:=h.byT74 0;obtain o|o:=step53 k 128;exact p17 Qq 17 u3 g0x1 o h.so lm ie u4 h.b0 g0x0 u0 av j x y y2 m a8;exact p17 Qq 18 u3 g0x1 u4 av l o h.b0 ie g0x0 j h.so x y y2 uv m a8;exact p17 Qq 19 j g0x1 u4 av u0 l u9 h.b0 u6 h.so un u3 x y y2 ie g0x0;exact p17 Qq 20 a8 g0x0 d lm ie l v9 u0 cm u9 av u6 s y y2 m
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y3:=restJ (by omega)
   simp only[urn,ujE] at y3
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact p17 Qq 21 av l u0 u9 g0x1 ie h.b0 u4 h.so u3 u6 un s y y2 m cm
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
