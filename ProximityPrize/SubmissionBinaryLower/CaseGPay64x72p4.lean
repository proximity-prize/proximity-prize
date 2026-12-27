import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG512Psi73psidx403a0n0R
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0xe971ef5b2d55a
def w1:_I:=0x5b390bdb2538cf4c5d8d1905e85
def w2:_I:=0x7921be2c3a4193c8a6f024d35f4
def w3:_I:=0x1ae79a28d850344891f34b54c6e0
def w4:_I:=0x5ee665292a0c48918a176c8ca9
def w5:_I:=0x275ed829ba37eb37eff2b6eccda
def w6:_I:=0x15707b3b6ef833abee8899e5b5d
def w7:_I:=0xcaed4c73cee835afdcd1e
def w8:_I:=0x527c7637f3ffee7a7237ee88eb7ebe3
def w9:_I:=0x4d3a503f2ee1dc00
def wa:_I:=0xa3c7002a390fc2766de81
def wb:_I:=0x150446d26a5f812267c6a
def wc:_I:=0x8cacd6f0b8e2d4f100312
def wd:_I:=0x43320d11504d2b6bcec0a
def we:_I:=0x2bc55ce118800e
def wf:_I:=0xa8431d1b140200
def wg:_I:=0xb7e022630df23
def wh:_I:=0x35819886009825e059502b
def wi:_I:=0x4c0889256019e2ab038d3
def wj:_I:=0x2335413013dc8bebc722c7
def wk:_I:=0x1156a9a43ea4d6a805d611
def wl:_I:=0x111ab23916faa6de518a74b11b8f
def wm:_I:=6037940045740710
def wn:_I:=0x11cb32f7b7e24d9b49e4645a5fb
def wo:_I:=0x7476fe3e7acdd5e7533887e66c345d
def wp:_I:=0x45f3dc8daf89291b0f94351b067c3ef
def wq:_I:=0x680db23bb8d2c86
def wr:_I:=0x761c887d2ea7c1a7cfd824c668e
def ws:_I:=0x405171b24ce89b03cb99cdb1217
def wt:_I:=0x175ce9347f2709368c60000
def wu:_I:=89626518996517248
def wv:_I:=0x50b6ce7a88f09cd9b5d9e1fe54a0
def ww:_I:=0xba091aaa445572062ae000
def wx:_I:=0x406c55c2355abc2
def wy:_I:=0x78a3ccf1bd94708
def wz:_I:=0x2b0f90f1c12ef68
def wA:_I:=6665434488152673
def wB:_I:=0x39375b34beaa807ab7c8bd7c7d40
def wC:_I:=5390488457454489
def wD:_I:=0x3d4ab62104a61
def wE:_I:=0x7267dd288a8e2
def wF:_I:=0x4dd0a51e6471e
def wG:_I:=0x3973dcb1046acb
def wH:_I:=0xc1450146a010346
def wI:_I:=0x169eb66d538bd518
def wJ:_I:=0x812eb2d5438ce38
def wK:_I:=0x1382916b32a78592
def wL:_I:=0x470a8834d1e723
def wM:_I:=0x76a01688ef2acfef923c00
def wN:_I:=0x3c3389c65cd6e69fab9ed2a57aa7340
def wO:_I:=0xc5888f5a7c98a30
def wP:_I:=0x5d048d55222ab903157000
def wQ:_I:=0x55b759e0c5e6e11dd7e4c7e98139eb4
def wR:_I:=0x2c0a1015eeca5abf3db3239e786cb640
def wS:_I:=0x41d82fc8d432e10
def wT:_I:=0x9c530e9d2b404b7675c1113176d5d40
def wU:_I:=0x1de790e70927b9df6c0000
def wV:_I:=0x16b653a84aec4bb59f4d06e7a1dc
def wW:_I:=0x3f0cd4773f1e83673753e
def wX:_I:=0x2eb9d268fe4e126d18c0000
def wY:_I:=0x64f382b989b45000
def wZ:_I:=0xdd406480ce8d00
def w00:_I:=0x5814202bdd94b57e7b66473cf0d96c80
def w01:_I:=0x3035ae8920e6ea00
def w02:_I:=0x249e4eda13a0523a0f38cb30f40
def w03:_I:=0x15d64fabb706981b5f9a997b3449d17
def w04:_I:=0x3e02b26a8287d678b6ccd4fbbee0
def w05:_I:=0x35cf3451b0a0689123e696a98dc0
def w06:_I:=0x6a239d5e6a0080
def w07:_I:=0x260c7e55b6cb8a10f9675a
def w08:_I:=0x1a60684d22aa87ed300936
def w09:_I:=0xc9962733f0e782436c41e
def w0a:_I:=0x606b5d1241cdd400
def w0b:_I:=0x432cab9dcf45b9250b2d20a
def w0c:_I:=0x297c12d826ba700
def w0d:_I:=0x90a10b9b62b4be00
def w0e:_I:=0x27cd5b0367c0300
def w0f:_I:=0xaba6119e3bff8170275a387577c0
def w0g:_I:=7473212430597888
def w0h:_I:=0x6ddaec8e3ae0f6ae2daa6192dc0
def w0i:_I:=0xd4473abcd40100
def w0j:_I:=0x409bd8c8aa0d000
def w0k:_I:=0x77101110cf92d855de000
def w0l:_I:=0x5e108745f10fc8597c2829228fa54140
def w0m:_I:=0x9a1ac98c2fd7c2ef9df000
def w0n:_I:=0x219655cee7a2dc928596905
def w0o:_I:=0x16e7c6775f44b5800
def w0p:_I:=0x1eb55007eab2f476349b83
def w0q:_I:=0x1170da7ff66802b09405000
def w0r:_I:=0xf77562a7dbffcb6f56a7cb9ac27c3a9
def w0s:_I:=0xd1db95a90e9b7b512ebc9f511374bcd
def w0t:_I:=0xc1d38a59fe27000
def w0u:_I:=0x12eda882c9d1cf000
def w0v:_I:=0x8d99d9ec09500
def w0w:_I:=0x1653033326eb889019a000
def w0x:_I:=0x3206773002456d9a3e75058417388b00
def w0y:_I:=0xa084c99201c871a10bf081
def w0z:_I:=0xe4199b70204da8010aa79
def w0A:_I:=0x11a3195d1d32f590c74787b67aeefc3c0
def w0B:_I:=0x2fb3732895343d08f9bf000
def w0C:_I:=0x699fc3903b95a3c3556855
def w0D:_I:=0x3403fcecbbee83f8118233
def w0E:_I:=0x1e4fc10be65a4c3225d57227b660
def w0F:_I:=0x101260da251b4a35987ae57bc83adc1c
def w0G:_I:=0x121421736c5697c00
def w0H:_I:=0x22e1b4ffecd00561280a000
def w0I:_I:=0x2a5d99881b9560c08d6e800
def w0J:_I:=-0x14bdd1175d75f63af0e09eccca48
def w0K:_I:=0x841e3041cc5f103db9196adb694622c0
def w0L:_I:=0xc98602d96dd12b6f218761e
def w0M:_I:=0xfadffd909f918c00
def w0N:_I:=-0x36217040fd2882113676b0
def w0O:_I:=0x1a7a8adba21b95e923b5c00
def w0P:_I:=0x1d116c2a9aad59d0f6b3000
def w0Q:_I:=0x1430b3beb5241000
def w0R:_I:=0x5aef4323b30ee496718056772320
def w0S:_I:=0x12d01b0dfd032811e5a1a1d3b6544040
def w0T:_I:=0x1083c608398be207b7232d5b6d28c4580
def w0U:_I:=0x8c2d773afaea37474a40000
def w0V:_I:=-0x20fe6caac54f5a7a
def w0W:_I:=97203791768429952
def w0X:_I:=0x2c401419c2e900
def w0Y:_I:=0xb7178a4262219b224c1bf7f4c40
def w0Z:_I:=0xa16d9cf511e139b36bb3c3fca940
def w10:_I:=0x46ccecf604a80
def w11:_I:=-0x43ac5b67ce617b
def w12:_I:=0x48f39acc7e2ac2
def w13:_I:=0x92b345a6cdccd1cae78eadaf7d699c00
def w14:_I:=0x2535055540dde39ad56000
def w15:_I:=0x4616bb9d7d751ba3a520000
def w16:_I:=0x9e397c913a683200
def w17:_I:=0x5019ad5100f45128e76000
def w18:_I:=0xef3c8738493dcefb60000
def w19:_I:=0x204dec645506800
def w1a:_I:=0x1421daccb0ac5aca
def w1b:_I:=0xd74dd4b8c5ead08
def w1c:_I:=0x208447b2a9c1de9e
def w1d:_I:=0x7666e302b32be5
def w1e:_I:=0x124f276d09d0291d079c65987a0
def w1f:_I:=0xba6880a84363beb316e400
def w1g:_I:=0x9585d4832dc6a15d1c0000
def w1h:_I:=0x14938eeec24fe650
def w1i:_I:=0x25b3300b8b3e6328
def w1j:_I:=0x731cc722648c80
def w1k:_I:=0x3b88088867c96c2aef000
def w1l:_I:=0x6915621c13dd85ac06e12
def w1m:_I:=0x2bf6032b39c6e28b500f5a
def w1n:_I:=0x14ffa41569181d91b09c32
def w1o:_I:=0x74d08e067bc32e10bde0000
def w1p:_I:=0x208f107f4520f1000
def w1q:_I:=0x5cc4c91c2d149f868f294700dfc0
def w1r:_I:=0x17355379bea8d00
def w1s:_I:=0x212b212d8120280
def w1t:_I:=0x332e300d31d4ecc5025885
def w1u:_I:=0x3f6a27e430a890c6f50196
def w1v:_I:=0x19c6e4f17c3ffa8643b17a8ac9979b6f
def w1w:_I:=0x24652f73866052d84a01aa7801d05d1
def w1x:_I:=0x15dc34ec46dadcd874de50987206d3ab
def w1y:_I:=-0xd7a310c53bc70d24faa6c0
def w1z:_I:=0x59b6b2b51b772d9e440000
def w1A:_I:=0x34bdd43068cd6600
def w1B:_I:=0xf10c68ada4829200
def w1C:_I:=0x73d1e6bc33283f09dab36ba54ca0
def w1D:_I:=0x224cd74f2fc0500
def w1E:_I:=0x32518cd51900500
def w1F:_I:=0x22eaa68fbcb95c915e2a600
def w1G:_I:=0x1179cc0fc65159e0ca25600
def w1H:_I:=0xdc32506da9f3c5bc347fb2185a1f8f40
def w1I:_I:=0x14fdf5a150c5c9db937e1a32
def w1J:_I:=0x10b87fa9e02f8bd61be90d7
def w1K:_I:=0x17c2aadbae0816d5711c1f
def w1L:_I:=0xb00a45f0634ebb9ae3ade3
def w1M:_I:=0x56b15035393831481d2e55
def w1N:_I:=0xb49a9d531684b3df02dc77f06ff59c0
def w1O:_I:=0x18e1df72c779ef335df45d8f3760
def w1P:_I:=0x15b75b4349978bd1d901a42efe5e0
def w1Q:_I:=5391287399314405
def w1R:_I:=0x23c0751cab4c6a
def w1S:_I:=6844681501500310
def w1T:_I:=0x1ac94c163dd8265953777e78f8621984
def w1U:_I:=0xd71768d814fed741f17b1c832fa08b40
def w1V:_I:=0x4c9878f2de2cb195e75c000
def w1W:_I:=0x5d34405421b1df598b7200
def w1X:_I:=0x1d4f92bd781c0e2636143339464817c0
def w1Y:_I:=0x17d9b9944a9a1e847cdf800
def w1Z:_I:=0xe9a11c0cf7865c217bc0000
def w20:_I:=0x4952da9e698b0c2e
def w21:_I:=-0x3e3973461861e2b0d2a1dc665ed8
def w22:_I:=0x6ab2c24a6d03401b2419c060a080
def w23:_I:=0x5fc11a7c5cb1fd
def w24:_I:=0x4256425b0240500
def w25:_I:=0x10b742bddf2a25e5ae7bc00
def w26:_I:=0x2afe779ec0a6e84c37aac00
def w27:_I:=-0x16ea475424cd3d506c4322adfb1b224a
def w28:_I:=0x37e6d85c4346374b551b3da5fc78577d
def w29:_I:=0x1258bf34110da2ea1a84708f018d45d40
def w2a:_I:=0x1ce505ca48f8748ced9d000
def w2b:_I:=0x30071a8741340ad967a5c00
def w2c:_I:=0x2f36a2c8c9c127bb093f800
def w2d:_I:=0x99849944685930fc3c9ec00
def w2e:_I:=0x272dcc04faf5bc00
def w2f:_I:=0x84c03c4d48bb00
def w2g:_I:=0x26631b41e9ca640
def w2h:_I:=0x25946b533fec3047c16400
def w2i:_I:=0xba38cda943dc985ca0e200
def w2j:_I:=0x975bbe2faaab301010690ac08c92c400
def w2k:_I:=0x1e19c4e32e6b734fd5cf6952bd539a0
def w2l:_I:=0x30eca88ad8245d1af1612c28042364e0
def w2m:_I:=0x5e6d459193824f76127f000
def w2n:_I:=0xc6d370c13d3e56ac9dd7000
def w2o:_I:=0x1341eb809365575d4b5a400
def w2p:_I:=0x9a74a07e5dc3b800
def w2q:_I:=0x7589640ef0e13400
def w2r:_I:=-0x62fb46004fee0f6e
def w2s:_I:=0x3643c6297336e7000
def w2t:_I:=0x2695c650693dce400
def w2u:_I:=0x398251f7e4aec9cf444b6b9eeda0
def w2v:_I:=0x174719b5287b930b941c400
def w2w:_I:=0x22f3981f8ca2b3c1944ac00
def w2x:_I:=0x79de9ecf4567249d3e7845
def w2y:_I:=-0x44bed5fc6e67b7f144c96809f15166de
def w2z:_I:=0x321b0bb063fb474b4321ebd1bbf3258
def w2A:_I:=0x8be7b91b5f1252361f286a360cf87de
def w2B:_I:=0x4cec20518a2c7f665542c00
def w2C:_I:=0x570829c88e723a9802bd000
def w2D:_I:=0x15e71aa1373498a3239a0000
def w2E:_I:=0x697d7ebd27252622d4f9000
def w2F:_I:=0xa81de0be86911c00
def w2G:_I:=0x107b524f20c02fe00
def w2H:_I:=0x2f09ff8b1deb4a400
def w2I:_I:=0xb31417d2b7bd0a24b7676e5e6740
def w2J:_I:=0x484e6e4dc5578c83083dda73d67a0
def w2K:_I:=0x5040fb4e0ed1d45624002b851720
def w2L:_I:=-0xcb0512376b2471
def w2M:_I:=0x13b4026543b98910414a36
def w2N:_I:=0x3a22d855355ab3a1ed66000
def w2O:_I:=0x92fe158db84de7e299e208d1b96be680
def w2P:_I:=0x155f4aff663fa1b53319e2a227b12ac40
def w2Q:_I:=0x125668b4d9b99a395cf1d5b5efad33800
def w2R:_I:=0x1b83f38e7dea7006c8fd5b69f963df940
def w2S:_I:=0xfa2053f00b5b240338491b94741ab700
def w2T:_I:=-0x4362f53da2ae341b8e541c0
def w2U:_I:=0x8da3e85a5d4377311bbe800
def w2V:_I:=0x478d2cbcdfce5b8d769e800
def w2W:_I:=0xabff5f4408952ba7dada000
def w2X:_I:=0xb73e33bafa25ac00
def w2Y:_I:=0x3c921b3c1f6c3000
def w2Z:_I:=0x1f8c18d9fb0859000
def w30:_I:=0x212f44ab892459400
def w31:_I:=0x92793b684e8148e83ce32cc3d0
def w32:_I:=0x4aa59e58566dcd9a19dd18ada620
def w33:_I:=0x1458aaf16dc903d2b40a562f80ffc
def w34:_I:=0xf5294fdcf408ad1d3b6b333fe057
def w35:_I:=0xff0b2fdea1010307231ef3ba063
def w36:_I:=0x69cee4f02476482654dc4b9c689e
def w37:_I:=0x399e4b2fba3b0ade110f1d99589f
def w38:_I:=0x7415d182ed26aacae144c58651e3
def w39:_I:=0x45241f68408c100
def w3a:_I:=0x549e642448c0a00
def w3b:_I:=0x66e685ed8f40f00
def w3c:_I:=0xbbca7914d21615984c2000
def w3d:_I:=0xbe3e77ac91f9b254df04c2
def w3e:_I:=0x83e20981ad54a7a1f02e0e
def w3f:_I:=0x3efeec403b4858b511d496
def w3g:_I:=0x54bb3310372ac1811add000
def w3h:_I:=0x2b72be6e9e5d3743a731e22
def w3i:_I:=0xf9a0bf96e62a9be0ff000
def w3j:_I:=-0x286e9324fb355276eeff440
def w3k:_I:=0x3ef9e0e3f2515d92ba7a4e96
def w3l:_I:=0x474800930a18448053545d
def w3m:_I:=0x2101ed1d129ec32d0ab09a9
def w3n:_I:=0x10413f09faba893d8578aff
def w3o:_I:=0x112cdcee6710c1200
def w3p:_I:=0x1d9f75dae0a565400
def w3q:_I:=0xcff56d9bbc3a48
def w3r:_I:=0xdf704f5f9469102c228098f86820
def w3s:_I:=0x54e5a3b2cecc09dd005053fa5760
def w3t:_I:=0x99c4c51dc06a3949cdeb7d3e909c0
def w3u:_I:=0x26b1f080f9b78e43a06c41d770a1
def w3v:_I:=0x54f2ce0c6050c0
def w3w:_I:=0x880aff9a7ee0fc
def w3x:_I:=0x4f9ab606cf80600
def w3y:_I:=0x19820fecf7ca2f4
def w3z:_I:=0x998a9027957ec64f07098f
def w3A:_I:=0xae6888ffa0101ae5c832000
def w3B:_I:=0x262112e62651d1d45524000
def w3C:_I:=0x3aaf45d681a6e6bf97ca000
def w3D:_I:=0x1d4a832b2580cd13cf58c00
def w3E:_I:=0x44d82463bdb0f6a9b124400
def w3F:_I:=0x726338b272f5757cff6c000
def w3G:_I:=0x5a4d4ea98b4259ef816e3bf837face0
def w3H:_I:=0x4e4eef420ae0b0c7140a3629d96c0f40
def w3I:_I:=0xb0284057bb296afcf6cc8e79e1b2d900
def w3J:_I:=0x39c5c281ba300617e20ec00
def w3K:_I:=0x1c0917d898953e417540000
def w3L:_I:=0x32297efda08ea38253bb285
def w3M:_I:=0x2ef9aa4647b8bc00
def w3N:_I:=0x2dcf8ceebe896b000
def w3O:_I:=0x13e92933b8af68c00
def w3P:_I:=0x2d3253a08ed87b600
def w3Q:_I:=0x3c6590661205105e
def w3R:_I:=0x71199022a1bb2978
def w3S:_I:=0x285e97e2a51c0718
def w3T:_I:=0x618cd717fd459bda
def w3U:_I:=99981517322290095
def w3V:_I:=0xdbf88fdb3ca1248a
def w3W:_I:=0x159c6fae5168f8cca
def w3X:_I:=0x44b753661dce20800
def w3Y:_I:=-0x253161ccdd4f7223307b7d35f820
def w3Z:_I:=0x142db39ea23c27366d76787f95280
def w40:_I:=0x778504626736a047fb18409aac80
def w41:_I:=0x3134b9f50a5f6e7e04745109c7e0
def w42:_I:=0x9acbfb30dfab929ed97822a190
def w43:_I:=0x31c4fdb9b4855a1f709cc956558
def w44:_I:=0x4e724e5f88ca4a709c99396aa860
def w45:_I:=0x2390eb6e24566ab3b6b340203580
def w46:_I:=0x356198e727a6e8d1ddad2d0f1f1
def w47:_I:=-0x5db11d382de1ec
def w48:_I:=0xe9a75c46b4a340
def w49:_I:=0x40bca48865ef200
def w4a:_I:=94723176749597696
def w4b:_I:=0xfed86a2520f240
def w4c:_I:=0x638163888360780
def w4d:_I:=0x39760abef45baf
def w4e:_I:=0x6b415f5601e53e
def w4f:_I:=0x3772e28d9e5e3c
def w4g:_I:=0x386921f49106300
def w4h:_I:=79112077973116992
def w4i:_I:=0x9a521628c8f5700
def w4j:_I:=0x6c81b46c459c4f4
def w4k:_I:=0x80b84bbc73be440
def w4l:_I:=0x3913a2dbe80e6c0
def w4m:_I:=9704317318765929
def w4n:_I:=-0x43b1abaef12a79d9845ac0
def w4o:_I:=0x5f65fdff0e4cacec0400
def w4p:_I:=0x5734447fd0080d72e419000
def w4q:_I:=0xc10a213370e697253cfc00
def w4r:_I:=0x88aca8142b58c94a5d9f0
def w4s:_I:=0x222b2a050ad632529767c0
def w4t:_I:=0x16d9bdc6dd0356dd7bb68cf
def w4u:_I:=0x169101c75040f683e0f1200
def w4v:_I:=0x18f73f438dbd40e0b6c800
def w4w:_I:=0x3468c0dea70dff0815efc00
def w4x:_I:=0x7ef50659131ac580cfca000
def w4y:_I:=0x2efe43d2e3c03869195a400
def w4z:_I:=0x58cabb2d7438003ab5e18cf
def w4A:_I:=0x14ffb61f944f7e678446c00
def w4B:_I:=0x61b3b5eebf4e139d4000a20cf87f0700
def w4C:_I:=0x25c0400f9195734a0224b7e75b792e00
def w4D:_I:=0x7140c02eb4c059de066e27b6126b8a00
def w4E:_I:=0x1d652a45db54ee9bf6cc8cdacce3a4640
def w4F:_I:=0x4e29541b19e60a2e71487fe6c9a44c80
def w4G:_I:=0x118cc609e937d2271538e5f294aeceb8b
def w4H:_I:=0x15f2d1f17cf13d84fcec7ae26058a60f7
def w4I:_I:=0x1512890771e5b91a0744c2e7d2448b280
def w4J:_I:=0xfb134c9e2892104227c523f6cb8645c0
def w4K:_I:=0x3948e445fa770fd06fd60663203441440
def w4L:_I:=0x28c2ecff79f46596e28e1cb616ace64f7
def w4M:_I:=0x3637ac5ddc2627babae67691043771800
def w4N:_I:=0x150c8729c57ae282dcfa7d1bd57d6aa00
def w4O:_I:=-0x10874f1083801af1f7a9b00
def w4P:_I:=0x1ef5fa175d47be15183d000
def w4Q:_I:=0x1343593185faf85df3be000
def w4R:_I:=0x39551fc15831b937f39e000
def w4S:_I:=0xaf0288409eb75aff05140
def w4T:_I:=0x72aa3f82b063726fe73c000
def w4U:_I:=0x13c787c37756f72687eeb000
def w4V:_I:=0x6a30dbbe83a78400
def w4W:_I:=0xada5ad5170afb000
def w4X:_I:=0x15b4b5aa2e15f6000
def w4Y:_I:=0x9104b4e8fccf800
def w4Z:_I:=0x1e218d15b49052400
def w50:_I:=0x33fd5b66ef0e92
def w51:_I:=0x18bcce37ab9d86800
def w52:_I:=0x1bbb6b7b5232d3400
def w53:_I:=0x1f4a7b61b042c0146
def w54:_I:=0xc0d6ba24839ba800
def w55:_I:=0x3d6b622bfef0519e
def w56:_I:=0xac86f5e7ae0c5d6dcce242dcc8e0
def w57:_I:=0x80951c1181801c890df98ac5cc0
def w58:_I:=0x1af18f2705a5991021a14906db0
def w59:_I:=0xc713f6e6d215687dc2732559560
def w5a:_I:=0x2676c647ee9a208684fb80ae2400
def w5b:_I:=0x357b5bfea2d104f621b2d5dead00
def w5c:_I:=0x2cb00fdfea7b69a26d4ceb64e1a0
def w5d:_I:=0x6652781e92440
def w5e:_I:=0x4a29d7d4dc4b40
def w5f:_I:=0x3966f462a9d180
def w5g:_I:=622767702549824
def w5h:_I:=0x250d19294bc0400
def w5i:_I:=80857326861817335
def w5j:_I:=0xdadad0657a8046
def w5k:_I:=0x1d492931b680100
def w5l:_I:=0xddcb8a367978f
def w5m:_I:=0x2ae6f2ef33f54c
def w5n:_I:=0x6ffe75fdc1a7f77d6c2400
def w5o:_I:=-0x10ea73144f1ca8a56105170
def w5p:_I:=0x2335f6b3e764240c8e46000
def w5q:_I:=0x7f364042636796f9383c90
def w5r:_I:=0xb2981999375c4480cd000
def w5s:_I:=0xf0ce2719735b9a7eae7b4a95ea9cd0
def w5t:_I:=-0x729364a4b80232921d4fad65e787ab72
def w5u:_I:=0xcd77d315334579232ce0c1b327faf0c0
def w5v:_I:=0x61d95115b048ba35e2c258500846c9c0
def w5w:_I:=0xee813fcaea05312ce0bb000
def w5x:_I:=0xe5c96ad89a8614c1b614000
def w5y:_I:=0x1157cde012fba51caafd3000
def w5z:_I:=-0x3336e3b040ad29e8
def w5A:_I:=0xf3c3a540b581c400
def w5B:_I:=0xf18ad0c861c83e00
def w5C:_I:=0x2264183f9179c2000
def w5D:_I:=0xd407c6f79687a000
def w5E:_I:=0x1e490d9e0fb61800
def w5F:_I:=0xfa88e176d3d9400
def w5G:_I:=0x89cc6b7b4e4e0c00
def w5H:_I:=72743015565243392
def w5I:_I:=0x4b070ddb1d576000
def w5J:_I:=0x269d281f9770ee00
def w5K:_I:=0x2284057e8e3dbc00
def w5L:_I:=0x168ae52a894c9b000
def w5M:_I:=0x466a6184d8c48f000
def w5N:_I:=0x19b65f49aa679f400
def w5O:_I:=0x33bacee0bbb4b348a
def w5P:_I:=0x3ef5e0a6a15e06400
def w5Q:_I:=0x16e2f1484c44336449837efe9880
def w5R:_I:=0x493c9db42740a4741e719661e8
def w5S:_I:=0x6b9e68a36140d12247cd2d531b80
def w5T:_I:=0x90930fb8257fa3f17cd92174c370
def w5U:_I:=0x6bb39e7781ed115317bed85128e0
def w5V:_I:=0x2b2c1d7711177bffddeceb3dad560
def w5W:_I:=0x216d27ff443c9755aaa599a9e8ba0
def w5X:_I:=0x1f2abe2395538bcde9f4932143c23
def w5Y:_I:=0xf9bb678aeeb75b79ffe63ec9f020
def w5Z:_I:=0x1adc6b44b04adab76e6fa220b5020
def w60:_I:=-0x16b653a84aec4bb59f4d06e7a1dc
def w61:_I:=0x69d4bf01591700
def w62:_I:=0x4759f0787b80900
def w63:_I:=84727650527788288
def w64:_I:=0xd466c6e20df80
def w65:_I:=0x16c6fda9df5e5c0
def w66:_I:=0x1a88e7579a80200
def w67:_I:=0x16b2c000ff72b40
def w68:_I:=0x2436c435d40500
def w69:_I:=0x23f8fe3abf6be80
def w6a:_I:=0x9d4955f344a819
def w6b:_I:=-0x32518cd51900500
def w6c:_I:=94511058222571377
def w6d:_I:=-0x3973dcb1046acb
def w6e:_I:=0xf34340d0e38dde7b58ee00
def w6f:_I:=0x27b005b04530f2c74a000
def w6g:_I:=0x3973faed943c2b0979b1400
def w6h:_I:=0x37cf87ffe14cd568401000
def w6i:_I:=-0x32bf593ced55f9f0230f450
def w6j:_I:=0x2ae4a7fbc0166d8e120000
def w6k:_I:=0xe63f2688b1c47ac0125c00
def w6l:_I:=0x2a9ff81c7656d10b8769c00
def w6m:_I:=0x6c92351e9e125734ee7800
def w6n:_I:=-0x2a5d99881b9560c08d6e800
def w6o:_I:=0x1120360c2ba133104238410
def w6p:_I:=0x11959ade171c5a9e200624
def w6q:_I:=0x139affce0447a0b4965d02f985ecb4a40
def w6r:_I:=0x7563b2e955b0c3a4b17a7a7637218440
def w6s:_I:=0x4b09b2c8036824675daf884622d4d080
def w6t:_I:=0x9ebbe44606caa2170183c56a5266de1c0
def w6u:_I:=0x8b32077e6bbfe26ea0be62870d65e0f1
def w6v:_I:=0xc488cd096f3b58f65c6f6554d6985cf
def w6w:_I:=0x760b842f1837755daa4a199d9af1aa35
def w6x:_I:=0xc86c2ec18fed1d2d0c87af46efcc96
def w6y:_I:=0xce6e1a4d8f3b92c1b8e2fd0332c8f98
def w6z:_I:=-0x1258bf34110da2ea1a84708f018d45d40
def w6A:_I:=0xbf8ce3426f625b60183c3cb3d97a980
def w6B:_I:=0x34d6c5749ff3feacd29fd29466d263ce
def w6C:_I:=0xbaa7b80736425111473f1fdf71a6b080
def w6D:_I:=0x44bed5fc6e67b7f144c96809f15166de
def w6E:_I:=0x7d2f272665713026f5ae4d85144e279e
def w6F:_I:=0x1c92734aeca24b09f2a197f88068a3c
def w6G:_I:=0xb4af36c189aa5bbb2908e00
def w6H:_I:=0xe048bec4c4a9f20baa0000
def w6I:_I:=0x779e439c249ee77db0000
def w6J:_I:=0x2bce35426e69314647340000
def w6K:_I:=0x68f5cc2693dcf149e17682fa
def w6L:_I:=0x539a7e5160edbb2e8b8d433
def w6M:_I:=0x76cd564a6628722b358c9b
def w6N:_I:=0x370335db1f089aa0672656f
def w6O:_I:=0x1b176910a1e18f66891e7a9
def w6P:_I:=0x490258c40d59fcca76ac0000
def w6Q:_I:=0x9930f1e5bc59632bceb8000
def w6R:_I:=0x649c06367ec6b7029b2ee00
def w6S:_I:=0xb00f117d8afc087319c32e7
def w6T:_I:=0x37400d9994dbc2fda9f400
def w6U:_I:=0x10f3df6c98ffded199404000
def w6V:_I:=0x1fe24594e905a83504a94000
def w6W:_I:=0xbdb67914d767d5379d5b000
def w6X:_I:=0xa0abccdd0c2d1c0a8ef84f1
def w6Y:_I:=0x1cb92d5b1350c29836c28000
def w6Z:_I:=0x18caf698c540286af37e880
def w70:_I:=0x5bd31738e401e492
def w71:_I:=0x181ad74490737500
def w72:_I:=0xb76b2bfdb2896000
def w73:_I:=0x12fd184645d1ac00
def w74:_I:=0x60e9c52cff13800
def w75:_I:=0x5ea44a8df1190b000
def w76:_I:=0xa2cb527c59a4b5000
def w77:_I:=0xb8422683fcd0f4da
def w78:_I:=0x181bf54348480559b29eca051640
def w79:_I:=0x6a1cbaab2a68f4d1519d5b68fda0
def w7a:_I:=0x404a8e08c0c00e4486fcc562e60
def w7b:_I:=0xdc20e132b290ea1a340786c02e0
def w7c:_I:=0x1eec4309645c352cda6317aaf540
def w7d:_I:=0x225469ec72664d166e453e7de4c0
def w7e:_I:=0x32e95977e65cb2be559e561b9f40
def w7f:_I:=0x2142de9a4080e24d09eaabb9e140
def w7g:_I:=0x1288c5abcb31c0a5f3a7becd446a0
def w7h:_I:=0x134147993f0bf29d7c46f6582dc81
def w7i:_I:=0xa8619c61e1bbb2f8d8b2d4917ea0
def w7j:_I:=0xec3910fa5d4f834f9fb0498cd1c
def w7k:_I:=0x4b5bf6c2559efc0
def w7l:_I:=84529861243436800
def w7m:_I:=9929596460358912
def w7n:_I:=0x5880283385d200
def w7o:_I:=311383851274912
def w7p:_I:=-95241660115969895
def w7q:_I:=0x4789cbf229efc41
def w7r:_I:=0x539cbc50a99ecc0
def w7s:_I:=0x2bcf614d41de9c0
def w7t:_I:=0x34239822248f317
def w7u:_I:=0x4041a05282b34f4
def w7v:_I:=0xcb0512376b2471
def w7w:_I:=0x39319c59397ababe7fb6000
def w7x:_I:=0x1b8996b6fdb006c29b27000
def w7y:_I:=0xed402d11de559fdf247800
def w7z:_I:=0x6f9f0fffc299aad0802000
def w7A:_I:=0x3bf62048db7c3b5c3bdcbae
def w7B:_I:=0xe54d28a4037a2c4128e400
def w7C:_I:=0x555c1126dc3c490cc519400
def w7D:_I:=0x3395b5d8335a1c9fe0818cf
def w7E:_I:=0xa26450c2f7798633a36410
def w7F:_I:=0xbd267d65bd5b8a35a5fba
def w7G:_I:=-0x1eb55007eab2f476349b83
def w7H:_I:=0x267b1bdbbc983fa4ae9f3fca46994280
def w7I:_I:=0x7f0348ac376a21c37614d5463ec71ec0
def w7J:_I:=0x138a61d3a568096eceb822262edaba80
def w7K:_I:=0x6d2f8e5a9320f888de04ff680571173
def w7L:_I:=0x163bc17ae809a93fd7b090d7f2b28ba0
def w7M:_I:=0xc8cf5a8c56671ade040664a218d1c8c0
def w7N:_I:=0x25a0361bfa065023cb4343a76ca88080
def w7O:_I:=0x7867138cb9adcd3f573da54af54e68
def w7P:_I:=0xee6f90a8506d6b01cf49a849857a4940
def w7Q:_I:=0x5789525853954e8aa3faf1942ca899e0
def w7R:_I:=0x90a567ab4df59be25c52115a0a11bcfc
def w7S:_I:=0x8670543110eccf0e92eb267b7c019d4f
def w7T:_I:=0x1fc328aa452e91219b17d02aa191da040
def w7U:_I:=0x22d57824fd6a85b533234bbddbc095a80
def w7V:_I:=0x5f3d2f9993212be564d90bb2c97b9f82
def w7W:_I:=0x27b5b3b43ff93bee900bb858175e5e440
def w7X:_I:=0xace0335cdccaf0b72f1c37dc96eda0c0
def w7Y:_I:=0x234bf9d78b97210136d6151ee513ec80
def w7Z:_I:=0xba479a2c6f94e79ea29ac31fa534a800
def w80:_I:=0x5bbc4b0182a09936e7bafa9a0810ad40
def w81:_I:=0x2aa8cc7f9d9217db98c1fd784843b100
def w82:_I:=-0x35ea02ed075da3707f9656906b161a7
def w83:_I:=0x2611c68fd236c0d9ffe0000
def w84:_I:=0xa51fe07c9c294b1b2bf000
def w85:_I:=0x9e98e386088ed47799a400
def w86:_I:=0x42f6cc5a1b2f3566ed7d000
def w87:_I:=0x39a8c720043187086184c00
def w88:_I:=0x5113e9b3c8c095dd61a56fb
def w89:_I:=0x2bc0a21027add6bfc14500
def w8a:_I:=0x3b752c89f777e39d0fd6fb
def w8b:_I:=0x56d2d6a8b857d800
def w8c:_I:=0x1674c69259174e00
def w8d:_I:=0x19c0e7f6c7cf9c00
def w8e:_I:=0x46aa751b79fe3800
def w8f:_I:=0x160d32735cb7df400
def w8g:_I:=0x2861677d6a482000
def w8h:_I:=0x8137b191541a00
def w8i:_I:=0x189348eb335c61400
def w8j:_I:=0x629e9f7653585000
def w8k:_I:=0x35a2bea3f8e0ec00
def w8l:_I:=0x759bb7bc9929fc00
def w8m:_I:=0x24d8e8c1c499bc00
def w8n:_I:=-0xa4f81f55da8cc462
def w8o:_I:=0x3dbaaccc46efb2f0
def w8p:_I:=0x87088531d93ec200
def w8q:_I:=0x1cf68b7f54c5a800
def w8r:_I:=-0x14938eeec24fe650
def w8s:_I:=-0x16e7c6775f44b5800
def w8t:_I:=0x7daf32d5ae6b9c00
def w8u:_I:=0x1f8a1b220690a348a
def w8v:_I:=0x9f8d613c6f5a3f6e
def w8w:_I:=0xf5ad88affbc14678
def w8x:_I:=0x762727b80e92b5c0
def w8y:_I:=0x59442cf97b070766848896862300
def w8z:_I:=0x2ca2167cbd8383b342444b431180
def w8A:_I:=0x92d1dd4f31ce4dde1a24b667c40
def w8B:_I:=0x192a8970024df98eeb08e472d780
def w8C:_I:=0x1470e952543c8f79774ce8f19d00
def w8D:_I:=0x128b6e0c59f80e5ff5efb5562f25
def w8E:_I:=0xb95bd492e02e1d8f85b067b1e40
def w8F:_I:=0x326cf5215484f49fbe71ce80a0a0
def w8G:_I:=0x3623f305c1b73f16574c828ed20
def w8H:_I:=0xb1d49926b5b01582918040a10b80
def w8I:_I:=0xfeb0eb186c641d9700f0fbef0620
def w8J:_I:=0x11593dc60b8a850fb4a747aed9ea0
def w8K:_I:=0x28b60ce543b1ec17cc36d2efbc9a0
def w8L:_I:=0xf125ebe40ae198f51777df523ff20
def w8M:_I:=0x4e1b5e528fb8f80fecdb5dea76e0
def w8N:_I:=0x1315780f437f306866ce55357d8b40
def w8O:_I:=-0x41818db91d2424c064f71683ae7d8
def w8P:_I:=0x78f65a325e95266d0a4141bb3960
def w8Q:_I:=0x82ab8643675470a5935751f78860
def w8R:_I:=0x36ed76471d707b5716d530c96e0
def w8S:_I:=0x38ca5c38e66c70f16429f3270d10
def w8T:_I:=0x11db421f70015ca8b5b325869910
def w8U:_I:=0xb03ca19235b74b36bc5ed4cfde50
def w8V:_I:=0x47753ce42d74345bc71db5ea6c40
def w8W:_I:=0x365a0d9b203f5a9b8143c1b9f000
def w8X:_I:=0x86b7cbc31c3bfd50a8266d22470
def w8Y:_I:=0x2b8786da707e342d39d1663ac7a0
def w8Z:_I:=0x23ae603942de1cd49b29adbe84e00
def w90:_I:=0x11f3b7fbb6b07f21f1c3a108b77e0
def w91:_I:=0xad5438b417d708d91efed7443a40
def w92:_I:=0x6d04dc61c142fd327c44da5df00
def w93:_I:=0x1b417a8ef87f30edcdbbc18a6420
def w94:_I:=0x81543a1446d1834e0f3bb7ef5601
def w95:_I:=0x2c941d19908b9dc4173bab214160
def w96:_I:=0xcd24217fa33602cd6fe803a0c00
def w97:_I:=0xeb56eb1e9a5edf51d5cbac3ff920
def w98:_I:=0x4ebdb053746fd66fdfe56dd99b4
def w99:_I:=0x608ddd328ac82fc740e71ae44398
def w9a:_I:=0x37ca12b34bf72b34c8b93bd0f430
def w9b:_I:=0x65d15f2e421829ccb6c1091f58a0
def w9c:_I:=0x21840be7efdc8f39d1f9b08ba938
def w9d:_I:=0x1c45a7206e9cae1944bab3bf12fc
def w9e:_I:=0x6880617628f1ffe7c62976b39fc4
def w9f:_I:=0x1dc140b51344df3b8ae3117145a0
def w9g:_I:=0x54218e8d8a0100
def w9h:_I:=0x8025ac2f4a0000
def w9i:_I:=77191952135165952
def w9j:_I:=0xb4a8e58538fb66
def w9k:_I:=0x1a2215ea795ad40
def w9l:_I:=0xb182316934c100
def w9m:_I:=9691351681934848
def w9n:_I:=0x4540eb9b2d69c0
def w9o:_I:=0x5e7012f371d0c0
def w9p:_I:=0x4e1b8b9aeb0b00
def w9q:_I:=691000592265408
def w9r:_I:=-0x5c48be9ad5c47b
def w9s:_I:=87187478356975360
def w9t:_I:=0x2037165c6ac89c0
def w9u:_I:=0x42601e26a45d80
def w9v:_I:=0x1b1c395b5a57800
def w9w:_I:=72272296476791808
def w9x:_I:=0x1af30af4f8ea2080
def w9y:_I:=0x4fc2f4e78e3000
def w9z:_I:=0x3eafe8466e9de0
def w9A:_I:=0x2f9ce26cc898ce0
def w9B:_I:=0x191ea7961c8a540
def w9C:_I:=5051515181275136
def w9D:_I:=0x52327c8f2ba9000
def w9E:_I:=0x1928c66a8c80280
def w9F:_I:=0xecd404252be9af
def w9G:_I:=0x5909025c01b3040
def w9H:_I:=0xc8f53cb0e452a0
def w9I:_I:=88033330842708560
def w9J:_I:=0x647a9e58722950
def w9K:_I:=5400210653801664
def w9L:_I:=0x8598eafcabf200
def w9M:_I:=79898384846234880
def w9N:_I:=0x75d6256865240
def w9O:_I:=0xc44ba082fb4d00
def w9P:_I:=0x227e8997b1b8580
def w9Q:_I:=0x58de03858a164f4
def w9R:_I:=0x447bd5c21cbad80
def w9S:_I:=0x9453afa9b89680
def w9T:_I:=0x64ab0cfbac96c00
def w9U:_I:=0x224917e7af91b00
def w9V:_I:=0x75f70076737e12c
def w9W:_I:=0x792ea7b6d5c1400
def w9X:_I:=0x25bd299fd2c03c0
def w9Y:_I:=0x4dd41f5a30ffb00
def w9Z:_I:=0x91ec5f5d2f57cc0
def wa0:_I:=0x6beafab03e43b80
def wa1:_I:=0x3f249b3dcf1ce0
def wa2:_I:=79889997433708152
def wa3:_I:=76727913736754164
def wa4:_I:=0x217c84ccba614cd8267000
def wa5:_I:=0xa62ec8cb553556f3813436
def wa6:_I:=0x250552564156bd445f5e00
def wa7:_I:=0x382eedfde05b22152c1400
def wa8:_I:=0x8209dfab6381764774ce00
def wa9:_I:=0x9ec016c114c3cb1d2800
def waa:_I:=0x18ce038e2b3e97bc8e4000
def wab:_I:=0x4f600b608a61e58e9400
def wac:_I:=0xc6701c7159f4bde472000
def wad:_I:=0xd9d824c19c252ee1cb3c00
def wae:_I:=0x2c360bde6d6f08b9e77c00
def waf:_I:=0x1326a8f9dc140e587de5c00
def wag:_I:=0x6623853495c04c829f7400
def wah:_I:=0xcfec23558ad8f22ff8bc00
def wai:_I:=0x152eccc40dcab06046b7400
def waj:_I:=0x47a81cb341162dd45cc7400
def wak:_I:=0x4c9aa3e770503961f79700
def wal:_I:=0x993547cee0a072c3ef2e00
def wam:_I:=0x1a2947bff19c0408de07800
def wan:_I:=0xe225a08262a0d83bfaeb000
def wao:_I:=0xcec36182dfac37c56754400
def wap:_I:=0x2d878a5d297ab61decef3800
def waq:_I:=0x7723f7765e9aa49cefb09dd5
def war:_I:=0x7efa077f70163687f5151c00
def was:_I:=0x83595855b7c7ed3f7154b800
def wat:_I:=0x3adce16fdf9f0913f390e000
def wau:_I:=0x341d7b4e55af0ba3df93b400
def wav:_I:=0x40351530a47778fca4de67e
def waw:_I:=0x6a65a6893a837dbe2d5d8a
def wax:_I:=0x2c82b0022a7fc560410f8b2
def way:_I:=0x3a35c4d3d2e445e06d6400
def waz:_I:=0x1542d6227a686abd1c6af2a
def waA:_I:=0xb82cda66011726a4d36800
def waB:_I:=0x658a818669bfb6c6468820
def waC:_I:=0x1fcd901098d9e5be4e0f240
def waD:_I:=0xa97666206e55830235ba00
def waE:_I:=0x28b1fdd53ef2b0f15961000
def waF:_I:=0x34c0d09a45550fda60126c
def waG:_I:=0x4fe5f1b4bfc76d46add858
def waH:_I:=0x3db4df9690e42a11c7c1d0
def waI:_I:=-0x1068b1189f2854fa1a860369131b8828
def waJ:_I:=0x3037228e6f51dea0c970b07358b09454
def waK:_I:=0x34e94c175798e0b255d6972370ccf4b40
def waL:_I:=0x2e66027f793ff624e03f762d04774afb
def waM:_I:=0x4182ef032513c8521ecfcc719cdd745
def waN:_I:=0x27592c0fb2bd271f38c35ddf33a5e367
def waO:_I:=0x8d9c1e793162aecb14ed3bb0961c7c0
def waP:_I:=0xcd3b3f3e9881536e4dfbfee17886b80
def waQ:_I:=0x505be442b988730bfa667b6ae9264c8c
def waR:_I:=0x4d54aed474bfef92cb146fa05cc6d24d
def waS:_I:=0x41949ec4d49096895e9af1c956147b01
def waT:_I:=0x8e303511662efe9197ddfe2f8c419940
def waU:_I:=0x42efc8d972225e4a015776e0b2f09840
def waV:_I:=0x9613659006d048cebb5f108c45a9a100
def waW:_I:=0x1fc0d22b0dda8870dd8535518fb1c7b0
def waX:_I:=-0x22d57824fd6a85b533234bbddbc095a80
def waY:_I:=0x3a2e81ab0be62c68ecc9cd94dba6ed26d
def waZ:_I:=0x1a8d45b6b94280c613ec7b311c255740
def wb0:_I:=0x1280c45beb0e63ae86c88648e8105dacaf
def wb1:_I:=-0x101260da251b4a35987ae57bc83adc1c
def wb2:_I:=0x834588c4f942a7d0d4301b4898dc414
def wb3:_I:=0xd35b15d27fcffab34a7f4a519b498f38
def wb4:_I:=0x4962fcd044368ba86a11c23c06351750
def wb5:_I:=0x1c4d8a30c44adf70c8cec32301774cec
def wb6:_I:=0xf2f6827172f4a69d98026aad1bd13a0
def wb7:_I:=0xe2030dd268ad800fae1ec7
def wb8:_I:=0x2ac4cd25060e8f8031ff6b
def wb9:_I:=0x8db8ce8676954c7e140800
def wba:_I:=0xefe2cabe330c9bc9b9f000
def wbb:_I:=0x38ee1da2e18db2ce62dd000
def wbc:_I:=0x2038761ce6905dfe6da0800
def wbd:_I:=0x8ec141100c13da29b357000
def wbe:_I:=0x12b0ba9065b8d42ba380000
def wbf:_I:=0x3bcf21ce124f73bed8000
def wbg:_I:=0xa171fba071ccae5556d7000
def wbh:_I:=0x2f95c05aaeb148b8911d000
def wbi:_I:=0xa344b39e33fa0614a1d000
def wbj:_I:=0x24812c6206acfe653b560000
def wbk:_I:=-0x150eeca342d670489c7a48c0
def wbl:_I:=0x85ed98b4365e6acddafa000
def wbm:_I:=0x18048fa3906deaf2f3c67000
def wbn:_I:=0x64c3016cb6e895b790c3b0f
def wbo:_I:=0x20159c89ef327162f4e8640
def wbp:_I:=0x3352b2778fd63ff47e9d000
def wbq:_I:=0x1caa8fe0ac18dc9bf9cf000
def wbr:_I:=0x405cd155d18c8448a4901c0
def wbs:_I:=-0xabff5f4408952ba7dada000
def wbt:_I:=0x1c31e821e944e8284b02ec00
def wbu:_I:=0xd7a310c53bc70d24faa6c0
def wbv:_I:=0x4477aafd93ca90b8643f440
def wbw:_I:=0x181035677365d50a37ae4b00
def wbx:_I:=0x163741a6dbb2493064e03000
def wby:_I:=0x80ff8773066fe0bde423800
def wbz:_I:=0x3197afbcd4979d4c24061000
def wbA:_I:=0x3e5e76bee01c6f487c289400
def wbB:_I:=0xc7298ec7994a4200
def wbC:_I:=0x3d4fb7643b54b200
def wbD:_I:=0x8ca4e0811779100
def wbE:_I:=0x14b7246bd253d2900
def wbF:_I:=0x101383d93ad817d00
def wbG:_I:=0x2f4670c5e5c0b400
def wbH:_I:=0x5e07b037ee892b00
def wbI:_I:=0x174fd11bb60ef7300
def wbJ:_I:=0x15fc51f1f7902e500
def wbK:_I:=0x64ad85730b5ee900
def wbL:_I:=0x352ea9d8e6adf00
def wbM:_I:=-0x84f60c4ffc03476e
def wbN:_I:=0xe633b86d54d49000
def wbO:_I:=0x9a8f784e7d12c000
def wbP:_I:=-0xc54869ad1d5f946e
def wbQ:_I:=0xae3f7b0da858e200
def wbR:_I:=0x181f0ba9c5615a00
def wbS:_I:=0x798701c1bed780
def wbT:_I:=0x18b57c483919080
def wbU:_I:=0x1daf3fe1d80ce600
def wbV:_I:=0x8f22536b9af80600
def wbW:_I:=0x7d4470bb69eca00
def wbX:_I:=-0x1eee85e018fa64d26
def wbY:_I:=0x5a64a7411db0f6c00
def wbZ:_I:=0x51b8e4f4c738900
def wc0:_I:=0x9dfd1f3a03721c0
def wc1:_I:=0x25aff27c3c9980
def wc2:_I:=0x2b333689dcf133a80
def wc3:_I:=-0xa43baf996d5dc4e2
def wc4:_I:=0x41b8b6227738d3c00
def wc5:_I:=0x1a036c8eee34b218
def wc6:_I:=0x1ed67a9c7d9eeb400
def wc7:_I:=0x3171f6ed62408fa00
def wc8:_I:=-0x4367c0e8cc84e72fe
def wc9:_I:=-0x16e5a89d3d8df731a
def wca:_I:=0x102f378a9b4d32c00
def wcb:_I:=0x1a59ddc2ced22842e
def wcc:_I:=0x6f18c41adbf87d2
def wcd:_I:=0x13d30b0a29de35c00
def wce:_I:=0x544e246ca1eb6400
def wcf:_I:=0x14e13405256cea7a
def wcg:_I:=0x212b686a093e8c000
def wch:_I:=0x15177c5bfe6506600
def wci:_I:=0x1c2f6584f757b24e
def wcj:_I:=0x12d6cf69c4848bd8
def wck:_I:=0x2d85fdfa20dc37aa
def wcl:_I:=0xa5c33dd09470a7
def wcm:_I:=0x14ba2cc8b7421cc00
def wcn:_I:=0x4f1cbe489d341900
def wco:_I:=0xf2cc8002ed823300
def wcp:_I:=0xba740a1291ad5ec00
def wcq:_I:=0x4f2c5e2fcee244e00
def wcr:_I:=0x779ce3abd4391e700
def wcs:_I:=0x181cb47213f55658da
def wct:_I:=0x92d3115e48b2f5500
def wcu:_I:=0x1724182729f0f9d600
def wcv:_I:=0xaa5aec99186047000
def wcw:_I:=0x6cb6d0b7ba091d76
def wcx:_I:=0xcb9469d7efea7dd8
def wcy:_I:=0x48aa4497f5ff3ff8
def wcz:_I:=0xaf971cc4c7e3b222
def wcA:_I:=0x43bcde20e0425c900
def wcB:_I:=0x27f5ec9db61203b
def wcC:_I:=0x1dea3f8a01c1d700
def wcD:_I:=0xf9e056a4fd597400
def wcE:_I:=-0xc5888f5a7c98a30
def wcF:_I:=-0x41d82fc8d432e10
def wcG:_I:=0x5b9f19dd7d12d600
def wcH:_I:=0x7ac6866a9f128d40
def wcI:_I:=0x1eb1a19aa7c4a350
def wcJ:_I:=0x60571c56f4ee238f25121379a3a0
def wcK:_I:=0x112a34f63933268b37229f3ef260
def wcL:_I:=0x5a66d2aa6073caff559435a0da60
def wcM:_I:=0x256169afa5fa3c9aeb841b5d3a64c
def wcN:_I:=0x109af12535818044ca14287e52be40
def wcO:_I:=0x84d78929ac0c022650a143f295f20
def wcP:_I:=0x1c269aa8a07c87f890de8ab8d2b0b
def wcQ:_I:=0x1d491937b3f9ca64e99d3a7f6827
def wcR:_I:=0xc2644b4e0774196430be67313746
def wcS:_I:=0x69db607573e97f20e9c277de31b3
def wcT:_I:=0x11a8152546d69da5deb6f2796aa6c0
def wcU:_I:=0x4810fabbf2d6b216706ca3ceb900
def wcV:_I:=0xc762d8db02301fd2c3caf62512480
def wcW:_I:=0xfa4bdf32c990db4a4f594f2acb700
def wcX:_I:=0x163fae1ca08729d8e8e36e96de9ec0
def wcY:_I:=0x550dc06157760faa1aa598fd04120
def wcZ:_I:=0xd3d326bf692a371c9947649c0c8e0
def wd0:_I:=0x37386d0a4374c4aba357deebde60
def wd1:_I:=0x12477d93b8d0ca99e038b5be8a2ec0
def wd2:_I:=-0x3ea52f90139b9e53dbc6a6a3db6d8
def wd3:_I:=0x14359bef15130b7c3dd7b78eacfa0
def wd4:_I:=0x271fc1223643a3146d4955fd2660
def wd5:_I:=0x560291f73bcbbcd4a143f39914
def wd6:_I:=0xceefe4d96136d4fbd88265ee8c
def wd7:_I:=0x1229ac0b76ce0472c15b0e8741d0
def wd8:_I:=0x52d114e676a8f6bc808f5c4b490
def wd9:_I:=0x2c2d240835f703bc82acb2564b8
def wda:_I:=0x774ee978305ff2aa9867039e0f90
def wdb:_I:=0xe72d6535380a9c79ad931538940
def wdc:_I:=0x16856485f9983f1f740897b1bba0
def wdd:_I:=0x1ae6a84c43cd6220877dd5931bb0
def wde:_I:=0x8128e32a6179557d92f665e3260
def wdf:_I:=-0x1a2351eb9adb5c32e123acf1c6e8
def wdg:_I:=0x1913fc5f280f93988a8fb79fc2b84
def wdh:_I:=0x591f2ea74c89ad306375e988d2c60
def wdi:_I:=0x3ca6329930818830293610891420
def wdj:_I:=0x12e2cf745eb4c2eacf5e362e39189
def wdk:_I:=0x13a5b2f185b48b062196d9791efd
def wdl:_I:=0x826a2c0a38d93b294ad3fdf06922
def wdm:_I:=0x47049834df962b2986247dc8ea41
def wdn:_I:=0xbd875e1eb794c99680c8f3ac5ee40
def wdo:_I:=0x58ea4c935ad80ac148c0205085c0
def wdp:_I:=0x24f83ad94d18e8e70ee1c90544e0
def wdq:_I:=0x1f0159354143eb3c5b666a7ddf70
def wdr:_I:=0x15f9b0dba65c967928449b13b3020
def wds:_I:=0x8e5fa07eeb4976ad30de40c47640
def wdt:_I:=0x105e4a4e1528016f52bf6815f22c0
def wdu:_I:=0x2b1c135c179b2bc4afbe92a51cab
def wdv:_I:=0x59796d8e1140142442376d6075e0
def wdw:_I:=0x7c117bc4066309ec7b531a5e3bff
def wdx:_I:=0x5f5b01a3200c5beffac2205e01f
def wdy:_I:=0x10043fcd43ac679d149799b32b01
def wdz:_I:=0xaca3c75fe7930ae3f8ed514a0fbf
def wdA:_I:=0x1eed45bb8945f1892c7456dd34ff
def wdB:_I:=0x6fb827afca34881611404c7c3410
def wdC:_I:=0x13b9457f6f31721bc532d3a1f7823
def wdD:_I:=0x3e3973461861e2b0d2a1dc665ed8
def wdE:_I:=0xc87b85917e44af77fbaf37072648
def wdF:_I:=0x4850c736ace4581199e61ec45e48
def wdG:_I:=0xe998280005d6e40
def wdH:_I:=77237094706971264
def wdI:_I:=0x4cda742cb380700
def wdJ:_I:=0xfd7ed581b9b6fc0
def wdK:_I:=-0xebb3820adf797b
def wdL:_I:=0x3870a0c39163700
def wdM:_I:=-0x1a1b7903f3ff7f1
def wdN:_I:=0x1ba80c9019d1a00
def wdO:_I:=0x30249cfebcd7c00
def wdP:_I:=0x35ac9f81f534e00
def wdQ:_I:=0x516573e53acf8
def wdR:_I:=4795738178307976
def wdS:_I:=90915547198787680
def wdT:_I:=0x532c20f8cd9020
def wdU:_I:=0x8bd334bf7a200
def wdV:_I:=0x39a2eadaacbb80
def wdW:_I:=7753591342661440
def wdX:_I:=0x5e27ee485dc6c0
def wdY:_I:=0xd8108b5bfc6c40
def wdZ:_I:=0x16cc205fe76d5ca
def we0:_I:=0x38336fa9fd0390
def we1:_I:=0xcf6c5e38c1a4300
def we2:_I:=0x26ae35cae86eb00
def we3:_I:=6073937786174048
def we4:_I:=0x5d37787fa6c0
def we5:_I:=0x5e110bf09cfb100
def we6:_I:=-94729195984889255
def we7:_I:=0x1abf3371af37040
def we8:_I:=0xb9b1107402e380
def we9:_I:=0x319d3ab471e3c0
def wea:_I:=0x549e3a80140dc0
def web:_I:=0x59905d76d86e80
def wec:_I:=0xd17cb447d040
def wed:_I:=-0x5f8eb16bf5057b
def wee:_I:=6016671674311232
def wef:_I:=0x35d6fa97df4800
def weg:_I:=0x5a1ee7d880c0800
def weh:_I:=0x19d3c776db853a0
def wei:_I:=77254438097190400
def wej:_I:=0x18e3d9315692d00
def wek:_I:=0x8846f61281cafc
def wel:_I:=0x28d5c4a752cc04
def wem:_I:=0x20dcdf63ddfc740
def wen:_I:=0xb9ba61e0924200
def weo:_I:=-0x539cbc50a99ecc0
def wep:_I:=0x8a202ae94b2cbc1
def weq:_I:=0x84ac84b60480a00
def wer:_I:=0xbee71932f35ec0
def wes:_I:=0x3e2bc0bf684a940
def wet:_I:=97183004578784768
def weu:_I:=77927044008201585
def wev:_I:=87253408118425856
def wew:_I:=0x63a02398fc29c0
def wex:_I:=0xb13c46df0e8e00
def wey:_I:=0x1cb9969576d7500
def wez:_I:=0x19fd1422db06000
def weA:_I:=0x9c6ac8666dad945
def weB:_I:=0x29d598861ad0aaa
def weC:_I:=0xc34571ca21bb2c
def weD:_I:=0x1b9903e6c5a47d4
def weE:_I:=93427712550821398
def weF:_I:=0x8d03ae45f77014390b9c00
def weG:_I:=0x663f928aec1dca424d5200
def weH:_I:=0x1830eb0d0f147fdf8ece00
def weI:_I:=0x988c95dd89f4252e047000
def weJ:_I:=0xf80c238db071ed5d8e800
def weK:_I:=0x23a91f8dfa51ef2b882e200
def weL:_I:=0x1eb72ebf278b6b3cfd66800
def weM:_I:=0x54560c16930803e77d4000
def weN:_I:=0xbc7473eb8629306ae45e00
def weO:_I:=0x274aac39ce6b1a421185200
def weP:_I:=0x2941f041f9ec6bb9ed0e800
def weQ:_I:=0xca18f5e01df203df65ce00
def weR:_I:=0x6d240fa4be469ba40b800
def weS:_I:=-0xdb7158f05aefe3321dc410
def weT:_I:=0xdf0e6d0085ac2f4a8a3e00
def weU:_I:=0x4681d722fbb80a1c85ce00
def weV:_I:=0xbd658460159913f8293800
def weW:_I:=-0x6c9779716431cdc9a945b0
def weX:_I:=0x12e30c5ddf2f249a90ad000
def weY:_I:=0x27ad70aa816bdbe787ac00
def weZ:_I:=0x94d4155503778e6b558000
def wf0:_I:=0x55c94ff7802cdb1c24000
def wf1:_I:=0x1d20541a4a8795cbfb93a00
def wf2:_I:=0xd3dedab286c241ba87000
def wf3:_I:=0x12544be9fa48d83e957e000
def wf4:_I:=0x3066f95df88b7f93976b400
def wf5:_I:=0x2eebb5e167410cff3d6ec00
def wf6:_I:=0x268d4a875c07d38f37af400
def wf7:_I:=0x2995870ab87d006011e7ec1
def wf8:_I:=0x52f17ea44090962285b000
def wf9:_I:=0x179e27e29dacd8f9c8717000
def wfa:_I:=0x338640696788f5a1a71149e
def wfb:_I:=0x55615fb6d023fc9bc596ea
def wfc:_I:=0x23b7e2931ef19811310c792
def wfd:_I:=0x110fb551656398065f7ee8a
def wfe:_I:=0x2f3c4fc53b59b1f390e2e000
def wff:_I:=-0xdbe7d80804749065ed422b0
def wfg:_I:=0x53f93b1e57bece1a539000
def wfh:_I:=0x2d165e00f1473a04bb9000
def wfi:_I:=0x3225c8399d7e71b10b7340
def wfj:_I:=0x3c67fd9828997cf786880
def wfk:_I:=0xdb654bfc110931669218380
def wfl:_I:=-0x31915148f48afa7f4d6e9d0
def wfm:_I:=0x32ee6ad9fe0056160de140
def wfn:_I:=0x2fb2feff872656760200
def wfo:_I:=0x45d54d1f7972b922bc54c00
def wfp:_I:=0x223789d1d477326f125f600
def wfq:_I:=0x3c4903ed61d0368ca9afa00
def wfr:_I:=0x308c5c5c14aed53324eda00
def wfs:_I:=0x64af50932f60dd6e538e200
def wft:_I:=-0x4d886c66c183c48a004c30
def wfu:_I:=0x19fb5a94c46ddeaf43fc800
def wfv:_I:=0xcbb9ab67f801585837850
def wfw:_I:=0x772f2f85edc042f2f44200
def wfx:_I:=0x18e3cd78554406dfc349200
def wfy:_I:=0x1b68aafdc3babb99cf71c00
def wfz:_I:=0xa706a89261207bd60f6c45
def wfA:_I:=0x22c5dd94ca17e40060ebbb
def wfB:_I:=0x202461e696ac01bfe775800
def wfC:_I:=0xa4157d751c783622fd4400
def wfD:_I:=0x23c7cc30f2530ecfd90dc00
def wfE:_I:=0x1051ac4e661185ff0a5b800
def wfF:_I:=0x10d116d7eb26694e916f200
def wfG:_I:=0x3947bbe00265e02cd309c00
def wfH:_I:=0x33d1f70d5c0dfc8778c66d1
def wfI:_I:=0x1724f46159974cf64923adb0
def wfJ:_I:=0xe5dfc08ab2b62e13265800
def wfK:_I:=0x9779a393861c3eee28000
def wfL:_I:=0x7640b08af01c8342a63800
def wfM:_I:=0x22c63884abf4c509c884400
def wfN:_I:=0xd4341165b05b0e44c3000
def wfO:_I:=0x1c63c1284351469baeaa400
def wfP:_I:=0x4489be58382cac0facae2516c1feb200
def wfQ:_I:=0x83b0bd61eb16187d476b6cc9fc4dc1c0
def wfR:_I:=0x578e9a5da1a6c0fffd983cec06663ec0
def wfS:_I:=0x29496f148fddb51349d7f16490e5eadc0
def wfT:_I:=0x582f7ed191fecbd3e465a69066aaed2c0
def wfU:_I:=0x1c382894fb84bc1ad87272bd917e6060
def wfV:_I:=0x55bfe3e76f25865be6f918b46944d880
def wfW:_I:=0x25e04a032924967039062c274a49db8
def wfX:_I:=0x70a08e6cbef4aa1ef406e2766858268
def wfY:_I:=0x8d68e3c9e47d8465c36fe053ac8193a0
def wfZ:_I:=0x111ad5c7dac5d4f7e780c003e9ef90560
def wg0:_I:=0xeffe333753d05f597825e40144fa5480
def wg1:_I:=0x6af6182004d3138487189c4c89b2ec40
def wg2:_I:=0x25d045095d5d04dd1d95720752e184c0
def wg3:_I:=0xd23cbe0221a9dc3f0d066682d485ae0
def wg4:_I:=0xfb1894a376a382b781626f4ea543eaa0
def wg5:_I:=0x76fa6461aa447279c84904733bfdc7e0
def wg6:_I:=0x8a37f24f8890924c1f98a4585f4a6920
def wg7:_I:=0x38705129f7097835b0e4e57b22fcc0c0
def wg8:_I:=0x85ee7c6f3538bfbea155785cd9ea7f94
def wg9:_I:=0x44cfb922451c2dcad067e7a79c29dcc40
def wga:_I:=0x80e278b76d3fe49f527764b5eff6092b
def wgb:_I:=0xb5f9ed419fe19e39720854580911d15
def wgc:_I:=0x6d4d089d6246503a485792fa3a222257
def wgd:_I:=0x92f9d35d48a8a90bd1fec046007235f40
def wge:_I:=0xbcc1404dd7eb40720ab79784c95de600
def wgf:_I:=0x21078c107317c40f6e465ab6da5188b00
def wgg:_I:=0x4a763a123dbd3b1df6cb513562457ec0
def wgh:_I:=0x7cea2422214ba078a6ee54cae6766ac0
def wgi:_I:=0x1120655e0318c48b3b6354ed95b74803
def wgj:_I:=0x874991de04d56366c07f71f0879994c0
def wgk:_I:=0x4cca7656ac2c6a408b387fbde9da12c0
def wgl:_I:=0xff265fbdad0b804f56acb76083b42fd
def wgm:_I:=0x9b0f71bf0deccaad2f79221db6e14cdb
def wgn:_I:=0x3923e32a3c6e6ab2e03bce024d594aa8e
def wgo:_I:=0xa5c1b39eed6de08af64129063afee3c0
def wgp:_I:=0x4a164e15bcd508b64c4ff00a9586b700
def wgq:_I:=0x709169f1796d485afaef2fd4dc1ff980
def wgr:_I:=0x5c5abbc66bebe957b57030dcdbc3bd40
def wgs:_I:=-0x38705129f7097835b0e4e57b22fcc0c0
def wgt:_I:=-0x55b759e0c5e6e11dd7e4c7e98139eb4
def wgu:_I:=0x43dc5f12fad198344b8de6c6c8b12296
def wgv:_I:=0x679c11f84beb06584dc3000
def wgw:_I:=0x4d1324c93dbf5562db45e00
def wgx:_I:=0x122439ffb393faf174ce200
def wgy:_I:=0x72f214f80b30b272c720000
def wgz:_I:=0x193b6242efb984d48320000
def wgA:_I:=0xbae749a3f93849b4630000
def wgB:_I:=0x1a9f50dde98b3ef15b9b4800
def wgC:_I:=0x16a8ea87b347f76817d9c400
def wgD:_I:=0x3f8c13eaf3746afac580000
def wgE:_I:=0x91f7a563f663d3bb37cb800
def wgF:_I:=0x25c92088c4973824d649625a
def wgG:_I:=0x1d590ed6b7a9457aa57d0800
def wgH:_I:=0x1e9a6d0511b684c77089c400
def wgI:_I:=0x1a48865b0f0bea5d5dec0000
def wgJ:_I:=0x9c3f3f3361897ba004eb800
def wgK:_I:=0x1e18e5cb6055954e323d183
def wgL:_I:=0x13cdf4ab0b2c0eb4a0038ff
def wgM:_I:=0x9c0bf6c633cb8be8348699
def wgN:_I:=0x523cce7b592d3f26690000
def wgO:_I:=-0xa44899bb0ec91295f83dcc0
def wgP:_I:=0xa6c01df43126359eee01800
def wgQ:_I:=0x33ce08fc25f5832c26e1800
def wgR:_I:=0x8be485f7b312fc3b375f400
def wgS:_I:=-0x50cb120d17a87e0c44b5040
def wgT:_I:=0x4c4fe07ac7566ffd136ee00
def wgU:_I:=0x8a75500b2cc8112c4ae200
def wgV:_I:=0x13d31c70c111da8ef33480
def wgW:_I:=0x77409fe575029896705d800
def wgX:_I:=0x36efcdd0d5d1761f9acb80
def wgY:_I:=0x4781b5f5efa4639fc8c1a00
def wgZ:_I:=0xc29d6212d015aeb80f3e400
def wh0:_I:=0xbc5cfaab86c9c935758dc00
def wh1:_I:=0x96b9845ab6262c433dc1800
def wh2:_I:=0x110e579311a0b40267d67548a
def wh3:_I:=0x138a83f8aa3b98f61f47600
def wh4:_I:=0x5ee97365448e956d9a460000
def wh5:_I:=0xd95e7ba0626a19df6ad5aeb
def wh6:_I:=0x134e2ad27d66928d6be6d93
def wh7:_I:=0x8f0858d350aff86dd8fd487
def wh8:_I:=0x4670112b3e7da80a97b5a51
def wh9:_I:=0xbdd2e6ca891d2adb348c0000
def wha:_I:=-0x36c06742142d8a5663a456c0
def whb:_I:=0x2cdb595a8dbb96cf220000
def whc:_I:=0xb8a285e342863cedc39700
def whd:_I:=-0xca28dfb8e80a9c52aafc540
def whe:_I:=0x21f1bd5a09e4cf29658c00
def whf:_I:=0x10f8dead04f26794b2c600
def whg:_I:=0xa2b15a09f1977d494ee1c00
def whh:_I:=0xa1e7cf88e70917cea5e800
def whi:_I:=0x217b662d0d979ab376be800
def whj:_I:=0x175deba6e5e22354ded05400
def whk:_I:=0x3176dae715e1666bd7cd40
def whl:_I:=0x944f795f13faf40b94ede00
def whm:_I:=0x7c4bec1b7360ee9ee11b000
def whn:_I:=0xf02384a44604363f063cc00
def who:_I:=0xd2fafd7a4e4a4c45a9f2000
def whp:_I:=0x76b080f021a97bc4fcdb000
def whq:_I:=0x28398eeed2ea4e911ebf000
def whr:_I:=0x20a1f7e72a1d6bc8db1d000
def whs:_I:=0x89abf8820a19030a70ddc00
def wht:_I:=0x9761016195f5e663a62000
def whu:_I:=0x17efa5cbe56df77ed84cc000
def whv:_I:=-0x175deba6e5e22354ded05400
def whw:_I:=0x286fa7370055bd4e44946cf1
def whx:_I:=0x230b5dcebeba8dd1d290000
def why:_I:=0x1387e7e66c312f74009d7000
def whz:_I:=0x213066570a723d54721a4000
def whA:_I:=0x119a7b0f881a1ff91a277000
def whB:_I:=0x3c959a90471e2599fa425000
def whC:_I:=0x31423bfeaa42c032bbebac79
def whD:_I:=0xa890c40f213d2801839b5000
def whE:_I:=0x715b619a4dc5a86e82dc270e
def whF:_I:=0xae232b8676cf1568f3318000
def whG:_I:=0x4ed993112d23bf1819c40000
def whH:_I:=0x4523d8d58d8e3e4636689400
def whI:_I:=0x5a4ab1622100bfea96b7489
def whJ:_I:=0x804e676f122bae8095fe41
def whK:_I:=0x3b69de0121842c1de00aafd
def whL:_I:=0x1d423e4529b62a3b89d93cb
def whM:_I:=0xf6b66b720b87bd733b0000
def whN:_I:=0x42a50475db781d88f58bc00
def whO:_I:=0x12a6d44bc38d2d662b4a000
def whP:_I:=0x94e770390b0c350598a000
def whQ:_I:=-0x33dd0b7f533bfe5ffb75600
def whR:_I:=0xadc2c7028942550ab8e8400
def whS:_I:=0x402b3913de64e2c5e9d0c80
def whT:_I:=0x4299856be07c15701b6600
def whU:_I:=0x943ee7ec81a3e1e338a7a00
def whV:_I:=0x3806a3d61143bfb6fd2bc00
def whW:_I:=0x2102d3478a0f419594d498b5
def whX:_I:=0x13f884daab9adf37e5fa8e78505e0
def whY:_I:=0x7c0564d5050facf16d99a9f77dc0
def whZ:_I:=-0x39c9b2d73218eb26d1063b8c99
def wi0:_I:=0x14ffe04d046b626d2bb246ff3f5c60
def wi1:_I:=0x32289d10c94324b5d6801b332e740
def wi2:_I:=0x12c6ed88e87feb8dce9d243d7fa4a0
def wi3:_I:=0x3965bb7c8c75a8a6742b51ed833e0
def wi4:_I:=-0x17d9cc74a74a2f2750972ddfd9e80
def wi5:_I:=0x4630592a3809dd6f0e36b119ebb0
def wi6:_I:=0x3c7b2d192f4a93368520a0dd9cb0
def wi7:_I:=0xb95cda2c38c1edfeb4c02f11c50
def wi8:_I:=0x726eb6697d5500f56f917af8fa80
def wi9:_I:=0x344d865979c88c402db6c4bf6fe0
def wia:_I:=0x2a5dbbad8a7e4edeff24d72a4180
def wib:_I:=0xd7066cea157d58139329e0feb20
def wic:_I:=0x15a9ed4d5040616ee06833f81ac0
def wid:_I:=0x9ce8930c6d59a4c089244e3e4fa0
def wie:_I:=0x2c8cde959c8494d329ebb2f6b340
def wif:_I:=0xcaae759d05e20b891c2b4c3b80a0
def wig:_I:=0x1b447bb54bf6412af9402957a82680
def wih:_I:=0x1a350d3e699b5353287877cb0c1e0
def wii:_I:=0x68717b6c3f7063ab4c0dbf5ed6500
def wij:_I:=0x511f78d8d57321ce209c857857920
def wik:_I:=-0x9ad352e030ad16695645ffa93eff8
def wil:_I:=0xb1fd15f9c50e091bab3e5233480
def wim:_I:=0x4b3077a1c60cbfa4773a43be0860
def win:_I:=0x4e74498636acd2604492271f27d0
def wio:_I:=0x65573ace82f105c48e15a61dc050
def wip:_I:=0x43e8a1f6deba36972d8e672e48b40
def wiq:_I:=0x121055504deca6aad6f363a6ceae0
def wir:_I:=0xf1954f4467b324fa7448344ba340
def wis:_I:=0x1aa232fde8edeea67e7082416a0
def wit:_I:=0x6246dd132c78bd337de09ea233a0
def wiu:_I:=-0x839e6a5e468bf6efa53efb21c680
def wiv:_I:=0x1feee2a7b35bbcf1470de909ee0
def wiw:_I:=0xc0dfaa1a42402acd94f65028b20
def wix:_I:=0x2f10345eca53f48a67bf386ca790
def wiy:_I:=0x6777f26cb09b6a7dec4132f746
def wiz:_I:=0x15dc2d412fc12a7af695ad34e1960
def wiA:_I:=0xbc55371dea316dfbfda70f517020
def wiB:_I:=0x2a09e0dfd1fd51b1640c25b476be0
def wiC:_I:=0xac0523ee779779a94287e73228
def wiD:_I:=0x1ff3071080df3e162d50e974ac2a0
def wiE:_I:=0x25da8b6dd2347e2eb42b0b820dc4
def wiF:_I:=0x868602cc3991056ad9c078a7e260
def wiG:_I:=0x1c81d3b47ba1c0c7dd3c17d1d899
def wiH:_I:=0x1da7ff9cdd23d6ad7b2751ebf4d
def wiI:_I:=0xc4da38d0a3179817afbd92a0042
def wiJ:_I:=0x6b3268292ad9025ba8ab017c8d1
def wiK:_I:=0x11e14c807b954826596ebb36e7240
def wiL:_I:=0xf2b46cbbdfd6abc22b1c0ae5380
def wiM:_I:=0x817a95e49101fb9d3e62da87fd160
def wiN:_I:=0x2cae8c89413b6bedfe572a074de0
def wiO:_I:=0x20594e1b70a25184966a6c8965aa0
def wiP:_I:=0x42ea369e87e7299799d6c85cf0330
def wiQ:_I:=0xd1c8fcf82a5027bfde7f0d1bc3320
def wiR:_I:=0x28e721f23010132cc49d3674a220
def wiS:_I:=-0x202d77f4a14739e98d1c659420698
def wiT:_I:=-0x1b58e9e1fc9ab3581ed69d370a08
def wiU:_I:=0x50d4ad7510f0cb3064e3db14910
def wiV:_I:=0xa86cdd548b1d620b7db90f3fb6c
def wiW:_I:=0x39c9b2d73218eb26d1063b8c99
def wiX:_I:=0x187d1ebc17624c324fb336d89e6c0
def wiY:_I:=0x8fc722176c0569422000199aeb40
def wiZ:_I:=0x844182b1396ab301c07fd0143620
def wj0:_I:=-0xd683f7078e47986c591f8693868
def wj1:_I:=0x13a342ac609484b8c7b7323c39dd0
def wj2:_I:=0xc6624409d6200c82a0bfb81e5130
def wj3:_I:=0x173b67cbdedf7155bbfbe8f628b70
def wj4:_I:=0x2ee20c927b3fd64a53df968d23550
def wj5:_I:=-0x1df06fc6a011cfe6fda1f26bbf2c
def wj6:_I:=0x6345427694e1915619455f171b0
def wj7:_I:=0x75f6a145f5933f75a9c7a7cf6bd
def wj8:_I:=0x87c1d43dad758d10f3ac0c29cb8
def wj9:_I:=0xde0224e79c7e6d00e05f8b39c88
def wja:_I:=0x2d61edb33a6f9db02c7945659ad8
def wjb:_I:=0x59c66c35a733da0e868938378278
def wjc:_I:=0xf2246b6f9ad1d68d218da5fafde0
def wjd:_I:=0x4422faf8e0c4e320dde714b6e594
def wje:_I:=0x335016ab44eff49af49f5e1352ad
def wjf:_I:=0x1625599778bf744f76f886e533aa
def wjg:_I:=0xc0f45516e6b9d10b62cd6913645
def wjh:_I:=0x202f234dab3fe8450760ea9606740
def wji:_I:=0x7378065612f942649eeaf56faf60
def wjj:_I:=0x59e066202efca53bc876359d40
def wjk:_I:=0xeafd0ab87a2fe2ac9a03360a5be0
def wjl:_I:=0x78b27edf344c110f90b5284e72b
def wjm:_I:=-0x1ae79a28d850344891f34b54c6e0
def wjn:_I:=0xcee3ab19f622627861128c6a368
def wjo:_I:=0x1deccebc8d1148af822dbd67d628
def wjp:_I:=0x12c64650472526a3213226a63cdeb
def wjq:_I:=-0xad5438b417d708d91efed7443a40
def wjr:_I:=0xd666eeb6f6435eb07d7dde743e60
def wjs:_I:=0xae257a96fba104f2b4a726f5c20
def wjt:_I:=0x3d94e1c945fbc1a7e9efc0d60921
def wju:_I:=0x9e2fa269bda68de8d9d842cf8e20
def wjv:_I:=0xbbe2e17825fef1204b200f7405a0
def wjw:_I:=0x34b0f25c43d055cb30f7fc89ad80
def wjx:_I:=0x59aeae22a77920e1ffe6443ac8c0
def wjy:_I:=0xec96ea285e7ac5afd25a590eae0
def wjz:_I:=0x33aa0f70c327c5c3aefedc4b8ef0
def wjA:_I:=0x58e932906a47b3e8e4c295e3f40
def wjB:_I:=0x3bb8613f11be1444a21cf1f56b40
def wjC:_I:=0x8c6ca18af720fbda662f0aebd161
def wjD:_I:=0x820ce2367c41290ad692fdc2b4a0
def wjE:_I:=0x3683ae7c2b4895ab4f993eccc940
def wjF:_I:=0xc52be486f084da25a4b4301c1a0
def wjG:_I:=0xaa4e1b032230df54a71b487506e0
def wjH:_I:=-0x608ddd328ac82fc740e71ae44398
def wjI:_I:=0x29a066eb6d57b4702a11ea1ad598
def wjJ:_I:=0xe45871ea4a7bf2b16874fdaa2f60
def wjK:_I:=0x5bc3527bb27a1947e32afa138520
def wjL:_I:=0x2b5966cc0f0841dc670b6dd8c5a0
def wjM:_I:=0xd500522b6c2ad488f5ef01c70c00
def wjN:_I:=0xcdb96b68b8362b0e2582d88c9c23
def wjO:_I:=0xe916634dc37611476030e1558cc0
def wjP:_I:=0x2813d6bfe94449bb5e314a773240
def wjQ:_I:=-0x86102f9fbf723ce747e6c22ea4e0
def wjR:_I:=0x197457cb90860a732db04247d628
def wjS:_I:=0x56dd6d0d265e2f47640690bbf978
def wjT:_I:=0x106959aed8e1e85b806f3bda8da9
def wjU:_I:=0x1359ec73ffe9ea0f58f9ea482dd8
def wjV:_I:=0x6d5725b5cb9fb494d423401e9c64
def wjW:_I:=0x67ac10667888a7506902b86b03c
def wjX:_I:=0xe9b9492ab4a32e822433c1ae07c
def wjY:_I:=0x16ce42f6c94e33d3176346417a14
def wjZ:_I:=0xf6a6149d78d2877ba23d921ea2b
def wk0:_I:=0x616c9d85b9f5a965fae075c55728
def wk1:_I:=0x2661b5a7d5d904066316b8134252
def wk2:_I:=0x49a9d8d1429e13bc0a2f4e7e14ec
def wk3:_I:=0x2cb1d8ad928c0428a9f1af2aaa10
def wk4:_I:=0x44fb1086f6163e699fbcabf1fca
def wk5:_I:=0x9834aefcc3400803f252500cbb39
def wk6:_I:=0x16511f9d493a4c53e54aa5ac9320
def wk7:_I:=0x14698c38beda07c75e725e8ba838
def wk8:_I:=0x3e6720a1910cd7ae48a6458b240
def wk9:_I:=0x1040a4ae2a0184abec0f5a549180
def wka:_I:=0x13369f92e6c9be8adf143baf7bf8
def wkb:_I:=0x175a9daa9e35f9bf0551faff5fc0
def wkc:_I:=0x237f9afd51f1f5cc2b45d84f1a2f
def wkd:_I:=0x10e329587a46f001ea021397ede8
def wke:_I:=0x2e4220c4bfd60c7239f19d4679df0
def wkf:_I:=-0x29ba6e79e7893632ef56b0
def wkg:_I:=0x20ae19c25a0aec040177a00
def wkh:_I:=0x1df4dd949e8e2f5ef82c000
def wki:_I:=0x69ef6d59436120dd43800
def wkj:_I:=0x32c600a7707fc3f7f83000
def wkk:_I:=0x155de3688745e2590927c00
def wkl:_I:=0x4f5ae15502d7b7cf0f5800
def wkm:_I:=0x47f19f55412dcee8f87400
def wkn:_I:=0x72472e5402aec973a86e00
def wko:_I:=0x1542a0fee084107092fe00
def wkp:_I:=0x280cd6a8807a289473b000
def wkq:_I:=0x1dc4044433e4b61577800
def wkr:_I:=0x5503ca8802a3d46509c00
def wks:_I:=0x2f239bc715ef372c6a3400
def wkt:_I:=0x8b1531e22ded613036ae00
def wku:_I:=0x2e10a48d0bc2a82d213e00
def wkv:_I:=0x40dada36abb8c05101f000
def wkw:_I:=0xfec382ae46d8af4899000
def wkx:_I:=0x12ca35a99ff61823e0b200
def wky:_I:=0x5cd4da5622a392ac9f6e00
def wkz:_I:=0x2a8541fdc10820e125fc00
def wkA:_I:=0xc079bc91690ff315b1c00
def wkB:_I:=0x8fe33eaa825b9dd1f0e800
def wkC:_I:=0x2abbc6d10e8bc4b2124f80
def wkD:_I:=0xe7bfa3ea783ea40789db980
def wkE:_I:=0xd13c12ed2c110b62dc080
def wkF:_I:=0x689e0976960885b16e040
def wkG:_I:=0x1e34a3e58e0af284f20eae00
def wkH:_I:=0xaec1f89dbf2d82c7e575c00
def wkI:_I:=0xbd25d7dd7d90d824c5c4900
def wkJ:_I:=0xab929fef0059b63848000
def wkK:_I:=0x4b18127bf0e50c1658ea000
def wkL:_I:=0xfc2b15760d2acd3cc6000
def wkM:_I:=0x8f2472ae843f047818e000
def wkN:_I:=0x344f04bb4b0442d8b70200
def wkO:_I:=0x79aab6acc05d1b92aecfdc00
def wkP:_I:=0x1aae4a0364f1b5ac593c5000
def wkQ:_I:=0x2027bdd9800aea7838700000
def wkR:_I:=0x2ffb4d0c5eb79df8b232fcb
def wkS:_I:=0x3eaf3a4804de0e1d4e501000
def wkT:_I:=0x3b3bde3495f00a7edd04400
def wkU:_I:=0x3ee670093bccee573564cd00
def wkV:_I:=0xc89720e675f9c6c42dcd00
def wkW:_I:=0x3b738565ed9e07ba85b17ca
def wkX:_I:=0x62840bfa529fad5146730e
def wkY:_I:=0x2936a2f8862a74629b0e646
def wkZ:_I:=0x542c1134bd56819ec852e800
def wl0:_I:=0x13afa9d412869bb895926ee
def wl1:_I:=0x3680aacfe2050867ce8fa000
def wl2:_I:=-0xed640cb61b3c8cccf61bb90
def wl3:_I:=0x1781b5db01d3454afd5e0600
def wl4:_I:=0x61ea5ee610cb7b60939dd00
def wl5:_I:=0x5cde044613d6712a18b5c00
def wl6:_I:=0x123de54b4082421da777800
def wl7:_I:=0xcbb97d6a0fd1addf3e84340
def wl8:_I:=0x113c3d4359357215e07bb880
def wl9:_I:=0x3479d5519202c0eb485ca
def wla:_I:=0xaaee81c2799d457e6d5400
def wlb:_I:=0x11e31f9fd2ae606c40c00
def wlc:_I:=0xa0de16a511878baa3c400
def wld:_I:=0x77f129c41e8ee58da923000
def wle:_I:=0x1fce6d0dd63cf9811cd6b0
def wlf:_I:=0x12ce04deb25df7bf3720ca6
def wlg:_I:=0x217b7b841c4bb11c9074000
def wlh:_I:=0x17a80a3f7060007596a6800
def wli:_I:=0x20fe75132b8b39796bd5c00
def wlj:_I:=0xc448a979c722ebd2e93845
def wlk:_I:=0x28a35eb670268039a38050
def wll:_I:=0x28ed85ddc75a7a5d845000
def wlm:_I:=0x15a8b46c063f2a54b85e400
def wln:_I:=0x131e7cc8b73ca65a3207b00
def wlo:_I:=0x5a449b88da9397a803bb3a
def wlp:_I:=-0x6f2fd52d61c5dc36548900
def wlq:_I:=0x1560e707fbdd7e3a9ab4d0
def wlr:_I:=0x549d6330d776498b111bc00
def wls:_I:=0x12fa69ec4a3dc37bd73e400
def wlt:_I:=-0x17c4142ac142c711f6b7b00
def wlu:_I:=0xbf97943d00da8486a80000
def wlv:_I:=0x2746776863f60c17a319f3a
def wlw:_I:=0x1f17f60c874a4ea29c87b00
def wlx:_I:=0x58a54267a8772374e07150
def wly:_I:=0x21f881f50d0c28bfb512400
def wlz:_I:=0x290c6f68b2aabe1530df045
def wlA:_I:=0x1eb7117d975f24d55c00400
def wlB:_I:=0x87b7f29c8f4797b8e8bc800
def wlC:_I:=0x46d07a8ea9cb4c442ab0400
def wlD:_I:=-0x1120360c2ba133104238410
def wlE:_I:=0x3977f022acad8b84c996000
def wlF:_I:=0xaabf68453aa7ec71d33c00
def wlG:_I:=0x2a731fa37c7fbc4d1e34000
def wlH:_I:=0x11b7caa3efa6c7d49176800
def wlI:_I:=0x15094f7b3558105e778bc00
def wlJ:_I:=-0x6f9f0fffc299aad0802000
def wlK:_I:=-0x332e300d31d4ecc5025885
def wlL:_I:=-0x2ea5a16f717a860ff7576a7
def wlM:_I:=0x7f18cc9852c02241a84b800
def wlN:_I:=0x4f6fa092e652c1bb6b21400
def wlO:_I:=0xe47ee4e666a031784dd500
def wlP:_I:=0xcb2bc17d368de2768d5d80
def wlQ:_I:=-0xcb2bc17d368de2768d5d80
def wlR:_I:=0xfe6c8084c6cf2df2707920
def wlS:_I:=0x9cf7ae7fa9a81835342d000
def wlT:_I:=0x6a0c3e3c3dacf23b40b86a
def wlU:_I:=0x16308ce11a943388dbb2f10
def wlV:_I:=0x58c7d172aa85977cf09bd2
def wlW:_I:=0x341707775ad03ea5912000
def wlX:_I:=0x1d65e5b79321c2ff2a7446
def wlY:_I:=0x47a7101278f6e513d01587
def wlZ:_I:=0x3d8b9e0950e33d2970157e
def wm0:_I:=0x931defc0e89c87f0d66e6
def wm1:_I:=0x2ce2feab8fa3dc6313fd31
def wm2:_I:=-0xa3c7002a390fc2766de81
def wm3:_I:=0xef654e3da8bf42106a9bb
def wm4:_I:=0x36aeb6dc0aa5f8cd774c3da
def wm5:_I:=0x40cf74e7a233eca659e44c
def wm6:_I:=0x12d7e2117e304d353ec9fda
def wm7:_I:=0xf735068893fba7b97563da
def wm8:_I:=0x3dd65d64b70e34db545116
def wm9:_I:=0x5c1a37ba8e6460b3d755f0
def wma:_I:=0x3be57fa9eda63bfb055268
def wmb:_I:=0xb0ccbb17ad1ea8fa4f0318
def wmc:_I:=0xa967a8fa15d3f046239198
def wmd:_I:=0xe43ec8eaafdabd8d117a14
def wme:_I:=0x10495aa37af06bc3ef37cc
def wmf:_I:=0x7911be95502b77e4774d08
def wmg:_I:=0x880813792ab76c057df6c3
def wmh:_I:=0x37b8137e309dda4a0b28e0
def wmi:_I:=0x4371ff295a909a77454b50
def wmj:_I:=0xd13180807214c1e383850
def wmk:_I:=0x128bf27cd5e0ac6b86e2f50
def wml:_I:=0x17edfe2eb3e6678ceb53998
def wmm:_I:=0xc831ae3c47b3c85cf3b58
def wmn:_I:=0x427e883ac381ae45c50970
def wmo:_I:=0x5174dd1e9e0da266cbb32b
def wmp:_I:=0x3873cde1f64c49c92dd028
def wmq:_I:=0x32794fef334b7d7416100
def wmr:_I:=0x24fdc51383454d4769f5a00
def wms:_I:=0xea7c95ebc0e07131b0a199ca3240be0
def wmt:_I:=0x496c56cd2186ae6b605c2da04db560a0
def wmu:_I:=0x9ed17bce6a03828cc23c1f0bd9026ac0
def wmv:_I:=0x17e15b797231b228efc3742b95bce1ef
def wmw:_I:=0x19033b980122b6cd1f3a82c20b9c4580
def wmx:_I:=0x5aaa0a263c8e78ce71f6329123086d3c0
def wmy:_I:=0x1f2fe3a85a349316492dec6b4c0a013c0
def wmz:_I:=0x85e9ebdf98c3bcee4d736185436f2340
def wmA:_I:=0xfd96e2fe394348de2c8a0b51ef017d40
def wmB:_I:=0x984ebd0167ba53bfcdd47325ea596280
def wmC:_I:=0x1f705e99b9bd42be9470fbcbbcef58480
def wmD:_I:=0x10f4a66cd5f6f9eb78f27b2c801c50cc0
def wmE:_I:=-0x130bf663697a2390f56944ab6f1dc38da
def wmF:_I:=0x1013fabb64d709313b4eb4a1d3bce8980
def wmG:_I:=-0x805aba26828312b1b89bd21c52aff92e
def wmH:_I:=0xbc210e8be21f90b2f85052451f4a8280
def wmI:_I:=0xe1c144a7dc25e0d6c39395ec8bf30300
def wmJ:_I:=0x4f08a10130a7a72639bcaeebdf58ef40
def wmK:_I:=0x134c059e981d3701ec6ca89856bdb1040
def wmL:_I:=0x15c38dd2123f9f2893d116c249cfb4bb4
def wmM:_I:=0xb2e8e1591a1610a8eaa7c0b3c939a4640
def wmN:_I:=0x14f19a0434f3fb8d17003390c3cb2e4a3
def wmO:_I:=0x1d92368ddd2e434fbc215a8181794b9d
def wmP:_I:=0x11c2eafff991d36fdef4a17bdca58bfaf
def wmQ:_I:=0x17e23258c23501deb8863271c678f59140
def wmR:_I:=-0x5d17c1c5d581c916b7d0bce2cc1e3b4ca
def wmS:_I:=0x32c401fc1c20ede7bc13aa0f99f0db60
def wmT:_I:=0xd5785e877c9d3293b61f2ba7389b6a20
def wmU:_I:=0x515a2e45b03e2255fd05c0cbcf554760
def wmV:_I:=0x6497bc338e8a4228545560b0f2a1e8a0
def wmW:_I:=0x179c29482def4c73083321789705d270
def wmX:_I:=0x4e6bff38111e82d259740be617b2d290
def wmY:_I:=0x42851af40f520feca97883713303460
def wmZ:_I:=0xf113acc82c995923ef337240bb72e5a4
def wn0:_I:=0x7bdc4d3daf991f39dd87d42db2b1c0940
def wn1:_I:=0xe7fe0c7d5e3fceb8613d4ee1165476e7
def wn2:_I:=0x1478eab0fb962e99a9a0efe381053459
def wn3:_I:=0xc4bddc4e7db1c39c1bd0d55c023d7103
def wn4:_I:=0x8f24b1f4d333665b89cb869bca7219b40
def wn5:_I:=0x1088e7c74b5fc637bad30f3b13400c7840
def wn6:_I:=-0x3f264f15e334a222912d76f81c3d40122
def wn7:_I:=0xf847e94a98bca0a2a74270f68c6a260
def wn8:_I:=0x3c834c93c9b06dea336279d0607ee40
def wn9:_I:=0x8390b36e5386f5571089f88a0d7d144
def wna:_I:=0x669d9f9f4c40a9b726fdff70bc435c0
def wnb:_I:=0x17532ba364a0fb4b35525153a77c4300
def wnc:_I:=0xa40a0a301ef2ba3b1c1f1d1d861a0a40
def wnd:_I:=0x26867793f99d06b6986a2451977f0d240
def wne:_I:=0x1a23ffbd5b0a2b9b7326aea207e64630
def wnf:_I:=0xded829913a925b631f3994a2a9d91a0
def wng:_I:=0x75a5544344c446ae70ed09749f8ba66a0
def wnh:_I:=-0x1f73d6a3a35bd404b98cc648ab092811a
def wni:_I:=0x1940315770c30ef57b5972c4dc313d0
def wnj:_I:=0x7d40a71877563199b1b39bd8d670c50
def wnk:_I:=0x1b864a0db53e78b7868ff6430b43f1e80
def wnl:_I:=0x139affce0447a0b4965d02f985ecb4a4
def wnm:_I:=0x5be1b2f4f7e12442c0e4a82b2611d28
def wnn:_I:=0x5063e5a8f8332df62889872922b08af80
def wno:_I:=-0x13b03a6019a903c617ba793a43ab1708e
def wnp:_I:=0x116a16fe063fc0a9cdaddb67fb0229d840
def wnq:_I:=0x6317c429ca8b9416ca5b0996c9fb208c0
def wnr:_I:=0x1fbf2da79af5539e3380c11543ae2c6c0
def wns:_I:=0x2245a7b44e1b5d469e63a486cebd9bdc0
def wnt:_I:=0x660fa577cdeb2dcad877eca6df0397a00
def wnu:_I:=0x15eb720295224f82719cb6cad4e76ca80
def wnv:_I:=0x32ddf34681e4edc26ad771858054f2640
def wnw:_I:=-0x3b5a53a42133f56e0c8f82f10fb1bc98e
def wnx:_I:=0x1d0d9a041ca5d9c53ab56e83cc2ae4f0
def wny:_I:=0x6206ff0615662386efd10edf9d9f87340
def wnz:_I:=0x94f8cbf9e07c6488ed21e86c54d081
def wnA:_I:=0x99f95c2e1b95e1ec49a5ad007a59a80
def wnB:_I:=0xb9c7d61a9ce2c91bbb66e949e9587380
def wnC:_I:=0x1df53c95badbcf7bd63adf23a022cd0c0
def wnD:_I:=0xa7b48914c9d2a5e1ff51b8f1f5690677
def wnE:_I:=-0x2c18b0fa6288eaef67b42344a586b71e
def wnF:_I:=0x339b869363cee4b06e38bf40ccb23e6
def wnG:_I:=0x23ea6a9c74e27122048b4b61b8c6fc80
def wnH:_I:=0xa6630f6de87566458f707d66ca457bc0
def wnI:_I:=0x10816c55ca7c379e2cf711f73c2c482c0
def wnJ:_I:=0xb9ed71418ddd6fb45e289f8cf9203640
def wnK:_I:=0x282ea5a602c0dc8600f60f556e13d20
def wnL:_I:=0xba09d7ef364f2127c155b2ef41bc88a
def wnM:_I:=0x2bc4e12758e45e334a3dad3f756b78fd
def wnN:_I:=0x57ee8504ec9a0ee5d8a490f9e111a9c0
def wnO:_I:=0x6bc41d2673f76585ece01fa62f7be9c0
def wnP:_I:=-0x41f2e3c3b1738b2c627b6cbb68cd3f50
def wnQ:_I:=0x3f81a4561bb510e1bb0a6aa31f638f60
def wnR:_I:=0x77d4f256eb6f3def58eb7c8e808b3430
def wnS:_I:=0x46a3798d134270fb925d4f523d0e886f
def wnT:_I:=0x22321198a39902bb84f63769d91b77a0
def wnU:_I:=0xbc63ccf5f232ef9e82119ce831201ce
def wnV:_I:=0x1e97a422d4c5a3be2f6766f2dcb3f6b00
def wnW:_I:=0x63be097339e084d300357fb3e10dd9c0
def wnX:_I:=0x56b8680f366a03002c5ab81deba514bc0
def wnY:_I:=0x6da8ccf13ef91f36e9d48a5337112e900
def wnZ:_I:=0xc4ae3765fb1ec1e8dc3c0cb51e7fd7880
def wo0:_I:=0x21e94cd9abedf3d6f1e4f6590038a1980
def wo1:_I:=0x1402cf633fda21d3a7a1e4ae9a19fc0b40
def wo2:_I:=0x10ee7ebfca1c70dce844ab3e8a7f06a0
def wo3:_I:=0x39b8a9c99ae45f7705eedfaf69e5e3c0
def wo4:_I:=0x1f63e7e4c07e293bccfce7feeeb0e2dc0
def wo5:_I:=0x41d875d476d3b88ef6c570a72109f22e5
def wo6:_I:=0xe4fa1946ff774b623e428b788be21c0
def wo7:_I:=0x959bd98afac38846257d2eff3ceb24d00
def wo8:_I:=0x318b5218aca3a61725698812477a4d080
def wo9:_I:=0x18c5a90c5651d30b92b4c40923bd26840
def woa:_I:=0xcde545f5148e70e39e8ebfc494f351c0
def wob:_I:=0x4ffb1dd9c97a6f31e56cdefabee4e6340
def woc:_I:=-0xce3c81f54b3727d3ce5c381dd3f4349a
def wod:_I:=-0x7d2f272665713026f5ae4d85144e279e
def woe:_I:=0x31351eeb1650c5b60998a9d26e929cf00
def wof:_I:=0x12d5c3debb72012ce27db40939a0e480
def wog:_I:=0x558b0bd14ab2e2ed5e32dcdd580b06740
def woh:_I:=0x129851548b03476b552229d0be4e4d9540
def woi:_I:=0x7cf49f02a95bf11601883dcca56b29e80
def woj:_I:=0x15ec49a56d267c0f8a985b1dc7e53b7640
def wok:_I:=0x2de376343f28759d471b1a6c4b0df2080
def wol:_I:=0x1170273cda22e3a68fcaf50bc4d6a6dc0
def wom:_I:=-0x1ac94c163dd8265953777e78f8621984
def won:_I:=-0x13395acb4d15548caa705dda2434f050f
def woo:_I:=0x446423314732057709ec6ed3b236ef40
def wop:_I:=0x1e874fdfe1431b197e1f5e47459821b0
def woq:_I:=0x56dc6309746da88b335b1c2ef1896290
def wor:_I:=-0x1e874fdfe1431b197e1f5e47459821b0
def wos:_I:=0x2339d8f86aa2a9c88c6a8c62ef36ed34
def wot:_I:=0x137bd2269270cf3480b2b0dff5009f0
def wou:_I:=0x33ae3a8d1e6f2a365acd96095bb2d1
def wov:_I:=0x2f9c17dec7f69122266047b13c9d7be1
def wow:_I:=0x4c2577cd5bb0cc67785e8331c1622528
def wox:_I:=0x241673b87abff85591f8785be7077335
def woy:_I:=0x1a568c46c89e04e5db157c2865a926c0
def woz:_I:=0x13446709987887b3aafe5f9554af8fbc0
def woA:_I:=0x258037525695027d0e741776288956ec
def woB:_I:=0x1e9ab07dfccc01fbd6d0d73bd2d65b89
def woC:_I:=0x15e2d42500fe5ff37b533269ca28bcd00
def woD:_I:=0x32f40f3b55ba0d953468bb74cf56e8b
def woE:_I:=0x4d7bf4d5dc8af65310284196d056bd16
def woF:_I:=0xa5901501ba1fabd18b8e88d3c1302996
def woG:_I:=-0x4cf430b7902a891051c9b989e6d0f06c
def woH:_I:=0x4da18ffccd859cebb2e9f7d9e01e7fd6
def woI:_I:=0x26d0c7fe66c2ce75d974fbecf00f3feb
def woJ:_I:=0x28326348e96d69e7771782dcefd311b0
def woK:_I:=0x1a3d011b8ae853aca5e0a91b6dd55584
def woL:_I:=0x192e80930556f69df037ff2a1f0428f0
def woM:_I:=0x3ee59f98d83dbee08b2e4812d1d54390
def woN:_I:=0x274c8bd8175a1938f918ad10f8be136
def woO:_I:=0x66457fbd4be66f4e3ae380c0a5ad415e
def woP:_I:=0x1d5c0ab949dc3c7f7e776d1450487980
def woQ:_I:=0x3cc0d33854048f13cb7b95184cd5bae7
def woR:_I:=0x17cc2af6ac861067b682ab2669619fe0
def woS:_I:=0x9d60bc11d4fd08e1e086139d90300c8
def woT:_I:=0x1e9160d40e31f857d7053dc9e83b11d8
def woU:_I:=0x76a580ffebc6add6526b8506d9147e58
def woV:_I:=0x30bcd69a52c79fed112ded508d816bc
def woW:_I:=0xacc78e525470d5875a1277cc080251b4
def woX:_I:=0x1a14b178eac1a1a57474a20107f223e8
def woY:_I:=0x1f3c78dc6a01a08d1b9820e996aa0fcb
def woZ:_I:=0x16d79a120d4ec26ef274d114a1d05e87
def wp0:_I:=0x10a4e56e7c5eadec46360f9e806297c4
def wp1:_I:=0x5de95bedde2702ea27952ec4f8e79d0
def wp2:_I:=0xcb0858d060f75f3c9cca6b97295adce0
def wp3:_I:=-0x1f1635dcc858e8611d3f440
def wp4:_I:=0x7cec89473dbfb886fee4000
def wp5:_I:=0x763b885eedf2760ce181a00
def wp6:_I:=0x1b77e6e86ae8bb0fcd65c0
def wp7:_I:=0xc1b594e61d4e7008413b00
def wp8:_I:=0x54f7357b7a22f10fd81d000
def wp9:_I:=0x114eaa0165990225895c400
def wpa:_I:=0x4090c3911f8421ce4078a00
def wpb:_I:=0x40d95c09365a63671465c0
def wpc:_I:=0x528ff03e4e14a58d95f800
def wpd:_I:=0x16e018d4b3b3f3e89be0800
def wpe:_I:=0x8efed78c9a2c2ab989b400
def wpf:_I:=0x66b7b096e29ea422ec3000
def wpg:_I:=0x744a910f62b46f18236b400
def wph:_I:=0x191c3599d3e2be6dd243000
def wpi:_I:=0x4ee91bee9742c6c0dc6b400
def wpj:_I:=0x38a4ce52516ca0b53abe00
def wpk:_I:=0x134a8c4f8e45a9fc9be42600
def wpl:_I:=0x121e1bef4576aff9534200
def wpm:_I:=0x2f95c05aaeb148b8911d00
def wpn:_I:=0x1b2d29e6e83207f5fce300
def wpo:_I:=0x2cbd0745d4a8387e39e6ac00
def wpp:_I:=0x2838cc16ed72a3f80026f800
def wpq:_I:=0xf93f933af4e09996a99a400
def wpr:_I:=0x27a638e18223b51de66900
def wps:_I:=0x120dccc88a2f01e776a49c00
def wpt:_I:=0x153dcd5ede88bc43f607400
def wpu:_I:=0xdf3c5d0acb0ba29ecbb51000
def wpv:_I:=0xdfb1245d27491a7721815c00
def wpw:_I:=0x4a8863ef69219f5e063a7000
def wpx:_I:=0x58f40e4e806d67627a795000
def wpy:_I:=0xd5d801b91e48cd80f9fd17
def wpz:_I:=0x463962c0297f37214f2e00
def wpA:_I:=0x25617520cb71a8574700000
def wpB:_I:=0x24d044309dc525259f25c00
def wpC:_I:=0x48786fbd15dabfe54d0800
def wpD:_I:=0xa16e70cab023ca97ad28b000
def wpE:_I:=0x24d62355a1a1315cf7bb8000
def wpF:_I:=0x2b4c76dbc0b98062ba8ec000
def wpG:_I:=0x52d819a5d984a41d41c44000
def wpH:_I:=0x441c28102e57da2d65fd000
def wpI:_I:=0x53c3d8bf343770bc3f80b400
def wpJ:_I:=0x10919ebac51a87390d27400
def wpK:_I:=0x6f681d527ce39864b871dc00
def wpL:_I:=-0x13a4927491692a8921f920c0
def wpM:_I:=0x5d331cda94b538a0e9fcc800
def wpN:_I:=0x193562f665ef4a2c13e7dc00
def wpO:_I:=0x177e6f816fab5259145c9000
def wpP:_I:=0x365dd0d4d6bf0bb33328ca00
def wpQ:_I:=0x4e6df86a3c23e44c54b6000
def wpR:_I:=0x327bafa1108cd401d4139700
def wpS:_I:=0xc6d370c13d3e56ac9dd700
def wpT:_I:=0x440d4affb974e56e4c9f6a00
def wpU:_I:=-0xc4db1a22d67edbf4331e740
def wpV:_I:=0x3517132f81964d0205939
def wpW:_I:=0xc5db6b9c578599af5f3500
def wpX:_I:=0x7cd05fcb73154df07f800
def wpY:_I:=0x11b47d0b4ba86ee62377d000
def wpZ:_I:=0x1289ef2be27f5e81729dbc00
def wq0:_I:=-0x1d1add45c5fc090ad6b1340
def wq1:_I:=0x2ece23ec4b27fd3a2fd000
def wq2:_I:=0x110ef0cd9335bb07ae3efa00
def wq3:_I:=0xe0e7f251f227a5a17c49e00
def wq4:_I:=0x1da27194630e91e801a4d600
def wq5:_I:=-0x160f93df2e539759e94ee40
def wq6:_I:=0x19a40ac5d8b97fccc716400
def wq7:_I:=0x7dec5e10204fdf86b6a6c0
def wq8:_I:=0x195276584c0f5a3df439fd5
def wq9:_I:=0xe18f410f4a2741425817600
def wqa:_I:=0xc3dbf151710d525f99180f1
def wqb:_I:=-0x944f795f13faf40b94ede00
def wqc:_I:=0x1d8225bd7e18b8d4e5c7b000
def wqd:_I:=0x157febe88112a574fb5b4000
def wqe:_I:=0x442425603d6f0a972b62c00
def wqf:_I:=0x83b107e47871037cf0dd000
def wqg:_I:=0x3447105f4d5bb0be2916905
def wqh:_I:=0xee59b3e81ea0866e216905
def wqi:_I:=0x679f05aeb692aa84de39000
def wqj:_I:=0x3191ec3705c6b8a6f07f000
def wqk:_I:=0xa19b3a4978365f71accd40
def wql:_I:=0xa4799cf6b25a7e4cd20000
def wqm:_I:=0xe7282e5247c3a4676ce800
def wqn:_I:=-0x4477aafd93ca90b8643f440
def wqo:_I:=0x1ecd9cd312c5b37c1e8b9640
def wqp:_I:=0xb8ca02b65b1e4788b2400
def wqq:_I:=0xa4fd797203d0bc9846400
def wqr:_I:=0x26512f9bc02c2c2dafc9000
def wqs:_I:=0x375965ae7acf5e3b61cdc00
def wqt:_I:=0xdff98c9fb34cbbdfe85000
def wqu:_I:=0x185196d1c4f7606fb144000
def wqv:_I:=0x4a9b512f0e34b598ad28000
def wqw:_I:=0x7651bc9051014de0fc2000
def wqx:_I:=-0x9585d4832dc6a15d1c0000
def wqy:_I:=0x4ed6087565e13d3b906857b
def wqz:_I:=0x22b32b27b45c5d644d2e2b0
def wqA:_I:=0x3be00c83d30cc3fae7826e4
def wqB:_I:=0x2dd5d259899fb4a5081ba90
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem QM:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[rx8,r4w,rCz],[1,1,1]⟩,⟨[r24,r4w,rbm],[1,1,1]⟩,⟨[rx9,r4w,rxa],[1,1,1]⟩,⟨[rxa,rx9,r4w],[1,1,1]⟩]
theorem QY:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rhY,reA],[-1,1]⟩,⟨[rat,reA],[1,1]⟩,⟨[r0s,r7C],[1,-1]⟩,⟨[r0s,rbq],[1,1]⟩,⟨[r8T,r0s],[-1,1]⟩,⟨[r8T,r7C],[1,-1]⟩,⟨[r8T,rbq],[1,1]⟩,⟨[r0s,rbr],[1,1]⟩,⟨[r8U,rbr],[1,1]⟩,⟨[r0s,r8V],[1,1]⟩,⟨[r8U,r8V],[1,1]⟩,⟨[r7C,r8V],[1,1]⟩,⟨[r0s,r8W],[1,1]⟩,⟨[r8U,r8W],[1,1]⟩,⟨[r7C,r8W],[1,1]⟩,⟨[rp7,rie],[1,-1]⟩,⟨[rie,rp8],[1,1]⟩,⟨[r6h,r4w,rl2,rr],[2,3,1,1]⟩]
theorem Qk:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r92,r93,rh7,rp9,rpa],[-4,4,4,4,1]⟩,⟨[rx8,rn2,rn3,rcf,r8G,r4w],[2,1,1,1,2,2]⟩,⟨[rl3,rn4,r95,rh6,rCA,rCB],[6,2,-6,12,10,1]⟩,⟨[rc0,r0w,rfE,rnp,rnq,rCC],[2,-1,2,-1,5,1]⟩]
theorem Q05:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r6j,rpb,rg,rb5,rpc],[4,4,4,4,1]⟩,⟨[r6j,r1r,rpd,rc9,rpe],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,rpf,rpg],[4,4,4,4,1]⟩,⟨[rfm,rch,r2,rCD,rCE,r95,rCF],[4,4,4,12,4,-4,1]⟩,⟨[rc0,rwN,rwO,r8,rwP,rmS,r3B],[1,1,3,1,1,-1,-1]⟩,⟨[r44,rwr,r0w,rhG,r54,ras,rws],[-6,10,-6,2,10,12,1]⟩,⟨[r92,rnr,rns,r0d,r8G,rwt,rwu],[-6,-6,2,10,12,10,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[r2,r27,r7,rjZ,rCG,r0d,roz],[3,3,3,1,-4,5,6]⟩,⟨[rnc,rg,rnd,rco,r47,r5q],[1,1,1,2,-3,1]⟩]
theorem QI:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r1o,rgV,rfF,rgW,r5q,rg,rgX,rgY],[22,17,62,1,-62,2,2,-4]⟩,⟨[r2,r2m,riK,r7,rCH,rn5,r27,rCI],[14,2,2,2,2,6,4,1]⟩,⟨[r2,rj2,r1r,rCJ,r6o,r27,rCK,rCL],[14,2,2,2,6,4,2,1]⟩,⟨[rwQ,rCM,r3B,rCN,r47,rfz,rCO,r4w],[3,1,-1,-1,-5,1,-2,3]⟩]
theorem Q04:WidePrice73.allOkay73 7 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rgZ],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rh0,r8G],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rh1,r3,r6o,r6w,r6x,r9u],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2m,r2,r27,r7,rg,rfG,rCP,r8Q,rxb],[2,14,6,2,6,12,10,-6,1]⟩,⟨[r2,ra,rpN,rap,rfG,rl5,r8Q,riF,rxb],[2,14,2,1,2,6,-1,5,1]⟩,⟨[r2,r27,r7,r1r,rCQ,rpL,rpM,rCR,rCS],[14,6,2,6,12,-6,2,10,1]⟩,⟨[rCT,r5y,rCU,r9v,rCV,rCW,rCX,rCY],[24,4,12,28,4,36,36,9]⟩]
theorem QN:WidePrice73.allOkay73 8 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[rwv,r8f,r4w,rg,r8,rd4,r2O,rfE,ra7,rww],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[r44,r54,r7,rlz,r2O,ras,ra7,rwx,rwy,rg],[-6,10,6,2,2,12,6,10,1,14]⟩,⟨[r5m,ra,r7L,r0d,r3,rc7,r7,r9u,rcH,rcI],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[r2,r2m,r27,rap,r8Q,rwz,rfG,r7q,r7,rwA],[14,2,6,6,-6,10,12,10,2,1]⟩,⟨[r5m,r7L,r0d,r3,rc7,r7,r9u,rcH,ra,rcI],[6,2,10,6,-6,2,12,10,14,1]⟩]
theorem Q00:WidePrice73.allOkay73 9 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r3z,r0F,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1b,r2P,r0],[1,w5z,w9,w0a,wS,w4V,w0j,w01,wx,wy,wz,wq,wA,wY]⟩,⟨[r3z,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,r2P,rN],[1,w5z,w9,w0a,wS,w4V,w0j,wY,0xc9e705731368a000,wx,wy,wz,wq,wA,w1A]⟩,⟨[r3z,r0F,r6,rc,r1,r2,r5,rb,rg,rh,rF,r1b,r2k,r0,r0V],[1,w5z,w9,w0a,wS,w4V,w0j,w01,w0a,wy,wz,wq,wA,w1A,wx]⟩,⟨[r3z,r0F,r6,rc,r1,r2,r5,rb,rg,rh,rF,r1S,r2P,r0,r0V],[1,w5z,w9,w0a,wS,w4V,w0j,w01,w0a,wy,wz,wq,wA,w1A,wx]⟩,⟨[r3z,r0F,r6,rc,r1,r2,r5,rb,rg,rh,rF,r1S,r2k,r0,r0V],[1,w5z,w9,w0a,wS,w4V,w0j,w01,w0a,wy,wz,wq,wA,w1A,wx]⟩,⟨[r3z,r0V,ru,rc,r1,r6,re,r0d,rb,r1e,rR,r11,r1S,rk,r1f,r0,rO],[3,wH,w3o,w3M,wO,wbB,w3o,w5A,w5B,w0j,wI,wJ,wK,w3o,wL,wbC,-0x4eca92419ac9ff6e]⟩,⟨[r3z,r0V,ru,rc,r1,r6,re,r0d,rb,r1e,rR,r11,r1S,rk,r2k,r0,rO],[3,wH,w3o,w3M,wO,wbB,w3o,w5A,w5B,w0j,wI,wJ,wK,w3o,wL,wbC,-0x4eca92419ac9ff6e]⟩,⟨[r3z,r1e,ru,rc,r1,r6,re,r0d,rb,ro,rR,r11,r2u,rk,r1f,r0,rbs],[3,w0j,w3o,w3M,wO,wbB,w3o,w5A,w5B,wH,wI,wJ,wK,w3o,wL,wbC,0x4eca92419ac9ff6e]⟩,⟨[r3z,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,rR,r25,r0a,r0b,r1f,r0,r8H],[3,w1p,w0G,wO,w5C,w2p,w0t,w5D,w0d,wH,wI,wJ,wK,w9,wL,w16,w70]⟩,⟨[r3z,r0V,rk,r0n,r1,r2,r0J,r5,ri,rb,rR,r25,r0a,r0b,r2k,r0,r8H],[3,wH,w1p,w0G,wO,w5C,w2p,w0t,w5D,w0d,wI,wJ,wK,w9,wL,w16,w70]⟩,⟨[r3z,r0V,rk,r0n,r1,r2,r0J,r5,ri,rb,rR,r25,r1S,r0b,r1f,r0,r8H],[3,wH,w1p,w0G,wO,w5C,w2p,w0t,w5D,w0d,wI,wJ,wK,w9,wL,w16,w70]⟩,⟨[r3z,r0V,rk,r0n,r1,r2,r0J,r5,ri,rb,rR,r11,r1S,r0b,r2k,r0,r8H],[3,wH,w1p,w0G,wO,w5C,w2p,w0t,w5D,w0d,wI,wJ,wK,w9,wL,w16,w70]⟩,⟨[r3z,rj,r0V,r9,r1,r2,r2z,r5,r4,rr,r0n,rR,r11,r77,rgJ,r0,rif],[1,w4W,wx,w01,wS,0x9c57eac41d9b000,w9,w0j,w0a,w4X,w0a,wy,wz,wq,wA,wY,w71]⟩,⟨[r3z,r4,r0V,rr,r1,ra,rd,r2,r5,r9,rdu,rR,r11,r77,rj,rgJ,r0,rig],[3,w0G,wH,w3N,wO,w9,w9,w3O,w0t,w0d,w0o,wI,wJ,wK,w2p,wL,w0u,0x134e940fcbb87700]⟩,⟨[r3z,rr,rj,r0V,r1,r2,rN,r5,rb,r0n,rR,r11,r77,r2z,rgJ,rg,rif],[1,w4X,w4W,wx,wS,0x9c57eac41d9b000,w1A,w0j,wY,w0a,wy,wz,wq,w9,wA,w4Y,w71]⟩,⟨[r3z,rN,rg,r0V,rr,r1,ra,rd,r2,r5,rb,rdu,rR,r11,r77,rj,rgJ,rig],[3,w16,0x1b30e1ebaf66e800,wH,w3N,wO,w9,w9,w3O,w0t,w0u,w0o,wI,wJ,wK,w2p,wL,0x134e940fcbb87700]⟩,⟨[r3z,r2O,r9,rk,r0V,r2,r1,ra,rd,r5,r0w,r4,rR,r11,r77,rgJ,r0,rc8],[1,w2X,w01,w4W,wx,0x60985554fa318800,wS,w8b,w8b,w0j,-0xada5ad5170afb000,w0a,wy,wz,wq,wA,wY,w71]⟩,⟨[r3z,rk,r9,r0V,r2,r1,r0w,r5,r4,rky,rR,r11,r77,rgJ,r0,r0J],[1,w9,w01,wx,w72,wS,0x739c69e554b9cc00,w0j,w0a,w0a,wy,wz,wq,wA,wY,w9]⟩,⟨[r3z,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,rR,r11,r77,r0b,rgJ,r0,rph],[3,w1p,w0G,wO,w5C,w2p,w0t,w5D,w0d,wH,wI,wJ,wK,w9,wL,w16,0x485085cdb15a5f00]⟩,⟨[r3z,rk,r0n,r1,r2,r0J,r5,ri,rb,ro,rR,r11,r3N,r0b,rc8,r0,r9O],[3,w1p,w0G,wO,w5C,w2p,w0t,w5D,w0d,wH,wI,wJ,wK,w9,w70,w16,wL]⟩]
theorem Qr:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r3z,r1C,ru,r7,r8Z,r8,r1,r6,re,rb,rc,ro,rR,r11,r0D,r1f,r0q,rO],[3,wbD,wbE,wbF,wbG,wbH,wO,wbI,wbJ,w0u,wbK,wH,wI,wJ,wK,wL,wbL,wbM]⟩,⟨[r3z,r1e,r22,rk,rc,re,r1,rau,ri,r2,ro,rR,r11,r0D,r4,r1f,r0,rO],[3,w0j,w3p,w3p,w3M,wbN,wO,w3p,w5A,wbO,wH,wI,wJ,wK,w5B,wL,w0u,wbP]⟩,⟨[r3z,rca,rc,r3,r6,r1,ru,r6Q,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[1,w19,0x548599fe40403600,w5E,0x6d50c711e5938a00,wS,0x4610a75f42550600,0x97e8c2322e8d600,w01,0x489fd6ea3eb29800,wx,wy,wz,wq,w2e,wA,wY,w0V]⟩,⟨[r3z,rcM,r6,re,r1,ru,r8,r3,r4,r9,ro,rR,r11,r0D,r22,r1f,r0,rO],[1,w19,wbQ,w2e,wS,wbR,w5F,0x658d5075c15d8200,w0a,w01,wx,wy,wz,wq,w0Q,wA,wY,w0V]⟩,⟨[r3z,rmA,r6,re,r1,rg,r22,rbw,rc,r4,ro,rR,r11,r0D,r3,r1f,r0,rO],[1,0xa729cce20ca100,0x5b7d2fb94730d400,0x1a1e880351f92800,wS,0x29c7161abf36bc00,0x213ff7c05e20a400,98433750077261568,0x4519399680824800,w01,wx,wy,wz,wq,0x2f82d73a766f9c00,wA,wY,w0V]⟩,⟨[r3z,ri8,r9,r7,rc,r6Q,r1,r6,r3,r4,ro,rR,r11,r0D,re,r1f,r0,rO],[1,w19,w8c,w73,w8d,w5E,wS,w5G,0x5adb28da2f224800,w8e,wx,wy,wz,wq,w2e,wA,wY,w0V]⟩,⟨[r3z,rav,re,r6,rg,r1,r3,r7,rc,r4,ro,rR,r11,r0D,r22,r1f,r0,rO],[3,w5H,w2q,w8f,w3M,wO,0xc9e705731368a000,w2q,w2F,w0d,wH,wI,wJ,wK,w8g,wL,w0u,w2r]⟩,⟨[r3z,raw,re,r22,r6,r1,r3,r7,rg,r4,ro,rR,r11,r0D,rc,r1f,r0,rO],[3,w8h,w2q,w0Q,w8i,wO,0xf2486cf07db0c000,0xc64c3309c5717400,w3M,w0d,wH,wI,wJ,wK,w2F,wL,w0u,w2r]⟩,⟨[r3z,r64,r8,r3,r6,r1,rc,rax,r4,r7,ro,rR,r11,r0D,r3G,r1f,r0,rO],[1,wbS,0x2dce779842422200,0x728b1ecd0d768c80,0xa064562ae216e400,wS,w01,wbT,w01,0x2705d36add3cf200,wx,wy,wz,wq,wbU,wA,wY,w0V]⟩,⟨[r3z,rcM,r6,r3,r8,r1,r22,r7,r4,r9,ro,rR,r11,r0D,re,r1f,r0,rO],[1,w19,0xc65e86b76dba3c00,0x7dac5c1f86bedc00,w5F,wS,w0Q,0x303e17538ac2b400,w0a,w01,wx,wy,wz,wq,w2e,wA,wY,w0V]⟩,⟨[r3z,r64,ray,r3,r8,r1,rc,r6,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[1,wbS,wbT,0x30b3ec1033c92480,0x31dff3a08d30f600,wS,w5I,w8j,w01,w8k,wx,wy,wz,wq,wbU,wA,wY,w0V]⟩,⟨[r3z,r22,rbw,r6,r1,rc,re,r3,r4,r9,ro,rR,r11,r0D,r8,r1f,r0,rO],[1,w0Q,w19,w8l,wS,0x24730f925a0ad600,w2e,0x28fb3539a1f15200,0x3bf84d7fe7c2fe00,0xbc29ef6c6dc1400,wx,wy,wz,wq,0x1396e6027d7ade00,wA,wY,w0V]⟩,⟨[r3z,r64,raz,r6,r1,rc,r8,r3,r4,r7,ro,rR,r11,r0D,re,r1f,r0,rO],[1,w5H,w5H,w8l,wS,w01,0x1c04faca6bc2da00,0x2fb1a740bb846200,w01,0x3548a2ed8941800,wx,wy,wz,wq,w73,wA,wY,w0V]⟩,⟨[r3z,raA,r8,r3,r6,r1,rc,r64,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[13,0x316af8907232100,0x22bb6cd18555ea000,0x2904d215656be5200,0x4c448624dacbd7c00,0x357fa6d32c6956d0,0x40d216ad50c2e7400,0x7b732db5a428200,0x272b9dcf6abb9e200,0x334cf1bbcc0e92400,0x345805adcb59b8da,0x620516846a089b68,0x22fca5c46cf62848,0x548b20d0862b42ce,0x16303631db1486400,86650648345984749,0x5205da36bfe281000,-0x1aceb84ac05079832]⟩,⟨[r3z,rav,r6,r3,re,r1,rc,r22,r4,r9,ro,rR,r11,r0D,r8,r1f,r0,rO],[3,w5H,w8f,wbV,w2q,wO,0x6d592eb70e208200,w8g,0xb3e8e87fb748fa00,0x2347dce454943c00,wH,wI,wJ,wK,0x3ac4b20778709a00,wL,w0u,w2r]⟩,⟨[r3z,raB,r8,r64,r3,r1,rc,r6,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[1,7948508380947904,0x2d766693a7911000,0xb2014266d3a300,0x2f9988ccfa612b00,wS,w5I,w8j,w01,w8k,wx,wy,wz,wq,0x1945b2d4f26d0000,wA,wY,w0V]⟩,⟨[r3z,raw,r6,r22,r3,r1,rc,re,r4,r9,ro,rR,r11,r0D,r8,r1f,r0,rO],[3,w8h,w8i,w0Q,wbV,wO,0x44f7c739a3d86200,w2q,0xdc4a4ffd21911a00,0x4ba94461bedc5c00,wH,wI,wJ,wK,0x63261984e2b8ba00,wL,w0u,w2r]⟩,⟨[r3z,r64,rmB,r6,rx,r1,rr,rj,r4,r9,ro,rR,r11,r0D,r2,r1f,r0,rO],[1,w19,w2Y,w8m,w0a,wS,0x11199891f582be800,w5E,w0a,w01,wx,wy,wz,wq,0x3dc5b6b48ebe9400,wA,wY,w0V]⟩,⟨[r3z,r64,r0j,rk,r6,r1,r2,re,r4,r9,ro,rR,r11,r0D,r28,r1f,r0,rO],[1,w19,0xd98f938a80a63400,0x7eb46ab05183ec00,w8m,wS,0x14f5f3fd3e6ea7c00,0x92e51e6f06a7fc00,w0a,w01,wx,wy,wz,wq,w2Y,wA,wY,w0V]⟩,⟨[r3z,rcb,re,rc,r6,r1,r6Q,r4,r9,ro,rR,r11,r0D,r7,r1f,r0,rO],[1,w19,w2e,w8d,w5G,wS,w5E,w8e,w8c,wx,wy,wz,wq,w73,wA,wY,w0V]⟩,⟨[r3z,r5P,r4,r3,rc,r1,ru,rax,r6,r8,ro,rR,r11,r0D,r3G,r1f,r0,rO],[1,0x3cc380e0df6bc0,w01,0x6c1635c7eed839c0,w01,wS,0x1aa1d2cfc8cd1980,0x1c81b456470fc40,0x8f410f7e3c32a080,0x2dce779842422200,wx,wy,wz,wq,0x24ce28fc323b8680,wA,wY,w0V]⟩,⟨[r3z,r22,rcM,rk,r7,r1,r3,r8,r4,r9,ro,rR,r11,r0D,r6,r1f,r0,rO],[1,w0Q,w19,w2e,0x303e17538ac2b400,wS,0xa4da282481b49800,w5F,w0a,w01,wx,wy,wz,wq,0xc65e86b76dba3c00,wA,wY,w0V]⟩,⟨[r3z,ray,r6,rmC,r3,r1,r8,rc,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[1,wbT,w8j,wbS,w2Y,wS,0x31dff3a08d30f600,w5I,w01,w8k,wx,wy,wz,wq,wbU,wA,wY,w0V]⟩,⟨[r3z,rbw,r6,r8,r3,r1,r22,rc,r4,r7,ro,rR,r11,r0D,re,r1f,r0,rO],[1,w19,w8l,wbW,w1A,wS,w0Q,w01,w01,0x17853ded8db82800,wx,wy,wz,wq,w2e,wA,wY,w0V]⟩,⟨[r3z,r5P,raz,r3,re,r1,r6,r8,rr,r4,r9,ro,rR,r11,r0D,r1f,r0,rO],[11,w74,0x1026f6322a834000,0x17efd33fac3ba5c00,0x17265a8faa922e400,0x2d44a0da11e2fab0,0x5af3683103dee5400,0x2686d8d6542bebc00,0x21b6a35e48a199400,0x4249cffc8d3d81c00,0x2124e7fe469ec0e00,0x2c4a7af584ae6156,0x52f09ce632560d58,0x1d9ab3a634d04978,0x47896a890f10e9c2,73319779369679403,0x456769df8eabf7000,-0x16aeeab567a68e33e]⟩,⟨[r3z,raA,r8,r3,r6,r1,rc,r5P,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[5,0x16ce29de9f3fd00,0xed79ff0ec0673000,0x124c83e3a20e02a00,0x1d09768f959a9cc00,w1h,0x193a4f99dd9c4a400,0x18b0a2bdeda1a00,w1B,0x1453121e06a842400,w1a,w1i,w1b,w1c,0xb47696623247a800,w1d,w2Z,w8n]⟩,⟨[r3z,rav,r8,r3,re,r1,r6,r22,rr,r4,r9,ro,rR,r11,r0D,r1f,r0,rO],[3,w5H,w2F,0x21c924b48cd78400,w2q,wO,w8f,w8g,0xdab25d6e1c410400,w0G,w0d,wH,wI,wJ,wK,wL,w0u,w2r]⟩,⟨[r3z,raB,r8,r5P,r3,r1,rc,r6,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[1,9875582633221440,0x33e185e4e6951800,0x5fd94b23ad0900,0x38b14a8013a6e100,wS,w5I,w8j,w01,w8k,wx,wy,wz,wq,0x236f4f1596336200,wA,wY,w0V]⟩,⟨[r3z,raw,r8,r22,r3,r1,r6,re,rc,r4,r9,ro,rR,r11,r0D,r1f,r0,rO],[3,w8h,0x63261984e2b8ba00,w0Q,wbV,wO,w8i,w2q,0x44f7c739a3d86200,0xdc4a4ffd21911a00,0x4ba94461bedc5c00,wH,wI,wJ,wK,wL,w0u,w2r]⟩,⟨[r3z,r5P,r2,r0w,rc,r1,r0j,rax,rg,r4,ro,rR,r11,r0D,r28,r1f,r0,rO],[15,0x18cbd0d6edb74780,0x6a2dcd70c31fd4400,0x38aaaa5bd389a8700,0x89e4434ae51f23180,w8o,0xa29b3b55ee1700a80,0x57d3cc721fed080,0xb963df54ac8d4f700,w3P,w3Q,w3R,w3S,w3T,0x7f695a2f19d3a7d00,w3U,w75,wbX]⟩,⟨[r3z,r5P,ray,r3,rk,r1,r0j,r2,ri,r4,ro,rR,r11,r0D,r28,r1f,r0,rO],[5,0x759bb7bc9929fc0,0x2be9e6390ff6840,0x1f93aca51d834a240,0x4e65ff3d31dd7bc00,w1h,0x5e72b590d85348100,0x6d3791122be914c00,w4Z,w1B,w1a,w1i,w1b,w1c,0x2677cc692a7cbfe80,w1d,w2Z,w8n]⟩,⟨[r3z,r5P,raz,rk,r0j,r1,r2,re,ri,r4,ro,rR,r11,r0D,r28,r1f,r0,rO],[15,0x18cbd0d6edb74780,0x57d3cc721fed080,0x89e4434ae51f23180,0x117e9dab613ba95e00,w8o,0x147a6b33683bb3e400,0x614dba6cb07950280,wbY,w3P,w3Q,w3R,w3S,w3T,0x71b0423d44d69e900,w3U,w75,wbX]⟩]
theorem Q4:WidePrice73.allOkay73 18 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r3z,raA,r0j,rk,re,r1,r2,r5P,ri,r4,ro,rR,r11,r0D,r28,r1f,r0,rO],[15,98884792061244448,0x117e9dab613ba95e00,0x8abfd4ca026ef3ac0,0x607228ed93297f940,w8o,0x145ef9038491b9d180,0x160d32735cb7df40,wbY,w3P,w3Q,w3R,w3S,w3T,0x71b0423d44d69e900,w3U,w75,wbX]⟩,⟨[r3z,raB,r5P,rk,r1,r2,re,r28,ri,r4,ro,rR,r11,r0D,r0j,r1f,r0,rO],[65,0x2be9e6390ff6840,0x624d23accd718500,0x25e1b7d3bb0a513300,0x10b7e421fde0eb210,0x58bd25dec3ad60dc00,0x19d1278dfd79a35900,0x1f25e3e58edb61da00,0x187b42a1a2b542d400,0xc3da150d15aa16a00,0x105b81c64f8c09c42,0x1ea197096122b0908,0xaeef3cd620cec968,0x1a6b7a4129ed84e06,0x4c864f25e86fb66800,0x603398723193aa1,0x19a1d4311bf6c85000,-0x86099975c1925f8fa]⟩,⟨[r3z,r6B,r8,r3,r9,r1,rax,r6,r4,rc,ro,rR,r11,r0D,r3G,r1f,r0,rO],[3,0xf30e03837daf00,0xe52f0e640cd0be00,0x13734a0a77c888700,0x48c68f550038ac00,wO,wbZ,0x1f42a1ac6ec165800,0xd9679af062ed6a00,0x47da7c46627c1200,wH,wI,wJ,wK,w2q,wL,w0u,w2r]⟩,⟨[r3z,r6B,ray,r3,r8,r1,rc,r6,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[3,0xf30e03837daf00,wbZ,0x9df9f35c86fe7900,0xb21b7f4b104d6400,wO,0xe115299158062000,0x127dbde62fa08f000,w0d,0xa0e83bebeaa2c400,wH,wI,wJ,wK,w2q,wL,w0u,w2r]⟩,⟨[r3z,rbw,r3,r8,r22,r1,rc,r6,r4,r7,ro,rR,r11,r0D,re,r1f,r0,rO],[1,w19,w1A,wbW,w0Q,wS,w01,w8l,w01,0x17853ded8db82800,wx,wy,wz,wq,w2e,wA,wY,w0V]⟩,⟨[r3z,r6B,raz,rr,r8,r1,r6,re,r4,r9,ro,rR,r11,r0D,r3,r1f,r0,rO],[5,0x3074e2967f89c00,0x7110bb5f2996c00,0xa29796447103bc00,0x11831cbe8359c8400,w1h,0x2b0fe196887863c00,0xc3e4fc18e6ccac00,w4Z,w1B,w1a,w1i,w1b,w1c,0xbd3a8729bde9f000,w1d,w2Z,w8n]⟩,⟨[r3z,raA,r6,r3,r8,r1,rc,r6B,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[19,wbZ,0x6eb9eb79636873c00,0x4241b2c3c7d8f9200,0x401dc5d5418e37000,0x4e30b8be7bfc6b30,0x5f7ad25752682d400,0x7b732db5a428200,0x393fbf42d71235e00,0x4c762628f6abeec00,0x4c80a5d69f5bbf66,0x8f42835f11204598,0x33227c1f1567c4b8,0x7b9043a6eb7a4df2,0x2e866245ea03cf400,0x1c1ed5ea3dc0d33,0x77e12b3c53861f000,-0x272e210aca4e3b70e]⟩,⟨[r3z,rav,re,rr,r8,r1,r6,r22,r4,r9,ro,rR,r11,r0D,r3,r1f,r0,rO],[3,w5H,w2q,0xdab25d6e1c410400,w2F,wO,w8f,w8g,w0G,w0d,wH,wI,wJ,wK,0x21c924b48cd78400,wL,w0u,w2r]⟩,⟨[r3z,raB,r3,r6B,r8,r1,rc,r6,r4,rg,ro,rR,r11,r0D,r3G,r1f,r0,rO],[5,0xa371c9e98e7120,0x10b8ce186f6086680,0x26f046867e4ba80,0x128d87ed27080fc00,w1h,0x17723454792b4e000,0x1ed191d4fa0b99000,w1B,0x10c2db933dc649c00,w1a,w1i,w1b,w1c,0xc3e4fc18e6ccac00,w1d,w2Z,w8n]⟩,⟨[r3z,raw,rr,r22,r8,r1,r6,re,r4,r9,ro,rR,r11,r0D,r3,r1f,r0,rO],[3,w8h,0x89ef8e7347b0c400,w0Q,w2F,wO,w8i,w2q,w0G,w0d,wH,wI,wJ,wK,0x4a2a8c31f71fa400,wL,w0u,w2r]⟩,⟨[r3z,r6B,r1e,r9,r0j,re,r1,r2,r4,rk,ro,rR,r11,r0D,r28,r1f,r0,rO],[5,wc0,wc1,0xf1ee885c8dee2b00,0x67a2dfeb944a8fc00,0x3959b7c59548218c0,w1h,0x8a806a75961cf4600,0x1e6836fc5d81f2100,0x332dd48d5125ac740,w1a,w1i,w1b,w1c,wc2,w1d,w2Z,wc3]⟩,⟨[r3z,r0V,ru,r7,r8Z,r8,r1,r6,re,rb,rc,r1C,rR,r11,r0D,r2k,r0q,rO],[3,wH,wbE,wbF,wbG,wbH,wO,wbI,wbJ,w0u,wbK,wbD,wI,wJ,wK,wL,wbL,wbM]⟩,⟨[r3z,r0V,r22,rk,rc,re,r1,rau,ri,r2,r1e,rR,r11,r0D,r4,r2k,r0,rO],[3,wH,w3p,w3p,w3M,wbN,wO,w3p,w5A,wbO,w0j,wI,wJ,wK,w5B,wL,w0u,wbP]⟩,⟨[r3z,r0V,r6,r3,re,r1,ru,r8,r4,r9,rca,rR,r11,r0D,r22,r2k,r0,rO],[1,wx,wbQ,0xab2279b923b3a00,w2e,wS,wbR,w5F,w0a,w01,w19,wy,wz,wq,w0Q,wA,wY,w0V]⟩,⟨[r3z,r0V,rc,rk,r6,r1,r2,r4,rg,r3,r64,rR,r11,r0D,r22,r2k,r0,rO],[1,wx,w0a,0x50c2cefad4904000,w8m,wS,0x51f66a7343e2a400,w01,w0a,0x3279c15cc4da2800,w19,wy,wz,wq,w2Y,wA,wY,w0V]⟩,⟨[r3z,r0V,re,rc,r6,r1,r6Q,r4,r9,rcb,rR,r11,r0D,r7,r2k,r0,rO],[1,wx,w2e,w8d,w5G,wS,w5E,w8e,w8c,w19,wy,wz,wq,w73,wA,wY,w0V]⟩,⟨[r3z,r0V,r1e,rk,rc,r4,r1,r22,ri,r3,r5P,rR,r11,r0D,r2,r2k,r0,rO],[75,0x12dfbd1fe5a1951d6,0x15f4f31c87fb4200,0x487823e4085fdcec00,0xdd836754334ba0000,0x102eb0ecd96334be00,0x134a55ffd62ae7eb0,0x2507535198cebe9000,0x19682bf293da03400,0x25c145c7891e0a4500,0x767dd76b82959500,0x2357fd0ad28a7cf58,0xc9d8f76d398c2378,0x1e7c03377f25c0b42,0x387141ebd91db21400,0x6f0074d287f926b,0x1d93574c5b57d37000,-0x93cc11679265737be]⟩,⟨[r3z,r0V,r1e,rk,rc,re,r1,r22,rg,r4,r6B,rR,r11,r0D,r2,r2k,r0,rO],[5,w1a,wc1,0x21f161b576bd84040,0x113c72d7da6828700,0x281d44edbadff91c0,w1h,wc2,0x43b14a423128b800,0xf494e7694a30f600,wc0,w1i,w1b,w1c,0x3cd44e3c045b6fd80,w1d,w2Z,wc3]⟩,⟨[r3z,r1C,ru,r7,r8Z,r8,r1,r6,re,rb,rc,ro,rR,r11,r2u,r1f,r0q,r3V],[3,wbD,wbE,wbF,wbG,wbH,wO,wbI,wbJ,w0u,wbK,wH,wI,wJ,wK,wL,wbL,wbM]⟩,⟨[r3z,r1e,r22,rk,rc,re,r1,rau,ri,r2,ro,rR,r11,r2u,r4,r1f,r0,r3V],[3,w0j,w3p,w3p,w3M,wbN,wO,w3p,w5A,wbO,wH,wI,wJ,wK,w5B,wL,w0u,wbP]⟩,⟨[r3z,rca,r6,r3,re,r1,ru,r8,r4,r9,ro,rR,r11,r2u,r22,r1f,r0,r3V],[1,w19,wbQ,0xab2279b923b3a00,w2e,wS,wbR,w5F,w0a,w01,wx,wy,wz,wq,w0Q,wA,wY,w0V]⟩,⟨[r3z,r64,rc,rk,r6,r1,r2,r4,rg,r3,ro,rR,r11,r2u,r22,r1f,r0,r3V],[1,w19,w0a,0x50c2cefad4904000,w8m,wS,0x51f66a7343e2a400,w01,w0a,0x3279c15cc4da2800,wx,wy,wz,wq,w2Y,wA,wY,w0V]⟩,⟨[r3z,rcb,re,rc,r6,r1,r6Q,r4,r9,ro,rR,r11,r2u,r7,r1f,r0,r3V],[1,w19,w2e,w8d,w5G,wS,w5E,w8e,w8c,wx,wy,wz,wq,w73,wA,wY,w0V]⟩,⟨[r3z,r5P,r1e,rk,rc,r4,r1,r22,ri,r3,ro,rR,r11,r2u,r2,r1f,r0,r3V],[75,0x767dd76b82959500,0x15f4f31c87fb4200,0x487823e4085fdcec00,0xdd836754334ba0000,0x102eb0ecd96334be00,0x134a55ffd62ae7eb0,0x2507535198cebe9000,0x19682bf293da03400,0x25c145c7891e0a4500,0x12dfbd1fe5a1951d6,0x2357fd0ad28a7cf58,0xc9d8f76d398c2378,0x1e7c03377f25c0b42,0x387141ebd91db21400,0x6f0074d287f926b,0x1d93574c5b57d37000,-0x93cc11679265737be]⟩,⟨[r3z,r6B,r1e,rk,rc,re,r1,r22,rg,r4,ro,rR,r11,r2u,r2,r1f,r0,r3V],[5,wc0,wc1,0x21f161b576bd84040,0x113c72d7da6828700,0x281d44edbadff91c0,w1h,wc2,0x43b14a423128b800,0xf494e7694a30f600,w1a,w1i,w1b,w1c,0x3cd44e3c045b6fd80,w1d,w2Z,wc3]⟩,⟨[r3z,rj,r6c,rdu,r0V,r2,r1,r8k,rb,rp,rr,rR,r11,r77,r63,rgJ,r0,rc8],[1,w5G,w0j,w5F,wx,0x39bbf928041dc400,wS,0x13f82bd2fac929c00,0x405ca4bb4b6a2a00,w0Q,0x1471aa6e42c3b5000,wy,wz,wq,0x48825a747e67c00,wA,0x2496ddfe3e4a2600,w0Q]⟩,⟨[r3c,r2,r1c,rj,r2z,r1,re,r5,rb,rh,r25,r0a,rfN,ri,r53,r0,r0V],[1,0x104a57c3ce16b3c00,w0a,w4W,w9,wS,w0M,w0j,w01,wx,wy,wz,wq,w0a,wA,w1A,0x73665c898ccd6dc2]⟩,⟨[r3c,rd,r2i,rj,r2,re,r1,ra,r1c,r5,ri,rb,rh,r25,r0a,r3o,r53,r0,r0V],[3,w9,w50,w1p,w51,w52,wO,w9,w0o,w0t,w0G,w0d,wH,wI,wJ,wK,wL,w16,w53]⟩,⟨[r3c,rd,rO,re,r2,r1,ra,rj,r1c,r5,ri,rb,rh,r25,r0a,r3o,r53,r0,r0V],[3,w9,w50,w52,w51,wO,w9,w1p,w0o,w0t,w0G,w0d,wH,wI,wJ,wK,wL,w16,w53]⟩,⟨[r3c,r5,rd,r1c,rj,rr,r1,ra,r0V,re,rb,rh,rF,r0a,r3o,r0d,r53,r0,r3V],[3,w0t,w9,w0o,w1p,0x2ad0efab17f41e400,wO,w9,w53,0x2fe9d43a6954cc00,w0d,wH,wI,wJ,wK,w0G,wL,w16,w50]⟩,⟨[r3c,r5,r78,r05,rxc,rbD,r2,r1z,rU,rr,ra,ry,rh,rF,r0a,r3o,r53,r0,ri2],[1,w0j,w8p,wS,w9,w5J,w8q,w20,w54,w54,w5J,w01,wx,wy,wz,wq,wA,wY,0xccdb8ec102b4a7a]⟩,⟨[r3c,r5,r78,rr,rxd,r2,r1z,rU,r05,rj,ry,rh,rF,r0a,r3o,r53,r0,r3V],[1,w0j,w0a,w4X,w9,w72,w20,w54,wS,w9,w01,wx,wy,wz,wq,wA,wY,wq]⟩]
theorem Q8:WidePrice73.allOkay73 18 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r3c,rN,rb,r78,rg,rxc,rbD,ra,r1z,r05,rr,ri2,r5,rh,rF,r0a,r3o,r53,r2],[1,w1A,wY,w8p,w4Y,w9,w5J,w5J,w20,wS,w54,0xccdb8ec102b4a7a,w0j,wx,wy,wz,wq,wA,w8q]⟩,⟨[r3c,rN,r78,rr,rxd,r2,r1z,rj,r05,rb,rg,r5,rh,rF,r0a,r3o,r53,r3V],[1,w1A,w0a,w4X,w9,w72,w20,w9,wS,wY,w4Y,w0j,wx,wy,wz,wq,wA,wq]⟩,⟨[r3c,r05,rd,rr,rj,rrH,r1z,ra,r2,rb,r0d,rh,rF,r0a,r3o,r5,r53,r0,r3V],[3,wO,w9,w3N,w2p,w0o,w3V,w9,w3O,w0d,w0G,wH,wI,wJ,wK,w0t,wL,w16,w50]⟩,⟨[r3c,r5,rd,r1c,rj,r1,ra,r2,r0V,re,ri,r4,rh,rF,r0a,r3o,r53,r0,r3V],[3,w0t,w9,w0o,w1p,wO,w9,w51,w53,w52,w0G,w0d,wH,wI,wJ,wK,wL,w0u,w50]⟩,⟨[r3c,rj,r05,r5,rf,rCZ,r1z,rrH,r2,ri,r4,rh,rF,r0a,r3o,r53,r0,r3V],[1,0x1481a4dcfce736800,wS,w0j,w0M,w9,w20,w0a,0x1b24b298e521aec00,w0a,w01,wx,wy,wz,wq,wA,wY,wq]⟩,⟨[r3c,rx,ra,r3,r1o,r1z,rq,rd,r5,r6a,r9,rh,rbx,r9I,r8I,raE,r4,r05,r0],[1,w2X,w8b,0x99886698975fc00,0x4d0d57fc767e2800,w20,-0x3ccf6a19ca2325e8,w8b,w0j,w2X,w01,wx,wz,wA,wq,wy,w0a,wS,wY]⟩,⟨[r3c,rd,rx,r4,rf,r1z,ra,rq,r5,r9,rh,rbx,r9I,r8I,raE,r6h,rj,r05,r0],[3,w9,w0o,w0G,w3N,w3V,w9,w3q,w0t,w0d,wH,wJ,wL,wK,wI,wc4,0x3776d6f6a465a6800,wO,w0u]⟩,⟨[r3c,rq,rr,r3M,r1z,r2,r5,rj,rh,rbx,r9I,r8I,raE,r7X,r4,r05,r0],[1,wc5,w4X,w0a,w20,0x56ffceeb70bb8c00,w0j,w9,wx,wz,wA,wq,wy,w9,w01,wS,wY]⟩,⟨[r3c,rd,rr,r0d,ry,r1z,ra,rq,r5,rj,rh,rbx,r9I,r8I,raE,r2,rb3,r05,r0],[3,w9,w3N,0x242842e6d8ad2f800,w0d,w3V,w9,w3q,w0t,w2p,wH,wJ,wL,wK,wI,w3O,w0o,wO,w0u]⟩,⟨[r3c,rx,rr,rq,r1z,ra,rd,r1o,r5,rb,rg,rh,rbx,r9I,r8I,raE,rN,r6a,r05],[1,w4W,0x266219a625d7f000,w5z,w20,w9,w9,0x3043c4bfda1c3400,w0j,wY,w4Y,wx,wz,wA,wq,wy,w1A,w2p,wS]⟩,⟨[r3c,rd,rx,rf,r1z,ra,rq,r5,r6h,rg,rh,rbx,r9I,r8I,raE,rN,rb,r05,rj],[3,w9,w0o,w3N,w3V,w9,w3q,w0t,wc4,0x1b30e1ebaf66e800,wH,wJ,wL,wK,wI,w16,w0u,wO,0x3776d6f6a465a6800]⟩,⟨[r3c,rq,rx,rb,rr,r1z,r2,r5,r7X,rg,rh,rbx,r9I,r8I,raE,rN,rj,r05],[1,wc5,w0a,wY,w4X,w20,w72,w0j,w9,w4Y,wx,wz,wA,wq,wy,w1A,w9,wS]⟩,⟨[r3c,rb3,rj,r1z,rq,r0w,r5,r4,r2,rh,rbx,r9I,r8I,raE,rwV,r9,r05,r0],[1,w0a,w9,w20,wc5,w4X,w0j,w0a,w72,wx,wz,wA,wq,wy,w9,w01,wS,wY]⟩,⟨[r3c,ri3,r2,r0I,r6i,r1z,ra,ri,rd,r05,ry,rh,r25,r0a,r5Q,r5,rj,r0,rm0],[3,w0o,w3O,w9,w50,w3V,w9,w3N,w9,wO,0xdddb5bda91969a00,wH,wI,wJ,wK,w0t,w1p,w0u,wL]⟩,⟨[r3c,r5,r6Z,rj,ra,r1z,rd,ry,r2,r0d,rr,rh,r25,r1b,r2k,r05,rot,r0,r4c],[3,w0t,w0o,w2p,w9,w3V,w9,w0d,w3O,0x242842e6d8ad2f800,w3N,wH,wI,wJ,wK,wO,wL,w0u,w50]⟩]
theorem Qz:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r3c,r2i,r6C,rj,rd,r2,r1,ra,re,r0g,r5,rb,rg,rh,r25,r0a,rfN,r53,r0,r0V],[5,0x1ce71a79552e7300,w0o,w2s,w0M,w30,w1h,w0M,w0o,w0o,w0Q,w1B,w2t,w1a,w1i,w1b,w1c,w1d,w2G,w3W]⟩,⟨[r3c,rd,r2i,rj,re,r2,r1,ra,r0g,r6C,r5,rb,rg,rh,r25,r0a,r3o,r53,r0,r0V],[5,w0M,w55,w2s,w0o,w30,w1h,w0M,w0o,w0o,w0Q,w1B,w2t,w1a,w1i,w1b,w1c,w1d,w2G,w3W]⟩,⟨[r3c,rd,rO,rj,re,r2,r1,ra,r0g,r6C,r5,rb,rg,rh,r25,r0a,r3o,r53,r0,r0V],[5,w0M,w55,w2s,w0o,w30,w1h,w0M,w0o,w0o,w0Q,w1B,w2t,w1a,w1i,w1b,w1c,w1d,w2G,w3W]⟩,⟨[r3c,r89,rd,rr,r2,r0f,r5,r2g,ra,rj,r6C,r0g,rb,rh,rF,r0a,r3o,r53,r0,r3V],[15,-0x44b0f9d7b8a9e594e,w2H,0x6b4d19b6870beec00,wc6,-0x3dbaaccc46efb2f0,w2Y,w2t,w2H,w76,w3X,w4Z,w3P,w3Q,w3R,w3S,w3T,w3U,wc7,w77]⟩,⟨[r3c,r6C,r1Y,rj,rr,r3V,rd,ra,r0g,r2,r5,rb,rg,rh,rF,r0a,r3o,r53,r0,rbu],[15,w3X,w1h,w76,w3X,w77,w2H,w2H,w3X,wc6,w2Y,w3P,0x73c152f13bb96ac00,w3Q,w3R,w3S,w3T,w3U,wc7,wc8]⟩,⟨[r3c,r0g,r3V,rj,rr,re3,r6C,ra,rd,r2,r5,rb,rg,rh,rF,r0a,r3o,r53,r0,re4],[5,w0o,w55,w2s,w0o,w1h,w0o,w0M,w0M,0xa477e3429dfa3c00,w0Q,w1B,w2t,w1a,w1i,w1b,w1c,w1d,w2G,w3W]⟩,⟨[r3c,r89,rd,r0w,r2,r0f,rj,r91,ra,r5,r6C,ri,r4,rh,rF,r0a,r3o,r53,r0,r3V],[5,wc9,w0M,w0M,0xa477e3429dfa3c00,w8r,w2s,w8s,w0M,w0Q,w0o,w4Z,w1B,w1a,w1i,w1b,w1c,w1d,w2Z,w55]⟩,⟨[r3c,r6C,r1Y,re,r91,r3V,rd,ra,r2,rj,r5,ri,r4,rh,rF,r0a,r3o,r53,r0,rbu],[15,w3X,w1h,w2H,-0x44b753661dce20800,w77,w2H,w2H,0x4de07a279b8a35800,w76,w2Y,wbY,w3P,w3Q,w3R,w3S,w3T,w3U,w75,wc8]⟩,⟨[r3c,r3V,rd,rj,r2,re3,r6C,ra,r0g,r91,r5,r4,r0w,rh,rF,r0a,r3o,r53,r0,re4],[15,w77,w2H,w76,wc6,w8o,w3X,w2H,w4Z,-0x2695c650693dce400,w2Y,w3P,0x6b4d19b6870beec00,w3Q,w3R,w3S,w3T,w3U,w75,0x40d54f0af43aea65e]⟩,⟨[r3c,r1q,r7Z,rf,rj,r78,r33,r0g,r05,r2,ri,rb,rh,r25,r0a,r3o,r53,r0,rbs],[1,w8t,w0j,wca,wcb,wcc,w20,w0j,wS,wcd,wce,w01,wx,wy,wz,wq,wA,w1A,wcf]⟩,⟨[r3c,r1q,r7Z,rf,r0g,rj,r78,r33,rb,r05,ri,r2,rh,r25,r0a,r3o,r53,r0,rh2],[1,w8t,w0j,wca,w0j,wcb,wcc,w20,w01,wS,wce,wcd,wx,wy,wz,wq,wA,w1A,wcf]⟩,⟨[r3c,r1q,r7Z,rf,r0g,rj,r78,r33,ri,r05,r2,rb,rh,r25,r0a,r3o,r53,r0,r5G],[1,w8t,w0j,wca,w0j,wcb,wcc,w20,wce,wS,wcd,w01,wx,wy,wz,wq,wA,w1A,wcf]⟩,⟨[r3c,rd,rq,re,r2,r1I,r1,ra,rj,r5,ri,rb,rh,rh4,reH,r2d,r0V,rce,r0,r9I],[3,w9,w3q,w52,w51,w2X,wO,w9,w1p,w0t,w0G,w0d,wH,0xa09f7d4da699d6e8,wJ,wK,w53,wI,w16,wL]⟩,⟨[r3c,rd,rq,re,r2,r1I,r1,ra,rj,r5,ri,rb,rh,rh5,r9I,r2k,r0V,rfO,r0,re2],[3,w9,w3q,w52,w51,w2X,wO,w9,w1p,w0t,w0G,w0d,wH,0xaf2b488da5ecddc8,wL,wK,w53,wJ,w16,wI]⟩,⟨[r3c,rd,rq,re,r2,reE,r1,ra,rj,r5,ri,rb,rh,r9I,r1I,rfO,r2k,r0V,rce,r0],[3,w9,w3q,w52,w51,0x988c9220526108b0,wO,w9,w1p,w0t,w0G,w0d,wH,wL,w2X,wJ,wK,w53,wI,w16]⟩,⟨[r3c,rd,rq,re,rr,r1I,r1z,ra,rj,r5,rb,rh,rbx,r9I,r8I,raE,rlW,r0d,r05,r0],[3,w9,w3q,0x2fe9d43a6954cc00,0x2ad0efab17f41e400,w2X,w3V,w9,w1p,w0t,w0d,wH,wJ,wL,wK,wI,w2X,w0G,wO,w16]⟩,⟨[r3c,rq,rrB,rj,r1z,ri,riM,ry,r0g,rh,rbx,r9I,r8I,raE,r0I,r0b,r1n,r05,r0],[1,0x6ac63b89c2c4f218,0x2a136b1096e03000,0xc38864a3526bd000,w20,0x1471aa6e42c3b5000,w0j,0x17f4ebe059477f800,w0Q,wx,wz,wA,wq,wy,0x13ef2194a490dce00,0x13f82bd2fac929c00,0x39bbf928041dc400,wS,wY]⟩,⟨[r3c,rd,rq,re,r1I,r1z,ra,r2,rj,r5,ri,r4,rh,rbx,r9I,r8I,raE,rlW,r05,r0],[3,w9,w3q,w52,w2X,w3V,w9,w51,w1p,w0t,w0G,w0d,wH,wJ,wL,wK,wI,w2X,wO,w0u]⟩,⟨[r3c,r5,r8a,r1s,roj,rU,r6i,r1,ra,rr,rj,r0V,r0g,ry,rh,r25,r0a,r5Q,r0,rm0],[1,w0j,0x2ddacaff6ca25800,-0x3c5610bf17052c00,0x159a06938065d400,0x9564e8e584732c00,0xa1fac93a625e186,wS,0x5bb595fed944b000,0x9564e8e584732c00,w4V,0x2b3bc3e3373c1dc2,0xe7b45bfaa62d400,w01,wx,wy,wz,wq,wY,wA]⟩,⟨[r3c,rj,r1s,rd,ric,re,r1,rwB,r5,r0V,ra,r0d,ry,rh,r25,r0a,r5Q,r6i,r0,rm0],[7,0x4bf87bd3a14cdd000,-0x41b8b6227738d3c00,wcg,wc4,0x134355ff1d9f8a000,0x1cce94e7dcd64270,0x38170b22e8690ec00,0x1c442ed7ca65b000,0x6190435122776e04e,wcg,0x545df16ff99419800,wch,wci,0x34c7a9a9c2f0f138,wcj,wck,0xafbb34dbd8c556aa,0x2c2a89312c3ee3000,wcl]⟩,⟨[r3c,rN,r8a,r1s,roj,r2g,r6i,r1,ra,rr,rj,r0V,rg,r5,rh,r25,r0a,r5Q,rb,rm0],[1,w1A,0x2ddacaff6ca25800,-0x3c5610bf17052c00,0x159a06938065d400,0xe7b45bfaa62d400,0xa1fac93a625e186,wS,0x5bb595fed944b000,0xa3e02ea52ed60000,w4V,0x2b3bc3e3373c1dc2,w4Y,w0j,wx,wy,wz,wq,wY,wA]⟩,⟨[r3c,r0w,r1s,r2,rf,r6i,r1z,rdZ,r5,ri,r4,rh,r25,r0a,r5Q,r91,r05,r0,rm0],[1,w4W,w9,0x104a57c3ce16b3c00,w9,-0xccdb8ec102b4a7a,0xe3c77b1cc74ec42e,w0M,w0j,w0a,w01,wx,wy,wz,wq,w9,wS,wY,wA]⟩,⟨[r3c,ra,r1s,rd,re,r2,r1,rj,r5,r9I,r0g,rb,rg,rh,rF,reH,r1f,r0V,r0,r7o],[5,w0M,w8s,w0M,w0o,w30,w1h,w2s,w0Q,w1d,w0o,w1B,w2t,w1a,w1i,w1b,w1c,w3W,w2G,w55]⟩,⟨[r3c,r05,r1s,rok,r8a,rU,rr,r1,r2,ra,r5,rj,ry,rh,r25,r1b,r2k,rot,r0,r4c],[1,0x360d5bc7ec5e3e,-0x269d281f9770ee00,0x39ce34f2aa5ce600,w5J,w54,w54,0x3e775a0c556cfd2,w8q,w9,w0j,w9,w01,wx,wy,wz,wq,wA,wY,wq]⟩,⟨[r3c,r05,r1s,rok,rb,rj,rr,r1,r2,ra,rN,rg,r5,rh,r25,r1b,r2k,rot,r8a,r4c],[1,0x360d5bc7ec5e3e,-0x269d281f9770ee00,0x39ce34f2aa5ce600,wY,w9,w54,0x3e775a0c556cfd2,w8q,w9,w1A,w4Y,w0j,wx,wy,wz,wq,wA,w5J,wq]⟩,⟨[r3c,rf,r7Z,r05,r1z,r6Z,r2,ri,re,r1s,r4,rh,r25,r1b,r2k,r91,rot,r0,r4c],[1,0xa206dcc68e12ec00,w0j,wS,0x144b14049c662442e,wcm,0x1351d358988a1bc00,w0a,0x58d920ca117ea000,w8t,w01,wx,wy,wz,wq,0x79a5754923cacc00,wA,wY,-0x14e13405256cea7a]⟩,⟨[r3c,rcc,r0g,re,rH,r4u,r1z,rj,r05,r1s,rb,rh,rF,r0a,r5Q,ri,r53,r7Z,r4S],[27,wcn,wco,wcp,wcq,wcr,wcs,wct,0x6f1cd0a2e615dbb0,wcu,wcv,wcw,wcx,wcy,wcz,wcA,wcB,wcC,-0x4aca66ecfdc1d82de]⟩,⟨[r3c,r7r,raC,rj,r7,r1s,r1z,r05,rf,r4,r9,rh,rF,r0a,r5Q,rwC,r53,r0,r4S],[5,w8p,0x8aa919689afe20400,0x15f68a60d05b0b6400,0x25c989fca7d0662000,0xdf0e6ca7c2c559800,0x1d506bda1068626ce6,w1h,0x23e7712b4c8760fc00,w4Z,w1B,w1a,w1i,w1b,w1c,wcD,w1d,w2Z,-0x58659d08ecd4c0862]⟩,⟨[r3c,rD0,r4u,rH,re,rj,r1z,r05,rwD,r1s,r0g,r4,rh,rF,r0a,r5Q,r53,r0,r4S],[3,0x30df074b6a441b400,0x151dfcc7c104d1800,w0a,0x22fc93e8d5b18fc00,0xb7113b7841c1f800,0x2bee16eaed99fac8a,wO,w0t,0x395340861ef197400,w0a,w0d,wH,wI,wJ,wK,wL,w0u,-0xe9e547f1d9924c6e]⟩,⟨[r3c,r7r,rr,raC,rD1,r2g,r1s,r1z,r05,rj,r4,r9,rh,rF,r0a,r5Q,r53,r0,r4S],[1,w19,0x129fc0ae7b7b33800,0x314f4fbb29ac2800,0x5bda6eacfb8eaa00,0x34aca2a80098ee00,0x10d360d1de374a00,0x6af99c4225f9a02e,wS,w5I,w0a,w01,wx,wy,wz,wq,wA,wY,-0xa07d0ff866baffa]⟩,⟨[r3c,r7r,r0w,r05,r1s,rH,re,r1z,rj,ri,r4,rh,rF,r0a,r5Q,r91,r53,r0,r4S],[3,w74,-0x261b227a46beb6800,wO,0x8e54912296348800,wcm,0x23c6ee287a18dc00,w8u,w1p,w0G,w0d,wH,wI,wJ,wK,0x51c275e676c85800,wL,w0u,w2r]⟩,⟨[r3c,rcP,r05,r2g,r4u,r1z,rj,r40,rr,r4,r9,rh,rF,r0a,r5Q,r1s,r53,r0,r4S],[3,w74,wO,0x177cd52323dc5e00,0xe2638181d97d1600,w8u,0x2ec5f492e155f1500,0x46831c990a5ec900,0x4d18962f9ed554900,w0G,w0d,wH,wI,wJ,wK,0x2531b9426492eb400,wL,w0u,w2r]⟩]
theorem Q9:WidePrice73.allOkay73 19 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r3c,r8q,reu,rj,r1s,r4u,r1z,r8r,r05,r4,r9,rh,rF,r0a,r5Q,rf,r53,r0,r4S],[3,w0t,w5K,w5L,w5M,w5N,w5O,w2F,wO,w0G,w0d,wH,wI,wJ,wK,w5P,wL,w0u,-0x9f8d613c6f5a3f6e]⟩,⟨[r3c,r8q,rj,r05,r8r,r1s,r1z,reu,r4u,r4,r9,rh,rF,r0a,r5Q,rf,r53,r0,r4S],[3,w0t,w5L,wO,w2F,w5M,w5O,w5K,w5N,w0G,w0d,wH,wI,wJ,wK,w5P,wL,w0u,-0x9f8d613c6f5a3f6e]⟩,⟨[r3c,rcc,r0g,re,rH,rj,r1z,r4u,r05,r1s,rb,rh,r25,r0a,r3o,ri,r53,r7Z,r5G],[27,wcn,wco,wcp,wcq,wct,wcs,wcr,0x6f1cd0a2e615dbb0,wcu,wcv,wcw,wcx,wcy,wcz,wcA,wcB,wcC,0x4aca66ecfdc1d82de]⟩,⟨[r3c,r7r,r1s,rj,r7,raC,r1z,r05,rf,r4,r9,rh,r25,r0a,r3o,rH,r53,r0,r5G],[3,w74,0x8e54912296348800,0x1daf58036555f9400,0x9ceb24a0b8f13c00,0x51c275e676c85800,w8u,wO,w2q,w0G,w0d,wH,wI,wJ,wK,wcD,wL,w0u,0x62fb46004fee0f6e]⟩,⟨[r3c,rcP,re,r05,r5u,rH,r1z,rj,r2,ri,r4,rh,r25,r0a,r3o,r1s,r53,r0,r5G],[3,w74,0x118102d539368a400,wO,0x6573562f5ad05c00,0x946d0075a2891800,w8u,0x23052c8861a1f1800,0xa286c944a2877000,w0G,w0d,wH,wI,wJ,wK,-0x3c921b3c1f6c3000,wL,w0u,0x62fb46004fee0f6e]⟩,⟨[r3c,r8q,reu,rj,r1s,r4u,r1z,r8r,r05,r4,r9,rh,r25,r0a,r3o,rf,r53,r0,r5G],[3,w0t,w5K,w5L,w5M,w5N,w5O,w2F,wO,w0G,w0d,wH,wI,wJ,wK,w5P,wL,w0u,w8v]⟩,⟨[r3c,r8q,reu,r05,r8r,rj,r1z,r1s,r4u,r4,r9,rh,r25,r0a,r3o,rf,r53,r0,r5G],[3,w0t,w5K,wO,w2F,w5L,w5O,w5M,w5N,w0G,w0d,wH,wI,wJ,wK,w5P,wL,w0u,w8v]⟩,⟨[r3c,r8y,r7Z,r4u,rb,re,r1z,rj,r05,rH,r0g,r1s,rh,r25,r0a,r3o,ri,r53,r0],[3,0x3ea39c0f7046bf6e,w0t,0x589ad5dc11073800,w0d,0xf585fa7cc9f87400,0x136ce27c66ae3348a,0x1a438f972a1256800,wO,0x9a6d20d352135c00,0x374d428c19c8a000,0xdea077adb92f7800,wH,wI,wJ,wK,0x7b5a4f92780f9c00,wL,w16]⟩,⟨[r3c,r0g,r1s,re,r0f,r2,rwE,ra,rj,rd,r5,rb,rg,rh,r25,r0a,r1f,r53,r0,r89],[5,w0o,w8s,w0o,w8r,w30,w55,w0M,w2s,w0M,w0Q,w1B,w2t,w1a,w1i,w1b,w1c,w1d,w2G,wc9]⟩,⟨[r3c,rd,r2,r0g,r0f,r1s,re,ra,r5,r89,rj,rb,rg,rh,rF,r0a,r1f,r53,r0,rwF],[5,w0M,w30,w0o,w8r,w8s,w0o,w0M,w0Q,wc9,w2s,w1B,w2t,w1a,w1i,w1b,w1c,w1d,w2G,w55]⟩,⟨[r3c,rcc,r0f,re,rH,r4u,r0g,rj,r89,r1s,rb,rh,r25,r0a,r1f,ri,r53,r7Z,rcD],[27,wcn,-0x6f1cd0a2e615dbb0,wcp,wcq,wcr,wco,wct,wcs,wcu,wcv,wcw,wcx,wcy,wcz,wcA,wcB,wcC,0x4aca66ecfdc1d82de]⟩,⟨[r3c,r7r,r4u,r0f,rpR,r1s,r0g,raC,r89,roI,r4,rg,rh,r25,r0a,r1f,r53,r0,rcD],[7,0xe22176be532d800,0xd95b9efdb38be800,-0x1cce94e7dcd64270,0xa7e2e4ef56ff08800,0x43eca1af481bb8800,0x96bedbad293386400,0x1321bfa196633c00,0x71969b4471814c542,0x3bfe89ef9347b7000,wch,0x19a0d9a4f7ed086000,wci,0x34c7a9a9c2f0f138,wcj,wck,wcl,0x2c2a89312c3ee3000,0xe6f4f8ab652b7956]⟩,⟨[r3c,r7r,rj,r7,r0f,r1s,re,raD,r89,r4,r9,rh,r25,r0a,r1f,rq0,r53,r0,rcD],[5,w8p,0xc0ecdf920e3507400,0xbc9d5390ac0c01400,w8r,0xdf0e6ca7c2c559800,0x12924dfe39279cf400,0x8aa919689afe20400,0x1d506bda1068626ce6,w4Z,w1B,w1a,w1i,w1b,w1c,wcD,w1d,w2Z,0x58659d08ecd4c0862]⟩,⟨[r3c,r1s,re,r0f,r89,rhx,rD2,riN,raC,raD,r4,r9,rh,r25,r0a,r1f,r53,r0,rcD],[3,0x186f83a5b5220da00,0x1ff2b894810356000,wcE,0x3e9e90491e0e2d88a,w0t,0x4ce7bd58b2f267600,0x2a83a5192178a5600,wcg,0x21c7c054cd5c27000,w0G,w0d,wH,wI,wJ,wK,wL,w0u,0x15a082026fc4b7cee]⟩,⟨[r3c,r7r,r1s,raC,r0f,rxe,rr,riN,rj,r89,r4,r9,rh,r25,r0a,r1f,r53,r0,rcD],[1,w19,0x10d360d1de374a00,0x314f4fbb29ac2800,wcF,0x5bda6eacfb8eaa00,0x129fc0ae7b7b33800,0x34aca2a80098ee00,w5I,0x6af99c4225f9a02e,w0a,w01,wx,wy,wz,wq,wA,wY,0xa07d0ff866baffa]⟩,⟨[r3c,r7r,rf,r0f,r1s,rj,r2,r89,rdV,ri,r4,rh,r25,r0a,r1f,r91,r53,r0,rcD],[1,w19,w0M,wcF,0x9dfd1f3a03721c00,0x5ce2de569c1f7000,0x15d7e9d06f2e9dc00,0x1854d1912706f442e,wcm,w0a,w01,wx,wy,wz,wq,w5G,wA,wY,0x20fe6caac54f5a7a]⟩,⟨[r3c,rcP,r0f,r1s,r2g,rxe,r2,rr,rj,r4,r9,rh,r25,r0a,r1f,r89,r53,r0,r4u],[1,w19,wcF,0x4264d40c587cd218,wbW,0x83f9b2ab153d69e8,0x54f79f9a63a8e3e8,0x183acc2204ba78000,0xdeefe204ae800bf8,w0a,w01,wx,wy,wz,wq,0x503a1998bf85203e,wA,wY,0x1f789a4796bfe408]⟩,⟨[r3c,r8q,reu,rj,r1s,r4u,r8r,r0f,r89,r4,r9,rh,r25,r0a,r1f,rf,r53,r0,rcD],[3,w0t,w5K,w5L,w5M,w5N,w2F,wcE,w5O,w0G,w0d,wH,wI,wJ,wK,w5P,wL,w0u,w8v]⟩,⟨[r3c,r8q,r0f,r89,r8r,r1s,rj,reu,r4u,r4,r9,rh,r25,r0a,r1f,rf,r53,r0,rcD],[3,w0t,wcE,w5O,w2F,w5M,w5L,w5K,w5N,w0G,w0d,wH,wI,wJ,wK,w5P,wL,w0u,w8v]⟩,⟨[r3c,r0g,r1Y,re,rwG,r2,r1s,ra,rj,rd,r5,rb,rg,rh,r25,r0a,r1f,r53,r0,rbu],[15,w3X,w1h,w3X,w77,0x638dce029b6d0bc00,-0x44b753661dce20800,w2H,w76,w2H,w2Y,w3P,0x73c152f13bb96ac00,w3Q,w3R,w3S,w3T,w3U,wc7,wc8]⟩,⟨[r3c,r5,rbu,r2,r0g,r1s,rH,ra,rj,r05,rb,ri,rh,rF,reH,r1f,rd,r53,r0,rwH],[1,w0j,0x191d2c1548a4222e,0x52160479f3340f00,w71,-0x181ad74490737500,0x3d7d8cc7c88283c0,0xd47de3ea79b99c0,w4W,wS,w01,w71,wx,wy,wz,wq,0xd47de3ea79b99c0,wA,w1A,-0x629c9ccbc5d7d9a]⟩,⟨[r3c,rwI,rbu,re,r4u,rj,r1s,r7Z,r0g,r05,rH,rb,rh,r25,r0a,r1f,ri,r53,r0],[3,0x3ea39c0f7046bf6e,0x136ce27c66ae3348a,0xf585fa7cc9f87400,0x589ad5dc11073800,0x1a438f972a1256800,0xdea077adb92f7800,w0t,0x374d428c19c8a000,wO,0x9a6d20d352135c00,w0d,wH,wI,wJ,wK,0x7b5a4f92780f9c00,wL,w16]⟩,⟨[r3c,r0g,r1s,r8a,rH,re3,re,ra,rj,rd,r5,r2,rb,rh,r25,r0a,r1f,r53,r0,re4],[3,w0a,-0x799ed43394464bd0,0x19337721527877d0,0x7ad6c457fde0a33c,wO,0x92d24b54e6bec3a0,0x6605cca9b37c36ac,0x1efbd90d2ff969830,0x339ede670e8b470c,w0t,w3O,w0d,wH,wI,wJ,wK,wL,w16,0xaec8f964421e8e6]⟩]
theorem Qm:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r3c,rq,re,rd,r2,r1D,r1,ra,rj,r0g,r5,rb,rg,rh,rD3,reH,r2d,r0V,rlZ,r0,r9I],[5,w8w,w0o,w0M,w30,wcG,w1h,w0M,w2s,w0o,w0Q,w1B,w2t,w1a,0x35ebe9d1f1d472d8,w1b,w1c,w3W,w1i,w2G,w1d]⟩,⟨[r3c,rq,re,rd,r2,r1D,r1,ra,rj,r0g,r5,rb,rg,rh,rD4,r9I,r2k,r0V,rxf,r0,re2],[5,w8w,w0o,w0M,w30,wcG,w1h,w0M,w2s,w0o,w0Q,w1B,w2t,w1a,0x4e2a3c91f0b428f8,w1d,w1c,w3W,w1b,w2G,w1i]⟩,⟨[r3c,rq,re,rd,r2,reE,r1,ra,rj,rg2,r5,rb,rg,rh,r9I,rtM,rfO,r2k,r0V,rce,r0],[5,w8w,w0o,w0M,w30,0x28770c866575c5d0,w1h,w0M,w2s,w0o,w0Q,w1B,w2t,w1a,w1d,wcG,w1b,w1c,w3W,w1i,w2G]⟩,⟨[r3c,rq,re,rd,r2,r1D,r1,ra,rj,r0g,r5,rb,rg,rh,r0Z,r9I,r8I,rxf,r0V,rlZ,r0],[3,0x52a9a45f5b1dedc8,wcH,w8x,w3O,wcI,wO,w8x,w1p,wcH,w0t,w0d,0x4f117c0917ce2bc0,wH,0xa1dc321995d71740,wL,wK,wJ,0xd3bf40459ba6bc6,wI,w16]⟩,⟨[r3c,rd,rq,r2,r1I,rj,ra,r05,r5,ri,rb,rh,rpv,r0Z,rfO,rce,r3M,rxg,r5Y,r0,r5O],[3,w9,w3q,0xafad5dddeb1b9908,wcI,0x205795b78cc5b79f0,w9,wO,w0t,0x11dca6abb3fb5e5f0,w0d,wH,wK,0xdf97321854706508,wJ,wI,0x377ac7b85b39610,wL,0x270522d6654f0b24,w16,0x3ae281e8f7ad9546]⟩]
theorem QZ:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r3c,rq,re,rd,r2,r1D,r0g,ra,rj,r05,r5,rb,rg,rh,rxh,reH,rF,rlZ,rD5,r5r,r0,r5O],[5,w8w,w0o,w0M,w30,0x1a968a78298f18c4,w0o,w0M,w2s,w1h,w0Q,w1B,w2t,w1a,w1c,w1b,0xb1ca59361af4a64,0x1a968a78298f18c4,w1d,0x41088f655383bd3c,w2G,0x16e5a89d3d8df731a]⟩,⟨[r3c,r05,rq,re,r1I,riP,rd,ra,rg,rj,r2,rb,rh,rmE,r5,r0Z,rD6,rg2,rD7,rxi,r0,r5O],[3,wO,0x52a9a45f5b1dedc8,0x116db11c4344eb9d0,0x270522d6654f0b24,wcI,w8x,w8x,0x4f117c0917ce2bc0,w1p,0x18c9cd8e85594a248,w0d,wH,wK,w0t,0x53d1ec6ccb3900f8,wJ,wcH,wL,wI,w16,0xb5a9085396c02286]⟩,⟨[r3c,r05,rq,re,r1I,riP,rd,ra,rg,rj,r2,rb,rh,rfO,r5,rxi,rxh,rg2,rxg,rce,r0,r5O],[7,0x1cce94e7dcd64270,0x130a3bac4e391d6c8,0x28aa9d41f24b7b190,0x312305bddc1beed8,0x71876f49ed11fd8c,0x14b91fa4b5426fe10,0x14b91fa4b5426fe10,0x2af69abf750371690,0x4bf87bd3a14cdd000,0x3499c0db151cc79b0,wch,wci,wcj,0x1c442ed7ca65b000,0x167b7355ab598e38,wck,0x1c61dbd27b447f630,wcl,0x1e4c365417976300,0x17130cd52dd9dca00,0x24f8396f1f632527e]⟩]
theorem Q0h:WidePrice73.allOkay73 21 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r1o,r24],[1,1]⟩,⟨[r24,r1o],[1,1]⟩,⟨[rol,rom],[1,1]⟩]
theorem Qv:WidePrice73.allOkay73 1 C16=true:=by decide +kernel
abbrev C17:_L:=[⟨[r76,r1o,ra],[1,1,2]⟩]
theorem Q0w:WidePrice73.allOkay73 2 C17=true:=by decide +kernel
abbrev C18:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rgg,rjr],[-1,1]⟩,⟨[r0s,r6z],[1,-1]⟩,⟨[r0s,ren],[1,1]⟩,⟨[ran,r0s],[-1,1]⟩,⟨[ran,r6z],[1,-1]⟩,⟨[ran,ren],[1,1]⟩,⟨[r0s,rcx],[1,1]⟩,⟨[r9V,rcx],[1,1]⟩,⟨[r0s,rbg],[1,1]⟩,⟨[r9V,rbg],[1,1]⟩,⟨[r6z,rbg],[1,1]⟩,⟨[r0s,r7x],[1,1]⟩,⟨[r9V,r7x],[1,1]⟩,⟨[r6z,r7x],[1,1]⟩]
theorem Qj:WidePrice73.allOkay73 3 C18=true:=by decide +kernel
abbrev C19:_L:=[⟨[r44,rD8,rD9,r9M,r9q,rri],[-4,8,4,4,8,1]⟩]
theorem Q0v:WidePrice73.allOkay73 5 C19=true:=by decide +kernel
abbrev C20:_L:=[⟨[ro3,r7,ro4,ro5,ro6],[4,4,4,4,1]⟩,⟨[r44,rw9,r0w,r0d,rDa,r9q,rri],[-6,2,-6,10,10,12,1]⟩,⟨[rba,r7,r5q,r54,rbb,r3B],[1,1,-3,2,1,1]⟩]
theorem Q0i:WidePrice73.allOkay73 6 C20=true:=by decide +kernel
abbrev C21:_L:=[⟨[r1o,ra,rlI,r3B,rdK,rlJ,ra4,rlK],[22,2,2,-62,17,1,62,-4]⟩,⟨[r2,rju,r3B,rdK,rr,rjv,ra4,rjw],[2,2,-62,17,22,1,62,-4]⟩]
theorem Q0o:WidePrice73.allOkay73 7 C21=true:=by decide +kernel
abbrev C22:_L:=[⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rgi,rdM],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,rgj,rgk,r8,rgl,rg,rgm,rgn,rdL],[14,5,6,1,2,2,1,-1,2]⟩,⟨[r2m,r9g,r2,r3,rjx,r7,r27,rfn,rjy],[2,-6,14,6,10,2,6,12,1]⟩,⟨[r44,ra4,r7,rwJ,r3,r9q,rkm,rg,rwK],[-6,6,6,10,2,12,2,14,1]⟩]
theorem Q07:WidePrice73.allOkay73 8 C22=true:=by decide +kernel
abbrev C23:_L:=[⟨[rgh,rhZ,rwY,rwZ,rg1,ri0,r1r,rx0,ra,rx1],[12,2,-6,6,6,6,2,16,14,1]⟩,⟨[r5m,ra,rgo,r8,rgp,r43,r2O,rbU,rgq,rgr],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[rfm,rjz,ra,rjA,rg,rjB,r2O,rdf,rjC,rjD],[6,-6,14,16,6,2,2,12,6,1]⟩,⟨[r44,r9v,rx2,r3,rx3,r1,r9q,r9M,rx4,rhH],[-4,24,20,56,8,8,8,4,24,-1]⟩,⟨[r44,r54,rg,rjt,r3,rDb,r9q,r9M,rDc,rDd],[-6,10,14,10,2,2,12,6,6,1]⟩,⟨[rlC,r7,rjE,r4w,rg,rdf,rlD,rdY,r3,rlE],[10,6,-6,10,2,12,2,6,14,1]⟩,⟨[r44,r8,r7,rbp,r3,r9q,rra,rkh,rjF,rrb],[-6,14,6,2,2,12,6,6,16,1]⟩,⟨[r9N,rDe,rDf,rDg,rf8,rDh,rf7,r0w,rDi],[3,6,40,-326,80,160,166,50,-30]⟩]
theorem QO:WidePrice73.allOkay73 9 C23=true:=by decide +kernel
abbrev C24:_L:=[⟨[r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,rF,r1b,r0],[1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB]⟩,⟨[r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w1,w4,w5,w6,w0E]⟩,⟨[r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,rF,r0N,r0],[1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB]⟩,⟨[r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r0N],[1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w0E,w1,w4,w5,w6]⟩,⟨[r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,r0W,r1b,r0],[1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB]⟩,⟨[r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r0W,r1b],[1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w0E,w1,w4,w5,w6]⟩,⟨[r2D,ry,r0F,r6,rc,r1,r2,r5,r7,ro,rh,r0W,r0N,r0],[1,w3,w3Y,w04,w05,w2,w2u,w02,w8y,w1,w4,w5,w6,wB]⟩,⟨[r2D,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r0W,r0N],[1,w3Y,w8z,w04,w8A,w2,w2u,w02,wB,w8B,w0E,w1,w4,w5,w6]⟩,⟨[r2D,r1e,ru,rk,rc,r1,ri,r6,r0d,rb,rs,rlF,r57,r3E,r0,r9G],[3,w02,whX,whX,w78,wV,0x33bbc6be4898dd4ad20f23f29ce0,0x3d171469782c4457dd29165c9c0,0x58f0a6d3c7708f60bfd1a46496e0,0x87a444c1a6611830ccaf12c7c2a0,wl,wn,wr,ws,0x2401ccdc959e693f5aab25adb520,0x32c7faa1f23fc8feade01ce71298]⟩,⟨[r2D,rU,rcy,rr,r1,ra,rd,r2,r5,ry,rs,r1V,r23,rj,r3E,r0,rfo],[3,w3Z,w3r,w2I,wV,w04,w04,w56,w0h,wv,wl,wn,wr,whY,ws,w0f,whZ]⟩,⟨[r2D,rg,rcy,rr,r1,ra,rN,r2,r5,rb,rd,rs,r1V,r23,rj,r3E,rfo],[3,w8C,w3r,w2I,wV,w04,w0R,w56,w0h,w0f,w04,wl,wn,wr,whY,ws,whZ]⟩,⟨[r2D,r0J,rk,r2,r1,r0n,r5,ri,r4,rs,r1V,r23,r0w,r3E,r0,r6X],[1,w04,w1C,w40,w2,w05,w02,w05,w3,w1,w4,w5,-0x9746df63fd8edddf3b556b81e1e0,w6,wB,w8D]⟩,⟨[r2D,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r23,ri,r0N,r0,r6X],[1,w8E,w05,w1C,w2,w40,w8F,w02,w3,w1,w4,w5,w8G,w6,w0E,w8D]⟩,⟨[r2D,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r0W,ri,r3E,r0,r6X],[1,w8E,w05,w1C,w2,w40,w8F,w02,w3,w1,w4,w5,w8G,w6,w0E,w8D]⟩,⟨[r2D,r0J,r0n,rk,r1,r2,r0b,r5,rb,rs,r1V,r0W,ri,r0N,r0,r6X],[1,w8E,w05,w1C,w2,w40,w8F,w02,w3,w1,w4,w5,w8G,w6,w0E,w8D]⟩,⟨[r2D,rk,r0n,r1,r2,r0b,r5,ri,rb,rs,r1V,rgs,r0J,rrD,r0,r9r],[1,w1C,w05,w2,w40,w8F,w02,w8G,w3,w1,w4,w5,w8E,w6,w0E,0x10158089be548fac76f089e7624b]⟩]
theorem Qw:WidePrice73.allOkay73 16 C24=true:=by decide +kernel
abbrev C25:_L:=[⟨[r2D,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,rC,rJ,r21,rB,r0,rt],[1,wi0,w8H,wi1,wi2,w2,w8H,wi3,w02,w05,w3,w1,w4,w5,w1C,w6,wB,wi4]⟩,⟨[r2D,r2x,rc,r7,r6,r1,ru,r0S,r4,rg,rs,rC,rJ,rK,rB,r0,rt],[1,w1e,0x3314dd3f565ff56eb02f04c2d5f0,0x36efc30d08a0ba50164358083e40,0x3b044d2ac9b73cc218238722d090,w2,0x3a36d249fc455e6242012cc4ccb0,0x6b8336750abeac09c994f07f590,w3,0x305a862cfc1f824c3c7772dc1e20,w1,w4,w5,w1O,w6,wB,w0J]⟩,⟨[r2D,r1x,r6,re,r1,ru,r3,r8,r4,r9,rs,rC,rJ,rn,rB,r0,rt],[1,w1e,wi5,w1O,w2,wi6,wi7,w57,w05,w3,w1,w4,w5,w0Y,w6,wB,w0J]⟩,⟨[r2D,rn,re,r7,r1,rc,r6,r1a,r4,r8,rs,rC,rJ,r3,rB,r0,rt],[1,w0Y,w1O,w79,w2,w3,w3s,w1e,w3,w7a,w1,w4,w5,w0E,w6,wB,w0J]⟩,⟨[r2D,r3u,re,r7,rc,r6,r1,r3,r0S,r4,r9,rs,rC,rJ,rB,r0,rt],[1,w1e,w1O,0x66b493c81c5edce7bdbb34960e20,w7b,wcJ,w2,0x337e9ee2ab9973a1a567ddbcd720,wcK,0x280d263e857759ef80a61e3d8ae0,0xd258c15ad2725a6eeb2d2e8c400,w1,w4,w5,w6,wB,w0J]⟩,⟨[r2D,r1k,r7,rc,rn,r1,r3,r6,r4,rg,rs,rC,rJ,re,rB,r0,rt],[3,w31,0x156722544c782e3cda776dc400f20,w1q,w5Q,wV,wi8,w8I,wv,w78,wl,wn,wr,w32,ws,w0f,w21]⟩,⟨[r2D,r1y,r7,rc,rn,r1,r3,r6,r4,rg,rs,rC,rJ,re,rB,r0,rt],[3,w5R,0x1843807d5600b4a963a7dda3d4020,w1q,w0Y,wV,0x8951a7b1c9993459b914f9f79300,w8J,wv,w78,wl,wn,wr,w32,ws,w0f,w21]⟩,⟨[r2D,r00,r8,r4,r1,rc,r6,rg,r21,r7,rs,rC,rJ,rK,rB,r0,rt],[43,w41,0x9c94609e4837b87a8f0e99e0f9740,w2J,w33,0xa478d663ab911a923bac32f00f900,0x816573dd6b3a333c69145f0a4b8a0,0xb854d02bcc731c1e66dcb0f8722c0,0x20557bc1f730914759d45fed45e0,0xcd1b952d15412cabd62bd5e4b8680,w34,w35,w36,0x5a3d84ef53ffe617d2bcd1f382660,w37,w3t,-0x3bc8d1670a1317e7529636c4085d8]⟩,⟨[r2D,r1x,ru,rn,r8,r9,r1,re,r6,r4,rs,rC,rJ,r3,rB,r0,rt],[1,w1e,wi6,w0Y,w57,w3,w2,w1O,wi5,w05,w1,w4,w5,wi7,w6,wB,w0J]⟩,⟨[r2D,rn,r1a,re,r3,r1,r6,r7,r4,r9,rs,rC,rJ,r8,rB,r0,rt],[1,w0Y,w1e,w1O,0x36826e30e0a17e993e226d2ef80,w2,w3s,wi9,w05,w3,w1,w4,w5,w7c,w6,wB,w0J]⟩,⟨[r2D,r3u,r3,r00,r8,r1,r6,r7,r4,r9,rs,rC,rJ,re,rB,r0,rt],[1,w31,0x8bc8ba0481917d0ab1b6f31c70,w31,wia,w2,w3s,0x28dc0db553a6728e08f5054023a0,w05,w3,w1,w4,w5,wib,w6,wB,w0J]⟩,⟨[r2D,r1k,r3,r7,r8,r1,r6,rn,r4,r9,rs,rC,rJ,re,rB,r0,rt],[3,w31,wic,wid,w1q,wV,w8I,w5Q,w0Z,wv,wl,wn,wr,w32,ws,w0f,w21]⟩,⟨[r2D,r1y,r3,rn,r8,r1,r6,r7,r4,r9,rs,rC,rJ,re,rB,r0,rt],[3,w5R,wie,w0Y,w1q,wV,w8J,wif,w0Z,wv,wl,wn,wr,w32,ws,w0f,w21]⟩,⟨[r2D,r00,r2N,rk,r21,r1,re,r0S,r4,r9,rs,rC,rJ,r6,rB,r0,rt],[79,wcL,0x239d5ad6e1500849838a09d60b4a60,wig,wih,wcM,wii,0xd544f7d684e15da65051984f13a80,wcN,wcO,wcP,wcQ,wcR,wij,wcS,wcT,wik]⟩,⟨[r2D,r2y,re,rk,r7,r1,r6,r0S,r4,r9,rs,rC,rJ,r8,rB,r0,rt],[1,w1e,wil,w7b,wim,w2,wcJ,wcK,w05,w3,w1,w4,w5,w7b,w6,wB,w0J]⟩,⟨[r2D,r02,r6,rx,rK,r1,rc,rr,r21,r4,rs,rC,rJ,r8,rB,r0,rt],[43,w41,w8K,0xb1fd70e504394ec7471b74b6f4f60,w8L,w33,w2J,0x9c9808ef06427dbbca6bf348d7a40,w8M,w2J,w34,w35,w36,w8N,w37,w3t,w8O]⟩,⟨[r2D,rn,r1x,r3,r7,r1,r4,r8,r6,r9,rs,rC,rJ,re,rB,r0,rt],[1,w0Y,w1e,wcU,w8P,w2,w05,w57,w8Q,w3,w1,w4,w5,w1O,w6,wB,w0J]⟩,⟨[r2D,r02,rK,r21,r6,r7,r1,rc,r4,rg,rs,rC,rJ,r8,rB,r0,rt],[43,w41,w8L,w8M,w8K,wcV,w33,wcW,w2J,wcX,w34,w35,w36,w8N,w37,w3t,w8O]⟩,⟨[r2D,r6,re,rn,r3,r1,rc,r1a,r4,r7,rs,rC,rJ,r8,rB,r0,rt],[1,w3s,w1O,w0Y,w0E,w2,w3,w1e,w3,w79,w1,w4,w5,w7a,w6,wB,w0J]⟩,⟨[r2D,r02,r1p,rk,ru,r1,r6,re,r8,r4,r9,rs,rC,rJ,rB,r0,rt],[11,w8R,0x92793b684e8148e83ce32cc3d00,0x87c200c1060afb6231241413a250,0x16a0bf31715acaa66ea5896d856f0,0x534732be680d1599f2c51951517c,0x2975ddab8fe288fa93f2900e3cc30,0x679e2f4119cbfebc6a16b295da10,0x15426e1674ff648ed6242045889c0,0x24fe73f8296e47e3c8ae879491740,0x127f39fc14b723f1e45743ca48ba0,0x3eb73826a9970e84805101340fb7,0x413e658c4ce871e40ef01aa0b43,0x1b11349cb00671b674f6ddc2cd5e,0xebd54b8dc4aa38633fde9cdecff,0x27560eb4431538545e5a0245961c0,-0xe427fc010411948859a6d2ccb118]⟩,⟨[r2D,r02,r6,r7,r8,r1,rc,r21,r4,rg,rs,rC,rJ,rK,rB,r0,rt],[43,w41,w8K,wcV,w8N,w33,wcW,w8M,w2J,wcX,w34,w35,w36,w8L,w37,w3t,w8O]⟩,⟨[r2D,r1k,ru,rk,re,r1,r6,rn,r8,r4,r9,rs,rC,rJ,rB,r0,rt],[3,w31,win,w8S,w8T,wV,w8U,w5Q,w1q,w0Z,wv,wl,wn,wr,ws,w0f,w21]⟩,⟨[r2D,r02,r6,r4,rg,r1,r7,r21,rc,r8,rs,rC,rJ,rK,rB,r0,rt],[43,w41,w8K,w2J,wcX,w33,wcV,w8M,wcW,w8N,w34,w35,w36,w8L,w37,w3t,w8O]⟩,⟨[r2D,r1y,ru,re,r1,r6,rn,r8,r4,r9,rs,rC,rJ,rk,rB,r0,rt],[3,w5R,wio,w8T,wV,w8U,w0Y,w1q,w0Z,wv,wl,wn,wr,w8S,ws,w0f,w21]⟩,⟨[r2D,r02,rk,re,r21,r1,r0S,r2N,r6,r4,r9,rs,rC,rJ,rB,r0,rt],[79,wcL,wig,wii,wih,wcM,0x644470818c509fe72558554602b00,0x27255f1189148e377ce1d3ee53d220,wij,wcN,wcO,wcP,wcQ,wcR,wcS,wcT,wik]⟩,⟨[r2D,r09,r6,rK,rr,r1,r4,rx,r21,rc,rs,rC,rJ,r8,rB,r0,rt],[43,w41,wcY,wcZ,wip,w33,w2J,0x8713ec7d75396e6b3d44e69997060,wd0,w2J,w34,w35,w36,wd1,w37,w3t,wd2]⟩,⟨[r2D,rn,r1x,r9,r1,r4,r8,r6,r7,r3,rs,rC,rJ,re,rB,r0,rt],[1,w0Y,w1e,w3,w2,w05,w57,w8Q,w8P,wcU,w1,w4,w5,w1O,w6,wB,w0J]⟩,⟨[r2D,r09,r6,r8,rx,r1,rc,r21,r4,rg,rs,rC,rJ,rK,rB,r0,rt],[43,w41,wcY,wd1,0x651f9b8205dc531fa67db30272ac0,w33,0x6a42bf4934b4a7ce9f050e0afad40,wd0,w2J,wip,w34,w35,w36,wcZ,w37,w3t,wd2]⟩,⟨[r2D,r1a,r8,rn,r3,r1,rc,re,r4,r7,rs,rC,rJ,r6,rB,r0,rt],[1,w1e,w7a,w0Y,w0E,w2,w3,w1O,w3,w79,w1,w4,w5,w3s,w6,wB,w0J]⟩,⟨[r2D,r09,r1p,rk,r1,r6,re,r8,r4,r9,rs,rC,rJ,ru,rB,r0,rt],[1,0x57e256d82f1a5ef1be21e7a8b0,0xcd101ff86de832debba471def0,0xf4e744562dd9d82b7e1b246d6e0,w2,0x3abee08611e7c3bce974f19a9f70,0x9936b2d649c51b0a612ab486080,w7c,w05,w3,w1,w4,w5,0x25983bd0e3065fd23b9d21df0430,w6,wB,w0J]⟩,⟨[r2D,r09,r6,r7,r8,r1,rc,r21,r4,rg,rs,rC,rJ,rK,rB,r0,rt],[43,w41,wcY,0xca3f37040bb8a63f4cfb6604e5580,wd1,w33,0xcf625acb3a90faee4582c10d6d800,wd0,w2J,0x10e27d8faea72dcd67a89cd332e0c0,w34,w35,w36,wcZ,w37,w3t,wd2]⟩,⟨[r2D,rn,r1k,rk,r1,r6,re,r8,r4,r9,rs,rC,rJ,ru,rB,r0,rt],[3,w5Q,w31,w8S,wV,w8U,w8T,w1q,w0Z,wv,wl,wn,wr,win,ws,w0f,w21]⟩]
theorem Q0:WidePrice73.allOkay73 17 C25=true:=by decide +kernel
abbrev C26:_L:=[⟨[r2D,rn,r1y,rk,r1,r6,re,r8,r4,r9,rs,rC,rJ,ru,rB,r0,rt],[3,w0Y,w5R,w8S,wV,w8U,w8T,w1q,w0Z,wv,wl,wn,wr,wio,ws,w0f,w21]⟩,⟨[r2D,r09,rk,re,r21,r1,r6,r2N,r0S,r4,r9,rs,rC,rJ,rB,r0,rt],[79,wcL,0x18c3a951639ecb8c0135c773cf7880,0x37cf3ab29d5f76762fd65181d2400,0x15ea8000db4e89b05aafcffb4f860,wcM,0x7d772c54e93745606f0b4b859f0a0,0x24f4a6fa1dc8074c63d8be46f639e0,0x6cd98afca8ea332cc0e9a4e57be00,wcN,wcO,wcP,wcQ,wcR,wcS,wcT,-0x923e386514138323bab4b009c5cf8]⟩,⟨[r2D,r0t,rn,rk,rc,r4,r1,r1H,rg,rj,rs,rC,rJ,r2,rB,r0,rt],[3,w02,wiq,wir,w1q,wv,wV,wd3,w78,wis,wl,wn,wr,wit,ws,w0f,wiu]⟩,⟨[r2D,r7K,rg,r6,r1,rc,rn,re,r4,r8,rs,rC,rJ,r7,rB,r0,rt],[1,w1e,w7c,wd4,w2,wia,w7d,wiv,w3,w0Y,w1,w4,w5,0x169a474b11702908bc6ef81af860,w6,wB,w0J]⟩,⟨[r2D,r1k,r8,r4,r1,r3,r6,r7,rc,re,rs,rC,rJ,rn,rB,r0,rt],[3,w31,wiw,wv,wV,0x6660bbc7d930fe48964215f66f60,w8I,0x13e5630017f3ade73f4d8123af8e0,wv,w32,wl,wn,wr,w5Q,ws,w0f,w21]⟩,⟨[r2D,r1y,r4,rc,rn,re,r1,r3,r6,r8,rs,rC,rJ,r7,rB,r0,rt],[3,w5R,wv,wv,w0Y,w32,wV,0x7d43ad10257531acdfc594f507e0,w8J,wiw,wl,wn,wr,0x16c1c129217c3453c87df103829e0,ws,w0f,w21]⟩,⟨[r2D,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[1,wd5,0x1ee5767dcebbabe6bad5087604a0,0x38f9539f12f46b2b2fa1c131c11c,0x67cab8a624a4c5a320f215d7b220,w2,w3,wd6,w3,0x66da473e130834868802519dd8d0,w1,w4,w5,wd7,w6,wB,w0J]⟩,⟨[r2D,r00,r1K,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[1,wd5,wd6,0x87919fc202b914028e3314dd84c,wix,w2,w3,w8V,w3,w8W,w1,w4,w5,wd7,w6,wB,w0J]⟩,⟨[r2D,r00,r1p,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[1,0xbd7a8463ec6727528d8526905a,wiy,0x673c24000b8882bb345eb4f03ee,0x26fad56e4c87d038914a20715618,w2,w3,w8V,w3,w8W,w1,w4,w5,0xa144d1af901e020eae5f68bf058,w6,wB,w0J]⟩,⟨[r2D,r1w,r8,r3,r6,r1,rc,r00,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[13,0x19ddfc9b2c26da9f7b104cbdd18,0x253a7eaef4aab226397cbad8ddf60,0x59f0e47467b805757b64c4ffb030,0x3809e9bd457b61761c2addcfa3960,0x626b6a83ef55481307a31debbd64,wiz,wd8,wiz,0x281e7b95cb4d67756dcc81696a440,0x4a1e59a20e3e286e0c02a454ccc1,0x4d1b32317229faf640330832495,0x1ffd0fa1e74d6f1d72f534a06712,0xdbf2feb40cddf13024b58ce7b4a0,0x116b64204a29a9fbb1cefd0aa3b9,0x2e7cfa1adaea8863b55319f525c40,-0x10da39e2fbefd80fe3b68106645a8]⟩,⟨[r2D,r1t,r3,r00,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[7,wiy,0x3745066ca24ae69832fbcd234158,0x32901e29c03c8fecc415e0f1e18,0x13946b0b68cb3672529505b01f200,0x34fec333597cb0a7c909101c79ac,wiA,0x1f434aa3d3e2d6e8271cff968f5c0,wiA,0x17c765f3de1bb7a4088da4c159000,0x27e8f52fe048dab168edbaf295a3,0x2984cc4202655fbfac6a3f7d89f,0x11397e92417876e878fa300799f6,0x6ef8f66f4409d67f9c9335bc29c0,0x96135ea008c969b385bc3547f8b,0x190837e7136a9835b067d2e676cc0,-0x9130b7a38e39bb9c9624579987f8]⟩,⟨[r2D,r1x,r6,r8,rk,r1,r3,r7,r4,r9,rs,rC,rJ,rn,rB,r0,rt],[1,w1e,w8Q,w57,w1O,w2,0x60f2da2eba50a149ce61015df060,w8P,w05,w3,w1,w4,w5,w0Y,w6,wB,w0J]⟩,⟨[r2D,rn,r1a,r6,rk,r1,r3,r8,r7,r4,rs,rC,rJ,r9,rB,r0,rt],[1,w0Y,w1e,w3s,w1O,w2,0x1c4a0655d584071cf1d6846226e0,w7c,wi9,w05,w1,w4,w5,w3,w6,wB,w0J]⟩,⟨[r2D,r3u,r6,r3,r00,r1,r7,re,rc,r4,rs,rC,rJ,r8,rB,r0,rt],[1,w31,w3s,0x1b7362e2dcd1c5c59ca50247e350,w31,w2,0x5eab42070446db1f2cdb9be9b160,wib,w3,w3,w1,w4,w5,0xf762184b22e1a966d318bd57aa0,w6,wB,w0J]⟩,⟨[r2D,r1k,r6,r3,re,r1,r9,rn,r7,r4,rs,rC,rJ,r8,rB,r0,rt],[3,w31,w8I,wic,w32,wV,wv,w5Q,wid,w0Z,wl,wn,wr,w1q,ws,w0f,w21]⟩,⟨[r2D,r1y,r3,rn,r6,r1,r9,re,r7,r4,rs,rC,rJ,r8,rB,r0,rt],[3,w5R,wie,w0Y,w8J,wV,wv,w32,wif,w0Z,wl,wn,wr,w1q,ws,w0f,w21]⟩,⟨[r2D,r00,r2N,rk,r6,r1,r2,r4,rj,rx,rs,rC,rJ,rc,rB,r0,rt],[1,w1e,w7d,0xa50e9e8ce21c7f33264fe209bc0,wd4,w2,0x2aa665aac552593a8c395e0de1a0,w3,0x6d94b0d6b115e9804bda11e56a0,w3,w1,w4,w5,w3,w6,wB,w0J]⟩,⟨[r2D,r02,ru,r9,r3,r1,r1v,r8,r4,r6,rs,rC,rJ,rK,rB,r0,rt],[1,0x2b0148fb9de5de6a50a1f9cc8a,0x1d8fb003adb4d60b2780d8c01db4,w3,0xec976ae185cb3b0c2f3650dc65a,w2,0xf9f12dd4ff1cb36629245fbb16,0x39cd10a6a70be02f4cc853cacb80,w05,0x50f33c09c79bda58960a8c1f89fc,w1,w4,w5,0x1733d298f34ef48336ce09cd39fc,w6,wB,w0J]⟩,⟨[r2D,rn,r1x,r7,r3,r1,re,r8,r6,r4,r9,rs,rC,rJ,rB,r0,rt],[1,w0Y,w1e,w8P,wcU,w2,w1O,w57,w8Q,w05,w3,w1,w4,w5,w6,wB,w0J]⟩,⟨[r2D,rK,r1K,r8,r7B,r6,r1,rc,r4,r7,rs,rC,rJ,r3,rB,r0,rt],[1,wd7,wd6,wix,wd5,w8V,w2,w3,w3,w8W,w1,w4,w5,0x10df5a3d450276b0eca2d417cb40,w6,wB,w0J]⟩,⟨[r2D,re,r1a,rn,r8,r6,r1,rc,r4,r7,rs,rC,rJ,r3,rB,r0,rt],[1,w1O,w1e,w0Y,w7a,w3s,w2,w3,w3,w79,w1,w4,w5,w0E,w6,wB,w0J]⟩,⟨[r2D,r02,r1w,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[25,wd8,0x3e7c4b753fc72cd98a4917eec58,0x124691f53a3d595c09306b61d3730,0x4d90cc8388ea999e7cbf207053ce0,0xbd44b9251b0676e984d7398a44d4,wiB,0x6ac5793f5e0a024e6850b65fa1b60,wiB,0x4b294978106bde90fc5e72f538240,0x8e8922866a28c3e7522c77193afd,0x9447fe1051b3316367c4999bc81,0x3d8431c132f75f8766eb3dd2014a,0x23a4c252570bec1ce5c83894d5ac0,0x217fc08cdd63d0bca4b57076ec15,0x59667e8269ea68bfbf29a81283b40,-0x206896b4820850bc185ef81ffc108]⟩,⟨[r2D,r02,r1t,r4,r7,r1,r3,r6,rc,r8,rs,rC,rJ,rK,rB,r0,rt],[1,0x3e3b38d0ec994ead401aed7878,0x1339efd54eb37042ef78f3abee,w3,w8W,w2,0xdcc9f2a3233878c76cb18f9e4b8,w8V,w3,0x30ebc755c883e5257b566ce733c0,w1,w4,w5,0x16738f3a9e3bf2209973504882b0,w6,wB,w0J]⟩,⟨[r2D,r09,ru,r9,r3,r1,r1v,r8,r4,r6,rs,rC,rJ,rK,rB,r0,rt],[3,wiC,0x53a4e97d8c9d9211010f8efa60f0,wv,0x231f1d5c3a29b8497187627e6168,wV,wd9,0xbad798c2967b760f1f8b99704da0,w0Z,0xf12ba74382a894599af9509ca090,wl,wn,wr,w32,ws,w0f,w21]⟩,⟨[r2D,r09,r1K,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[3,wiC,wd9,0xa159375250ff9de10d09965dd760,0x21d18e35855999313e6936b37bd8,wV,wv,0xd65fb6ac885c9d13555921bf44c0,wv,0xa30e28d160be0fd283cb452dd000,wl,wn,wr,w32,ws,w0f,w21]⟩,⟨[r2D,r1a,rn,r8,r3,r1,rc,r6,r4,r7,rs,rC,rJ,re,rB,r0,rt],[1,w1e,w0Y,w7a,w0E,w2,w3,w3s,w3,w79,w1,w4,w5,w1O,w6,wB,w0J]⟩,⟨[r2D,r09,r1w,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[19,wd8,wd9,0xbf2d01e405c6cd9b0735bd8e73b0,0x3fddfb3b400fd929152920da7a960,0x8fd811d4852ddf7e463d2bbb011c,wiD,0x5167b17e51c2b1e2423dca17a2a60,wiD,0x39a3e286eddca30335157a2f51340,0x6c53be143c33762aaf178db703df,0x70b19820e1ee962cd3fbd0e708b,0x2ec0a0b18d2267526cf03939342e,0x1d8c39584ce0cc0cff922f1a11c20,0x1975925693c6bd5c2b4236c0c7e7,0x43f1bc4ea26a7891ba3e6103d4bc0,-0x18a1684bbefc1465fe0abc9330358]⟩,⟨[r2D,r09,r1t,r3,r8,r1,rc,r6,r4,r7,rs,rC,rJ,rK,rB,r0,rt],[5,0x19480f14e01e47f6620af078f0c,0x585a48106bee0779055964ac97,0x3aaa46e44bba322e8ed30474f7ac,0x10cea06de86ff5c7715baa54711a0,wiE,wiF,0x1654a3074e34505cae3948d941d40,wiF,0x10fc24407a13cc5098652c8a1b000,wiG,wiH,wiI,0x7c695d3de561ac00d5c5d3cc14e0,wiJ,wiK,-0x67b51574d34dcf26b46319fff368]⟩,⟨[r2D,r14,ru,rx,r12,rk,r1,rb,rc,r5,r6,rg,rs,rC,rJ,rB,rt],[1,w58,wda,wdb,w8X,w8Y,w2,wB,wdc,w42,wdd,wde,w1,w4,w5,w6,wdf]⟩,⟨[r2D,r7,rd,rn,re,r1,ra,r1H,r5,r4,r9,rs,rC,rJ,r21,r0N,r0,rt],[1,wi0,w8H,wi1,wi2,w2,w8H,wi3,w02,w05,w3,w1,w4,w5,w1C,w6,wB,wi4]⟩,⟨[r2D,r6,r7,re,r1,ru,r8,r4,r9,r2x,rs,rC,rJ,rn,r0N,r0,rt],[1,0x6e192a6a20173230c8528be5a680,0x4fd1a27fd01aa9837437b59775a0,w1O,w2,0x14925bd9473d3e74cb04c611e1e0,w57,w05,w3,w1e,w1,w4,w5,w0Y,w6,wB,w0J]⟩,⟨[r2D,r21,r7,r1,rc,r6,rk,r4,rg,r00,rs,rC,rJ,rn,r0N,r0,rt],[53,wiL,0xd1767dbda69b6fc22a23f52833760,wdg,0xb058f4752153ad0942959afbdb1c0,0x8cf9a4da223e1c40c4083d594dbe0,0x2e6e0ec38adb364bcec87b08a9760,wdh,0xae738b9ba993ffb1be3f62e610ac0,wdi,wdj,wdk,wdl,0x70c4ea727f1308ae8b1a42f620840,wdm,wdn,-0x469a2d76dd566cfac23e461c287e8]⟩]
theorem Q1:WidePrice73.allOkay73 17 C26=true:=by decide +kernel
abbrev C27:_L:=[⟨[r2D,re,rk,r7,r1,r6,r0S,r4,r9,r2y,rs,rC,rJ,r8,r0N,r0,rt],[1,wil,w7b,wim,w2,wcJ,wcK,w05,w3,w1e,w1,w4,w5,w7b,w6,wB,w0J]⟩,⟨[r2D,rn,rk,r21,r1,rc,r4,r6,r7,rg,r02,rs,rC,rJ,r0N,r0,rt],[53,0x12ab8d2ddeabd2a3d6066aacab7940,0xea873dcdbdabbcac0af936c51ed20,0x4862a2007ca7eb36da7a7e2ad0c0,wdg,0x5d6249cf0cdc72bdb818eea0f24c0,wdh,0x2043aac2b7fa282466d7a21ff95e0,0xe36634cdbf5995296fa21bc2e720,0x886364f80a58b1aa9460a303f0c0,wdi,wdj,wdk,wdl,wdm,wdn,-0x4dc118dd752bbd0a19375dcbb8268]⟩,⟨[r2D,rk,rn,r7,r1,rc,r21,r6,r4,r09,rs,rC,rJ,rg,r0N,r0,rt],[53,0xb6518760cfb0276f43453d1052ee0,0x106f639dcf39299f0ad89345ce94c0,0x46b6a6f7583df8322c76c340b6ee0,wdg,0x61acd70c9b293c6085e19670aee40,0x260e38140a419e206c353facec00,0x52541a90decf588fc7a747ece6f60,wdh,wdi,wdj,wdk,wdl,0x111b50ca9d3f1e6044d759cfb83c0,wdm,wdn,-0x49768b9fe6def3674b6eb5fbfb8e8]⟩,⟨[r2D,rn,rk,rc,r4,r1,r1H,rg,rj,r0t,rs,rC,rJ,r2,r0N,r0,rt],[3,wiq,wir,w1q,wv,wV,wd3,w78,wis,w02,wl,wn,wr,wit,ws,w0f,wiu]⟩,⟨[r2D,rj,rk,r6,r1,r7,r4,rc,rg,r00,rs,rC,rJ,rn,r0N,r0,rt],[1,wiL,wiv,wd4,w2,0x2d7d38935db45c6d05f2771990e0,w3,w05,w05,w1e,w1,w4,w5,w7d,w6,wB,w0J]⟩,⟨[r2D,r0t,rk,r7,r1,r6,rc,r4,rx,r02,rs,rC,rJ,rn,r0N,r0,rt],[77,0x1cf440ccfea991492430ff445380,0x921be502f4b39c1b990d669cc6620,0xc6c999a67f7b90aa15fac53bfed60,0x246f26334d85b9735a363b1393a64,0xef725e9e9a8ac43abdaaa0a05bae0,wiM,wiM,0x13566cb8a1f9c44a9c9a075ebf2e0,wiN,0x1b702890ea321659f8237086c6e01,0x1c8b4c6d61a5b1d3c6890ba64ed5,0xbd787048d02d1bfd32c010539d92,0xc443c1ee176a237165c5e2d477180,0x672d510e060a78ab6bf164a17af9,0x1135a66edd5948a4e94760fe71ac40,-0x5ac52a006232b394cbe9ac7433628]⟩,⟨[r2D,r0t,rk,r7,r1,rc,r6,r4,rg,r09,rs,rC,rJ,rn,r0N,r0,rt],[59,0xf38e33b374d72735e7bb311f800,0x784b92064742d8a5bb9d08c1cd320,0xab6f2df6e31187a77316d81d08320,0x1beac6d4316d1d0f3e79587cb6f3c,0x72073732a2140415654d6746685c0,0xae0ae6afada2c63ac88947d16f2a0,0x633608769da7c0cb9a3125c89d5a0,0x1da25d7808d88693963882fb96040,wiN,0x150625bb819417c6998f84c45c8a7,0x15df19507cb0d4b98ad366046af3,0x912dbd19deae335e44cf0289363e,0xb53651d0f98b5ce510295fff1c340,0x4f0ec66b29333e89ff97b77f0e6f,0xd2fc20527f14b9c485b43abb0ddc0,-0x47ba2c03a75ac8354ab5a19d8c698]⟩,⟨[r2D,ru,rx,r12,rk,r1,rb,rc,r5,r6,rg,r14,rs,rC,rJ,r0N,rt],[1,wda,wdb,w8X,w8Y,w2,wB,wdc,w42,wdd,wde,w58,w1,w4,w5,w6,wdf]⟩,⟨[r2D,r8,r9,r6,r20,r1,r01,rx,r4,r7,r5,rs,rC,r0W,rB,r0,rt],[43,wiO,wiP,wiQ,w2u,w33,w2u,0x61e2fa0220e1150da8fe6d768be20,0x8b38a4ec4d3eb61aa214a2d0c6ad0,0x28891fbaba95cd2b3ded82e177720,wiR,w34,w35,w36,w37,w3t,wiS]⟩,⟨[r2D,ru,rx,r12,rk,r1,rb,rc,r5,r6,rg,r14,rs,rC,r0W,rB,rt],[1,wda,wdb,w8X,w8Y,w2,wB,wdc,w42,wdd,wde,w58,w1,w4,w5,w6,wdf]⟩,⟨[r2D,r8,rc,r6,r20,r1,r01,rx,rb,r7,r5,rs,rC,r0W,r0N,r0,rt],[43,wiO,wiP,wiQ,w2u,w33,w2u,0x1ef8c36398f9eb760f27a5199baf0,w2J,0xae5d8cf7ca64205a719b139b57d80,wiR,w34,w35,w36,w37,0x517656cffb12acc6c5ada2caba220,wiS]⟩,⟨[r2D,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rs,r8i,r57,r3E,r0,r4m],[1,0x3bd04f265858087b40eb3fada03c0,wdo,w3,0x14b0eb802f5a9e14e6a4dc64b83a0,w2,w3,0x3f27a465115f1f39ff6d21b4df440,w02,w05,w3,w1,w4,w5,w6,w0E,-0x3f1b8cc4e7f44519f00575f70bc8]⟩,⟨[r2D,r14,ru,rk,r12,r8,r1,r6,r7,rb,rc,rs,r8i,r57,r3E,r20,r4m],[1,w58,0x8579d307d901af2492d576698180,0x4587ca0ba61005cde858940bead0,0x90648b762a36b67a95bdef4c600,0x1146857644cd1d4e49bdf43d5f50,w2,0x12c7b68c83e85960c18e1421f960,0x1afd17f0fb02ac949784490ac30,wB,0x127c1d6ca68c74738770e482a270,w1,w4,w5,w6,w42,wiT]⟩,⟨[r2D,r0t,r8,rk,r12,ru,r1,r6,r7,r4,r9,rs,r8i,r57,r3E,r0,r4m],[3,w02,w1q,0xb1a2dc1dada0b4dd64acd4275460,w7d,0x604f8ba5a6ae2f08fa454ca5c0e0,wV,0x9e615f72c5b5ee8e06abaf494540,0x4346b98677302df1df69706c7c20,w0Z,wv,wl,wn,wr,ws,w0f,-0x32c7faa1f23fc8feade01ce71298]⟩,⟨[r2D,r14,ru,rk,r12,r8,r1,r6,re,rb,rs,r8i,r57,rc,r3E,r0t,r4m],[3,wiU,0x19a36c31c6d09587b18e66bb51988,0xd92b103172750551dbbcd4571258,w7d,0x255070d6396f422bf8d69978f870,wV,0x2e8dd9a0a9b4c114e44433ed5718,0x5ef6d7e14b321d6c1b02b0bd398,w0f,wl,wn,wr,0x37745845f3a55d5a9652ad87e750,ws,w42,-0x5475ed92b94ec852d7e9b82fa458]⟩,⟨[r2D,rb,r9c,rcy,r1,r8k,r14,r5,rr,rk,rs,r1V,r23,r0d,r3E,rj,r6X],[1,wB,w8X,0x14214160e991693cf9dcfb60fc00,w2,0xa30c8b3cd7b4d47534e9a6d57420,w58,w42,0x62d819a47acb427ff70cda89aea0,w8Y,w1,w4,w5,wdp,w6,0x2bbda1c4a754e1ca9c82a3376490,0xd831db41f93b410b778767df025]⟩,⟨[r3s,r2,r1c,rf,r3,rd,r1,ra,r5,r0b,rb,rS,r9W,r8j,r0d,r2K,r0,r0H],[1,0x5d70b8fab3dea947b9f940f5ed04,0x40560226f9523eb1dbc2279d892c,0x64446929c8821e2a516ffcf48890,0xf8d7d926aa620df89436eb0c410,wiV,w2,wiV,w02,0x1e6e48eaa87254168f3a221fcc9c,w3,w1,w4,w5,0x1760eb67082e147a94ac7489c124,w6,w0E,0x5267f7ea3548d5e38ca90b166bc3]⟩,⟨[r3s,rd,r6Y,rf,r7,r1,ra,r1c,r5,ri,rb,rS,r9W,r2j,r3,r2K,r0,r0H],[3,w04,wiW,w7e,w7f,wV,w04,w3r,w0h,w0Z,wv,wl,wn,wr,w7g,ws,w0R,w7h]⟩,⟨[r3s,rd,rt,r7,r1,ra,rf,r1c,r5,ri,rb,rS,r6t,r2j,r3,r2K,r0,r0H],[3,w04,w43,w7f,wV,w04,w7e,w3r,w0h,w0Z,wv,wl,wn,wr,w7g,ws,w0R,w7h]⟩,⟨[r3s,r5,rd,r1c,rf,r7,r1,ra,r0H,ri,rb,rh,rdg,r2j,r3,r2K,r0,raS],[3,w0h,w04,w3r,w7e,w7f,wV,w04,w7h,w0Z,wv,wl,wn,wr,w7g,ws,w0R,wiW]⟩,⟨[r3s,rd,r3,r2,r0Q,rq,ra,rf,r5,ry,ra0,r08,rbV,rbh,r1n,r8,r0,r7y],[3,w04,w7i,0xbe2d70c553e82ddf1895ed3e86e0,w38,w59,w04,w2I,w0h,wv,ws,wV,wr,wl,w0Z,w04,w0f,wn]⟩,⟨[r3s,rq,r5F,r3,rN,r2,r0Q,rg,rf,r5,rb,ra0,r08,rbV,rbh,r0Z,r7y],[3,w59,wdq,0x13134bf0c7de6a2f58bb3dd979480,w0R,0xd6c7eb0fc99e7795d148a8351a40,w38,w8C,0x2a40f5281b921a28046665585160,w0h,w0f,ws,wV,wr,wl,0xc06ef62a532524efc71a2e7a88b0,wn]⟩,⟨[r3s,rdN,rU,r3,r2,r08,r0Q,ra,r69,r5,ry,rS,r57,r3E,rd,r1g,r0,rf],[3,w3r,w3Z,wiX,wdr,wV,w38,w04,w43,w0h,wv,wl,wn,wr,w04,ws,w0f,w2I]⟩,⟨[r3s,r2,rjH,ry,r08,ri,r0Q,ra,r69,rd,r5,r7,rS,r57,r3E,rDj,r1g,r0],[3,w56,w8Z,wv,wV,w3Z,w38,w04,w43,w04,w0h,wiY,wl,wn,wr,w1P,ws,w0f]⟩,⟨[r3s,r2,rir,r3,ry,rd,r08,r0Q,ra,r69,ri,r7,rS,r57,r3E,r5,r1g,r0],[3,w56,w3r,w8Z,wv,w04,wV,w38,w04,w43,w3Z,wiY,wl,wn,wr,w0h,ws,w0f]⟩,⟨[r3s,rN,r3,rg,r2,r0Q,rb,ra,r69,r5,rdN,rS,r57,r3E,rd,r1g,r08,rf],[3,w0R,wiX,w8C,wdr,w38,w0f,w04,w43,w0h,w3r,wl,wn,wr,w04,ws,wV,w2I]⟩,⟨[r3s,r5,r7,rd,rU,rxj,ron,r0Q,ra,rf,r08,ry,rh,rJ,rB,r2K,r0,r86],[1,w02,w90,w44,w5S,w91,wiZ,w3u,w44,w1C,w2,w3,w1,w4,w5,w6,wB,wj0]⟩,⟨[r3s,rx6,rf,r0d,r5,r2,r0Q,ra,r3,rd,r08,ry,rh,rJ,rB,r2K,r0,r86],[3,w3r,w2I,w3Z,w0h,wdr,w38,w04,w7i,w04,wV,wv,wl,wn,wr,ws,w0f,w43]⟩,⟨[r3s,rN,rb,rd,rg,rxj,ron,r0Q,ra,rf,r08,r5,rh,rJ,rB,r2K,r7,r86],[1,w0E,wB,w44,w92,w91,wiZ,w3u,w44,w1C,w2,w02,w1,w4,w5,w6,w90,wj0]⟩,⟨[r3s,r2,r5,rd,r08,r0Q,ra,rr,ros,rcz,rU,ry,rS,r0W,r0N,r6f,r0,r5k],[3,w56,w0h,w04,wV,w38,w04,w2I,w1P,w8Z,w3Z,wv,wl,wn,wr,ws,w0f,w43]⟩,⟨[r3s,r08,rU,r5,rf,r0Q,rd,r8O,ra,rdb,ry,rS,r0W,r0N,r7,r6f,r0,r5k],[1,w2,w5S,w02,wj1,w3u,w5T,wj2,w5T,wj3,w3,w1,w4,w5,wj4,w6,wB,wj5]⟩,⟨[r3s,rf,r3,rdc,r5,r2,r0Q,r8O,r08,ry,rS,r0W,r0N,rU,r6f,r0,r5k],[1,wds,w93,w04,w02,wdt,w3u,w05,w2,w3,w1,w4,w5,w5S,w6,wB,wj6]⟩]
theorem Q5:WidePrice73.allOkay73 17 C27=true:=by decide +kernel
abbrev C28:_L:=[⟨[r3s,r08,rdb,r0d,r8O,r0Q,rd,r8p,r7,r5,ra,ry,rS,r0W,r0N,r6f,r0,r5k],[3,wV,w56,w3Z,0x118f2a1577917d9fb66cc049755c0,w38,w40,0x27468558c12909718f6e647873ba0,0x32f5300cdafe1d1859c6401d4f40,w0h,w40,wv,wl,wn,wr,ws,w0f,-0xb4444a25de35cd1da090e525610]⟩,⟨[r3s,rN,r5,rd,rb,r0Q,ra,rr,ros,rcz,rg,r2,rS,r0W,r0N,r6f,r08,r5k],[3,w0R,w0h,w04,w0f,w38,w04,w2I,w1P,w8Z,w8C,w56,wl,wn,wr,ws,wV,w43]⟩,⟨[r3s,rb,rg,r5,rN,r0Q,rd,r8O,ra,rdb,rf,rS,r0W,r0N,r7,r6f,r08,r5k],[1,wB,w92,w02,w0E,w3u,w5T,wj2,w5T,wj3,wj1,w1,w4,w5,wj4,w6,w2,wj5]⟩,⟨[r3s,rN,r3,r5,r2,r0Q,r8O,rg,rb,rf,rS,r0W,r0N,rdc,r6f,r08,r5k],[1,w0E,w93,w02,wdt,w3u,w05,w92,wB,wds,w1,w4,w5,w04,w6,w2,wj6]⟩]
theorem Q08:WidePrice73.allOkay73 17 C28=true:=by decide +kernel
abbrev C29:_L:=[⟨[r3s,r2i,r1O,r2,rd,rX,r1,ra,r3,r7,r5,rp,rb,rS,r9W,r8j,r2K,r0,r0H],[3,0xebc75b54b211fcb92d7ed2a7da9,0x86102f9fbf723ce747e6c22ea4e0,w5a,w22,w2K,wV,w22,w1P,w5b,w0h,w05,wv,wl,wn,wr,ws,w0R,w94]⟩,⟨[r3s,rd,r2i,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rS,r9W,r2j,r2K,r0,r0H],[1,w45,wj7,w95,w1C,w96,w2,w45,w5c,w5c,w02,w3,w2K,w1,w4,w5,w6,w0E,wdu]⟩,⟨[r3s,rd,rt,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rS,r6t,r2j,r2K,r0,r0H],[1,w45,wj8,w95,w1C,w96,w2,w45,w5c,w5c,w02,w3,w2K,w1,w4,w5,w6,w0E,wdu]⟩,⟨[r3s,r5,rd,r1O,r7,r3,r2,r1,ra,rp,r0H,rg,rb,rh,rdg,r2j,r2K,r0,r4m],[1,w02,w45,w5c,w95,w1C,w96,w2,w45,w5c,wdu,w2K,w3,w1,w4,w5,w6,w0E,wj7]⟩,⟨[r3s,r1q,r0q,rf,r7m,r33,ri,r08,r2,rp,rb,rS,rdg,r2j,r0d,r2K,r0,r9G],[1,wdv,w02,wdw,wdx,w3u,wdy,w2,wdz,w02,w3,w1,w4,w5,wdA,w6,w0E,0xefcd57df5460ba9c2a43ef94283]⟩,⟨[r3s,r1q,r0q,rf,ri,r7m,r33,rb,r08,rp,r2,rS,rQ,r2j,r0d,r2K,r0,rgu],[1,wdv,w02,wdw,wdy,wdx,w3u,w3,w2,w02,wdz,w1,w4,w5,wdA,w6,w0E,wj9]⟩,⟨[r3s,r1q,r0q,rf,ri,r7m,r33,rp,r08,r2,rb,rS,r6t,r2j,r0d,r2K,r0,r52],[1,wdv,w02,wdw,wdy,wdx,w3u,w02,w2,wdz,w3,w1,w4,w5,wdA,w6,w0E,wj9]⟩,⟨[r3s,rd,rq,r7,rT,r1,ra,rf,r5,ri,rb,rhJ,rgv,r3E,r3,r2K,r61,r0,r0H],[3,w04,w59,w7f,wdB,wV,w04,w7e,w0h,w0Z,wv,0x5e9d7576b339e137bfb5d7cb1881,wn,wr,w7g,ws,wl,w0R,w7h]⟩,⟨[r3s,rd,rq,r7,rT,r1,ra,rf,r5,ri,rb,reo,rhK,r0H,r0N,r3,r1g,r0,rao],[3,w04,w59,w7f,wdB,wV,w04,w7e,w0h,w0Z,wv,wn,wdB,w7h,wr,w7g,ws,w0R,wl]⟩,⟨[r3s,rq,rf,rd,rdh,r1,rlY,r61,r5,r0d,rb,r0H,rT,r0N,ra,r7,r1g,r0,r7y],[1,-0x14909d159537395aa627ed9fd418,w1C,wja,0x2be50044c334762be2571c7735c7,w2,0x4a2316af2cc70297ce9efb3511a8,w1,w02,w05,w3,0x981e37a618c4650275e473f9aa9b,0x3198910275880320a82fee07944c,w5,wja,0x9af9fd0a319d3f1d5bba407741c0,w6,w0E,w4]⟩,⟨[r3s,ror,rq,r2,rdh,r1,rf,r5,ri,rb,r0H,rT,r0N,r61,r3,r1g,r0,r7y],[1,w04,0x18d1509da5386455865157c5c6c0,0x9a463c3df13f45d2e429540c0740,0x1534096b25fca753cc1a79c4685b,w2,0x58906c2d3aa90e1c0cf7aa1ae880,w02,w05,w3,0x3d5a5c3fa3e529a21cf1e92e74eb,w3,w5,w1,w93,w6,w0E,w4]⟩,⟨[r3s,r5W,rm,rb,r7,rX,rd,r1,ra,rp,r0H,rf,r5,rh,rlH,r2j,r1g,r0,r4m],[3,0x1419a661271650e08bc3ccdae5d90,-0xc6624409d6200c82a0bfb81e5130,wv,0x39381b383f1b83eee7894c84bf560,w5T,w97,wV,w97,w05,0x101f862e8742d2284c0eda3ceaea1,w1P,w0h,wl,wn,wr,ws,w0R,wjb]⟩,⟨[r3s,r0H,r5,ry,rp,rep,r1,ra,r69,req,rd,rm,r7,rS,r57,r3E,r1g,r0,r1E],[9,0x1a80bac1f85aea82ebc58eb45d1e3,0x14990c5aab0a2e40a88ff24b8940,wjc,w3Z,0x455b172475695c5e62bb99b8fb320,wjd,0x1a7779a6b826f6d23765dd759b2e0,0x4f5e473595ac4c89ea4941cc2920,0x473bdf0843f9b89c9f7ee691e35b0,0xe4bdf29e9c0cc840e71e96bcaac0,-0x1a4380dd096f3c5d81f072847d690,0x159e9af881b25b218da901d3de580,wje,w46,wjf,wjg,wjh,0x615cd3e673315271479fa04e8410]⟩,⟨[r3s,r0H,r5,rg,rp,rN,r1,ra,r69,rb,re,rm,rep,rS,r57,r3E,r1g,req,r1E],[5,0x7846cfc7b2ff2211ae015c83ef37,w0Y,0x4b9f168465872656b91f0c8dd0c0,0xdd9db374860bd1250c32d702740,0x978ec53b7fc37cfabd2b3ac68fe0,wiE,0x143e7574bd507ed6de2c3565ae1a0,0x227c1b92e09eacaf7c1679134240,wiK,0x323598aba5feb973de0d69b064c0,-0xafcd86dd32e4b3c94224d89d9810,0x33471d0d6e229cbe2577bb0a9f560,wiG,wiH,wiI,wiJ,0x2e50d2d52ea4d31e836e2c567eff0,0xa1f3aba5ea83f6b6f161ab2d70d0]⟩,⟨[r3s,rlX,rm,ra,r7,rX,r1,rd,r5,r0H,rf,rp,ry,rh,rJ,rB,r2K,r0,r86],[3,0x28334cc24e2ca1c1178799b5cbb20,-0x207fcaa1c47851a8b5cfc85ccaec0,w97,0x3c950e7d5a258a77f9c7b5ef58320,0x19c5e4178e6444969152f58799340,wV,w97,w0h,0x3852d2f0d56f73e9639673f2b69c1,w1P,w5S,wv,wl,wn,wr,ws,w0f,wjb]⟩,⟨[r3s,rf,r3,rxk,ry,r2,rp,r1,r0H,r5,rm,rU,rh,rJ,rB,r2K,r0,r86],[1,wji,wjj,wdo,w3,wjk,w3,w2,wjl,w02,wjm,w3,w1,w4,w5,w6,wB,wjn]⟩,⟨[r3s,rd,r86,r0d,r3w,r1,rf,r7,r0H,ra,rm,ry,rh,rJ,rB,r5,r2K,r0,rx7],[1,w44,wjo,w5S,w91,w2,w1C,w90,wjp,w44,wjq,w3,w1,w4,w5,w02,w6,wB,wjr]⟩,⟨[r3s,rb,rm,ra,r7,rX,rN,r1,rd,r5,r0H,rf,rg,rh,rJ,rB,r2K,rlX,r86],[1,wB,wjq,w44,w90,w91,w0E,w2,w44,w02,wjp,w1C,w92,w1,w4,w5,w6,wjr,wjo]⟩,⟨[r3s,rf,r3,rxk,rg,rb,rp,r1,r0H,rN,rm,r5,rh,rJ,rB,r2K,r2,r86],[1,wji,wjj,wdo,0x57871c40a504ccacdd9e2fa433a0,wB,w3,w2,wjl,w0E,wjm,w02,w1,w4,w5,w6,wjk,wjn]⟩,⟨[r3s,r1C,rm,ry,rb,r08,r0Q,rDk,rdc,ri,rDl,r2,rS,r0W,r0N,rr,r6f,r5k],[1,w02,w0Y,wjs,wB,w2,wjt,wju,wjv,wjw,0x7f435f60594a58bbff752b2498e0,w40,w1,w4,w5,wjx,w6,wjy]⟩,⟨[r3s,r1C,rm,rb,ry,rx5,rf,r0Q,r2,ri,rdc,rS,r0W,r0N,r08,r6f,r3,r5k],[1,w02,w0Y,wB,wjs,w7c,wjx,wjt,0xd133b2850eafc129fafe84d57540,wjw,wjv,w1,w4,w5,w2,w6,0x4480f447162d6d06d9f1fe94c560,wjy]⟩,⟨[r3s,r1C,r2,r0q,rX,rE,r0Q,rf,rb,r3,r08,rp,rh,rQ,r1i,r1g,rm,r6n],[1,w58,wjz,w42,wjA,wjB,wjC,wjD,wB,wjE,w2,wjF,w1,w4,w5,w6,wjG,wiT]⟩,⟨[r3s,r13,rp,rE,r1Q,rDm,rm,r1,re,rj,r4,rg,rh,rQ,r1i,r1g,r0,r6n],[2,w02,0x11aa570a5e2ec5051d4568d27c59f,0x3056c3601a2fac955e8b2011ffcb,0xa527af99bf1cc8d8016ca9f286bf,0x1524aab9f3e036d71f27a410719ff,0x32697a5c7703b1aa923afbff5901,0xf2437c58748327914de049a6be8,0x219d057f3a69d088d65f46126e1,0xdf77ca607ca00ba0dff4f39d07b3,w05,0x2e451e94e47841fd335367a24355d,0xb67217b64a719e98bb1a320bd0a,0xbdccca5254189123142ed91952,w98,0x2ae0f676ddf06757dd1133cb6ba,wi8,-0x297ba22ebaebec75e1c13d999490]⟩,⟨[r3s,r13,rm,rr,rDn,rfp,r0Q,r08,rf,r4,r9,rh,rQ,r1i,r1Q,r1g,r0,r6n],[31,w5T,0x11df86566e90b07ee4429b29a52480,0x7fe8f6312d691e211d73a2d5d24e0,0xda3366a9c4f8a8927c34393aae20,0x77261d4be8f27f22afa157c7e67a0,0x286e98cc7b5e9b37f8f2524c60ec7f,0xeab16075b0df0e54c3714759888c,0x93f050c4ba7537ce713afaa6d2ce0,0x6841755e4636ca99358ec3e882a40,0x3420baaf231b654c9ac761f441520,0xb0be86f8981e11a3f541607b721b,0xb7de63ffc177cc99fb8d6250877,0x4c47c2d0d8cc57bc60e6426ace66,0xc39c7b93d19b41775621fdb158220,0x2989eec32700e41d1e28aa2d1043,0x6edb40b6316a58edc414ef2132ac0,-0x6c5fd53252a241bff983858f1e558]⟩,⟨[r3s,r3,rm,r2,rfp,r0Q,r08,rDo,rf,r4,r9,rh,rQ,r1i,r1Q,r1g,r0,r6n],[1,w93,wdq,wdt,0x54d08d86f1e453cd7f4d01276d30,0x64b4a2eb7c3f64bc573916d32f81,w2,w02,wds,w05,w3,w1,w4,w5,wdq,w6,wB,-0x94c58733753dc88cc1edf4d7e08]⟩,⟨[r3s,r29,rm,r08,rX,r0Q,r2,r40,rE,r4,r9,rh,rQ,r1i,rr,r1g,r0,r6n],[9,0xa4c862d558517205447f925c4a0,0x49807b85ea1f7f5d22e11e1b3cb60,wjd,0x2429efe4ec6c08068bee2f07a160,0x3b2bd07e4d9456534f987ae5e6869,0x1c4709da7e30eb72ad596d47a1800,0x16445b44ae96213ffd78e26c555e0,0x1b664f7584c87a1b4019a99670900,0x1e448d6df35a3ad1a431b4bf5fbc0,wjc,wje,w46,wjf,0x7339cd44bdd5d0e9d24fde4a0daa0,wjg,wjh,-0xbaac59d24925a81277e595331c88]⟩,⟨[r3s,r0K,r7,r0L,rm,rf,r0Q,rE,r08,r3,r4,r9,rh,rQ,r1i,r1g,r0,r6n],[3,w0h,w5U,w1q,w5V,w5W,w5X,w5Y,wV,w5Z,w0Z,wv,wl,wn,wr,ws,w0f,wjH]⟩,⟨[r3s,r0K,r7,r08,r3,rm,r0Q,rf,r0L,rE,r4,r9,rh,rQ,r1i,r1g,r0,r6n],[3,w0h,w5U,wV,w5Z,w5V,w5X,w5W,w1q,w5Y,w0Z,wv,wl,wn,wr,ws,w0f,wjH]⟩,⟨[r3s,r1C,r2,r3,r0q,rf,r0Q,rE,r08,rX,rb,rp,rS,r5T,r2j,r2K,rm,r52],[1,w58,wjz,wjE,w42,wjD,wjC,wjB,w2,wjA,wB,wjF,w1,w4,w5,w6,wjG,0x1b58e9e1fc9ab3581ed69d370a08]⟩,⟨[r3s,r13,r2,rm,r3,r1Q,r0Q,r08,r7,r4,r9,rS,r5T,r2j,rH,r2K,r0,r52],[3,w8R,0x38301442cab60f2a7b80deefb6a0,0x63bf433a02f83b78b8f43a4c9320,0x11a0adae708e6cebb456b47213780,0x416ad94d9091ee624aaefbceae60,wdC,wV,0xcd9fa82a34bdd39bd4c648f0d5c0,w0Z,wv,wl,wn,wr,wju,ws,w0f,wdD]⟩,⟨[r3s,r29,r2,r08,r5u,rH,r0Q,rf,rE,r4,r9,rS,r5T,r2j,rm,r2K,r0,r52],[3,w8R,0x10d921b50eed043b8e461a91524a0,wV,0xdc809a7d012b5dea99ad55c8220,0x25e3feeb185abb385c399f619860,wdC,0x15837b9a9453e1152fe3ec1c2cac0,0x6a8399d6d5391cd1d403ce1173a0,w0Z,wv,wl,wn,wr,0x11d3663980d45095f0dc62bb67620,ws,w0f,wdD]⟩,⟨[r3s,r0K,r7,r08,rm,rf,r0L,r0Q,r3,rE,r4,r9,rS,r5T,r2j,r2K,r0,r52],[3,w0h,w5U,wV,w5V,w5W,w1q,w5X,w5Z,w5Y,w0Z,wv,wl,wn,wr,ws,w0f,w99]⟩]
theorem Qa:WidePrice73.allOkay73 18 C29=true:=by decide +kernel
abbrev C30:_L:=[⟨[r3s,r0K,r08,r3,r0L,rm,r0Q,r7,rE,r4,r9,rS,r5T,r2j,rf,r2K,r0,r52],[3,w0h,wV,w5Z,w1q,w5V,w5X,w5U,w5Y,w0Z,wv,wl,wn,wr,w5W,ws,w0f,w99]⟩,⟨[r3s,r8u,r0q,rm,rE,r2,rf,r0Q,r3,r08,rH,rp,rb,rS,r6t,r2j,r2K,r0],[3,wjI,w0h,wjJ,wjK,wjL,wjM,wjN,wjO,wV,wjP,w05,wv,wl,wn,wr,ws,w0R]⟩,⟨[r3s,r7,rm,r3,r0f,rX,rgx,ra,r2,rd,r5,rp,rb,rS,rJ,rB,r1g,r0,r4Y],[3,w5b,wjQ,w1P,w60,w2K,wjR,w22,w5a,w22,w0h,w05,wv,wl,wn,wr,ws,w0R,-0x980a8dbc91bdcf03ae88bed6f7dd]⟩,⟨[r3s,rd,r2,rp,r0f,rm,r3,ra,r5,r4Y,r7,rb,rg,rh,rJ,rB,r1g,r0,rgy],[1,w45,w96,w5c,-0x7921be2c3a4193c8a6f024d35f4,-0x2cb00fdfea7b69a26d4ceb64e1a0,w1C,w45,w02,-0x32ae2f3edb3f45013a2d94f2529f,w95,w3,w2K,w1,w4,w5,w6,w0E,wj8]⟩,⟨[r3s,r13,rp,r3,r0f,rm,r2,r4Y,rf,rE,r4,r9,rS,rJ,rB,r1g,r0,r87],[3,w8R,0x2e62648e168a4fc34794a3806fe0,0x4e8675219542e6fed757c3721140,w60,wd3,0x103b47a083e59f6e6e994629edce0,wdC,0x17cbc7ceeab5214444b061eccf2e0,0x6fcd3ddba71c3e2592439f4f1e40,0x5bda061ff011c20e8054cebc0170,0xb2337a567212534ca7aecbdacd0,wl,wn,wr,ws,w0f,wdD]⟩,⟨[r3s,r29,r0f,r4Y,rE,rH,rm,r40,r5,r4,r9,rS,rJ,rB,r2,r1g,r0,r87],[805,0x960ec25c92ccaea698ce33d6d7e0,-0x17ce71b01133035b5f4f123ccaa844,0xaa21e41b8d315478d29361d22fca05,0x1e16c1029bb58fe19787896a41bea0,0x91c2412669786d865e03dfa99901c0,0x5467af703564b0d2449e8e3860cd20,0x7b9d29bb508bb645d97480efd35240,0x6063f5a82d5d8cbbbec3d07614480,0xa9348f84e06868d065e417c32abcc0,0x549a47c27034346832f20be1955e60,0x11eda62481c0ba3db222cafaf93839,0x12a6a7c1a7138a031a73ba8564f6d,0x7bcd3dbb3691d6a6e5863936a2982,0x181dcf88d19e77c0599b02cb5fb25a0,0x436ab381e3f27a7ba5138bef54b71,0xb3eb11ccdb8e2601e3ea3bd875da40,0x2319a5b9eab6b34cabd5223511bde8]⟩,⟨[r3s,r0K,r7,r4Y,r3,rf,rE,r0f,rm,r4,r9,rS,rJ,rB,r0L,r1g,r0,r87],[3,w0h,w5U,w5X,w5Z,w5W,w5Y,w60,w5V,w0Z,wv,wl,wn,wr,w1q,ws,w0f,w99]⟩,⟨[r3s,r0K,r0f,rm,r4Y,rE,r7,rf,r0L,r3,r4,r9,rS,rJ,rB,r1g,r0,r87],[3,w0h,w60,w5V,w5X,w5Y,w5U,w5W,w1q,w5Z,w0Z,wv,wl,wn,wr,ws,w0f,w99]⟩,⟨[r3s,r1C,r0f,r3,r4Y,r2,rE,rH,rf,rb,r5,rm,rp,rS,rJ,rB,r1g,r87],[3,wiU,w60,0x11d137dab945539b891d6e2369880,0x191ec653ac96d813b575e1c6f4223,0x63f9620a37179194ab630df3dbf0,0x9aa10e80a5f114a02a6740034fb0,wdp,0xf245bb3e405fd7844831d5330a60,w0f,0x1d063f1929f02b7dc8c6867e4b0,0x1c42d66dd3a0594788fdb2b7b1780,wdp,wl,wn,wr,ws,0x4e69f5c2d0921498a36b06d554b8]⟩,⟨[r3s,r7,r1Y,r3,rjI,rX,rm,ra,r2,rd,r5,rp,rb,rS,rJ,rB,r1g,r0,r5C],[3,w5b,w2,w1P,wjR,w2K,wjQ,w22,w5a,w22,w0h,w05,wv,wl,wn,wr,ws,w0R,-0x907871d9ce19b5c72419bc89c1e9]⟩,⟨[r3s,r5,r1Y,r2,rp,r3,rm,rH,ra,r7,r5C,ry,rd,rh,rJ,rB,r1g,r0,r9H],[3,w0h,w2,0x40e88d444ccb8c4b85151589ad60,w5S,w1P,-0x6b9e68a36140d12247cd2d531b80,0x210e38bb75bdc6b6401ffa126bb8,wjS,0xa02e1e490fd4451145cc963f4d80,-0x5b94e3e111b6de3d23e692d2af29,wv,wjS,wl,wn,wr,ws,w0f,0xf89ad2ced3382094da6aa7582a4]⟩,⟨[r3s,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,rJ,rB,r1g,r7,r5C],[3,w0R,w2,0x6a57b066c554e70efed186c309c0,0x422f4580e8b7765ece10bc19bf20,w1P,-0x422f4580e8b7765ece10bc19bf20,0x54d924a68c69782a984b879a1f30,w9a,w0f,w9a,0xdafeb9d50e62f295e17f1d3eda60,w0h,wl,wn,wr,ws,0xc99d416b885d9fd4bf890778a9e0,-0x8b69d9c20a428b6306db05ff669]⟩,⟨[r3s,rjJ,r5C,r2,rE,rm,rf,r0q,r3,r08,rH,rp,rb,rS,rJ,rB,r1g,r0],[3,wjI,wjN,wjL,wjK,wjJ,wjM,w0h,wjO,wV,wjP,w05,wv,wl,wn,wr,ws,w0R]⟩,⟨[r3s,r2,rm,r3,rX,rbi,rE,ra,rf,rd,r5,rp,rb,rS,rJ,rB,r1g,r0,r08],[3,0xd6128071607f799cfe7aff55fe68,0x12a9df25a3b201cbca3acb806010,0xefbae429fe4e2a8f9070ca5cf138,0x36cca3827e4bc9e2f64fe93d40f8,0x1048b97ee44841f2badcb2ad2c5d,0x2a6c92534634bc154c25c3cd0f98,w9a,0x9627625de15f4ea34bcf3c600440,w9a,w0h,w05,wv,wl,wn,wr,ws,w0R,0x66d9a2966a409c2e470543a757f]⟩]
theorem QC:WidePrice73.allOkay73 18 C30=true:=by decide +kernel
abbrev C31:_L:=[⟨[r3s,rq,r3,rd,rX,r10,r1,ra,r2,r7,r5,rp,rb,rlL,rgv,r3E,r2K,r7z,r0,r0H],[3,w9b,w1P,w22,w2K,w9c,wV,w22,w5a,w5b,w0h,w05,wv,wjT,wn,wr,ws,wl,w0R,w94]⟩,⟨[r3s,rq,r3,rd,rX,r10,r1,ra,r2,r7,r5,rp,rb,reo,rlN,r0H,r0N,r1g,r0,rao],[3,w9b,w1P,w22,w2K,w9c,wV,w22,w5a,w5b,w0h,w05,wv,wn,w9c,w94,wr,ws,w0R,wl]⟩,⟨[r3s,rq,r3,rd,rX,roe,r1,ra,r2,r7,r5,rp,rb,r0H,r10,r0N,r1g,r7z,r0,r7y],[3,w9b,w1P,w22,w2K,wjT,wV,w22,w5a,w5b,w0h,w05,wv,w94,w9c,wr,ws,wl,w0R,wn]⟩,⟨[r3s,rq,r3,rd,rf,r10,r1,ra,r2,rg,r5,rp,rb,ra0,r08,rbV,r8,r7z,r0,r7y],[1,wjU,wjV,w9d,wjW,w1,0x6ea956c98e4d9628e5a4aab8387,w9d,0x292ed00782e92071337850e423c8,wjX,w02,wjY,w3,w6,0xa786762abf3fd9fc14b7a1b26d,w5,0x247855848ca0af0439dabde5ac94,w1,w0E,w4]⟩]
theorem Q06:WidePrice73.allOkay73 19 C31=true:=by decide +kernel
abbrev C32:_L:=[⟨[r3s,rd,r3,r2,rT,rf,rq,ra,r0f,r5,rb,rbj,r1n,r9Y,r61,r5Y,r8,rcB,r1I,r0,r4M],[3,w04,w7i,wdE,wl,w2I,w59,w04,w60,w0h,wv,wr,wv,wn,wl,w46,wdF,ws,w7j,w0R,0x18bba1d9d0018bb6c43c6ae5188d]⟩,⟨[r3s,rd,r1Y,r2,rT,r3,rq,ra,rf,r5,rb,rbj,r1n,r9Y,r61,r5Y,r8,rcB,r1I,r0,r5C],[3,w04,w2,wdE,wl,w7i,w59,w04,w2I,w0h,wv,wr,wv,wn,wl,w46,wdF,ws,w7j,w0R,-0x112985f70c5d727a39cd6897e299]⟩,⟨[r3s,rd,r3,r2,rbi,rT,rq,ra,rf,r5,rb,rbj,r1n,r9Y,r61,r5Y,r8,rcB,r1I,r0,rer],[3,w04,w7i,wdE,wV,wl,w59,w04,w2I,w0h,wv,wr,wv,wn,wl,w46,wdF,ws,w7j,w0R,0x2054e318515400124ef63fd76b1]⟩]
theorem Q0j:WidePrice73.allOkay73 20 C32=true:=by decide +kernel
abbrev C33:_L:=[⟨[r3s,rq,r3,rd,rX,r10,r7,ra,r2,r08,r5,rp,rb,rhL,rgI,rh,r7z,rb7,rog,r6b,r0,r4M],[3,w9b,w1P,w22,w2K,wjZ,w5b,w22,w5a,wV,w0h,w05,wv,wr,wn,0x1b050ef3f6d7e6697669b8f3164,wjZ,w46,ws,w7j,w0R,0x980a8dbc91bdcf03ae88bed6f7dd]⟩,⟨[r3s,r08,rq,r2,rT,r2g,r1D,rd,ra,r3,r7,rb,rjK,r8,rcC,r5,rrE,r0g,rbX,r5r,r0,r4M],[3,wV,wk0,wk1,w46,wk2,wl,w9e,w9e,w1P,wk3,wv,wn,wk4,wl,w0h,wr,w05,ws,w7j,w0R,wk5]⟩,⟨[r3s,r08,rq,r2,rT,r2g,r1D,rd,ra,r3,rg,rb,rbk,rcC,r8,rgI,r5,r0g,rbX,r5r,r0,r4M],[1,w2,wk6,wk7,w98,wk8,w1,w9f,w9f,w1C,wk9,w3,w5,w1,wka,w4,w02,wkb,w6,wn,w0E,wkc]⟩,⟨[r3s,r08,rq,r2,rT,rf,r1D,rd,ra,r3,rg,rb,rbk,r8,rgI,r5,r7e,r0g,rbX,rcC,r0,r4M],[1,w2,wjU,0x1d1db39e1d5edbefce3f169da46a,w98,wjW,w1,w9d,w9d,wjV,wjX,w3,w5,0x1867391b27166a82d4a1839f2d36,w4,w02,wn,wjY,w6,w1,w0E,0x1f0cce3f63f9626558ccbf388243]⟩,⟨[r3s,r08,rq,r2,rT,r2g,r1D,rd,ra,r3,r7,r61,rb,rcC,rgI,rhL,r5r,r0g,rcB,r5,r0,r4M],[21,0x9efc499a0c7611f75b1b30556d04,0x2bb3712c9d33d316444126361e140,0xffbce47d8acaf078e7aba84970e0,wkd,0x21d8313eb6e9ae18be331e5ed5130,0xce30ada4af66698526a43d6d6ec5,wke,wke,0x98037ed70324d2bcef0b7d48f4920,0x15b5a75027cdf3c51757a2023a4c0,wkd,0x234ffa559be9449f3f8f52df45060,0x66d7b6372693a01250c71d3fd301,0x7c8e64c607301f3f053ebe789dd,0x33ac7bb6c46964b96aee9016cde2,0x175ab2e5215905dbd0fbc3b69d97,0x178aa6e3bd462dbf7fb4e1ea2e040,0x1c23a1be01a5c3d1a91349fd7ea1,0x300fc77e39c26bec33fa8ab04040,0x27c8ad5f9e568401d1a825d41f5e0,0x4434eef1bf3088f833c26f0d3dd4b]⟩,⟨[r3s,r08,rq,r2,rX,r10,rd,ra,r3,r7,rb,r9Y,r8,r7z,r5,rbj,rp,rrF,r5Y,r0,r4M],[3,wV,wk0,wk1,wk2,0x1fde4348bccf9f134b857949e8ab,w9e,w9e,w1P,wk3,wv,wn,wk4,wl,w0h,wr,w05,ws,w46,w0R,wk5]⟩,⟨[r3s,r08,rq,r2,rX,r10,rd,ra,r3,rg,rb,rhL,r7z,r8,rdi,r5,rp,rrF,r5Y,r0,r4M],[1,w2,wk6,wk7,wk8,0x6d043ed2dd1b1ce7a7717d60480,w9f,w9f,w1C,wk9,w3,w5,w1,wka,w4,w02,wkb,w6,w98,w0E,wkc]⟩]
theorem QR:WidePrice73.allOkay73 21 C33=true:=by decide +kernel
abbrev C34:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩,⟨[rrv,rrw],[1,1]⟩]
theorem QS:WidePrice73.allOkay73 1 C34=true:=by decide +kernel
abbrev C35:_L:=[⟨[r76,ra,r1o],[1,2,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r2,rgP,r5y],[2,1,1]⟩,⟨[r76,r1o,ra],[1,1,2]⟩]
theorem Q0b:WidePrice73.allOkay73 2 C35=true:=by decide +kernel
abbrev C36:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rsH,rpj],[-1,1]⟩,⟨[r0s,r9i],[1,-1]⟩,⟨[r0s,rih],[1,1]⟩,⟨[reJ,r0s],[-1,1]⟩,⟨[reJ,r9i],[1,-1]⟩,⟨[reJ,rih],[1,1]⟩,⟨[r0s,rfP],[1,1]⟩,⟨[rdv,rfP],[1,1]⟩,⟨[r0s,reK],[1,1]⟩,⟨[rdv,reK],[1,1]⟩,⟨[r9i,reK],[1,1]⟩,⟨[r0s,raF],[1,1]⟩,⟨[rdv,raF],[1,1]⟩,⟨[r9i,raF],[1,1]⟩]
theorem Qs:WidePrice73.allOkay73 3 C36=true:=by decide +kernel
abbrev C37:_L:=[⟨[r75,r4D,r5q,rc4,r94,rfQ,rii],[10,-6,-6,2,12,10,1]⟩,⟨[r2,r95,rpk,r54,rpl,r3B],[1,-3,1,2,1,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q0k:WidePrice73.allOkay73 6 C37=true:=by decide +kernel
abbrev C38:_L:=[⟨[r2,r27,rfA,rsI,rfB,rfR,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r44,r47,rDp,rDq,rrJ,rhS,r0w,r0d],[-1,-5,3,1,2,1,-1,3]⟩]
theorem Q0p:WidePrice73.allOkay73 7 C38=true:=by decide +kernel
abbrev C39:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,rkB],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rij,r94],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rik,r3,r6o,r6w,r6x,rcQ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[rDr,r4D,rg,r3,r1r,rDs,r94,rdY,rDt],[20,-4,8,56,4,8,8,24,-1]⟩,⟨[r2,r4D,r48,r3,r1r,r94,rDu,rbo,rDv],[8,-4,24,56,4,8,20,8,-1]⟩,⟨[r5m,ra,r7L,ril,r3,rim,r7,rcQ,rin],[6,14,2,10,6,-6,2,12,1]⟩,⟨[r5m,ra,r7L,rg,r8Q,rfR,r7,rio,reL],[6,14,2,6,-6,12,2,10,1]⟩,⟨[rb2,rsJ,rip,r54,rsK,r9f,rcE,rsL],[4,12,8,14,6,6,12,-3]⟩]
theorem QP:WidePrice73.allOkay73 8 C39=true:=by decide +kernel
abbrev C40:_L:=[⟨[r2m,r2,r9g,rkA,rg1,r7,rtu,rDw,rDx,rDy],[2,14,-6,12,6,2,6,6,16,1]⟩,⟨[r2m,r9g,r7q,r2,rg1,r7,rkA,r27,rrK,reL],[2,-6,10,14,6,2,12,6,10,1]⟩,⟨[r2,r4D,rfv,rcf,rkC,riq,rkD,rg,r94,rkE],[2,-6,2,6,6,16,6,14,12,1]⟩,⟨[r9N,rey,rez,r1,rsO,ra3,r43,rsP,rmF,rsQ],[1,25,42,42,50,15,20,2,5,-10]⟩]
theorem Q0c:WidePrice73.allOkay73 9 C40=true:=by decide +kernel
abbrev C41:_L:=[⟨[r3t,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r1b,r0],[1,w47,w48,wf,wf,wC,w0i,w0v,w06,w0,wD,wE,wF,wZ]⟩,⟨[r3t,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w47,w9g,wf,w9h,wC,w48,w0v,wZ,w9i,w0,wD,wE,wF,w1j]⟩,⟨[r3t,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r2o,r0],[1,w47,w48,wf,wf,wC,w0i,w0v,w06,w0,wD,wE,wF,wZ]⟩,⟨[r3t,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r2o],[1,w47,w9g,wf,w9h,wC,w48,w0v,wZ,w9i,w1j,w0,wD,wE,wF]⟩,⟨[r3t,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,r7W,r1b,r0],[1,w47,w48,wf,wf,wC,w0i,w0v,w06,w0,wD,wE,wF,wZ]⟩,⟨[r3t,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r7W,r1b],[1,w47,w9g,wf,w9h,wC,w48,w0v,wZ,w9i,w1j,w0,wD,wE,wF]⟩,⟨[r3t,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,r7W,r2o,r0],[1,w47,w48,wf,wf,wC,w0i,w0v,w06,w0,wD,wE,wF,wZ]⟩,⟨[r3t,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r7W,r2o],[1,w47,w9g,wf,w9h,wC,w48,w0v,wZ,w9i,w1j,w0,wD,wE,wF]⟩,⟨[r3t,r1e,ru,rk,rc,r1,ri,re,r0d,rb,rW,rxl,r6A,r5g,r0,r8b],[3,w0v,w49,w49,w61,wG,0x16cfdee3be2a4c0,0xa60302f9404740,0xa661a768ee2c40,0x212d19efd4bf980,we,wg,wm,w0,0x84ef8e851fad80,0x9ec4fe1da83b71]⟩,⟨[r3t,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r2h,r0J,r5g,r0,rb6],[3,w62,w0e,wG,w7k,w4a,w0g,w7l,wu,we,wg,wm,wf,w0,w0W,w9j]⟩,⟨[r3t,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r2h,r0J,r2o,r0,rb6],[3,w62,w0e,wG,w7k,w4a,w0g,w7l,wu,we,wg,wm,wf,w0,w0W,w9j]⟩,⟨[r3t,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r7W,r0J,r5g,r0,rb6],[3,w62,w0e,wG,w7k,w4a,w0g,w7l,wu,we,wg,wm,wf,w0,w0W,w9j]⟩,⟨[r3t,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r7W,r0J,r2o,r0,rb6],[3,w62,w0e,wG,w7k,w4a,w0g,w7l,wu,we,wg,wm,wf,w0,w0W,w9j]⟩,⟨[r3t,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,rxm,r0J,rDz,r0,rdw],[3,w62,w0e,wG,w7k,w4a,w0g,w7l,wu,we,wg,wm,wf,w0,w0W,0x9f356c0d9f00c0]⟩]
theorem QD:WidePrice73.allOkay73 16 C41=true:=by decide +kernel
abbrev C42:_L:=[⟨[r3t,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rW,r2l,r1N,r1j,r0,rZ],[1,wdG,wdH,w06,wdI,wC,w06,wdJ,w0v,w0i,w06,w0,wD,wE,wF,w1j,wdK]⟩,⟨[r3t,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,rW,r2l,r1N,r1j,r20,rZ],[1,w5d,w9k,w9l,w9m,w9n,wC,w9o,w9p,wZ,w5e,w0,wD,wE,wF,w9q,w9r]⟩,⟨[r3t,r0t,rn,rk,rc,r4,r1,r1H,rg,r3,rW,r2l,r1N,r2,r1j,r0,rZ],[3,w0v,wdL,w49,w1r,wu,wG,w49,w61,w9s,we,wg,wm,w9t,w0,w0c,wdM]⟩,⟨[r3t,r2x,rc,r7,r6,r1,ru,r0S,r4,rg,rW,r2l,r1N,rK,r1j,r0,rZ],[1,w10,0xb8d329753a4aa0,9995526221809408,0xad972455cc43e0,wC,0xdb79b76d3bcc60,5727755388761056,w06,0x9d5f182da09440,w0,wD,wE,w3v,wF,wZ,w11]⟩,⟨[r3t,r1x,r6,re,r1,ru,r8,r3,r4,r9,rW,r2l,r1N,rn,r1j,r0,rZ],[1,w10,83931728488481440,w3v,wC,0x87941f57b4b560,w7m,0x8ae58306d74ca0,w0i,w06,w0,wD,wE,w0X,wF,wZ,w11]⟩,⟨[r3t,r7K,rg,re,r1,rc,rn,r1a,r4,r6,rW,r2l,r1N,r3,r1j,r0,rZ],[3,0xca9188ec5d0f0,0x26440955041bc80,460141282238336,wG,0x2708b22c35edfc0,0x181f62774bd0dc0,0x9d53df5b0e90,wu,74271983023740544,we,wg,wm,0x910ac9c065de40,w0,w0c,w2L]⟩,⟨[r3t,r3u,re,r7,rc,r4,r1,r6,r3,r0S,r9,rW,r2l,r1N,r1j,r0,rZ],[1,w10,w3v,0xd0f5d70db169c0,w5f,0x9ae0465a2a2f80,wC,w63,0xc7205a73ed1880,w9u,0x30bca8fbc02f00,w0,wD,wE,wF,wZ,w11]⟩,⟨[r3t,r1k,re,rg,r1,r3,r6,r7,rc,r4,rW,r2l,r1N,rn,r1j,r0,rZ],[3,w5g,w4b,w61,wG,wdN,wdO,0x2f7a1c1765cf840,w1r,wu,we,wg,wm,w7n,w0,w0c,w2L]⟩,⟨[r3t,r1y,r4,rn,r6,r7,r1,r3,rg,re,rW,r2l,r1N,rc,r1j,r0,rZ],[3,w7o,wu,w0X,wdP,0x3a8a211dd689c40,wG,0x21300f13522ec00,w61,w4b,we,wg,wm,w1r,w0,w0c,w2L]⟩,⟨[r3t,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[5,wdQ,0x1ef2c8d509af600,0x4f329a541f29768,0x6e1d6a912154a80,w23,w1s,wdR,w1s,0x50037a2c98eef60,w12,w1Q,w1R,wdS,w1S,w39,w7p]⟩,⟨[r3t,r1x,r7,r8,r3,r1,r6,rn,r4,r9,rW,r2l,r1N,re,r1j,r0,rZ],[1,w10,76323968384592576,w7m,77257881896616448,wC,w9v,w0X,w0i,w06,w0,wD,wE,w3v,wF,wZ,w11]⟩,⟨[r3t,r00,r1K,r3,r8,r1,rc,r6,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[5,wdQ,wdR,0xf4e3bcd8b7d388,0x343ee8573ae8ca0,w23,w1s,0x43852b8cbee1d40,w1s,72604851796978560,w12,w1Q,w1R,wdS,w1S,w39,w7p]⟩,⟨[r3t,rn,r1a,r8,re,r1,r7,r6,r4,r9,rW,r2l,r1N,r3,r1j,r0,rZ],[1,w0X,w10,0x7bc712894e2f00,w3v,wC,0x5a7c614d7f4c0,w9w,w0i,w06,w0,wD,wE,0x8f929c3fa8c00,wF,wZ,w11]⟩,⟨[r3t,r00,r1p,r3,r1,rc,r8,r6,r4,r9,rW,r2l,r1N,re,r1j,r0,rZ],[1,w5g,w5g,4843674064079840,wC,5431754986191392,0x94baffa09b9de0,w9w,0xc0fb13ba5e86e0,0x56d7765bf48660,w0,wD,wE,0x28b2b9f29d67c0,wF,wZ,w11]⟩,⟨[r3t,r1w,r8,r3,r6,r1,rc,r00,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[65,9591476356615952,0x291e5acebcc98d80,0xac59e20d57d41a0,0x3432af7214f04f00,0x4dcce5850b509d9,w9x,wdT,w9x,0x7c63e9657f7db00,0x3b45edc62682bda,0xf8ff83e622e2a1,0x1d0c5f274b2e162,0xf1233bdb4653e40,88980859519504030,0x382d5984b471cd00,-0x112ec3355b66c03b]⟩,⟨[r3t,r1k,r6,re,r1,r7,rn,r3,r4,r9,rW,r2l,r1N,r8,r1j,r0,rZ],[3,w5g,wdO,w4b,wG,4775532235841088,w7n,0x472b9165b28d00,w0e,wu,we,wg,wm,w1r,w0,w0c,w2L]⟩,⟨[r3t,r1t,r8,r00,r3,r1,rc,r6,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[35,0x884d96746e3c4,0x1586c3ae06b241c0,0x34a61582d78250,0x65d09abe441e310,0x29e47b96688ddeb,0xe82de83e87e1180,0x1d8a430d9382ccc0,0xe82de83e87e1180,0x70d9c18a24d3080,0x1fea93b97732b4e,0x86136e683a2b43,0xfa4333c8af16e6,0x780387d7854dc00,0xaa3869327bb91a,0x1e3fcdbd9c3d4700,-0x940907f313753d1]⟩,⟨[r3t,r1y,r3,rn,r6,r1,r7,re,r4,r9,rW,r2l,r1N,r8,r1j,r0,rZ],[3,w7o,0x9fabb999385f00,w0X,wdP,wG,0xc1f7a2a5938240,w4b,w0e,wu,we,wg,wm,w1r,w0,w0c,w2L]⟩,⟨[r3t,r00,r0j,rk,r6,r1,r2,r9,ri,r4,rW,r2l,r1N,r0r,r1j,r0,rZ],[1,w10,0x1ddc7b357657700,78434043740839552,w9y,wC,0x19ef4ef57e69ac0,8111601623653824,0x9aa44fe2274580,0x86f512cbc05e40,w0,wD,wE,w2f,wF,wZ,w11]⟩,⟨[r3t,r00,r2N,rk,r6,r1,r2,r4,rg,rj,rW,r2l,r1N,rc,r1j,r0,rZ],[1,w10,w2f,wdU,w9y,wC,0x910ac9c065de40,w06,w0i,wdV,w0,wD,wE,w0i,wF,wZ,w11]⟩,⟨[r3t,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rW,r2l,r1N,r8,r1j,r0,rZ],[1,w10,wdW,wdX,w63,wC,w9u,w5f,w0i,w06,w0,wD,wE,w5f,wF,wZ,w11]⟩,⟨[r3t,r02,ru,r9,r3,r1,r1v,r8,r4,r6,rW,r2l,r1N,rK,r1j,r0,rZ],[5,715969423595132,0xb9b8db339c97b8,w1s,0x2fef4330f28345c,w23,5511707601903108,0x401dea028acf880,w24,0x68ddc9ebd023628,w12,w1Q,w1R,0x18f4e52063f32e8,w1S,w39,w7p]⟩,⟨[r3t,rn,r1x,r7,rk,r1,r3,r8,r4,r9,rW,r2l,r1N,r6,r1j,r0,rZ],[1,w0X,w10,76323968384592576,w3v,wC,0x1676c706aec52c0,w7m,w0i,w06,w0,wD,wE,w9v,wF,wZ,w11]⟩,⟨[r3t,r1K,r8,r7B,r3,r1,rc,r6,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[5,wdR,0x343ee8573ae8ca0,wdQ,0x1741241eee3b7c0,w23,w1s,0x43852b8cbee1d40,w1s,72604851796978560,w12,w1Q,w1R,wdS,w1S,w39,w7p]⟩,⟨[r3t,r1a,rn,r8,r3,r1,rc,r6,r4,r7,rW,r2l,r1N,re,r1j,r0,rZ],[1,w10,w0X,4964798230179456,w1j,wC,w06,w9w,w06,0xd9ef00d1abf5c0,w0,wD,wE,w3v,wF,wZ,w11]⟩,⟨[r3t,r02,r1p,r3,r7,r1,r6,r8,r4,r9,rW,r2l,r1N,re,r1j,r0,rZ],[11,w64,9964283240797184,0x33cd61714d40880,0x27d7688342d5940,0xd2a8d3de658793,0xc6a649b2eb36400,0x5518dcbe65c0500,0x91f0f861d1c0b00,0x48f87c30e8e0580,0xa07e548eaf2ade,0x2a235d36b3322b,0x4ea7680bdf41b6,0x321ae9e3adabd40,0x357f7184e50e4a,0x981c45188e00f00,-0x2e867ed75de3049]⟩,⟨[r3t,r1w,r8,r3,r6,r1,rc,r02,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[125,0x4e5379b6de7810,0x55127ada976a4d80,0x1c3679380829dea0,0x63618e89a0df7a00,0x959db96250d61b5,0x33d363d719c23e80,wdT,0x33d363d719c23e80,0xcf3902ed5757d00,0x71fca1df8522cf2,0x1ded7aee1f4515d,0x37dcb6fccba765a,0x263ad55252ffcc80,0x25fee09fd70b9a6,0x6c087112e4dad900,-0x210b28a1afc5990f]⟩,⟨[r3t,r1k,ru,r3,re,r1,r6,rn,r4,r9,rW,r2l,r1N,r8,r1j,r0,rZ],[3,w5g,0x87ba91f43ef20,w9z,w4b,wG,w9A,w7n,w0e,wu,we,wg,wm,w1r,w0,w0c,w2L]⟩,⟨[r3t,r1t,r8,r3,r6,r1,rc,r02,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[65,5511707601903108,0x2b80d3b3f402a1c0,0x10cff8007f354b90,0x36dc33625b177c40,0x4dcce5850b509d9,w9x,0x34a61582d78250,w9x,0xd194676e4463580,0x3b45edc62682bda,0xf8ff83e622e2a1,0x1d0c5f274b2e162,0x1383297a080969a0,88980859519504030,0x382d5984b471cd00,-0x112ec3355b66c03b]⟩,⟨[r3t,r1y,ru,r3,re,r1,r6,rn,r4,r9,rW,r2l,r1N,r8,r1j,r0,rZ],[3,w7o,0x60fbd152c9c120,w9z,w4b,wG,w9A,w0X,w0e,wu,we,wg,wm,w1r,w0,w0c,w2L]⟩,⟨[r3t,rn,r4,r2,rx,r9,r1,rr,r1v,r8,r65,rW,r2l,r1N,r1j,r0,rZ],[1,w0X,w0i,98182847852259136,0x9f49f357197600,w06,wC,0x2a951bac841d600,w10,w9s,w9v,w0,wD,wE,wF,wZ,w11]⟩,⟨[r3t,rx,r1K,r3,rn,r1,r65,r2,rr,r4,r9,rW,r2l,r1N,r1j,r0,rZ],[1,0x17c8a57d7e80300,w10,w2f,w0X,wC,w9w,0xabd07742398340,w5h,w0i,w06,w0,wD,wE,wF,wZ,w11]⟩]
theorem Q2:WidePrice73.allOkay73 17 C42=true:=by decide +kernel
abbrev C43:_L:=[⟨[r3t,rx,r1p,r3,r65,r1,r01,r2,rr,r4,rg,rW,r2l,r1N,r1j,r0,rZ],[1,82201892937150720,w10,w2f,w9v,wC,w2f,wdY,0x1cc115647734900,w06,0xb9f97a2b063000,w0,wD,wE,wF,wZ,w11]⟩,⟨[r3t,r1w,r3,r2,r65,r1,rn,rx,rr,r4,r9,rW,r2l,r1N,r1j,r0,rZ],[3,w5g,wdN,w9t,wdO,wG,w7n,w62,0x6f274b7be340c00,w0e,wu,we,wg,wm,w0,w0c,w2L]⟩,⟨[r3t,r1t,r3,r2,r65,r1,rn,rx,rr,r4,r9,rW,r2l,r1N,r1j,r0,rZ],[3,w7o,0x21300f13522ec00,0x25bf18dfa325bc0,wdP,wG,w0X,0x4ce1f2fbb3ddb00,0x6f274b7be340c00,w0e,wu,we,wg,wm,w0,w0c,w2L]⟩,⟨[r3t,r02,r0t,rk,r3,r1,r2,r0j,ri,r4,rW,r2l,r1N,r0r,r1j,r0,rZ],[75,72887253434088576,0x309eadbfbeba00,0x6f7c87bc40f8e100,0x601d63f66b05080,0x59c508d496e6dd3,0xa916c833bb92cbc0,0xc0685566c063c900,0x3e30de35521c4b00,0x1f186f1aa90e2580,0x4464611fb64815e,80869310989716075,0x21846dcae097a36,0x4e12817c433e0200,wdZ,0x40d1dd71bc834f00,-0x12e06562aabced09]⟩,⟨[r3t,r09,r6,r9,r8,r1,r1v,ru,r4,r3,rW,r2l,r1N,rK,r1j,r0,rZ],[15,0xa2cae7ca759f0,0x13902627ff6441a0,w4c,0xcd119823719f040,w5i,we0,0x1e0db74f3eea4a0,0xc702c71106c0f00,0x870f639fb7b8870,w5j,w4d,w4e,0x4fa3a12b9a4bb40,w12,we1,-0x3f7195b1517b635]⟩,⟨[r3t,r09,r1K,r8,r3,r1,rc,r6,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[15,0xa2cae7ca759f0,we0,0xafd0802f6a83000,0x35dd9bba0535ed0,w5i,w4c,0xca8f82a63ca57c0,w4c,0x305d52f20fc8280,w5j,w4d,w4e,0x4fa3a12b9a4bb40,w12,we1,-0x3f7195b1517b635]⟩,⟨[r3t,r09,r1p,r3,ru,r1,r6,re,r4,r9,rW,r2l,r1N,r8,r1j,r0,rZ],[5,0x6a33637106fc0,0xf7cd3d5d104c0,0xae8aa2f3824d60,0xeb63d3b4ea70e0,w23,0x4f5aceb54e54020,0x1a8be063de193c0,w24,w1s,w12,w1Q,w1R,we2,w1S,w39,w7p]⟩,⟨[r3t,r1w,r6,r3,r8,r1,rc,r09,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[95,we0,0x4bca1efddae7e480,0x137e0bac6ed39020,0x4597dd681a293000,0x71b54f73ae135c7,0x2763376609562f80,wdT,0x2763376609562f80,0xa5ce76296b6ac00,0x56a147d2d5d2c66,0x16beb99640b99ff,0x2a748b120b6abde,0x1f861a7697bdf740,0x1ce06d464746422,0x521ae54bcca65300,-0x191cf5eb85962ca5]⟩,⟨[r3t,r1k,re,r3,ru,r1,r6,rn,r4,r9,rW,r2l,r1N,r8,r1j,r0,rZ],[3,w5g,w4b,w9z,0x87ba91f43ef20,wG,w9A,w7n,w0e,wu,we,wg,wm,w1r,w0,w0c,w2L]⟩,⟨[r3t,r1t,r6,r3,r8,r1,rc,r09,r4,r7,rW,r2l,r1N,rK,r1j,r0,rZ],[25,0x7066df53fa072,0x15199d9bfba69240,0x5cb406b18ddcba8,0x125062af9b185000,0x1dec5846dcf79f1,0xa5d7a5e385a0c80,7409655054319912,0xa5d7a5e385a0c80,0x509b8a3e1a4d980,wdZ,0x5fc4bc93974379,0xb2c2498f587e12,0x84bb61f3567e2c0,0x799601ff7cf1ee,0x159b49d0942bc500,-0x69bd4ed23278503]⟩,⟨[r3t,r1y,re,r8,ru,r1,r6,rn,r4,r9,rW,r2l,r1N,r3,r1j,r0,rZ],[3,w7o,w4b,w1r,0x60fbd152c9c120,wG,w9A,w0X,w0e,wu,we,wg,wm,w9z,w0,w0c,w2L]⟩,⟨[r3t,r09,r0t,rk,r3,r1,r2,r0j,ri,r4,rW,r2l,r1N,r0r,r1j,r0,rZ],[5,we3,we4,0x76eb3b737880f00,0x6db727932825a0,w23,0xb9c19efe480a1c0,0xe2d04dac2264d00,w24,w1s,w12,w1Q,w1R,we5,w1S,w39,we6]⟩,⟨[r3t,r14,ru,rk,r12,r8,r1,r6,re,rb,rW,r2l,r1N,rc,r1j,r0t,rZ],[1,w5d,we7,we8,w0X,we9,wC,wea,web,wZ,w0,wD,wE,w5e,wF,wec,wed]⟩,⟨[r3t,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rW,r2l,r1N,r2o,r0,rZ],[1,wdG,wdH,w06,wdI,wC,w06,wdJ,w0v,w0i,w06,w0,wD,wE,wF,w1j,wdK]⟩,⟨[r3t,ru,rk,r12,r8,r1,r6,re,rb,rc,r14,rW,r2l,r1N,r2o,r20,rZ],[1,w9k,w9l,w9m,w9n,wC,w9o,w9p,wZ,w5e,w5d,w0,wD,wE,wF,w9q,w9r]⟩,⟨[r3t,rn,rk,rc,r4,r1,r1H,rg,r3,r0t,rW,r2l,r1N,r2,r2o,r0,rZ],[3,wdL,w49,w1r,wu,wG,w49,w61,w9s,w0v,we,wg,wm,w9t,w0,w0c,wdM]⟩,⟨[r3t,r6,r7,re,r1,ru,rn,r4,r9,r2x,rW,r2l,r1N,r8,r2o,r0,rZ],[1,0x1666a4dcb068e80,0x7875aeda2b97c0,w3v,wC,0x4b5947ea9ee980,w0X,w0i,w06,w10,w0,wD,wE,w7m,wF,wZ,w11]⟩,⟨[r3t,rc,rk,r6,r1,r2,r4,rg,rj,r00,rW,r2l,r1N,rn,r2o,r0,rZ],[1,w0i,wdU,w9y,wC,0xc4a8d731d2340,w06,w0i,wdV,w10,w0,wD,wE,w2f,wF,wZ,w11]⟩,⟨[r3t,re,r7,r6,r1,r0S,rk,r4,r9,r2y,rW,r2l,r1N,r8,r2o,r0,rZ],[1,wdW,wdX,w63,wC,w9u,w5f,w0i,w06,w10,w0,wD,wE,w5f,wF,wZ,w11]⟩,⟨[r3t,r0t,rk,r6,r1,rc,r2,r4,rg,r02,rW,r2l,r1N,rn,r2o,r0,rZ],[305,0x19fbb1b7fc97500,0x9bde4544108e1200,0x7fbd8819fb935a00,0x16d1034fa2166949,0x93782d159625ff00,0x224d71e48c9be540,0x7e746e7d7c4a9880,0x2a077d3033b6cd00,0x2d609bbd20a9300,0x11620be2ba10303a,0x490602fd5689d91,0x884dbe7d4d13542,0xca87141526801500,0x5cb594b935ababe,0x10799b7bd7615fd00,-0x4881b15d2df2da8b]⟩,⟨[r3t,r0t,rk,r2,r1,rc,r4,rg,r3,r09,rW,r2l,r1N,rn,r2o,r0,rZ],[5,we4,0x6be51238a9e3e00,0x50aa69d2dc71fc0,w23,we2,w1s,0xb06293ace9d100,0x22837f094c53fa0,we3,w12,w1Q,w1R,we5,w1S,w39,we6]⟩,⟨[r3t,ru,rk,r12,r8,r1,r6,re,rb,r14,rW,r2l,r1N,rc,r2o,r0t,rZ],[1,we7,we8,w0X,we9,wC,wea,web,wZ,w5d,w0,wD,wE,w5e,wF,wec,wed]⟩,⟨[r3t,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rW,r2l,r7W,r1j,r0,rZ],[1,wdG,wdH,w06,wdI,wC,w06,wdJ,w0v,w0i,w06,w0,wD,wE,wF,w1j,wdK]⟩,⟨[r3t,ru,rk,r12,r8,r1,r6,re,rb,rc,r14,rW,r2l,r7W,r1j,r20,rZ],[1,w9k,w9l,w9m,w9n,wC,w9o,w9p,wZ,w5e,w5d,w0,wD,wE,wF,w9q,w9r]⟩,⟨[r3t,r8,rk,r12,ru,r1,r6,re,rb,r0t,rW,r2l,r7W,rc,r1j,r0,rZ],[3,0x34ea5f80ac8b80,0x216b1271558aba0,w2f,0x20e06dbae6f0920,wG,0xf442f43d5e72e0,0x7667f7f7a277a0,wu,w0v,we,wg,wm,wu,w0,w0W,-0x9ec4fe1da83b71]⟩,⟨[r3t,ru,rk,r12,r20,r1,r6,re,rc,rb,r1e,rW,r2l,r7W,r2o,r0,rZ],[15,0xf05cceb3cfece00,0xcb00162e393e2e0,0x426bf2b49a1a20,0x426bf2b49a1a20,w5i,0x29cef0454d6e6c0,0x358ea93b69bf920,0x6bcbecbb9934940,0x84ab8854dab0e80,6223341177943456,w5j,w4d,w4e,w12,0x4ac0d5e3e6f3480,-0x2c149084e265bb5]⟩,⟨[r3t,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,rW,raW,r6A,r5g,r20,r50],[1,w5d,w9k,w9l,w9m,w9n,wC,w9o,w9p,wZ,w5e,w0,wD,wE,wF,w9q,w9r]⟩,⟨[r3t,r14,ru,rk,r12,r8,r1,r6,re,rb,rW,raW,r6A,rc,r5g,r0t,r50],[1,w5d,we7,we8,w0X,we9,wC,wea,web,wZ,w0,wD,wE,w5e,wF,wec,wed]⟩,⟨[r3t,r0t,rn,rk,rc,r4,r1,r1H,rg,r3,rW,raW,r6A,r2,r5g,r0,r50],[3,w0v,wdL,w49,w1r,wu,wG,w49,w61,w9s,we,wg,wm,w9t,w0,w0c,wdM]⟩,⟨[r3t,r2x,r6,r7,re,r1,ru,rn,r4,r9,rW,raW,r6A,r8,r5g,r0,r50],[1,w10,0x1666a4dcb068e80,0x7875aeda2b97c0,w3v,wC,0x4b5947ea9ee980,w0X,w0i,w06,w0,wD,wE,w7m,wF,wZ,w11]⟩,⟨[r3t,r00,rc,rk,r6,r1,r2,r4,rg,rj,rW,raW,r6A,rn,r5g,r0,r50],[1,w10,w0i,wdU,w9y,wC,0xc4a8d731d2340,w06,w0i,wdV,w0,wD,wE,w2f,wF,wZ,w11]⟩,⟨[r3t,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rW,raW,r6A,r8,r5g,r0,r50],[1,w10,wdW,wdX,w63,wC,w9u,w5f,w0i,w06,w0,wD,wE,w5f,wF,wZ,w11]⟩]
theorem Qb:WidePrice73.allOkay73 17 C43=true:=by decide +kernel
abbrev C44:_L:=[⟨[r3t,r02,r0t,rk,r2,r1,rc,r4,rg,r3,rW,raW,r6A,rn,r5g,r0,r50],[75,72887253434088576,0x309eadbfbeba00,0x6526c1151f45a200,0x50ae801056a18ac0,0x59c508d496e6dd3,0x2443526e39e7c500,0x1f186f1aa90e2580,0xa55c6a721b33f00,0x1fef62067ee4d680,0x4464611fb64815e,80869310989716075,0x21846dcae097a36,0x4e12817c433e0200,wdZ,0x40d1dd71bc834f00,-0x12e06562aabced09]⟩,⟨[r3t,r09,r0t,rk,r2,r1,rc,r4,rg,r3,rW,raW,r6A,rn,r5g,r0,r50],[5,we3,we4,0x6be51238a9e3e00,0x50aa69d2dc71fc0,w23,we2,w1s,0xb06293ace9d100,0x22837f094c53fa0,w12,w1Q,w1R,we5,w1S,w39,we6]⟩,⟨[r32,r2,r1c,rf,rj,r1,r0b,r5,rb,r0c,rgK,r9P,ri,r6L,r0,r1l],[1,0x23a2d967cdca740,w0i,w1D,w4a,wC,wf,w0v,w06,w0,wD,wE,0x2c041da1bfff00,wF,w1j,75818847113641323]⟩,⟨[r32,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,r0c,rgK,r3S,r3,r6L,r0,r1l],[3,wf,5802457047959002,w5k,w65,wG,wf,w1E,w0g,w0e,wu,we,wg,wm,wf,w0,w0W,w7q]⟩,⟨[r32,rd,rZ,r2,r1,ra,rf,r1c,r5,ri,rb,r0c,r6K,r3S,r3,r6L,r0,r1l],[3,wf,w5l,w65,wG,wf,w5k,w1E,w0g,w0e,wu,we,wg,wm,wf,w0,w0W,w7q]⟩,⟨[r32,r5,rf,r8z,r33,ra,r1,r3,r2,ri,rb,rh,rou,r3S,rd,r6L,r0,rlS],[3,w0g,w5k,95565091722688321,0x1d194db80810dbf,wf,wG,0x1fbc70eec22f941,0x49188a7ef85eac0,w0e,wu,we,wg,wm,wf,w0,w0W,5802457047959002]⟩,⟨[r32,r2z,rq,r3,rr,r18,r2,r5,ry,rdo,r0k,rgL,rft,r1n,r0,raX],[1,wf,0x4a91ffe2e62014,w0i,w5h,w3w,wee,w0v,w06,wF,wC,wE,w0,w0i,wZ,wD]⟩,⟨[r32,rd,rq,ri,r18,ra,r2,rf,r5,r0w,ry,rdo,r0k,rgL,rft,r0Z,r0,raX],[3,wf,w4f,w3x,w3y,wf,w7r,w0e,w0g,-0x96f4a67f4b00f00,wu,w0,wG,wm,we,w1E,w0c,wg]⟩,⟨[r32,r2z,rq,r3,rN,r2,r18,rg,rf,r5,rb,rdo,r0k,rgL,rft,r0Z,raX],[1,wf,0x4a91ffe2e62014,0x2c041da1bfff00,w1j,w9B,w3w,w9C,wf,w0v,wZ,wF,wC,wE,w0,w0i,wD]⟩,⟨[r32,r5,r7,rd,rU,rgE,ra1,r18,ra,rf,r0k,ry,r0c,r6A,r5g,r34,r0,r5R],[3,w0g,w9D,w2g,w3x,w7r,0x4e307645518a940,w3y,w2g,w0e,wG,wu,we,wg,wm,w0,w0c,-0x619eed1d7a9181]⟩,⟨[r32,r0k,ra1,r2,ry,r5,r18,rgF,rr,r5R,rU,r0c,r6A,r5g,r34,r0,rf],[1,wC,w0i,w2g,w06,w0v,w3w,wf,0x17c8a57d7e80300,5247419121502213,w66,w0,wD,wE,wF,wZ,w0i]⟩,⟨[r32,r3,rlT,ry,r0k,ri,r18,ra,r5R,rd,r2,r7,r0c,r6A,r5g,r5,r34,r0],[3,w0e,w1E,wu,wG,w3x,w3y,wf,w5l,wf,w7s,wf,we,wg,wm,w0g,w0,w0c]⟩,⟨[r32,rN,rb,rd,rg,rgE,ra1,r18,ra,rf,r0k,r5,r0c,r6A,r5g,r34,r7,r5R],[3,w0W,w0c,w2g,wef,w7r,0x4e307645518a940,w3y,w2g,w0e,wG,w0g,we,wg,wm,w0,w9D,-0x619eed1d7a9181]⟩,⟨[r32,r3,rxn,ri,rd,r2,r18,r7,r0k,ra,ry,rh,r1N,r1j,r5,r6L,r0,r9y],[3,weg,w1E,w3x,wf,w7s,w3y,wf,wG,wf,wu,we,wg,wm,w0g,w0,w0c,w5l]⟩,⟨[r32,rov,rb,r0k,rd,r7,r18,ra,rN,rg,rDA,r5,rh,r1N,r1j,rf,r6L,r9y],[1,0x27183b22a8c54a0,wZ,wC,weh,0x769eb380985a020,w3w,weh,w1j,w9C,0x42f72492e14f8e0,w0v,w0,wD,wE,0x345caece76055a0,wF,-0x54aa9de2b48ce3]⟩,⟨[r32,rov,rb,r3,rr,r18,r5,rg,rN,r2,r0k,rh,r1N,r1j,rDB,r6L,r9y],[1,w0i,wZ,w66,w5h,w3w,w0v,w9C,w1j,w9B,wC,w0,wD,wE,wf,wF,5247419121502213]⟩,⟨[r32,rcg,rU,rf,r18,ra,r5,r3,r2,rd,ry,r0c,r7W,r2o,r0k,r8c,r0,r6e],[3,w1E,w3x,0x451684351e40400,w3y,wf,w0g,w4a,0x70e5e582601edc0,wf,wu,we,wg,wm,wG,w0,w0c,w5l]⟩,⟨[r32,r5,r7,rd,ris,r18,ri,r0k,r2,ra,ry,r0c,r7W,r2o,rit,r8c,r0,r6e],[3,w0g,wf,wf,weg,w3y,w3x,wG,w7s,wf,wu,we,wg,wm,w0e,w0,w0c,w5l]⟩,⟨[r32,riu,r7,ri,r0k,r18,r2,r3,rd,ra,ry,r0c,r7W,r2o,r5,r8c,r0,r6e],[3,w1E,wf,w3x,wG,w3y,w7s,weg,wf,wf,wu,we,wg,wm,w0g,w0,w0c,w5l]⟩,⟨[r32,rcg,rN,r18,rb,ra,r5,rg,r2,r3,rf,r0c,r7W,r2o,rd,r8c,r0k,r6e],[3,w1E,w0W,w3y,w0c,wf,w0g,wef,0x70e5e582601edc0,w4a,0x451684351e40400,we,wg,wm,wf,w0,wG,w5l]⟩]
theorem Qt:WidePrice73.allOkay73 17 C44=true:=by decide +kernel
abbrev C45:_L:=[⟨[r32,r2i,r1O,r2,rd,r7,r1,ra,r3,rp,r5,rb,rg,r0c,rgK,r9P,r6L,r0,r1l],[5,0x4012d617a50000,w1E,w67,w1D,w68,w23,w1D,w24,w1E,w0X,w1s,w3a,w12,w1Q,w1R,w1S,w69,w7t]⟩,⟨[r32,rd,r2i,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,r0c,rgK,r3S,r6L,r0,r1l],[5,w1D,0x63d34b34504c6a,w68,w24,w67,w23,w1D,w1E,w1E,w0X,w1s,w3a,w12,w1Q,w1R,w1S,w69,w7t]⟩,⟨[r32,rd,rZ,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,r0c,r6K,r3S,r6L,r0,r1l],[5,w1D,w6a,w68,w24,w67,w23,w1D,w1E,w1E,w0X,w1s,w3a,w12,w1Q,w1R,w1S,w69,w7t]⟩,⟨[r32,r1q,r0q,rf,rj,r8z,r33,rp,r0k,r2,ri,rb,r0c,rou,r3S,r6L,r0,r8b],[1,wei,w0v,wej,wek,wel,w3w,w0v,wC,wem,wen,w06,w0,wD,wE,wF,w1j,0x349d84b1bd819e]⟩,⟨[r32,r1q,r0q,rf,rp,rj,r8z,r33,rb,r0k,ri,r2,r0c,r0m,r3S,r6L,r0,riv],[1,wei,w0v,wej,w0v,wek,wel,w3w,w06,wC,wen,wem,w0,wD,wE,wF,w1j,0x291f828b8ca27b]⟩,⟨[r32,r1q,r0q,rf,rp,rj,r8z,r33,ri,r0k,r2,rb,r0c,r6K,r3S,r6L,r0,r66],[1,wei,w0v,wej,w0v,wek,wel,w3w,wen,wC,wem,w06,w0,wD,wE,wF,w1j,0x291f828b8ca27b]⟩,⟨[r32,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,riw,rm1,r5g,r3,r6L,r8E,r0,r1l],[3,wf,w4f,w65,w9E,wG,wf,w5k,w0g,w0e,wu,0x166c709c7af8272,wg,wm,wf,w0,we,w0W,w7q]⟩,⟨[r32,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh9,rix,r1l,r2o,r3,r34,r0,res],[3,wf,w4f,w65,w9E,wG,wf,w5k,w0g,w0e,wu,wg,w9E,w7q,wm,wf,w0,w0W,we]⟩,⟨[r32,rd,rq,r2,riy,r1,ra,rf,r5,ri,rb,r1l,rT,r2o,r3,r34,r8E,r0,raX],[3,wf,w4f,w65,0x166c709c7af8272,wG,wf,w5k,w0g,w0e,wu,w7q,w9E,wm,wf,w0,we,w0W,wg]⟩,⟨[r32,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r1l,rm,r5,rh,rxo,r3S,r34,r0,r50],[3,0x2c84812e00d9820,0x5f76f03af8e9100,wu,w0i,w0e,w2g,wG,w2g,weh,0x3117288d4979b81,-0x27183b22a8c54a0,w0g,we,wg,wm,w0,w0W,w9F]⟩,⟨[r32,rf,rm,r7,rX,rd,r1,ra,ret,r1l,r5,rp,ry,r0c,r6A,r5g,r34,r0,r5R],[3,w0e,weo,0x6cbb63e6c629200,0x3913d4f90f1eac0,w2g,wG,w2g,w9G,wep,w0g,w66,wu,we,wg,wm,w0,w0c,w9F]⟩,⟨[r32,r0w,rd,r1l,rU,r2,r5,r1,ra,r28,r5R,rm,ry,r0c,r6A,r5g,r34,r0,rf],[5,-82333752460051712,w1D,w7t,weq,w9G,w0X,w23,w1D,w6b,w6a,w6b,w1s,w12,w1Q,w1R,w1S,w39,w24]⟩,⟨[r32,r5,rd,rlV,r0d,rf,r1,ra,r5R,r3w,r1l,rm,ry,r0c,r6A,r5g,r7,r34,r0],[3,w0g,w2g,w9G,w3x,w0e,wG,w2g,w9F,w7r,wep,weo,wu,we,wg,wm,w9D,w0,w0c]⟩,⟨[r32,rN,rm,rb,rX,rd,r1,ra,rg,r1l,r5,r7,rf,r0c,r6A,r5g,r34,ret,r5R],[3,w0W,weo,w0c,w7r,w2g,wG,w2g,wef,wep,w0g,w9D,w0e,we,wg,wm,w0,w9G,w9F]⟩,⟨[r32,r0k,ra1,r2,rgF,r5,rN,rX,rg,rr,r5R,rm,rb,r0c,r6A,r5g,r34,rf],[2,0x264d3dcb584732,0x98787644aa4008,0x4cc63683d394c80,0x1d89139d0a6e4fc,4982141620398592,0xe6398e44c91900,w3w,0x23e4a70fea3000,0x2f914afafd00600,0x474bbfd812c849,-0x880aff9a7ee0fc,wdN,8213617801800372,0x7a956c42094c2,0xe4cfba51151c4,0x9ba14a3cc8e3c,w66]⟩,⟨[r32,rm,rp,ra,rrL,r5,r1,rX,rxp,r1l,r1E,rP,ry,rh,r1N,r1j,r6L,r0,r9y],[1,-88033330842708560,wer,w9H,w9I,w0v,wC,wee,0xb3951b2703b060,0x1d65213aa61500b,w9J,0x4a136b0f990d20,0xb437086e030da0,w0,wD,wE,wF,wZ,0x47b64ea7ee8845]⟩,⟨[r32,rov,rm,rf,r3G,r18,r5,ry,r2,r0k,r3,rh,r1N,r1j,rU,r6L,r0,r9y],[1,w1D,wf,w5h,wf,0x1d89139d0a6e4fc,w0v,w06,wes,wC,wf,w0,wD,wE,w66,wF,wZ,-6592977972197499]⟩,⟨[r32,r2,rf,rd,ry,r1,ra,rm,r1l,r5,rU,r9s,rh,r1N,r1j,r3,r6L,r0,r9y],[5,0x46c0e092bb32b40,0x300e2091bbc0000,w1D,w1s,w23,w1D,w6b,w7t,w0X,weq,w1E,w12,w1Q,w1R,82333752460051712,w1S,w39,w6a]⟩,⟨[r32,r0q,rj,r8S,rd,re,r1,ra,rm,r1l,rU,ry,rh,r1N,r1j,r7,r6L,r0,r9y],[1,w0v,0x5c590ea7b114600,0x35158e16b52ee00,0x28ec4e1ec001700,0x8a0c7fc4e3cec0,wC,0x28ec4e1ec001700,-0x3487f43cc925900,0x5f5cce918f9ad6b,w66,w06,w0,wD,wE,0x522f59374d538c0,wF,wZ,80575435094845701]⟩,⟨[r32,rxq,rDC,r7,r3w,ri,r1,r5,rd,r1l,rm,ry,rh,r1N,r1j,ra,r6L,r0,r9y],[3,w0e,77029242667587520,0x44ee08e35e68f00,w7s,w3x,wG,w0g,w9B,0x3a8574e27bac5c1,-0x2bcf614d41de9c0,wu,we,wg,wm,w9B,w0,w0c,0x82b066c6c1e92f]⟩,⟨[r32,rX,rm,r1E,ra,rxp,rN,r1,rp,r5,r1l,rb,rg,rh,r1N,r1j,r6L,rrL,r9y],[1,wee,-88033330842708560,w9J,w9H,0xb3951b2703b060,w1j,wC,wer,w0v,0x1d65213aa61500b,wZ,0x24ea79f20cf3440,w0,wD,wE,wF,w9I,0x47b64ea7ee8845]⟩,⟨[r32,rcS,rm,r5,rU,r1E,r1,ra,rr,rcT,r1l,rp,ry,r0c,r7W,r2o,r8c,r0,r6e],[1,0x1672a364e0760c0,-0x852cbdee4279f0,w0v,91892881382903840,w9J,wC,w9H,0x9e34f99d230e20,w9I,0x6f27dd5c59ef4b,9203047981928608,w06,w0,wD,wE,wF,wZ,7548181116984365]⟩,⟨[r32,rcS,rm,r5,rX,r1E,r1,ra,rr,rcT,rN,rg,rb,r0c,r7W,r2o,r8c,r1l,r6e],[1,0x1672a364e0760c0,-0x852cbdee4279f0,w0v,9203047981928608,w9J,wC,w9H,wer,w9I,w1j,w9C,wZ,w0,wD,wE,wF,0x6f27dd5c59ef4b,7548181116984365]⟩,⟨[r32,r1C,rH,r2,r0q,r3,rE,r18,rf,r0k,rb,rp,rh,r0m,r2n,r34,rm,r7N],[3,w9K,w9L,w9M,w9N,w9O,w9P,w9Q,w9R,wG,w0c,w9S,we,wg,wm,w0,w9T,-77927044008201585]⟩,⟨[r32,rm,reO,rsV,re,rdz,r18,r0k,rmI,r4O,r4,r9,rh,r0m,r2n,r34,r0,r7N],[3,wes,0xa424dc823855580,0x5ccaec09bcd4c80,0x30fb8abc7af62c0,0x10a1df84508601c0,0x95d9916bc85f574,wG,w0g,wes,w0e,wu,we,wg,wm,w0,w0c,-0x1b970861115bc91]⟩,⟨[r32,r13,reO,r2,rp,rj,r1l,r1,rmJ,rm,r4,rg,rh,r0m,r2n,r34,r0,r7N],[1,w10,0x425dc12a029d900,wdY,w5h,0x35194d7e355d800,0x3adf15e75c7316b,wC,0x37dd4ebfd18c100,-0x224917e7af91b00,w06,0x61e2d7d01600b00,w0,wD,wE,wF,wZ,0x9bc8df9777cec5]⟩,⟨[r32,r13,r3,r2,r9Q,r18,r0k,rm,rf,r4,r9,rh,r0m,r2n,r3G,r34,r0,r7N],[1,w10,wet,0x328e21df0b87040,0x2d5cdc55a07a900,0x33a91da9ebe2cfc,wC,wet,w5h,w0i,w06,w0,wD,wE,w63,wF,wZ,w11]⟩,⟨[r32,rgT,r1Q,rr,r3,rm,r9Q,r18,r0k,r4,r9,rh,r0m,r2n,r2,r34,r0,r7N],[1,w10,0x9681acb42e5e80,w5h,94591317226696704,0xc2c1c0cdf14780,77204129826246016,0x20d8e8136616ffc,wC,w0i,w06,w0,wD,wE,wdY,wF,wZ,w11]⟩,⟨[r32,rgU,r0k,r1Q,rm,r9Q,r18,rr,r8S,r4,r9,rh,r0m,r2n,r2,r34,r0,r7N],[1,w10,wC,73894264339459712,0xc2c1c0cdf14780,77204129826246016,0x20d8e8136616ffc,0x2c0d65701721400,6619730973572608,w0i,w06,w0,wD,wE,0x1b81a1435688c40,wF,wZ,w11]⟩,⟨[r32,r13,rm,r0w,r9Q,r18,r2,r0k,rf,ri,r4,rh,r0m,r2n,r28,r34,r0,r7N],[1,w10,wet,-0x22d8aa83ef3a700,0x2d5cdc55a07a900,0x33a91da9ebe2cfc,0x482258b72d81640,wC,0x3aa150016dbaa00,w0i,w06,w0,wD,wE,w63,wF,wZ,w11]⟩,⟨[r32,r29,rX,r8S,rj,r2,r1,rmJ,rr,r4,r9,rh,r0m,r2n,rm,r34,r0,r7N],[8,9964283240797184,0xf71797bae1dac,0xfb545fb6e6aca8,0xdc716cbf8a7150,0xe3f2f9d860ddb50,0x9934f72d611cc8,0x10f6378764be7efc,0x1645e235f8f55ca8,0x6a239d5e6a00800,0x3511ceaf3500400,0x74b8f7ad96aad0,8626059838903048,0x3933ee94454710,-0x26cc67a00ac1254,0x26e8528f3238f0,0x6ea032406746800,0x2202b069abc93e7]⟩,⟨[r32,r0K,rE,r7,rm,r0L,r18,r0k,rf,r3,r4,r9,rh,r0m,r2n,r34,r0,r7N],[3,w0g,w4g,w4h,w4i,w1r,w4j,wG,w4k,w4l,w0e,wu,we,wg,wm,w0,w0c,-94511058222571377]⟩]
theorem Qc:WidePrice73.allOkay73 18 C45=true:=by decide +kernel
abbrev C46:_L:=[⟨[r32,r0K,r0k,r3,r0L,rf,rm,r18,r7,rE,r4,r9,rh,r0m,r2n,r34,r0,r7N],[3,w0g,wG,w4l,w1r,w4k,w4i,w4j,w4h,w4g,w0e,wu,we,wg,wm,w0,w0c,-94511058222571377]⟩,⟨[r32,r1C,rp,r3,rH,rf,r18,rE,r0k,rm,rb,r2,r0c,r6D,r3S,r6L,r0q,r66],[3,w9K,w9S,w9O,w9L,w9R,w9Q,w9P,wG,w9T,w0c,w9M,we,wg,wm,w0,w9N,weu]⟩,⟨[r32,r13,rm,r2,r1Q,r3,r18,r0k,r7,r4,r9,r0c,r6D,r3S,rH,r6L,r0,r66],[3,w64,wev,wew,wex,wey,w7u,wG,wez,w0e,wu,we,wg,wm,w9U,w0,w0c,w7v]⟩,⟨[r32,r29,r0k,rX,rE,r18,r2,r40,rr,r4,r9,r0c,r6D,r3S,rm,r6L,r0,r66],[9,0x27d3454a629e80,0xac5b96130d4061,0x9ebf1e8205a280,0x5cef55ceee5ae80,0xc0c4e0f78819edc,78724341157778368,0x2597bddfba5a680,0x1a4d5b6f05f62c80,0x7768110a3740900,0x3bb408851ba0480,0x835016a349802a,w4m,0x405a6c66cdeff2,0xf3fe04362d13800,we,0x7c743888742f500,0x2610f36a6416d53]⟩,⟨[r32,r0K,r7,r0k,rm,r0L,r18,r3,rE,r4,r9,r0c,r6D,r3S,rf,r6L,r0,r66],[3,w0g,w4h,wG,w4i,w1r,w4j,w4l,w4g,w0e,wu,we,wg,wm,w4k,w0,w0c,w6c]⟩,⟨[r32,r0K,r3,r0k,r0L,rm,r18,r7,rE,r4,r9,r0c,r6D,r3S,rf,r6L,r0,r66],[3,w0g,w4l,wG,w1r,w4i,w4j,w4h,w4g,w0e,wu,we,wg,wm,w4k,w0,w0c,w6c]⟩,⟨[r32,r1C,rp,r3,rH,rf,r18,r0k,rm,rE,rb,r2,r0c,r6K,r3S,r6L,r0q,r80],[3,w9K,w9S,w9O,w9L,w9R,w9Q,wG,w9T,w9P,w0c,w9M,we,wg,wm,w0,w9N,weu]⟩,⟨[r32,r13,rm,r7,r1Q,r3,r18,r0k,r2,rH,r4,r9,r0c,r6K,r3S,r6L,r0,r80],[3,w64,wev,wez,wex,wey,w7u,wG,wew,w9U,w0e,wu,we,wg,wm,w0,w0c,w7v]⟩,⟨[r32,r29,rf,r0k,r5u,r2,r18,rH,rj,r4,r9,r0c,r6K,r3S,rm,r6L,r0,r80],[3,w64,0x2df28b560211e00,wG,0xdd5e5fbcd00200,0x1e0504b3b002bc0,w7u,92098524516784384,0xba9736e5280300,w0e,wu,we,wg,wm,-0x84c03c4d48bb00,w0,w0c,w7v]⟩,⟨[r32,r0K,rE,r3,rm,r0L,r18,r7,r0k,r4,r9,r0c,r6K,r3S,rf,r6L,r0,r80],[3,w0g,w4g,w4l,w4i,w1r,w4j,w4h,wG,w0e,wu,we,wg,wm,w4k,w0,w0c,w6c]⟩,⟨[r32,r0K,r7,r0k,r0L,r3,r18,rm,rE,r4,r9,r0c,r6K,r3S,rf,r6L,r0,r80],[3,w0g,w4h,wG,w1r,w4l,w4j,w4i,w4g,w0e,wu,we,wg,wm,w4k,w0,w0c,w6c]⟩,⟨[r32,rp,rm,r3,r0f,r7,rmK,ra,r2,rd,r5,rb,rg,r0c,r1N,r1j,r34,r0,r7O],[5,w1E,w6b,w24,-0x5fc11a7c5cb1fd,w68,w6a,w1D,w67,w1D,w0X,w1s,w3a,w12,w1Q,w1R,w1S,w69,-0x3a1fa9c9ea5a514]⟩,⟨[r32,rd,r2,rp,r0f,rm,r3,ra,r5,r7O,r7,rb,rg,rh,r1N,r1j,r34,r0,rmL],[5,w1D,w67,w1E,-0x5fc11a7c5cb1fd,w6b,w24,w1D,w0X,-0x3a1fa9c9ea5a514,w68,w1s,w3a,w12,w1Q,w1R,w1S,w69,w6a]⟩,⟨[r32,r1C,r0f,r0q,r2,rE,rH,rf,rb,r3,r7O,rp,r0c,r1N,r1j,r34,rm,ra8],[3,w9K,w6d,w9N,w9M,w9P,w9L,w9R,w0c,w9O,w9Q,w9S,we,wg,wm,w0,w9T,weu]⟩,⟨[r32,r13,r2,r0f,r3,rm,r1Q,r7O,r7,r4,r9,r0c,r1N,r1j,rH,r34,r0,ra8],[3,w64,wew,w6d,wey,wev,wex,w7u,wez,w0e,wu,we,wg,wm,w9U,w0,w0c,w7v]⟩,⟨[r32,r29,r0f,r7O,r5u,re,rf,rH,r2,r4,r9,r0c,r1N,r1j,rm,r34,r0,ra8],[3,w64,w6d,w7u,0xdd5e5fbcd00200,0xba9736e5280300,w9U,92098524516784384,0x1e0504b3b002bc0,w0e,wu,we,wg,wm,-0x84c03c4d48bb00,w0,w0c,w7v]⟩,⟨[r32,r0K,rE,r7,rm,rf,r0L,r0f,r7O,r3,r4,r9,r0c,r1N,r1j,r34,r0,ra8],[3,w0g,w4g,w4h,w4i,w4k,w1r,w6d,w4j,w4l,w0e,wu,we,wg,wm,w0,w0c,w6c]⟩,⟨[r32,r0K,r0f,r7O,r3,rm,r7,rf,r0L,rE,r4,r9,r0c,r1N,r1j,r34,r0,ra8],[3,w0g,w6d,w4j,w4l,w4i,w4h,w4k,w1r,w4g,w0e,wu,we,wg,wm,w0,w0c,w6c]⟩,⟨[r32,rp,r1Y,r3,rkH,r7,rm,ra,r2,rd,r5,rb,rg,r0c,r1N,r1j,r34,r0,r7d],[5,w1E,8984147429090815,w24,w6a,w68,w6b,w1D,w67,w1D,w0X,w1s,w3a,w12,w1Q,w1R,w1S,w69,-0x3820f93ca86bf15]⟩,⟨[r32,r5,r1Y,r2,rp,rX,rm,r3,ra,rf,r7d,ry,rd,rh,r1N,r1j,r34,r0,riz],[15,w2f,w23,0x4f961d022d177c0,weq,82333752460051712,-0x96f4a67f4b00f00,0xbb84ea11d801900,w3b,0xb7ddcff2ebf600,-0xa862ebb5f943d3f,w4c,w3b,w5j,w4d,w4e,w12,we1,0x1d7dc01d9cdf84b]⟩,⟨[r32,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,r1N,r1j,r34,r7,r7d],[1,w1j,0x66234f7396133,0x9c853eeb560cf8,0x4d221d5b5e9648,w0i,-0x4d221d5b5e9648,0x68db8ea22dc566,0x2ed88e9c16f0f6,wZ,0x2ed88e9c16f0f6,0xf958ab9a10dad8,w0v,w0,wD,wE,wF,0x5b20ffbfb56bb8,-0xbd7062504ea61]⟩,⟨[r32,rkI,r7d,r2,rE,rf,rm,r0q,r3,r0k,rH,rp,rb,r0c,r1N,r1j,r34,r0],[3,0x7b5e87a2a5e771,0x25b4c77640f44f4,85298595500036544,79745508907389696,0x3a17758f01dff00,0x29835f8a0007700,w0g,4850282097497600,wG,0x9f2d8904508300,w0i,wu,we,wg,wm,w0,w0W]⟩,⟨[r32,rp,rm,r3,rH,reP,rE,ra,r2,rd,r5,rb,rg,r0c,r1N,r1j,r34,r0,r0k],[7,0x2770fcd3f4b87b0,-0x165acce002b4488,0x629139ae98172b8,0x227bee6efd58e5a,0x7f909dc5b4110c,0x5b20ffbfb56bb8,92301691610764986,0x3ec83b8afa4ef10,92301691610764986,0x3df34f57441300,0x2e6f94d94e60380,0x1973ccc94169010,0x6621d8b7e3d576,7547802359040167,0x320d70c1bc9e2e,9582554102100434,0x325c971f0bfd780,0x67dba8200e823]⟩]
theorem Qn:WidePrice73.allOkay73 18 C46=true:=by decide +kernel
abbrev C47:_L:=[⟨[r32,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rpp,rm1,r5g,r6L,ra2,r0,r1l],[15,w9V,w9W,w3b,w3a,w9X,w5i,w3b,w9Y,w9Z,w2f,w24,w4c,0x180f7c997b1837a,w4d,w4e,w12,w5j,wa0,weA]⟩,⟨[r32,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh9,rpq,r1l,r2o,r34,r0,res],[15,w9V,w9W,w3b,w3a,w9X,w5i,w3b,w9Y,w9Z,w2f,w24,w4c,w4d,w9X,weA,w4e,w12,wa0,w5j]⟩,⟨[r32,rq,r3,rd,rX,rxr,r1,ra,rf,r2,r5,rp,rb,r1l,r10,r2o,r34,ra2,r0,raX],[15,w9V,w9W,w3b,w3a,0x180f7c997b1837a,w5i,w3b,w9Y,w9Z,w2f,w24,w4c,weA,w9X,w4e,w12,w5j,wa0,w4d]⟩,⟨[r32,rq,rx,rd,r0b,r10,r18,ra,rf,r2,r5,rp,rb,rdo,r0k,rgL,r8,ra2,r0,raX],[1,0x45c9e07be2589c,0x459b6f09e03a18,wa1,0x2531c7387200c8,w0,5438218550392364,wa1,79343687266745112,0x1c92d8a369d88f0,w0v,0x3a5c7bd6cb5568,w06,wF,wC,wE,0x59176f432c38f8,w0,w1j,wD]⟩]
theorem Q09:WidePrice73.allOkay73 19 C47=true:=by decide +kernel
abbrev C48:_L:=[⟨[r32,rd,rq,r2,rT,rf,ra,r0k,r5,ri,rb,rm2,rsU,rjR,r8E,r5Y,r3,row,r1I,r0,r5H],[3,wf,w4f,w65,91527115773669323,w5k,wf,wG,w0g,w0e,wu,wm,79206689070968765,wg,we,w4m,wf,w0,w5m,w0W,0x4c785a3bffa818]⟩,⟨[r32,rd,r2v,r2,rq,ra,r3,rf,r5,r1n,rb,r0f,rhN,r0Z,rjS,r1I,rhO,rT,r0,r5H],[3,wf,we,weB,w4f,wf,weC,weD,w0g,wu,wu,w6d,wm,weE,wg,w4m,w0,w5m,w0W,0x4c785a3bffa818]⟩,⟨[r32,rd,r2v,r2,r1Y,ra,r3,rf,r5,r1n,rb,rq,rhN,r0Z,rjS,r1I,rhO,rT,r0,r7d],[3,wf,we,weB,wC,wf,weC,weD,w0g,wu,wu,w4f,wm,weE,wg,w4m,w0,w5m,w0W,-0x3951bb5653847f]⟩,⟨[r32,rd,r2v,r2,reP,ra,r3,rf,r5,r1n,rb,rq,rhN,r0Z,rjS,r1I,rhO,rT,r0,rwp],[3,wf,we,weB,wG,wf,weC,weD,w0g,wu,wu,w4f,wm,weE,wg,w4m,w0,w5m,w0W,5352961806646605]⟩]
theorem Q0a:WidePrice73.allOkay73 20 C48=true:=by decide +kernel
abbrev C49:_L:=[⟨[r32,rq,r3,rd,rX,r10,r2,ra,rf,r0k,r5,rp,rb,rox,rh,roy,ra2,rb7,rxs,r6b,r0,r5H],[15,w9V,w9W,w3b,w3a,0xd8edbb144b2637,w9Z,w3b,w9Y,w5i,w2f,w24,w4c,w4e,542150788864527,w4d,0xd8edbb144b2637,0xac62203cdd130d,w12,0xd682beac03ca7c,wa0,0xae5efd5dbf0ef3c]⟩,⟨[r32,r0k,rq,rT,r2g,r1D,rd,ra,r3,rf,r8,rb,rew,r2,r5,rjT,rDD,r0g,rhO,r5r,r0,r5H],[3,wG,80664259201046316,w4m,0x866a04845dd468,we,wa2,wa2,0xcdf6514dae71e0,0x1aedf5ee8cd9120,0x9e52ac5517bbd6,wu,wg,0x2cc302796946aa6,w0g,we,wm,w0i,w0,w5m,w0W,0x1a729997d317d80]⟩,⟨[r32,r0k,rq,rT,r2g,r1D,rd,ra,r3,rf,r8,rb,rhN,r2,rjT,r5,roy,r0g,rhO,r5r,r0,r5H],[3,wG,74340091807138340,w5m,0x64b65291d874dc,we,wa3,wa3,0xa106b95fa747d0,0x1dbcef6d6d4bb30,0xc5a451455e00a4,wu,wm,0x309f9987dde447c,we,w0g,wg,w0i,w0,w4m,w0W,0x18575e78aac1df4]⟩,⟨[r32,r0k,rq,rT,r0b,r1D,rd,ra,rx,rf,r8,rb,rhN,r2,r5,roy,r7e,r0g,rhO,rjT,r0,r5H],[1,wC,0x45c9e07be2589c,0xe4cfba51151c4,0x2531c7387200c8,w0,wa1,wa1,0x459b6f09e03a18,79343687266745112,0x258173aca7d72a,w06,wE,0x195978ea0192722,w0v,wD,wg,0x3a5c7bd6cb5568,wF,w0,w1j,0x53d9ef40208d70]⟩,⟨[r32,r0k,rq,r2,rT,r2g,r1D,rd,ra,r3,rf,rb,r5,rjT,roy,rox,r5r,r0g,row,r8E,r0,r5H],[21,0x1922b08d71eeb8d,0xa4f54b50e9c118c,0xcc7c3ad7609d858,0x3da2aa25eb41e,0x762d6299d1f35dc,0x25adc040fb88158,0x8ff6e0d552fccf4,0x8ff6e0d552fccf4,0xa94519bc882fbd0,0x6d58635b4e11930,0x8b4ebe8beb20a80,0xb9d9ee05cc3900,85158685341174852,0x50720f0b5619f5,0x9628524535da8a,0xf1562d22024ddf,0x5cdf29b29cc0700,0x6621d8b7e3d576,0x3da2aa25eb41e,0x9715c55d23f8680,0xf48133c6ae8d584]⟩,⟨[r32,r0k,rq,rX,r10,rd,ra,r3,rf,r8,rb,rjR,r2,r5,ra2,rm2,rp,rxt,r5Y,r0,r5H],[3,wG,80664259201046316,0x866a04845dd468,0x56ac4fd04c755a,wa2,wa2,0xcdf6514dae71e0,0x1aedf5ee8cd9120,0x9e52ac5517bbd6,wu,wg,0x2cc302796946aa6,w0g,we,wm,w0i,w0,w4m,w0W,0x1a729997d317d80]⟩,⟨[r32,r0k,rq,rX,r10,rd,ra,r3,rf,r8,rb,rox,r2,ra2,r5,rjS,rp,rxt,r5Y,r0,r5H],[3,wG,74340091807138340,0x64b65291d874dc,0x4e3f6353ab1d77,wa3,wa3,0xa106b95fa747d0,0x1dbcef6d6d4bb30,0xc5a451455e00a4,wu,wm,0x309f9987dde447c,we,w0g,wg,w0i,w0,w5m,w0W,0x18575e78aac1df4]⟩]
theorem QT:WidePrice73.allOkay73 21 C49=true:=by decide +kernel
abbrev C50:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[rqr,rqs],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem QG:WidePrice73.allOkay73 1 C50=true:=by decide +kernel
abbrev C51:_L:=[⟨[r76,ra,r1o],[1,2,1]⟩,⟨[r1o,ra,r76],[1,2,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r24,rfu,rbm],[1,1,1]⟩]
theorem Q01:WidePrice73.allOkay73 2 C51=true:=by decide +kernel
abbrev C52:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rg4,rho],[-1,1]⟩,⟨[r0s,r7h],[1,-1]⟩,⟨[r0s,r9R],[1,1]⟩,⟨[r99,r0s],[-1,1]⟩,⟨[r99,r7h],[1,-1]⟩,⟨[r99,r9R],[1,1]⟩,⟨[r0s,rbL],[1,1]⟩,⟨[r8B,rbL],[1,1]⟩,⟨[r0s,r9a],[1,1]⟩,⟨[r8B,r9a],[1,1]⟩,⟨[r7h,r9a],[1,1]⟩,⟨[r0s,r9b],[1,1]⟩,⟨[r8B,r9b],[1,1]⟩,⟨[r7h,r9b],[1,1]⟩]
theorem Qp:WidePrice73.allOkay73 3 C52=true:=by decide +kernel
abbrev C53:_L:=[⟨[reB,rvx,rdW,rvy,r9S,rvz],[4,8,-4,4,8,1]⟩]
theorem Q0x:WidePrice73.allOkay73 5 C53=true:=by decide +kernel
abbrev C54:_L:=[⟨[rhA,rqt,r4w,rqu,r47,rfe,rqv],[10,1,10,2,-6,12,-6]⟩,⟨[r75,r95,rvp,rch,rfe,rfS,rvq],[10,-6,10,2,12,-6,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q0e:WidePrice73.allOkay73 6 C54=true:=by decide +kernel
abbrev C55:_L:=[⟨[r1o,ra,rgQ,rfz,rgR,r47,rgS,rnt],[22,2,17,62,1,-62,2,-4]⟩,⟨[r2,r27,rfA,rl7,rfB,rg5,rfC,rg],[3,3,1,9,1,6,-1,5]⟩,⟨[r44,r47,r0w,rhX,rcq,rc5,rne,rj],[-1,-5,-1,1,2,1,3,3]⟩]
theorem Q0l:WidePrice73.allOkay73 7 C55=true:=by decide +kernel
abbrev C56:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rhp],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rhq,r9B],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rhr,r3,r6o,r6w,r6x,rbM],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2,r4D,rg,r1r,rqw,rfv,r9B,ra7,rnZ],[2,-6,14,6,10,2,12,6,1]⟩,⟨[r2,r4D,r1r,rqw,r9B,r48,rbo,r3,rnZ],[2,-6,6,10,12,6,2,14,1]⟩,⟨[r44,r8,rc5,r7,rbp,r3,rcq,riR,riS],[-4,56,24,4,8,8,8,20,-1]⟩,⟨[r44,r8,rc5,r7,r3,rcq,riR,rbp,riS],[-4,56,24,4,8,8,20,8,-1]⟩,⟨[rb2,rU,rl8,r54,rc1,riT,rcE,rnh],[4,6,8,14,6,12,12,-3]⟩]
theorem QK:WidePrice73.allOkay73 8 C56=true:=by decide +kernel
abbrev C57:_L:=[⟨[rlc,r8f,r4w,rg,r8,rd4,r2O,r9S,ra7,rek],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[rlu,r8f,rd4,r8,rlv,r2O,rek,r9S,rg,rlw],[6,-6,2,6,16,2,1,12,14,6]⟩,⟨[r2m,r2,riK,rhF,r7,rg5,rc6,rvA,rU,rvB],[8,56,24,20,8,8,4,-4,24,-1]⟩,⟨[rg3,r4w,rfF,r1r,rDE,r8,rc6,rDF,rDG,rDH],[12,10,6,14,2,2,6,-6,10,1]⟩,⟨[r44,r54,r7,rlz,r2O,rcq,ra7,rvC,rg,rvD],[-6,10,6,2,2,12,6,10,14,1]⟩,⟨[rlu,r8f,rd4,r8,r2O,rek,r9S,rg,rlv,rlw],[6,-6,2,6,2,1,12,14,16,6]⟩,⟨[r2m,rap,rvr,r7,r2,r27,rnx,rvs,rvt,rvu],[2,6,10,2,14,6,12,-6,10,1]⟩,⟨[rDI,rld,rnv,rDJ,rhj,rDK,rbM,r7,r8,rvv],[6,2,-6,16,6,6,12,14,2,1]⟩,⟨[r2,r4D,rg,rcf,rtX,rtY,rtZ,r9B,rni,ru0],[2,-6,14,6,6,2,6,12,16,1]⟩,⟨[r9N,rey,rez,r1,riU,ra3,r43,rnj,rnk,rnl],[1,25,42,42,50,15,20,2,5,-10]⟩]
theorem QJ:WidePrice73.allOkay73 9 C57=true:=by decide +kernel
abbrev C58:_L:=[⟨[r3U,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1b,r0],[1,w4n,wM,w1f,wa,w3c,w0k,wP,w4o,w7,wb,wc,wd,ww]⟩,⟨[r3U,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w4n,wM,w1f,wa,w3c,w0k,ww,w2v,w7,wb,wc,wd,wP]⟩,⟨[r3U,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1F,r0],[1,w4n,wM,w1f,wa,w3c,w0k,wP,w4o,w7,wb,wc,wd,ww]⟩,⟨[r3U,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1F],[1,w4n,wM,w1f,wa,w3c,w0k,ww,w2v,wP,w7,wb,wc,wd]⟩,⟨[r3U,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,r5B,r1b,r0],[1,w4n,wM,w1f,wa,w3c,w0k,wP,w4o,w7,wb,wc,wd,ww]⟩,⟨[r3U,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r5B,r1b],[1,w4n,wM,w1f,wa,w3c,w0k,ww,w2v,wP,w7,wb,wc,wd]⟩,⟨[r3U,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,r5B,r1F,r0],[1,w4n,wM,w1f,wa,w3c,w0k,wP,w4o,w7,wb,wc,wd,ww]⟩,⟨[r3U,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r5B,r1F],[1,w4n,wM,w1f,wa,w3c,w0k,ww,w2v,wP,w7,wb,wc,wd]⟩,⟨[r3U,ru,rk,rc,r1,ri,re,r6,rb,r1e,r0o,r1B,r5B,r0e,r0,rV],[1,w6e,w6e,w2h,wa,weF,weG,weH,weI,w6f,w7,wb,wc,wd,wa4,wkf]⟩,⟨[r3U,ru,rk,rc,r1,ri,re,r6,rb,r1e,r0o,r1B,r5B,r1F,r0,rV],[1,w6e,w6e,w2h,wa,weF,weG,weH,weI,w6f,w7,wb,wc,wd,wa4,wkf]⟩,⟨[r3U,r1e,ru,rc,r1,ri,re,r6,rb,r0o,rqx,r60,rk,r3D,r0,r6p],[1,w6f,w6e,w2h,wa,weF,weG,weH,weI,w7,wb,wc,w6e,wd,wa4,0x29ba6e79e7893632ef56b0]⟩,⟨[r3U,r0b,rk,r0n,r1,r2,r5,ri,rb,r0o,r1V,r0u,r0J,r3D,r0,r7i],[3,wM,w7w,w2w,w0p,w6g,w0w,w7x,w0q,w07,wW,w08,w7y,w09,w0q,wa5]⟩,⟨[r3U,rk,r0n,r1,r2,r5,ri,rb,r0b,r0o,r1V,r0u,r0J,r1F,r0,r7i],[3,w7w,w2w,w0p,w6g,w0w,w7x,w0q,wM,w07,wW,w08,w7y,w09,w0q,wa5]⟩,⟨[r3U,rk,r0n,r1,r2,r5,ri,rb,r0b,r0o,r1V,r5B,r0J,r3D,r0,r7i],[3,w7w,w2w,w0p,w6g,w0w,w7x,w0q,wM,w07,wW,w08,w7y,w09,w0q,wa5]⟩,⟨[r3U,rk,r0n,r1,r2,r5,ri,rb,r0b,r0o,r1V,r5B,r0J,r1F,r0,r7i],[3,w7w,w2w,w0p,w6g,w0w,w7x,w0q,wM,w07,wW,w08,w7y,w09,w0q,wa5]⟩,⟨[r3U,r0b,rk,r0n,r1,r2,r5,ri,rb,r0o,r1V,rqy,r0J,rqz,r0,r8s],[3,wM,w7w,w2w,w0p,w6g,w0w,w7x,w0q,w07,wW,w08,w7y,w09,w0q,0x8bce607e328acf06512b00]⟩]
theorem Qx:WidePrice73.allOkay73 16 C58=true:=by decide +kernel
abbrev C59:_L:=[⟨[r3U,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0o,r1B,r0Y,r0e,r20,rV],[3,weJ,weK,weL,weM,weN,w0p,weO,weP,w0H,weQ,w07,wW,w08,w09,weR,weS]⟩,⟨[r3U,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0o,r1B,r0Y,r2,r0e,r0,rV],[1,w6f,w25,w25,w2h,w25,wa,w25,weT,weU,w7,wb,wc,weV,wd,ww,weW]⟩,⟨[r3U,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[1,w1k,0xb05571f761c99bd2872400,w6h,0xa5e82a8f11a2d66af75c00,wa,0x851163fda2a4e197892000,0x157253fde00b36c7090000,wP,0xa6426346802f78f1f76400,w7,wb,wc,w17,wd,ww,w0N]⟩,⟨[r3U,r1x,r6,re,r1,ru,r8,r3,r4,r9,r0o,r1B,r0Y,rn,r0e,r0,rV],[1,w1k,weX,w17,wa,weY,w2h,0xb731495704b92d0c8c9000,w2i,w1W,w7,wb,wc,w14,wd,ww,w0N]⟩,⟨[r3U,r7K,r6,re,r1,r4,rn,r1a,rc,rg,r0o,r1B,r0Y,r3,r0e,r0,rV],[15,0x14066b54403d144a39d800,0x82e972cd993f7af95890400,0x32100c52a098b2b9909c000,w3z,w4p,0x3be9bb293d1c5ebdf058000,0x23c91caba10fc11e063800,0x820694c735d9d1625dafc00,0x554b30f0ac861ffcd5e9c00,w3d,w2M,w3e,0x4f9d18d67623b6c6afd0000,w3f,w3A,w6i]⟩,⟨[r3U,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,r0o,r1B,r0Y,re,r0e,r0,rV],[1,w1k,wa6,w6j,wa7,w6h,wa,w6k,0xa76e97ffa3e68038c03000,wa8,w7,wb,wc,w17,wd,ww,w0N]⟩,⟨[r3U,r1k,re,r6,rg,r1,r3,r7,rc,r4,r0o,r1B,r0Y,rn,r0e,r0,rV],[1,wa9,w17,w4q,w2h,wa,0x7c0611c6d838f6aec74000,w17,w5n,wP,w7,wb,wc,waa,wd,ww,w0N]⟩,⟨[r3U,r1y,re,rn,r6,r7,r1,r3,rg,r4,r0o,r1B,r0Y,rc,r0e,r0,rV],[1,wab,w17,wac,wad,0x81b5b46d577180a203e000,wa,weZ,w2h,wP,w7,wb,wc,w5n,wd,ww,w0N]⟩,⟨[r3U,r00,r8,r3,r6,r1,rc,r1v,r4,r7,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,wf0,wkg,0x38e2a22eeadd419b8452600,0x5006880d4c4f67446286c00,w1t,wf1,wf2,w0P,0xb1af0ba7b8db3d87ff4c00,w1u,w1l,w1m,wf3,w1n,w2N,w5o]⟩,⟨[r3U,r00,r1K,r3,r8,r1,rc,r6,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,wf0,wf2,0x1a810c30c14ba3fb6886000,wkh,w1t,wf4,wf5,w0P,wf6,w1u,w1l,w1m,wf3,w1n,w2N,w5o]⟩,⟨[r3U,r00,r1p,r3,r8,r1,rc,r6,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,0xbfb8bd50c38dfbf967800,wki,0x186f5f0e02fabe571634800,0x15ae2909a54a98cdaee6000,w1t,wf4,wf5,w0P,wf6,w1u,w1l,w1m,0xa0d975f010541ad4c38000,w1n,w2N,w5o]⟩,⟨[r3U,r1w,r8,r3,r6,r1,rc,r00,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[65,0x1a7bdb5650d8483750e000,0x153c7054a35a2e06ae298000,0x164f7ad4a46bcb59e3cb7000,0x240dd6a46593f4eb0f987c00,wf7,0x296557bf18423d4c3d58a400,wf8,wf9,0x237626d37768272d01e16400,wfa,wfb,wfc,0xddba71cbc32bce0b04da000,wfd,wfe,wff]⟩,⟨[r3U,r1t,r8,r00,r3,r1,rc,r6,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[35,wki,0xc124a5fa635c1e7636a8000,wkj,0xb563fb0fcc6fb0973707000,0x16643505c5cd27963106ba3,0x152d0d191cbd07d0923eec00,0x14871f929d2c75afaae07400,0xcb79f52a3abd74b6bee5000,0x10ddd09b38436c8ea85cac00,0x1bbe7173d549bf570b30b1a,0x2df95aec48b0ea7b43027e,0x133ba162e947031cf306b76,0x6fc0aa4fe576bc9383e6000,0x92fd7c95dfa8cefbd4455e,0x196f3ea54757ae96d7dca000,-0x7669258e29c89c85a723a10]⟩,⟨[r3U,r1x,r6,r3,r8,r1,r9,rn,r4,r7,r0o,r1B,r0Y,re,r0e,r0,rV],[1,w1k,wkk,0xdedeba01862508f4143c00,w2h,wa,w1W,w14,w2i,wkl,w7,wb,wc,w17,wd,ww,w0N]⟩,⟨[r3U,rn,r1a,r6,r1,rc,re,r3,r4,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,w14,w1k,w4q,wa,wkm,w17,0x47923957421f823c0c7000,wkn,wko,w7,wb,wc,wkp,wd,ww,w0N]⟩,⟨[r3U,r3u,r3,r00,r1,rc,r8,r6,r4,r7,r0o,r1B,r0Y,re,r0e,r0,rV],[1,wkq,0x53879900d26c19c5ea1600,wkq,wa,w1W,0x37ff3afee0d3fbbeb61200,w4q,wP,wkr,w7,wb,wc,w6j,wd,ww,w0N]⟩,⟨[r3U,r1k,r6,r3,re,r1,rc,rn,r4,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,wa9,w4q,wfg,w17,wa,wkm,waa,wkn,wko,w7,wb,wc,wkp,wd,ww,w0N]⟩,⟨[r3U,r1y,r6,rn,r3,r1,rc,re,r4,r9,r0o,r1B,r0Y,r8,r0e,r0,rV],[1,wab,wad,wac,wfg,wa,wks,w17,wkt,wku,w7,wb,wc,wkv,wd,ww,w0N]⟩,⟨[r3U,r00,r2N,r6,rx,r1,rr,rj,r4,r9,r0o,r1B,r0Y,r2,r0e,r0,rV],[1,w1k,w7z,wae,w1f,wa,0x209a516a58a3f0bd1834800,w6h,w2i,w1W,w7,wb,wc,0x69ef6d59436120dd438000,wd,ww,w0N]⟩,⟨[r3U,r00,r0j,rk,r6,r1,r2,re,r4,r9,r0o,r1B,r0Y,r0r,r0e,r0,rV],[1,w1k,0x199a6a0a7c8971454172400,0xf23808a824b0941b56f400,wae,wa,0x2739483fecda02caec6c800,0x1176d0dfd658e77b62c5400,w2i,w1W,w7,wb,wc,w7z,wd,ww,w0N]⟩,⟨[r3U,r2y,re,rc,r0S,r1,r6,r4,r9,r0o,r1B,r0Y,r7,r0e,r0,rV],[1,w1k,w17,wa7,w6h,wa,w6k,wa8,wa6,w7,wb,wc,w6j,wd,ww,w0N]⟩,⟨[r3U,r02,r4,r3,rc,r1,ru,r1v,r6,r8,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,0x2ae4a7fbc0166d8e12000,w0P,0x3c8c49e8c35b3938ca36000,wf1,w1t,0xa94440cbe497ac2e616600,wkw,0x4c25fe3fe4096d9faf40600,wkg,w1u,w1l,w1m,0x175b17997acb79153b9a000,w1n,w2N,w5o]⟩,⟨[r3U,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r0o,r1B,r0Y,r6,r0e,r0,rV],[1,w14,w1k,w17,wkl,wa,0x12ef8675287195a1cfb9c00,w2h,w2i,w1W,w7,wb,wc,wkk,wd,ww,w0N]⟩,⟨[r3U,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[5,wf2,wf5,wf0,w0H,w1t,wkh,wf4,w0P,wf6,w1u,w1l,w1m,wf3,w1n,w2N,w5o]⟩,⟨[r3U,r1a,r6,r8,r3,r1,rn,rc,r4,r7,r0o,r1B,r0Y,re,r0e,r0,rV],[1,w1k,w4q,wkx,wky,wa,w14,w1W,wP,wkz,w7,wb,wc,w17,wd,ww,w0N]⟩,⟨[r3U,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[1,0x103c5f6b0508635187000,0x2b4ba91d62c108d968000,0x37702201e23e88bb540c00,0x45f3f1ae1dcf1315f30000,wa,0xdc196ae5ce9f3cad1dfc00,w5n,0x63ea66e8aa0f90d5234800,w2i,w1W,w7,wb,wc,wd,ww,w0N]⟩,⟨[r3U,r1w,r8,r3,r6,r1,rc,r02,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[125,0x3fb0e0ab91b62bd2264000,0x2dd2bdc8f1b61c9c75bb0000,0x3360e6ff3f19252ada7e7000,0x44567aa2c9f368e265000c00,0x4ff82b149ddcb1f3d3aa4fd,0x509ab7303bbc32c307949400,wf8,0x2d6b390291aedc568177b000,0x4630678e4e90b1689cfbd400,0x6315de548c076236ded27a6,0xa431694bdf0a20dccabfc2,0x44b064f38a46c1f9ad17fca,0x23df1aae22f1a5c39fc10000,0x20cf70617435ae33a3f40e2,0x5ad67205235db8ad02ef6000,-0x1a6e53cfbb9cc7826797f3f0]⟩,⟨[r3U,r1k,r8,r3,re,r1,r6,rn,rr,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[1,wa9,w5n,wkA,w17,wa,w4q,waa,wkB,w2i,w1W,w7,wb,wc,wd,ww,w0N]⟩,⟨[r3U,r1t,r8,r3,rc,r1,r02,r6,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[65,wkw,0x19d1834f21ec641653890000,0x19def5c64a1da7f1eec9f000,0x2753aa9c59f157a7eb072400,wf7,wkj,0x261f83c723e4da8f61e9fc00,wf9,0x1f52cc8dfac65be45d3e6400,wfa,wfb,wfc,0x125ac8fb06d90af3b30d8000,wfd,wfe,wff]⟩,⟨[r3U,r1y,r8,rn,r3,r1,r6,re,rc,r4,r9,r0o,r1B,r0Y,r0e,r0,rV],[1,wab,wkv,wac,wfg,wa,wad,w17,wks,wkt,wku,w7,wb,wc,wd,ww,w0N]⟩,⟨[r3U,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,r0o,r1B,r0Y,r0r,r0e,r0,rV],[15,wkC,0xad74849944a5d0c52aad800,0x7cc98521d5bf5845a295700,wkD,w3z,0x12c94aeddfec482f2c2a1280,wkE,0x120bd4f37314fc5472e41700,w4p,w3d,w2M,w3e,0xddd73ad28c7381ec3825d00,w3f,w3A,w6i]⟩,⟨[r3U,r02,r1K,r0j,rk,r1,r2,r3,ri,r4,r0o,r1B,r0Y,r0r,r0e,r0,rV],[5,0xc10a213370e697253cfc0,wkF,0xa3d2325cb6cd46405481100,0x8464b64a2a89ed8db28cc00,w1t,0xb3506c2b91cafa8ceffb800,0x3519beccb186e19962c8240,0x3a40a834950f2b97f727400,w0P,w1u,w1l,w1m,0x406956beb5246474915ae80,w1n,w2N,w5o]⟩]
theorem Q6:WidePrice73.allOkay73 17 C59=true:=by decide +kernel
abbrev C60:_L:=[⟨[r3U,r02,r1p,rk,r0j,r1,r2,re,ri,r4,r0o,r1B,r0Y,r0r,r0e,r0,rV],[15,wkC,wkE,wkD,wkG,w3z,0x219f14482b560efa6cff2800,0xa56e7ef4075f24a18dcaa80,wkH,w4p,w3d,w2M,w3e,wkI,w3f,w3A,w6i]⟩,⟨[r3U,r1w,r0j,rk,re,r1,r2,r02,ri,r4,r0o,r1B,r0Y,r0r,r0e,r0,rV],[15,0x344f04bb4b0442d8b7020,wkG,0xe9caba19c92ccea40101ac0,0xa36368c4b670fa0516a4940,w3z,0x215db182413849a6de1a6580,0x2431e639a52b3c56fb6f40,wkH,w4p,w3d,w2M,w3e,wkI,w3f,w3A,w6i]⟩,⟨[r3U,r1t,r0j,rk,r2,r1,r02,re,ri,r4,r0o,r1B,r0Y,r0r,r0e,r0,rV],[65,wkF,0x8498035f804b3e6d26df5800,0x400ad4ed1325d1b92a789b00,0x91b157e36674eb9282fc5800,wf7,0xa3621b91351be329586d00,0x2b86ff2f2f6a3f49f699c100,0x2f5488aab91c536b78cfe400,wf9,wfa,wfb,wfc,0x341433b5090fcc4b27351a00,wfd,wfe,wff]⟩,⟨[r3U,r09,r4,r3,rc,r1,r6,r1v,r8,ru,r0o,r1B,r0Y,rK,r0e,r0,rV],[15,wkJ,w4p,0xac6dbda333ccda20d8c4000,0x5760fc4edf96c163f2bae00,w3z,0xe2c50c2fd69b6897810d200,wfh,0x6f71c1c5ba27c6486a06e00,0x1ab60076ba59cf720c27200,w3d,w2M,w3e,wkK,w3f,w3A,w6i]⟩,⟨[r3U,r09,r1K,r3,r8,r1,rc,r6,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[15,wkJ,wfh,0x57e3cd616f674d57f916000,0x6df9c77bddb5117780f4000,w3z,0x9134ec19e9a27ebac641c00,0x8cc321a435c326fdb84c400,w4p,0x73a7df9614177aada70dc00,w3d,w2M,w3e,wkK,w3f,w3A,w6i]⟩,⟨[r3U,r1a,r3,r8,rn,r1,rc,r6,r4,r7,r0o,r1B,r0Y,re,r0e,r0,rV],[1,w1k,wky,wkx,w14,wa,w1W,w4q,wP,wkz,w7,wb,wc,w17,wd,ww,w0N]⟩,⟨[r3U,r09,r1p,rr,r8,r1,r6,re,r4,r9,r0o,r1B,r0Y,r3,r0e,r0,rV],[5,0x594c0ccc9bae224066800,0xd05c1ddd6b40fa9644800,0x15b5e0400031f310d5ec800,0x22ff84df4c847d5731cb400,w1t,0x47f3bc0ab78d665c05bcc00,0x19080629504c595cc84e000,0x3a31c044e534ef9cf246a00,wf1,w1u,w1l,w1m,0x131186e095bdf165cc44400,w1n,w2N,w5o]⟩,⟨[r3U,r1w,r6,r3,r8,r1,rc,r09,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[95,wfh,0x343228a397c3aee6ba4c4400,0x24d830e9f1c278425f24f000,0x280274f39f93710c44640000,0x3cc6d90fab2cd929f2c91df,0x3d000777a9ff3807a2769c00,wf8,0x2284b07297addaa824f49000,0x34d34730e2fc6c4acf6e9c00,0x4b4e0f5ef9c82bec42f1e22,0x7cc9648157970ebc482b56,0x343423c3549c2d056f123ae,0x1db987510f5aaa1e2ddca000,0x18ef92d96ccca31d01b97b6,0x450960e52f5bb55049e92000,-0x141668a81df2084463360b50]⟩,⟨[r3U,r1k,re,rr,r8,r1,r6,rn,r4,r9,r0o,r1B,r0Y,r3,r0e,r0,rV],[1,wa9,w17,wkB,w5n,wa,w4q,waa,w2i,w1W,w7,wb,wc,wkA,wd,ww,w0N]⟩,⟨[r3U,r1t,rc,r3,r8,r1,r09,r6,r4,rg,r0o,r1B,r0Y,rK,r0e,r0,rV],[25,0x5a2cbc01e28e740977200,0xf202ded5dab97de1f518400,0x94d4d5dd1b928bed88e9800,0xb74af723c6d87271d6ec000,0xffe6f041f9289fd90bba99,0x19630053b83fe1fbfc1800,0xea9a8d67044540fc3329c00,0x91571cd50562c114d17f000,0xc0c274a4cc2721cc166c400,0x13d12c774f34ad3e2c907ee,0x20d6aea8c63539c5c2265a,0xdbce0fd820e26cb8904cc2,0x7d281ece917dbecfe986000,0x68fe346b0d7893d8730cfa,0x122ae39aa0ac58229a2fe000,-0x54943f658b8f4b3ae519730]⟩,⟨[r3U,r1y,r6,r3,r8,r1,rn,re,r4,r9,r0o,r1B,r0Y,rr,r0e,r0,rV],[1,wab,wad,0x24d59f5741cf96ede95c00,w5n,wa,wac,w17,w2i,w1W,w7,wb,wc,0x5e47378e2bde6e58d46800,wd,ww,w0N]⟩,⟨[r3U,r09,r1e,rk,r0j,re,r1,r2,r9,r4,r0o,r1B,r0Y,r0r,r0e,r0,rV],[15,wfi,wfj,0x10e4c3f2c1e2e22312af9fc0,0x218b4f6de32ddde2db7ce400,0x12da3dc50209d293fd222040,w3z,0x2b2fdddfdc5f74985c10f600,0x58cb6c40708a5a51bfe2100,0xb5a970868460cb7bd897d00,w3d,w2M,w3e,wfk,w3f,w3A,wfl]⟩,⟨[r3U,ru,r7,r12,r8,r1,r6,re,rb,rc,r14,r0o,r1B,r0Y,r1F,r20,rV],[3,weK,weL,weM,weN,w0p,weO,weP,w0H,weQ,weJ,w07,wW,w08,w09,weR,weS]⟩,⟨[r3U,rn,rk,rc,re,r1,r1H,r4,r9,r1e,r0o,r1B,r0Y,r2,r1F,r0,rV],[1,w25,w25,w2h,w25,wa,w25,weT,weU,w6f,w7,wb,wc,weV,wd,ww,weW]⟩,⟨[r3U,r6,r3,re,r1,ru,r8,r4,r9,r2x,r0o,r1B,r0Y,rn,r1F,r0,rV],[1,weX,wkL,w17,wa,weY,w2h,w2i,w1W,w1k,w7,wb,wc,w14,wd,ww,w0N]⟩,⟨[r3U,rc,rk,r6,r1,r2,r4,rg,r3,r00,r0o,r1B,r0Y,rn,r1F,r0,rV],[1,w1f,weZ,wae,wa,wkM,wP,w1f,wP,w1k,w7,wb,wc,w7z,wd,ww,w0N]⟩,⟨[r3U,re,rc,r0S,r1,r6,r4,r9,r2y,r0o,r1B,r0Y,r7,r1F,r0,rV],[1,w17,wa7,w6h,wa,w6k,wa8,wa6,w1k,w7,wb,wc,w6j,wd,ww,w0N]⟩,⟨[r3U,r1e,rk,rc,r4,r1,rn,ri,r3,r02,r0o,r1B,r0Y,r2,r1F,r0,rV],[75,wkN,wkO,wkP,wkQ,wkR,wkS,wkT,wkU,wkV,wkW,wkX,wkY,wkZ,wl0,wl1,wl2]⟩,⟨[r3U,r1e,rk,rc,r4,r1,rn,rg,r3,r09,r0o,r1B,r0Y,r2,r1F,r0,rV],[15,wfj,wl3,wl4,wl5,w3z,wfk,wl6,wl7,wfi,w3d,w2M,w3e,wl8,w3f,w3A,wfl]⟩,⟨[r3U,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0o,r9d,r60,r3D,r20,r3j],[3,weJ,weK,weL,weM,weN,w0p,weO,weP,w0H,weQ,w07,wW,w08,w09,weR,weS]⟩,⟨[r3U,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0o,r9d,r60,r2,r3D,r0,r3j],[1,w6f,w25,w25,w2h,w25,wa,w25,weT,weU,w7,wb,wc,weV,wd,ww,weW]⟩,⟨[r3U,r2x,r6,r3,re,r1,ru,r8,r4,r9,r0o,r9d,r60,rn,r3D,r0,r3j],[1,w1k,weX,wkL,w17,wa,weY,w2h,w2i,w1W,w7,wb,wc,w14,wd,ww,w0N]⟩,⟨[r3U,r00,rc,rk,r6,r1,r2,r4,rg,r3,r0o,r9d,r60,rn,r3D,r0,r3j],[1,w1k,w1f,weZ,wae,wa,wkM,wP,w1f,wP,w7,wb,wc,w7z,wd,ww,w0N]⟩,⟨[r3U,r2y,re,rc,r0S,r1,r6,r4,r9,r0o,r9d,r60,r7,r3D,r0,r3j],[1,w1k,w17,wa7,w6h,wa,w6k,wa8,wa6,w7,wb,wc,w6j,wd,ww,w0N]⟩,⟨[r3U,r02,r1e,rk,rc,r4,r1,rn,ri,r3,r0o,r9d,r60,r2,r3D,r0,r3j],[75,wkV,wkN,wkO,wkP,wkQ,wkR,wkS,wkT,wkU,wkW,wkX,wkY,wkZ,wl0,wl1,wl2]⟩,⟨[r3U,r09,r1e,rk,rc,r4,r1,rn,rg,r3,r0o,r9d,r60,r2,r3D,r0,r3j],[15,wfi,wfj,wl3,wl4,wl5,w3z,wfk,wl6,wl7,w3d,w2M,w3e,wl8,w3f,w3A,wfl]⟩,⟨[r2H,r2,r1c,rf,r2z,r1,rj,r5,rb,rI,rdd,r51,ri,r2F,r0,r0i],[1,0x1a90aa626b06bb577709800,w1f,w0O,wM,wa,0xc25b85161e3f3251127800,w0k,wP,w7,wb,wc,w1f,wd,wP,0xf0b5f27e9dcf5ca188713a]⟩,⟨[r2H,rd,r6Y,rf,r2,re,r1,ra,r1c,r5,ri,rb,rI,rdd,r1P,r2F,r0,r0i],[3,wM,wl9,w26,w6l,w6m,w0p,wM,w0I,w0w,w2w,w0q,w07,wW,w08,w09,w0q,w7A]⟩,⟨[r2H,rd,rV,re,r2,r1,ra,rf,r1c,r5,ri,rb,rI,r6s,r1P,r2F,r0,r0i],[3,wM,w4r,w6m,w6l,w0p,wM,w26,w0I,w0w,w2w,w0q,w07,wW,w08,w09,w0q,w7A]⟩,⟨[r2H,r5,rf,r7u,r33,ra,r1,r3,r2,ri,rb,rh,rjk,r1P,rd,r2F,r0,rnA],[3,w0w,0x31c79af0aa880dbf8692400,0x119886c0bfe6da9bae6e3ae,0x18c512c75bae8624df00452,wM,w0p,0xacf636ed605b5285f86bae,0x54fd91a491ec31cc14d8400,w2w,w0q,w07,wW,w08,wM,w09,w0q,wl9]⟩,⟨[r2H,r2z,rq,r3,rr,r0M,r8,r2,r5,ry,raf,r04,raQ,rcv,r1n,r0,r84],[1,wM,wfm,w7B,w3B,w2x,wfn,0x191ab6b8e397d3bab3e00,w0k,wP,wd,wa,wc,w7,w2i,ww,wb]⟩,⟨[r2H,rd,rq,ri,r0M,ra,r2,rf,r5,r0w,ry,raf,r04,raQ,rcv,r0Z,r0,r84],[3,wM,w4s,wfo,w4t,wM,0x4e346e52a80b0c58c5f0c00,w26,w0w,-0x70d3c4be3a19a16ef3ff800,w0q,w09,w0p,w08,w07,w0I,w0H,wW]⟩]
theorem Qd:WidePrice73.allOkay73 17 C60=true:=by decide +kernel
abbrev C61:_L:=[⟨[r2H,r2z,rq,r5F,rN,r2,r0M,rf,r5,rb,r1n,raf,r04,raQ,rcv,r0Z,r84],[1,0x5da8d745616d8f0edb7400,0x2a9c006e241695cb264940,0x4293535ecf4e02573cc00,wP,0x1a0e7eeb9d6091b82ff0200,w2x,w7B,w0k,ww,wfn,wd,wa,wc,w7,0xbe6202df30d1788214ae00,wb]⟩,⟨[r2H,rlx,r5,rd,rly,r7j,r0M,ra,rr,rU,r04,ry,rI,r60,r3D,r0R,r0,r2],[3,w26,w0w,wM,w7C,w4r,w4t,wM,w3g,wfo,w0p,w0q,w07,wW,w08,w09,w0H,w5p]⟩,⟨[r2H,rbQ,r04,r5,rU,rhF,rf,r0M,ra,rd,ry,rI,r60,r3D,r7,r0R,r0,r7j],[1,wfp,wa,w0k,w2v,wfq,wfr,w2x,w4u,w4u,wP,w7,wb,wc,wfs,wd,ww,wft]⟩,⟨[r2H,r3,rbQ,r7j,r5,r2,r0M,rr,rU,r04,ry,rI,r60,r3D,rjq,r0R,r0],[1,wfu,w1f,wfv,w0k,waf,w2x,w3B,w2v,wa,wP,w7,wb,wc,wM,wd,ww]⟩,⟨[r2H,r04,rd,r0d,rhF,r0M,ra,r8p,rbQ,ri,ry,rI,r60,r3D,r5,r0R,r0,r7j],[1,wa,wag,wla,w3c,w2x,wag,0x205d92e80dc9e3776df3c00,0x1208c05dcd9240b35b65800,0xc98319900e1beb3ad47000,wP,w7,wb,wc,w0k,wd,ww,-0xccd4696a5effd9b2464b0]⟩,⟨[r2H,rN,r5,rU,rly,r7j,r0M,ra,rr,rd,r04,rlx,rI,r60,r3D,r0R,r2,rb],[3,w0q,w0w,wlb,w7C,w4r,w4t,wM,w3g,wM,w0p,w26,w07,wW,w08,w09,w5p,w0H]⟩,⟨[r2H,rN,rb,r5,rU,rhF,rf,r0M,ra,rd,rbQ,rI,r60,r3D,r7,r0R,r04,r7j],[1,wP,ww,w0k,w4o,wfq,wfr,w2x,w4u,w4u,wfp,w7,wb,wc,wfs,wd,wa,wft]⟩,⟨[r2H,rN,rbQ,r7j,rU,rb,r2,r0M,rr,r04,r3,rI,r60,r3D,rjq,r0R,r5],[1,wP,w1f,wfv,w4o,ww,waf,w2x,w3B,wa,wfu,w7,wb,wc,wM,wd,w0k]⟩,⟨[r2H,ro0,r5,r0M,ra,rd,r04,r3,r2,rf,ry,rh,r0Y,r0e,rU,r2F,r0,raJ],[3,w0I,w0w,w4t,wM,wM,w0p,wlc,wld,w3g,w0q,w07,wW,w08,wfo,w09,w0H,w4r]⟩,⟨[r2H,r2,r0I,rd,rDL,r0M,ra,r5,r04,ri,ry,rh,r0Y,r0e,rDM,r2F,r0,raJ],[3,w5p,wfw,wM,w7C,w4t,wM,w0w,w0p,w3g,wfx,w07,wW,w08,w26,w09,w0H,w4r]⟩,⟨[r2H,rDN,r0I,ri,r3,r0M,ra,r04,rd,r2,ry,rh,r0Y,r0e,r5,r2F,r0,raJ],[3,w0I,wfw,w3g,w7C,w4t,wM,w0p,wM,w5p,wfx,w07,wW,w08,w0w,w09,w0H,w4r]⟩,⟨[r2H,ro0,r5,r0M,ra,r3,rb,rU,rN,rf,r2,rh,r0Y,r0e,rd,r2F,r04,raJ],[3,w0I,w0w,w4t,wM,wlc,w0H,wlb,w0q,w3g,wld,w07,wW,w08,wM,w09,w0p,w4r]⟩,⟨[r2H,r2,rl9,rd,ra,r0M,r3,ri,r0I,r04,ry,rI,r5B,r1F,r5,r35,r0,r4W],[3,w5p,w0I,wM,wM,w4t,w7C,w3g,wfw,w0p,wfx,w07,wW,w08,w0w,w09,w0H,w4r]⟩,⟨[r2H,rd,rb,rf,r7,rae,r0M,ra,r5,rN,rU,rDO,rI,r5B,r1F,r35,r04,r4W],[1,w4u,ww,wfr,wfs,wfp,w2x,w4u,w0k,wP,w4o,wfq,w7,wb,wc,wd,wa,wft]⟩,⟨[r2H,rb,rae,r5,r3,r2,r0M,rU,rN,rr,r04,rI,r5B,r1F,rDP,r35,r4W],[1,ww,w1f,w0k,wfu,waf,w2x,w4o,wP,w3B,wa,w7,wb,wc,wM,wd,wfv]⟩]
theorem QA:WidePrice73.allOkay73 17 C61=true:=by decide +kernel
abbrev C62:_L:=[⟨[r2H,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rI,rdd,r51,r2F,r0,r0i],[5,0x3f8c3ab1e5e72b5da6e300,w0I,w0I,w0O,w3C,w1t,w0O,w3D,w0I,w14,w0P,w3E,w1u,w1l,w1m,w1n,w0P,w3h]⟩,⟨[r2H,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rI,rdd,r1P,r2F,r0,r0i],[5,w0O,0x6b823ddd1fae0de8f6f25a,w0I,w3D,w3C,w1t,w0O,w0I,w0I,w14,w0P,w3E,w1u,w1l,w1m,w1n,w0P,w3h]⟩,⟨[r2H,rd,rV,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rI,r6s,r1P,r2F,r0,r0i],[5,w0O,w5q,w0I,w3D,w3C,w1t,w0O,w0I,w0I,w14,w0P,w3E,w1u,w1l,w1m,w1n,w0P,w3h]⟩,⟨[r2H,r1q,r0q,rf,rj,r7u,r33,rp,r04,r2,ri,rb,rI,rjk,r1P,r2F,r0,r6p],[1,wah,w0k,wfy,wfz,wfA,w2x,w0k,wa,wfB,wfC,wP,w7,wb,wc,wd,wP,0x23bf3a554a2ee1b7904bee]⟩,⟨[r2H,r1q,r0q,rf,rp,rj,r7u,r33,rb,r04,ri,r2,rI,r1W,r1P,r2F,r0,rfc],[1,wah,w0k,wfy,w0k,wfz,wfA,w2x,wP,wa,wfC,wfB,w7,wb,wc,wd,wP,wle]⟩,⟨[r2H,r1q,r0q,rf,rp,rj,r7u,r33,ri,r04,r2,rb,rI,r6s,r1P,r2F,r0,r5i],[1,wah,w0k,wfy,w0k,wfz,wfA,w2x,wfC,wa,wfB,wP,w7,wb,wc,wd,wP,wle]⟩,⟨[r2H,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rht,rjl,r3D,r2F,r9F,r0,r0i],[3,wM,w4s,w6m,w6l,wai,w0p,wM,w26,w0w,w2w,w0q,wlf,wW,w08,w09,w07,w0q,w7A]⟩,⟨[r2H,rd,rq,re,r2,rT,r1,ra,rf,r5,ri,rb,rd0,rhu,r0i,r1F,r0R,r0,rcw],[3,wM,w4s,w6m,w6l,wai,w0p,wM,w26,w0w,w2w,w0q,wW,wai,w7A,w08,w09,w0q,w07]⟩,⟨[r2H,rd,rq,re,r2,rcs,r1,ra,rf,r5,ri,rb,r0i,rT,r1F,r0R,r9F,r0,r84],[3,wM,w4s,w6m,w6l,wlf,w0p,wM,w26,w0w,w2w,w0q,w7A,wai,w08,w09,w07,w0q,wW]⟩,⟨[r2H,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0i,rm,r5,rh,rqA,r1P,r0R,r0,r3j],[3,0x2bfce480d393d9e9b391600,0x4a2fb5074316732cab7d000,w0q,w1f,w26,wlg,w0p,wlg,w4u,0x2baa00dc4d3fdeb945be7ae,-0x223789d1d477326f125f600,w0w,w07,wW,w08,w09,w0q,0xd9169b5dad7dad81605bf0]⟩,⟨[r2H,rbQ,r0q,r7j,ri,r0w,r2,r0M,r04,rm,ry,rI,r60,r3D,r28,r0R,r0,rf],[1,wfD,w0k,-0x1fce6d0dd63cf9811cd6b0,w2v,-0x23b9b59b458405a38072400,0x374f65b5164b8a92597dc00,0x219b6e57a5b1908fd2ff045,wa,wah,wP,w7,wb,wc,0xc87b22447ddfc4aa9adc00,wd,ww,0x3293aecc435a446c417a000]⟩,⟨[r2H,r1C,rvG,rjq,rm,r2,r04,r0M,rDQ,rr,ri,r7j,rI,r60,r3D,rb,r0R,ry],[1,w0k,wlh,wli,w14,waf,wa,wlj,0x10a822df944580fdbfe4400,0x1a037aca914c0310cdd7c00,0xc1d981b9505cec3874c400,wlk,w7,wb,wc,ww,wd,wll]⟩,⟨[r2H,r1C,r2,rm,r63,rf,r0M,rDR,r04,ri,rb,rI,r60,r3D,rjq,r0R,ry,r7j],[1,w0k,0x2aceb3394c740ece148c400,w14,0x25b708b20ec029b3731400,wlh,wlj,w5n,wa,0xe7908a6b5f1d15ebe7d800,ww,w7,wb,wc,wli,wd,wll,wlk]⟩,⟨[r2H,r2,rd,r0d,rr,r7j,r1,ra,rN,r3w,r0i,rm,r5,rI,r60,r3D,rb,r0R,r3],[5,wfE,w0O,0x1dcfdf5fb477f609c1400,w3g,w5q,w1t,w0O,w0P,w0I,w3h,w6n,w14,w1u,w1l,w1m,w2N,w1n,waj]⟩,⟨[r2H,rqB,r5,rp,rU,r1E,r1,ra,rr,rqC,r0i,rm,ry,rh,r0Y,r0e,r2F,r0,raJ],[1,wlm,w0k,0x22953145f175a2d45cf200,0x10cb20780b358483c2aee00,wak,wa,wal,wfF,wln,wlo,wlp,wP,w7,wb,wc,wd,ww,wlq]⟩,⟨[r2H,rqB,r5,rp,rX,r1E,r1,ra,rr,rqC,rN,rm,rb,rh,r0Y,r0e,r2F,r0i,raJ],[1,wlm,w0k,0x1fcca9ffaf6ee44eac00,0x2275649bf1c633f00e4600,wak,wa,wal,0x12f86d21aa42cc8d9253800,wln,wP,wlp,ww,w7,wb,wc,wd,wlo,wlq]⟩,⟨[r2H,rd,rm,r3,r3w,r1,r2,r0i,r63,ri,rN,ra,rh,r0Y,r0e,rb,r2F,r5,raJ],[5,w0O,w6n,waj,w0I,w1t,wfE,w3h,wlr,w3g,w0P,w0O,w1u,w1l,w1m,w2N,w1n,w14,w5q]⟩,⟨[r2H,r1E,ra,rp,rg6,rm,r1,rj,r5,r0i,rhw,ry,rg,rI,r5B,r1F,r35,r0,r4W],[1,wak,wal,wls,wfF,wlt,wa,wlu,w0k,wlv,wlw,wP,0x21a8240fb63db767f19e800,w7,wb,wc,wd,ww,wlx]⟩,⟨[r2H,rf,rm,rae,r5,r3G,r04,r0M,ry,r2,r3,rI,r5B,r1F,rU,r35,r0,r4W],[1,w3B,wM,w0O,w0k,wM,wa,0x1671ecbe123bcc47c62f045,wP,wfG,w6j,w7,wb,wc,w2v,wd,ww,-0x10ec6aebbc4a9e766116b0]⟩,⟨[r2H,ry,rm,rU,rd,rf,r1,ra,r0i,r5,r2,r9s,rI,r5B,r1F,ri,r35,r0,r4W],[5,w0P,w6n,0x67506a2cd4554b8d2677800,w0O,waj,w1t,w0O,w3h,w14,0x57f9c901a727b3d36722c00,w0I,w1u,w1l,w1m,0xd13165cf61493acbe15c00,w1n,w2N,w5q]⟩,⟨[r2H,r0q,rj,rm,rd,re,r1,ra,r8S,r0i,rU,ry,rI,r5B,r1F,r7,r35,r0,r4W],[1,w0k,0x4a95f11f8e3f48580d1cc00,-0x2c39d9cc5ed3ac21e4e6800,wly,0x7cbfb3b74ecb62491aa000,wa,wly,0x2cb0e9dd6fa33efa3ac4800,0x503202ab9f17d6377f7793a,w2v,wP,w7,wb,wc,0x3cdc064c13284854d60a800,wd,ww,0xeff5a29a92244c7c8bbb50]⟩,⟨[r2H,rla,rm,riV,r3w,ri,r1,r5,rd,r0i,r7,ry,rI,r5B,r1F,ra,r35,r0,r4W],[1,w7B,-0xbbca7914d21615984c2000,0x8e443c5738720c4646fc00,w3c,w2v,wa,w0k,wag,0xf379e357bb340a6bf2e93a,wla,wP,w7,wb,wc,wag,wd,ww,0x222557ae8e9587caeea350]⟩,⟨[r2H,r1E,ra,rp,rN,rg6,rm,r1,rj,r5,r0i,rb,rg,rI,r5B,r1F,r35,rhw,r4W],[1,wak,wal,wls,wP,wfF,wlt,wa,wlu,w0k,wlv,ww,0x38e94764fec865a8b6fa800,w7,wb,wc,wd,wlw,wlx]⟩,⟨[r2H,ra,rm,rd,rN,r3w,r2,r1,r3,r0i,r63,r5,rI,r5B,r1F,rb,r35,ri,r4W],[5,w0O,w6n,w0O,w0P,w0I,wfE,w1t,waj,w3h,wlr,w14,w1u,w1l,w1m,w2N,w1n,w3g,w5q]⟩,⟨[r2H,r1C,rp,rH,rE,r0M,rf,r04,rm,rb,r2,rh,r1W,r0E,ri,r0R,r0q,r4r],[81,wam,wan,wao,wap,waq,war,wfH,was,wat,wau,wav,waw,wax,way,waz,waA,-0x1724f46159974cf64923adb0]⟩,⟨[r2H,rm,rct,riW,re,rg7,r0M,r04,rhx,r4O,r4,r9,rh,r1W,r0E,r0R,r0,r4r],[3,wfG,0x9d8def5ec572a8a5ddbe400,0x5c51738657f3b95cbaa8400,0x391b7cd2708f95502c62400,0xf9c9435e547b3c944512c00,0x89693586e1cf173721ca0cf,w0p,w0w,wfG,w1F,w1G,w07,wW,w08,w09,w0H,-0x1a40b0edc94aec0d60de510]⟩,⟨[r2H,r13,rct,r2,rp,rj,r0i,r1,rbO,rm,r4,rg,rh,r1W,r0E,r0R,r0,r4r],[1,w1k,0x45423e6c70892430d385c00,0x96257937b0d029972afc00,w3B,0x36ed6be23051816cc0f7800,0x3f59d43485f86529054693a,wa,0x3485054eb16e19805649c00,-0x23cdc290d243f39aa7ce000,wP,0x66bcb0a7eebf3991cdfdc00,w7,wb,wc,wd,ww,0x9bf2a4f9c88fe3f022b050]⟩,⟨[r2H,r13,rm,r3,r2,rf,r0M,r04,raK,r4,r9,rh,r1W,r0E,r3G,r0R,r0,r4r],[1,w1k,w25,0xbfb8bd50c38dfbf9678000,0x2f836a79a15ed46dc7d3c00,w3B,wlz,wa,wfD,w2i,w1W,w7,wb,wc,w6k,wd,ww,w0N]⟩,⟨[r2H,rgT,rm,rr,rDS,rf,raK,r0M,r1Q,r04,r4,r9,rh,r1W,r0E,r0R,r0,r4r],[31,w4u,0x2a714424b7e098c510d36400,0x33be5756d1fadb3caa69f000,wlA,0x1621bd471843ab4eba8bd000,0x16b40863618fdea57ad4e400,0x63a47d848928aef92c37585b,0x1c56a30825b7feb2a43cb000,0x13d519051ce8e88c574f19f,0x168ce0e77f37b673377b5e00,0xb4953ca30148a0bd7e2ce00,0x1892bc42060e1e804bbd6a2,0x28b84937ae190a32a910d6,0x1108ee07266377c92f05f2e,0x8230f9518b958420e09536,0x16871a3a9e4658cebf312000,-0x1027420f1df5a342c2587350]⟩,⟨[r2H,r1Q,rm,rr,r3,r0M,r9s,rDT,r2,r4,r9,rh,r1W,r0E,r04,r0R,r0,r4r],[3,w0O,-0x43c86a1f5438eec384a800,w3F,0x1083ecc31e8b526313f5000,0xe60b082f27c39050b218cf,wlA,w0w,w6g,w1F,w1G,w07,wW,w08,w0p,w09,w0H,-0x32c540c334dfdb63234410]⟩,⟨[r2H,rgU,rr,r1Q,r2,rm,r0M,r04,r8S,r4,r9,rh,r1W,r0E,raK,r0R,r0,r4r],[3,w5r,wlB,0x2aeaa586ecfc8dbdeb09200,wlC,0x1c8fdc9cccd4062f09baa00,0x4ff9770076ab633b8f2bccf,w0p,0x760d7ea23feece1d94c800,w1F,w1G,w07,wW,w08,0x2a95a1bc64f9e9e985ff600,w09,w0H,-0xa26450c2f7798633a36410]⟩,⟨[r2H,r13,rf,r0w,rm,r0M,r2,r04,raK,ri,r4,rh,r1W,r0E,r28,r0R,r0,r4r],[1,w1k,0x321c9ebb328ab193eb9c000,-0x17a213df906f1baac7e6400,w25,wlz,0x3b7ef64ead97b42d5e4bc00,wa,wfD,w1f,wP,w7,wb,wc,w6k,wd,ww,w0N]⟩]
theorem Qe:WidePrice73.allOkay73 18 C62=true:=by decide +kernel
abbrev C63:_L:=[⟨[r2H,r29,rm,r8S,r0i,r1,rbO,r40,rr,r4,r9,rh,r1W,r0E,r2,r0R,r0,r4r],[3,w5r,-0xe05c51f9825e3ba7c44c00,0x70bd41f9bfc490d7442c00,0x3467777d49d415019893ae,w0p,0x552b4378c9f3d3d30bfec00,wkr,wlB,w1F,w1G,w07,wW,w08,wlC,w09,w0H,0xb248bd203055c9188c96f0]⟩,⟨[r2H,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rh,r1W,r0E,rf,r0R,r0,r4r],[3,w0w,w4v,w4w,w4x,w4y,w4z,w4A,w0p,w1F,w1G,w07,wW,w08,w3F,w09,w0H,wlD]⟩,⟨[r2H,r0K,r3,r04,r0L,rm,r0M,r2,rE,r4,r9,rh,r1W,r0E,rf,r0R,r0,r4r],[3,w0w,w4w,w0p,w4A,w4x,w4z,w4v,w4y,w1F,w1G,w07,wW,w08,w3F,w09,w0H,wlD]⟩,⟨[r2H,r1C,rp,rH,rf,r0M,rE,r04,rm,rb,r2,rI,r6O,r1P,ri,r2F,r0q,r5i],[81,wam,wan,wao,war,waq,wap,wfH,was,wat,wau,wav,waw,wax,way,waz,waA,wfI]⟩,⟨[r2H,r13,rm,r2,r1Q,r3,r0M,r04,rf,r4,r9,rI,r6O,r1P,rH,r2F,r0,r5i],[3,w5r,wfJ,wfK,wfL,wfM,w7D,w0p,wfN,w1F,w1G,w07,wW,w08,wfO,w09,w0H,w7E]⟩,⟨[r2H,r29,r04,rX,rE,r0M,r2,r40,rr,r4,r9,rI,r6O,r1P,rm,r2F,r0,r5i],[9,wa4,0x5c1ff017c018dd629dd289,0xa91be2f69fa6d942e64200,0x4a9985495ff9663edd9aa00,0x9ac121889a0e55dfa184a6d,0x1848e5c19023641ee7cd200,0x27f48ab745539fad0c2ba00,0x1a8f9dace872da0323a7ba00,0x68bff3af362c15b41a7f200,0x346d642f52f40da25e70200,0x72257b0124629e32ec360e,w7F,0x4f2138e767ff97c7901ba2,0xc04cfeacc174f5215265c00,0x25cc2759bd2b686ca44c5a,0x68a51effc6701023781e000,0x1e72cf248e66c929aea2c30]⟩,⟨[r2H,r0K,r2,r3,rm,rE,r0M,r0L,r04,r4,r9,rI,r6O,r1P,rf,r2F,r0,r5i],[3,w0w,w4v,w4w,w4x,w4y,w4z,w4A,w0p,w1F,w1G,w07,wW,w08,w3F,w09,w0H,w6o]⟩,⟨[r2H,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rI,r6O,r1P,rf,r2F,r0,r5i],[3,w0w,w4v,w0p,w4A,w4w,w4z,w4x,w4y,w1F,w1G,w07,wW,w08,w3F,w09,w0H,w6o]⟩,⟨[r2H,r1C,rp,rH,rf,r0M,r04,rm,rE,rb,r2,rI,r6s,r1P,ri,r2F,r0q,r7a],[81,wam,wan,wao,war,waq,wfH,was,wap,wat,wau,wav,waw,wax,way,waz,waA,wfI]⟩,⟨[r2H,r13,rm,rf,r1Q,r3,r0M,r04,r2,rH,r4,r9,rI,r6s,r1P,r2F,r0,r7a],[3,w5r,wfJ,wfN,wfL,wfM,w7D,w0p,wfK,wfO,w1F,w1G,w07,wW,w08,w09,w0H,w7E]⟩,⟨[r2H,r29,rf,r04,r5u,r2,r0M,rH,rj,r4,r9,rI,r6s,r1P,rm,r2F,r0,r7a],[3,w5r,wlE,w0p,wlF,wlG,w7D,wlH,wlI,w1F,w1G,w07,wW,w08,wlJ,w09,w0H,w7E]⟩,⟨[r2H,r0K,rE,r3,rm,r0L,r0M,r2,r04,r4,r9,rI,r6s,r1P,rf,r2F,r0,r7a],[3,w0w,w4y,w4w,w4x,w4A,w4z,w4v,w0p,w1F,w1G,w07,wW,w08,w3F,w09,w0H,w6o]⟩,⟨[r2H,r0K,r2,r04,r0L,r3,r0M,rm,rE,r4,r9,rI,r6s,r1P,rf,r2F,r0,r7a],[3,w0w,w4v,w0p,w4A,w4w,w4z,w4x,w4y,w1F,w1G,w07,wW,w08,w3F,w09,w0H,w6o]⟩,⟨[r2H,rp,rm,r3,r0f,r2,riX,ra,rf,rd,r5,rb,rg,rI,r0Y,r0e,r0R,r0,r5b],[5,w0I,w6n,w3D,wlK,w3C,w5q,w0O,w0I,w0O,w14,w0P,w3E,w1u,w1l,w1m,w1n,w0P,wlL]⟩,⟨[r2H,rd,r2,rp,r0f,rm,r3,ra,r5,r5b,rf,rb,rg,rh,r0Y,r0e,r0R,r0,riY],[5,w0O,w3C,w0I,wlK,w6n,w3D,w0O,w14,wlL,w0I,w0P,w3E,w1u,w1l,w1m,w1n,w0P,w5q]⟩,⟨[r2H,r1C,r0f,rH,rE,rp,rf,r5b,rm,rb,r2,rI,r0Y,r0e,ri,r0R,r0q,r6H],[81,wam,-0x33d1f70d5c0dfc8778c66d1,wao,wap,wan,war,waq,was,wat,wau,wav,waw,wax,way,waz,waA,wfI]⟩,⟨[r2H,r13,r2,r0f,r3,rm,r1Q,r5b,rf,r4,r9,rI,r0Y,r0e,rH,r0R,r0,r6H],[3,w5r,wfK,w7G,wfM,wfJ,wfL,w7D,wfN,w1F,w1G,w07,wW,w08,wfO,w09,w0H,w7E]⟩,⟨[r2H,r29,r0f,r5b,r5u,rH,r2,rf,rj,r4,r9,rI,r0Y,r0e,rm,r0R,r0,r6H],[3,w5r,w7G,w7D,wlF,wlH,wlG,wlE,wlI,w1F,w1G,w07,wW,w08,wlJ,w09,w0H,w7E]⟩,⟨[r2H,r0K,r2,r5b,rm,rE,r0L,r3,r0f,r4,r9,rI,r0Y,r0e,rf,r0R,r0,r6H],[3,w0w,w4v,w4z,w4x,w4y,w4A,w4w,w7G,w1F,w1G,w07,wW,w08,w3F,w09,w0H,w6o]⟩,⟨[r2H,r0K,r0f,r2,r0L,rm,r3,r5b,rE,r4,r9,rI,r0Y,r0e,rf,r0R,r0,r6H],[3,w0w,w7G,w4v,w4A,w4x,w4w,w4z,w4y,w1F,w1G,w07,wW,w08,w3F,w09,w0H,w6o]⟩,⟨[r2H,rp,r1Y,r3,riZ,r2,rm,ra,rf,rd,r5,rb,rg,rI,r0Y,r0e,r0R,r0,r82],[15,wlM,w1t,0x57df89817082673b6e0a400,0x17da2c0c72a36c4eba8b5b0,0xb00dd18384f4b43ec75e000,-0x7f18cc9852c02241a84b800,wlN,wlM,wlN,w7z,w4p,0xce886d2b3912e3fd136cc00,w3d,w2M,w3e,w3f,w4p,-0x88be014d8152436395e0b70]⟩,⟨[r2H,r5,r1Y,r2,rp,r3,rm,rH,ra,rf,r82,ry,rd,rh,r0Y,r0e,r0R,r0,rnB],[3,w0w,wa,w5p,w2v,0x13b75de9982b5540a38e800,-0x174719b5287b930b941c400,0x2ad5303a21590c1f0ef900,wlO,w2v,-0x1710aea349babf7736140b0,w0q,wlO,w07,wW,w08,w09,w0H,0x3f7a31affe703d5903a670]⟩,⟨[r2H,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,r0Y,r0e,r0R,rf,r82],[3,w0q,wa,w5p,wlP,0x1e4bbb86ed3e0a24ced4e80,wlQ,wlR,waB,w0H,waB,0x26065127da67ec15ce40c80,w0w,w07,wW,w08,w09,wlP,-0x1e7f3689f9555aedf873b0]⟩,⟨[r2H,rj0,r82,r2,rE,rf,rm,r0q,r04,rH,rp,rb,rI,r0Y,r0e,ri,r0R,r0],[27,0x35ac58075986e509e0aa490,0x1075847cd6fe3348dfdedf47,0xcd47033746498834ea54400,0x6fb1cc7aa09ce6797a51800,0x1ff32b2dc2c5f8df87dbc400,0xfc3be6dd169c605546e4800,0xc8eb1ccc5e47cd10e6a000,0x1145fd047404a9827d9779b,0x62a294c343b1b85bacd8c00,0x5f68305f911ecfe8367a000,wlS,0x1567071036d27da98c4a22a,0x23773783138129ea0f1f2e,0xed63aab637fec756b052e6,0x1c57c7fd3e5be2159332c00,0x7164760d37823945ece50e,wlS]⟩,⟨[r2H,rp,rm,r3,rH,rd1,rX,ra,r2,rd,r5,rb,rf,rI,r0Y,r0e,r0R,r0,rd2],[3,w1f,wlQ,0x1d3f87799e0b67e8976d500,wlR,w0p,0x10c340d4f32a23c3767980,waB,0x24422ac13696c648c5ad980,waB,w0w,w0q,0xdbef025229b8063a03d700,w07,wW,w08,w09,w0q,0xa065684b233629f2ab6ae]⟩]
theorem Ql:WidePrice73.allOkay73 18 C63=true:=by decide +kernel
abbrev C64:_L:=[⟨[r2H,rq,r3,rd,r2,r10,r1,ra,rf,rp,r5,rb,rg,rhy,rjl,r3D,r2F,r8N,r0,r0i],[5,waC,w3D,w0O,w3C,waD,w1t,w0O,w0I,w0I,w14,w0P,w3E,wlT,w1l,w1m,w1n,w1u,w0P,w3h]⟩,⟨[r2H,rq,r3,rd,r2,r10,r1,ra,rf,rp,r5,rb,rg,rd0,rhz,r0i,r1F,r0R,r0,rcw],[5,waC,w3D,w0O,w3C,waD,w1t,w0O,w0I,w0I,w14,w0P,w3E,w1l,waD,w3h,w1m,w1n,w0P,w1u]⟩,⟨[r2H,rq,r3,rd,r2,rcs,r1,ra,rf,r0g,r5,rb,rg,r0i,raG,r1F,r0R,r9F,r0,r84],[5,waC,w3D,w0O,w3C,wlT,w1t,w0O,w0I,w0I,w14,w0P,w3E,w3h,waD,w1m,w1n,w1u,w0P,w1l]⟩,⟨[r2H,rq,rx,rd,r2,r10,r0M,ra,rf,rp,r5,rb,r0b,raf,r04,raQ,r1n,r8N,r0,r84],[7,0x1649b63aef2d580006868f8,0x37a19aa235c5156f2725878,wlU,0xd4313b373b8ad69577ed128,wlV,0x8ed7cc1591a54465306b53,wlU,0x9bf35c69f74a88cba909478,0x1631f45caaa165df3c26f48,wlW,waE,0x78657954387863d7908618,wlX,wlY,wlZ,0x3b8c1cf2d07f5c99643408,wlV,waE,wm0]⟩]
theorem Q0d:WidePrice73.allOkay73 19 C64=true:=by decide +kernel
abbrev C65:_L:=[⟨[r2H,rd,rq,re,r2,rT,rf,ra,r04,r5,ri,rb,rjm,rd3,rjn,r9F,r5Y,rjo,r1I,r0,r4d],[3,wM,w4s,w6m,w6l,0x1125993d03b803d86b101da,w26,wM,w0p,w0w,w2w,w0q,w08,0xec4d157a84b4b375b79a80,wW,w07,w7F,w09,waF,w0q,wm1]⟩,⟨[r2H,r0b,r2v,r3,rr,rq,r8,r2,r5,ry,r0f,r7w,r1n,r85,r1I,r73,rT,r0,r4d],[1,wM,w7,w7B,w3B,wfm,0x1072edf8610008a518293c,0x11d4e664efb25f8a4d653c,w0k,wP,wm2,wc,0x7ee8c264cc473064d7c400,wb,wW,wd,w6p,ww,wm3]⟩,⟨[r2H,r2z,r2v,r3,rN,rr,rq,r2,r5,rb,r1n,r0f,r7w,r8,r85,r1I,r73,rT,r4d],[1,wM,w7,w7B,wP,w3B,wfm,0x908df5cabc726998af273c,w0k,ww,wfn,wm2,wc,0x8f2bfd5e2dc012b379eb3c,wb,wW,wd,w6p,wm3]⟩,⟨[r2H,rd,r2v,r9,rq,ra,r2,rf,r5,r0w,r4,r0f,r7w,r0Z,r85,r1I,r73,rT,r0,r4d],[3,wM,w07,w1G,w4s,wM,0x4622074493e5b3490ea27b4,w26,w0w,-0x1ad9a982985c362cc90e368,w1F,w7G,w08,0x224b327a077007b0d6203b4,wW,w7F,w09,waF,w0H,wm1]⟩,⟨[r2H,rd,r2v,r2,r1Y,ra,rf,r5,ri,rb,rq,r7w,r0Z,r85,r1I,r1n,r73,rT,r0,r82],[3,wM,w07,wm4,wa,wM,w26,w0w,wm5,w0q,w4s,w08,wm6,wW,w7F,wm7,w09,waF,w0q,-0x22a68ea8ec12e03bad1eb0]⟩,⟨[r2H,rd,r2v,r2,rd1,ra,rf,r5,ri,rb,rq,r7w,r0Z,r85,r1I,r1n,r73,rT,r0,rd2],[3,wM,w07,wm4,w0p,wM,w26,w0w,wm5,w0q,w4s,w08,wm6,wW,w7F,wm7,w09,waF,w0q,0xe2daea3a4f0e7ecdf61ae]⟩]
theorem QW:WidePrice73.allOkay73 20 C65=true:=by decide +kernel
abbrev C66:_L:=[⟨[r2H,rq,r3,rd,r2,r10,rp,ra,rf,r04,r5,rb,rg,rfk,rh,rde,r8N,rb7,rqD,r6b,r0,r4d],[5,waC,w3D,w0O,w3C,wm8,w0I,w0O,w0I,w1t,w14,w0P,w3E,w1m,0x193ca7f799a5beba0b080,w1l,wm8,w2M,w1n,0x57ec0656738dc516a01eb4,w0P,0x2ea5a16f717a860ff7576a7]⟩,⟨[r2H,r04,rq,rT,r3,r1D,rd,ra,rg,rf,r2,rb,rqE,r5,r8,rbT,rqF,r0g,r73,r5r,r0,r4d],[1,wa,wm9,wW,wma,w7,waG,waG,wmb,wmc,wmd,wP,wb,w0k,wme,w7,wc,wmf,wd,w6p,wP,wmg]⟩,⟨[r2H,r04,rq,rT,rx,r1D,rd,ra,rg,rf,r2,rb,r7w,r5,rbT,r8,rde,r0g,r73,r5r,r0,r4d],[1,wa,wmh,w6p,wmi,w7,waH,waH,wmj,wmk,wml,wP,wc,w0k,w7,wmm,wb,wmn,wd,wW,wP,wmo]⟩,⟨[r2H,r04,rq,rT,rx,r1D,rd,ra,r3M,rf,r2,rb,r7w,r5,r0Z,rde,r7e,r0g,r73,rbT,r0,r4d],[1,wa,0x2d35f014fb6e19b8d74590,w6p,0x3a41ad9f7b517d13b27b68,w7,wmp,wmp,0x223687516835966f314698,0x141c55d94e7013fc40ca600,0x17d912bf0470b2bd809542c,wP,wc,w0k,0x5e0a314589854784b9274,wb,wW,0x32bb531cf3ba0d6bf73478,wd,w7,wP,0x41b1a800ce46018cfdde33]⟩,⟨[r2H,r04,rq,rT,r3,r1D,rd,ra,rg,rf,r2,rb,r5,rbT,rde,rfk,r5r,r0g,rjo,r9F,r0,r4d],[7,wlY,0x2c5dcf0a7d08053faa038c0,wmq,0x28749729638b188943a4e00,0xd0b77886591759f88f65ce,wmr,wmr,0x5fac17d2460be329efb0200,0x3bdd2a9e5dfa5ad33e3ee00,0x528d8798fa50406d897a200,waE,wlW,0x55a03c73b750dfa5af3ad2,wm0,wlZ,0x1b959cf42b9d597d2834b2,0x3b13455ea12d2cdd6de6a00,wlX,wmq,waE,0x419f0a8250ca67abe0d0e1d]⟩,⟨[r2H,r04,rq,r3,r10,rd,ra,rg,rf,r2,rb,rjn,r5,r8,r8N,rjm,rp,rjp,r5Y,r0,r4d],[1,wa,wm9,wma,0x1e446fa5540addf91dd342,waG,waG,wmb,wmc,wmd,wP,wb,w0k,wme,w7,wc,wmf,wd,wW,wP,wmg]⟩,⟨[r2H,r04,rq,rx,r10,rd,ra,rg,rf,r2,rb,rfk,r5,r8N,r8,r85,rp,rjp,r5Y,r0,r4d],[1,wa,wmh,wmi,0x109fa20eb0e06b9171425c,waH,waH,wmj,wmk,wml,wP,wc,w0k,w7,wmm,wb,wmn,wd,w6p,wP,wmo]⟩]
theorem QU:WidePrice73.allOkay73 21 C66=true:=by decide +kernel
abbrev C67:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩,⟨[rbC,roh],[1,1]⟩,⟨[rwj,roh],[1,1]⟩,⟨[rrv,rrw],[1,1]⟩,⟨[rbC,r2],[1,1]⟩,⟨[r2,rbC],[1,1]⟩]
theorem QL:WidePrice73.allOkay73 1 C67=true:=by decide +kernel
abbrev C68:_L:=[⟨[r76,ra,r1o],[1,2,1]⟩,⟨[r76,r1o,ra],[1,1,2]⟩]
theorem Q0q:WidePrice73.allOkay73 2 C68=true:=by decide +kernel
abbrev C69:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r0s,r9i],[1,-1]⟩,⟨[r0s,rih],[1,1]⟩,⟨[reJ,r0s],[-1,1]⟩,⟨[reJ,r9i],[1,-1]⟩,⟨[reJ,rih],[1,1]⟩,⟨[r0s,rfP],[1,1]⟩,⟨[rdv,rfP],[1,1]⟩,⟨[r0s,reK],[1,1]⟩,⟨[rdv,reK],[1,1]⟩,⟨[r9i,reK],[1,1]⟩,⟨[r0s,raF],[1,1]⟩,⟨[rdv,raF],[1,1]⟩,⟨[r9i,raF],[1,1]⟩]
theorem QB:WidePrice73.allOkay73 3 C69=true:=by decide +kernel
abbrev C70:_L:=[⟨[r75,r4D,r5q,rc4,r94,rfQ,rii],[10,-6,-6,2,12,10,1]⟩,⟨[r2,r95,rpk,r54,rpl,r3B],[1,-3,1,2,1,1]⟩]
theorem Q0r:WidePrice73.allOkay73 6 C70=true:=by decide +kernel
abbrev C71:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,rkB],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rij,r94],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rik,r3,r6o,r6w,r6x,rcQ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r5m,ra,r7L,ril,r3,rim,r7,rcQ,rin],[6,14,2,10,6,-6,2,12,1]⟩,⟨[r5m,ra,r7L,rg,r8Q,rfR,r7,rio,reL],[6,14,2,6,-6,12,2,10,1]⟩]
theorem Q02:WidePrice73.allOkay73 8 C71=true:=by decide +kernel
abbrev C72:_L:=[⟨[r4z,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r0],[1,waI,w4B,w1X,w1X,wQ,w00,wN,wR,w8,wo,wp,w0l]⟩,⟨[r4z,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,rN],[1,waI,wms,w1X,wmt,wQ,w4B,wN,w0l,wmu,w8,wo,wp,w0x]⟩,⟨[r4z,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,r7W,r0],[1,waI,w4B,w1X,w1X,wQ,w00,wN,wR,w8,wo,wp,w0l]⟩,⟨[r4z,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r7W],[1,waI,wms,w1X,wmt,wQ,w4B,wN,w0l,wmu,w0x,w8,wo,wp]⟩,⟨[r4z,r1e,ru,rk,rc,r1,ri,re,r0d,rb,rW,rxl,r6A,r0,r8b],[3,wN,w6q,w6q,w7H,w0F,0x1797d7fadf026bf6573f7d1c34149780,0xca296cacfd2374e06c5418d057de6b80,0xd0d4f826062c62337e6bf7022d429000,0xde6b7eeb57a16a2d3a87a6d3a140f0c0,w0r,w03,w0s,0x3bc616e67b8deedf39f0d4940daed300,0x31eebaee71648fdf5f27c6363afd269e]⟩,⟨[r4z,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r2h,r0J,r0,rb6],[1,w6r,w00,wQ,w7I,w7J,wN,wfP,wR,w8,wo,wp,wT,w0x,wmv]⟩,⟨[r4z,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,r7W,r0J,r0,rb6],[1,w6r,w00,wQ,w7I,w7J,wN,wfP,wR,w8,wo,wp,wT,w0x,wmv]⟩,⟨[r4z,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r1V,rxm,r0J,r0,rdw],[1,w6r,w00,wQ,w7I,w7J,wN,wfP,wR,w8,wo,wp,wT,w0x,0x13821db097391f973eca30d9e5551e00]⟩]
theorem QQ:WidePrice73.allOkay73 15 C72=true:=by decide +kernel
abbrev C73:_L:=[⟨[r4z,r7,rk,r7V,ru,r1,r5o,re,r5,r0d,rb,rW,r2l,r1N,r0,rZ],[1,0x636852aab2969b15ef03597de19c8a500,0x4959a2d366e668e573c756d7beb4ce00,wR,0x1d5b43398cc03999e9f139769fa873640,wQ,wR,0x6baa35aecf5c8c19ca94f02b9830ec7c0,wN,w00,wR,w8,wo,wp,w0x,-0x5c2e4c72055ecabd0207c81735a04e8a]⟩,⟨[r4z,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rW,r2l,r1N,r8M,rZ],[9,wmw,wmx,wmy,wmz,wmA,waJ,wmB,wmC,waK,wmD,waL,waM,waN,waO,wmE]⟩,⟨[r4z,r5c,r0A,rk,rc,r4,r1,r8L,rg,r3,rW,r2l,r1N,r2,r0,rZ],[3,wN,wmF,w6q,w2j,w0K,w0F,w6q,w7H,wfQ,w0r,w03,w0s,wfR,w0A,wmG]⟩,⟨[r4z,rag,rc,r3,r6,r1,ru,r68,r4,rg,rW,r2l,r1N,r26,r0,rZ],[1,w2k,0x4edc21924269d62edae7a4b2fbe850a0,0xd905f363f76b507bd685920ee5a5480,0x2aafe306543c0e74a12a5dfa4e696800,wQ,0x50902d097d60a4e4da308a2198b34380,0x9781280ca49259c0e418b09d29276e0,wR,0x45a422f8a73ef6df3a69022906f734c0,w8,wo,wp,w4C,w0l,w27]⟩,⟨[r4z,r7J,r6,re,r1,ru,r8,r3,r4,r9,rW,r2l,r1N,r0A,r0,rZ],[1,w2k,0x66abe490cddb2afe7affa6b99c9521a0,w4C,wQ,0x278450809853d3931cde5775efac77a0,waP,0x4f58b8ed693a2fb345ad5565f518dea0,w00,wR,w8,wo,wp,w0S,w0l,w27]⟩,⟨[r4z,rjG,rg,re,r1,rc,r0A,r74,r4,r6,rW,r2l,r1N,r3,r0,rZ],[15,0x10c3f4b3426c605c0e0e3ac828705170,0x35f05c74d0fe84c999b556e39b28b0600,0xe6f4a2e8574a3a25070a2eeb33535540,waQ,0x44419d4ef85cf77816b29cd65e7a430c0,0x26980b3d303a6e03d8d95130ad7b62080,0xb7433e1b9185bbeca6437f5690e0ef0,wfS,0x14d6e88bb4f1477f3e1e6c7e42a8c3240,waR,w7K,waS,0x1ff45a374491683f4444cda93e408ee80,wfT,-0x157ba2dee280697b657ef0831b6970256]⟩,⟨[r4z,rgt,r7,rc,r68,r1,r6,r3,r4,r9,rW,r2l,r1N,re,r0,rZ],[1,w2k,0x303fb7bf0cae595e5297494ceb6d0580,w7L,wfU,wQ,wfV,0x54a879bef28e345089575838b47b2120,0x41d85eb0f58b0c3ea3b5b664fe26e0e0,0x15ce4e9b06c0b17f660292c685ba2aa0,w8,wo,wp,w4C,w0l,w27]⟩,⟨[r4z,r7k,re,r4,r1,r3,r6,r7,rc,rg,rW,r2l,r1N,r0A,r0,rZ],[3,w5s,w4D,w0K,w0F,wmH,w7M,0xc92f78671d148450a8aac161e543d140,w2j,w7H,w0r,w03,w0s,w7N,w0A,w2y]⟩,⟨[r4z,r7l,r4,r0A,r6,r7,r1,r3,rg,re,rW,r2l,r1N,rc,r0,rZ],[3,w7O,w0K,w0S,w7P,0x1146fe49f112124983f3148b0be94d240,w0F,wmI,w7H,w4D,w0r,w03,w0s,w2j,w0A,w2y]⟩,⟨[r4z,r3K,r8,r3,r6,r1,rc,r6y,r4,r7,rW,r2l,r1N,r26,r0,rZ],[5,wfW,0xdd72b3f1958b253a594e3c97ae465640,0x2069b3d5b004bfecf63b9d970dd993ba8,0x2098f9747313408a6da371a2949d6b4c0,w1T,w1H,wfX,w1H,0x13b63fdf7c7426a6f8c0134ef7d97a420,w1v,w1w,w1x,wfY,w4E,w5t]⟩,⟨[r4z,r7J,r7,r8,re,r1,r6,r0A,r4,r9,rW,r2l,r1N,r3,r0,rZ],[1,w2k,wmJ,waP,w4C,wQ,waT,w0S,w00,wR,w8,wo,wp,0x76dd096e018e0346628bacdbe4c55640,w0l,w27]⟩,⟨[r4z,r3K,r6W,r3,r8,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ],[5,wfW,wfX,0x95bc335336a00a9d942c565b1b282168,wmK,w1T,wfZ,wg0,w1H,wg1,w1v,w1w,w1x,wfY,w4E,w5t]⟩,⟨[r4z,r0A,r74,r8,r3,r1,rc,r6,r4,r9,rW,r2l,r1N,re,r0,rZ],[1,w0S,w2k,0x2187e96684d8c0b81c1c759050e0a2e0,0x16e867c37230b77d94c86fead21c1de0,wQ,0x10ec00a95eb5a4a294068e0533504920,waU,0x47281f827edf10dbe75fb937bd892360,0x1b1e0f6c9014b61ca9ac9599451c6d20,w8,wo,wp,w4C,w0l,w27]⟩,⟨[r4z,r3K,r6N,r3,r1,rc,r8,r6,r4,r9,rW,r2l,r1N,re,r0,rZ],[1,w5s,w5s,0x1b9c6e86f17181820e30d85fbfb12df0,wQ,0x1a540e305d3738ab86d75eef0e7a6940,0x2aeff6ed835a54c10eed467a2c0ac300,waU,0x3dc011fb805d7cd2f48ee84de25f0340,0x11b601e591932213b6dbc4af69f24d00,w8,wo,wp,0x12f0250194924b381c831613a524edc0,w0l,w27]⟩,⟨[r4z,r6q,r8,r3,r6,r1,rc,r3K,r4,rg,rW,r2l,r1N,r26,r0,rZ],[65,0xe1411cd97de9543de80dc4ecd0b04d0,0xe076a7ac3cba7339c052f2a8a72d542e0,0x8042520bfb925e97d8b06d6ef62dc5660,0xb165735bf64312e3db7db5de87bd9ea40,wmL,0xeff5f16719e20b2b97aad39561781a620,wg2,wmM,0x7a1a201bff97f5055a0625c3307cebfc0,wmN,wmO,wmP,0x6a18adf38abade4843ba5c92bc0264f00,wmQ,wmR]⟩,⟨[r4z,r7k,r6,re,r1,rc,r0A,r3,r4,r9,rW,r2l,r1N,r8,r0,rZ],[3,w5s,w7M,w4D,w0F,wmS,w7N,w7Q,wmT,wmU,w0r,w03,w0s,wmV,w0A,w2y]⟩,⟨[r4z,r6r,r8,r3K,r3,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ],[35,0x385047365f7a550f7a03713b342c134,0x7e479c35a9e163c30be812791f08f41a0,wmW,0x3f4f33ac482b3d52560f435b8bd7d5dd0,0xbb81149bb0e90c714844754ecaaeb29c,0x77bbd876fb68d2c75485401b658cf25a0,0x68ff366834ab29b7249093c08e2d84f80,0x6056032ffa5aa68256f7ddeaa76dceac0,0x2ecbaa8e021c5889fb1ac4617c3e475c0,0xb470429a65bfd9abd9da59cb83254009,0xfec44c28aca243ea060ba9480cb28b7,0x99057275effc09eb3214342b1e2fc9ad,0x35115887d50bcca21a7068735b51cd940,0xcdc427e8ff528643bf97d9fb9a397ebc0,-0x32207c081080f61fecd2dbdc954b5b01e]⟩,⟨[r4z,r7l,r3,r0A,r6,r1,rc,re,r4,r9,rW,r2l,r1N,r8,r0,rZ],[3,w7O,w7Q,w0S,w7P,w0F,wg3,w4D,wg4,wg5,w0r,w03,w0s,wg6,w0A,w2y]⟩,⟨[r4z,r3K,r0j,rk,r5c,r1,r2,r3,ri,r4,rW,r2l,r1N,r9T,r0,rZ],[45,wmX,0x20e36653c6bcd6d4d12ca962bb64d525c0,0x14a2867304101263f3328786c7b0e43f40,wmY,wmZ,0x1c95bcad6c65abe03cae1a945ede0b1480,0x19ce594849a623315b439e491d66f22b0,0xf7b89a7b5f323e73bb0fa85b656381280,wn0,wn1,wn2,wn3,wn4,wn5,wn6]⟩,⟨[r4z,rah,re,r7,r68,r1,r6,rk,r4,r9,rW,r2l,r1N,r8,r0,rZ],[1,w2k,wn7,wn8,wfU,wQ,wfV,w7L,w00,wR,w8,wo,wp,w7L,w0l,w27]⟩,⟨[r4z,r5d,rc,r9,r3,r1,r6y,r8,r4,r6,rW,r2l,r1N,r26,r0,rZ],[5,0x12f0250194924b381c831613a524edc,0x1afe0c0ecfc0437b39094e3bc5ae7f68,0xc134445eda338240fb7663dc94710fd8,0x1aa02bd948b61ac287fbbdadca67c5adc,w1T,wn9,0x19ea6f8506fbea77b54c4a07442b76618,0x19d6694cc842747fd2ff615f4ee909f18,0x238e7f3cb24a1c4b3217ed15a66b30720,w1v,w1w,w1x,0xb0eb292cdb0fd16ef8e5a9b88226d168,w4E,w5t]⟩,⟨[r4z,r0A,r7J,r7,rk,r1,r3,r8,r4,r9,rW,r2l,r1N,r6,r0,rZ],[1,w0S,w2k,wmJ,w4C,wQ,0x9c9d497d9323769064b064c3403e8440,waP,w00,wR,w8,wo,wp,waT,w0l,w27]⟩,⟨[r4z,r6W,r8,rhI,r3,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ],[5,wfX,wmK,wfW,0xd0eaa6f826e935aced45fb587f3b8860,w1T,wfZ,wg0,w1H,wg1,w1v,w1w,w1x,wfY,w4E,w5t]⟩,⟨[r4z,r74,r0A,r8,r3,r1,rc,r6,r4,r7,rW,r2l,r1N,re,r0,rZ],[1,w2k,w0S,wna,w0x,wQ,wR,waU,wR,0x363c1ed920296c3953592b328a38da40,w8,wo,wp,w4C,w0l,w27]⟩,⟨[r4z,r5d,r6N,r3,rc,r1,r6,r8,r4,r9,rW,r2l,r1N,re,r0,rZ],[11,w3G,0xf0ce2719735b9a7eae7b4a95ea9cd00,0x1b81d83f1ca3773185ced215c267fcb20,0x3fdb576c25398e8807ad7e59134f82c0,0x3aee0dca880ebac4846d497088d7d1bc,0x376ce79c7cf934dbd3bcf2a4562f88cc0,0x1eb1fb742a1e4cc5d89d3a9139acaa140,0x389020a76602a3de745b79145460826c0,0x1a49359851d7857af9f050976195c5200,0x38b5914677bff3f42e8673fe21e722c1,0x5011cecaf46d830f0936dd6e6a63fff,0x3017a7a168ae4c429ab5e48294756b45,0x166d26f814a627bf866af0175cb383940,0x40ab5d0015bad9bd855b9c47c2c19cdc0,-0xfc11109d94d1a274a6e27d79ca2a792e]⟩,⟨[r4z,r6q,r8,r3,r6,r1,rc,r5d,r4,rg,rW,r2l,r1N,r26,r0,rZ],[125,0x20e42cdb94e1bd55c4227e22835f4510,0x1d4050eacd8676243abd698e8e9cd8dd60,0x134767117950538efe9aef439f983bbfe0,0x14ddff7f3f8db685096901696d7900db40,0x29da86e2c0a1bbeb926ab59d041947de4,0x1d4bc1896d76bf8e0d0bdde0cfc9c2eba0,wg2,0x1580e9dab598ce4f6120786460cd14fd40,0xf95af5d6fbbe27d57d6caf8ddf95bdcc0,0x2846c5b95223f771c9c54f78dafce2dd7,0x38de1a2481f68171f3a29a5b82d59169,0x222812b12eb5f912369b5dee322aaabb3,0x10f4bc953c70571a7fe41757ae6d5c4680,0x2dee120d26b4b4d3b19f9c15e023b0dc40,-0xb3064d415f836f044dcc7eef39c3fbe22]⟩,⟨[r4z,r7k,rc,r3,re,r1,r6,r0A,r4,r9,rW,r2l,r1N,r8,r0,rZ],[3,w5s,wmS,w7Q,w4D,w0F,w7M,w7N,wmT,wmU,w0r,w03,w0s,wmV,w0A,w2y]⟩,⟨[r4z,r6r,r8,r3,r6,r1,rc,r5d,r4,rg,rW,r2l,r1N,r26,r0,rZ],[65,wn9,0x103d0e09eb5d9d453312eeabd924db9160,0x9969433214e4aa7e5e8e86c10d82d1290,0xc2fe899cf4194d78b19ec941080b64a80,wmL,0xde5cdb261c0bd096c189c032e12a545e0,wmW,wmM,0x56e7f39a03eb7fdbadc3fefe2fe15ff40,wmN,wmO,wmP,0x8a9b6a7222b99494c39536308538a75a0,wmQ,wmR]⟩,⟨[r4z,r7l,rc,r3,re,r1,r6,r0A,r4,r9,rW,r2l,r1N,r8,r0,rZ],[3,w7O,wg3,w7Q,w4D,w0F,w7P,w0S,wg4,wg5,w0r,w03,w0s,wg6,w0A,w2y]⟩,⟨[r4z,r0A,r4,r2,rx,r9,r1,rr,r6y,r8,r65,rW,r2l,r1N,r0,rZ],[1,w0S,w00,0x686ff501d4998b4795b9464830c86b40,wnb,wR,wQ,0xf31809312d4bc946f824055a94a37140,w2k,wfQ,waT,w8,wo,wp,w0l,w27]⟩,⟨[r4z,r8,r6W,rx,r0A,r1,r65,r2,rr,r4,r9,rW,r2l,r1N,r0,rZ],[1,wg7,w2k,0x3cf361bf5ea74b6f009594fb1424c380,w0S,wQ,waU,0x1d2f88c9e08ceaffff32bef957776a40,w5u,w00,wR,w8,wo,wp,w0l,w27]⟩,⟨[r4z,r8,r6N,rx,r65,r1,r4I,r2,rr,r4,rg,rW,r2l,r1N,r0,rZ],[1,wg7,w2k,wnb,waT,wQ,wg7,0x2fffa3d7dd901311e4d460cd0dcbaa80,0x950781eb3c3c00ed7bfbdc3804fe3000,wR,0x513cd3520787b32297486934781cd5c0,w8,wo,wp,w0l,w27]⟩]
theorem Q3:WidePrice73.allOkay73 16 C73=true:=by decide +kernel
abbrev C74:_L:=[⟨[r4z,r6q,rx,r2,r65,r1,r0A,r8,rr,r4,r9,rW,r2l,r1N,r0,rZ],[3,w5s,wnc,wfR,w7M,w0F,w7N,wmH,wnd,w0T,w0K,w0r,w03,w0s,w0A,w2y]⟩,⟨[r4z,r6r,rx,r2,r65,r1,r0A,r8,rr,r4,r9,rW,r2l,r1N,r0,rZ],[3,w7O,wnc,0x7d2ed0799bad1123c8db8093730ebf40,w7P,w0F,w0S,wmI,wnd,w0T,w0K,w0r,w03,w0s,w0A,w2y]⟩,⟨[r4z,r5d,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r2l,r1N,r9T,r0,rZ],[25,wne,wnf,0xb76bc78c95e431b1554f5f58b6245ea40,0xc8578bb0298096983983679cfc933710,wg8,0xe84de2aedb3828c7ad32772e0bcb28000,0x13a1fc63f5d170bba9510c882dda3bd940,0x899f72448a385b95a0cfcf4f3853b9880,wg9,wga,wgb,wgc,wng,wgd,wnh]⟩,⟨[r4z,r4A,r6,r9,r8,r1,r6y,rc,r4,r3,rW,r2l,r1N,r26,r0,rZ],[5,wni,0x2291fd4f47e27db59b466e99f5d144100,0xb55e2d3ddd58133de9a476104d39fb40,0x1b2611edcbfd70b2b1d22821e0ebdddc0,w1T,wnj,0x26d4232fcc9bb27e4adb3c080ce59400,0x191907dab874bd8fa1e242828a7598a80,0x1944f932d667a0b4d89bafc3b79420a70,w1v,w1w,w1x,wge,w4E,w5t]⟩,⟨[r4z,r4A,r6W,r8,r3,r1,rc,r6,r4,rg,rW,r2l,r1N,r26,r0,rZ],[5,wni,wnj,0x16418b66d75412c2b0e1240b688b762a0,0xa97659df86b86e4d5c8a3804e72e9910,w1T,wfZ,wg0,w1H,wg1,w1v,w1w,w1x,wge,w4E,w5t]⟩,⟨[r4z,r4A,r6N,r3,ru,r1,r6,re,r4,r9,rW,r2l,r1N,r8,r0,rZ],[5,0x2d26a754c5a12cf7c0b71dfc1bfd670,0x695a311b227813976c55f0a196a49b0,0xafae5ebeb13dd7ae12377d862b1e6630,0x97483f71783912c980763088f13d3a0,w1T,0x1a34aef8e14380e9eead6187d7f4466e0,wge,wnk,w1H,w1v,w1w,w1x,0xfc43924f71c7fac570af11eb94f49c00,w4E,w5t]⟩,⟨[r4z,r6q,r6,r3,r8,r1,rc,r4A,r4,rg,rW,r2l,r1N,r26,r0,rZ],[95,0x177c1f549660294cd151ad38a83524f0,0xffa2b5a7f78f3d9a3906e63aafa6d62c0,0xda5c6191c84bcbc3e12fb0d477d8c0b20,0x1898231783f4530d31b0f9451f01756f20,0x1fcf0a5a6970ad8a131de62fa6f47e4cc,0x1625904fef8a70206343458d12f0a248e0,wg2,0x1057bbf8239d17acf7e57a37ceb057a1c0,0xb9ba8af97dab0e6d6bb96aa8880954e40,0x1e9c2fdec38bf97f7062c184cf640893d,0x2b3828592f926260d7e1fa6e82276e83,0x19f57ed89423e6410ac7ffb507681b5b1,0xe0257c5c70675c876cba03edaf1f81200,0x22e82232f474db593512e743d34e5336c0,-0x880f07839a829c0d82ce9de902f11b976]⟩,⟨[r4z,r7k,re,r3,rr,r1,r6,r0A,r4,r9,rW,r2l,r1N,r8,r0,rZ],[3,w5s,w4D,0x24c5505c377460a2e7e7478492b7be80,0x658803f83841dbcf7827541f33e1b6c0,w0F,w7M,w7N,w0T,w0K,w0r,w03,w0s,w2j,w0A,w2y]⟩,⟨[r4z,r6r,r6,r3,r8,r1,rc,r4A,r4,rg,rW,r2l,r1N,r26,r0,rZ],[25,0x2ef83ea92cc05299a2a35a71506a49e,0x4aff70014a311dcbf58bd740658e3a680,0x362e1db79743f9f42d2772872656a9c18,0x6f47b90234a45dcd7465b4390ab94ed20,wg8,0x55862ce745dd28d78583c01391add1ae0,0xbce14a416f7a639841990bc4b82e938,wg9,0x216ce78a0181f6196a37b0d7eb07e9d40,wga,wgb,wgc,0x3afc641853798423a3595f597eed57e00,wgd,-0x23ce0f737980afcda928e62fd85a6593a]⟩,⟨[r4z,r7l,re,r8,rc,r1,r6,r0A,r4,r9,rW,r2l,r1N,r3,r0,rZ],[3,w7O,w4D,wg6,wg3,w0F,w7P,w0S,wg4,wg5,w0r,w03,w0s,w7Q,w0A,w2y]⟩,⟨[r4z,r4A,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r2l,r1N,r9T,r0,rZ],[15,wnl,wnm,0x6e0d77bac055b76a6662d2ced3af6bfc0,0x7ebd86f2a2dc7edbcc18836d198518fc,waQ,0x9048ae5c6b00670b5a4f21da022845290,0xd01476c0d5bbdaf15633e1ae714ef3300,0x5292de291fbb6a2693afe2c921cbd5b80,wfS,waR,w7K,waS,wnn,wfT,wno]⟩,⟨[r4z,r7U,ru,rk,r7V,r8,r1,re,rb,r6,rW,r2l,r1N,rc,r5c,rZ],[27,w6s,wnp,wnq,wnr,wns,w7R,wnt,w6t,wnu,w6u,w6v,w6w,wnv,waO,wnw]⟩,⟨[r4z,ru,rk,r7V,r8M,r1,r7,re,rc,rb,r1e,rW,r2l,r7W,r0,rZ],[15,0x4fde7ec3837e7b6bab1fa9cd3e04b81e0,0x3f86d821336130ecba199ba31b2c97570,wnx,wnx,waQ,0x5f17318d21b4212bfa4a638ed4d39960,0x2d9f64e8e876e0f44e61ffa6d01b97470,0x2cb5c5f94b2a28e1589de0437bc026560,0x36facaa77d0f844b84eface03c4ed8c40,0x920e7b748cbdf7ad20fd2527245f3f0,waR,w7K,waS,0x2134b42a14ef47885f75f9b02a5c14680,-0xd2ecd94d6619ad008d7fa10a16b88fd6]⟩,⟨[r4z,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rW,raW,r6A,r8M,r50],[9,wmw,wmx,wmy,wmz,wmA,waJ,wmB,wmC,waK,wmD,waL,waM,waN,waO,wmE]⟩,⟨[r4z,r7U,ru,rk,r7V,r8,r1,re,rb,r6,rW,raW,r6A,rc,r5c,r50],[27,w6s,wnp,wnq,wnr,wns,w7R,wnt,w6t,wnu,w6u,w6v,w6w,wnv,waO,wnw]⟩,⟨[r4z,r5c,r0A,rk,rc,r4,r1,r8L,rg,r3,rW,raW,r6A,r2,r0,r50],[3,wN,wmF,w6q,w2j,w0K,w0F,w6q,w7H,wfQ,w0r,w03,w0s,wfR,w0A,wmG]⟩,⟨[r4z,rag,r6,r7,re,r1,ru,r0A,r4,r9,rW,raW,r6A,r8,r0,r50],[1,w2k,0x6bfba562572f2f9bbea9a98c5bf76420,0xa9f81a312a8093a875405a57ec48500,w4C,wQ,0x22348faf0effcef5d93454a3304a3520,w0S,w00,wR,w8,wo,wp,waP,w0l,w27]⟩,⟨[r4z,r3K,rc,rk,r5c,r1,r2,r4,rg,r3,rW,raW,r6A,r0A,r0,r50],[45,wmX,0xefed0152c566a095ff3388f421691ef40,wny,wmY,wmZ,0x5215b0b7c78c54effdbeb91d45ffdad40,wn0,0xe821682a2b9b02b84357698cdd6ebcc00,0x2199f270e371c10f171fbdb06161545f0,wn1,wn2,wn3,wn4,wn5,wn6]⟩,⟨[r4z,rah,re,r7,r68,r1,r6,rk,r4,r9,rW,raW,r6A,r8,r0,r50],[1,w2k,wn7,wn8,wfU,wQ,wfV,w7L,w00,wR,w8,wo,wp,w7L,w0l,w27]⟩,⟨[r4z,r5d,r5c,rk,r2,r1,rc,r4,rg,r3,rW,raW,r6A,r0A,r0,r50],[25,wne,wnf,0xa360fe5f78ff908b8fb1c374b15f36ac0,0x5e9dc53e798f40f376a7d1d5677a599e0,wg8,0x4ed51db8d38e7e5db336b5999e8c70c00,wg9,0x140ac92d1ce4a125c59d9be404c527f80,0x474fcd46b941e6a17131502f69907c390,wga,wgb,wgc,wng,wgd,wnh]⟩,⟨[r4z,r4A,r5c,rk,r2,r1,rc,r4,rg,r3,rW,raW,r6A,r0A,r0,r50],[15,wnl,wnm,wny,0x33de4ffec7dda531bb33d6c1a967d5690,waQ,0x2f4cab6ee5557f050520d35c2beddd400,wfS,0xc0678b4aaef93e37691c3ef360fe4c80,0x2b320b296493b30f4b5097a3c7764a07c,waR,w7K,waS,wnn,wfT,wno]⟩,⟨[r2W,r6Y,rf,r2,r1,ra,r3,r1c,r5,ri,rb,r0c,rgK,r3S,rd,r0,r1l],[1,wnz,w3H,w4F,wQ,wT,wT,w5v,wN,w00,wR,w8,wo,wp,wT,w0x,w7S]⟩,⟨[r2W,rZ,r2,r3,r1,ra,rf,r1c,r5,ri,rb,r0c,r6K,r3S,rd,r0,r1l],[1,w6x,w4F,wT,wQ,wT,w3H,w5v,wN,w00,wR,w8,wo,wp,wT,w0x,w7S]⟩,⟨[r2W,r5,rd,rf,r8z,r33,ra,ri,r0k,r2,rb,rh,rou,r3S,r0d,r0,rlS],[1,wN,wT,0x820698e54a973869090d61e6fca7dec3,0x29f278b96d0282ea8da71aaa0bce7243,w28,wT,0x245c76889dde2ddc86631b7fcd9d9cfd,wQ,0xe3ba4ed409e54c06490e03f3f526e5c3,wR,w8,wo,wp,0x33b7a9a33fb687a1f5032bbd233bcf83,w0x,wnz]⟩,⟨[r2W,r2z,rq,r3,rr,r18,r2,r5,ry,r0k,rgL,rgD,r1n,r0,raX],[1,w1X,w6y,w00,w5u,w28,wnA,wN,wR,wQ,wp,w8,w00,w0l,wo]⟩,⟨[r2W,rd,rq,ri,r18,ra,r2,rf,r5,r0w,ry,r0k,rgL,rgD,r0Z,r0,raX],[1,wT,w2z,w3I,w28,wT,wnB,w00,wN,w6z,wR,wQ,wp,w8,w5v,w0l,wo]⟩,⟨[r2W,r2z,rq,r3,rN,r2,r18,rf,r5,rb,rg,r0k,rgL,rgD,r0Z,raX],[1,w1X,w6y,0x3ac48d6e6578a75845521403aa9154c0,w0x,w7I,w28,w1X,wN,w0l,w6A,wQ,wp,w8,w00,wo]⟩,⟨[r2W,r5,r7,rd,rU,rgE,ra1,r18,ra,rf,r0k,ry,r0c,r6A,r5g,r0,r5R],[3,w1N,w7T,w1U,wgf,w7U,wnC,wnD,w1U,w0T,w0F,w0K,w0r,w03,w0s,w0A,wnE]⟩,⟨[r2W,r0k,r2,rgF,r5,ra1,r18,rr,rU,r5R,ry,r0c,r6A,r5g,r0,rf],[1,wQ,w1U,w1X,wN,w00,w28,w6r,w3I,wnF,wR,w8,wo,wp,w0l,w00]⟩,⟨[r2W,r5,r3,r0k,rlT,rd,r18,ra,r5R,ry,ri,r0c,r6A,r5g,r2,r0,r7],[1,wN,w00,wQ,w5v,wT,w28,wT,w6x,wR,w3I,w8,wo,wp,w4B,w0l,wT]⟩,⟨[r2W,rN,rb,rd,rg,rgE,ra1,r18,ra,rf,r0k,r5,r0c,r6A,r5g,r7,r5R],[3,waV,w0A,w1U,wnG,w7U,wnC,wnD,w1U,w0T,w0F,w1N,w0r,w03,w0s,w7T,wnE]⟩,⟨[r2W,r0k,ra1,r2,rgF,r5,rN,r18,rg,rr,r5R,rb,r0c,r6A,r5g,rf],[1,wQ,w00,w1U,w1X,wN,w0x,w28,w6A,w6r,wnF,w0l,w8,wo,wp,w00]⟩]
theorem Qf:WidePrice73.allOkay73 16 C74=true:=by decide +kernel
abbrev C75:_L:=[⟨[r2W,rcg,rf,r0k,r3,r18,ra,rU,r2,r5,ry,r0c,r7W,r2o,rd,r0,r6e],[1,w5v,wnH,wQ,w7J,w28,wT,w3I,wnI,wN,wR,w8,wo,wp,wT,w0l,w6x]⟩,⟨[r2W,r7,rit,r0k,ri,r2,ris,r18,ra,rd,r5,ry,r0c,r7W,r2o,r0,r6e],[1,wT,w00,wQ,w3I,w4B,wnJ,w28,wT,wT,wN,wR,w8,wo,wp,w0l,w6x]⟩,⟨[r2W,r7,r3,r0k,ri,r2,r18,ra,riu,r5,ry,r0c,r7W,r2o,rd,r0,r6e],[1,wT,wnJ,wQ,w3I,w4B,w28,wT,w5v,wN,wR,w8,wo,wp,wT,w0l,w6x]⟩,⟨[r2W,rcg,rN,r18,rb,ra,r5,rg,r2,r3,rf,r0c,r7W,r2o,rd,r0k,r6e],[1,w5v,w0x,w28,w0l,wT,wN,w6A,wnI,w7J,wnH,w8,wo,wp,wT,wQ,w6x]⟩]
theorem Q0f:WidePrice73.allOkay73 16 C75=true:=by decide +kernel
abbrev C76:_L:=[⟨[r2W,r2,r1c,rf,rj,r20,r1,r01,r0b,r5,rb,r0c,rgK,r9P,ri,r0,r1l],[1,0x5d89f8964b38d7584aa8908a09103e60,0x4e0876c25ce47e5cfb28c36795547800,0xb5dc1698103592c02865fb1a3dbaf3c0,0x5b450c11d274cf794cf052e7f6004a20,wnK,wQ,wnK,0x3b728ef9fa2cb38ab6ccbeb958d6f540,0x1404e4205a160a19aaa8c3500c93620,wR,w8,wo,wp,0x1518d222c2e3d89aa46b65a3935ebfe0,w0x,0x5ece9f8a6a24575cc3b7fcaa961cf9cf]⟩,⟨[r2W,r2i,r9X,rf,rd,r2,r1,ra,r3,r01,r5,rb,rg,r0c,rgK,r9P,r0,r1l],[5,0x182797a2afe7124bcfe1320574747eb0,w29,w2O,w13,w2P,w1T,w13,w2Q,w29,w0S,w1H,w2R,w1v,w1w,w1x,w2S,w4G]⟩,⟨[r2W,rd,r2i,rf,r3,r2,r1,ra,r01,r9X,r5,rb,rg,r0c,rgK,r3S,r0,r1l],[5,w13,0x2e03cc8ef6c1ef2444bf829de67b525b,w2O,w2Q,w2P,w1T,w13,w29,w29,w0S,w1H,w2R,w1v,w1w,w1x,w2S,w4G]⟩,⟨[r2W,rd,rZ,rf,r3,r2,r1,ra,r01,r9X,r5,rb,rg,r0c,r6K,r3S,r0,r1l],[5,w13,w6B,w2O,w2Q,w2P,w1T,w13,w29,w29,w0S,w1H,w2R,w1v,w1w,w1x,w2S,w4G]⟩,⟨[r2W,r1q,r20,rf,r8z,r33,r01,r0k,r2,ri,rb,r0c,rou,r3S,rj,r0,r8b],[1,wgg,wN,wgh,wgi,w28,wN,wQ,wgj,wgk,wR,w8,wo,wp,wgl,w0x,0xcfe0279aed55b94320f04c6a76065a1]⟩,⟨[r2W,r1q,r20,rf,r01,r8z,r33,rb,r0k,ri,r2,r0c,r0m,r3S,rj,r0,riv],[1,wgg,wN,wgh,wN,wgi,w28,wR,wQ,wgk,wgj,w8,wo,wp,wgl,w0x,wnL]⟩,⟨[r2W,r1q,r20,rf,r01,r8z,r33,ri,r0k,r2,rb,r0c,r6K,r3S,rj,r0,r66],[1,wgg,wN,wgh,wN,wgi,w28,wgk,wQ,wgj,wR,w8,wo,wp,wgl,w0x,wnL]⟩,⟨[r2W,rq,r2,r4b,r1,ra,r3,rf,r5,ri,rb,roi,rm1,r5g,rbl,rd,r0,r1l],[1,w2z,w4F,w2l,wQ,wT,wT,w3H,wN,w00,wR,wnM,wo,wp,w8,wT,w0x,w7S]⟩,⟨[r2W,r2v,r2,rq,r1,ra,r3,r5,ri,rb,rf,rm1,r5g,roi,rd,r4b,r0,r1l],[1,w8,w4F,w2z,wQ,wT,wT,wN,w00,wR,w3H,wo,wp,w2l,wT,w2l,w0x,wgm]⟩,⟨[r2W,rq,r2,r1,ra,r3,rf,r5,ri,rb,rh9,rry,r1l,r2o,rd,r4b,r0,res],[1,w2z,w4F,wQ,wT,wT,w3H,wN,w00,wR,wo,w2l,w7S,wp,wT,w2l,w0x,w8]⟩,⟨[r2W,r2,rq,r1,ra,r3,rf,r5,ri,rb,rh9,rry,r1l,r2o,r2v,rd,r4b,r0],[1,w4F,w2z,wQ,wT,wT,w3H,wN,w00,wR,wo,w2l,wgm,wp,w8,wT,w2l,w0x]⟩,⟨[r2W,rq,r2,rlU,r1,ra,r9,rf,r5,ri,r4,r1l,r4b,r2o,rbl,rd,r0,raX],[1,w2z,wnN,wnM,wQ,wT,0x4e29874e95a025bb3ae08898bb6aea0,w00,wN,w3H,w2l,w7S,w2l,wp,w8,wT,w0l,wo]⟩,⟨[r2W,rq,rd,rwo,r18,rbl,ra,ri,rf,r5,r7,rhM,r0k,r4b,r2o,rb,r0,raX],[1,-0x12d9f08634e6cf44c1f705815c853818,waW,0x41f2e3c3b1738b2c627b6cbb68cd3f50,0x2347bace46463bacb88d4203c198a7f1,w8,waW,w00,w00,wN,w4B,0x36c2b1c7f677a01005523f5eb18dae35,wQ,0x3bea792b75b79ef7ac75be4740459a18,wp,wR,w0x,wo]⟩,⟨[r2W,rb,rq,rr,rf,rlU,r1,r2,r5,rU,r1l,r4b,r2o,rbl,rrz,r0,raX],[1,wR,w6y,w6r,w00,0x26e248b26f8a5bd7968fa4b5e9b4ca5d,wQ,w7I,wN,w00,0x72e5f25d6b84c59fc43304554d26e2cf,wR,wp,w8,w1X,w0x,wo]⟩,⟨[r2W,r2,rlU,r1,ra,r3,rf,r5,ri,rb,r1l,rq,r2o,r2v,rd,r4b,r0,raX],[1,w4F,w2l,wQ,wT,wT,w3H,wN,w00,wR,wgm,w2z,wp,w8,wT,w2l,w0x,wo]⟩,⟨[r2W,r5W,r7,rb,r01,rf,rd,r1,ra,r2P,r1l,r16,r5,rh,rxo,r3S,r0,r50],[3,0x13dad9da1ffc9df74805dc2c0baf2f220,0x25446aad0307dc7982ce349e709f70cc0,w0K,w00,w0T,w1U,w0F,w1U,0x9795c481f949c6603670b1e0103cfbe0,0x1278cdf6cbecf07a5cbe153cc4488ee2d,-0xefa9e4add6de7bdeb1d6f91d01166860,w1N,w0r,w03,w0s,waV,w7V]⟩,⟨[r2W,rf,r16,r7,r2P,rd,r1,ra,ret,r1l,r5,r01,ry,r0c,r6A,r5g,r0,r5R],[3,w0T,waX,0x2ac5acafc0e127d16a8499123fad07940,0x17d2f41f81b7ef0563b682d63da568180,w1U,w0F,w1U,w7W,waY,w1N,w3I,w0K,w0r,w03,w0s,w0A,w7V]⟩,⟨[r2W,r01,r1l,rU,r2,r5,r1,ra,rd,r0r,r5R,r16,ry,r0c,r6A,r5g,r0,rf],[5,0x2567f375408b0bd929ad911e012540,w4G,0x3705909dc480d75cd4681bfae0e7acd40,w7W,w0S,w1T,w13,w13,-0x125668b4d9b99a395cf1d5b5efad33800,w6B,w6z,w1H,w1v,w1w,w1x,w4E,wnk]⟩,⟨[r2W,rf,r16,rd,r9c,r1,rlV,r5,r1l,r7,r0d,ry,r0c,r6A,r5g,ra,r0,r5R],[3,w0T,waX,w1U,w7U,w0F,w7W,w1N,waY,w7T,wgf,w0K,w0r,w03,w0s,w1U,w0A,w7V]⟩,⟨[r2W,rN,r16,rb,r2P,rd,r1,ra,rg,r1l,r5,r7,rf,r0c,r6A,r5g,ret,r5R],[3,waV,waX,w0A,w7U,w1U,w0F,w1U,wnG,waY,w1N,w7T,w0T,w0r,w03,w0s,w7W,w7V]⟩,⟨[r2W,rf,r16,ra,rd,r3,r2,r1,r01,r5,r1l,rb,rg,rh,r1N,r1j,r0,r9y],[5,w2O,w6z,w13,w13,w2Q,w2P,w1T,w29,w0S,w4G,w1H,w2R,w1v,w1w,w1x,w2S,w6B]⟩,⟨[r2W,rcS,r16,r5,rU,r83,r1,ra,rr,rcT,r1l,r01,ry,r0c,r7W,r2o,r0,r6e],[1,wnO,wnP,wN,0x49920b8dd05e62ca67e9e83c56607220,waW,wQ,wnQ,0x2c4278d0584254a431d5b50310185a60,wnR,wnS,wnT,wR,w8,wo,wp,w0l,wnU]⟩,⟨[r2W,ra,rd,r5,riq,r9c,r16,r1,rf,r1l,r7,r0d,ry,r0c,r7W,r2o,r0,r6e],[3,w1U,w1U,w1N,w7W,w7U,waX,w0F,w0T,waY,w7T,wgf,w0K,w0r,w03,w0s,w0A,w7V]⟩,⟨[r2W,rcS,r16,r5,r2P,r83,r1,ra,rr,rcT,rN,rg,rb,r0c,r7W,r2o,r1l,r6e],[1,wnO,wnP,wN,wnT,waW,wQ,wnQ,0x4e748a68fbdb575fb6cbec6ce933d200,wnR,w0x,w6A,w0l,w8,wo,wp,wnS,wnU]⟩,⟨[r2W,r14,rH,r7,r20,r3,r4f,r18,rf,r0k,rb,r01,rh,r0m,r2n,r16,r7N],[27,w6s,wnV,wnW,waZ,wnX,wnY,wb0,wnZ,w7R,w6t,wo0,w6u,w6v,w6w,wo1,-0x3923e32a3c6e6ab2e03bce024d594aa8e]⟩,⟨[r2W,r8h,r7,rak,r3,r16,r18,r0k,res,r4,r9,rf,r0m,r2n,rH,r0,r7N],[3,w3G,w7X,w7Y,w7Z,w80,w4H,w0F,w0r,w0T,w0K,w81,w03,w0s,w6C,w0A,w2y]⟩,⟨[r2W,rgD,r7,rak,r3,r16,r18,r0k,rf,r4,r9,r8h,r0m,r2n,rH,r0,r7N],[3,w0r,w7X,w7Y,w7Z,w80,w4H,w0F,w81,w0T,w0K,w3G,w03,w0s,w6C,w0A,w2y]⟩,⟨[r2W,ral,r0k,r2P,r4f,r18,r2,res,rr,r4,r9,r40,r0m,r2n,r16,r0,r7N],[9,wo2,waJ,wo3,wo4,wo5,wo6,waL,wo7,wo8,wo9,woa,waM,waN,wob,waK,woc]⟩,⟨[r2W,rgD,r0k,r2P,r4f,r18,r2,r40,rr,r4,r9,ral,r0m,r2n,r16,r0,r7N],[9,waL,waJ,wo3,wo4,wo5,wo6,woa,wo7,wo8,wo9,wo2,waM,waN,wob,waK,woc]⟩,⟨[r2W,r70,r4f,r7,r16,r71,r18,r0k,rf,r3,r4,r9,rh,r0m,r2n,r0,r7N],[3,w1N,w4I,w4J,w4K,w2j,w4L,w0F,w4M,w4N,w0T,w0K,w0r,w03,w0s,w0A,wod]⟩,⟨[r2W,r70,r0k,r3,r71,rf,r16,r18,r7,r4f,r4,r9,rh,r0m,r2n,r0,r7N],[3,w1N,w0F,w4N,w2j,w4M,w4K,w4L,w4J,w4I,w0T,w0K,w0r,w03,w0s,w0A,wod]⟩,⟨[r2W,r14,r01,r3,r2,rf,r18,r4f,r0k,r16,rb,rg,r0c,r6D,r3S,r20,r66],[27,w6s,woe,wof,wog,woh,wb0,woi,w7R,woj,w6t,wok,w6u,w6v,w6w,waZ,wgn]⟩]
theorem Qg:WidePrice73.allOkay73 17 C76=true:=by decide +kernel
abbrev C77:_L:=[⟨[r2W,r8h,r16,r7,rak,r3,r18,r0k,rf,r4,r9,r0c,r6D,r3S,rH,r0,r66],[3,w3G,w80,w7X,w7Y,w7Z,w4H,w0F,w81,w0T,w0K,w0r,w03,w0s,w6C,w0A,w6D]⟩,⟨[r2W,ral,r2,r0k,r5u,rH,r18,rf,rj,r4,r9,r0c,r6D,r3S,r16,r0,r66],[3,w3G,wgo,w0F,wgp,wgq,w4H,wol,wgr,w0T,w0K,w0r,w03,w0s,wgs,w0A,w6D]⟩,⟨[r2W,r70,r7,r0k,r16,r71,r18,r3,r4f,r4,r9,r0c,r6D,r3S,rf,r0,r66],[3,w1N,w4J,w0F,w4K,w2j,w4L,w4N,w4I,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E]⟩,⟨[r2W,r70,r3,r0k,r71,r16,r18,r7,r4f,r4,r9,r0c,r6D,r3S,rf,r0,r66],[3,w1N,w4N,w0F,w2j,w4K,w4L,w4J,w4I,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E]⟩,⟨[r2W,r14,r01,r3,r2,rf,r18,r0k,r16,r4f,rb,rg,r0c,r6K,r3S,r20,r80],[27,w6s,woe,wof,wog,woh,wb0,w7R,woj,woi,w6t,wok,w6u,w6v,w6w,waZ,wgn]⟩,⟨[r2W,r8h,r16,rf,rak,r3,r18,r0k,r7,rH,r4,r9,r0c,r6K,r3S,r0,r80],[3,w3G,w80,w81,w7Y,w7Z,w4H,w0F,w7X,w6C,w0T,w0K,w0r,w03,w0s,w0A,w6D]⟩,⟨[r2W,ral,rf,r0k,r5u,r2,r18,rH,rj,r4,r9,r0c,r6K,r3S,r16,r0,r80],[3,w3G,wol,w0F,wgp,wgo,w4H,wgq,wgr,w0T,w0K,w0r,w03,w0s,wgs,w0A,w6D]⟩,⟨[r2W,r70,r4f,r3,r16,r71,r18,r7,r0k,r4,r9,r0c,r6K,r3S,rf,r0,r80],[3,w1N,w4I,w4N,w4K,w2j,w4L,w4J,w0F,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E]⟩,⟨[r2W,r70,r7,r0k,r71,r3,r18,r16,r4f,r4,r9,r0c,r6K,r3S,rf,r0,r80],[3,w1N,w4J,w0F,w2j,w4N,w4L,w4K,w4I,w0T,w0K,w0r,w03,w0s,w4M,w0A,w6E]⟩,⟨[r2W,r01,r16,r3,r0f,r2,rmK,ra,rf,rd,r5,rb,rg,r0c,r1N,r1j,r0,r7O],[5,w29,w6z,w2Q,wom,w2P,w6B,w13,w2O,w13,w0S,w1H,w2R,w1v,w1w,w1x,w2S,won]⟩,⟨[r2W,rd,r2,r01,r0f,r16,r3,ra,r5,r7O,rf,rb,rg,rh,r1N,r1j,r0,rmL],[5,w13,w2P,w29,wom,w6z,w2Q,w13,w0S,won,w2O,w1H,w2R,w1v,w1w,w1x,w2S,w6B]⟩,⟨[r2W,r14,r0f,r20,r7,r4f,rH,rf,rb,r3,r7O,r01,r0c,r1N,r1j,r16,ra8],[27,w6s,-0x90a567ab4df59be25c52115a0a11bcfc,waZ,wnW,wnY,wnV,wnZ,w6t,wnX,wb0,wo0,w6u,w6v,w6w,wo1,wgn]⟩,⟨[r2W,r8h,r7,r0f,r3,r16,rak,r7O,rf,r4,r9,r0c,r1N,r1j,rH,r0,ra8],[3,w3G,w7X,wb1,w7Z,w80,w7Y,w4H,w81,w0T,w0K,w0r,w03,w0s,w6C,w0A,w6D]⟩,⟨[r2W,ral,r0f,r7O,r5u,re,rf,rH,r2,r4,r9,r0c,r1N,r1j,r16,r0,ra8],[3,w3G,wb1,w4H,wgp,wgr,w6C,wgq,wgo,w0T,w0K,w0r,w03,w0s,wgs,w0A,w6D]⟩,⟨[r2W,r70,r4f,r7,r16,rf,r71,r0f,r7O,r3,r4,r9,r0c,r1N,r1j,r0,ra8],[3,w1N,w4I,w4J,w4K,w4M,w2j,wb1,w4L,w4N,w0T,w0K,w0r,w03,w0s,w0A,w6E]⟩,⟨[r2W,r70,r0f,r7O,r3,r16,r7,rf,r71,r4f,r4,r9,r0c,r1N,r1j,r0,ra8],[3,w1N,wb1,w4L,w4N,w4K,w4J,w4M,w2j,w4I,w0T,w0K,w0r,w03,w0s,w0A,w6E]⟩,⟨[r2W,r01,r1Y,r3,rkH,r2,r16,ra,rf,rd,r5,rb,rg,r0c,r1N,r1j,r0,r7d],[5,w29,0x8edc40769f2b7731bd27f7da820b32c,w2Q,w6B,w2P,w6z,w13,w2O,w13,w0S,w1H,w2R,w1v,w1w,w1x,w2S,-0x12aa7e8ad676291578b335e249b2e51e3]⟩,⟨[r2W,r5,r1Y,ruG,rd,r4f,rf,r2,ra,r7d,r3,r01,ry,rh,r1N,r1j,r0,riz],[3,w1N,wQ,0xb04da84b3069f608cff63c0affb3fe40,w00,0x3ab8157293b878fefceeda28a090f300,0x57eeb83868542a72a23c99abd2d84740,0x1c93f161baab04449b7bb54ddaee8500,w00,-0x3dd0571778b0d00816eb6331f4c726d5,0xeb05bdbdc4226f07cce51633a044f140,w3I,w0K,w0r,w03,w0s,w0A,-0xc57decf54ae627e8a2eedf315d4ef6e]⟩,⟨[r2W,r5,r1Y,r2,r01,r16,ruH,ra,rf,r7d,ry,rd,rh,r1N,r1j,ri,r0,riz],[1,wN,w6F,wnB,w2l,-0x30eca88ad8245d1af1612c28042364e0,w2l,wT,w00,-0x28295184be385e39ee7d012a83c7e807,wR,wT,w8,wo,wp,0x1d6246b732bc53ac22a90a01d548aa60,w0l,0xd03965177990463e964d2b947f8a5ce]⟩,⟨[r2W,rN,r1Y,r2,r01,r3,r16,rH,ra,rb,rd,rg,r5,rh,r1N,r1j,rf,r7d],[1,w0x,w6F,woo,wop,woq,wor,wos,wb2,w0l,wb2,0x678ebdd3cabf77027be1dea10e600e90,wN,w8,wo,wp,wot,w82]⟩,⟨[r2W,rkI,r7d,r7,r4f,rf,r16,r20,r3,r0k,rH,r01,rb,r0c,r1N,r1j,r0],[3,0x22e1d87cda2ed6377440118cdc53599e,0xaa9281c4b88f2470cbeb36359594c4f7,0x2beb44be99b98ef83d5ff0c31948f40,0x4e3972aea38aa987f1853e5fb9eff200,0x10d0edb59bac6d2d022e71bed2d411100,0x9de1e1b53e73925749573b6143f5c340,w1N,0x54b0a1adb2ea427130febfa8663a8040,w0F,0x4180cc817ac41f029b0ab83ee2dab900,w00,w0K,w0r,w03,w0s,waV]⟩,⟨[r2W,r01,r16,r3,rH,reP,rf,ra,r2,rd,r5,rb,rg,r0c,r1N,r1j,r0,r0k],[1,wop,wor,woq,wos,w8,wot,wb2,woo,wb2,wN,wR,0x381cf73c6349bcdfef7d398dfeef890,w8,wo,wp,w0x,wou]⟩]
theorem Qq:WidePrice73.allOkay73 17 C77=true:=by decide +kernel
abbrev C78:_L:=[⟨[r2W,rq,r3,rd,r2,r6P,r1,ra,rf,r01,r5,rb,rg,riw,rm1,r5g,r8E,r0,r1l],[5,wb3,w2Q,w13,w2P,wb4,w1T,w13,w2O,w29,w0S,w1H,w2R,wov,w1w,w1x,w1v,w2S,w4G]⟩,⟨[r2W,rq,r3,rd,r2,r1,ra,rf,r01,r5,rb,rg,rh9,rix,r1l,r2o,r6P,r0,res],[5,wb3,w2Q,w13,w2P,w1T,w13,w2O,w29,w0S,w1H,w2R,w1w,wb4,w4G,w1x,wb4,w2S,w1v]⟩,⟨[r2W,rq,r3,rd,r2,rlU,r1,ra,rf,rp,r5,rb,rg,r1l,rDU,r2o,rbl,r0,raX],[5,wb3,w2Q,w13,w2P,wov,w1T,w13,w2O,w29,w0S,w1H,w2R,w4G,wb4,w1x,w1v,w2S,w1w]⟩,⟨[r2W,rb,rq,r3,r9c,r3n,riy,r18,ri,r2,r8E,r0k,rT,r2o,rrz,r63,r0,raX],[1,0x3b16f28786001467289ad847d7168340,0x58274ddccd005973b214b71f0c7d9098,0x6ae43b39da97dd906107e910a72dacc0,w0S,wN,0x142129675840bb3cb4c610e7d0c49dd,0x1e3f707470360cdd8b5bbdc9cd67807d,w5u,0x126ca320b6466c06b94118d4897344f40,w8,wQ,wna,wp,0xff10d7655441eefcf9a7c925d23b1ac0,0x9b03e9054fb713c87cbdbe1da3ca04c0,0x22f994be6b0fb3f2538d50dab88ebe00,wo]⟩,⟨[r2W,rq,rx,rd,r2,r6P,r18,ra,rf,r01,r5,rb,r0b,r1n,r0k,rgL,r8E,r0,raX],[7,0x9e8482967df925239066acef40f394d4,0x174ca3649fe12468cb0fd6b04e0443c4c,wow,0x5d9b2bd2fc6962b54f182a2a266bd5144,wox,0x669c4cc200ebc062c3faecaaaf0ecac3,wow,0x3dd57177d0d233d0210c95daf763633cc,0x9059cee1eaffe15647e1e16f9c1dccd4,woy,woz,0x79166aa820b1df2b5953be6b43f0039c,0x1f3484f296afb9a3976947f83ed446b4,woA,woB,wox,woC,woD]⟩,⟨[r2W,r0b,r2v,r3,rr,rq,r2,r5,ry,r0f,rex,r1n,rew,rT,r0d,r4b,r0,r5H],[1,w1X,w8,w00,w5u,w6y,wnA,wN,wR,wgt,wp,wgu,wo,w03,0xb1fef744d6a2c6e299c8db30a087c14,w2A,w0l,w8]⟩,⟨[r2W,r2z,r2v,r3,rN,rr,rq,r2,r5,rb,rg,r0f,rex,r8,rew,rT,r4b,r5H],[1,w1X,w8,w00,w0x,w5u,w6y,woE,wN,w0l,w6A,wgt,wp,wgu,wo,w03,w2A,w8]⟩,⟨[r2W,rd,r2v,r9,rq,ra,r2,rf,r5,r0w,r4,r0f,rex,r0Z,rew,rT,r4b,r0,r5H],[1,wT,w8,wR,w2z,wT,woF,w00,wN,woG,w00,wgt,wp,woH,wo,w03,w2A,w0l,w8]⟩,⟨[r2W,rd,r2v,r3,rr,r1Y,ra,rf,r5,ry,rq,rex,rhM,rew,rT,r0d,r4b,r0,r7d],[1,wT,w8,wnN,0xa63d7446f77abfacecaec723ba7db900,w6F,wT,0x259b26f0faa698a2c1b6430fc7c2c0,wN,wR,w2z,wp,woI,wo,w03,w3I,0x2f8f43901cb3f3993b67829050dec7c9,w0l,w82]⟩,⟨[r2W,r2z,r2v,r3,rr,rgG,r5F,r2,r5,ry,rq,r1n,r1Y,rew,rT,rex,r0,r7d],[1,0xceed6fcaed71c11ae60401cdf10baac,w8,w00,w5u,w2A,0x2bac9f576e0d3036bf3532f66893a2e,0x6e4cbcd6ad88b1b58a707a0a11c6052,wN,wR,0x7714db9eb32132543a78971661a1b3c,w00,w6F,wo,w03,wp,w0l,w82]⟩,⟨[r2W,r2z,r2v,r3,rN,rr,r1Y,r2,r5,rb,rg,rq,rex,r8,rew,rT,r4b,r7d],[1,w1X,w8,w00,w0x,w5u,w6F,woE,wN,w0l,w6A,w6y,wp,wgu,wo,w03,w2A,w82]⟩,⟨[r2W,rd,r2v,r9,r1Y,ra,r2,rf,r5,r0w,r4,rq,rex,r0Z,rew,rT,r4b,r0,r7d],[1,wT,w8,wR,w6F,wT,woF,w00,wN,woG,w00,w2z,wp,woH,wo,w03,w2A,w0l,w82]⟩,⟨[r2W,rd,r2v,r2,reP,ra,rf,r5,r1n,rb,rq,rex,r0Z,rew,rT,ri,r4b,r0,r0k],[1,wT,w8,0x7c4e00c8deafdc2dd84288a20b45925b,w8,wT,w00,wN,0x29421438db6fcfa3b34c0031b5ea973b,wR,w2z,wp,0x245f7bc3f215cd47ff9df7a82a33e89b,wo,w03,0x58ff7ba26b5163714ce46d985043e0a,w2A,w0x,wou]⟩]
theorem QE:WidePrice73.allOkay73 18 C78=true:=by decide +kernel
abbrev C79:_L:=[⟨[r2W,r0k,rq,r2P,r6P,rd,ra,r3,rf,r8,rb,rjS,r2,r5,r8E,rhN,r01,r1I,r0,r5H],[1,wQ,woJ,woK,0xde642f53531240b0916058bef8773c1,wb5,wb5,woL,woM,woN,wR,wo,woO,wN,w8,wp,woP,w03,w0x,woQ]⟩,⟨[r2W,r0k,rq,r0b,r6P,rd,ra,rx,rf,r8,rb,rm2,r2,r8E,r5,rew,r01,r1I,r0,r5H],[1,wQ,woR,woS,0x6852c5e3ab068695d1d288041fc88fa,wb6,wb6,woT,woU,woV,wR,wp,woW,w8,wN,wo,woX,w2A,w0x,woY]⟩,⟨[r2W,rq,r2,r4b,rf,ra,r3,r0k,r5,ri,rb,rhN,rhM,rjS,rbl,r1I,rd,rT,r0,r5H],[1,w2z,w4F,woI,w3H,wT,wT,wQ,wN,w00,wR,wp,0x21a9009ae782cf8e32517d0461575408,wo,w8,w03,wT,w2A,w0x,w8]⟩]
theorem Q0m:WidePrice73.allOkay73 19 C79=true:=by decide +kernel
abbrev C80:_L:=[⟨[r2W,rq,r3,rd,r2,r6P,r01,ra,rf,r0k,r5,rb,rg,rm2,rjR,rh,r8E,rrg,rjL,r0,r5H],[5,wb3,w2Q,w13,w2P,woZ,w29,w13,w2O,w1T,w0S,w1H,w2R,w1x,w1w,0x2ef4adf6ef13817513ca97627c73ce8,woZ,w7K,0x2bb869d88db5b9b0e9bca130e40da756,w2S,0x13395acb4d15548caa705dda2434f050f]⟩,⟨[r2W,r0k,rq,r4b,rX,r10,rd,ra,r3,rf,r8,rb,rDV,r2,r5,ra2,rox,rp,r6b,r0,r5H],[1,wQ,woJ,w03,woK,w8,wb5,wb5,woL,woM,woN,wR,wo,woO,wN,w8,wp,woP,w2A,w0x,woQ]⟩,⟨[r2W,r0k,rq,r4b,r0b,r10,rd,ra,rx,rf,r8,rb,rex,r2,ra2,r5,rjR,rp,r6b,r0,r5H],[1,wQ,woR,w2A,woS,w8,wb6,wb6,woT,woU,woV,wR,wp,woW,w8,wN,wo,woX,w03,w0x,woY]⟩,⟨[r2W,r0k,rq,r1n,r4b,r3,r10,rd,ra,rf,r0Z,rb,rex,r2,r5,rjR,r5Y,rp,ra2,r0,r5H],[1,wQ,0x10e119c4599506de71e61bd3eda9a760,0xd1b63c0f34a615152de2a2b201d2eee,w2A,0x1e1e4ba7ac95cacf0f7f69916bb6e304,w8,wp0,wp0,0x39f5d48430feeaaf6be6ddab8522897c,0x1e27a5a489e5ed9205c9d4f5b3372c54,wR,wp,0x65b7480b1d3f84128ca2f974fa7c6818,wN,wo,w03,0x149f1d8dfcfffb9e9c8dfba23adfaf8c,w8,w0x,w1v]⟩,⟨[r2W,r0k,rq,r2,r4b,rX,r10,rd,ra,r3,rf,rb,r5,ra2,rjR,rm2,r6b,rp,rbl,r0,r5H],[7,woA,0x12333d9f467d46ba27feabf4eccf500a8,0x2b0e1de08833f19cc70f78e48dcba1c40,wp1,0xc667bc31d51c132de68de0a65e1c9de0,0x5b6d3ef596758c1e9d20d3e73d25b077,wp2,wp2,0xc3ebc9f1310dcaee0e1450af557c2840,0x1a4a11741de032b8751b7a1fb4075cf40,woz,woy,0x1e37ddf99cdd8826ef7f256f9778f965,woD,woB,0x98dc2db2012e28bf9d3a325e6e04ba1,0xcd844b110505a77c7543fb8e31fb5280,wp1,woC,0x1b8027afb54e1b2ffedca5490771f6395]⟩]
theorem Q03:WidePrice73.allOkay73 20 C80=true:=by decide +kernel
abbrev C81:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem QH:WidePrice73.allOkay73 1 C81=true:=by decide +kernel
abbrev C82:_L:=[⟨[r2,rgP,r5y],[2,1,1]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem Q0t:WidePrice73.allOkay73 2 C82=true:=by decide +kernel
abbrev C83:_L:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rhY,reA],[-1,1]⟩,⟨[r0s,r7C],[1,-1]⟩,⟨[r0s,rbq],[1,1]⟩,⟨[r8T,r0s],[-1,1]⟩,⟨[r8T,r7C],[1,-1]⟩,⟨[r8T,rbq],[1,1]⟩,⟨[r0s,rbr],[1,1]⟩,⟨[r8U,rbr],[1,1]⟩,⟨[r0s,r8V],[1,1]⟩,⟨[r8U,r8V],[1,1]⟩,⟨[r7C,r8V],[1,1]⟩,⟨[r0s,r8W],[1,1]⟩,⟨[r8U,r8W],[1,1]⟩,⟨[r7C,r8W],[1,1]⟩]
theorem Qo:WidePrice73.allOkay73 3 C83=true:=by decide +kernel
abbrev C84:_L:=[⟨[reB,rkj,rdW,rkk,rfE,rkl],[4,8,-4,4,8,1]⟩]
theorem Q0z:WidePrice73.allOkay73 5 C84=true:=by decide +kernel
abbrev C85:_L:=[⟨[r75,r4D,r5q,rmi,rc4,r8G,rmj],[10,-6,-6,10,2,12,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Q0u:WidePrice73.allOkay73 6 C85=true:=by decide +kernel
abbrev C86:_L:=[⟨[r1o,rgV,rfF,rgW,r5q,rg,rgX,rgY],[22,17,62,1,-62,2,2,-4]⟩]
theorem Q0s:WidePrice73.allOkay73 7 C86=true:=by decide +kernel
abbrev C87:_L:=[⟨[r2m,r5e,r3,r5w,r27,r7,r5x,r2,rgZ],[2,4,1,1,43,2,1,51,-1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rh0,r8G],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rh1,r3,r6o,r6w,r6x,r9u],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r2m,r9g,r27,r2,r3,roN,r7,roO,roP],[2,-6,6,14,6,10,2,12,1]⟩,⟨[r44,ra4,r7,roQ,r3,ras,rkm,rg,roR],[-6,6,6,10,2,12,2,14,1]⟩]
theorem QX:WidePrice73.allOkay73 8 C87=true:=by decide +kernel
abbrev C88:_L:=[⟨[rmk,rhZ,rml,rmm,rc6,ra,r1r,rmn,rfG,ri0],[16,2,-6,6,6,14,2,1,12,6]⟩,⟨[r5m,ra,r7L,r0d,r3,rc7,r7,r9u,rcH,rcI],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[r2,r4D,rfH,r8G,r1r,reC,rdX,reD,r2O,rfI],[14,-6,6,12,6,2,16,6,2,1]⟩,⟨[r44,r9v,rg,rkn,rko,r1,r9M,rkp,ras,rkq],[-4,24,56,20,8,8,4,24,8,-1]⟩,⟨[r44,r54,rg,rmo,r3,rmp,r9M,rdY,ras,rmq],[-6,10,2,10,14,2,6,6,12,1]⟩,⟨[r5m,r7L,r0d,r3,rc7,r7,r9u,rcH,ra,rcI],[6,2,10,6,-6,2,12,10,14,1]⟩,⟨[r2,r4D,rfH,r8G,r1r,rdX,reD,r2O,reC,rfI],[14,-6,6,12,6,16,6,2,2,1]⟩]
theorem QV:WidePrice73.allOkay73 9 C88=true:=by decide +kernel
abbrev C89:_L:=[⟨[r3A,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1b,r0],[1,w4O,w2a,w0B,w0b,w2b,wU,wt,w3i,wh,wi,wj,wk,wX]⟩,⟨[r3A,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w4O,w2a,w0B,w0b,w2b,wU,wX,w2m,wh,wi,wj,wk,wt]⟩,⟨[r3A,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,rF,r1S,r0],[1,w4O,w2a,w0B,w0b,w2b,wU,wt,w3i,wh,wi,wj,wk,wX]⟩,⟨[r3A,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r1S],[1,w4O,w2a,w0B,w0b,w2b,wU,wX,w2m,wt,wh,wi,wj,wk]⟩,⟨[r3A,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,r4Z,r1b,r0],[1,w4O,w2a,w0B,w0b,w2b,wU,wt,w3i,wh,wi,wj,wk,wX]⟩,⟨[r3A,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r4Z,r1b],[1,w4O,w2a,w0B,w0b,w2b,wU,wX,w2m,wt,wh,wi,wj,wk]⟩,⟨[r3A,r0F,r6,rc,r1,r2,r5,ry,rg,ro,rh,r4Z,r1S,r0],[1,w4O,w2a,w0B,w0b,w2b,wU,wt,w3i,wh,wi,wj,wk,wX]⟩,⟨[r3A,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r4Z,r1S],[1,w4O,w2a,w0B,w0b,w2b,wU,wX,w2m,wt,wh,wi,wj,wk]⟩,⟨[r3A,ru,rc,r1,ri,re,r6,rb,r1e,r0h,r15,r4Z,rk,r0a,r0,rO],[3,w6G,w4P,w0L,wgv,wgw,wgx,wgy,wU,w0y,w0z,w0C,w6G,w0D,wgz,wp3]⟩,⟨[r3A,ru,rc,r1,ri,re,r6,rb,r1e,r0h,r15,r4Z,rk,r1S,r0,rO],[3,w6G,w4P,w0L,wgv,wgw,wgx,wgy,wU,w0y,w0z,w0C,w6G,w0D,wgz,wp3]⟩,⟨[r3A,r1e,ru,rc,r1,ri,re,r6,rb,r0h,roS,r5N,rk,r3N,r0,rbs],[3,wU,w6G,w4P,w0L,wgv,wgw,wgx,wgy,w0y,w0z,w0C,w6G,w0D,wgz,0x1f1635dcc858e8611d3f440]⟩,⟨[r3A,r0b,rk,r0n,r1,r2,r5,ri,rb,r0h,r1V,r11,r0J,r3N,r0,r8H],[1,w0m,w1V,w0B,w0b,w2B,wU,w83,wt,wh,wi,wj,w4Q,wk,wt,wb7]⟩,⟨[r3A,rk,r0n,r1,r2,r5,ri,rb,r0b,r0h,r1V,r11,r0J,r1S,r0,r8H],[1,w1V,w0B,w0b,w2B,wU,w83,wt,w0m,wh,wi,wj,w4Q,wk,wt,wb7]⟩,⟨[r3A,rk,r0n,r1,r2,r5,ri,rb,r0b,r0h,r1V,r4Z,r0J,r3N,r0,r8H],[1,w1V,w0B,w0b,w2B,wU,w83,wt,w0m,wh,wi,wj,w4Q,wk,wt,wb7]⟩,⟨[r3A,rk,r0n,r1,r2,r5,ri,rb,r0b,r0h,r1V,r4Z,r0J,r1S,r0,r8H],[1,w1V,w0B,w0b,w2B,wU,w83,wt,w0m,wh,wi,wj,w4Q,wk,wt,wb7]⟩,⟨[r3A,r0b,rk,r0n,r1,r2,r5,ri,rb,r0h,r1V,roT,r0J,roU,r0,rc8],[1,w0m,w1V,w0B,w0b,w2B,wU,w83,wt,wh,wi,wj,w4Q,wk,wt,0xbecdcca254d0f423e6fc00]⟩]
theorem Qy:WidePrice73.allOkay73 16 C89=true:=by decide +kernel
abbrev C90:_L:=[⟨[r3A,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r15,r0O,r0a,r20,rO],[9,wgA,wgB,wgC,wgD,wgE,wgF,wgG,wgH,wgI,wgJ,wgK,wb8,wgL,wgM,wgN,wgO]⟩,⟨[r3A,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r15,r0O,r2,r0a,r0,rO],[3,wU,w2n,w2n,w4P,w2n,w0L,w2n,wgP,wgQ,w0y,w0z,w0C,wgR,w0D,w0U,wgS]⟩,⟨[r3A,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[1,w18,0x2be10decc048ccc88ca6600,w6H,0x2a0fc84e50c04ee32c75a00,w0b,0x20fddef4c8d9b4e5320d200,0x4f4c71c304476a3bccd200,wt,0x280ea8b0eb5d5c881f8dc00,wh,wi,wj,w2o,wk,wX,w1y]⟩,⟨[r3A,r1x,r6,re,r1,ru,r8,r3,r4,r9,r0h,r15,r0O,rn,r0a,r0,rO],[1,w18,wgT,w2o,w0b,wgU,w84,0x2e7139f0e777d0d444d2e00,w2c,w1Y,wh,wi,wj,w1g,wk,wX,w1y]⟩,⟨[r3A,r7K,r6,re,r1,r4,rn,r1a,rc,rg,r0h,r15,r0O,r3,r0a,r0,rO],[5,0x19ad3a00c4871f270f2300,0xadbbb0c37e249db92fb9800,0x40311101eb51cde1a5d7800,w1I,w1o,0x4ed25ae9f3f6f95debabc00,0x3115b040d25c31877edd00,0xb1262379e311f3438226c00,0x73cb0728dc1eb55a2392800,w1J,w1K,w1L,0x6c14eeba054150567754400,w1M,w1Z,w2T]⟩,⟨[r3A,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,r0h,r15,r0O,re,r0a,r0,rO],[1,w18,wb9,w85,wba,w6H,w0b,wbb,0x2a0da3c4e4dfdd622fe0000,wbc,wh,wi,wj,w2o,wk,wX,w1y]⟩,⟨[r3A,r1k,re,r6,rg,r1,r3,r7,rc,r4,r0h,r15,r0O,rn,r0a,r0,rO],[3,w6I,w3J,wbd,w4P,w0L,0x5d73a4d1fc9c24da3180000,w3J,w2C,w15,w0y,w0z,w0C,wbe,w0D,w0U,w3j]⟩,⟨[r3A,r1y,re,rn,r6,r7,r1,r3,rg,r4,r0h,r15,r0O,rc,r0a,r0,rO],[3,wbf,w3J,w1g,wbg,0x5f2737a285a1ae6f290ec00,w0L,0x70245f626254f905d500000,w4P,w15,w0y,w0z,w0C,w2C,w0D,w0U,w3j]⟩,⟨[r3A,r00,r8,r3,r6,r1,rc,r1v,r4,r7,r0h,r15,r0O,rK,r0a,r0,rO],[5,wgV,wp4,0xefda1c6c93fcb69cd3d8580,0x145b47d359d557084788a800,w1I,wgW,wgX,w1o,0x3749bf746bab4eb346b9a00,w1J,w1K,w1L,wgY,w1M,w1Z,w2T]⟩,⟨[r3A,r00,r1K,r3,r8,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[5,wgV,wgX,0x6d339acacd3e51c7ee3df80,wp5,w1I,wgZ,wh0,w1o,wh1,w1J,w1K,w1L,wgY,w1M,w1Z,w2T]⟩,⟨[r3A,r00,r1p,r3,r8,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[5,0x2f4b03592bfa959ec09a40,wp6,0x649e22a22bd59752fe0e2c0,0x53e5a7bc684f8c3920c2700,w1I,wgZ,wh0,w1o,wh1,w1J,w1K,w1L,0x252bd5536a0179cc0802700,w1M,w1Z,w2T]⟩,⟨[r3A,r1w,r8,r3,r6,r1,rc,r00,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[65,0x6ddf9ba1aba2ec3f359700,0x53302a902f37e83b0ef1a000,0x5bf1fad40349e85e4ba44600,0x90761382bc1b39067f536000,wh2,0xa6b557d7ea7a586a7c926000,wh3,wh4,0x8ba1abdaf6d078e0828cd000,wh5,wh6,wh7,0x35cea7c3820133b75b056c00,wh8,wh9,wha]⟩,⟨[r3A,r1t,r8,r00,r3,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[35,wp6,0x2f6f4f953765b66b2a90d000,wp7,0x2eb3e4b3a59e2c78da352300,0x92f1b769356885010872b75e,0x5524dae83b097c7086ab3c00,0x5268adab0af84807636e0400,0x331b3e22d625642753120000,0x41f129e7afb0b35d6b04a800,0x750b7da5214cd2dac35f5e1,0xa652ac01c2389fd617c4d9,0x4d047e992b727213c39c135,0x1afe038748238e5b6fbcd000,0x25ed93174908958f8cc4453,0x66367c45ac4ac84ea6240000,-0x1d7b4b4af72c36cc0e44cc40]⟩,⟨[r3A,r1x,r6,r3,r8,r1,r9,rn,r4,r7,r0h,r15,r0O,re,r0a,r0,rO],[1,w18,wp8,0x37188ef19a4451e70981000,w84,w0b,w1Y,w1g,w2c,wp9,wh,wi,wj,w2o,wk,wX,w1y]⟩,⟨[r3A,rn,r1a,r6,r1,rc,re,r3,r4,r9,r0h,r15,r0O,r8,r0a,r0,rO],[1,w1g,w18,wbh,w0b,0x1361c2d7e5c8bd2eb091e00,w2o,0x126822184ee29292cf92e00,0x1bd4dff0e3f86a8c58ada00,0x477f6bc64d16155cc4da00,wh,wi,wj,0x9a0f5c049b2abaea5ad200,wk,wX,w1y]⟩,⟨[r3A,r3u,r6,r00,r1,rc,r8,r3,r4,rg,r0h,r15,r0O,re,r0a,r0,rO],[1,w6I,wbh,w6I,w0b,0x180df17bff36f2399971e00,0xe4d24646320e0b98e8d200,0x14be396a5b99ad184402e00,wt,0x686fcf6939a76a3924c00,wh,wi,wj,w85,wk,wX,w1y]⟩,⟨[r3A,r1k,r6,r3,re,r1,rc,rn,r4,r9,r0h,r15,r0O,r8,r0a,r0,rO],[3,w6I,wbd,wpa,w3J,w0L,0x3a254887b15a378c11b5a00,wbe,0x537e9fd2abe93fa50a08e00,0xd67e4352e74240164e8e00,w0y,w0z,w0C,0x1ce2e140dd18030bf107600,w0D,w0U,w3j]⟩,⟨[r3A,r1y,r6,rn,r3,r1,rc,re,r4,r9,r0h,r15,r0O,r8,r0a,r0,rO],[3,wbf,wbg,w1g,wpa,w0L,0x27748df74ba163606e35a00,w3J,0x662f5a6311a213d0ad88e00,0x20189ec5942cf82d0868e00,w0y,w0z,w0C,0x2f939bd142d0d7379487600,w0D,w0U,w3j]⟩,⟨[r3A,r00,r2N,r6,rx,r1,rr,rj,r4,r9,r0h,r15,r0O,r2,r0a,r0,rO],[1,w18,w3K,wbi,w0B,w0b,0x84c85b71f5da22693a7e000,w6H,w2c,w1Y,wh,wi,wj,0x1b77e6e86ae8bb0fcd65c00,wk,wX,w1y]⟩,⟨[r3A,r00,r0j,rk,r6,r1,r2,re,r4,r9,r0h,r15,r0O,r0r,r0a,r0,rO],[1,w18,0x67c5a2d9c65eb98be43f000,0x3db7ff14e17edc29b45f000,wbi,w0b,0xa040425a60c2dd7907e3c00,0x47105c5d145b463f861f000,w2c,w1Y,wh,wi,wj,w3K,wk,wX,w1y]⟩,⟨[r3A,r2y,re,rc,r0S,r1,r6,r4,r9,r0h,r15,r0O,r7,r0a,r0,rO],[1,w18,w2o,wba,w6H,w0b,wbb,wbc,wb9,wh,wi,wj,w85,wk,wX,w1y]⟩,⟨[r3A,r02,r4,r3,rc,r1,ru,r1v,r6,r8,r0h,r15,r0O,rK,r0a,r0,rO],[5,0x9e98e386088ed47799a40,w1o,0xf648159429fdbee8e27dc40,wgW,w1I,0x2e3aca63ead6643fa75e080,wpb,0x13041965ea3d55d77812e180,wp4,w1J,w1K,w1L,0x5a17a09fa4a52085ccc2d80,w1M,w1Z,w2T]⟩,⟨[r3A,rn,r1x,rk,r7,r1,r3,r8,r4,r9,r0h,r15,r0O,r6,r0a,r0,rO],[1,w1g,w18,w2o,wp9,w0b,0x4a5a7a722da9a94454db400,w84,w2c,w1Y,wh,wi,wj,wp8,wk,wX,w1y]⟩,⟨[r3A,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[5,wgX,wh0,wgV,w0U,w1I,wp5,wgZ,w1o,wh1,w1J,w1K,w1L,wgY,w1M,w1Z,w2T]⟩,⟨[r3A,r1a,r6,r8,r3,r1,rn,rc,r4,r7,r0h,r15,r0O,re,r0a,r0,rO],[1,w18,wbh,wpc,wpd,w0b,w1g,w1Y,wt,wpe,wh,wi,wj,w2o,wk,wX,w1y]⟩,⟨[r3A,r02,r1p,r3,re,r1,r6,r8,rr,r4,r9,r0h,r15,r0O,r0a,r0,rO],[11,whb,0x779e439c249ee77db00000,0x8f781aebcb5101b559eb000,0xb7cc06adbcc582c0c7a0c00,0x2e2eb5fc7e7fef4977af066e,0x256322e271881709cca3f000,0x13f1dee8a0a4d8182b4b5000,0x130ea01e32a0edee785c9400,0x20758fea0ab4cb50965ba800,0x1065af95f349f4fb15d9a800,0x24c918dc20689a0a3d671d9,0x3445de49b211cbd5927111,0x18349cd10da7a03218e7e8d,0xbeb94a0eb11539384032bb,0x201fc0a82ed5acab01040000,-0x94401b879918d9096c52a40]⟩,⟨[r3A,r1w,r8,r3,r6,r1,rc,r02,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[125,0x103657024d9698d9c519700,0xb2c446e6d71af90f75e41000,0xd0c288da7f0d166f09844600,0x1120d5ae9219f0b53514db000,0x20cccfcc0e350b67167508ee2,0x14459d600461e200fce311000,wh3,0xb685ddea2160f7fa28ae0000,0x11409b8537e9423497d3df000,0x1a2047796e4a4a7e8b9c24ff,0x25202af73feca3ad80bbf07,0x113100d479b2b052203bfb2b,0x8a3c6d6115227aef09247800,0x87750d532967cd00ad9864d,0x16d0bbbd442c1eff4515c0000,-0x694a9f304e30316b0e636bc0]⟩,⟨[r3A,r1k,r8,r3,re,r1,r6,rn,rr,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,w6I,w2C,wpf,w3J,w0L,wbd,wbe,wpg,w2U,w2V,w0y,w0z,w0C,w0D,w0U,w3j]⟩,⟨[r3A,r1t,r8,r02,r3,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[65,wpb,0x6510980dab21012301220800,wp7,0x691c2bb6e37fc38139252300,wh2,0x9e1fdfaf49119df58c629400,0x990b8bab5d83f37b6f832c00,wh4,0x7a76bb89b3ff03f6a22d3800,wh5,wh6,wh7,0x46aab4e959a6a28aaf925600,wh8,wh9,wha]⟩,⟨[r3A,r1y,r8,rn,r3,r1,r6,re,rr,r4,r9,r0h,r15,r0O,r0a,r0,rO],[3,wbf,w2C,w1g,wph,w0L,wbg,w3J,wpi,w2U,w2V,w0y,w0z,w0C,w0D,w0U,w3j]⟩,⟨[r3A,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[5,wpj,0xe9a84081b4728124c5b2c00,0xab48d275fbde0c3f3525c00,wpk,w1I,0x192d4e537374cb39d3c64a00,wpl,0x17ad04a26deb00e669bc9c00,w1o,w1J,w1K,w1L,0x1268ad91122895185f9bf400,w1M,w1Z,w2T]⟩,⟨[r3A,r02,r1K,r3,rk,r1,r0j,r2,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[5,wpm,wpn,0xd24c97a0b6cf7c678b93b00,0x20f7379b1c3b9beae28dd000,w1I,0x28edf92e462946d7bd678c00,wpo,w5w,w1o,w1J,w1K,w1L,0xfee8fbf5ba95b094939ee00,w1M,w1Z,w2T]⟩]
theorem Q7:WidePrice73.allOkay73 17 C90=true:=by decide +kernel
abbrev C91:_L:=[⟨[r3A,r02,r1p,rk,r0j,r1,r2,re,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[5,wpj,wpl,wpk,wpp,w1I,wpo,0xdacab4b8df5f1ee46a9aa00,w5w,w1o,w1J,w1K,w1L,wpq,w1M,w1Z,w2T]⟩,⟨[r3A,r1w,r0j,rk,re,r1,r2,r02,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[5,0x48786fbd15dabfe54d080,wpp,0x1377d795647352b48b344b00,0xd7f6005b7c8493657598500,w1I,0x2c6270ba284ce70e5b466200,wpm,w5w,w1o,w1J,w1K,w1L,wpq,w1M,w1Z,w2T]⟩,⟨[r3A,r1t,r02,rk,r1,r2,re,r0r,ri,r4,r0h,r15,r0O,r0j,r0a,r0,rO],[65,wpn,0x285c7ee81c732b9555b5c00,0x10017f23952e36761f5fa4400,wh2,0x245995e8bcc8ade68f0b6bc00,0xac75e0a71c23838b8b394c00,0xce0d8914a287ab291c103800,0xc1c903d4de2437f47697f000,wh4,wh5,wh6,wh7,0x211f6201385f4b05566806000,wh8,wh9,wha]⟩,⟨[r3A,r09,r4,r3,rc,r1,r1v,r6,r8,ru,r0h,r15,r0O,rK,r0a,r0,rO],[15,wpr,w2D,0x2c0c567dab2228d14f577100,0x165c1dfb05f07c9c35118800,w3k,whc,0x38a92ca38af2a8419d789e00,0x1a85562ef9bebcbfa5caf400,0x781a74820b826fd8f218e00,w3L,w3l,w3m,wps,w3n,w6J,whd]⟩,⟨[r3A,r09,r1K,r3,r8,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[15,wpr,whc,0x16694acd09566dad726bbf00,0x1ad0a43c39dda55beb489c00,w3k,0x247d8263870410c282dbac00,0x23516f002945d5ba060a9400,w2D,0x1c42c8d10227284c9b944800,w3L,w3l,w3m,wps,w3n,w6J,whd]⟩,⟨[r3A,r1a,r3,r8,rn,r1,rc,r6,r4,r7,r0h,r15,r0O,re,r0a,r0,rO],[1,w18,wpd,wpc,w1g,w0b,w1Y,wbh,wt,wpe,wh,wi,wj,w2o,wk,wX,w1y]⟩,⟨[r3A,r09,r1p,rr,r8,r1,r6,re,r4,r9,r0h,r15,r0O,r3,r0a,r0,rO],[5,0x166dacad46ddcb67910000,0x34553d9450058546fd0000,0x645df79cfd3b3ef8b432c00,0x910d9af8ed690c52af3b000,w1I,0x11ca6942e67c47e07ee51000,0x60499982e0fab4d278c3400,0xec112debf0c5c6a72e3d800,wgW,w1J,w1K,w1L,0x4838ddd5b11b96289d75000,w1M,w1Z,w2T]⟩,⟨[r3A,r1w,r6,r3,r8,r1,rc,r09,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[95,whc,0xd141b735eedd222ce8508800,0x965a41d7412b7f66aa944600,0x9b675db257f3efd8e9841000,0x18ed93af8feadfb4bf25bf1b6,0xf58796ec184c3c3d2561b800,wh3,0x8ab7a8a7b2f7c6b3e17a0000,0xcfd5b2173ab24e14ffe56000,0x13db1799ba38760e4124bff5,0x1c372ae4dea99b1d765164d,0xd10c330d75ed7ec7ee5e7d9,0x7257664b6b29b6b9ef67dc00,0x66f28f3f33f2ba85a2a704f,0x1156f514f65ef8d67c2f40000,-0x50058339312edde0b903e140]⟩,⟨[r3A,r1k,re,rr,r8,r1,r6,rn,r4,r9,r0h,r15,r0O,r3,r0a,r0,rO],[3,w6I,w3J,wpg,w2C,w0L,wbd,wbe,w2U,w2V,w0y,w0z,w0C,wpf,w0D,w0U,w3j]⟩,⟨[r3A,r1t,r3,r09,r8,r1,rc,r6,r4,rg,r0h,r15,r0O,rK,r0a,r0,rO],[25,0x171450bc6850c79db872e0,0x25f4041aa2477bfe84d69180,0x60daca730ea73804209d80,0x2cb111b9b5c6be43dd790400,w6K,0x3cd12ea5e106c69984c37400,0x3add0e559a1f0ee0b4bc4c00,wbj,0x2f19f95c58ebedd5034c7800,w6L,w6M,w6N,0x1e16fff8e64e5881c5bd0400,w6O,w6P,wbk]⟩,⟨[r3A,r1y,rr,rn,r8,r1,r6,re,r4,r9,r0h,r15,r0O,r3,r0a,r0,rO],[3,wbf,wpi,w1g,w2C,w0L,wbg,w3J,w2U,w2V,w0y,w0z,w0C,wph,w0D,w0U,w3j]⟩,⟨[r3A,r09,r2,r3,rc,r1,r4,r1v,r0j,rg,r0h,r15,r0O,r0r,r0a,r0,rO],[25,wpt,0x402ad3ebabaacf3f2c9a2c00,0xe97f88ebfdc5b62f0af1400,0x7901ae60ff88c591d7773800,w6K,wbj,whe,0x6e2f570ae5d47d9aa80aa800,0xa77af8d295efebc5a8b40000,w6L,w6M,w6N,0x5e41d3e491f927c0f2573000,w6O,w6P,wbk]⟩,⟨[r3A,r09,r1K,rk,r0j,r1,r2,r3,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[15,0xbe57016abac522e2447400,whe,0x62e5a6d154b2d3c0a7a97000,0x85f104a0136d61927a397000,w3k,0x863715d17df8a97aadb40400,0x22c8bca54737973963ffdc00,0x2cb83bf60be0f9386a231000,w2D,w3L,w3l,w3m,0x355f3bc8b374d7a17caf3000,w3n,w6J,whd]⟩,⟨[r3A,r09,r1p,rk,r0j,r1,r2,re,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[25,wpt,whe,0x6a69b5d23fac6a2ee6c82400,wpu,w6K,wpv,0x3a6a60354d7da16785fcec00,wpw,wbj,w6L,w6M,w6N,wpx,w6O,w6P,wbk]⟩,⟨[r3A,r1w,re,rk,r0j,r1,r2,r09,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[45,whf,0x69ada7555a09b5c3c9f70c00,0xbf034d1ea40ec57e2d054400,0x18f2c2b153182448832bd6000,0xbceda2abd6f418b82f6eebc2,0x19151d00ef5870c586b249400,0x23b050440304f68a6cd5c00,0x8628b3e223a2eba93e693000,0x41b54fe3a59dc9e96ace0000,0x967c7cf8e1abea86fb3178f,wpy,0x6305c75737dc49872011cfb,0x9eca41f495fb96ccd8161800,0x30c3bd1df02f9bb8906a0fd,0x836a9fc74b3b93d2d59c0000,-0x25e7a9f2ab81fd4f800f4fc0]⟩,⟨[r3A,r1t,rk,r09,r0j,r1,r2,re,ri,r4,r0h,r15,r0O,r0r,r0a,r0,rO],[25,0x43e37ab413c99e52cb180,0x6abe922ba0c52634ce460200,0x142e3f740e3995caaadae00,wpu,w6K,wpv,0x3a1583dbec64e5619e7f0e00,wpw,wbj,w6L,w6M,w6N,wpx,w6O,w6P,wbk]⟩,⟨[r3A,ru,r7,r12,r8,r1,r6,re,rb,rc,r14,r0h,r15,r0O,r1S,r20,rO],[9,wgB,wgC,wgD,wgE,wgF,wgG,wgH,wgI,wgJ,wgA,wgK,wb8,wgL,wgM,wgN,wgO]⟩,⟨[r3A,rn,rk,rc,re,r1,r1H,r4,r9,r1e,r0h,r15,r0O,r2,r1S,r0,rO],[3,w2n,w2n,w4P,w2n,w0L,w2n,wgP,wgQ,wU,w0y,w0z,w0C,wgR,w0D,w0U,wgS]⟩,⟨[r3A,r6,r3,re,r1,ru,r8,r4,r9,r2x,r0h,r15,r0O,rn,r1S,r0,rO],[1,wgT,wpz,w2o,w0b,wgU,w84,w2c,w1Y,w18,wh,wi,wj,w1g,wk,wX,w1y]⟩,⟨[r3A,rc,rk,r6,r1,r2,r4,rg,r3,r00,r0h,r15,r0O,rn,r1S,r0,rO],[1,w0B,wpA,wbi,w0b,wpB,wt,w0B,wt,w18,wh,wi,wj,w3K,wk,wX,w1y]⟩,⟨[r3A,re,rc,r0S,r1,r6,r4,r9,r2y,r0h,r15,r0O,r7,r1S,r0,rO],[1,w2o,wba,w6H,w0b,wbb,wbc,wb9,w18,wh,wi,wj,w85,wk,wX,w1y]⟩,⟨[r3A,r1e,rk,rc,r4,r1,rn,ri,r3,r02,r0h,r15,r0O,r2,r1S,r0,rO],[25,wpC,wpD,wpE,wpF,w6K,wpG,wpH,wpI,wpJ,w6L,w6M,w6N,wpK,w6O,w6P,wpL]⟩,⟨[r3A,r1e,rk,rc,r4,r1,rn,rg,r3,r09,r0h,r15,r0O,r2,r1S,r0,rO],[15,whf,wpM,wpN,wpO,w3k,wpP,wpQ,wpR,wpS,w3L,w3l,w3m,wpT,w3n,w6J,wpU]⟩,⟨[r3A,r14,ru,r7,r12,r8,r1,r6,re,rb,rc,r0h,r8X,r5N,r3N,r20,r3V],[9,wgA,wgB,wgC,wgD,wgE,wgF,wgG,wgH,wgI,wgJ,wgK,wb8,wgL,wgM,wgN,wgO]⟩,⟨[r3A,r1e,rn,rk,rc,re,r1,r1H,r4,r9,r0h,r8X,r5N,r2,r3N,r0,r3V],[3,wU,w2n,w2n,w4P,w2n,w0L,w2n,wgP,wgQ,w0y,w0z,w0C,wgR,w0D,w0U,wgS]⟩,⟨[r3A,r2x,r6,r3,re,r1,ru,r8,r4,r9,r0h,r8X,r5N,rn,r3N,r0,r3V],[1,w18,wgT,wpz,w2o,w0b,wgU,w84,w2c,w1Y,wh,wi,wj,w1g,wk,wX,w1y]⟩,⟨[r3A,r00,rc,rk,r6,r1,r2,r4,rg,r3,r0h,r8X,r5N,rn,r3N,r0,r3V],[1,w18,w0B,wpA,wbi,w0b,wpB,wt,w0B,wt,wh,wi,wj,w3K,wk,wX,w1y]⟩,⟨[r3A,r2y,re,rc,r0S,r1,r6,r4,r9,r0h,r8X,r5N,r7,r3N,r0,r3V],[1,w18,w2o,wba,w6H,w0b,wbb,wbc,wb9,wh,wi,wj,w85,wk,wX,w1y]⟩,⟨[r3A,r02,r1e,rk,rc,r4,r1,rn,ri,r3,r0h,r8X,r5N,r2,r3N,r0,r3V],[25,wpJ,wpC,wpD,wpE,wpF,w6K,wpG,wpH,wpI,w6L,w6M,w6N,wpK,w6O,w6P,wpL]⟩,⟨[r3A,r09,r1e,rk,rc,r4,r1,rn,rg,r3,r0h,r8X,r5N,r2,r3N,r0,r3V],[15,wpS,whf,wpM,wpN,wpO,w3k,wpP,wpQ,wpR,w3L,w3l,w3m,wpT,w3n,w6J,wpU]⟩,⟨[r3P,r2,r1c,rf,rj,r1,r0b,r5,rb,rR,rcJ,r77,ri,r2d,r0,r0V],[1,0x86b62be61c1d6880307cc00,w0B,0x86628487701d9aafc296000,0x39ca0b9491f0e919db3a000,w0b,w2a,wU,wt,wh,wi,wj,0x12ce6d5e4c3bc87c0c22000,wk,wt,0x3dd0908242c59d7f6de76fb]⟩,⟨[r3P,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,rR,rcJ,r2u,r3,r2d,r0,r0V],[1,w0m,wpV,w86,w87,w0b,w0m,w4R,wU,w0B,wt,wh,wi,wj,w0m,wk,wt,w88]⟩]
theorem Qh:WidePrice73.allOkay73 17 C91=true:=by decide +kernel
abbrev C92:_L:=[⟨[r3P,rd,rO,r2,r1,ra,rf,r1c,r5,ri,rb,rR,r7Y,r2u,r3,r2d,r0,r0V],[1,w0m,w4S,w87,w0b,w0m,w86,w4R,wU,w0B,wt,wh,wi,wj,w0m,wk,wt,w88]⟩,⟨[r3P,r5,rd,rf,r78,r1,ra,r3,r05,r2,rb,rh,ri1,r2u,r0d,r2d,r0,ri2],[1,wU,w0m,w4T,w4R,w0n,w0m,w4Q,w0n,whg,wt,wh,wi,wj,w0B,wk,wt,wpV]⟩,⟨[r3P,r2z,rq,r3,rr,r1,r8,r2,r5,ry,r9O,r05,ra5,rbt,r1n,r0,r8x],[1,w2a,wpW,w1V,w6Q,w0n,wpX,0xd077be7772e31e5e66400,wU,wt,wk,w0n,wj,wh,w2c,wX,wi]⟩,⟨[r3P,rd,rq,ri,r1,ra,r2,rf,r5,r0w,ry,r9O,r05,ra5,rbt,r0Z,r0,r8x],[1,w0m,w89,w2m,w0n,w0m,0x7c9f937a1f60bc6f4f01c00,w1V,wU,-0xab05be8471af010bf9db000,wt,wk,w0n,wj,wh,w4R,wX,wi]⟩,⟨[r3P,r2z,rq,r3,rN,r2,r1,rf,r5,rb,r1n,r9O,r05,ra5,rbt,r0Z,r8x],[1,w2a,wpW,0x11d4cc9eb5559de02b23000,wt,0x6a4df67b9e980941335f400,w0n,0x3ac3ac5428d713b5bc39000,wU,wX,wpX,wk,w0n,wj,wh,w2c,wi]⟩,⟨[r3P,rdZ,rU,rd,r2,r05,r1,ra,r6i,r5,r3,ry,rR,r5N,r3N,r1f,r0,rf],[1,w4R,w2m,w0m,whg,w0n,w0n,w0m,w4S,wU,w4Q,wt,wh,wi,wj,wk,wX,w4T]⟩,⟨[r3P,r05,ri,r0I,ri3,r5,r1,ra,r6i,rd,r2,ry,rR,r5N,r3N,rmr,r1f,r0],[1,w0n,w4T,whh,wbl,wU,w0n,w0m,w4S,w0m,w2b,whi,wh,wi,wj,w1V,wk,wX]⟩,⟨[r3P,r3,rms,r05,r0I,r2,r1,ra,r6i,ri,rd,ry,rR,r5N,r3N,r5,r1f,r0],[1,wbl,w4R,w0n,whh,w2b,w0n,w0m,w4S,w4T,w0m,whi,wh,wi,wj,wU,wk,wX]⟩,⟨[r3P,rN,rd,r2,rb,r1,ra,r6i,r5,r3,rdZ,rR,r5N,r3N,rU,r1f,r05,rf],[1,wt,w0m,whg,wX,w0n,w0m,w4S,wU,w4Q,w4R,wh,wi,wj,w3i,wk,w0n,w4T]⟩,⟨[r3P,ra,r7,rU,rmt,rfJ,r1,rf,r05,rd,r5,ry,rh,r0O,r0a,r2d,r0,r7o],[3,w2d,wbm,wpY,whj,wpZ,wbn,w5x,wbn,w2d,w1z,w15,w0y,w0z,w0C,w0D,w0U,wq0]⟩,⟨[r3P,r3,rfJ,r2,rmu,rU,r1,rr,r05,r5,ry,rh,r0O,r0a,r2d,r0,r7o],[1,w1V,w0B,w2B,w2a,w2m,w0n,w6Q,w0n,wU,wt,wh,wi,wj,wk,wX,whk]⟩,⟨[r3P,roV,r3,r0I,rd,r1,ra,r2,r05,ri,ry,rh,r0O,r0a,r5,r2d,r0,r7o],[1,w4R,w1V,whh,w0m,w0n,w0m,w2b,w0n,w4T,whi,wh,wi,wj,wU,wk,wX,w4S]⟩,⟨[r3P,ra,rb,rU,rmt,rfJ,r1,rf,r05,rd,rN,r5,rh,r0O,r0a,r2d,r7,r7o],[3,w2d,w0U,wq1,whj,wpZ,wbn,w5x,wbn,w2d,w15,w1z,w0y,w0z,w0C,w0D,wbm,wq0]⟩,⟨[r3P,r2,r5,rU,r05,r1,ra,rr,re0,re1,rd,ry,rR,r4Z,r1S,r2k,r0,r4c],[1,w2b,wU,w2m,w0n,w0n,w0m,w4T,w1V,wbl,w0m,wt,wh,wi,wj,wk,wX,w4S]⟩,⟨[r3P,r9w,r05,rU,r5,r1,ra,r6Z,rd,rf,ry,rR,r4Z,r1S,r7,r2k,r0,r4c],[1,wq2,w0n,w2m,wU,w0n,w6R,whl,w6R,wq3,wt,wh,wi,wj,wq4,wk,wX,wq5]⟩,⟨[r3P,r05,r6Z,r5,r2,r1,rr,r3,rU,ry,rR,r4Z,r1S,r8o,r2k,r0,r4c],[1,w0n,w0B,wU,w2B,w0n,w6Q,whm,w2m,wt,wh,wi,wj,w2a,wk,wX,whk]⟩,⟨[r3P,r9w,r05,r7,r8p,r1,rd,ra,r6Z,ri,r5,ry,rR,r4Z,r1S,r2k,r0,r4c],[1,w2b,w0n,0x2bcc7ec33a0eeb7d6020000,0x95eff6e14c1a6e6ba831400,w0n,wq6,wq6,0x49577dee6dedbcd5c0d5400,w2m,wU,wt,wh,wi,wj,wk,wX,-0x351950304d0498c7448bc0]⟩,⟨[r3P,r2,r5,rd,rb,r1,ra,rr,re0,rN,rU,re1,rR,r4Z,r1S,r2k,r05,r4c],[1,w2b,wU,w0m,wX,w0n,w0m,w4T,w1V,wt,w3i,wbl,wh,wi,wj,wk,w0n,w4S]⟩,⟨[r3P,r9w,rb,rU,r5,r1,ra,r6Z,rd,rN,rf,rR,r4Z,r1S,r7,r2k,r05,r4c],[1,wq2,wX,w3i,wU,w0n,w6R,whl,w6R,wt,wq3,wh,wi,wj,wq4,wk,w0n,wq5]⟩,⟨[r3P,r05,r6Z,rU,r5,r2,r1,rr,rb,rN,r3,rR,r4Z,r1S,r8o,r2k,r4c],[1,w0n,w0B,w3i,wU,w2B,w0n,w6Q,wX,wt,whm,wh,wi,wj,w2a,wk,whk]⟩]
theorem Qu:WidePrice73.allOkay73 17 C92=true:=by decide +kernel
abbrev C93:_L:=[⟨[r3P,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rR,rcJ,r77,r2d,r0,r0V],[5,0x10a07821b85c01614178400,w2W,w2W,w2E,whn,w1I,w2E,who,w2W,w1g,w1o,w5y,w1J,w1K,w1L,w1M,w1o,w6S]⟩,⟨[r3P,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rR,rcJ,r2u,r2d,r0,r0V],[5,w2E,0x1ba11c80be90ed1aefb31e3,w2W,who,whn,w1I,w2E,w2W,w2W,w1g,w1o,w5y,w1J,w1K,w1L,w1M,w1o,w6S]⟩,⟨[r3P,rd,rO,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rR,r7Y,r2u,r2d,r0,r0V],[5,w2E,wbo,w2W,who,whn,w1I,w2E,w2W,w2W,w1g,w1o,w5y,w1J,w1K,w1L,w1M,w1o,w6S]⟩,⟨[r3P,r1q,r0q,rf,r78,r1,ri,r05,r2,rp,rb,rR,ri1,r2u,r0d,r2d,r0,rbs],[1,wbp,wU,whp,whq,w0n,whr,w0n,whs,wU,wt,wh,wi,wj,wht,wk,wt,0x8c2df7c72254ba06c75139]⟩,⟨[r3P,r1q,r0q,rf,ri,r78,r1,rb,r05,rp,r2,rR,r1U,r2u,r0d,r2d,r0,rh2],[1,wbp,wU,whp,whr,whq,w0n,wt,w0n,wU,whs,wh,wi,wj,wht,wk,wt,wq7]⟩,⟨[r3P,r1q,r0q,rf,ri,r78,r1,rp,r05,r2,rb,rR,r7Y,r2u,r0d,r2d,r0,r5G],[1,wbp,wU,whp,whr,whq,w0n,wU,w0n,whs,wt,wh,wi,wj,wht,wk,wt,wq7]⟩,⟨[r3P,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh3,ri4,r3N,r3,r2d,rcK,r0,r0V],[1,w0m,w89,w87,wbq,w0b,w0m,w86,wU,w0B,wt,wq8,wi,wj,w0m,wk,wh,wt,w88]⟩,⟨[r3P,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,re2,rkr,r0V,r1S,r3,r1f,r0,rb4],[1,w0m,w89,w87,wbq,w0b,w0m,w86,wU,w0B,wt,wi,wbq,w88,wj,w0m,wk,wt,wh]⟩,⟨[r3P,rd,rq,r2,rks,r1,ra,rf,r5,ri,rb,r0V,rT,r1S,r3,r1f,rcK,r0,r8x],[1,w0m,w89,w87,wq8,w0b,w0m,w86,wU,w0B,wt,w88,wbq,wj,w0m,wk,wh,wt,wi]⟩,⟨[r3P,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0V,rm,r5,rh,roW,r2u,r1f,r0,r3V],[3,wq9,0x1affc6d619c12ec383626000,w15,w0B,w5x,w2d,w0L,w2d,w6R,wqa,wqb,w1z,w0y,w0z,w0C,w0D,w15,wbr]⟩,⟨[r3P,rfK,r5,ry,rp,re,r1,ra,r6i,r1E,r0V,rm,rd,rR,r5N,r3N,r1f,r0,ri5],[15,0x580eacf8fe23c8e4414e0e00,w3K,w2D,wqc,0x10faf4094cabb378856be800,w3k,0x2887edd5734dba92a20e0800,0x844629833e7e5c4bec757c0,0x103fbb954dd9e267b867ce00,0x3c06d2339ebc87afdf21d4b5,-0x2dc1e152cbf29b3c9e2f7e00,0x80876aad799f5c3313e6c00,w3L,w3l,w3m,w3n,w6J,0x418b5889979363ce58b85c00]⟩,⟨[r3P,rN,r5,rg,rb,re,r1,ra,r6i,r1E,r0V,rm,rfK,rR,r5N,r3N,r1f,rp,ri5],[5,w1o,w1g,0x152bacd6c756d5c0fe399400,w1Z,0x85678e6b6c1e313e78e1c00,w1I,0x1030218018f7e571f1197c00,0x2c17632bbf7f74194ed1d40,0x81810c00c7bf2b8f88cbe00,0x1402461134e9828ff50b46e7,-0xf40a070eea633bedf652a00,0x2007b68bf1e9ea37d0d97e00,w1J,w1K,w1L,w1M,0x7288fb0e22a4105e6d86c00,0x18869a66cfb9c885d8a79800]⟩,⟨[r3P,r3,rd,rm,r3w,rN,r1,ra,r6i,r0V,r63,ri,rR,r5N,r3N,rb,r1f,r5,r2],[5,whu,w2E,wbs,w2W,w1o,w1I,w2E,wbo,w6S,0x1531e9aca1eab824450b9000,wqd,w1J,w1K,w1L,w1Z,w1M,w1g,wqe]⟩,⟨[r3P,ra,rm,r7,rX,rd,r1,rf,r5,r0V,rmv,rp,ry,rh,r0O,r0a,r2d,r0,r7o],[3,w2d,whv,0x1deb63fca9a60fea54ee6000,0x1177174dcca9fe5d7da86400,w2d,w0L,w5x,w1z,whw,wbt,w2m,w15,w0y,w0z,w0C,w0D,w0U,wbr]⟩,⟨[r3P,rf,rd,r2,rU,r28,r5,r1,ra,r0w,r0V,rm,ry,rh,r0O,r0a,r2d,r0,r7o],[5,whu,w2E,wbt,wqc,wbs,w1g,w1I,w2E,-0x26fb9e3645b5209dcf18000,w6S,wbs,w1o,w1J,w1K,w1L,w1M,w1Z,wbo]⟩,⟨[r3P,rf,rd,r0d,r3w,r7,r1,ra,r5,r0V,roX,rm,ry,rh,r0O,r0a,r2d,r0,r7o],[3,w5x,w2d,wpY,whj,wbm,w0L,w2d,w1z,whw,wbt,whv,w15,w0y,w0z,w0C,w0D,w0U,wbr]⟩,⟨[r3P,ra,rm,r7,rX,rd,r1,rN,r5,r0V,rb,rp,rf,rh,r0O,r0a,r2d,rmv,r7o],[3,w2d,whv,0x181429af89dc4d9cb1d66000,0x174e519aec73c0ab20c06400,w2d,w0L,w15,w1z,whw,w0U,w3i,w5x,w0y,w0z,w0C,w0D,wbt,wbr]⟩,⟨[r3P,rb,rfJ,r2,rp,rmu,r1,rr,r05,rN,rm,r5,rh,r0O,r0a,r2d,r3,r7o],[1,wX,0x2f0d07fe309acb4bb915000,w2B,0x533595324cb8dea055000,0x1d383b5f7b452d6b8df2000,0x223cc0f94c3c4e4fc640905,0x98ddbc508a0caa4d2e63000,0x20efeaa483096ad544ec905,wt,-0x533595324cb8dea055000,wU,wh,wi,wj,wk,w1V,0x32c3b13bdf1449e6592140]⟩,⟨[r3P,rd,rN,r0d,r3w,r1,ra,rr,r2,r0V,rm,r5,rh,r0O,r0a,rb,r2d,r3,r7o],[5,w2E,w1o,0x4e023bdf27ed50b64fb000,w2W,w1I,w2E,wqd,wqe,w6S,wbs,w1g,w1J,w1K,w1L,w1Z,w1M,whu,wbo]⟩,⟨[r3P,rm,r0q,ri,r6Z,r2,r1z,r0w,rf,r05,ry,rR,r4Z,r1S,r28,r2k,r0,r4c],[1,wbp,wU,w2m,0x8edef3ddf296ce7a1bf9000,0xf0515d7129c582f36e17c00,0x450f0f203809a35677a36fb,-0xa292398b187ee7f83ddc000,0xdd55e5df4155fbadfa15000,w0b,wt,wh,wi,wj,0x317439691f43c45687dd000,wk,wX,-0x7dec5e10204fdf86b6a6c0]⟩,⟨[r3P,r1C,rkt,r8o,rm,r2,r05,r1,rku,rr,ri,r4c,rR,r4Z,r1S,rb,r2k,ry],[1,wU,0x72f38ed3408484890f5b000,wqf,w1g,w2B,wqg,wqh,0x55f0d63b11091babb91c000,wqi,wqj,wqk,wh,wi,wj,wX,wk,wql]⟩,⟨[r3P,r1C,r2,rm,rkv,rf,r1,r3,r05,ri,rb,rR,r4Z,r1S,r8o,r2k,ry,r4c],[1,wU,0xb48b260040bf29eb337bc00,w1g,0x1d02b8982f7b68dd563f000,wqi,wqh,0xb54892489f1da043122000,wqg,wqj,wX,wh,wi,wj,wqf,wk,wql,wqk]⟩,⟨[r3P,rm,rf,rN,ra,r7,r9w,r1,rd,r3w,r0d,r5,rR,r4Z,r1S,rb,r2k,r0V,r4c],[3,wqb,w5x,w15,w2d,wbm,wq9,w0L,w2d,whl,wq1,w1z,w0y,w0z,w0C,w0U,w0D,wqa,0x7f90111ff02b3f80e8a440]⟩,⟨[r3P,rm,rN,r8o,r3w,r1,rr,r2,r0V,r0d,r5,rR,r4Z,r1S,rb,r2k,r3,r4c],[1,-0x17d9b9944a9a1e847cdf800,wt,0x34bebf5e939293116a7c800,w1Y,w0b,w6Q,w2B,0xe1d1d59ad91607674286fb,w3i,wU,wh,wi,wj,wX,wk,w1V,0x90ddc1384049e07dcb4b40]⟩,⟨[r3P,r1C,rp,r3,rH,rE,r1z,rf,r05,rm,rb,r2,rh,r1U,r0D,r1f,r0q,r4S],[27,whx,why,whz,whA,whB,whC,whD,whE,whF,whG,whH,whI,whJ,whK,whL,whM,-0x1ecd9cd312c5b37c1e8b9640]⟩,⟨[r3P,r13,rp,re,r1Q,rE,r1,r0V,rj,r4,rg,rh,r1U,r0D,ri6,r1f,r0,r4S],[3,whb,0x18fb9fa58faac686262e3a00,0x3bd8db583a5fc1210944600,w2n,0x399f25ea619d9bd16feee00,w0L,0x81b9963ccf8dd98e2ef7cf1,0x1a9033a266ac2e5999d07600,w15,0x4201395913068820c3b6de00,w0y,w0z,w0C,0x201985a2829a83f802533400,w0D,w0U,w3j]⟩,⟨[r3P,r13,rf,rr,rmw,rm,r1z,r1Q,r05,r4,r9,rh,r1U,r0D,rds,r1f,r0,r4S],[31,w6R,0x731011b1111369909229b800,0xb5bec2fc0bd9c6944e5ac800,0x8f4763ad5bd075e4551dc00,0xb931a7511cc72edc98a95600,0x13150086158c2d25d4e7ef465,0x7a50236f0d8afc7af7ac0a00,0x82268c81c19716b7c5a76f36,0x5b79db6506e63cfa61eb0800,0x2e35d78f508a9b20b1f10800,0x67ab1783a126c962ad0b535,0x935089b86a32272b56e18d,0x44372e4d267b4f18d1d3619,0x58f8cac99027cdf919938200,0x2197e8ae395f5fe58b4ec0f,0x5a8807ab6cb743b35ff40000,-0x46e30e2e0eee3f6ed4f37d40]⟩,⟨[r3P,rm,r3,rr,rds,r1,r05,rmx,r2,r4,r9,rh,r1U,r0D,r1Q,r1f,r0,r4S],[1,wqm,whm,w6Q,0x3e25f60db9b0774f708d800,0x4b150049eaa680597f9905,0x3e7b5b99309b511f7333905,wU,w2B,w2c,w1Y,wh,wi,wj,wqm,wk,wX,-0x421d3c420e006bc7dea6c0]⟩,⟨[r3P,r13,r2,rH,r0w,rm,r1z,rf,r05,ri,r4,rh,r1U,r0D,r28,r1f,r0,r4S],[1,w18,whN,0x2f9fa69f50dcef7e0953000,-0xa19994b2fa7b496b37af000,whO,w8a,w1V,w0b,w0B,wt,wh,wi,wj,whP,wk,wX,w1y]⟩,⟨[r3P,r29,r05,rX,rE,r1z,r2,r40,rr,r4,r9,rh,r1U,r0D,rm,r1f,r0,r4S],[3,whb,w0L,0xf7afd0baea3df0a8c1e800,0x637891c791e0a57e833c800,0xb25f859de667aad72f84f1,0x477da9467337f1047f5dc00,0x485f3469ee05eb1376c5800,0x24c0439cc543c9119cd6d800,w2U,w2V,w0y,w0z,w0C,0xfee5a0726e68d32f8857000,w0D,w0U,w3j]⟩,⟨[r3P,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rh,r1U,r0D,rf,r1f,r0,r4S],[3,w1z,w6T,w6U,w6V,w6W,w6X,w2C,w0L,w2U,w2V,w0y,w0z,w0C,w6Y,w0D,w0U,wqn]⟩,⟨[r3P,r0K,r3,r05,r0L,rm,r1z,r2,rE,r4,r9,rh,r1U,r0D,rf,r1f,r0,r4S],[3,w1z,w6U,w0L,w2C,w6V,w6X,w6T,w6W,w2U,w2V,w0y,w0z,w0C,w6Y,w0D,w0U,wqn]⟩]
theorem Qi:WidePrice73.allOkay73 18 C93=true:=by decide +kernel
abbrev C94:_L:=[⟨[r3P,r1C,rp,r3,rH,rf,r1z,rE,r05,rm,rb,r2,rR,r7p,r2u,r2d,r0q,r5G],[27,whx,why,whz,whA,whD,whC,whB,whE,whF,whG,whH,whI,whJ,whK,whL,whM,wqo]⟩,⟨[r3P,r13,rm,r7,r1Q,r3,r1z,r05,rf,r4,r9,rR,r7p,r2u,rH,r2d,r0,r5G],[1,w18,whO,wqp,whP,whN,w8a,w0b,wqq,w2c,w1Y,wh,wi,wj,wqr,wk,wX,wbu]⟩,⟨[r3P,r29,r2,r05,r5u,rH,r1z,rf,rj,r4,r9,rR,r7p,r2u,rm,r2d,r0,r5G],[1,w18,wqs,w0b,wqt,wqu,w8a,wqv,wqw,w2c,w1Y,wh,wi,wj,wqx,wk,wX,wbu]⟩,⟨[r3P,r0K,r2,r3,rm,rE,r1z,r0L,r05,r4,r9,rR,r7p,r2u,rf,r2d,r0,r5G],[3,w1z,w6T,w6U,w6V,w6W,w6X,w2C,w0L,w2U,w2V,w0y,w0z,w0C,w6Y,w0D,w0U,wbv]⟩,⟨[r3P,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r7p,r2u,rf,r2d,r0,r5G],[3,w1z,w6T,w0L,w2C,w6U,w6X,w6V,w6W,w2U,w2V,w0y,w0z,w0C,w6Y,w0D,w0U,wbv]⟩,⟨[r3P,r1C,rp,r3,rH,rf,r1z,r05,rm,rE,rb,r2,rR,r7Y,r2u,r2d,r0q,r8y],[27,whx,why,whz,whA,whD,whC,whE,whF,whB,whG,whH,whI,whJ,whK,whL,whM,wqo]⟩,⟨[r3P,r13,rm,rf,r1Q,r3,r1z,r05,r7,rH,r4,r9,rR,r7Y,r2u,r2d,r0,r8y],[1,w18,whO,wqq,whP,whN,w8a,w0b,wqp,wqr,w2c,w1Y,wh,wi,wj,wk,wX,wbu]⟩,⟨[r3P,r29,rf,r05,r5u,r2,r1z,rH,rj,r4,r9,rR,r7Y,r2u,rm,r2d,r0,r8y],[1,w18,wqv,w0b,wqt,wqs,w8a,wqu,wqw,w2c,w1Y,wh,wi,wj,wqx,wk,wX,wbu]⟩,⟨[r3P,r0K,rE,r3,rm,r0L,r1z,r2,r05,r4,r9,rR,r7Y,r2u,rf,r2d,r0,r8y],[3,w1z,w6W,w6U,w6V,w2C,w6X,w6T,w0L,w2U,w2V,w0y,w0z,w0C,w6Y,w0D,w0U,wbv]⟩,⟨[r3P,r0K,r2,r05,r0L,r3,r1z,rm,rE,r4,r9,rR,r7Y,r2u,rf,r2d,r0,r8y],[3,w1z,w6T,w0L,w2C,w6U,w6X,w6V,w6W,w2U,w2V,w0y,w0z,w0C,w6Y,w0D,w0U,wbv]⟩,⟨[r3P,rp,rm,r3,r0f,rH,rX,ra,r2,rd,r5,rb,rf,rR,r0O,r0a,r1f,r0,r89],[3,w0B,whQ,whR,-0xc98602d96dd12b6f218761e,whS,whT,w6Z,whU,w6Z,w1z,w15,whV,w0y,w0z,w0C,w0D,w15,-0xcc7d186b5d60927787ae70f]⟩,⟨[r3P,rp,r1Y,r3,rH,rX,rm,ra,r2,rd,r5,rb,rf,rR,r0O,r0a,r1f,r0,rbu],[3,w0B,w0b,whR,whS,whT,whQ,w6Z,whU,w6Z,w1z,w15,whV,w0y,w0z,w0C,w0D,w15,-0x89506ccd8e1ad9527c81505]⟩,⟨[r3P,rp,rm,r3,rH,re3,rX,ra,r2,rd,r5,rb,rf,rR,r0O,r0a,r1f,r0,re4],[3,w0B,whQ,whR,whS,w0L,whT,w6Z,whU,w6Z,w1z,w15,whV,w0y,w0z,w0C,w0D,w15,0x2f71591ef8f670866270f1]⟩]
theorem QF:WidePrice73.allOkay73 18 C94=true:=by decide +kernel
abbrev C95:_L:=[⟨[r3P,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh4,ri4,r3N,r2d,r9h,r0,r0V],[15,wbw,wbx,w4U,w5y,wby,w3k,w4U,wbz,wbA,w3K,w5w,w2D,wqy,w3l,w3m,w3n,w3L,w2D,whW]⟩,⟨[r3P,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,re2,rh5,r0V,r1S,r1f,r0,rb4],[15,wbw,wbx,w4U,w5y,wby,w3k,w4U,wbz,wbA,w3K,w5w,w2D,w3l,wby,whW,w3m,w3n,w2D,w3L]⟩,⟨[r3P,rq,r3,rd,rX,reE,r1,ra,rf,r2,r5,rp,rb,r0V,r10,r1S,r1f,r9h,r0,r8x],[15,wbw,wbx,w4U,w5y,wqy,w3k,w4U,wbz,wbA,w3K,w5w,w2D,whW,wby,w3m,w3n,w3L,w2D,w3l]⟩,⟨[r3P,rq,rx,rd,r0b,r10,r1,ra,rf,r2,r5,rp,rb,r9O,r05,ra5,r8,r9h,r0,r8x],[3,0x2a872b6a1c7ecbd4d7a7e54,0x32db8bd548a282c83e5f33c,wqz,0x16b6c24c3e4661e224489f4,w0y,0xb5056635b7ccce8816bbf17,wqz,0x118a4f6ade3289789f47333c,0x1809913df26529bade868538,w1z,0x2821326480721c6842fc204,w15,w0D,0x14809ca3b6045ce70acb707,w0C,0x2eaf94032a7258e67613b6c,w0y,w15,w0z]⟩]
theorem Q0g:WidePrice73.allOkay73 19 C95=true:=by decide +kernel
abbrev C96:_L:=[⟨[r3P,rd,rq,r2,rT,rf,ra,r05,r5,ri,rb,r8Y,r0Z,ra6,rcK,r1I,r1n,r9x,r0,r5O],[1,w0m,w89,0x54e9bd296fe31f441736fce,0x7bec1ae628513db7e795b9,w1V,w0m,w0b,wU,0x2d333ae80ce88c08839864,wt,wj,0x119f4970a8b41c0cbbd33ce,wi,wh,w0z,0x16701fbd0a32da2438c2bce,wk,wt,0x4421c2f6323862a083a69cd]⟩]
theorem Q0y:WidePrice73.allOkay73 20 C96=true:=by decide +kernel
abbrev C97:_L:=[⟨[r3P,rq,r3,rd,rX,r10,r2,ra,rf,r05,r5,rp,rb,rkw,rh,rfL,r9h,r6b,re5,r0,r5O],[15,wbw,wbx,w4U,w5y,0x73a20757748b53e5d483ae9,wbA,w4U,wbz,w3k,w3K,w5w,w2D,w3m,0x8b51e05140d5f69498aee,w3l,0x319e2d1d4f4dcd8bbf22797,wpy,w3n,w2D,0x5ffcb42b7c609f284f4ee74b]⟩,⟨[r3P,r05,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,roY,r5,r8,reF,rmy,r0g,re5,r0,r5O],[3,w0L,0x462a2bd61b99371fe807cc8,wb8,0x2d3da1040908b140f3f14ac,0x173c450b278f3b927b6c12b,wqA,wqA,0x396a3a5f46e13832e1b4b90,0xac5f307953a4dc8ed45f470,0xda2ad23dd8423ce117604ee,w15,w0z,w1z,0xbbfa3ffb56dcc91f31eeb6,w0y,w0C,w0B,w0D,w15,0x129565d0f34e6162b78a4213]⟩,⟨[r3P,r05,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r8Y,r5,reF,r8,rfL,r0g,re5,r0,r5O],[3,w0L,0x2a15b78188bf1874293a420,0xd33f8720772b4786aad0aa,0x31ef2852cc1833f55bcfb0,0xcb4996b707d701213defec,wqB,wqB,0x14151b6212cfadb6419a40,0xe4881922795919e651fa5c0,0x1276312266c1a113964158bc,w15,w0C,w1z,w0y,0x3ce36f93b66b823e81069dc,w0z,w0B,w0D,w15,0xff37ae90589ee829da6fd17]⟩]
theorem Q0n:WidePrice73.allOkay73 21 C97=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG512Psi73psidx403a0n0R
end
open ProximityPrize.SubmissionBinaryLower.GPayG512Psi73psidx403a0n0R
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
theorem G512Psi73psidx403a0n0R:JRulesB72 .d .psi 512 ⟨13216705900070920192,13216705900070920192,-25025195410026618880,3690387290815539688,8822210414197769752,-12512597705013309440,-1874461231053845016,0,296537171689680400,0,290972062260973568,-3473874591571962368,-5580062858459101758,290136225532455874,543313565274687240,193928627267759976,0⟩ 468615307763461254 6665434488152673:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have u2:=h.q.he.1
  have u3:=h.q.hv.2
  have u5:=h.q.hi
  have u6:=h.q.hr
  have u8:=h.limit
  have v4:=h.q.hv.1
  have v5:=h.pay.pos
  have v7:=hz.hw
  have y8:=h.q.he.2
  have w5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v3 : T-2 ≤ max (T-2) 0:=le_max_left _ _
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
  rcases cost with ⟨l,a7,d3,d1⟩|⟨l,a7⟩|⟨l,a7⟩|⟨l,a7⟩|⟨l,a7⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,n,b2,c1⟩|⟨a8,n,b2,c1,d7⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m,b3,b6⟩|⟨a5,m,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p17 Qr 0 l erz ezr s u5 v5 j h.cz a7 d3 c1 b6 t;exact p17 Qr 1 l erz ezr s u5 v5 v3 un h.cz a7 d3 c1 b6 j;exact p17 Qr 2 l erz ezr s u5 v5 v3 un a7 d3 c1 c8 t b6
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m,b3,b6⟩|⟨a5,m,b3,b6,c8⟩;exact p17 Qr 3 l erz ezr s u5 v5 v3 un a7 d3 d7 b6 t c1;exact p17 Qr 4 l erz ezr s u5 v5 v3 un a7 d3 d7 c8 t c1
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,n⟩|⟨a8,n,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m⟩|⟨a5,m,b3⟩
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩
     ·exact p18 Q4 0 b5 v7 v4 az u6 s erz u3 v3 ezr h.cz x y n m w5 l
     ·exact p18 Q4 1 rb u8 ez ezr u3 s b5 uv u5 h.cz x y n j m t l
     ·rcases h.zero67plus with a6|a6|a6|a6|⟨a6,c2⟩|a6|a6|a6;exact vd1 QM 0 a6 j;exact vd3 Qk 0 b5 a6;exact p18 Q4 2 b4 ezr u2 erz s v7 b8 j un h.cz x y n a6 m t l;exact p18 Q4 3 a6 erz u3 s v7 u6 u2 j ut h.cz x y n u8 m t l;exact p18 Q4 4 a6 erz u3 s un u8 c2 ezr j h.cz x y n u2 m t l;exact p18 Q4 5 a6 ut v4 ezr b8 s erz u2 j h.cz x y n u3 m t l;exact p18 Q4 6 a6 u3 erz un s u2 v4 ezr j h.cz x y n u8 m t l;exact p18 Q4 7 a6 u3 u8 erz s u2 v4 un j h.cz x y n ezr m t l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.zero66 with b1|b1|b1|b1;exact vd1 QM 0 b1 j;exact vd3 Qk 0 b5 b1;rcases h.alignedZero73 j b5 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p18 Q4 8 b4 u6 u2 erz s ezr d j v4 h.cz x y n o m t l;exact p18 Q4 9 o erz u2 u6 s u8 v4 j ut h.cz x y n u3 m t l;rcases alignedPay with o|⟨o,c6⟩;exact p18 Q4 10 b4 c4 u2 u6 s ezr erz j un h.cz x y n o m t l;exact p18 Q4 11 u8 c6 erz s ezr u3 u2 j ut h.cz x y n u6 m t l;exact p18 Q4 12 b4 d erz s ezr u6 u2 j v4 h.cz x y n u3 m t l;rcases alignedPay with o|o;exact p18 Q4 13 d u6 u2 erz s ezr b4 j un h.cz x y n o m t l;exact p18 Q4 14 o erz u2 u3 s ezr u8 j ut h.cz x y n u6 m t l;rcases alignedPay with o|o;exact p18 Q4 15 d u6 b4 u2 s ezr erz j un h.cz x y n o m t l;exact p18 Q4 16 o erz u8 u2 s ezr u3 j ut h.cz x y n u6 m t l;exact p18 Q4 17 b4 b1 erz re s a6 y8 j ut h.cz x y n u5 m t l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       exact p18 Q4 18 b4 vr ez erz s u5 u3 j ut h.cz x y n c2 m t l
     ·exact p18 Q4 19 b4 u3 ezr erz s b8 j ut h.cz x y n v4 m t l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd8 QN 0 h.so v7 u2 b1 u3 h.b0 az v4 l;exact vd1 QM 0 b1 j;rcases h.alignedZero73 j b5 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p18 Q4 20 b4 j u2 ezr s v7 d erz u6 h.cz x y n o m t l;exact p18 Q4 21 u8 o ez v4 s u2 u6 j ut h.cz x y n erz m t l;rcases alignedPay with o|⟨o,c6⟩;exact p18 Q4 22 c4 erz d u2 s u6 ezr j un h.cz x y n o m t l;exact p18 Q4 23 c6 erz u6 u2 s u8 ezr j v4 h.cz x y n u3 m t l;exact p18 Q4 24 b4 d u2 u3 s erz u6 a6 j ut h.cz x y n m t l;rcases alignedPay with o|o;exact p18 Q4 25 d u6 u2 erz s ezr b4 j un h.cz x y n o m t l;exact p18 Q4 26 o u6 u2 u3 s erz u8 a6 j ut h.cz x y n m t l;rcases alignedPay with o|o;exact p18 Q4 27 d u6 b4 u2 s ezr erz j un h.cz x y n o m t l;exact p18 Q4 28 o u6 u8 u2 s erz u3 ezr j ut h.cz x y n m t l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd7 Q04 0 vw vr u3 b8 a6 u2 b1 l;exact vd1 QM 0 b1 j;rcases h.zero67 with d|d|d|⟨d,c4⟩|d|d|d;exact vd1 QM 0 d j;exact vd3 Qk 1 d b5;exact p18 Q4 29 b4 u5 a6 ezr s vr d un j h.cz x y n c2 m t l;exact p18 Q4 30 b4 c4 u2 ez s vr u5 uv j h.cz x y n c2 m t l;exact p18 Q4 31 b4 d ez vr s u5 u3 uv j h.cz x y n c2 m t l;exact p18 Q8 0 d vr ez u3 s u5 b4 uv j h.cz x y n c2 m t l;exact p18 Q8 1 d b4 ez s u5 u3 c2 uv j h.cz x y n vr m t l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd8 QN 0 h.so v7 u2 b1 u3 h.b0 az v4 l;exact vd1 QM 0 b1 j;rcases h.alignedZero73 j b5 with ⟨d,alignedPay⟩|⟨⟨d,c4⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with o|o;exact p18 Q8 2 b4 u6 u2 ut s d erz j ezr h.cz x y n o m t l;exact p18 Q4 21 u8 o ez v4 s u2 u6 j ut h.cz x y n erz m t l;rcases alignedPay with o|⟨o,c6⟩;exact p18 Q8 3 b4 c4 u2 u6 s ezr erz j un h.cz x y n o m t l;exact p18 Q8 4 c6 u2 u6 u8 s ezr erz j v4 h.cz x y n u3 m t l;exact p18 Q8 5 b4 d a6 u6 s erz u3 j ut h.cz x y n u2 m t l;rcases alignedPay with o|o;exact p18 Q8 6 d erz u2 u6 s ezr b4 j un h.cz x y n o m t l;exact p18 Q8 7 o u3 a6 u6 s erz u8 j ut h.cz x y n u2 m t l;rcases alignedPay with o|o;exact p18 Q8 8 d u2 b4 u6 s ezr erz j un h.cz x y n o m t l;exact p18 Q8 9 o a6 u8 u6 s erz u3 j ut h.cz x y n u2 m t l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       exact p18 Q8 10 b4 rb ut vr u3 s u5 j ez h.cz x y n c2 m t l
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩;exact p18 Q8 11 m v7 v4 az u6 s erz u3 v3 ezr b5 x y n b3 w5 l;exact p18 Q8 12 m u8 ez ezr u3 s b5 uv u5 rb x y n j b3 t l;exact p18 Q8 13 m erz u2 u3 s v7 u6 j ut b4 x y n u8 b3 t l;exact p18 Q8 14 m ezr ez erz s u5 j un u2 b4 x y n u8 b3 t l;exact p18 Q8 15 m u3 ezr erz s b8 j ut b4 x y n v4 b3 t l;exact p18 Q8 16 m rb ez ezr j s u8 uv u2 b4 x y n u5 b3 t l;exact p18 Q8 17 m rb ez ezr u3 s u8 un j b4 x y n u5 b3 t l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m⟩|⟨a5,m,b3⟩;exact p17 Qr 5 n v7 ezr s erz u3 um v3 rb x y b2 ez m t l;exact p17 Qr 6 n v7 ezr s erz u3 um v3 rb x y b2 ez b3 t l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,n⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m⟩
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩;exact p18 Q8 18 b5 v7 v4 az u6 s erz u3 v3 ezr h.cz x y n m w5 l;exact p18 Q8 19 rb u8 ez ezr u3 s b5 uv u5 h.cz x y n j m t l;exact p18 Q8 20 b4 erz u2 u3 s v7 u6 j ut h.cz x y n u8 m t l;exact p18 Q8 21 b4 ezr ez erz s u5 j un u2 h.cz x y n u8 m t l;exact p18 Q8 22 b4 u3 ezr erz s b8 j ut h.cz x y n v4 m t l;exact p18 Q8 23 b4 rb ez ezr j s u8 uv u2 h.cz x y n u5 m t l;exact p18 Q8 24 b4 rb ez ezr u3 s u8 un j h.cz x y n u5 m t l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,n⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m⟩
    ·exact p17 Qr 7 rb v7 ezr s erz u3 um v3 h.cz x y n ez m t l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,n,b2⟩|⟨a8,n,b2⟩|⟨a8,n⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m,b3⟩|⟨a5,m,b3⟩|⟨a5,m⟩;exact p17 Qr 8 ez kwz s u5 kz v5 uv v3 h.cz x n b2 uk b3 t l;exact p17 Qr 9 m ez kwz s u5 kz v5 uv v3 x n b2 uk b3 t l;exact vd3 Qk 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m,b3⟩|⟨a5,m,b3⟩|⟨a5,m⟩;exact p17 Qr 10 n ez kwz s u5 kz v5 uv v3 x m b2 uk b3 t l;exact p17 Qr 11 n ez kwz s u5 kz v5 uv v3 x y b2 uk b3 t l;exact vd3 Qk 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,m,b3⟩|⟨a5,m,b3⟩|⟨a5,m⟩
    ·exact vd3 Qk 2 a5 a8
    ·exact vd3 Qk 2 a5 a8
    ·rcases cashZ with j|j|⟨j,b5,b8⟩|⟨j,b5⟩|j
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.fix with b1|⟨b1,b7,c3⟩;rcases splitGap53 h.q.hp (by decide) (127) with d|d;exact vd6 QI 0 kwz d v4 ez a8;rcases splitMultiple53 hb0 (by decide) (-3) with o|o;exact p17 Qr 12 y8 j ut s u5 h.q.hK v5 b1 a6 kwz x y n m t o;exact p17 Qr 13 b1 j a6 s h.b0 h.so u5 v5 ut d x y n y8 m t o;rcases h.uCases with d|⟨d,c4,c9,d2,d5⟩;rcases splitGap53 h.q.hp (by decide) (127) with o|o;exact vd6 QI 1 kwz v4 o ez a8;rcases splitGap53 h.modT (by decide) (0) with b9|b9;exact vd2 QY 0 b1 d b9;rcases splitMultiple53 hb0 (by decide) (-3) with c5|c5;exact p17 Qr 14 a6 y8 j s u5 b9 v5 v3 kwz x y n h.q.hK m un c5;exact p17 Qr 15 b9 un j a6 s h.b0 h.so u5 v5 v3 o x y n y8 m c5;rcases h.cash67 with o|⟨o,c6⟩;exact vd1 QM 0 b1 o;rcases splitGap53 h.q.hp (by decide) (127) with b9|b9;exact vd6 QI 2 kwz v4 ez b9 a8;exact p18 Q8 25 y8 c6 b9 j u5 s d5 v3 av a6 x y n d m t a8
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.neg hz with b1|⟨b1,b7⟩;exact p17 Qr 16 b1 ut ez j u5 s h.b0 h.so v5 a6 d8 x y n m t a8;rcases splitGap53 h.q.hp (by decide) (128) with d|d;exact vd5 Q05 0 a6 b7 ve d a8;exact p17 Qr 17 ez ut j u5 s a6 v5 d8 d x y n m t kz
     ·exact p17 Qr 18 ez kwz s u5 kz v5 uv v3 h.cz x y n uk m t j
     ·exact p17 Qr 19 ez kwz s u5 kz v5 uv v3 h.cz x y b8 uk a8 t b5
     ·exact vd3 Qk 2 j a8
     ·exact vd3 Qk 3 j a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hi
  have y:=h.q.he.2
  have o:=h.q.hX
  have d:=h.pay.pos
  have u6:=h.q.hv.2
  have u7:=h.q.hL
  have u8:=h.q.hc
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u0 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,a7⟩|⟨m,a7⟩|⟨m,a7,d3⟩|⟨m,a7,d3⟩|⟨m,a7⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with s|s;exact p18 Q8 26 x s y h.q.hK u8 u6 d u0 h.cz u7 o l uv jetCost t hg;exact p19 Q9 0 m s y h.so x u8 h.b0 u6 av d u0 un h.cz u7 o l jetCost t hg;rcases hf with s|s;exact p18 Q8 27 h.so m y x u6 u8 h.b0 s d uv u0 h.cz u7 o n jetCost t hg;exact p19 Q9 1 h.so m y u6 x u8 h.b0 av s d u0 un h.cz u7 o n jetCost t hg;exact vd3 Qk 4 m j;exact vd3 Qk 5 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 6 m j;rcases hf with s|s;exact p18 Q8 28 h.so m u6 x u8 h.b0 y s d uv u0 h.cz u7 o n jetCost t hg;exact p19 Q9 2 h.so m y u6 x u8 h.b0 av s d u0 un h.cz u7 o n jetCost t hg;exact vd3 Qk 7 m j;exact vd3 Qk 8 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 9 j m;exact vd3 Qk 10 l m;rcases h.vCases with s|⟨s,a3,b3,b6,c8,g5⟩;rcases hf with a0|a0;exact p18 Q8 29 d h.so a0 y s u8 h.b0 hg u6 u0 h.cz l o n um jetCost t j;rcases h.bucket hg with a6|⟨a6,c2⟩|⟨a6,c2⟩|⟨a6,c2⟩;rcases h.uCases with b1|⟨b1,b7,c3,c0,d4⟩;rcases splitGap53 h.modT (by decide) (0) with a4|a4;rcases step53 k (256) with a9|a9;exact p18 Q8 30 d her cm a9 ef x a6 b1 s h.b0 a4 h.cz l o n jetCost t m;exact p18 Q8 31 d her s a9 x a6 b1 cm y a4 h.cz l o n jetCost t j;rcases step53 k (256) with a9|a9;exact p18 Qz 0 a4 u0 her un a9 ef h.b0 a6 cm s m d h.cz l o n jetCost x;exact p18 Qz 1 a4 her s a9 x a6 y cm u0 un d h.cz l o n jetCost j;rcases splitGap53 h.q.hp (by decide) (256) with a4|a4;exact vd5 Q05 1 a4 a0 hw c3 hg y;exact p18 Qz 2 cm h.so s y a4 a6 h.b0 x u0 um h.cz l o n d jetCost t j;exact p19 Q9 3 a6 h.so s x c2 d h.q.ha h.b0 y a0 av u0 h.cz l o n jetCost t j;exact p19 Q9 4 a0 c2 y s j h.so h.b0 av x d u0 un h.cz l o n jetCost t a6;exact p19 Q9 5 av j y s c2 a0 h.b0 h.so x d u0 un h.cz l o n jetCost t a6;rcases hf with a0|a0;exact p18 Qz 3 d h.so a0 y u8 h.b0 x hg u6 uv c8 h.cz l o n jetCost t j;rcases step53 r (513) with a6|a6;exact vd5 Q05 2 a0 b6 a3 hg a6 j;rcases h.bucket hg with b1|⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7⟩;rcases splitGap53 h.q.hp (by decide) (256) with a4|a4;exact vd2 QY 1 a4 y a6;rcases step53 k (258) with a9|a9;exact vd6 QI 3 ie b6 x a9 a4 s m;exact p18 Qz 4 y cm d ie a9 b1 a4 x uv c8 h.cz l o n jetCost t j;exact p19 Q9 6 b1 h.so s x b7 y a3 h.b0 d a0 uv c8 h.cz l o n jetCost t j;exact p19 Q9 7 a0 b7 u6 a3 j h.so h.b0 x y d uv c8 h.cz l o n jetCost t b1;exact p19 Q9 8 j h.so y x b7 a0 h.b0 av a3 d c8 s h.cz l o n jetCost t b1;exact p19 Q9 9 hw v7 ie y her gr av cm x uv u0 h.cz u7 o l jetCost t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 11 j m;exact vd3 Qk 12 l m;exact vd3 Qk 13 j m;exact p19 Q9 10 hw v7 ie av y her gr u0 cm uv x h.cz u7 o l jetCost t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qk 14 j m;exact vd3 Qk 15 l m;exact vd3 Qk 16 j m;exact p19 Q9 11 hw v7 ie av y her gr uv cm x u0 h.cz u7 o l jetCost t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.pay.pos
  have o:=h.q.hi
  have u3:=h.q.hv.2
  have v1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have j : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a8,a1⟩:=mixCell
    obtain ⟨s,a3⟩:=jetCell
    rcases nu with n|n;exact p20 QZ 0 hk u3 h.so o n v1 h.b0 l av m x un h.cz s hX a1 hg lmu j a3;exact p19 Q9 12 h.so hk u3 o n v1 h.b0 l m uv x h.cz s hX a1 hg lmu j a3
   ·obtain ⟨a8,a1,d,c1⟩:=mixCell
    obtain ⟨s,a3,b3,b6⟩:=jetCell
    rcases nu with n|n;exact p20 QZ 1 hk u3 h.so o n v1 h.b0 l av m x un h.cz s b6 c1 hg xmu j wax1;exact p19 Q9 13 h.so hk u3 o n v1 h.b0 l m uv x h.cz s b6 c1 hg xmu j wax1
   ·obtain ⟨a8,a1,d,c1⟩:=mixCell
    obtain ⟨s,a3,b3,b6⟩:=jetCell
    rcases nu with n|n;exact p20 QZ 2 hk u3 h.so o s v1 h.b0 l av m x un h.cz b6 n xmu c1 hg lmu j;exact p19 Q9 14 h.so hk u3 o s v1 h.b0 l m uv x h.cz b6 n xmu c1 hg lmu j
   ·obtain ⟨a8,a1,d⟩:=mixCell
    obtain ⟨s,a3,b3⟩:=jetCell
    rcases nu with n|n
    ·exact p20 QZ 3 hk u3 h.so o n v1 h.b0 l av m x un h.cz rv b3 d xmu hg lmu j
    ·have a6:=n
     have b1:=n
     rcases h.vCases with a4|⟨a4,c4,c9,d2,d5,e2⟩
     ·rcases nearDiv53 nuq with a9|⟨a9,c6⟩
      ·exact p19 Q9 15 h.so hk u3 a4 n g0x0 h.b0 l m x h.cz wax1 b3 d wax0 a9 um cm j
      ·have b9:=a9
       have e1:=c6
       have c5:=a9
       have e8:=c6
       rcases splitGap53 h.modT (by decide) (0) with e6|e6;rcases h.fix with e3|⟨e3,g6,g7⟩;rcases step53 k (0) with e9|e9;rcases step53 i (0) with g1|g1;exact p18 Qz 5 re h.b0 h.q.he.1 g1 g0x0 hk h.so m e9 ut h.cz wax1 b3 d wax0 e3 cm j;exact p18 Qz 6 h.so re e3 ie g0x0 h.b0 hk m ut h.cz wax1 b3 d wax0 g1 l cm j;exact p18 Qz 7 hk a4 ue g0x0 o m l h.cz wax1 b3 d wax0 e9 e3 cm j;rcases h.cash67 with e9|⟨e9,g3⟩;exact vd1 QM 1 e9 e3;rcases splitGap53 h.q.hp (by decide) (0) with g1|g1;exact p19 Q9 16 hk g1 l g0x0 uv g3 e6 av h.cz wax1 b3 d wax0 e3 uk ur cm j;exact p18 Qz 8 h.so a4 um e6 g0x0 h.b0 hk m l h.cz wax1 b3 d wax0 o g1 cm j;rcases step53 k (0) with e3|e3;rcases step53 i (0) with e9|e9;exact p18 Qz 9 re a4 hk g0x0 h.b0 h.so e9 m x un h.cz wax1 b3 d wax0 e6 e3 cm;exact p18 Qz 10 h.so re ie g0x0 h.b0 hk m e9 un h.cz wax1 b3 d wax0 e6 x cm l;exact p18 Qz 11 hk re x a4 g0x0 o m e3 un h.cz wax1 b3 d wax0 e6 l cm
     ·have vr:=hv a4
      rcases nearDiv53 nuq with a9|⟨a9,c6⟩
      ·exact p19 Q9 17 h.so hk u3 n g0x0 h.b0 o l m uv d5 h.cz wax1 b3 d wax0 a9 cm j
      ·have b9:=a9
       have e1:=c6
       have c5:=a9
       have e8:=c6
       rcases splitGap53 h.q.hp (by decide) (0) with e6|e6;exact vd2 QY 2 vr l e6;rcases step53 k (2) with e3|e3;exact vd6 QI 4 d2 e6 e3 o ie hk a4;exact p18 Qz 12 e6 l g0x0 hk a4 m d5 o h.cz wax1 b3 d wax0 e3 ut cm j
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with a8|a8;rcases nu2 with s|s;exact p21 Q0h 0 hk u3 h.so o a8 av h.b0 l cm m x un h.cz y2 hX hL lmu3 y3 s j g0x0;exact p21 Q0h 1 cm hk u3 s a8 h.so h.b0 un l o x h.cz y2 m rv xmu3 av y3 lmu3 j g0x0;rcases nu2 with s|s;exact p21 Q0h 2 cm hk u3 a8 s h.so h.b0 un l o x h.cz xmu3 m lmu2 y2 av y3 lmu3 j g0x0;exact p20 QZ 4 h.so hk o a8 l h.b0 cm m uv x h.cz y2 rv xmu3 lmu3 ue y3 s j g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have x:=h.q.hX
  have d:=h.q.hv.2
  have u3:=h.q.hL
  have v1:=h.q.hi
  have v2:=h.q.hv.1
  have v4:=h.pay.pos
  have v6:=high.w2
  have v7:=h.q.ha
  have v8:=h.q.hp
  have y4:=h.q.hc
  have y5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v3 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*512∨4*(k-r+w)=3*512∧-3*512≤yW∨4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QN 1 hw j h.b0 d v2 h.so v7 wax0 hg
   ·exact vd8 QN 2 v2 v7 d wax0 h.b0 hw h.so j hg
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    rcases h.vCases with m|⟨m,b5,b8,b4,d6,g2⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;rcases h.uCases with n|⟨n,b7,c3,c0,d4⟩;rcases step53 r (511) with o|o;exact vd8 QN 3 h.so v2 d h.b0 v7 hg o j wax0;rcases splitGap53 v8 (by decide) (255) with a9|a9;exact vd2 QY 3 a9 l o;exact vd7 Q04 1 v2 h.so ie h.b0 a9 hw d wax0;exact vd8 QN 4 h.b0 v2 h.so c3 hg d j hw wax0;rcases step53 r (511) with n|n;exact vd8 QN 5 v2 d h.b0 v7 hg j h.so n wax0;rcases splitGap53 v8 (by decide) (255) with o|o;exact vd2 QY 4 n o l;exact vd7 Q04 2 v2 ie h.b0 o hw d h.so wax0;exact vd5 Q05 3 b4 b5 hg j hw wax0
   ·obtain ⟨a8,a1⟩:=mixCell
    obtain ⟨a5,a3⟩:=jetCell
    rcases fresh73 with m|⟨m,b5⟩|m;exact vd3 Qk 17 m wax0;rcases h.vCases with t|⟨t,c2,d0,c7,d8,e0⟩;rcases splitGap53 h.modT (by decide) (0) with n|n;rcases h.uCases with o|⟨o,c4,c9,d2,d5⟩;rcases splitGap53 v8 (by decide) (229) with a9|a9;exact vd9 Q00 0 a9 j l v2 v7 h.so h.b0 hg d wax0;exact p19 Q9 18 v4 la j a9 o wax0 y4 h.b0 t l hg av n h.cz u3 x b5 s a3;rcases step53 r (462) with a9|a9;exact p19 Q9 19 l j h.so c9 d y4 a9 v4 hg h.b0 um n h.cz u3 x b5 wax0 s a3;exact p18 Qz 13 a9 v1 c4 wax0 g0x0 h.b0 uv h.so cm n h.cz u3 x b5 v4 l s a3;rcases splitGap53 v8 (by decide) (229) with o|o;exact vd9 Q00 1 j l v7 h.so h.b0 hg d o wax0 v2;exact p19 Q9 20 n la j o v7 wax0 y4 h.b0 t l hg un v4 h.cz u3 x b5 v3 a3;rcases splitGap53 v8 (by decide) (230) with n|n;exact vd6 QI 5 j n c2 c7 l hg wax0;exact p19 Q9 21 t j v1 ie wax0 g0x0 n v4 uv d8 h.cz u3 x b5 c2 cm s a3;exact vd3 Qk 18 wax0 m
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    obtain ⟨a5,a3,b3,b6⟩:=jetCell
    exact p19 Q9 22 h.b0 j h.so d v1 y4 l v4 b6 av v3 un h.cz wax1 wax2 c1 hg s wax0
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    rcases h.vCases with m|⟨m,b5,b8,b4,d6,g2⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;rcases h.uCases with n|⟨n,b7,c3,c0,d4⟩;rcases splitGap53 v8 (by decide) (178) with o|o;exact vd9 Q00 2 d v2 h.so l v7 j h.b0 hg o wax0;exact p19 Q9 23 cm j o la n m y4 v1 h.b0 v4 l t h.cz u3 wax1 b2 b3 s wax0;rcases splitGap53 v8 (by decide) (179) with o|o;exact vd9 Q00 3 v2 h.so d c3 j o hg l h.b0 wax0;exact p18 Qz 14 v4 o l h.b0 g0x0 h.so t v1 um m h.cz u3 wax1 b2 cm b3 s wax0;rcases splitGap53 v8 (by decide) (178) with n|n;exact vd9 Q00 4 d h.so l v7 j h.b0 hg n v2 wax0;exact p19 Q9 24 cm j n v3 l m y4 v1 h.b0 t un v4 h.cz u3 wax1 b2 b3 la wax0;rcases splitGap53 v8 (by decide) (179) with t|t;exact vd6 QI 6 b5 j b4 l hg t wax0;exact p19 Q9 25 ie y5 cm g0x0 t v1 uv d j d6 h.cz u3 wax1 b2 b5 b3 s wax0
   ·obtain ⟨a8,a1,b2,_⟩:=mixCell
    obtain ⟨a5,a3,b3,_⟩:=jetCell
    rcases h.mains60 high with ⟨m,b5⟩|⟨m,b5,b8,b4⟩|⟨m,b5,b8,b4⟩|⟨m,b5,b8,b4,d6⟩|⟨m,b5,b8,b4,d6⟩;exact p19 Q9 26 b5 av d v6 lm g0x0 l cm j v3 h.cz wax1 x b2 uv b3 y5 wax0;rcases step53 p (1653) with t|t;exact p19 Q9 27 b4 b8 l v2 j g0x0 cm ie m ut h.cz wax1 x b2 t b3 s wax0;rcases h.vCases with n|⟨n,b7,c3,c0,d4,e7⟩;rcases step53 k (426) with o|o;exact p19 Q9 28 o lm v6 d l g0x0 cm t j av m h.cz wax1 x b2 b3 s wax0;exact p19 Q9 29 b4 n b8 o v7 j g0x0 cm l m ut h.cz wax1 x b2 b3 s wax0;exact p19 Q9 30 b4 n cm j v6 d g0x0 l uv m h.cz wax1 x b2 b7 b3 s wax0;rcases h.vCases with t|⟨t,c2,d0,c7,d8,e0⟩;exact p19 Q9 31 b4 cm v7 lm g0x0 l b5 t m ut h.cz wax1 x b2 j b3 s wax0;exact vd6 QI 7 v1 b8 v6 l t c2;exact p19 Qm 0 b4 b8 l j lm g0x0 b5 cm m ut h.cz wax1 x b2 ie b3 s wax0;exact p19 Qm 1 b4 l cm b5 j g0x0 b8 lm m ut h.cz wax1 x b2 ie b3 s wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     rcases h.mains60 high with ⟨m,b5⟩|⟨m,b5,b8,b4⟩|⟨m,b5,b8,b4⟩|⟨m,b5,b8,b4,d6⟩|⟨m,b5,b8,b4,d6⟩;exact p19 Qm 2 b5 av d v6 l g0x0 lm cm j v3 h.cz u3 x a1 uv a3 y5 wax0;exact p19 Qm 3 b4 j l v2 b8 g0x0 cm ie m ut h.cz u3 x a1 v6 a3 s wax0;exact p19 Qm 4 b4 d cm high.w5 v6 g0x0 l v1 uv m h.cz u3 x a1 j a3 s wax0;exact p19 Qm 5 b4 b8 l j lm g0x0 b5 cm m ut h.cz u3 x a1 ie a3 s wax0;exact p19 Qm 6 b4 b8 cm b5 l g0x0 j lm m ut h.cz u3 x a1 ie a3 s wax0
    ·obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     exact p19 Qm 7 ge8 y5 lm v3 d g0x0 l cm v6 av j h.cz u3 x a1 uv a3 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a8|⟨a8,a1⟩|a8;exact p19 Qm 8 av j d g0x1 v1 a8 h.b0 l h.so v4 v3 un h.cz u3 x y2 y3 s g0x0;exact p19 Qm 9 h.so v1 av g0x1 j d h.b0 v4 g0x0 l v3 un h.cz a1 x y2 y3 s a8;rcases h.mains60 high with ⟨a5,a3⟩|⟨a5,a3,b3,b6⟩|⟨a5,a3,b3,b6⟩|⟨a5,a3,b3,b6,c8⟩|⟨a5,a3,b3,b6,c8⟩;exact p19 Qm 10 a3 g0x1 d v6 lm av l g0x0 j v3 h.cz u3 x y2 uv y3 y5 a8;rcases splitGap53 v8 (by decide) (340) with m|m;exact vd6 QI 8 v2 d v7 lm g0x0 l m;rcases h.vCases with t|⟨t,c2,d0,c7,d8,e0⟩;rcases step53 a (0) with n|n;exact p19 Qm 11 b6 lm g0x1 n j av b3 g0x0 m a5 un h.cz u3 x y2 y3 s a8;rcases step53 p (798) with o|o;exact p19 Qm 12 b6 l v2 g0x1 j d a3 g0x0 a5 ut h.cz u3 x y2 o y3 s a8;rcases step53 k (725) with a9|a9;exact p19 Qm 13 j d g0x1 g0x0 o a9 n b3 a3 a5 ut h.cz u3 x y2 y3 s a8;exact p19 Qm 14 b6 j b3 g0x1 a9 t n l g0x0 a5 ut h.cz u3 x y2 y3 s a8;rcases splitGap53 v8 (by decide) (341) with n|n;exact vd7 Q04 3 n v6 c2 j t d g0x0 l;exact p19 Qm 15 b6 ie g0x1 j l v1 g0x0 n uv a5 h.cz u3 x y2 c2 y3 s a8;rcases h.vCases with m|⟨m,b5,b8,b4,d6,g2⟩;rcases step53 i (0) with t|t;rcases step53 k (725) with n|n;exact vd8 QN 6 g0x0 m lm t a3 n j a8;exact p19 Qm 16 b6 g0x1 j v7 n v1 m l a5 ut h.cz u3 x y2 g0x0 y3 s lm;exact vd3 Qk 19 t l a3 m;exact vd6 QI 9 b3 v1 v6 l m b5;exact p19 Qm 17 b6 b3 l j lm a3 g0x1 g0x0 a5 ut h.cz u3 x y2 ie y3 s a8;exact p19 Qm 18 b6 g0x1 g0x0 a3 j l b3 lm a5 ut h.cz u3 x y2 ie y3 s a8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a8|⟨a8,a1,b2⟩|a8;exact p19 Qm 19 av g0x1 d a8 v1 j h.b0 l h.so v4 v3 un h.cz u3 x y2 y3 s g0x0;exact p19 Qm 20 v4 g0x0 v1 av j v6 h.b0 l cm v3 uv h.cz a1 b2 y2 h.so y3 s a8;exact p19 Qm 21 a8 g0x0 d lm l j y5 av cm v6 v3 h.cz u3 x y2 uv y3 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p19 Qm 22 av j la v6 g0x1 d h.b0 l h.so v4 v1 v3 h.cz u3 x y2 y3 s g0x0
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
theorem G32Psi73psiex199a0n0sbL:JRulesB72 .e .psi 32 ⟨2424145445351126966355003038149760,2424145445351126966355003038149760,-2887678510194728286262914332259904,754361603010239140050815990233120,1594745596447080304967723745498240,-2349107199457319445018539735731360,-503361465835491441008143059240640,0,153552809189033244147565347026420,4698214398914638890037079471462720,46419324929874438049857172344640,-545692065305794431979790343128800,-938382191216938801114240638035605,0,115638684278828320073300399120005,0,7518751124500212343246794034345⟩ 49908020064139230938733315280090 27177643399072056024854500891485:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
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
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v6 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,d3,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s,b2,c1⟩|⟨a8,s,b2,c1,d7⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3,b6⟩|⟨a5,y,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qw 0 j l erz ezr n v7 v5 u1 m d1 c1 b6 x;exact p16 Qw 1 l re erz ezr n v7 v5 v6 un m d1 c1 b6 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qw 2 j l erz ezr n v7 v5 u1 m d1 c1 c8 x;exact p16 Qw 3 l re erz ezr n v7 v5 v6 un j m d1 c1 c8
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3,b6⟩|⟨a5,y,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qw 4 j l erz ezr n v7 v5 u1 m d1 d7 b6 x;exact p16 Qw 5 l re erz ezr n v7 v5 v6 un j m d1 d7 b6;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qw 6 j l erz ezr n v7 v5 u1 m d1 d7 c8 x;exact p16 Qw 7 l re erz ezr n v7 v5 v6 un j m d1 d7 c8
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩|⟨a8,s,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩|⟨a5,y,b3⟩
    ·rcases h.fix with j|⟨j,b5,b8⟩
     ·rcases h.noGPay with a6|⟨a6,c2⟩|a6
      ·rcases h.zeros60 with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩
       ·exact vd1 Qv 0 j b1
       ·exact p17 Q0 0 u1 h.so u5 u3 n h.b0 b7 v5 j ut t m s a6 y x l
       ·rcases h.zero67plus with o|o|o|o|⟨o,c4⟩|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 0 o b7;exact p17 Q0 1 c0 ezr u1 erz n v2 c3 j un t m s o y x l;exact p17 Q0 2 o erz u3 n v2 u6 u0 j ut t m s u5 y x l;exact p17 Q0 3 u5 u3 u1 n ezr erz c4 j u0 t m s u6 y x l;exact p17 Q0 4 o u3 u1 ezr erz n u6 c3 j ut t m s y x l;exact p17 Q0 5 o u1 ezr u5 n u6 erz j un t m s u3 y x l;exact p17 Q0 6 o u1 ezr u5 n u6 erz j un t m s u3 y x l
       ·rcases h.zero66 with o|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 1 b7 o;rcases h.zero67plus with d|d|d|d|⟨d,c6⟩|d|d|d;exact vd1 Qv 1 d j;exact vd3 Qj 1 b7 d;exact p17 Q0 7 c0 u0 j n ezr erz un a6 u1 t m s d y x l;exact p17 Q0 8 d v2 u5 u0 ut n u3 erz j t m s u6 y x l;exact p17 Q0 9 u5 c6 u3 u6 n erz u1 j ut t m s u0 y x l;exact p17 Q0 10 d u6 c0 u0 n erz u1 j ut t m s u3 y x l;exact p17 Q0 11 d u6 u1 u0 n erz u5 j ut t m s u3 y x l;exact p17 Q0 12 d u6 u5 u0 n erz u1 j ut t m s u3 y x l;exact p17 Q0 13 c0 o ez a6 n u3 c3 j ut t m s erz y x l
       ·exact p17 Q0 14 c0 u3 ez u1 n erz c3 j ut t m s u0 y x l
       ·rcases h.zero66 with o|o|o|o
        ·exact vd1 Qv 1 o j
        ·exact vd3 Qj 1 b7 o
        ·rcases h.vCases with d|⟨d,c6,d9,e4,e5,g0⟩
         ·rcases h.alignedZero73 b1 b7 with ⟨b9,alignedPay⟩|⟨⟨b9,e1⟩,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩;rcases alignedPay with c5|c5;exact p17 Q0 15 c0 erz re c5 n ezr d a6 j t m s u0 y x l;exact p17 Q0 16 u5 c5 u6 u1 n j u0 erz ut t m s u3 y x l;rcases alignedPay with c5|⟨c5,e8⟩;exact p17 Q0 17 c0 c5 a6 erz u1 n ezr j un t m s u0 y x l;exact p17 Q0 18 erz u3 u5 u6 n ezr e8 j u1 t m s u0 y x l;exact p17 Q0 19 c0 b9 ez v2 n erz u3 u0 j ut t m s y x l;rcases alignedPay with c5|c5;exact p17 Q0 20 c0 erz u1 u0 n ezr a6 j un t m s c5 y x l;exact p17 Q0 21 c5 v2 ez u3 n erz u5 u0 j ut t m s y x l;rcases alignedPay with c5|c5;exact p17 Q0 22 c0 erz j un n u1 a6 ezr u0 t m s c5 y x l;exact p17 Q0 23 c5 v2 u3 n erz u5 u0 j ut t m s ez y x l
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact vd7 Q0o 0 vw u6 a6 d vr c3 u3 l
        ·exact p17 Q0 24 c0 ez u3 a6 n c3 o erz j ut t m s y x l
       ·rcases h.zero66 with o|o|o|o
        ·exact vd1 Qv 1 o j
        ·exact vd3 Qj 1 b7 o
        ·rcases h.vCases with d|⟨d,c6,d9,e4,e5,g0⟩
         ·rcases h.alignedZero73 b1 b7 with ⟨b9,alignedPay⟩|⟨⟨b9,e1⟩,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩|⟨b9,alignedPay⟩;rcases alignedPay with c5|c5;exact p17 Q0 25 c0 erz c5 d n j re a6 ezr t m s u0 y x l;exact p17 Q0 26 u5 c5 ut n j u0 erz u1 u6 t m s u3 y x l;rcases alignedPay with c5|⟨c5,e8⟩;exact p17 Q0 27 c0 erz u0 re n ezr a6 j un t m s c5 y x l;exact p17 Q0 28 e8 u0 u5 u6 n ezr u3 j u1 t m s erz y x l;exact p17 Q0 29 c0 b9 ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with c5|c5;exact p17 Q0 30 c0 erz u1 u0 n ezr a6 j un t m s c5 y x l;exact p17 Q0 31 u5 c5 ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with c5|c5;exact p17 Q0 30 c0 erz u1 u0 n ezr a6 j un t m s c5 y x l;exact p17 Q1 0 u5 c5 ez n erz u3 u0 j ut t m s v2 y x l
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact vd7 Q0o 1 u6 a6 d vr vw c3 u3 l
        ·exact p17 Q1 1 c0 ez u3 a6 n erz o c3 j ut t m s y x l
      ·exact vd1 Qv 0 j a6
      ·rcases h.zeros60 with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩;exact vd1 Qv 0 j b1;exact p17 Q1 2 a6 u5 ez ezr j n b7 un y8 t m s v7 y x l;rcases h.zero67plus with o|o|o|o|⟨o,c4⟩|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 1 b7 o;exact p17 Q0 1 c0 ezr u1 erz n v2 c3 j un t m s o y x l;exact p17 Q0 2 o erz u3 n v2 u6 u0 j ut t m s u5 y x l;exact p17 Q1 3 o un erz n ezr u5 u3 j u0 t m s u1 y x l;exact p17 Q0 4 o u3 u1 ezr erz n u6 c3 j ut t m s y x l;exact p17 Q1 4 o u0 j n u6 erz u1 ezr u3 t m s u5 y x l;exact p17 Q1 5 o j ezr u5 u3 n u6 erz u0 t m s u1 y x l;rcases h.zero66 with o|o|o|o;exact vd1 Qv 1 o j;exact vd3 Qj 1 b7 o;rcases h.zero67plus with d|d|d|d|⟨d,c6⟩|d|d|d;exact vd1 Qv 1 d j;exact vd3 Qj 1 b7 d;rcases h.zero67 with b9|b9|b9|⟨b9,e1⟩|b9|b9|b9;exact vd1 Qv 1 b9 j;exact vd3 Qj 0 b9 b7;exact p17 Q1 6 c0 u0 u6 erz n ezr b9 j u1 t m s d y x l;exact p17 Q1 7 c0 e1 u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 8 c0 b9 u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 9 b9 u0 u6 erz n ezr c0 j u1 t m s d y x l;exact p17 Q1 10 b9 u6 c0 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 11 d erz u0 ez n u6 u1 j ut t m s u5 y x l;exact p17 Q1 12 u5 c6 erz ez n u6 u0 u1 j t m s ut y x l;exact p17 Q1 13 d erz u6 c0 n u1 u3 ezr j t m s u0 y x l;exact p17 Q1 14 d erz u6 u3 n ut u5 u1 j t m s u0 y x l;exact p17 Q1 15 d u6 u5 erz n ut u3 u1 j t m s u0 y x l;exact p17 Q1 16 c0 o ez erz n v7 j y8 re t m s ezr y x l;exact p17 Q0 14 c0 u3 ez u1 n erz c3 j ut t m s u0 y x l;rcases h.alignedZero73 b1 b7 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Q1 17 c0 v2 ut u6 n o u0 j erz t m s d y x l;exact p17 Q1 18 u5 d u1 u6 n u3 u0 erz j ut t m s y x l;rcases alignedPay with d|⟨d,c6⟩;exact p17 Q1 19 d c4 u0 o erz n ezr j u1 t m s u6 y x l;exact p17 Q1 20 u3 c6 u5 u0 erz n ezr j u1 t m s u6 y x l;exact p17 Q0 19 c0 o ez v2 n erz u3 u0 j ut t m s y x l;rcases alignedPay with d|d;exact p17 Q1 21 c0 o u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q0 21 d v2 ez u3 n erz u5 u0 j ut t m s y x l;rcases alignedPay with d|d;exact p17 Q1 22 c0 o j u1 n u6 erz ezr u0 t m s d y x l;exact p17 Q0 23 d v2 u3 n erz u5 u0 j ut t m s ez y x l;rcases h.alignedZero73 b1 b7 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with d|d;exact p17 Q1 23 c0 v2 ut u6 n o u0 j erz t m s d y x l;exact p17 Q1 18 u5 d u1 u6 n u3 u0 erz j ut t m s y x l;rcases alignedPay with d|⟨d,c6⟩;exact p17 Q1 24 c0 c4 u0 u6 n ezr erz j u1 t m s d y x l;exact p17 Q1 25 c6 u5 u0 u6 n ezr erz j u1 t m s u3 y x l;exact p17 Q0 29 c0 o ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with d|d;exact p17 Q1 26 c0 o u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q0 31 u5 d ez n erz u3 u0 j ut t m s v2 y x l;rcases alignedPay with d|d;exact p17 Q1 27 c0 o u6 u0 n ezr erz j u1 t m s d y x l;exact p17 Q1 0 u5 d ez n erz u3 u0 j ut t m s v2 y x l
     ·exact p17 Q1 28 b8 v2 re az ez n v6 ezr v5 erz un t m s y l
    ·rcases h.fix with j|⟨j,b5,b8⟩;rcases h.noGPay with a6|⟨a6,c2⟩|a6;rcases h.zeros60 with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩;exact vd1 Qv 0 j b1;exact p17 Q1 29 u1 h.so u5 u3 n h.b0 b7 v5 j ut t m s a6 b3 x l;exact p17 Q1 30 erz u1 u3 n v2 u0 j ut c0 t m s u5 b3 x l;exact p17 Q1 31 a6 u1 n ezr erz ez j un c0 t m s u5 b3 x l;exact p17 Q5 0 u3 ez u1 n erz c3 j ut c0 t m s u0 b3 x l;exact p17 Q5 1 u5 ez a6 n ezr j erz u1 un c0 t m s b3 x l;exact p17 Q5 2 ez u5 u1 n ezr a6 erz j c0 t m s un b3 x l;exact vd1 Qv 0 j a6;rcases h.zeros60 with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩;exact vd1 Qv 0 j b1;exact p17 Q5 3 u5 ez ezr j n b7 un y8 a6 t m s v7 b3 x l;exact p17 Q1 30 erz u1 u3 n v2 u0 j ut c0 t m s u5 b3 x l;exact p17 Q5 4 y8 ez erz n u1 j ezr un c0 t m s u5 b3 x l;exact p17 Q5 0 u3 ez u1 n erz c3 j ut c0 t m s u0 b3 x l;exact p17 Q5 5 a6 ez u1 n erz ezr j re c0 t m s u5 b3 x l;exact p17 Q5 6 a6 ez u1 n ezr erz j un c0 t m s u5 b3 x l;exact p17 Q5 7 v2 re az ez n v6 ezr v5 erz un b8 t m s b3 l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩|⟨a5,y,b3⟩;rcases h.fix with j|⟨j,b5,b8⟩;exact p17 Q5 8 u0 ut erz w7 n av re j u1 v5 t m b2 y x l;exact p17 Q5 9 v2 re az ez n v6 ezr v5 erz un b8 t m b2 y l;exact p17 Q5 10 u0 ezr erz w7 n av re v6 u1 v5 t m b2 b3 x l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩
    ·rcases h.noGPay with j|⟨j,b5⟩|j;exact p17 Q5 11 u1 ez az v2 n j u3 v5 um v6 t m s y x l;exact p17 Q5 12 b5 v2 ez az u0 n erz u1 v6 ezr t m s y w7 l;rcases h.fix with a6|⟨a6,c2,d0⟩;exact p17 Q5 13 j u0 ez az v2 n erz u1 a6 ut t m s y x l;exact p17 Q5 14 d0 v2 ez az u0 n erz u3 v6 t m s ezr y j l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y⟩
    ·exact p16 Qw 8 rb v2 ez ezr n uv erz um v6 t m s y x l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s,b2⟩|⟨a8,s,b2⟩|⟨a8,s⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3⟩|⟨a5,y,b3⟩|⟨a5,y⟩
    ·rcases h.vCases with j|⟨j,b5,b8,b4,d6,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with a6|a6;exact vd6 Q0i 0 a6 u1 kwz ez l;rcases h.uCases with b1|⟨b1,b7,c3,c0,d4⟩;rcases splitGap53 h.modT (by decide) (0) with o|o;exact p16 Qw 9 b1 a6 j n h.b0 h.so v7 v5 o t m b2 y8 b3 x a8;exact p16 Qw 10 un a6 j n h.b0 o v7 v5 v6 h.so t m b2 y8 b3 a8;rcases h.fix with o|⟨o,c4,c9⟩;exact vd1 Qv 1 b7 o;exact p17 Q5 15 v6 c3 a6 n d4 c9 v5 j ez t m b2 um b3 y8 l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact p16 Qw 11 kz ez v7 n kwz v5 uv d6 t m b2 j b3 x l
    ·exact p16 Qw 12 kz kwz ez n v7 uk v5 v6 t m b2 uv b3 x l
    ·exact vd3 Qj 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3⟩|⟨a5,y,b3⟩|⟨a5,y⟩;exact p16 Qw 13 kz kwz ez n v7 uk v5 v6 t m b2 uv b3 x l;exact p16 Qw 14 kz kwz ez n v7 uk v5 v6 t m b2 uv b3 x l;exact vd3 Qj 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,y,b3⟩|⟨a5,y,b3⟩|⟨a5,y⟩;exact vd3 Qj 2 a5 a8;exact vd3 Qj 2 a5 a8;exact p16 Qw 15 ez kwz n v7 uk v5 uv v6 t m s kz y x a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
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
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,y⟩|⟨m,y⟩|⟨m,y,d3⟩|⟨m,y,d3⟩|⟨m,y⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with s|s;exact p17 Q5 16 d s ie u0 h.so u1 h.b0 u2 uk x o y l um jetCost t hg;exact p18 Qa 0 m s d h.so h.q.ha u1 h.b0 u0 u4 u2 av x o y l jetCost t hg;rcases hf with s|s;exact p17 Q5 17 h.so j ie u4 u1 h.b0 s u2 uv x o y n u0 jetCost t hg;exact p18 Qa 1 h.so m u4 u0 d u1 h.b0 av s u2 x un o y n jetCost t hg;exact vd3 Qj 3 m j;exact vd3 Qj 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 5 m j;rcases hf with s|s;exact p17 Q5 18 h.so m u4 u1 h.b0 ie s u2 uv x o y n u0 jetCost t hg;exact p18 Qa 2 h.so m u4 u0 d u1 h.b0 av s u2 x un o y n jetCost t hg;exact vd3 Qj 6 m j;exact vd3 Qj 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 8 j m;exact vd3 Qj 9 l m;rcases hf with s|s;exact p17 Q5 19 u2 h.so s ie u4 u1 h.b0 hg uv x l d3 n u0 jetCost t m;exact p18 Qa 3 u2 h.so s u4 u0 d u1 h.b0 av hg un x l d3 n jetCost t j;exact p18 Qa 4 hw u5 ie her gr uv cm d av x o d3 l um jetCost t j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 10 j m;exact vd3 Qj 11 l m;exact vd3 Qj 12 j m;exact p18 Qa 5 hw u5 ie uv her gr x cm av d o d3 l um jetCost t m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qj 13 j m;exact vd3 Qj 14 l m;exact vd3 Qj 15 j m;exact p18 Qa 6 hw u5 ie uv her gr av cm d x o y l um jetCost t m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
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
  have rv:2*v≤r:=by have:=h.q.hv;have:=u0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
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
     rcases step53 k (5) with a4|a4;exact p18 Qa 9 hk ie h.so wax0 u5 a4 lmu s um n hg j c1 h.b0 u1 b6 m wax3;exact p18 Qa 10 a4 hk o wax0 u5 ie s uv n hg j c1 lmu x b6 m wax3
   ·obtain ⟨d,a1,b2⟩:=mixCell
    obtain ⟨l,a3,b3⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Q06 3 hk x h.so ie j u5 h.b0 o un s av n b3 cm b2 u0 lmu m wax2
    ·have a6:=j
     have b1:=j
     rcases splitGap53 h.modT (by decide) (0) with a4|a4;exact p17 Q5 20 h.so x o g0x0 hk h.b0 ie s a4 b3 cm b2 wax0 ur u0 m wax2;exact p17 Q5 21 hk h.q.hs x a4 o g0x0 un ie s n b3 cm b2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d|d;rcases nu2 with l|l;rcases nu with j|j;exact p21 QR 0 hk x h.so u3 d u1 h.b0 o cm s av n y2 y hL lmu3 j y3 l m g0x0;exact p21 QR 1 cm hk o j u3 d h.so h.b0 x u1 n y u0 lmu3 s y2 av y3 l m g0x0;rcases nu with j|j;exact p21 QR 2 cm hk o l u3 d h.so h.b0 x un n y2 lmu3 u0 y s av y3 j m g0x0;exact p21 QR 3 cm hk o l ie d h.so h.b0 x un n y2 u0 y s j av y3 lmu3 m g0x0;rcases nu2 with l|l;rcases nu with j|j;exact p21 QR 4 cm hk o d u3 l h.so h.b0 x u1 lmu3 n lmu2 y y2 j av y3 s m g0x0;exact p21 QR 5 cm hk o u3 l h.so h.b0 x u1 n y u0 lmu2 s y2 av y3 j m g0x0;rcases nu with j|j;exact p21 QR 6 cm hk o u3 j h.so h.b0 x un n y2 lmu u0 y s av y3 l m g0x0;rcases h.bucket hg with a6|⟨a6,c2⟩|⟨a6,c2⟩|⟨a6,c2⟩;exact vd1 Qv 2 a6 g0x0;exact p20 Q0j 0 h.so x o d ie hk h.b0 c2 s n y2 ur y lmu3 j u0 y3 l m g0x0;exact p20 Q0j 1 h.so c2 o d x hk h.b0 ie s n y2 ur y lmu3 j u0 y3 l m a6;exact p20 Q0j 2 h.so x o c2 d hk h.b0 ie s n y2 ur y lmu3 j u0 y3 l m a6
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q07 0 hw l h.b0 v4 t h.so v2 wax0 hg
   ·exact vd8 Q07 1 t hw v4 v2 h.so h.b0 wax0 l hg
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    exact p18 Qa 11 hw l u7 t v2 h.so v9 h.b0 av hg ie d wax1 wax2 b2 b3 n wax0
   ·obtain ⟨a8,a1⟩:=mixCell
    obtain ⟨a5,a3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 v5 (by decide) (14) with x|x;rcases step53 r (28) with m|m;exact vd8 Q07 2 h.so l t v2 m h.b0 v4 hg wax0;exact p18 Qa 12 hg d j av m v9 h.b0 wax0 x h.so l t u0 wax1 a1 a3 n la;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;exact p17 Q5 22 x m u2 o cm g0x0 h.b0 wax0 d j u0 wax1 a1 h.so a3 n ie;rcases step53 r (30) with s|s;exact vd9 QO 0 hg h.so l x c3 ie h.b0 s t wax0;rcases splitGap53 v5 (by decide) (15) with a9|a9;exact p17 Q5 23 o s j cm uv g0x0 h.b0 wax0 h.so d t u0 wax1 a1 a9 a3 n;exact p17 Q5 24 o a9 u2 j h.so cm g0x0 h.b0 wax0 uv t u0 wax1 a1 d a3 n;rcases splitGap53 v5 (by decide) (14) with x|x;rcases step53 r (28) with m|m;exact vd8 Q07 3 l v4 v2 m h.b0 hg h.so t wax0;exact p18 Qa 13 hg d un av j v9 h.b0 wax0 u7 v4 l m u0 wax1 a1 a3 x la;exact p17 Q5 25 j u2 un o g0x0 u7 h.b0 wax0 d x u0 wax1 a1 h.so a3 cm ie
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    obtain ⟨a5,a3,b3,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (25) with x|x;exact p18 Qa 14 x l h.b0 t v2 v9 h.so d hg ie av j wax1 wax3 c1 b6 n wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;rcases step53 k (19) with s|s;exact p17 Q5 26 d t h.so m s x g0x0 h.b0 ie cm j wax1 wax3 c1 b6 n wax0;exact p18 Qa 15 ie u2 s j o av v9 hg d l m wax1 wax3 c1 b6 n wax0;rcases step53 r (27) with s|s;exact p18 Qa 16 h.so wax0 um c3 v9 ie t hg h.b0 l j wax1 wax3 c1 d b6 n s;exact p17 Q5 27 s ie um d o g0x0 h.b0 u2 h.so cm j wax1 wax3 c1 b6 n wax0;rcases step53 r (25) with x|x;exact p18 Qa 17 u7 l h.b0 t v2 j v9 h.so d hg ie un wax1 wax3 c1 b6 x wax0;rcases step53 k (19) with m|m;exact p17 Q5 28 j u7 h.so un m x g0x0 h.b0 ie cm d wax1 wax3 c1 b6 t wax0;exact p18 Qa 18 ie u2 m un u7 av v9 hg j l d wax1 wax3 c1 b6 o wax0
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (22) with x|x;rcases splitGap53 v5 (by decide) (10) with m|m;exact vd9 QO 1 v4 t m v2 l y5 h.b0 hg h.so wax0;exact vd9 QO 2 ie l t x v2 h.so h.b0 hg m wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;rcases splitGap53 v5 (by decide) (11) with s|s;rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩;exact p17 Q5 29 o d h.so cm g0x0 h.b0 a9 s x m j u0 wax2 b2 b3 n wax0;exact vd6 Q0i 1 l e4 c6 y5 s hg wax0;rcases step53 k (21) with a9|a9;exact p17 Q5 30 cm m d ie g0x0 h.so s h.b0 a9 j u0 wax2 b2 t b3 n wax0;exact p17 Q5 31 ie u2 a9 d o g0x0 s cm j u0 wax2 b2 m b3 n wax0;rcases step53 k (21) with s|s;rcases step53 e (0) with a9|a9;exact vd9 QO 3 l a9 s t h.so h.b0 hg c3 ie wax0;rcases splitGap53 v5 (by decide) (11) with b9|b9;exact vd9 QO 4 l y5 t b9 h.b0 h.so hg c3 v4 wax0;exact p17 Q08 0 cm s um b9 g0x0 h.so a9 t d h.b0 j u0 wax2 b2 b3 n wax0;rcases h.fix with a9|⟨a9,c6,d9⟩;exact vd1 Qv 1 b7 a9;rcases step53 r (24) with b9|b9;exact vd5 Q0v 0 l b9 s c3 hg wax0;rcases splitGap53 v5 (by decide) (12) with c5|c5;exact p18 Qa 19 d9 l j u7 cm g0x0 b9 s uv c5 o u0 wax2 b2 c6 b3 wax0;exact p18 Qa 20 d9 l u7 j c5 ie g0x0 o uv s u0 wax2 b2 cm b3 u2 wax0;rcases step53 r (22) with x|x;rcases splitGap53 v5 (by decide) (10) with m|m;exact vd9 QO 5 m v2 l y5 h.b0 hg h.so v4 t wax0;exact vd9 QO 6 l t v2 h.so h.b0 hg m ie x wax0;rcases splitGap53 v5 (by decide) (11) with m|m;rcases h.vCases with s|⟨s,c4,c9,d2,d5,e2⟩;exact p17 Q08 1 j d h.so u7 g0x0 h.b0 s m x un o u0 wax2 b2 b3 cm wax0;exact vd2 Q0w 0 j d5 un;rcases step53 k (21) with s|s;exact p17 Q08 2 u7 un d j g0x0 h.so m h.b0 s ie u0 wax2 b2 t b3 cm wax0;exact p17 Q08 3 j u2 d o g0x0 m un u7 ie u0 wax2 b2 s b3 cm wax0
   ·obtain ⟨a8,a1,b2,_⟩:=mixCell
    obtain ⟨a5,a3,b3,_⟩:=jetCell
    rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qa 21 b5 o w7 v2 lm g0x0 ie u7 u2 cm av wax1 wax2 b2 b3 l wax0;rcases splitGap53 v5 (by decide) (10) with x|x;exact p18 Qa 22 b4 av lm b5 x l v9 v4 y5 j un wax1 wax2 b2 b3 n wax0;rcases step53 p (79) with m|m;rcases h.vCases with s|⟨s,c4,c9,d2,d5,e2⟩;exact p18 Qa 23 b4 l s m x g0x0 cm ie j ut wax1 wax2 b2 b5 b3 n wax0;exact vd9 QO 7 b4 m v8 s l g0x0 v4 c4 wax0;exact p18 Qa 24 u2 l o x g0x0 cm m ie j ut wax1 wax2 b2 b5 b3 n wax0;rcases h.vCases with x|⟨x,c2,d0,c7,d8,e0⟩;exact p18 Qa 25 b4 l cm v2 g0x0 o b5 lm j ut wax1 wax2 b2 x b3 n wax0;exact vd6 Q0i 2 v8 o x y5 b8 c2;exact p18 Qa 26 b4 t b5 l ie g0x0 lm cm u2 j ut wax1 wax2 b2 b3 n wax0;exact p18 Qa 27 b4 t cm u2 l g0x0 ie b5 lm j ut wax1 wax2 b2 b3 n wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qa 28 b5 o u2 w7 ie g0x0 lm cm v2 u7 av u0 y7 a1 a3 l wax0;exact p18 Qa 29 b4 o l u2 b5 g0x0 cm t j ut u0 y7 a1 v8 a3 n wax0;exact p18 Qa 30 b4 o cm high.w5 v8 g0x0 ie lm j ut u0 y7 a1 l a3 n wax0;exact p18 Qa 31 b4 t cm l ie b5 g0x0 u2 lm j ut u0 y7 a1 a3 n wax0;exact p18 QC 0 b4 cm u2 b5 l g0x0 t lm j ut u0 y7 a1 ie a3 n wax0
    ·obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     exact p18 QC 1 ge8 w7 l lm o ie g0x0 u2 cm v8 av u7 u0 wax1 a1 a3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a8|⟨a8,a1⟩|a8;exact p18 QC 2 t l u2 g0x1 v2 a8 h.b0 o h.so d av u7 u0 y y2 y3 n g0x0;exact p18 QC 3 h.so o av g0x1 l u2 h.b0 d g0x0 t u7 un a1 y y2 y3 n a8;rcases h.fix with a5|⟨a5,a3,b3⟩;rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact vd1 Qv 1 j a5;exact p18 QC 4 b4 av u2 g0x1 l o g0x0 ie lm a5 ut u0 y y2 y3 n a8;exact p18 QC 5 b4 g0x1 g0x0 lm v8 l b5 d a5 ut u0 y y2 o y3 n a8;exact p18 QC 6 b4 t g0x0 u2 ie lm g0x1 l a5 ut u0 y y2 b5 y3 n a8;exact p18 QC 7 b4 g0x1 l g0x0 lm t ie b5 u2 a5 ut u0 y y2 y3 n a8;exact p18 QC 8 b3 g0x1 u2 g0x0 o lm v8 ie u7 d l av u0 y y2 y3 a8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a8|⟨a8,a1,b2⟩|a8;exact p18 QC 9 t g0x1 u2 a8 v2 l h.b0 o h.so d av u7 u0 y y2 y3 n g0x0;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p18 QC 10 d g0x1 o av u2 l v8 h.b0 t g0x0 a5 h.so a1 y y2 y3 n a8;exact p18 QC 11 a5 g0x1 o av u2 l v8 h.b0 u7 h.so un d a1 y y2 y3 t g0x0;exact p18 QC 12 a8 g0x0 o lm l ie w7 u2 cm v8 av u7 u0 y y2 y3 n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 QC 13 o l u2 v2 g0x1 lm h.b0 ie h.so d av u7 u0 y y2 y3 n cm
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
theorem G64Psi73psiex324a0n0sb:JRulesB72 .e .psi 64 ⟨113129272713454912,113129272713454912,-166863613703488512,26371911888789996,80740689150353684,-107112601039143680,-20989676486008852,0,5390488457454489,166863613703488512,2491070810199296,-29875506332172416,-43683178215048341,0,4106808900900186,0,1078257479862881⟩ 2012646681913570 1368936300300062:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have t:=h.q.hL
  have u0:=h.q.he.1
  have u1:=h.q.hr
  have u2:=h.q.hv.2
  have u3:=h.q.hv.1
  have u6:=h.q.hi
  have u7:=h.limit
  have v0:=hz.hw
  have v6:=h.pay.pos
  have w2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,d3,d1⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s,b2,c1⟩|⟨a8,s,b2,c1,d7⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3,b6⟩|⟨a5,n,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with d|d;exact p16 QD 0 j u6 erz u3 m ezr v6 d l d1 c1 b6 x;exact p16 QD 1 j re erz ezr m u6 v6 v1 un l d1 c1 b6 d;rcases splitGap53 h.modT (by decide) (0) with d|d;exact p16 QD 2 j u6 erz u3 m ezr v6 d l d1 c1 c8 x;exact p16 QD 3 j re erz ezr m u6 v6 v1 un d l d1 c1 c8
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3,b6⟩|⟨a5,n,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with d|d;exact p16 QD 4 j u6 erz u3 m ezr v6 d l d1 d7 b6 x;exact p16 QD 5 j re erz ezr m u6 v6 v1 un d l d1 d7 b6;rcases splitGap53 h.modT (by decide) (0) with d|d;exact p16 QD 6 j u6 erz u3 m ezr v6 d l d1 d7 c8 x;exact p16 QD 7 j re erz ezr m u6 v6 v1 un d l d1 d7 c8
  ·have mixZ:=pickZero73_1 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩|⟨a8,s,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,b3⟩
    ·rcases h.noGPay with d|⟨d,b5⟩|d
     ·exact p17 Q2 0 u3 ez az v0 m d u2 v6 um v1 t l s n x j
     ·exact p17 Q2 1 b5 v0 ez az u1 m erz u2 v1 ezr t l s n w2 j
     ·rcases h.fix with y|⟨y,c2,d0⟩
      ·rcases h.zeros60 with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩
       ·exact vd1 QS 0 b1 y
       ·exact p17 Q2 2 d u7 ez ezr y m b7 un u0 t l s u6 n x j
       ·rcases h.zero67plus with a4|a4|a4|a4|⟨a4,c4⟩|a4|a4|a4;exact vd1 QS 0 a4 y;exact vd3 Qs 0 a4 b7;exact p17 Q2 3 c0 ezr u3 erz m v0 c3 y un t l s a4 n x j;exact p17 Q2 4 a4 erz u2 m v0 u1 u0 y ut t l s u7 n x j;exact p17 Q2 5 a4 un u2 m ezr u7 c4 y erz t l s u0 n x j;exact p17 Q2 6 a4 u2 u3 ezr y m erz u0 c3 ut t l s n x j;exact p17 Q2 7 a4 u2 un m u0 erz u3 ezr y t l s u7 n x j;exact p17 Q2 8 a4 y u7 erz u3 m u0 un u2 t l s ezr n x j
       ·rcases h.zero66 with a4|a4|a4|a4
        ·exact vd1 QS 0 a4 y
        ·exact vd3 Qs 1 b7 a4
        ·rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩
         ·rcases h.alignedZero73 b1 b7 with ⟨o,alignedPay⟩|⟨⟨o,e1⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with c5|c5;exact p17 Q2 9 c0 u1 u0 erz m ezr o y u3 t l s c5 n x j;exact p17 Q2 10 c5 u3 u1 u0 m erz u7 y ut t l s u2 n x j;rcases alignedPay with c5|⟨c5,e8⟩;exact p17 Q2 11 c0 e1 u0 u1 m ezr erz y u3 t l s c5 n x j;exact p17 Q2 12 u7 e8 u1 u2 m u3 erz y ut t l s u0 n x j;exact p17 Q2 13 c0 o u0 m ezr u1 erz y ut t l s u2 n x j;rcases alignedPay with c5|c5;exact p17 Q2 14 o u1 u0 erz m ezr c0 y u3 t l s c5 n x j;exact p17 Q2 15 c5 erz u2 m u3 u7 u0 y ut t l s u1 n x j;rcases alignedPay with c5|c5;exact p17 Q2 16 o u1 c0 u0 m ezr erz y u3 t l s c5 n x j;exact p17 Q2 17 c5 u0 u7 erz m u3 u2 y ut t l s u1 n x j
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a9
          exact p17 Q2 18 c0 vr ez erz m u6 ut uv y t l s c6 n x j
        ·exact p17 Q2 19 c0 a4 ez erz m u6 y un h.q.he.2 t l s ezr n x j
       ·exact p17 Q2 20 c0 u2 u3 erz m c3 ez y ut t l s u1 n x j
       ·rcases h.vCases with a4|⟨a4,c4,c9,d2,d5,e2⟩
        ·rcases h.neg hz with a9|⟨a9,c6⟩;rcases h.alignedZero73 b1 b7 with ⟨o,alignedPay⟩|⟨⟨o,e1⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with c5|c5;exact p17 Q2 21 c0 v0 ut u0 m o u1 y erz t l s c5 n x j;exact p17 Q2 22 u7 c5 u3 ez m u0 u1 y ut t l s erz n x j;rcases alignedPay with c5|⟨c5,e8⟩;exact p17 Q2 23 e1 u1 o u0 m ezr erz y u3 t l s c5 n x j;exact p17 Q2 24 e8 u7 u1 u0 m ezr erz y u3 t l s u2 n x j;exact p17 Q2 25 c0 o u0 u3 m erz u1 y ut t l s u2 n x j;rcases alignedPay with c5|c5;exact p17 Q2 26 o u1 u0 erz m ezr c0 y u3 t l s c5 n x j;exact p17 Q2 27 c5 v0 u0 u2 m erz u7 y ut t l s u1 n x j;rcases alignedPay with c5|c5;exact p17 Q2 28 o u1 u0 erz m ezr c0 y u3 t l s c5 n x j;exact p17 Q2 29 c5 v0 u0 u2 m erz u7 y ut t l s u1 n x j;rcases h.zero67 with o|o|o|⟨o,e1⟩|o|o|o;exact vd1 QS 1 y o;exact vd3 Qs 0 o b7;exact p17 Q2 30 u7 y u6 re ut m a4 o u1 a9 t l s n x j;exact p17 Q2 31 re e1 u0 u7 m a9 u6 a4 y ut t l s n x j;exact p17 Qb 0 re o u0 a9 m av u6 a4 y un t l s n x j;exact p17 Qb 1 o u0 u6 a9 m u7 re a4 y ut t l s n x j;exact p17 Qb 2 o u0 u6 a9 m u7 re a4 y ut t l s n x j
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a4
         exact p17 Qb 3 c0 d ez u0 m u6 vr uv y t l s c4 n x j
       ·rcases h.vCases with a4|⟨a4,c4,c9,d2,d5,e2⟩
        ·rcases h.alignedZero73 b1 b7 with ⟨a9,alignedPay⟩|⟨⟨a9,c6⟩,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩;rcases alignedPay with o|o;exact p17 Qb 4 c0 erz ut u1 m a9 v0 y u0 t l s o n x j;exact p17 Q2 22 u7 o u3 ez m u0 u1 y ut t l s erz n x j;rcases alignedPay with o|⟨o,e1⟩;exact p17 Qb 5 c0 c6 u1 u0 m ezr erz y u3 t l s o n x j;exact p17 Q2 24 e1 u7 u1 u0 m ezr erz y u3 t l s u2 n x j;exact p17 Qb 6 c0 a9 u0 v0 m erz u2 y ut t l s u1 n x j;rcases alignedPay with o|o;exact p17 Qb 7 a9 erz u0 u1 m ezr c0 y u3 t l s o n x j;exact p17 Qb 8 o u2 u0 v0 m erz u7 y ut t l s u1 n x j;rcases alignedPay with o|o;exact p17 Qb 9 a9 erz u0 u1 m ezr c0 y u3 t l s o n x j;exact p17 Qb 10 o u2 u1 v0 m erz u7 y ut t l s u0 n x j
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a4
         exact p17 Qb 11 c0 d ez u0 m u6 vr uv y t l s c4 n x j
      ·exact p17 Qb 12 d0 v0 ez az u1 m erz u2 v1 t l s ezr n d j
    ·rcases h.noGPay with d|⟨d,b5⟩|d;exact p17 Qb 13 u3 ez az v0 m d u2 v6 um v1 t l s b3 x j;exact p17 Qb 14 v0 ez az u1 m erz u2 v1 ezr b5 t l s b3 w2 j;rcases h.fix with y|⟨y,c2,d0⟩;rcases h.zeros60 with ⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩|⟨b1,b7,c3,c0⟩;exact vd1 QS 0 b1 y;exact p17 Qb 15 u7 ez ezr y m b7 un u0 d t l s u6 b3 x j;exact p17 Qb 16 erz u3 u2 m v0 u7 y ut c0 t l s u1 b3 x j;exact p17 Qb 17 ezr ez erz m u6 y un h.q.he.2 c0 t l s u7 b3 x j;exact p17 Qb 18 u2 u3 erz m c3 ez y ut c0 t l s u1 b3 x j;exact p17 Qb 19 d ez erz m ezr u6 y un c0 t l s u7 b3 x j;exact p17 Qb 20 d ez u6 m ezr y un u0 c0 t l s u7 b3 x j;exact p17 Qb 21 v0 ez az u1 m erz u2 v1 d0 t l s ezr b3 d j
   ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,b3⟩;rcases h.noGPay with d|⟨d,b5⟩|d;exact p17 Qb 22 u3 ez az v0 m d u2 v6 um v1 t l b2 n x j;exact p17 Qb 23 v0 ez az u1 m erz u2 v1 ezr b5 t l b2 n w2 j;exact p17 Qb 24 u1 ez az v0 m erz u2 v1 d t l b2 ezr n x j;exact p17 Qb 25 v0 ez az w2 m erz u2 ezr v1 rb t l b2 b3 x j
  ·have mixZ:=pickZero73_2 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩
   ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩
    ·rcases h.noGPay with d|⟨d,b5⟩|d;exact vd8 QP 0 v0 u0 az d h.b0 u3 u2 h.so j;exact p17 Qb 26 b5 v0 ez az u1 m erz u2 v1 ezr t l s n w2 j;rcases h.zeros60 with ⟨y,c2⟩|⟨y,c2⟩|⟨y,c2,d0,c7⟩|⟨y,c2,d0,c7⟩|⟨y,c2,d0,c7⟩|⟨y,c2,d0,c7⟩|⟨y,c2,d0,c7⟩;exact p17 Qb 27 c2 v0 ez az u1 m erz u2 v1 t l s ezr n d j;exact p17 Qb 28 d u7 ez ezr y m c2 un u0 t l s u6 n x j;exact p17 Qb 29 c7 erz u3 u2 m v0 u7 y ut t l s u1 n x j;exact p17 Qb 30 c7 ezr ez erz m u6 y un h.q.he.2 t l s u7 n x j;exact p17 Qb 31 c7 u2 u3 erz m d0 ez y ut t l s u1 n x j;exact p17 Qt 0 c7 d ez u6 m ezr y un u0 t l s u7 n x j;exact p17 Qt 1 c7 d ez u6 m ezr y un u0 t l s u7 n x j
  ·have mixZ:=pickZero73_3 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s⟩
   ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩
    ·exact p16 QD 8 rb v0 ez ezr m uv u2 um v1 t l s n x j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,s,b2⟩|⟨a8,s,b2⟩|⟨a8,s⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact p16 QD 9 ez kwz m u6 uk v6 uv v1 t l b2 kz b3 x j;exact p16 QD 10 ez kwz m u6 uk v6 uv v1 t l b2 kz b3 x j;exact vd3 Qs 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact p16 QD 11 ez kwz m u6 uk v6 uv v1 t l b2 kz b3 x j;exact p16 QD 12 ez kwz m u6 uk v6 uv v1 t l b2 kz b3 x j;exact vd3 Qs 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact vd3 Qs 2 a5 a8;exact vd3 Qs 2 a5 a8;exact p16 QD 13 ez kwz m u6 uk v6 uv v1 t l s kz n x a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hc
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
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,d3⟩|⟨m,s,d3⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Qt 2 o t ie u4 u0 uk u1 y d s l uv jetCost x hg;exact p18 Qc 0 m t o h.so h.q.hv.1 u0 h.b0 u3 av u1 y un d s l jetCost x hg;rcases hf with t|t;exact p17 Qt 3 h.so j ie o u0 h.b0 t u1 uv y d s n u3 jetCost x hg;exact p18 Qc 1 h.so m h.q.hv.1 u3 o u0 h.b0 av t u1 y un d s n jetCost x hg;exact vd3 Qs 3 m j;exact vd3 Qs 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qs 5 m j;rcases hf with t|t;exact p17 Qt 4 h.so m o u0 h.b0 ie t u1 uv y d s n u3 jetCost x hg;exact p18 Qc 2 h.so m h.q.hv.1 u3 o u0 h.b0 av t u1 y un d s n jetCost x hg;exact vd3 Qs 6 m j;exact vd3 Qs 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qs 8 j m;exact vd3 Qs 9 l m;exact p17 Qt 5 u1 ie her gr h.b0 u0 u3 o uv y l d3 n h.so jetCost x m;exact p18 Qc 3 hw u5 ie u4 her gr av cm o uv y d d3 l jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qs 10 j m;exact vd3 Qs 11 l m;exact vd3 Qs 12 j m;exact p18 Qc 4 hw u5 ie av u4 her gr y cm uv o d d3 l jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qs 13 j m;exact vd3 Qs 14 l m;exact vd3 Qs 15 j m;exact p18 Qc 5 hw u5 ie av u4 her gr uv cm o y d s l jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have o:=h.q.he.1
  have u0:=h.q.ha
  have u5:=h.q.hr
  have v1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u5;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d,a1⟩:=mixCell
    obtain ⟨l,a3⟩:=jetCell
    rcases nu with j|j;exact p19 Q09 0 hk o h.so u0 j v1 h.b0 ie s x av n l wax1 a1 a3 lmu m hg;exact p18 Qc 6 h.so hk s j v1 h.b0 ie x uv n l wax1 a1 o a3 lmu m hg
   ·obtain ⟨d,a1,b2,c1⟩:=mixCell
    obtain ⟨l,a3,b3,b6⟩:=jetCell
    rcases nu with j|j;exact p19 Q09 1 hk o h.so u0 j v1 h.b0 ie s x av n wax3 l hg c1 b6 m wax1;exact p18 Qc 7 h.so hk s j v1 h.b0 ie x uv n wax3 l hg c1 o b6 m wax1
   ·obtain ⟨d,a1,b2,c1⟩:=mixCell
    obtain ⟨l,a3,b3,b6⟩:=jetCell
    rcases nu with j|j;exact p19 Q09 2 hk o h.so u0 l v1 h.b0 ie s x av n hg j c1 b6 lmu m wax3;exact p18 Qc 8 h.so hk s l v1 h.b0 ie x uv n hg j c1 o b6 lmu m wax3
   ·obtain ⟨d,a1,b2⟩:=mixCell
    obtain ⟨l,a3,b3⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Q09 3 hk re h.so uk j g0x0 h.b0 ie s x av n b3 cm b2 u5 lmu m wax2
    ·have a6:=j
     have b1:=j
     rcases splitGap53 h.modT (by decide) (0) with a4|a4
     ·rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩
      ·exact p17 Qt 6 h.q.hK hk o a9 g0x0 s x a4 b3 cm b2 wax0 ur m wax2
      ·have vr:=hv a9
       exact p17 Qt 7 h.so hk uv g0x0 h.b0 s ie x a9 a4 b3 cm b2 wax0 rv m wax2
     ·exact p17 Qt 8 h.q.hK hk o a4 s g0x0 un ie x n b3 cm b2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d|d;rcases nu2 with l|l;rcases nu with j|j;exact p21 QT 0 hk o h.so u0 d s h.b0 ie cm x av n y2 hL y lmu3 j y3 l m g0x0;exact p21 QT 1 cm hk j u0 d h.so h.b0 o ie u5 n y s x lmu3 y2 av y3 l m g0x0;rcases nu with j|j;exact p21 QT 2 cm hk l u0 d h.so h.b0 o ie u5 n y2 s lmu3 x y av y3 j m g0x0;exact p21 QT 3 cm hk l uk d h.so h.b0 re ie u5 n y2 s x y j av y3 lmu3 m g0x0;rcases nu2 with l|l;rcases nu with j|j;exact p21 QT 4 cm hk s d u0 l h.so h.b0 o ie n x lmu2 y y2 j av y3 lmu3 m g0x0;exact p21 QT 5 cm hk u0 l h.so h.b0 o ie u5 n y s x lmu2 y2 av y3 j m g0x0;rcases nu with j|j;exact p21 QT 6 cm hk u0 j h.so h.b0 o ie u5 n y2 s lmu x y av y3 l m g0x0;rcases nearDiv53 nuq3 with a6|⟨a6,c2⟩;exact p20 Q0a 0 h.so hk s d ie h.b0 cm x uv n y2 a6 y lmu3 j o y3 l m g0x0;rcases h.bucket hg with b1|⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7⟩;exact vd1 QS 2 b1 g0x0;exact p20 Q0a 1 h.so a6 s hk h.b0 o ie x ur n b7 y2 rv y j y3 l m g0x0;exact p20 Q0a 2 h.so a6 s b7 h.b0 o ie x ur n hk y2 rv y j y3 l m b1;exact p20 Q0a 3 h.so a6 s b7 h.b0 o ie x ur n hk y2 rv y j y3 l m b1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have x:=h.q.hv.1
  have o:=h.q.hi
  have u0:=h.q.hL
  have u3:=h.q.he.1
  have u4:=h.pay.pos
  have v3:=h.q.ha
  have v6:=high.w2
  have v7:=h.q.hc
  have v8:=h.q.hv.2
  have y4:=h.q.he.2
  have w0:=h.q.hp
  have w4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u9 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QP 1 hw l h.b0 v8 x h.so v3 wax0 hg
   ·exact vd8 QP 2 x v3 v8 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,d,b3⟩:=jetCell
    exact p18 Qc 9 hw x u9 av ie h.so v7 h.b0 v3 hg l u4 wax1 wax2 b2 b3 s wax0
   ·obtain ⟨a8,a1⟩:=mixCell
    obtain ⟨a5,d⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (57) with m|m;exact p18 Qc 10 ie l x v3 h.so v7 h.b0 m hg u4 av j u0 wax1 a1 d s wax0;rcases h.uCases with n|⟨n,b7,c3,c0,d4⟩;rcases h.vCases with t|⟨t,c4,c9,d2,d5,e2⟩;rcases step53 k (35) with a9|a9;exact p17 Qt 9 u4 x h.so n a9 m g0x0 h.b0 ie cm j u0 wax1 a1 d s wax0;exact p17 Qt 10 cm m o j u4 g0x0 a9 t wax0 n u0 wax1 a1 d s ie;exact p18 Qc 11 t h.so hg n o u4 v7 h.b0 c4 wax0 l j u0 wax1 a1 d s ie;rcases step53 r (59) with t|t;exact p18 Qc 12 u4 h.so t um ie v7 h.b0 wax0 c3 hg l j u0 wax1 a1 x d s;exact p17 Qt 11 u3 t j cm uv g0x0 h.b0 wax0 h.so o x u0 wax1 a1 u4 d s;rcases step53 r (57) with m|m;exact p18 Qc 13 j l u9 v3 h.so v7 h.b0 un hg u4 x ie u0 wax1 a1 d m wax0;rcases h.vCases with n|⟨n,b7,c3,c0,d4,e7⟩;rcases step53 k (35) with t|t;exact p17 Qt 12 j u9 h.so un t m g0x0 h.b0 ie cm u4 u0 wax1 a1 d x wax0;exact p18 Qc 14 cm m o t u4 j v3 un n wax0 l u9 u0 wax1 a1 d ie;exact vd2 Q0b 0 j un d4
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    obtain ⟨a5,d,b3,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 w0 (by decide) (25) with m|m;rcases step53 k (37) with n|n;exact vd8 QP 3 n l h.b0 x v3 h.so hg v8 wax0;exact p18 Qc 15 l av h.b0 m u4 v7 v3 n hg la h.pay.pole.1 j wax1 wax3 c1 b6 s wax0;rcases h.uCases with n|⟨n,b7,c3,c0,d4⟩;rcases h.highCash64 high with ⟨t,c4⟩|t|⟨t,c4,c9,d2⟩|⟨t,c4,c9,d2⟩;exact vd2 Q0b 1 t n j;exact p18 Qc 16 m l ie t g0x0 u4 j o cm u3 wax1 wax3 c1 n b6 s wax0;exact p18 Qc 17 o ie h.so j v7 h.b0 l hg u4 n c4 wax1 wax3 c1 u3 b6 s wax0;exact p18 Qc 18 w4 y4 c9 h.so v8 v7 h.b0 l hg n j wax1 wax3 c1 x b6 s wax0;rcases splitGap53 w0 (by decide) (26) with t|t;rcases step53 r (52) with a9|a9;exact vd9 Q0c 0 h.so x l hg c3 h.b0 ie m a9 wax0;exact p18 Qc 19 t a9 x c3 uv v7 u4 h.so hg l j wax1 wax3 c1 h.b0 b6 s wax0;exact p17 Qt 13 u3 t uv h.so o g0x0 x cm h.b0 j wax1 wax3 c1 u4 b6 s wax0;rcases splitGap53 w0 (by decide) (25) with m|m;rcases step53 k (37) with n|n;exact vd8 QP 4 h.b0 l v8 x v3 hg n h.so wax0;exact p18 Qc 20 v3 l la h.b0 n j v7 av u4 hg u9 un wax1 wax3 c1 b6 m wax0;rcases step53 k (38) with n|n;exact p17 Qt 14 m u9 cm h.so x g0x0 h.b0 j un n u4 wax1 wax3 c1 ie b6 wax0;rcases h.vCases with t|⟨t,c4,c9,d2,d5,e2⟩;exact p17 Qt 15 m u9 u3 t g0x0 u4 un j o cm wax1 wax3 c1 n b6 wax0;exact vd2 Q0b 2 un j d5
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,d,b3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 w0 (by decide) (22) with m|m;rcases step53 r (44) with n|n;exact vd8 QP 5 v8 x h.so n v3 l h.b0 hg wax0;rcases h.uCases with t|⟨t,c4,c9,d2,d5⟩;rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩;exact p18 Qc 21 n l u4 t la v7 h.b0 a9 m hg av j u0 wax2 b2 b3 s wax0;exact vd6 Q0k 0 y4 l c6 e4 hg m wax0;exact vd9 Q0c 1 h.so l y4 x c9 h.b0 hg v8 m wax0;rcases h.uCases with n|⟨n,b7,c3,c0,d4⟩;exact p17 Qt 16 m n ie g0x0 h.b0 u4 u3 o h.so j u0 wax2 b2 cm b3 s wax0;rcases step53 r (46) with t|t;exact vd9 Q0c 2 h.b0 l h.so c3 ie t m x hg wax0;rcases splitGap53 w0 (by decide) (23) with a9|a9;exact p17 Qt 17 u4 x h.so t g0x0 uv cm o h.b0 j u0 wax2 b2 a9 b3 s wax0;exact p17 Qt 18 a9 x uv cm g0x0 o u3 h.so h.b0 j u0 wax2 b2 u4 b3 s wax0;rcases splitGap53 w0 (by decide) (22) with m|m;rcases step53 r (44) with n|n;exact vd8 QP 6 v8 x h.so v3 l hg h.b0 n wax0;rcases h.vCases with t|⟨t,c4,c9,d2,d5,e2⟩;exact p18 Qc 22 n l u4 v3 la v7 h.b0 t m j un u9 u0 wax2 b2 b3 hg wax0;exact vd2 Q0b 3 j d5 un;exact p17 Qt 19 m j g0x0 u9 h.b0 u4 un o u3 ie u0 wax2 b2 h.so b3 cm wax0
   ·obtain ⟨a8,a1,b2,_⟩:=mixCell
    obtain ⟨a5,d,b3,_⟩:=jetCell
    rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qc 23 b5 v6 o w4 u3 lm g0x0 ie cm u9 av wax1 wax2 b2 b3 l wax0;rcases splitGap53 w0 (by decide) (21) with m|m;rcases step53 r (42) with n|n;exact vd7 Q0p 0 x v8 b5 n lm hg l v3;rcases h.vCases with t|⟨t,c4,c9,d2,d5,e2⟩;rcases step53 p (158) with a9|a9;exact vd9 Q0c 3 b4 l v8 x g0x0 b5 y4 a9 m wax0;rcases step53 k (53) with b9|b9;exact p18 Qc 24 l m b9 v8 n g0x0 cm a9 b8 j ut wax1 wax2 b2 b3 s wax0;exact p18 Qc 25 b4 m o av y4 hg v7 b9 l j un wax1 wax2 b2 b3 s wax0;exact vd7 Q0p 1 l t m v6 hg v8 c4 y4;rcases h.vCases with n|⟨n,b7,c3,c0,d4,e7⟩;rcases h.highCash64 high with ⟨t,c4⟩|t|⟨t,c4,c9,d2⟩|⟨t,c4,c9,d2⟩;exact vd1 QS 0 t j;exact p18 Qc 26 b4 u3 o m g0x0 cm l ie j ut wax1 wax2 b2 t b3 s wax0;exact p18 Qc 27 d2 b5 n u3 l m g0x0 cm j ut wax1 wax2 b2 o b3 s wax0;exact p18 Qc 28 d2 cm b5 l m g0x0 n c9 j ut wax1 wax2 b2 o b3 s wax0;exact p18 Qc 29 b4 l n m g0x0 o cm ie uv j wax1 wax2 b2 b7 b3 s wax0;rcases h.vCases with m|⟨m,c2,d0,c7,d8,e0⟩;rcases step53 k (53) with n|n;exact vd8 QP 7 lm n g0x0 y4 b5 m l wax0;exact p18 Qc 30 b4 v3 b8 y4 o v7 n m j ut wax1 wax2 b2 l b3 s wax0;exact vd6 Q0k 1 o m b8 y4 v6 c2;exact p18 Qc 31 b4 lm x l b5 g0x0 cm ie u3 j ut wax1 wax2 b2 b3 s wax0;exact p18 Qn 0 b4 cm u3 b5 ie l g0x0 x lm j ut wax1 wax2 b2 b3 s wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,d⟩:=jetCell
     rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qn 1 b5 av u3 v6 ie g0x0 lm cm l u9 o u0 y7 a1 d w4 wax0;exact p18 Qn 2 b4 l o b5 u3 g0x0 cm x j ut u0 y7 a1 v6 d s wax0;rcases h.vCases with m|⟨m,c2,d0,c7,d8,e0⟩;exact p18 Qn 3 b4 cm v3 lm g0x0 o b5 m j ut u0 y7 a1 l d s wax0;exact vd6 Q0k 2 o b8 v6 y4 m c2;exact p18 Qn 4 b4 x cm l b5 g0x0 u3 lm j ut u0 y7 a1 ie d s wax0;exact p18 Qn 5 b4 u3 cm b5 l g0x0 x lm j ut u0 y7 a1 ie d s wax0
    ·obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,d⟩:=jetCell
     rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qn 6 b5 av u3 v6 ie g0x0 cm l lm u9 o u0 wax1 a1 d w4 ge8;exact p18 Qn 7 b4 l x b5 u3 g0x0 cm o v6 j ut u0 wax1 a1 d s ge8;exact p18 Qn 8 b4 ie cm high.w5 o g0x0 v6 y4 j ut u0 wax1 a1 l d s ge8;exact p18 Qn 9 b4 lm u3 l b5 g0x0 x cm j ut u0 wax1 a1 ie d s ge8;exact p18 Qn 10 b4 x cm b5 u3 g0x0 l lm j ut u0 wax1 a1 ie d s ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a8|⟨a8,a1⟩|a8;exact p18 Qn 11 av l u3 g0x1 x a8 h.b0 o h.so u4 u9 un u0 y y2 y3 s g0x0;exact p18 Qn 12 h.so o av g0x1 l u3 h.b0 u4 g0x0 x u9 un a1 y y2 y3 s a8;rcases h.mains60 high with ⟨a5,d⟩|⟨a5,d,b3,b6⟩|⟨a5,d,b3,b6⟩|⟨a5,d,b3,b6,c8⟩|⟨a5,d,b3,b6,c8⟩;exact p18 Qn 13 d g0x1 w4 o lm v6 ie u9 u3 g0x0 av u0 y y2 y3 l a8;exact p18 Qn 14 b6 o g0x1 u3 l d g0x0 x a5 ut u0 y y2 v6 y3 s a8;exact p18 Qn 15 b6 g0x1 g0x0 high.w5 v8 ie v6 o a5 ut u0 y y2 l y3 s a8;exact p18 Qn 16 b6 lm x l ie d g0x1 g0x0 u3 a5 ut u0 y y2 y3 s a8;exact p18 Qn 17 b6 g0x1 g0x0 u3 l x ie d lm a5 ut u0 y y2 y3 s a8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a8|⟨a8,a1,b2⟩|a8;exact p18 Qn 18 av g0x1 u3 a8 x l h.b0 o h.so u4 u9 un u0 y y2 y3 s g0x0;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p18 Qn 19 u4 g0x1 o av v3 l u3 h.b0 ie g0x0 a5 h.so a1 y y2 y3 s a8;exact p18 Qn 20 a5 g0x1 o av u3 l v6 h.b0 u9 h.so un u4 a1 y y2 y3 x g0x0;exact p18 Qn 21 a8 g0x0 o lm ie l w4 u3 cm v6 av u9 u0 y y2 y3 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Qn 22 av l u3 v6 g0x1 lm h.b0 o h.so u4 u9 un u0 y y2 y3 s cm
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
theorem G256Psi73psiex319a0n0R:JRulesB72 .e .psi 256 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ 10629114170637300393837330 5077149330848658803715082:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have y:=h.q.hL
  have u0:=h.q.he.1
  have u2:=h.q.hv.2
  have u4:=h.q.hr
  have u6:=h.q.hi
  have u7:=h.limit
  have v2:=h.q.hv.1
  have v5:=hz.hw
  have v6:=h.pay.pos
  have w1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v3 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,d3,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t,b2,c1⟩|⟨a8,t,b2,c1,d7⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3,b6⟩|⟨a5,n,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qx 0 l erz ezr s u6 v6 j un m d1 c1 b6 x;exact p16 Qx 1 l erz ezr s u6 v6 v3 un m d1 c1 b6 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qx 2 l erz ezr s u6 v6 j un m d1 c1 c8 x;exact p16 Qx 3 l erz ezr s u6 v6 v3 un j m d1 c1 c8
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3,b6⟩|⟨a5,n,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qx 4 l erz ezr s u6 v6 j un m d1 d7 b6 x;exact p16 Qx 5 l erz ezr s u6 v6 v3 un j m d1 d7 b6;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qx 6 l erz ezr s u6 v6 j un m d1 d7 c8 x;exact p16 Qx 7 l erz ezr s u6 v6 v3 un j m d1 d7 c8
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t⟩|⟨a8,t,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,b3⟩
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩
     ·exact p17 Q6 0 b5 v5 v2 az u4 s erz u2 v3 ezr y m t n w1 l
     ·exact p17 Q6 1 rb u7 ez ezr u2 s b5 j ut y m t u6 n x l
     ·rcases h.zero67plus with a6|a6|a6|a6|⟨a6,c2⟩|a6|a6|a6;exact vd1 QG 0 a6 j;exact vd3 Qp 0 b5 a6;exact p17 Q6 2 d ezr u0 erz s v5 b8 j un y m t a6 n x l;exact p17 Q6 3 a6 erz u2 s v5 u4 u0 j ut y m t u7 n x l;exact p17 Q6 4 a6 erz u2 s j u7 c2 ezr un y m t u0 n x l;exact p17 Q6 5 a6 ut v2 ezr b8 s erz u0 j y m t u2 n x l;exact p17 Q6 6 a6 u2 erz un s u0 v2 ezr j y m t u7 n x l;exact p17 Q6 7 a6 u2 u7 erz v2 s u0 un j y m t ezr n x l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.zero66 with b1|b1|b1|b1;exact vd1 QG 0 b1 j;exact vd3 Qp 0 b5 b1;rcases h.zero67plus with o|o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QG 0 o j;exact vd3 Qp 0 b5 o;rcases h.zero67 with a9|a9|a9|⟨a9,c6⟩|a9|a9|a9;exact vd1 QG 0 a9 j;exact vd3 Qp 0 b5 a9;exact p17 Q6 8 d u4 u0 erz s ezr a9 j v2 y m t o n x l;exact p17 Q6 9 d c6 u0 u4 s ezr erz j un y m t o n x l;exact p17 Q6 10 d a9 u0 u4 s ezr erz j un y m t o n x l;exact p17 Q6 11 a9 u4 u0 erz s ezr d j un y m t o n x l;exact p17 Q6 12 a9 u4 d u0 s ezr erz j un y m t o n x l;exact p17 Q6 13 o erz u0 u4 s ut u7 j v2 y m t u2 n x l;exact p17 Q6 14 u7 c4 erz s ezr u2 u0 j ut y m t u4 n x l;exact p17 Q6 15 o u0 d s ezr u4 erz j v2 y m t u2 n x l;exact p17 Q6 16 o erz u0 u2 s ezr u7 j ut y m t u4 n x l;exact p17 Q6 17 o erz u7 u0 s ezr u2 j ut y m t u4 n x l;exact p17 Q6 18 d b1 erz re s a6 h.q.he.2 j ut y m t u6 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       exact p17 Q6 19 d vr ez erz s u6 u2 j ut y m t c2 n x l
     ·exact p17 Q6 20 d u2 ezr b8 s erz j ut y m t v2 n x l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd8 QK 0 h.so v5 u0 b1 u2 h.b0 az v2 l;exact vd1 QG 0 b1 j;rcases h.alignedZero73 j b5 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with a9|a9;exact p17 Q6 21 d j u0 ezr s v5 o erz u4 y m t a9 n x l;exact p17 Q6 22 u7 a9 ez v2 s u0 u4 j ut y m t erz n x l;rcases alignedPay with a9|⟨a9,c6⟩;exact p17 Q6 23 c4 erz o u0 s u4 ezr j un y m t a9 n x l;exact p17 Q6 24 c6 erz u4 u0 s u7 ezr j v2 y m t u2 n x l;exact p17 Q6 25 d o u0 u2 s erz u4 a6 j ut y m t n x l;rcases alignedPay with a9|a9;exact p17 Q6 26 o u4 u0 erz s ezr d j un y m t a9 n x l;exact p17 Q6 27 a9 u4 u0 u2 s erz u7 a6 j ut y m t n x l;rcases alignedPay with a9|a9;exact p17 Q6 28 o u4 u0 ezr s d erz j un y m t a9 n x l;exact p17 Q6 29 a9 u4 u7 u0 s erz u2 ezr j ut y m t n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd7 Q0l 0 vw u0 vr u2 b8 a6 b1 l;exact vd1 QG 0 b1 j;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QG 0 o j;exact vd3 Qp 1 o b5;exact p17 Q6 30 d u6 a6 ezr s vr o un j y m t c2 n x l;exact p17 Q6 31 d c4 vr ez s u6 u0 uv j y m t c2 n x l;exact p17 Qd 0 d o ez vr s u6 u2 uv j y m t c2 n x l;exact p17 Qd 1 o vr ez u2 s u6 d uv j y m t c2 n x l;exact p17 Qd 2 o vr ez u6 s d u2 uv j y m t c2 n x l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd8 QK 0 h.so v5 u0 b1 u2 h.b0 az v2 l;exact vd1 QG 0 b1 j;rcases h.alignedZero73 j b5 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with a9|a9;exact p17 Qd 3 d j u0 ezr s erz o u4 v5 y m t a9 n x l;exact p17 Q6 22 u7 a9 ez v2 s u0 u4 j ut y m t erz n x l;rcases alignedPay with a9|⟨a9,c6⟩;exact p17 Qd 4 d c4 u0 u4 s ezr erz j un y m t a9 n x l;exact p17 Qd 5 c6 u0 u4 u7 s ezr erz j v2 y m t u2 n x l;exact p17 Qd 6 d o a6 u4 s erz u2 j ut y m t u0 n x l;rcases alignedPay with a9|a9;exact p17 Qd 7 o erz u0 u4 s ezr d j un y m t a9 n x l;exact p17 Qd 8 a9 u2 a6 u4 s erz u7 j ut y m t u0 n x l;rcases alignedPay with a9|a9;exact p17 Qd 9 o ezr u0 u4 s d erz j un y m t a9 n x l;exact p17 Qd 10 a9 erz u0 u4 s u7 u2 j ut y m t a6 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       exact p17 Qd 11 d rb ez vr u2 s u6 ut j y m t c2 n x l
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩;exact p17 Qd 12 v5 v2 az u4 s erz u2 v3 ezr b5 y m t b3 w1 l;exact p17 Qd 13 u7 ez ezr u2 s b5 j ut rb y m t u6 b3 x l;exact p17 Qd 14 erz u0 u2 s v5 u4 j ut d y m t u7 b3 x l;exact p17 Qd 15 ezr ez erz s u6 j un u0 d y m t u7 b3 x l;exact p17 Qd 16 u2 ezr b8 s erz j ut d y m t v2 b3 x l;exact p17 Qd 17 rb ez ezr j s u7 uv u0 d y m t u6 b3 x l;exact p17 Qd 18 rb ez ezr j s u7 un u0 d y m t u6 b3 x l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,b3⟩;exact p16 Qx 8 v5 ez ezr s uv u2 erz v3 rb y m b2 n x l;exact p16 Qx 9 v5 ez ezr s uv u2 erz v3 rb y m b2 b3 x l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩;exact p17 Qd 19 b5 v5 v2 az u4 s erz u2 v3 ezr y m t n w1 l;exact p17 Qd 20 rb u7 ez ezr u2 s b5 j ut y m t u6 n x l;exact p17 Qd 21 d erz u0 u2 s v5 u4 j ut y m t u7 n x l;exact p17 Qd 22 d ezr ez erz s u6 j un u0 y m t u7 n x l;exact p17 Qd 23 d u2 ezr b8 s erz j ut y m t v2 n x l;exact p17 Qd 24 d rb ez ezr j s u7 uv u0 y m t u6 n x l;exact p17 Qd 25 d rb ez ezr j s u7 un u0 y m t u6 n x l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩
    ·exact p16 Qx 10 rb v5 ezr s uv u2 erz v3 y m t ez n x l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t,b2⟩|⟨a8,t,b2⟩|⟨a8,t⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact p16 Qx 11 uk ez kwz s u6 v6 uv v3 y m b2 kz b3 x l;exact p16 Qx 12 ez kwz s u6 v6 uv v3 uk y m b2 kz b3 x l;exact vd3 Qp 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact p16 Qx 13 ez kwz s u6 v6 uv v3 uk y m b2 kz b3 x l;exact p16 Qx 14 ez kwz s u6 v6 uv v3 uk y m b2 kz b3 x l;exact vd3 Qp 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact vd3 Qp 2 a5 a8;exact vd3 Qp 2 a5 a8;exact p16 Qx 15 uk ez kwz s u6 v6 uv v3 y m t kz n x a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hc
  have u1:=h.pay.pos
  have u3:=h.q.he.2
  have u4:=h.q.he.1
  have u5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,d3⟩|⟨m,s,d3⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Qd 26 o t ie h.q.hK u0 u3 u1 y d s l uv jetCost x hg;exact p18 Qe 0 m t ie h.so o u0 h.b0 u4 av u1 y un d s l jetCost x hg;rcases hf with t|t;exact p17 Qd 27 h.so j ie o h.q.hv.2 u0 h.b0 t u1 uv y d s n jetCost x hg;exact p18 Qe 1 h.so m ie u4 o u0 h.b0 av t u1 y un d s n jetCost x hg;exact vd3 Qp 3 m j;exact vd3 Qp 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qp 5 m j;rcases hf with t|t;exact p17 Qd 28 h.so m h.q.hv.2 o u0 h.b0 ie t u1 uv y d s n jetCost x hg;exact p18 Qe 2 h.so m ie u4 o u0 h.b0 av t u1 y un d s n jetCost x hg;exact vd3 Qp 6 m j;exact vd3 Qp 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qp 8 j m;exact vd3 Qp 9 l m;exact p17 Qd 29 u1 ie her gr h.b0 u0 u4 o uv y l d3 n h.so jetCost x m;exact p18 Qe 3 hw u5 ie u3 her gr av cm o uv y d d3 l jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qp 10 j m;exact vd3 Qp 11 l m;exact vd3 Qp 12 j m;exact p18 Qe 4 hw u5 ie av u3 her gr y cm uv o d d3 l jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qp 13 j m;exact vd3 Qp 14 l m;exact vd3 Qp 15 j m;exact p18 Qe 5 hw u5 ie av u3 her gr uv cm o y d s l jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have s:=h.pay.pos
  have u0:=h.q.he.1
  have u5:=h.q.hr
  have v2:=h.q.hc
  have v3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u5;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨o,a1⟩:=mixCell
    obtain ⟨l,a3⟩:=jetCell
    rcases nu with j|j;exact p19 Q0d 0 hk u0 h.so n j v2 h.b0 ie av s x un l wax1 a1 a3 lmu m hg;exact p18 Qe 6 h.so hk v3 n j v2 h.b0 ie s uv x l wax1 a1 a3 lmu m hg
   ·obtain ⟨o,a1,b2,c1⟩:=mixCell
    obtain ⟨l,a3,b3,b6⟩:=jetCell
    rcases nu with j|j;exact p19 Q0d 1 hk u0 h.so n j v2 h.b0 ie av s x un wax3 l hg c1 b6 m wax1;exact p18 Qe 7 h.so hk v3 n j v2 h.b0 ie s uv x wax3 l hg c1 b6 m wax1
   ·obtain ⟨o,a1,b2,c1⟩:=mixCell
    obtain ⟨l,a3,b3,b6⟩:=jetCell
    rcases nu with j|j;exact p19 Q0d 2 hk u0 h.so n l v2 h.b0 ie av s x un hg j c1 b6 lmu m wax3;exact p18 Qe 8 h.so hk v3 n l v2 h.b0 ie s uv x hg j c1 b6 lmu m wax3
   ·obtain ⟨o,a1,b2⟩:=mixCell
    obtain ⟨l,a3,b3⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Q0d 3 hk re h.so n j g0x0 h.b0 ie av s x uk b3 cm b2 ur lmu m wax2
    ·have a6:=j
     have b1:=j
     rcases splitGap53 h.modT (by decide) (0) with d|d
     ·rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩
      ·exact p17 Qd 30 h.q.hK hk u0 a9 g0x0 u5 n s d b3 cm b2 wax0 ur m wax2
      ·have vr:=hv a9
       exact p17 Qd 31 h.so hk uv g0x0 h.b0 n ie s a9 d b3 cm b2 wax0 rv m wax2
     ·exact p17 QA 0 h.q.hK hk h.q.hs d n g0x0 ie s x ur b3 cm b2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with o|o
   ·rcases nu2 with l|l;rcases nu with j|j;exact p21 QU 0 hk u0 h.so n o av h.b0 ie cm s x un y2 hL y lmu3 j y3 l m g0x0;exact p21 QU 1 cm hk j u0 o h.so h.b0 un ie n x y s u5 lmu3 y2 av y3 l m g0x0;rcases nu with j|j;exact p21 QU 2 cm hk l re o h.so h.b0 un ie n x y2 s lmu3 u5 y av y3 j m g0x0;exact p21 QU 3 cm hk l re o h.so h.b0 ue ie n x y2 s rv y j av y3 lmu3 m g0x0
   ·rcases nu2 with l|l
    ·rcases nu with j|j;exact p21 QU 4 cm hk o u0 l h.so h.b0 un ie n x s lmu2 y y2 j av y3 lmu3 m g0x0;exact p21 QU 5 cm hk u0 l h.so h.b0 un ie n x y s u5 lmu2 y2 av y3 j m g0x0
    ·rcases nu with j|j
     ·exact p21 QU 6 cm hk re j h.so h.b0 un ie n x y2 s lmu u5 y av y3 l m g0x0
     ·rcases nearDiv53 nuq3 with a6|⟨a6,c2⟩
      ·exact p20 QW 0 h.so hk v3 n o ie h.b0 cm s uv x y2 a6 y lmu3 j y3 l m g0x0
      ·rcases h.bucket hg with b1|⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7⟩
       ·exact vd1 QG 1 b1 g0x0
       ·rcases h.vCases with d|⟨d,c4,c9,d2,d5,e2⟩
        ·rcases splitGap53 h.modT (by decide) (0) with a9|a9;exact p20 QW 1 uk a6 u0 d hk u5 n s a9 b7 y2 ur y j y3 l m g0x0;exact p20 QW 2 h.q.hK a6 u0 a9 d hk n s x ur b7 y2 u5 y j y3 l g0x0
        ·have vr:=hv d
         exact p20 QW 3 h.so a6 ut hk h.b0 n ie s d d5 b7 y2 rv y j y3 l m g0x0
       ·exact p20 QW 4 h.so a6 n b7 h.b0 ie s uv x hk y2 rv y j ur y3 l m b1
       ·exact p20 QW 5 h.so a6 n b7 h.b0 ie s uv x hk y2 rv y j ur y3 l m b1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have s:=h.q.hi
  have d:=h.q.hL
  have u4:=h.pay.pos
  have u5:=h.q.he.1
  have v1:=h.q.hv.1
  have v4:=h.q.he.2
  have v8:=high.w2
  have v9:=h.q.hv.2
  have y0:=h.q.ha
  have y1:=h.q.hp
  have y5:=h.q.hc
  have w4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u8 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QK 1 hw l h.b0 v9 v1 h.so y0 wax0 hg
   ·exact vd8 QK 2 v1 y0 v9 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    exact p18 Qe 9 hw v1 u8 av ie h.so y5 h.b0 y0 hg l u4 wax1 wax2 b2 b3 x wax0
   ·obtain ⟨a8,a1⟩:=mixCell
    obtain ⟨a5,a3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (230) with t|t;rcases splitGap53 y1 (by decide) (114) with m|m;exact vd9 QJ 0 m l v4 v1 y0 h.so h.b0 hg v9 wax0;exact vd9 QJ 1 m l h.so y0 t h.b0 wax0 hg v1 ie;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;rcases h.vCases with n|⟨n,c4,c9,d2,d5,e2⟩;rcases splitGap53 y1 (by decide) (115) with o|o;exact p17 QA 1 o u4 h.so t wax0 g0x0 h.b0 n m cm j d wax1 a1 a3 x s;rcases step53 k (141) with b9|b9;exact p17 QA 2 o cm u4 m b9 ie g0x0 h.b0 h.so j d wax1 a1 v1 a3 x wax0;exact p17 QA 3 u5 o wax0 u4 s g0x0 n m cm j d wax1 a1 b9 a3 x;rcases splitGap53 y1 (by decide) (115) with o|o;exact vd6 Q0e 0 o wax0 v4 d2 c4 hg l;exact p18 Qe 10 o w4 wax0 uv n s g0x0 cm l j d wax1 a1 c4 a3 x ie;rcases step53 k (141) with n|n;rcases step53 e (0) with o|o;exact vd9 QJ 2 h.so v1 ie n h.b0 hg c3 l o wax0;rcases splitGap53 y1 (by decide) (115) with b9|b9;exact vd9 QJ 3 hg v4 v9 v1 h.so h.b0 c3 l b9 wax0;exact p17 QA 4 cm h.so um n g0x0 h.b0 o b9 uv j d wax1 a1 u4 a3 x wax0;rcases h.fix with o|⟨o,c6,d9⟩;exact vd1 QG 0 b7 o;rcases step53 r (232) with b9|b9;exact vd5 Q0x 0 c3 b9 l n hg wax0;rcases splitGap53 y1 (by decide) (116) with c5|c5;exact p18 Qe 11 d9 b9 n l s cm g0x0 c5 c6 uv wax0 d wax1 a1 u8 a3 j;exact p18 Qe 12 d9 s l m ie g0x0 c5 cm uv u8 d wax1 a1 n a3 j wax0;rcases step53 r (230) with t|t;rcases splitGap53 y1 (by decide) (114) with m|m;exact vd9 QJ 4 l v4 y0 h.so h.b0 hg v9 m v1 wax0;exact vd9 QJ 5 m l h.so y0 h.b0 wax0 hg v1 t ie;rcases h.vCases with m|⟨m,b7,c3,c0,d4,e7⟩;rcases h.uCases with n|⟨n,c4,c9,d2,d5⟩;rcases splitGap53 y1 (by decide) (115) with o|o;exact p17 QA 5 j u4 n t wax0 g0x0 h.b0 m h.so cm o d wax1 a1 a3 s u8;rcases step53 k (141) with b9|b9;exact p17 QA 6 j u8 u4 n b9 ie g0x0 h.b0 h.so o d wax1 a1 v1 a3 cm wax0;exact p17 QA 7 j o wax0 n u8 s g0x0 m cm u5 d wax1 a1 b9 a3 u4;exact p18 Qe 13 s h.so um m wax0 y5 h.b0 j c9 hg l u4 d wax1 a1 u8 a3 u5;exact vd2 Q01 0 j un d4
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    obtain ⟨a5,a3,b3,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 y1 (by decide) (102) with t|t;rcases step53 r (204) with m|m;exact vd8 QK 3 h.b0 l v1 y0 m h.so hg v9 wax0;rcases h.vCases with n|⟨n,c4,c9,d2,d5,e2⟩;rcases h.uCases with o|⟨o,c6,d9,e4,e5⟩;exact p18 Qe 14 m u4 av o la y5 h.b0 n t hg l j wax1 wax3 c1 b6 x wax0;exact vd9 QJ 6 h.so d9 t h.b0 v1 v9 hg l v4 wax0;exact vd6 Q0e 1 v4 c4 t d2 hg l wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;exact p17 QA 8 t u4 g0x0 h.b0 h.so cm u5 s ie j wax1 wax3 c1 m b6 x wax0;rcases step53 r (206) with n|n;exact vd9 QJ 7 t h.so l n c3 ie hg v1 h.b0 wax0;rcases splitGap53 y1 (by decide) (103) with o|o;exact p17 QA 9 s b7 h.so n g0x0 h.b0 u4 cm uv j wax1 wax3 c1 o b6 x wax0;exact p17 QA 10 o b7 uv u5 g0x0 h.b0 cm h.so s j wax1 wax3 c1 u4 b6 x wax0;rcases splitGap53 y1 (by decide) (102) with t|t;rcases step53 r (204) with m|m;exact vd8 QK 4 h.b0 l y0 m hg v9 h.so v1 wax0;rcases h.vCases with n|⟨n,c4,c9,d2,d5,e2⟩;exact p18 Qe 15 m u4 av y0 la y5 h.b0 n t j l u8 wax1 wax3 c1 b6 hg wax0;exact vd2 Q01 1 d5 un j;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;exact p17 QA 11 t u4 g0x0 h.b0 u5 u8 m j ie s wax1 wax3 c1 h.so b6 cm wax0;exact p18 Qe 16 h.so l u5 c3 y5 s hg m uv j h.b0 wax1 wax3 c1 u8 b6 u4 wax0
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 y1 (by decide) (89) with t|t;rcases step53 k (165) with m|m;exact vd8 QK 5 l v1 v9 y0 h.so h.b0 hg m wax0;exact p18 Qe 17 la h.b0 av m l y5 v4 u4 hg t j un d wax2 b2 b3 x wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;rcases h.highCash64 high with ⟨n,c4⟩|n|⟨n,c4,c9,d2⟩|⟨n,c4,c9,d2⟩;exact vd2 Q01 2 n m j;exact p18 Qe 18 ie l t u4 n cm g0x0 j s u5 d wax2 b2 m b3 x wax0;exact p18 Qe 19 j l m h.so ie y5 h.b0 hg u4 s c4 d wax2 b2 uv b3 x wax0;exact p18 Qe 20 w4 v4 l h.so v9 y5 h.b0 c9 hg m j d wax2 b2 v1 b3 x wax0;rcases splitGap53 y1 (by decide) (90) with n|n;rcases step53 r (180) with o|o;exact vd9 QJ 8 h.b0 l v1 c3 ie h.so t hg o wax0;exact p18 Qe 21 n l o c3 uv y5 u4 h.so hg v1 j d wax2 b2 h.b0 b3 x wax0;exact p17 QA 12 s n h.so h.b0 g0x0 u5 uv b7 cm j d wax2 b2 u4 b3 x wax0;rcases splitGap53 y1 (by decide) (89) with t|t;rcases step53 k (165) with m|m;exact vd8 QK 6 l v1 v9 y0 h.b0 hg m h.so wax0;exact p18 Qe 22 la h.b0 av j m l y5 v4 u4 hg u8 un d wax2 b2 b3 t wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;rcases step53 k (166) with n|n;exact p17 QA 13 h.so u8 ie v1 t g0x0 h.b0 u4 j m n d wax2 b2 b3 cm wax0;rcases h.vCases with o|⟨o,c6,d9,e4,e5,g0⟩;exact p17 QA 14 u8 t u4 u5 s g0x0 m j o cm d wax2 b2 n b3 wax0;exact vd2 Q01 0 j un e5;exact p18 Qe 23 h.b0 l h.so j c3 s y5 u5 hg m u4 d wax2 b2 u8 b3 uv wax0
   ·obtain ⟨a8,a1,b2,_⟩:=mixCell
    obtain ⟨a5,a3,b3,_⟩:=jetCell
    rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qe 24 b5 av v8 lm g0x0 ie cm l u8 s wax1 wax2 b2 uv b3 w4 wax0;rcases splitGap53 y1 (by decide) (85) with t|t;rcases step53 r (170) with m|m;exact vd7 Q0l 1 v1 v9 b5 m lm hg l y0;rcases h.vCases with n|⟨n,c4,c9,d2,d5,e2⟩;rcases step53 p (798) with o|o;exact vd9 QJ 9 b4 l v9 v1 g0x0 b5 v4 o t wax0;rcases step53 k (213) with b9|b9;exact p18 Qe 25 l t b9 v9 m g0x0 cm o b8 j ut wax1 wax2 b2 b3 x wax0;exact p18 Qe 26 b4 t s av v4 hg y5 b9 l j un wax1 wax2 b2 b3 x wax0;exact vd7 Q0l 2 l n c4 v8 hg v9 t v4;rcases h.vCases with m|⟨m,b7,c3,c0,d4,e7⟩;rcases h.highCash64 high with ⟨n,c4⟩|n|⟨n,c4,c9,d2⟩|⟨n,c4,c9,d2⟩;exact vd1 QG 2 j n;exact p18 Qe 27 b4 l u5 s ie g0x0 cm t j ut wax1 wax2 b2 n b3 x wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with o|o;exact vd2 Q01 3 c4 ay o;rcases step53 p (829) with b9|b9;exact p18 Qe 28 d2 l m b9 ie t g0x0 b5 cm j ut wax1 wax2 b2 b3 x wax0;exact p18 Qe 29 b5 l m u5 g0x0 c4 b9 s j ut wax1 wax2 b2 cm b3 x wax0;exact p18 Qe 30 d2 m b5 s l g0x0 cm c9 j ut wax1 wax2 b2 t b3 x wax0;exact p18 Qe 31 b4 ie m l g0x0 s cm t uv j wax1 wax2 b2 b7 b3 x wax0;rcases h.vCases with t|⟨t,c2,d0,c7,d8,e0⟩;rcases step53 k (213) with m|m;exact vd8 QK 7 lm t g0x0 v4 b5 m l wax0;exact p18 Ql 0 b4 l b8 hg y5 m b5 t j ut wax1 wax2 b2 s b3 x wax0;exact vd6 Q0e 2 s b8 v8 v4 t c2;exact p18 Ql 1 b4 s u5 l lm g0x0 b5 cm j ut wax1 wax2 b2 ie b3 x wax0;exact p18 Ql 2 b4 u5 cm b5 l g0x0 s lm j ut wax1 wax2 b2 ie b3 x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Ql 3 b5 av v8 ie g0x0 lm cm l u8 s d y7 a1 uv a3 w4 wax0;exact p18 Ql 4 b4 l s b5 u5 g0x0 cm ie j ut d y7 a1 v8 a3 x wax0;rcases h.vCases with t|⟨t,c2,d0,c7,d8,e0⟩;exact p18 Ql 5 b4 cm y0 lm g0x0 s b5 t j ut d y7 a1 l a3 x wax0;exact vd6 Q0e 2 s b8 v8 v4 t c2;exact p18 Ql 6 b4 s u5 l lm g0x0 b5 cm j ut d y7 a1 ie a3 x wax0;exact p18 Ql 7 b4 s cm b5 u5 g0x0 l lm j ut d y7 a1 ie a3 x wax0
    ·obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Ql 8 b5 av v8 ie g0x0 cm l lm u8 s d wax1 a1 uv a3 w4 ge8;exact p18 Ql 9 b4 l ie b5 u5 g0x0 cm s v8 j ut d wax1 a1 a3 x ge8;exact p18 Ql 10 b4 ie cm high.w5 s g0x0 v8 v4 j ut d wax1 a1 l a3 x ge8;exact p18 Ql 11 b4 lm u5 l b5 g0x0 s cm j ut d wax1 a1 ie a3 x ge8;exact p18 Ql 12 b4 s cm b5 u5 g0x0 l lm j ut d wax1 a1 ie a3 x ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a8|⟨a8,a1⟩|a8;exact p18 Ql 13 av l u5 g0x1 s a8 h.b0 ie h.so u4 u8 un d y y2 y3 x g0x0;exact p18 Ql 14 h.so s av g0x1 l u5 h.b0 u4 g0x0 ie u8 un a1 y y2 y3 x a8;rcases h.mains60 high with ⟨a5,a3⟩|⟨a5,a3,b3,b6⟩|⟨a5,a3,b3,b6⟩|⟨a5,a3,b3,b6,c8⟩|⟨a5,a3,b3,b6,c8⟩;exact p18 Ql 15 a3 g0x1 v8 lm av ie g0x0 l u8 s d y y2 uv y3 w4 a8;exact p18 Ql 16 b6 s g0x1 u5 l a3 g0x0 ie a5 ut d y y2 v8 y3 x a8;exact p18 Ql 17 b6 g0x1 g0x0 high.w5 v8 s ie v4 a5 ut d y y2 l y3 x a8;exact p18 Ql 18 b6 s g0x0 l lm a3 u5 g0x1 a5 ut d y y2 ie y3 x a8;exact p18 Ql 19 b6 g0x1 s a3 l u5 g0x0 lm a5 ut d y y2 ie y3 x a8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a8|⟨a8,a1,b2⟩|a8;exact p18 Ql 20 av g0x1 u5 a8 s l h.b0 ie h.so u4 u8 un d y y2 y3 x g0x0;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p18 Ql 21 u4 g0x1 s av u5 l v8 h.b0 ie g0x0 a5 h.so a1 y y2 y3 x a8;exact p18 Ql 22 a5 g0x1 s av u5 l v8 h.b0 u8 h.so un u4 a1 y y2 y3 ie g0x0;exact p18 Ql 23 a8 g0x0 s lm ie l w4 cm v8 av u8 d y y2 uv y3 x
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Ql 24 av l u5 v8 g0x1 y0 h.b0 s h.so u4 u8 ie d y y2 y3 x g0x0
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
theorem G64Psi73psizx324a0n0sb:JRulesB72 .z .psi 64 ⟨168829006333145316836176497073967275712,168829006333145316836176497073967275712,-273113903730158905172742393987681939648,21811238743078897614597474904763500584,134226102908342443949883954176658373656,-156037341651421341564481429081421874240,-17149540829604880341622989270398308248,0,7121024556852532112688211192909635252,273113903730158905172742393987681939648,5001330080806532925320100072749953856,-58538281039368781804130482453130032704,-81427180912771637135288314982573012529,0,6852683638888615564890196570753461219,0,604719903213081115031895909824476253⟩ 5811433325087035618443345394938659823 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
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
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u9 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,d3,d1⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m,b2,c1⟩|⟨a8,m,b2,c1,d7⟩;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p15 QQ 0 j u6 erz u7 n ezr y1 a5 l d1 c1 t;exact p15 QQ 1 j re erz ezr n u6 y1 u9 un l d1 c1 a5;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p15 QQ 2 j u6 erz u7 n ezr y1 a5 l d1 d7 t;exact p15 QQ 3 j re erz ezr n u6 y1 u9 un a5 l d1 d7
  ·have mixZ:=pickZero73_1 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m⟩|⟨a8,m,b2⟩
   ·rcases h.noGPay with a5|⟨a5,a3⟩|a5
    ·exact p16 Q3 0 u7 ez az v1 n a5 u1 y1 um u9 x l m t j
    ·exact p16 Q3 1 a3 v1 ez az d n erz u1 u9 ezr x l m w1 j
    ·rcases h.fix with s|⟨s,b5,b8⟩
     ·rcases h.zeros60 with ⟨a6,c2⟩|⟨a6,c2⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩|⟨a6,c2,d0,c7⟩
      ·exact vd1 QL 0 a6 s
      ·exact p16 Q3 2 a5 u3 ez ezr s n c2 un o x l m u6 t j
      ·rcases h.zero67plus with b1|b1|b1|b1|⟨b1,b7⟩|b1|b1|b1;exact vd1 QL 0 b1 s;exact vd3 QB 0 b1 c2;exact p16 Q3 3 c7 ezr o erz n v1 d0 s un x l m b1 t j;exact p16 Q3 4 b1 erz u1 n v1 d o s ut x l m u3 t j;exact p16 Q3 5 b1 un u1 n ezr u3 b7 s erz x l m o t j;exact p16 Q3 6 b1 u7 ezr d0 n erz o s ut x l m u1 t j;exact p16 Q3 7 b1 u1 s n o erz u7 ezr un x l m u3 t j;exact p16 Q3 8 b1 s u3 erz u7 n o un u1 x l m ezr t j
      ·rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩
       ·rcases h.alignedZero73 a6 c2 with ⟨a4,alignedPay⟩|⟨⟨a4,c4⟩,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩;rcases alignedPay with y|y;exact p16 Q3 9 c7 d o erz n ezr a4 s u7 x l m y t j;exact p16 Q3 10 y u7 d u1 n erz u3 s ut x l m o t j;rcases alignedPay with y|⟨y,c6⟩;exact p16 Q3 11 c7 c4 o d n ezr erz s un x l m y t j;exact p16 Q3 12 u3 c6 d o n ezr erz s ut x l m u1 t j;exact p16 Q3 13 c7 a4 o n ezr d erz s ut x l m u1 t j;rcases alignedPay with y|y;exact p16 Q3 14 a4 d o erz n ezr c7 s un x l m y t j;exact p16 Q3 15 y erz u1 n ezr u3 o s ut x l m d t j;rcases alignedPay with y|y;exact p16 Q3 16 a4 d c7 o n ezr erz s un x l m y t j;exact p16 Q3 17 y o u3 erz n ezr u1 s ut x l m d t j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
        exact p16 Q3 18 c7 vr ez a5 n u6 o uv s x l m b7 t j
      ·exact p16 Q3 19 c7 u1 u7 d0 n erz ez s ut x l m d t j
      ·rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩
       ·rcases h.neg hz with a4|⟨a4,c4⟩;rcases h.alignedZero73 a6 c2 with ⟨y,alignedPay⟩|⟨⟨y,c6⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with b9|b9;exact p16 Q3 20 c7 ezr ut o n y d s erz x l m b9 t j;exact p16 Q3 21 u3 b9 u7 ez n o d s ut x l m erz t j;rcases alignedPay with b9|⟨b9,e1⟩;exact p16 Q3 22 c6 d y o n ezr erz s un x l m b9 t j;exact p16 Q3 23 e1 u3 d o n ezr erz s u7 x l m u1 t j;exact p16 Q3 24 c7 y o ezr n erz d s ut x l m u1 t j;rcases alignedPay with b9|b9;exact p16 Q3 25 y d o erz n ezr c7 s un x l m b9 t j;exact p16 Q3 26 b9 ezr o u1 n erz u3 s ut x l m d t j;rcases alignedPay with b9|b9;exact p16 Q3 27 y d o erz n ezr c7 s un x l m b9 t j;exact p16 Q3 28 b9 ezr o u1 n erz u3 s ut x l m d t j;rcases h.zero67 with y|y|y|⟨y,c6⟩|y|y|y;exact vd1 QL 1 s y;exact vd3 QB 0 y c2;exact p16 Q3 29 u3 s u6 re ut n b1 y d a4 x l m t j;exact p16 Q3 30 d c6 re u3 n a4 u6 b1 s ut x l m t j;exact p16 Q3 31 d y re a4 n av u6 b1 s un x l m t j;exact p16 Qf 0 y re u6 a4 n u3 d b1 s ut x l m t j;exact p16 Qf 1 y re u6 a4 n u3 d b1 s ut x l m t j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
        exact p16 Qf 2 c7 a5 ez o n u6 vr uv s x l m b7 t j
      ·rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩
       ·rcases h.alignedZero73 a6 c2 with ⟨a4,alignedPay⟩|⟨⟨a4,c4⟩,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩|⟨a4,alignedPay⟩;rcases alignedPay with y|y;exact p16 Qf 3 c7 erz ut d n a4 ezr s o x l m y t j;exact p16 Q3 21 u3 y u7 ez n o d s ut x l m erz t j;rcases alignedPay with y|⟨y,c6⟩;exact p16 Qf 4 c7 c4 d o n ezr erz s un x l m y t j;exact p16 Q3 23 c6 u3 d o n ezr erz s u7 x l m u1 t j;exact p16 Qf 5 c7 a4 o v1 n erz u1 s ut x l m d t j;rcases alignedPay with y|y;exact p16 Qf 6 a4 erz o d n ezr c7 s un x l m y t j;exact p16 Qf 7 y u1 o b1 n erz u3 s ut x l m d t j;rcases alignedPay with y|y;exact p16 Qf 8 a4 erz o d n ezr c7 s un x l m y t j;exact p16 Qf 9 y u1 d ezr n erz u3 s ut x l m o t j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv b1
        exact p16 Qf 10 c7 a5 ez o n u6 vr uv s x l m b7 t j
     ·exact p16 Qf 11 b8 v1 ez az d n u1 u9 erz x l m ezr a5 j
   ·exact p16 Qf 12 v1 ez az w1 n u7 u1 ezr u9 rb x l b2 t j
  ·have mixZ:=pickZero73_2 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m⟩
   ·rcases h.noGPay with a5|⟨a5,a3⟩|a5;exact vd8 Q02 0 v1 o az a5 h.b0 u7 u1 h.so j;exact p16 Qf 13 a3 v1 ez az d n erz u1 u9 ezr x l m w1 j;rcases h.zeros60 with ⟨s,b5⟩|⟨s,b5⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩|⟨s,b5,b8,b4⟩;exact p16 Qf 14 b5 v1 ez az d n u1 u9 erz x l m ezr a5 j;exact p16 Qf 15 a5 u3 ez ezr s n b5 un o x l m u6 t j;exact p16 Qf 16 b4 erz u7 u1 n v1 u3 s ut x l m d t j;exact p16 Qf 17 b4 ezr ez a5 n u6 s un o x l m u3 t j;exact p16 Qf 18 b4 u1 u7 b8 n erz ez s ut x l m d t j;exact p16 Qf 19 b4 a5 ez u6 n ezr s un o x l m u3 t j;exact p16 Qf 20 b4 a5 ez u6 n ezr s un o x l m u3 t j
  ·have mixZ:=pickZero73_3 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m⟩
   ·exact p15 QQ 4 rb v1 ez ezr n uv u1 um u9 x l m t j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,m,b2⟩|⟨a8,m,b2⟩|⟨a8,m⟩;exact p15 QQ 5 ez kwz n u6 uk y1 uv u9 x l b2 kz t j;exact p15 QQ 6 ez kwz n u6 uk y1 uv u9 x l b2 kz t j;exact p15 QQ 7 ez kwz n u6 uk y1 uv u9 x l m kz t a8
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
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
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have y : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,d3⟩|⟨m,s,d3⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Qg 0 o t ie u4 u5 u2 av uk u0 y d s l uv x hg;exact p17 Qg 1 m t ie h.so o u2 h.b0 u3 av u0 y un d s l x hg;rcases hf with t|t;exact p16 Qf 21 j ie o u2 h.b0 u3 t u0 uv y d s n h.so x hg;exact p17 Qg 2 h.so m ie u3 o u2 h.b0 av t u0 y un d s n x hg;exact vd3 QB 1 m j;exact vd3 QB 2 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 3 m j;rcases hf with t|t;exact p16 Qf 22 m o u3 u2 h.b0 ie t u0 uv y d s n h.so x hg;exact p17 Qg 3 h.so m ie u3 o u2 h.b0 av t u0 y un d s n x hg;exact vd3 QB 4 m j;exact vd3 QB 5 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 6 j m;exact vd3 QB 7 l m;exact p16 Qf 23 u0 h.so ie her gr h.b0 uv cm o y l d3 n um x m;exact p17 Qg 4 hw u5 ie her gr av cm o uv y d d3 l u4 x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 8 j m;exact vd3 QB 9 l m;exact vd3 QB 10 j m;exact p17 Qg 5 hw u5 ie av her gr y cm uv o d d3 l u4 x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 QB 11 j m;exact vd3 QB 12 l m;exact vd3 QB 13 j m;exact p17 Qg 6 hw u5 ie av her gr uv cm o y d s l u4 x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  have s:=h.q.hi
  have u0:=h.q.he.1
  have u6:=h.q.hc
  have u9:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u9;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0∨(2*64≤L∧L<4*64)∨6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨a8,a1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 QE 0 hk u0 h.so s j u6 h.b0 ie av n x un a8 wax1 a1 lmu m hg
    ·rcases nearDiv53 nuq with l|⟨l,b5⟩
     ·have o:=j
      exact p17 Qg 7 hk s j u6 h.b0 u0 ie n uv x a8 wax1 a1 lmu h.so m hg
     ·have o:=j
      exact p17 Qg 8 l s hk u6 h.b0 u0 n uv x ie wax1 a1 a8 h.so o m hg
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 QE 1 hk u0 h.so s u6 h.b0 ie av n x un wax3 a8 hg c1 l m wax1
    ·rcases nearDiv53 nuq with l|⟨l,b5⟩
     ·have o:=j
      exact p17 Qg 9 hk s u6 h.b0 u0 ie n uv x wax3 a8 hg c1 h.so o m wax1
     ·have o:=j
      exact p17 Qg 10 s hk u6 h.b0 u0 ie n uv x wax3 a8 hg c1 l h.so o m
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    rcases nu with j|j
    ·have l:=j
     exact p18 QE 2 hk u0 h.so s a8 u6 h.b0 ie av n x un hg j c1 lmu m wax3
    ·rcases nearDiv53 nuq with l|⟨l,b5⟩
     ·have o:=j
      have b1:=j
      rcases h.fix with d|⟨d,c4,c9⟩;exact p17 Qg 11 hk s wax0 u6 h.b0 ut ie n uv d hg j c1 lmu h.so m wax3;rcases step53 k (10) with a9|a9;exact p17 Qg 12 hk h.so a9 g0x0 lmu h.b0 uv ie n h.q.hv.1 l cm j c1 x m wax3;rcases h.cash67 with b9|⟨b9,e1⟩;exact vd1 QL 0 d b9;rcases h.uCases with c5|⟨c5,e8,g4,g8,g9⟩;exact p17 Qg 13 x hk c4 ie wax0 u6 s n c5 hg j c1 lmu a9 m wax3;exact p18 QE 3 x hk u0 g4 e1 wax0 g0x0 uv s lmu cm j c1 a9 c5 m wax3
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
     ·rcases splitGap53 h.modT (by decide) (0) with d|d
      ·rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩
       ·exact p16 Qf 24 h.q.hK hk u0 a9 g0x0 s n d cm b2 b1 ur m wax2
       ·have vr:=hv a9
        exact p16 Qf 25 h.so hk uv g0x0 h.b0 s ie n a9 d cm b2 b1 rv m wax2
      ·exact p16 Qf 26 h.q.hK hk u0 d s g0x0 ie n x un cm b2 b1 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with a8|a8
   ·rcases nu2 with j|j;rcases nu with l|l;exact p20 Q03 0 hk u0 h.so s a8 av h.b0 ie cm n x un y2 y hL lmu3 l j m g0x0;exact p20 Q03 1 cm hk l h.q.ha a8 h.so h.b0 u0 ie u9 x y s n lmu3 y2 av j m g0x0;rcases nu with l|l;exact p20 Q03 2 cm hk j uk a8 h.so h.b0 re ie u9 x y2 s lmu3 n y av l m g0x0;exact p20 Q03 3 cm hk ur j u0 a8 h.so h.b0 ie rv x y2 s n y l av lmu3 m g0x0
   ·rcases nu2 with j|j
    ·rcases nu with l|l;exact p20 Q03 4 cm hk s a8 h.q.ha j h.so h.b0 u0 ie x n lmu2 y y2 l av lmu3 m g0x0;exact p19 Q0m 0 cm hk h.q.ha j h.so h.b0 u0 ie u9 x y s n lmu2 y2 av l m g0x0
    ·rcases nu with l|l
     ·exact p19 Q0m 1 cm hk uk l h.so h.b0 re ie u9 x y2 s lmu n y av j m g0x0
     ·rcases nearDiv53 nuq3 with o|⟨o,c2⟩
      ·exact p19 Q0m 2 hk s a8 ie h.b0 u0 cm n uv x y2 o y lmu3 l h.so j m g0x0
      ·rcases h.bucket hg with b1|⟨b1,b7⟩|⟨b1,b7⟩|⟨b1,b7⟩
       ·exact vd1 QL 4 b1 g0x0
       ·rcases h.vCases with d|⟨d,c4,c9,d2,d5,e2⟩
        ·rcases splitGap53 h.modT (by decide) (0) with a9|a9;exact p18 QE 5 uk o u0 d hk s n a9 b7 y2 ur y l um j m g0x0;exact p18 QE 6 h.q.hK o u0 a9 d hk s n x un b7 y2 u9 y l j g0x0
        ·have vr:=hv d
         exact p18 QE 7 h.so o ut hk h.b0 s ie n d d5 b7 y2 rv y l j m g0x0
       ·rcases h.vCases with d|⟨d,c4,c9,d2,d5,e2⟩
        ·rcases splitGap53 h.modT (by decide) (0) with a9|a9;rcases nearDiv53 nuq2 with b9|⟨b9,e1⟩;exact p18 QE 8 h.so o u0 d b7 h.b0 ie n a9 hk y2 b9 y l um j m b1;exact p18 QE 9 h.q.hK o u0 d e1 h.q.hs s n a9 hk ur b7 y l y2 m b1;exact p18 QE 10 h.q.hK o u0 a9 d b7 s n x un hk y2 u9 y l j b1
        ·have vr:=hv d
         exact p18 QE 11 h.so o ut b7 h.b0 s ie n d d5 hk y2 rv y l j m b1
       ·exact p18 QE 12 h.so o s b7 h.b0 ie n ur x hk y2 rv y l uv j m cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u6 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have jlz : L<0∨(2*64≤L∧L<4*64)∨6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Q02 1 hw l h.b0 v6 d h.so v0 wax0 hg
   ·exact vd8 Q02 2 d v0 v6 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a8,x,b2⟩:=mixCell
    exact p17 Qg 15 hw d u6 av ie h.so v1 h.b0 v0 hg l u3 wax1 wax2 b2 m wax0
   ·obtain ⟨a8,x⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (59) with o|o;rcases h.uCases with a6|⟨a6,c2,d0,c7,d8⟩;rcases step53 r (57) with b1|b1;exact p17 Qg 16 ie l d v0 h.so v1 h.b0 b1 hg u3 av j s wax1 x m wax0;rcases h.vCases with a4|⟨a4,c4,c9,d2,d5,e2⟩;rcases step53 k (35) with a9|a9;exact p16 Qf 27 u3 d h.so a6 a9 b1 g0x0 h.b0 ie cm j s wax1 x m wax0;exact p16 Qf 28 cm u4 a9 u3 b1 g0x0 a4 a6 wax0 j s wax1 x m ie;exact p17 Qg 17 av hg a6 u4 u3 v1 h.b0 h.so c4 wax0 l j s wax1 x m ie;exact p17 Qg 18 ie l h.so d0 v1 o u3 hg d um j s wax1 x h.b0 m wax0;exact p16 Qf 29 u3 u0 cm o h.so g0x0 h.b0 wax0 j uv s wax1 x u4 m d;rcases step53 r (57) with o|o;exact p17 Qg 19 j l u6 v0 h.so v1 h.b0 un hg u3 d ie s wax1 x o wax0;rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩;rcases step53 k (35) with b1|b1;exact p16 Qf 30 j u6 h.so un b1 o g0x0 h.b0 ie cm u3 s wax1 x d wax0;exact p16 Qf 31 cm o u4 b1 u3 j g0x0 un a6 wax0 u6 s wax1 x ie;exact vd2 Q0q 0 j un d8
   ·obtain ⟨a8,x,b2,c1⟩:=mixCell
    exact p17 Qg 20 ie l h.b0 h.so u0 u4 v1 av u3 hg u6 un wax1 wax3 c1 m wax0
   ·obtain ⟨a8,x,b2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (46) with o|o;rcases h.uCases with a6|⟨a6,c2,d0,c7,d8⟩;rcases splitGap53 h.q.hp (by decide) (22) with b1|b1;rcases step53 r (44) with a4|a4;exact vd8 Q02 3 v6 d h.so a4 v0 l h.b0 hg wax0;rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩;exact p17 Qg 21 a4 l u3 a6 la v1 h.b0 a9 b1 hg av j s wax2 b2 m wax0;exact vd6 Q0r 0 y1 l c6 e4 hg b1 wax0;exact p16 Q0f 0 b1 ie cm u0 g0x0 h.b0 a6 u4 u3 j s wax2 b2 h.so m wax0;exact p17 Qg 22 h.b0 h.so u3 o d0 l v1 ie hg d um j s wax2 b2 m wax0;rcases splitGap53 h.q.hp (by decide) (23) with a6|a6;exact p16 Q0f 1 d a6 cm uv u4 o g0x0 h.b0 h.so u3 j s wax2 b2 m wax0;exact p16 Q0f 2 d u0 cm uv u4 g0x0 h.b0 a6 u3 j s wax2 b2 h.so m wax0;rcases splitGap53 h.q.hp (by decide) (22) with o|o;rcases step53 r (44) with a6|a6;exact vd8 Q02 4 v6 d h.so v0 l hg h.b0 a6 wax0;rcases h.vCases with b1|⟨b1,b7,c3,c0,d4,e7⟩;exact p17 Qg 23 a6 l u3 v0 la v1 h.b0 b1 o j un u6 s wax2 b2 hg wax0;exact vd2 Q0q 1 j d4 un;exact p16 Q0f 3 o j g0x0 u6 h.b0 u3 un u4 u0 ie s wax2 b2 h.so cm wax0
   ·obtain ⟨a8,x,b2,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qg 24 n u9 d v9 u0 lm g0x0 ie cm u6 av wax1 wax2 b2 l wax0;rcases jlz with o|⟨o,b5⟩|o;exact vd1 QL 5 o wax1;exact p17 Qg 25 t d n u0 l g0x0 cm o j ut ie wax2 b2 u9 m wax0;exact p17 Qg 26 o d n u0 l g0x0 cm ie j ut t wax2 b2 u9 m wax0;rcases h.vCases with o|⟨o,b5,b8,b4,d6,g2⟩;rcases jlz with a6|⟨a6,c2⟩|a6;exact vd1 QL 6 wax1 a6;exact p17 Qg 27 t cm v0 lm g0x0 u4 a6 o j ut n wax2 b2 l m wax0;exact p17 Qg 28 a6 cm v0 lm g0x0 u4 n o j ut t wax2 b2 l m wax0;exact vd6 Q0r 1 u4 o b3 y1 u9 b5;exact p17 Qg 29 t lm d l n g0x0 cm ie u0 j ut wax1 wax2 b2 m wax0;exact p17 Qg 30 t cm u0 n ie l g0x0 d lm j ut wax1 wax2 b2 m wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,x⟩:=mixCell
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qg 31 n av u0 u4 ie g0x0 lm cm l u6 un s y7 x v9 wax0;exact p17 Qq 0 t l d n u0 g0x0 cm ie j ut s y7 x u9 m wax0;exact p17 Qq 1 t u4 cm high.w5 u9 g0x0 ie y1 j ut s y7 x l m wax0;exact p17 Qq 2 t d cm l n g0x0 u0 lm j ut s y7 x ie m wax0;exact p17 Qq 3 t u0 cm n l g0x0 d lm j ut s y7 x ie m wax0
    ·obtain ⟨a8,x⟩:=mixCell
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qq 4 n av u0 u4 ie g0x0 cm l lm u6 un s wax1 x v9 ge8;exact p17 Qq 5 t l ie n u0 g0x0 cm d u9 j ut s wax1 x m ge8;exact p17 Qq 6 t ie cm high.w5 u4 g0x0 u9 y1 j ut s wax1 x l m ge8;exact p17 Qq 7 t lm u0 l n g0x0 d cm j ut s wax1 x ie m ge8;exact p17 Qq 8 t d cm n u0 g0x0 l lm j ut s wax1 x ie m ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with a8|⟨a8,x⟩|a8;exact p17 Qq 9 av l u0 g0x1 u4 a8 h.b0 ie h.so u3 u6 un s y y2 m g0x0;exact p17 Qq 10 h.so u4 av g0x1 l u0 h.b0 u3 g0x0 ie u6 un x y y2 m a8;rcases h.mains60 high with ⟨j,n⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t⟩|⟨j,n,b3,t,c8⟩|⟨j,n,b3,t,c8⟩;exact p17 Qq 11 n g0x1 v9 d lm u9 ie u6 u0 g0x0 av s y y2 l a8;exact p17 Qq 12 t d g0x1 u0 l n g0x0 ie j ut s y y2 u9 m a8;exact p17 Qq 13 t g0x1 g0x0 high.w5 v6 ie u9 u4 j ut s y y2 l m a8;exact p17 Qq 14 t lm d l ie n g0x1 g0x0 u0 j ut s y y2 m a8;exact p17 Qq 15 t g0x1 g0x0 u0 l d ie n lm j ut s y y2 m a8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with a8|⟨a8,x,b2⟩|a8;exact p17 Qq 16 av g0x1 u0 a8 u4 l h.b0 ie h.so u3 u6 un s y y2 m g0x0;rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 k (128) with o|o;exact p17 Qq 17 u3 g0x1 o h.so lm ie u4 h.b0 g0x0 u0 av j x y y2 m a8;exact p17 Qq 18 u3 g0x1 u4 av l o h.b0 ie g0x0 j h.so x y y2 uv m a8;exact p17 Qq 19 j g0x1 u4 av u0 l u9 h.b0 u6 h.so un u3 x y y2 ie g0x0;exact p17 Qq 20 a8 g0x0 d lm ie l v9 u0 cm u9 av u6 s y y2 m
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p17 Qq 21 av l u0 u9 g0x1 ie h.b0 u4 h.so u3 u6 un s y y2 m cm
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
theorem G512Psi73psiex379a0n0R:JRulesB72 .e .psi 512 ⟨1487894991232592028821105664,1487894991232592028821105664,-2963148579387878135695114240,319708657147821947627412224,1161865632546117120220144896,-1481574289693939067847557120,-239194569791066174650266880,0,1299343676864756304873443850,2963148579387878135695114240,36152388405394925108854784,-451904855067436563860684800,-649671838432378152436721925,0,64685067276849623871344683,0,5744916944980869446121683⟩ 42563891612823935324201671 20960991785802054997759505:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have y:=h.q.hL
  have u0:=h.q.he.1
  have u2:=h.q.hv.2
  have u5:=h.q.hi
  have u6:=h.q.hr
  have u8:=h.limit
  have v3:=h.q.hv.1
  have v6:=hz.hw
  have v7:=h.pay.pos
  have w1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v2 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,d3,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t,b2,c1⟩|⟨a8,t,b2,c1,d7⟩
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3,b6⟩|⟨a5,n,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qy 0 l erz ezr s u5 v7 j un m d1 c1 b6 x;exact p16 Qy 1 l erz ezr s u5 v7 v2 un m d1 c1 b6 j;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qy 2 l erz ezr s u5 v7 j un m d1 c1 c8 x;exact p16 Qy 3 l erz ezr s u5 v7 v2 un j m d1 c1 c8
   ·have jetCostZ:=pickZero73_0 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3,b6⟩|⟨a5,n,b3,b6,c8⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qy 4 l erz ezr s u5 v7 j un m d1 d7 b6 x;exact p16 Qy 5 l erz ezr s u5 v7 v2 un j m d1 d7 b6;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p16 Qy 6 l erz ezr s u5 v7 j un m d1 d7 c8 x;exact p16 Qy 7 l erz ezr s u5 v7 v2 un j m d1 d7 c8
  ·have mixZ:=pickZero73_1 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t⟩|⟨a8,t,b2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,b3⟩
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩
     ·exact p17 Q7 0 b5 v6 v3 az u6 s erz u2 v2 ezr y m t n w1 l
     ·exact p17 Q7 1 rb u8 ez ezr u2 s b5 j ut y m t u5 n x l
     ·rcases h.zero67plus with a6|a6|a6|a6|⟨a6,c2⟩|a6|a6|a6;exact vd1 QH 0 a6 j;exact vd3 Qo 0 b5 a6;exact p17 Q7 2 d ezr u0 erz s v6 b8 j un y m t a6 n x l;exact p17 Q7 3 a6 erz u2 s v6 u6 u0 j ut y m t u8 n x l;exact p17 Q7 4 a6 erz u2 s j u8 c2 ezr un y m t u0 n x l;exact p17 Q7 5 a6 ut v3 ezr b8 s erz u0 j y m t u2 n x l;exact p17 Q7 6 a6 u2 erz un s u0 v3 ezr j y m t u8 n x l;exact p17 Q7 7 a6 u2 u8 erz v3 s u0 un j y m t ezr n x l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.zero66 with b1|b1|b1|b1;exact vd1 QH 0 b1 j;exact vd3 Qo 0 b5 b1;rcases h.zero67plus with o|o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QH 0 o j;exact vd3 Qo 0 b5 o;rcases h.zero67 with a9|a9|a9|⟨a9,c6⟩|a9|a9|a9;exact vd1 QH 0 a9 j;exact vd3 Qo 0 b5 a9;exact p17 Q7 8 d u6 u0 erz s ezr a9 j v3 y m t o n x l;exact p17 Q7 9 d c6 u0 u6 s ezr erz j un y m t o n x l;exact p17 Q7 10 d a9 u0 u6 s ezr erz j un y m t o n x l;exact p17 Q7 11 a9 u6 u0 erz s ezr d j un y m t o n x l;exact p17 Q7 12 a9 u6 d u0 s ezr erz j un y m t o n x l;exact p17 Q7 13 o erz u0 u6 s ut u8 j v3 y m t u2 n x l;exact p17 Q7 14 u8 c4 erz s ezr u2 u0 j ut y m t u6 n x l;exact p17 Q7 15 o erz d s ezr u6 u0 j un y m t u2 n x l;exact p17 Q7 16 o erz u0 u2 s ezr u8 j ut y m t u6 n x l;exact p17 Q7 17 o erz u8 u0 s ezr u2 j ut y m t u6 n x l;exact p17 Q7 18 d b1 erz re s a6 h.q.he.2 j ut y m t u5 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       exact p17 Q7 19 d vr ez erz s u5 u2 j ut y m t c2 n x l
     ·exact p17 Q7 20 d u2 ezr b8 s erz j ut y m t v3 n x l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd8 QX 0 h.so v6 u0 b1 u2 h.b0 az v3 l;exact vd1 QH 0 b1 j;rcases h.alignedZero73 j b5 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with a9|a9;exact p17 Q7 21 d j u0 ezr s v6 o erz u6 y m t a9 n x l;exact p17 Q7 22 u8 a9 ez v3 s u0 u6 j ut y m t erz n x l;rcases alignedPay with a9|⟨a9,c6⟩;exact p17 Q7 23 c4 erz o u0 s u6 ezr j un y m t a9 n x l;exact p17 Q7 24 c6 erz u6 u0 s u8 ezr j v3 y m t u2 n x l;exact p17 Q7 25 d o u0 u2 s erz u6 a6 j ut y m t n x l;rcases alignedPay with a9|a9;exact p17 Q7 26 o u6 u0 erz s ezr d j un y m t a9 n x l;exact p17 Q7 27 a9 u6 u0 u2 s erz u8 a6 j ut y m t n x l;rcases alignedPay with a9|a9;exact p17 Q7 28 o u6 d u0 s ezr erz j un y m t a9 n x l;exact p17 Q7 29 a9 u6 u8 u0 s erz u2 a6 j ut y m t n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd7 Q0s 0 vw vr u2 b8 a6 u0 b1 l;exact vd1 QH 0 b1 j;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QH 0 o j;exact vd3 Qo 1 o b5;exact p17 Q7 30 d u5 a6 ezr s vr o un j y m t c2 n x l;exact p17 Q7 31 d c4 u0 ez s vr u5 uv j y m t c2 n x l;exact p17 Qh 0 d o ez vr s u5 u2 uv j y m t c2 n x l;exact p17 Qh 1 o vr ez u2 s u5 d uv j y m t c2 n x l;exact p17 Qh 2 o d ez s u5 u2 c2 uv j y m t vr n x l
     ·rcases h.vCases with a6|⟨a6,c2,d0,c7,d8,e0⟩
      ·rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd8 QX 0 h.so v6 u0 b1 u2 h.b0 az v3 l;exact vd1 QH 0 b1 j;rcases h.alignedZero73 j b5 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with a9|a9;exact p17 Qh 3 d j u0 ezr s o erz u6 v6 y m t a9 n x l;exact p17 Q7 22 u8 a9 ez v3 s u0 u6 j ut y m t erz n x l;rcases alignedPay with a9|⟨a9,c6⟩;exact p17 Qh 4 d c4 u0 u6 s ezr erz j un y m t a9 n x l;exact p17 Qh 5 c6 u0 u6 u8 s ezr erz j v3 y m t u2 n x l;exact p17 Qh 6 d o a6 u6 s erz u2 j ut y m t u0 n x l;rcases alignedPay with a9|a9;exact p17 Qh 7 o erz u0 u6 s ezr d j un y m t a9 n x l;exact p17 Qh 8 a9 u2 a6 u6 s erz u8 j ut y m t u0 n x l;rcases alignedPay with a9|a9;exact p17 Qh 9 o u0 d u6 s ezr erz j un y m t a9 n x l;exact p17 Qh 10 a9 a6 u8 u6 s erz u2 j ut y m t u0 n x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       rcases h.noGPay with b1|⟨b1,b7⟩|b1;exact vd7 Q0s 0 vw vr u2 b8 a6 u0 b1 l;exact vd1 QH 0 b1 j;rcases h.zero67 with o|o|o|⟨o,c4⟩|o|o|o;exact vd1 QH 0 o j;exact vd3 Qo 1 o b5;exact p17 Qh 11 d u5 u0 ezr s j o vr un y m t c2 n x l;exact p17 Qh 12 d c4 ez vr s u5 u0 uv j y m t c2 n x l;exact p17 Qh 13 d o ez vr s u5 u2 uv j y m t c2 n x l;exact p17 Qh 14 o u2 ez vr s u5 d uv j y m t c2 n x l;exact p17 Qh 15 o ez d vr s u5 u2 uv j y m t c2 n x l
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩;exact p17 Qh 16 v6 v3 az u6 s erz u2 v2 ezr b5 y m t b3 w1 l;exact p17 Qh 17 u8 ez ezr u2 s b5 j ut rb y m t u5 b3 x l;exact p17 Qh 18 erz u0 u2 s v6 u6 j ut d y m t u8 b3 x l;exact p17 Qh 19 ezr ez erz s u5 j un u0 d y m t u8 b3 x l;exact p17 Qh 20 u2 ezr b8 s erz j ut d y m t v3 b3 x l;exact p17 Qh 21 rb ez ezr j s u8 uv u0 d y m t u5 b3 x l;exact p17 Qh 22 rb ez ezr j s u8 un u0 d y m t u5 b3 x l
   ·have jetCostZ:=pickZero73_1 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩|⟨a5,n,b3⟩;exact p16 Qy 8 v6 ezr s uv u2 erz v2 rb y m b2 ez n x l;exact p16 Qy 9 v6 ezr s uv u2 erz v2 rb y m b2 ez b3 x l
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t⟩
   ·have jetCostZ:=pickZero73_2 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩
    ·rcases h.zeros60 with ⟨j,b5⟩|⟨j,b5⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩|⟨j,b5,b8,d⟩;exact p17 Qh 23 b5 v6 v3 az u6 s erz u2 v2 ezr y m t n w1 l;exact p17 Qh 24 rb u8 ez ezr u2 s b5 j ut y m t u5 n x l;exact p17 Qh 25 d erz u0 u2 s v6 u6 j ut y m t u8 n x l;exact p17 Qh 26 d ezr ez erz s u5 j un u0 y m t u8 n x l;exact p17 Qh 27 d u2 ezr b8 s erz j ut y m t v3 n x l;exact p17 Qh 28 d rb ez ezr j s u8 uv u0 y m t u5 n x l;exact p17 Qh 29 d rb ez ezr j s u8 un u0 y m t u5 n x l
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t⟩
   ·have jetCostZ:=pickZero73_3 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n⟩
    ·exact p16 Qy 10 rb v6 ezr s uv u2 erz v2 y m t ez n x l
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a8,t,b2⟩|⟨a8,t,b2⟩|⟨a8,t⟩
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact p16 Qy 11 uk ez kwz s u5 v7 uv v2 y m b2 kz b3 x l;exact p16 Qy 12 ez kwz s u5 v7 uv v2 uk y m b2 kz b3 x l;exact vd3 Qo 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact p16 Qy 13 ez kwz s u5 v7 uv v2 uk y m b2 kz b3 x l;exact p16 Qy 14 ez kwz s u5 v7 uv v2 uk y m b2 kz b3 x l;exact vd3 Qo 2 a8 a5
   ·have jetCostZ:=pickZero73_4 (by decide) l jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨a5,n,b3⟩|⟨a5,n,b3⟩|⟨a5,n⟩;exact vd3 Qo 2 a5 a8;exact vd3 Qo 2 a5 a8;exact p16 Qy 15 uk ez kwz s u5 v7 uv v2 y m t kz n x a8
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
  rcases cost with ⟨m,s⟩|⟨m,s⟩|⟨m,s,d3⟩|⟨m,s,d3⟩|⟨m,s⟩;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;rcases hf with t|t;exact p17 Qh 30 o t ie h.q.he.2 d uk u1 y u0 s l uv jetCost x hg;exact p18 Qi 0 m t ie h.so o d h.b0 u3 av u1 y un u0 s l jetCost x hg;rcases hf with t|t;exact p17 Qh 31 h.so j ie o d h.b0 t u1 uv y u0 s n u3 jetCost x hg;exact p18 Qi 1 h.so m ie u3 o d h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qo 3 m j;exact vd3 Qo 4 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 5 m j;rcases hf with t|t;exact p17 Qu 0 h.so m o d h.b0 ie t u1 uv y u0 s n u3 jetCost x hg;exact p18 Qi 2 h.so m ie u3 o d h.b0 av t u1 y un u0 s n jetCost x hg;exact vd3 Qo 6 m j;exact vd3 Qo 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 8 j m;exact vd3 Qo 9 l m;exact p17 Qu 1 u1 h.so ie her d h.b0 u3 cm o y l d3 n um jetCost x m;exact p18 Qi 3 hw u4 ie her d uv cm o av y u0 d3 l um jetCost x j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 10 j m;exact vd3 Qo 11 l m;exact vd3 Qo 12 j m;exact p18 Qi 4 hw u4 ie uv her d y cm av o u0 d3 l um jetCost x m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;exact vd3 Qo 13 j m;exact vd3 Qo 14 l m;exact vd3 Qo 15 j m;exact p18 Qi 5 hw u4 ie uv her d av cm o y u0 s l um jetCost x m
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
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
    obtain ⟨j,a3⟩:=jetCell
    rcases nu with l|l;exact p19 Q0g 0 hk d h.so u7 l u0 h.b0 ie s x av n j wax1 a1 a3 lmu m hg;exact p18 Qi 6 h.so hk s l u0 h.b0 ie x uv n j wax1 a1 d a3 lmu m hg
   ·obtain ⟨o,a1,b2,c1⟩:=mixCell
    obtain ⟨j,a3,b3,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q0g 1 hk d h.so u7 l u0 h.b0 ie s x av n wax3 j hg c1 b6 m wax1;exact p18 Qi 7 h.so hk s l u0 h.b0 ie x uv n wax3 j hg c1 d b6 m wax1
   ·obtain ⟨o,a1,b2,c1⟩:=mixCell
    obtain ⟨j,a3,b3,b6⟩:=jetCell
    rcases nu with l|l;exact p19 Q0g 2 hk d h.so u7 j u0 h.b0 ie s x av n hg l c1 b6 lmu m wax3;exact p18 Qi 8 h.so hk s j u0 h.b0 ie x uv n hg l c1 d b6 lmu m wax3
   ·obtain ⟨o,a1,b2⟩:=mixCell
    obtain ⟨j,a3,b3⟩:=jetCell
    rcases nu with l|l
    ·exact p19 Q0g 3 hk re h.so uk l u0 h.b0 ie s x av n b3 cm b2 h.q.hr lmu m wax2
    ·have a6:=l
     have b1:=l
     rcases splitGap53 h.modT (by decide) (0) with a4|a4
     ·rcases h.vCases with a9|⟨a9,c6,d9,e4,e5,g0⟩
      ·exact p17 Qu 2 h.q.hK hk d a9 u0 h.q.hr s x a4 b3 cm b2 wax0 ur m wax2
      ·have vr:=hv a9
       exact p17 Qu 3 h.so hk uv u0 h.b0 s ie x a9 a4 b3 cm b2 wax0 rv m wax2
     ·exact p17 Qu 4 h.q.hK hk d a4 s u0 ie x n ur b3 cm b2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o;rcases nu with j|j;exact p21 Q0n 0 hk d h.so u7 o s h.b0 ie cm x av n y2 hL y lmu2 j y3 m g0x0;exact p21 Q0n 1 cm hk j u7 o h.so h.b0 d ie s n y x h.q.hr lmu2 y2 av y3 m g0x0;rcases nu with j|j;exact p21 Q0n 2 cm hk o u7 j h.so h.b0 d ie s n y2 x lmu h.q.hr y av y3 m g0x0;exact p20 Q0y 0 h.so hk s o ie h.b0 cm x uv n y2 rv y lmu2 j ur y3 m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have o:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hc
  have u2:=h.pay.pos
  have u3:=h.q.he.1
  have v0:=h.q.hv.1
  have v2:=h.q.ha
  have v8:=high.w2
  have v9:=h.q.hp
  have y0:=h.q.hv.2
  have w0:=h.q.he.2
  have w8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u9 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 QX 1 hw l h.b0 y0 v0 h.so v2 wax0 hg
   ·exact vd8 QX 2 v0 v2 y0 wax0 h.b0 hw h.so l hg
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    exact p18 Qi 9 hw v0 u9 av ie h.so u0 h.b0 v2 hg l u2 wax1 wax2 b2 b3 x wax0
   ·obtain ⟨a8,a1⟩:=mixCell
    obtain ⟨a5,a3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 v9 (by decide) (230) with s|s;rcases step53 r (460) with m|m;exact vd8 QX 3 h.so l y0 v0 v2 m h.b0 hg wax0;exact p18 Qi 10 s u2 j av y0 u0 h.b0 wax0 la hg l h.so d wax1 a1 a3 x m;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;exact p17 Qu 5 s m h.so o cm u0 h.b0 wax0 u2 u3 j d wax1 a1 a3 x ie;rcases step53 r (462) with t|t;exact vd9 QV 0 t h.so l s c3 v0 h.b0 wax0 hg ie;rcases splitGap53 v9 (by decide) (231) with n|n;exact p17 Qu 6 cm uv b7 t u2 u0 h.b0 wax0 h.so o j d wax1 a1 n a3 x;exact p17 Qu 7 u3 n cm b7 o u0 h.b0 wax0 uv h.so j d wax1 a1 u2 a3 x;rcases splitGap53 v9 (by decide) (230) with s|s;rcases step53 r (460) with m|m;exact vd8 QX 4 l y0 v2 m h.b0 hg h.so v0 wax0;exact p18 Qi 11 j u2 un u9 y0 u0 h.b0 wax0 la hg l s d wax1 a1 a3 av m;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;exact p17 Qu 8 j h.so o u9 u0 h.b0 wax0 u2 u3 s d wax1 a1 m a3 cm ie;exact p18 Qi 12 u3 h.so l c3 j u0 h.b0 wax0 hg m uv d wax1 a1 u9 a3 u2 o
   ·obtain ⟨a8,a1,b2,c1⟩:=mixCell
    obtain ⟨a5,a3,b3,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (409) with s|s;exact p18 Qi 13 h.b0 l v0 v2 h.so u0 ie u2 hg s av j wax1 wax3 c1 b6 x wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;rcases h.vCases with t|⟨t,c4,c9,d2,d5,e2⟩;rcases step53 k (307) with n|n;exact p17 Qu 9 h.b0 v0 m n s u0 ie cm h.so u2 j wax1 wax3 c1 b6 x wax0;exact p17 Qu 10 u3 s o n m u0 t cm u2 j wax1 wax3 c1 b6 x wax0;exact p18 Qi 14 ie h.so o m c4 u2 u0 h.b0 t hg l j wax1 wax3 c1 b6 x wax0;rcases step53 r (411) with t|t;exact p18 Qi 15 ie h.so um c3 v0 u0 h.b0 u2 hg t l j wax1 wax3 c1 b6 x wax0;exact p17 Qu 11 t u3 b7 h.so u0 h.b0 o cm uv j wax1 wax3 c1 u2 b6 x wax0;rcases step53 r (409) with s|s;exact p18 Qi 16 h.b0 l v0 v2 h.so u0 j u2 hg u9 av ie wax1 wax3 c1 b6 s wax0;rcases h.vCases with m|⟨m,b7,c3,c0,d4,e7⟩;rcases h.uCases with t|⟨t,c4,c9,d2,d5⟩;rcases step53 k (307) with n|n;exact p17 Qu 12 h.b0 u9 t n s u0 ie cm h.so j u2 wax1 wax3 c1 b6 v0 wax0;exact p18 Qi 17 u9 s o av n u0 m cm j l u2 wax1 wax3 c1 b6 u3 wax0;exact p18 Qi 18 h.so j um c9 u0 h.b0 m o hg l u2 wax1 wax3 c1 u9 b6 u3 wax0;exact vd2 Q0t 0 un j d4
   ·obtain ⟨a8,a1,b2⟩:=mixCell
    obtain ⟨a5,a3,b3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (358) with s|s;rcases splitGap53 v9 (by decide) (178) with m|m;exact vd9 QV 1 y0 v0 h.so w0 v2 l h.b0 hg m wax0;exact vd9 QV 2 v0 l m hg v2 h.so s ie h.b0 wax0;rcases h.uCases with m|⟨m,b7,c3,c0,d4⟩;rcases h.vCases with t|⟨t,c4,c9,d2,d5,e2⟩;rcases splitGap53 v9 (by decide) (179) with n|n;exact p17 Qu 13 o u2 m cm u0 h.b0 t n s h.so j d wax2 b2 b3 x wax0;rcases step53 k (333) with b9|b9;exact p17 Qu 14 b9 cm m u2 u0 h.b0 n h.so ie j d wax2 b2 v0 b3 x wax0;exact p17 Qu 15 cm n u2 o u0 t u3 m j d wax2 b2 b9 b3 x wax0;rcases splitGap53 v9 (by decide) (179) with n|n;exact vd6 Q0u 0 w0 l c4 n d2 hg wax0;exact p18 Qi 19 l w8 uv n o g0x0 t ie cm j d wax2 b2 c4 b3 x wax0;rcases step53 k (333) with t|t;rcases step53 e (0) with n|n;exact vd9 QV 3 l n v0 t h.so h.b0 c3 ie hg wax0;rcases splitGap53 v9 (by decide) (179) with b9|b9;exact vd9 QV 4 l w0 h.b0 b9 v0 h.so c3 y0 hg wax0;exact p17 Qu 16 t cm v0 n u0 h.so h.b0 b9 uv u2 j d wax2 b2 b3 x wax0;rcases h.fix with n|⟨n,c6,d9⟩;exact vd1 QH 0 b7 n;rcases step53 r (360) with b9|b9;exact vd5 Q0z 0 c3 b9 l t hg wax0;rcases splitGap53 v9 (by decide) (180) with c5|c5;exact p18 Qi 20 d9 b9 t l o cm u0 c5 c6 uv wax0 d wax2 b2 u9 b3 j;exact p18 Qi 21 d9 o l c5 ie u0 u3 cm uv u9 d wax2 b2 t b3 j wax0;rcases step53 r (358) with s|s;rcases splitGap53 v9 (by decide) (178) with m|m;exact vd9 QV 5 y0 h.so w0 v2 l h.b0 hg m v0 wax0;exact vd9 QV 6 v0 l m hg v2 s ie h.b0 h.so wax0;rcases h.vCases with m|⟨m,b7,c3,c0,d4,e7⟩;rcases h.uCases with t|⟨t,c4,c9,d2,d5⟩;rcases splitGap53 v9 (by decide) (179) with n|n;exact p17 Qu 17 o u2 h.so u9 u0 h.b0 m n j t s d wax2 b2 b3 cm wax0;rcases step53 k (333) with b9|b9;exact p17 Qu 18 b9 u9 t u2 u0 h.b0 n h.so j ie d wax2 b2 v0 b3 cm wax0;exact p17 Qu 19 cm n t u2 o u0 m u9 j u3 d wax2 b2 b9 b3 wax0;rcases step53 k (333) with n|n;exact p18 Qi 22 l ie j h.b0 v0 n u0 h.so c9 um u2 d wax2 b2 u9 b3 hg wax0;exact p18 Qi 23 l j n c9 u0 m o hg um u2 d wax2 b2 u9 b3 u3 wax0;exact vd2 Q0t 1 j un d4
   ·obtain ⟨a8,a1,b2,_⟩:=mixCell
    obtain ⟨a5,a3,b3,_⟩:=jetCell
    rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 Qi 24 b5 av u3 v8 lm g0x0 ie cm l u9 o wax1 wax2 b2 b3 w8 wax0;rcases splitGap53 v9 (by decide) (170) with s|s;exact p18 Qi 25 b4 av y0 b5 lm u0 hg w0 j un wax1 wax2 b2 s b3 x wax0;rcases h.vCases with m|⟨m,b7,c3,c0,d4,e7⟩;rcases step53 p (1679) with t|t;exact p18 Qi 26 b4 ie m t l g0x0 b5 cm j ut wax1 wax2 b2 s b3 x wax0;exact p18 Qi 27 l u3 m s u0 cm t o j ut wax1 wax2 b2 b5 b3 x wax0;exact p18 Qi 28 b4 o v8 m l g0x0 ie cm uv j wax1 wax2 b2 b7 b3 x wax0;rcases h.vCases with s|⟨s,c2,d0,c7,d8,e0⟩;exact p18 Qi 29 b4 cm v2 lm g0x0 o b5 s j ut wax1 wax2 b2 l b3 x wax0;exact vd6 Q0u 1 o b8 v8 w0 s c2;exact p18 Qi 30 b4 o u3 l lm g0x0 b5 cm j ut wax1 wax2 b2 ie b3 x wax0;exact p18 Qi 31 b4 u3 cm b5 l g0x0 o lm j ut wax1 wax2 b2 ie b3 x wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 QF 0 b5 av u3 v8 ie g0x0 lm cm l u9 o d y7 a1 a3 w8 wax0;exact p18 QF 1 b4 l v0 b5 u3 g0x0 cm ie j ut d y7 a1 v8 a3 x wax0;exact p18 QF 2 b4 o cm high.w5 v8 g0x0 ie w0 j ut d y7 a1 l a3 x wax0;exact p18 QF 3 b4 o u3 l lm g0x0 b5 cm j ut d y7 a1 ie a3 x wax0;exact p18 QF 4 b4 o cm b5 u3 g0x0 l lm j ut d y7 a1 ie a3 x wax0
    ·obtain ⟨a8,a1⟩:=mixCell
     obtain ⟨a5,a3⟩:=jetCell
     rcases h.mains60 high with ⟨j,b5⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4⟩|⟨j,b5,b8,b4,d6⟩|⟨j,b5,b8,b4,d6⟩;exact p18 QF 5 b5 av u3 v8 ie g0x0 cm l lm u9 o d wax1 a1 a3 w8 ge8;exact p18 QF 6 b4 l ie b5 u3 g0x0 cm v0 v8 j ut d wax1 a1 a3 x ge8;exact p18 QF 7 b4 ie cm high.w5 o g0x0 v8 w0 j ut d wax1 a1 l a3 x ge8;exact p18 QF 8 b4 lm u3 l b5 g0x0 o cm j ut d wax1 a1 ie a3 x ge8;exact p18 QF 9 b4 o cm b5 u3 g0x0 l lm j ut d wax1 a1 ie a3 x ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 QF 10 av l u3 g0x1 v8 v2 h.b0 o h.so u2 u9 ie d y y2 y3 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 QF 11 av g0x1 u3 v8 v2 l h.b0 o h.so u2 u9 ie d y y2 y3 x g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 QF 12 av l u3 v8 g0x1 v2 h.b0 o h.so u2 u9 ie d y y2 y3 x g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
