import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0LowY0J1
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x950604b3d5f3fa6b81c1ccda9a7
def w1:_I:=0x17dc7bf83efda5577ba02330407
def w2:_I:=0x5323b7bde5d980c7fb77d1b9603
def w3:_I:=0x391ed6520c70c31d3ed4373d5d1
def w4:_I:=0x54f0d72f2ce68f5a42fb6524000
def w5:_I:=0x848224bf60a3c6bc5f518d9a7c00
def w6:_I:=0x4241125fb051e35e2fa8c6cd3e00
def w7:_I:=0x84b85039b6283ffd08a8ce084000
def w8:_I:=0xc04542c8a472d95cc7f906ed4c62
def w9:_I:=0x1bf120e1b81dbef428545668fcf5
def wa:_I:=0x479573e8bcf8f00672e06990c15
def wb:_I:=0xf96b2739b18c8257f267752c209
def wc:_I:=0xab5c82f625524957bc7ca5b8173
def wd:_I:=0x240cfc859ed588c1657eb14c7e526
def we:_I:=0x1ecbde3766df206e4f037b8b9c00
def wf:_I:=0x18e28f0ad2278bff719fa6a18c000
def wg:_I:=0xc6c3371f10f5aa1a8efa5467ba00
def wh:_I:=0x6022a16452396cae63fc8376a631
def wi:_I:=0x42773dda05d65c9ed900073b0200
def wj:_I:=0x4f6b9e41e493ad23f5746e63fc00
def wk:_I:=0x2a786b97967347ad217db292000
def wl:_I:=0x1a8b433ebe080ccc34ee8f9b4000
def wm:_I:=-0x27f8972de1023e12094ba88f52e8
def wn:_I:=0x5c639aa6349d614aed0a72a2d400
def wo:_I:=0xfed2858d86b3ae0ec8f22f6c000
def wp:_I:=0x3189544b93b6b1af442d4d603d00
def wq:_I:=0x14b455bde719970d6ee4be2023600
def wr:_I:=0x18d866e3e21eb54351df4a8cf7400
def ws:_I:=0xc765b98e118315dc8b0015b10600
def wt:_I:=0x8d948fde915010dbd2885630c300
def wu:_I:=0xe9f82a84c5ed7226bf92c8d39700
def wv:_I:=0x3e1d0139b54cc5284cae3a606a200
def ww:_I:=0x3c15a4deb363e3ecfe7dd22a27dea
def wx:_I:=0x2e91e17832dc3e41988c90045043
def wy:_I:=0x774e6bd93af43ab56a20aff1423
def wz:_I:=0x19fb296b57d3f83e7e957189ee0f
def wA:_I:=0x11d9a2f9a3e33cf923a251432d15
def wB:_I:=0x1c1cb7ecb2a82500e98b8007aa000
def wC:_I:=0xb440ee9c1a2babc6fb79767e779be
def wD:_I:=0x8bb5a4689894bac4c9a5b00cf0c9
def wE:_I:=0x165eb438bb0dcb0203e620fd3c69
def wF:_I:=0x4df17c42077be8bb7bc0549dca2d
def wG:_I:=0x358ce8eceba9b6eb6ae6f3c9873f
def wH:_I:=0xe0e5bf65954128074c5c003d5000
def wI:_I:=0x1cadde9ea5b2e9a2e0beec910e700
def wJ:_I:=0x2979991208ec93ff12b4c06294000
def wK:_I:=0x4fa1c9bc3a1826649ecbaed1c000
def wL:_I:=0x13d495a0bc9de8952396672e02400
def wM:_I:=0x4ddfee7b2fa32558204bca55c30
def wN:_I:=0x255587ec0de775c92fba33f5c0200
def wO:_I:=0x362b7a55847940a957406dc400
def wP:_I:=0x438d277ee62769abbc8138cafb60
def wQ:_I:=0x27afb6f0fcd79a183ea59c985f200
def wR:_I:=0xb0f29712571088b6a8a665163d0
def wS:_I:=0x27ebfa9b47ce4fd2a411779fc200
def wT:_I:=0xee42dac5adbb076be05d4b2bf400
def wU:_I:=0x27d0e4de1d0c13324f65d768e000
def wV:_I:=0x7c6ccb361ac5bbfd381e4127bc000
def wW:_I:=-0x77e9c589a306ba361be2f9adf8b8
def wX:_I:=0x10904497ec1478d78bea31b34f800
def wY:_I:=0x1e9ea08e45688b5800aff1b724800
def wZ:_I:=0xd6c05bba36ead01358a13cb243f
def w00:_I:=0x253b1f6e38638bd73424e132f7c00
def w01:_I:=0x949bfce2bb24150dcc87e820b700
def w02:_I:=-0xc7daf3e5650b365a2e7a4acc9e88
def w03:_I:=-0x35b54fbc8be8c517517463d04ba0
def w04:_I:=-0xc78b8f45dd1ee09abaaea87fb8b8
def w05:_I:=0x204102d274c20970ea382645dbc00
def w06:_I:=0x274d1428b88d47b2832d536c5400
def w07:_I:=0x127b00754dde9307535a02b55b180
def w08:_I:=0x1a5517c46883938b8b974f2d7c00
def w09:_I:=0x12c6c385980f373a0f8751ad2c7592
def w0a:_I:=0x6785acb5837ff3432a77b6a0b0e00
def w0b:_I:=0xe8d96758fe4d3747fabed015914f
def w0c:_I:=0x254881b3e26c5258b12a36fb64af
def w0d:_I:=0x81e7cf18b723d93878eb37b1a64b
def w0e:_I:=0x59402ee0337030ddb22b964fe169
def w0f:_I:=0xcf5ffd5a2c9ee3fb5d87c1ece4000
def w0g:_I:=0x2968ab7bce332e1addc97c4046c00
def w0h:_I:=0x1b92e4a98705a3cbcd5f9794580
def w0i:_I:=0x7c3a02736a998a50995c74c0d4400
def w0j:_I:=0x253b1f6e38638bd73424e132f7c0
def w0k:_I:=0xa1450e1c47ca2f349318bf5d4ac00
def w0l:_I:=0x6c56f4ab08f28152ae80db8800
def w0m:_I:=0x2a2b13e30bfc37815e51400b7f000
def w0n:_I:=0x3d97bc6ecdbe40dc9e06f7173800
def w0o:_I:=-0xf24b0003c68cdcc6b787eede97b8
def w0p:_I:=0x16fe110cd5aea4e30f3ebdc4fd00
def w0q:_I:=0x153c35cbcb39a3d690bed949000
def w0r:_I:=0xb2554230a987c950d6cd1d57200
def w0s:_I:=0xcf0b596b06ffe68654ef6d4161c00
def w0t:_I:=0x31a429e84b2f651ef0312c43f500
def w0u:_I:=0xedc1d2a89dfe04cef45fd89bae200
def w0v:_I:=0xc219e12e2e620798fd5884b1b400
def w0w:_I:=0xac606e15f82f314a218bd1bc5f00
def w0x:_I:=0xa34e02f6c782e72aae5509261800
def w0y:_I:=0x7e26cb241d57bc54c929346ec60
def w0z:_I:=0x12067e42cf6ac460b2bf58a63f293
def w0A:_I:=0x3273362f020673ed244658e526c00
def w0B:_I:=0x22bf153cd4009bbfbb62f04bbe400
def w0C:_I:=0x1d10d405dd63ddb5c22d59786b00
def w0D:_I:=0x1ea565fd90191a8015dad9c4dd000
def w0E:_I:=0xb5123e4962b46d730a1129078400
def w0F:_I:=0xa041252826182d882f1a1106e9cf
def w0G:_I:=0xf7f2371ba24758f15a9e14083000
def w0H:_I:=0x3b7dc0e235d9b9bf6ac3358a06c00
def w0I:_I:=0xbd1c54ac4c455c4b67eee91a5b08
def w0J:_I:=0xab36f7b21d072049cb36ceb62ab4
def w0K:_I:=0x938a78cd59589be76a33003daaf0
def w0L:_I:=0x10970a0736c507ffa11519c108000
def w0M:_I:=0x65b64687f9c4a64e104e120ee000
def w0N:_I:=0x1aa658fbe8ca496c899a2fd22200
def w0O:_I:=0x279ab963c78799f1a60e96fb1c00
def w0P:_I:=0xac0564626eb587af8bd621749400
def w0Q:_I:=0x5ce76b5b991c2ccab942f69f6000
def w0R:_I:=0x7f6942c6c359d707647917b6000
def w0S:_I:=-0x24ef2f43b34efdfdedb4101078018
def w0T:_I:=0xe67964893ccc61a6f8ad8ed589cf
def w0U:_I:=0x1f89b2c90755ef15324a4d1bb18
def w0V:_I:=0x1469c05ed8f05ce555caa124c3000
def w0W:_I:=0x9ab92ba6a2d270ce6e583b4a218
def w0X:_I:=0x1f326ead311f24b98220fa593510b
def w0Y:_I:=0x1f2d64e73631904afe4ceea58412
def w0Z:_I:=0x2652c4abb68689bb978be0823503
def w10:_I:=0x133df905b2f5461d70a1f45c43700
def w11:_I:=0x66038fd124ac0206c5a8e02c8500
def w12:_I:=0x41182ec0650328e54c008bbaba900
def w13:_I:=0x4f663351445fc3589276213e76c00
def w14:_I:=0x28825faf201bb6b49b025711cb000
def w15:_I:=0x12fb613315be030acfc0de783bc00
def w16:_I:=0x4880caaef7a67d12e45967739f100
def w17:_I:=0xe2ac587e896ddbfbdf33e9287180
def w18:_I:=0x18fad5a01f5fd2184b6de71de280
def w19:_I:=0x1b46e636b120870aa04b6b58bfc00
def w1a:_I:=0x3516867d7c10199869dd1f368000
def w1b:_I:=0xa9e1ae5e59cd1eb485f6ca4800
def w1c:_I:=0x1e984e9e88e188a426e93d4c27c00
def w1d:_I:=0x917a2123b0ad7ae356e791d95400
def w1e:_I:=0x173315679b967c0a9925d59a1f800
def w1f:_I:=0x123c5b837d4d413859ce8eb3dfc00
def w1g:_I:=0xac53099d7dafd9eeaeb765035c00
def w1h:_I:=0x141de2da87b35883af7874caf7f00
def w1i:_I:=0x425c281cdb141ffe845467042000
def w1j:_I:=-0x3af8c1ecbc43da0d9a5435cd3dea8
def w1k:_I:=0xc6ab0b257aaadda09c47dbe3a7dc0
def w1l:_I:=0x1990ddcb49cbce02b76ed1ec1d1000
def w1m:_I:=0x18cff009655ded0badc4ea63851c00
def w1n:_I:=0x62c9b9459295c31c79882fce79e40
def w1o:_I:=0x27f8972de1023e12094ba88f52e8
def w1p:_I:=-0x1e9ea08e45688b5800aff1b724800
def w1q:_I:=0x16567e424f5e4eec3abad8dd7cc00
def w1r:_I:=0x488c66978acf6f0a24aa7238bac00
def w1s:_I:=0x44b6eedcc73b3aaa95cad034a3900
def w1t:_I:=0x9c183c09964a4cce9f46fe7dd400
def w1u:_I:=0x51a7017b63c17395572a84930c00
def w1v:_I:=0xbd26f927c4a8b94588e019ac3ac8
def w1w:_I:=0x6104e87ec4a1a47008aaa77e2160
def w1x:_I:=0x53e7983706a4d66ef8f7694b41700
def w1y:_I:=0x4283da6c9f0a4ade3e3a382a92e8
def w1z:_I:=0x312db886169d4fe0070ff632bfc0
def w1A:_I:=0x1adaa7de45f4628ba8ba31e825d0
def w1B:_I:=0x16f6f86ab40e68820083f5495b600
def w1C:_I:=0x244d28de38a486fe0528e5f650d0
def w1D:_I:=0x3b1e85c8ee4f4f3f26a1450e8107
def w1E:_I:=-0x25790dbb02f21a30e8b6ee065db98
def w1F:_I:=0xf0c3ab85330ba5aad4f30b8c180
def w1G:_I:=0x2dfc2219ab5d49c61e7d7b89fa0
def w1H:_I:=0xa65df7dc44e31c9b88f70150060
def w1I:_I:=0xbe337ad9cc5cdc34aec5a874b880
def w1J:_I:=0x31f5ab403ebfa43096dbce3bc500
def w1K:_I:=0xfba72e1ea8cdae142aa1d0465400
def w1L:_I:=0x30d195f4f1c129308ec63ac24064e2
def w1M:_I:=0x2fc2bb329f89fdbab15564751b80
def w1N:_I:=0x10d285aa4bc4cabaea19da7a1cbe00
def w1O:_I:=0x25d68731a952f2954bf2350381367
def w1P:_I:=0x60efb7a07fe66fb3663a8ef405c7
def w1Q:_I:=0x151c11a7375c39b2c6d96c40116c3
def w1R:_I:=0xe80d46ad528a18a6cf3e20694a11
def w1S:_I:=0x21b2cc5ea740383f3f32dc50184000
def w1T:_I:=-0xa261e62a62191c2945c35cc640ce8
def w1U:_I:=0x38d3231e85967e925afd1d64300
def w1V:_I:=0x4345f7469badc005fd9416ac1bf00
def w1W:_I:=0x27b87fed6d6bddd10d10b6a137e100
def w1X:_I:=0x7c182746f526be882f85ec7c39c00
def w1Y:_I:=0x8d09e51d9d92d974faf45dcf87200
def w1Z:_I:=0x14c6803ab2e675803280e60f7dcd00
def w20:_I:=0x29a3e78146dbbfb59707bd56dca700
def w21:_I:=0x2579bcc983122c82618459db396000
def w22:_I:=0xa35a99073d045e8d51a1b2865b700
def w23:_I:=0x2211609ae7a069f98b9627f7a0c0
def w24:_I:=0x31abf5d2b84defc631fbac4d9b800
def w25:_I:=0x17402d10bbf8c3b477d30d4255a800
def w26:_I:=0x4a74e45dc64a7251b61d277dbc400
def w27:_I:=0x4a8a30f4fc127b88b42f0818501c0
def w28:_I:=0x18433c25c5cc40f31fab109636800
def w29:_I:=0x1ac322c143e8cf73194f1b8f02d80
def w2a:_I:=0x28d17eb79d3ce1f38e14db92d7d80
def w2b:_I:=0x31aac7b58651e3014b3d60f5e4080
def w2c:_I:=0x56a0c8a0220f090ff1f166609a380
def w2d:_I:=-0x40406f1acd4d251066828720ca48
def w2e:_I:=0x31b0cdc7c43d6a86a3be9519ee800
def w2f:_I:=0x2c3e6cf58d690544b1ca9aef3cf00
def w2g:_I:=0x27a92b41793bd12a472cce5c04800
def w2h:_I:=0x14c5435421d2fcf1a3d0024270a00
def w2i:_I:=0x5b82095a360c4e4bf6e1bcabb378
def w2j:_I:=0x1557abbcc1d79b3e2bf1e6ae10c00
def w2k:_I:=0x6f45eef3956a22e5ce92b4517c00
def w2l:_I:=0x6701b58c1a3a33363569df475400
def w2m:_I:=0x19ae045657c68704a9cea1fbee300
def w2n:_I:=0xd9346da6dfe58a53d588b5c6800
def w2o:_I:=0x14adca0e637dce1f776befe3c8c00
def w2p:_I:=-0x44b6eedcc73b3aaa95cad034a3900
def w2q:_I:=0x77675f76bf0bb0f478d647c307f6d
def w2r:_I:=0x43d88c1557eb152c6c61c4eb0300
def w2s:_I:=0xfc5ae7a757d6bd49c676d9177440a
def w2t:_I:=0x1f89508d9820cbd82dd681bf728000
def w2u:_I:=0x1a09fac3a83c7fe547f82cf263ac00
def w2v:_I:=0xae31e94bbf14d3fc1b5d8e6ad4000
def w2w:_I:=0xd25580c4b1ffbbc2bdd2365912dfb
def w2x:_I:=0xa829c746a98b98278670a54260c00
def w2y:_I:=0x2ba38e58930386fa0b882fd43d00
def w2z:_I:=0x518e6e83d313af28a09fb2e863000
def w2A:_I:=0xc397e62c08d038ad1a4e5cdeeab3
def w2B:_I:=0x1f5162b5d2ace902d2422e2f5493
def w2C:_I:=0x6d1ee1293dad79067a0d43434e3f
def w2D:_I:=0x4af8794bb0540016627688808a25
def w2E:_I:=0x13b63a401aff6d4df2ed72625c7700
def w2F:_I:=0xac3b8fdcc43a00f0352d61e25800
def w2G:_I:=0x380f3b8c91c7bbd53e653960bd6d
def w2H:_I:=0x5c99c6208a21da8b9661b3109800
def w2I:_I:=0x17e3bc8544a0d85162d6b4722000
def w2J:_I:=0x6c26f590dc809a44307c13e57af72
def w2K:_I:=0x767eeaf3d65017f3f428e44cae00
def w2L:_I:=0x36a16f7bed1468df270141668f600
def w2M:_I:=0xa82db2a5b557337fbb2fac223847
def w2N:_I:=0x2dabb4762dd386f35c4c1fd23b100
def w2O:_I:=0x28787147f727a63298f414ce94200
def w2P:_I:=0x143579440d4da01a08a67f6a236200
def w2Q:_I:=0x4a8934aba65c1fc9f59ddfa6e5c00
def w2R:_I:=0x25449a55d32e0fe4faceefd372e00
def w2S:_I:=0x53d362a528593cdc78fd033af6df
def w2T:_I:=0x2ec4175ad14a58707d7365f8461b
def w2U:_I:=0x8d8e09f13ef3b1eb57fb05278f400
def w2V:_I:=0x2021588e26ff6dc073575f128459
def w2W:_I:=0x4aa7ad207676a3fe54def3e4a4000
def w2X:_I:=0x44a18703a8893ab8f9294d80c69a0
def w2Y:_I:=0x44884b9569acff91b140122ee6c00
def w2Z:_I:=0x8e4f17d9d24015f526562e0a94400
def w30:_I:=0xb72e7d0faa4183bb39a629b2dd900
def w31:_I:=0x3e4fc9fc6578f6d4eb7006c751e00
def w32:_I:=0x5d974c07935d6e2c8662ef0b9f321
def w33:_I:=0xa6476f7bcbb3018ff6efa372c06
def w34:_I:=0xd918ba22f4d06950db80a6c3d330
def w35:_I:=0xd642393fd1f5bfd419f9314bf820
def w36:_I:=0x9da80952e6542a45115bd5cc1918
def w37:_I:=0x1cc6f04f0edcdb841cb1acf6bf7e0
def w38:_I:=0x364bc4051849c280e0d5051311cc3
def w39:_I:=0xb54e002e9653f14da21071fb7288
def w3a:_I:=0x67f7f264589976403b33869f881c
def w3b:_I:=0x8eacc55714fccfcda718c7bb36d0
def w3c:_I:=0x2140478d9aac6a8483dfb38fcb930
def w3d:_I:=0x32f0c2962f6e17409372802048bc7
def w3e:_I:=0x85f502650ef6e888e008d50a7300
def w3f:_I:=0x20f275b60d8de91918281b3608d0
def w3g:_I:=0x2ffac9c40642be4423098dd937c0
def w3h:_I:=0x272b6746cb980b9d1c20a72deb840
def w3i:_I:=0x2e806acb4abd5e6e2141c969b0c7b
def w3j:_I:=0x4eff474d398abaa2a2c5ed887400
def w3k:_I:=0x127c165eb5e1b61bb756dafa39800
def w3l:_I:=0x9f79bef2c9b4c609e6ee9e114400
def w3m:_I:=0x142ebcb1382851c31b76e767cf880
def w3n:_I:=0x200106c89a34b9a23177fdcccdd00
def w3o:_I:=0x2646c507246fa2e01664c2465b300
def w3p:_I:=0x169962156636452985267f5954e00
def w3q:_I:=0xbf22a2020ebe75732b0da8002480
def w3r:_I:=0x1e842e68ff47021065e656215dc0
def w3s:_I:=0xbd5c08e91a91c17e9835bf15030
def w3t:_I:=0xd2a8be23441c9c5c5cba796be00
def w3u:_I:=0x17343c872b331e23b895fe32c100
def w3v:_I:=0x147e9b8a8a051f9c9f432ae373100
def w3w:_I:=0x1b2dc5adbe95788e30f450e48c00
def w3x:_I:=0xddbcabada831c69920786fca3100
def w3y:_I:=0x50444c2b3aa592269ad1701b0c00
def w3z:_I:=0xa7c4c969c5de740d71c13584380
def w3A:_I:=0x3a4bca254d7fe2e99226f618d2d80
def w3B:_I:=0x2c95508c2a61f25435b34755c80
def w3C:_I:=0x917a2123b0ad7ae356e791d9540
def w3D:_I:=0x42dff8d23f92eb7e508ceb00ac0
def w3E:_I:=0x896db12ad3852dc9c854c62c66700
def w3F:_I:=0x7739a075d92a39d7e7371f39c6e00
def w3G:_I:=0x2f33ff80a0de09de55415e5d44100
def w3H:_I:=0x5bf8443356ba938c3cfaf713f40
def w3I:_I:=0x2e70bf06da7b46944fea788a39300
def w3J:_I:=0x14e6ad399ed5c6ea33f0dd55f7700
def w3K:_I:=0x492799884ab97e2210917b3d4300
def w3L:_I:=0x67a3033ef5ea8428e3a33947d00
def w3M:_I:=0x1c162c3d2f0c5c12f212b1cb4f600
def w3N:_I:=0x183815a17696c883ba8eaf495f700
def w3O:_I:=-0x5d5e824ae4fead69e6f46a12b8b8
def w3P:_I:=0xc78b8f45dd1ee09abaaea87fb8b8
def w3Q:_I:=0xf24b0003c68cdcc6b787eede97b8
def w3R:_I:=0x3af8c1ecbc43da0d9a5435cd3dea8
def w3S:_I:=0x24ef2f43b34efdfdedb4101078018
def w3T:_I:=0xb8c7354c693ac295da14e545a800
def w3U:_I:=0x281e8a192c06657172471af7a800
def w3V:_I:=0x280bc11fb5a300f140961c750fd
def w3W:_I:=0x26ae4ae9a8b49c339b960ed28860
def w3X:_I:=0x610cf097173103cc7eac4258da00
def w3Y:_I:=0x1a8bdaf9bb3f03293779902924900
def w3Z:_I:=0x3586458287d19ee6329e371e05b00
def w40:_I:=-0x55b4c24b58443164ce4b27265378
def w41:_I:=0x14504de011ad783f80b82929800
def w42:_I:=0x180b6ed5089703311cbc859892e8
def w43:_I:=0x4856a130266233ee9f0e67c56259
def w44:_I:=0x1230eb97c4de4ed5019fff67a6420
def w45:_I:=-0xd6d53ef22fa3145d45d18f412e8
def w46:_I:=0x52d156f79c665c35bb92f8808d800
def w47:_I:=0x12d339c47e055ab5bf5ee84387a0f
def w48:_I:=-0xc6ab1ed619478c052cf583d79020
def w49:_I:=0xa7cf306e0d49acddf1eed29682e0
def w4a:_I:=0x231520503f56a0f22ff83acafdc8
def w4b:_I:=0x39168ef787f77b295a6d2da6cd20
def w4c:_I:=0x1a7766706c1febc830d20b14d2400
def w4d:_I:=0x1805f7e585ef5ee11334a9e4e9400
def w4e:_I:=0x953927e1ce498646cdd9a2ad2631
def w4f:_I:=0x2b0c1ae6d6295315fa1f64402631
def w4g:_I:=0x1383078132c94999d3e8dfcfba800
def w4h:_I:=0x899b06b7fdedb6715a2a037ef800
def w4i:_I:=0x1d94052978b330a60e986f691218
def w4j:_I:=0x1d17b43b0cad04a6b25aca8d7e00
def w4k:_I:=0x2e31cd531a4eb0a5768539516a00
def w4l:_I:=-0x4283da6c9f0a4ade3e3a382a92e8
def w4m:_I:=0x574d0eae90bd8243b1ac69b7e0d08
def w4n:_I:=0x3e878826f93308574f67867e2900
def w4o:_I:=0x22c277f47958e353c5f864529a800
def w4p:_I:=0x19eff8c8a013684def2c087db000
def w4q:_I:=0x77e9c589a306ba361be2f9adf8b8
def w4r:_I:=0x167bd509ce9142ea253a8ed09ea28
def w4s:_I:=-0x312db886169d4fe0070ff632bfc0
def w4t:_I:=0xafb806df7ea3d827454c0a0a9040
def w4u:_I:=0x3d015b91795d8987f9ebd31d2250
def w4v:_I:=0xf0704d2e33428e3b5de54fdc340
def w4w:_I:=0x9389299243d7efa0152fe2983f40
def w4x:_I:=0x508ff79ad1dd27a2fa2e95b87170
def w4y:_I:=0xe3b9e242a851cd5b3e99a488c537
def w4z:_I:=0x27a2a338658d13d076dd9c12de2c
def w4A:_I:=0x2a6f9abfbd320d745747f52d6624
def w4B:_I:=0x14bda138802ccaebbe0033f6882c
def w4C:_I:=0x10b555a255273357ba3a3f56ab624
def w4D:_I:=0x2541812cf57cfe9ae0707336a69c
def w4E:_I:=0xc0db5b6a69e167aedee0f9ee2d39
def w4F:_I:=0x25302867a5ac5f9d3d2066e97abc8
def w4G:_I:=0x64e66c5e040ce7da488cb1ca4d8
def w4H:_I:=0x2b57005da5e9c43dcaffaffbeb596
def w4I:_I:=0x44f12c31859aa083490d277b4dfe
def w4J:_I:=0x337a4bfc492dc1bf9c58fef55744c
def w4K:_I:=0x97cce852327d6fdb9c9a7a210d2c
def w4L:_I:=0x3273362f020673ed244658e526c
def w4M:_I:=0x22789618c2cd5041a48693bda6ff
def w4N:_I:=0x4be67429193eb7edce4d3d108696
def w4O:_I:=0x295d269d5b8c6bf55dde6a342134
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,r8e,rea],[1,4,1]⟩,⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r76,r1o,ra],[1,1,2]⟩,⟨[r2,rgP,r5y],[2,1,1]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem Qa:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩]
theorem Q4:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[reB,rtq,rdW,rpB,r9z,rtr],[4,8,-4,4,8,1]⟩]
theorem Qg:WidePrice73.allOkay73 5 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r75,r95,riD,rch,rcV,rfS,riE],[10,-6,10,2,12,-6,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩]
theorem Qe:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩]
theorem Qc:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r5m,rck,reg,r7q,rfX,r3,rfY,r9z,ra,rfZ],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[r2,r4D,r48,r3,r1r,rbo,reU,r7f,r7q,reV],[2,-6,6,14,6,2,10,12,10,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,reY,r9z,reZ,rf0],[16,6,-6,2,6,14,2,12,6,1]⟩,⟨[r2m,r2,rcV,rbJ,r9f,r7,rc6,rmX,rmY,rmZ],[8,56,8,20,24,8,4,-4,24,-1]⟩,⟨[r2m,rpC,r2,rj,rbE,r7,rhj,rpD,r27,rpE],[2,10,14,10,12,2,6,-6,6,1]⟩,⟨[r2,r4D,r48,r1r,rbo,r7f,r7q,reU,r3,reV],[2,-6,6,6,2,12,10,10,14,1]⟩,⟨[reW,reX,r8f,rg,r8,r3,r9z,reZ,reY,rf0],[16,6,-6,2,6,14,12,6,2,1]⟩]
theorem Qb:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r2p,r0F,r6,rc,r1,r2,r5,ry,ro,rh,rF,r1b,r0],[1,w03,wn,w5,w8,wt,w4,w6,w0,w1,w2,w3,w7]⟩,⟨[r2p,r0F,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w03,wn,w5,w8,wt,w4,w7,w0L,w0,w1,w2,w3,wi]⟩,⟨[r2p,r0F,r6,rc,r1,r2,r5,ry,ro,rh,rF,r0B,r0],[1,w03,wn,w5,w8,wt,w4,w6,w0,w1,w2,w3,w7]⟩,⟨[r2p,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r0B],[1,w03,wn,w5,w8,wt,w4,w7,w0L,wi,w0,w1,w2,w3]⟩,⟨[r2p,r0F,r6,rc,r1,r2,r5,ry,ro,rh,r19,r1b,r0],[1,w03,wn,w5,w8,wt,w4,w6,w0,w1,w2,w3,w7]⟩,⟨[r2p,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r19,r1b],[1,w03,wn,w5,w8,wt,w4,w7,w0L,wi,w0,w1,w2,w3]⟩,⟨[r2p,r0F,r6,rc,r1,r2,r5,ry,ro,rh,r19,r0B,r0],[1,w03,wn,w5,w8,wt,w4,w6,w0,w1,w2,w3,w7]⟩,⟨[r2p,r0F,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,r19,r0B],[1,w03,wn,w5,w8,wt,w4,w7,w0L,wi,w0,w1,w2,w3]⟩,⟨[r2p,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r0p,r0b,r0y,r0,r5I],[1,wH,w5,w8,wu,w0n,w4,w0M,w6,w0,w1,w2,we,w3,wi,w0Z]⟩,⟨[r2p,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r0p,r0b,r0B,r0,r5I],[1,wH,w5,w8,wu,w0n,w4,w0M,w6,w0,w1,w2,we,w3,wi,w0Z]⟩,⟨[r2p,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r19,r0b,r0y,r0,r5I],[1,wH,w5,w8,wu,w0n,w4,w0M,w6,w0,w1,w2,we,w3,wi,w0Z]⟩,⟨[r2p,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,r19,r0b,r0B,r0,r5I],[1,wH,w5,w8,wu,w0n,w4,w0M,w6,w0,w1,w2,we,w3,wi,w0Z]⟩,⟨[r2p,rk,r0n,r1,r2,r0J,r5,ri,rb,rv,r1V,rci,r0b,rhe,r0,r8g],[1,wH,w5,w8,wu,w0n,w4,w0M,w6,w0,w1,w2,we,w3,wi,0x2120892fd828f1af17d463669f00]⟩]
theorem Q5:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r2p,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,rv,rL,rD,rA,rz],[3,wM,wN,wj,wO,wP,wd,wf,wQ,wR,wS,wj,w9,wa,wb,wc,w04]⟩,⟨[r2p,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,r14,rv,rL,rD,r0B,rz],[3,wN,wj,wO,wP,wd,wf,wQ,wR,wS,wj,wM,w9,wa,wb,wc,w04]⟩,⟨[r2p,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,r14,rv,rL,r19,rA,rz],[3,wN,wj,wO,wP,wd,wf,wQ,wR,wS,wj,wM,w9,wa,wb,wc,w04]⟩,⟨[r2p,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,r14,rv,rL,r19,r0B,rz],[3,wN,wj,wO,wP,wd,wf,wQ,wR,wS,wj,wM,w9,wa,wb,wc,w04]⟩,⟨[r2p,r14,ru,r0I,r12,r01,r1,r3n,r6,r3,r8,rv,rL,rD,rb,rA,rz],[3,wM,wN,wP,wO,wj,wd,wR,wQ,wS,wj,w9,wa,wb,wf,wc,w04]⟩,⟨[r2p,ru,r0I,r12,r01,r1,r3n,r6,r3,r8,r14,rv,rL,rD,rb,r0B,rz],[3,wN,wP,wO,wj,wd,wR,wQ,wS,wj,wM,w9,wa,wb,wf,wc,w04]⟩,⟨[r2p,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,rL,rD,rr,rA,r0,rz],[3,w4,w05,w10,wT,w11,wd,w00,wr,wg,w9,wa,wb,w12,wc,wf,w0o]⟩,⟨[r2p,rn,rk,rx,rj,r1,r1H,r4,r9,r0t,rv,rL,rD,rr,r0B,r0,rz],[3,w05,w10,wT,w11,wd,w00,wr,wg,w4,w9,wa,wb,w12,wc,wf,w0o]⟩,⟨[r2p,r0t,r0j,rk,re,r1,r2,r1H,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[3,w4,w13,w14,w15,wd,w16,w00,wr,wg,w9,wa,wb,w05,wc,wf,w0o]⟩,⟨[r2p,r0j,rk,re,r1,r2,r1H,ri,r4,r0t,rv,rL,rD,r0r,r0B,r0,rz],[3,w13,w14,w15,wd,w16,w00,wr,wg,w4,w9,wa,wb,w05,wc,wf,w0o]⟩,⟨[r2p,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,rv,rL,rD,rK,rA,r0,rz],[1,wk,0x71e8b7d52519a4788c528b0b7780,wU,0x89884acf2e2f905af4f804cd1880,w8,0x5b20d242a4ef78d6266b0db43e80,0xb7f08866ad75271879f5ee27e80,w6,0x5f4f4aeae98f8234b953887c7300,w0,w1,w2,wp,w3,w7,wm]⟩,⟨[r2p,r1x,r6,re,r1,ru,r8,r3,r4,r9,rv,rL,rD,rn,rA,r0,rz],[1,wk,w17,wp,w8,w18,w08,0x867ee952aa54f3f19b80b6f36180,w5,w6,w0,w1,w2,wl,w3,w7,wm]⟩,⟨[r2p,r7K,r6,re,r1,r4,rn,r1a,rc,rg,rv,rL,rD,r3,rA,r0,rz],[15,0xc625512e4edac6bd10b53580f40,0x696caa623950742796dcc85f98a00,0x1ef5d4af3c522f0d8a9c505c26200,wC,wv,0x285d79627050a38636edcecf9f100,0x1b6e8fcb381e66c67e5a8410d0c0,0x59efceb5647389d87b6b4fabcf500,0x37a59af75e4d89605d7a2a96ca600,wD,wE,wF,0x3b2cc2c8d84d8c778f90cbb690f00,wG,wV,w1E]⟩,⟨[r2p,r3u,r9,r7,rc,r0S,r1,r6,r3,r4,rv,rL,rD,re,rA,r0,rz],[1,wk,w0N,w0p,w0O,wU,w8,w0P,0x7772ae9a57243996ee31863aa000,w0Q,w0,w1,w2,wp,w3,w7,wm]⟩,⟨[r2p,r1k,re,rg,r1,r3,r7,r6,rc,r4,rv,rL,rD,rn,rA,r0,rz],[3,w0q,w01,w3j,wd,w0L,w01,w19,wT,wg,w9,wa,wb,w1a,wc,wf,wW]⟩,⟨[r2p,r1y,re,rn,r6,r7,r1,r3,rg,r4,rv,rL,rD,rc,rA,r0,rz],[3,w1b,w01,wl,w1c,0xfec909ddb344483ea042268db700,wd,0x13e8726f0e86099927b2ebb470000,w3j,wg,w9,wa,wb,wT,wc,wf,wW]⟩,⟨[r2p,r6,r3,re,r1,ru,rn,r4,r9,r2x,rv,rL,rD,r8,r0B,r0,rz],[1,w17,w1F,wp,w8,w18,wl,w5,w6,wk,w0,w1,w2,w08,w3,w7,wm]⟩,⟨[r2p,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rv,rL,rD,rK,rA,r0,rz],[5,w1G,w3k,0x301644c33d7587eaca2c0a33298e0,0x404573c18f331f5863cb5a7adc200,ww,wq,w1H,wq,0x1064a40239eef58aeef364f56c880,wx,wy,wz,w1I,wA,wJ,w02]⟩,⟨[r2p,r1x,r7,r3,r8,r6,r1,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[1,wk,w1J,w3l,w08,w1K,w8,wl,w5,w6,w0,w1,w2,wp,w3,w7,wm]⟩,⟨[r2p,r00,r1K,r3,r8,r1,rc,r6,r4,rg,rv,rL,rD,rK,rA,r0,rz],[5,w1G,w1H,0x1464efb6506b6fcb18a5659112960,w3m,ww,w3n,w3o,wq,w3p,wx,wy,wz,w1I,wA,wJ,w02]⟩,⟨[r2p,rn,r1a,r8,re,r1,rc,r6,r4,r9,rv,rL,rD,r3,rA,r0,rz],[1,wl,wk,0x18c4aa25c9db58d7a216a6b01e80,wp,w8,0x36a6f41c1ab8544c535dc7b3dd80,w1d,0x4ddb30a345eb72700bf3c5e69e80,0xb9a1e4395998f11dc4aff196080,w0,w1,w2,0x36dd1f96703ccd8cfcb50821a180,w3,w7,wm]⟩,⟨[r2p,r00,r1p,r3,r1,rc,r8,r6,r4,rg,rv,rL,rD,re,rA,r0,rz],[1,w0q,w0q,0x3d7ff0661fbed0c009f0ac087180,w8,0x43ec95bb79bc5ab26dd50f817d80,0x260a4bc528df5f3dbc8dee7dbe80,w1d,w6,0x35706b792d4eea87c5891687f00,w0,w1,w2,w0p,w3,w7,wm]⟩,⟨[r2p,r1w,r8,r3,r6,r1,rc,r00,r4,rg,rv,rL,rD,rK,rA,r0,rz],[65,0x14cbbefb889c6393711ee02a00c0,0xdf618ee839e6ec33f0efdbf6c8800,0x112dfadc7fd7dfbfd5d6ca171a1f80,0x1d79952a26ee7c8e8d5b7455e20800,w1L,0x1ba0c06ea3f70e9b4d07e7b9af4800,w1M,w1N,0x159c7588b06487c0c5dc1a7f251400,w1O,w1P,w1Q,0x8d8a7c73c0a9b4aea74d4cc495700,w1R,w1S,w1T]⟩,⟨[r2p,r1k,r6,re,r1,rc,rn,r3,r4,r9,rv,rL,rD,r8,rA,r0,rz],[3,w0q,w19,w01,wd,0xa3f4dc545028fce4fa19571b9880,w1a,w3q,0xe99191e9d1c2575023db51b3db80,0x22ce5acac0ccad3594e0fd4c2180,w9,wa,wb,0x4a4dfe715d920a86e643f4105b80,wc,wf,wW]⟩,⟨[r2p,r1t,r8,r00,r3,r1,rc,r6,r4,rg,rv,rL,rD,rK,rA,r0,rz],[35,0x532efbee22718e4dc47b80a8030,0x8047d17b53b87e19998d07bc6c400,w3r,0x8b82b824e5979efea2d8f3f0f1fc0,0x1a4978216e7bb3b7af570bf2717166,0xe0072f7c3771136f5a47f099a0b00,0x10bef6331ff0d74209cc14fec7e500,0x90ee583151b3215e084132e0f7a00,0x9e31ae95cb7be422a40d7b7152200,0x145fd2a496405b3cb2bd7f01e31d5,0x34324f2f09cad9af5e6e4cf98cf5,0xb5de21ef66cbc9b576161ac58269,0x46372e621406e21ae5c32d98d0400,0x7cf374d37b36aacff97038d63b93,0x122532f7e3e780bf982f142b20c000,-0x576fcab45c34e7c7745580b9855b8]⟩,⟨[r2p,r1y,r3,rn,r6,r1,rc,re,r4,r9,rv,rL,rD,r8,rA,r0,rz],[3,w1b,w3q,wl,w1c,wd,0x6ede55d6d418e34c903c37e51880,w01,0x11ea818674dd270e88db870ea5b80,0x57e4e1483cdcc6cdfebe1c82a180,w9,wa,wb,0x7f6484eed9a2241f50211346db80,wc,wf,wW]⟩,⟨[r2p,r00,r2N,rj,r6,r1,rr,r2,r4,r9,rv,rL,rD,rx,rA,r0,rz],[1,wk,wK,wU,w06,w8,w1e,0x532efbee22718e4dc47b80a80300,w5,w6,w0,w1,w2,w5,w3,w7,wm]⟩,⟨[r2p,rx,r2,r6,r1,rr,rj,r4,r9,r00,rv,rL,rD,rn,r0B,r0,rz],[1,w5,w1U,w06,w8,w1e,wU,w5,w6,wk,w0,w1,w2,wK,w3,w7,wm]⟩,⟨[r2p,r00,r0j,rk,r6,r1,r2,re,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[1,wk,w1f,w1g,w06,w8,w1h,w1i,w5,w6,w0,w1,w2,wK,w3,w7,wm]⟩,⟨[r2p,r0j,rk,r6,r1,r2,re,ri,r4,r00,rv,rL,rD,r0r,r0B,r0,rz],[1,w1f,w1g,w06,w8,w1h,w1i,w5,w6,wk,w0,w1,w2,wK,w3,w7,wm]⟩,⟨[r2p,r2y,re,rc,r6,r1,r0S,r4,r9,rv,rL,rD,r7,rA,r0,rz],[1,wk,wp,w0O,w0P,w8,wU,w0Q,w0N,w0,w1,w2,w0p,w3,w7,wm]⟩,⟨[r2p,re,rc,r6,r1,r0S,r4,r9,r2y,rv,rL,rD,r7,r0B,r0,rz],[1,wp,w0O,w0P,w8,wU,w0Q,w0N,wk,w0,w1,w2,w0p,w3,w7,wm]⟩]
theorem Q0:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r2p,r02,r4,rc,r3,r1,ru,r1v,r8,r6,rv,rL,rD,rK,rA,r0,rz],[5,0x16fe110cd5aea4e30f3ebdc4fd0,wq,wq,0x2cd4886be26692921af8d27dc5a50,ww,0xae418009e01f21813430cb7cbea0,w3s,w3k,0x38f90e6af2947703caea1b69d7be0,wx,wy,wz,0xe94fdad1dd04515e6b5b4c4612e0,wA,wJ,w02]⟩,⟨[r2p,rn,r1x,r8,r7,r3,r1,re,r4,r9,rv,rL,rD,r6,rA,r0,rz],[1,wl,wk,w08,w1J,w3l,w8,wp,w5,w6,w0,w1,w2,w1K,w3,w7,wm]⟩,⟨[r2p,r1K,r6,r7B,r3,r1,r8,rc,r4,rg,rv,rL,rD,rK,rA,r0,rz],[5,w1H,w3o,w1G,wf,ww,w3m,w3n,wq,w3p,wx,wy,wz,w1I,wA,wJ,w02]⟩,⟨[r2p,r1a,r6,r8,r3,r1,rn,rc,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,wk,w1d,w3t,wi,w8,wl,w6,w6,w3u,w0,w1,w2,wp,w3,w7,wm]⟩,⟨[r2p,r02,r1p,r3,rr,r1,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[11,w0R,0x153c35cbcb39a3d690bed9490000,0x1b84db3ccec3608f0b02006390c00,0x35946903aa56e983079f1de92c900,0x842f9de9f10ef56fc97b34c324836,0x71499867e87b4ae266367c1309c00,0x3699fccd4d258708b8c00be4bd400,0x5b197943927098a18188115a35400,0x2d8cbca1c9384c50c0c408ad1aa00,0x6674233ba317bc29e9353cd64a2d,0x1067953aab4e61ac24fe18312c4d,0x39288e528e0588897ce2602f7221,0x1d144d5831ec17c234f26a450df00,0x27453358688d86241b31e5fa2ffb,0x5b3eb727ad3babfdf5f40da5ac000,-0x1b7ae7ef8ab18aac666403e288ff8]⟩,⟨[r2p,r1w,r8,r3,r6,r1,rc,r02,r4,rg,rv,rL,rD,rK,rA,r0,rz],[125,0x2f57023a46a4705fa60d6fc540c0,0x1db80b3207ee82683b4ee2523cd400,0x25eac765844e29bf5f312a48641f80,0x381bc7ae9b6995b6aa0462d2856c00,0x5de1d19bf84c14224da49861de4bda,0x35b466c5fe773ad4e644894b6aa400,w1M,0x2059c5f8b917fc04fd456912374600,0x2ab5419a8abe7d9fd1fe407266bc00,0x48c3f04bcf7821467e5ba106bd68b,0xba6a88836c1d9bbb75d312e8f76b,0x289870b7b93b33e1a5c9816783f77,0x165272d8ece4d0d9495cc8db6ab600,0x1be40ea610130f4547ad9ef8f670d,0x40cdff2c2df1a73e8d3a6c9a074000,-0x138461d166de184ece89f14dfb7b48]⟩,⟨[r2p,r1k,r8,rr,re,r1,r6,rn,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w0q,wT,w3v,w01,wd,w19,w1a,wr,wg,w9,wa,wb,w3w,wc,wf,wW]⟩,⟨[r2p,r1t,r8,r3,r6,r1,rc,r02,r4,rg,rv,rL,rD,rK,rA,r0,rz],[65,w3s,0x10eee6d9eacfe23411ca14613f6a00,0x131691c6d0949eefaedabf57b41fc0,0x1f198015cd9ab4561231ddd92a1700,w1L,0x1a00d582fd4ad6d3c8317e36673900,w3r,w1N,0x125c9fb1630c1831bc2f477894f600,w1O,w1P,w1Q,0xb62b49716889d08dc54814821d380,w1R,w1S,w1T]⟩,⟨[r2p,r1y,r8,rr,r6,r1,rn,re,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w1b,wT,w3x,w1c,wd,wl,w01,wr,wg,w9,wa,wb,w3y,wc,wf,wW]⟩,⟨[r2p,r0t,rk,rr,r1,rx,rj,r4,r9,r02,rv,rL,rD,rn,r0B,r0,rz],[25,w0r,w1V,w1W,w09,w1X,w1Y,w0s,w0a,w0t,w0b,w0c,w0d,w0u,w0e,w0f,w1j]⟩,⟨[r2p,r02,r2,r0w,rc,r1,r0j,r1v,rg,r4,rv,rL,rD,r0r,rA,r0,rz],[5,w3z,0x2d3e199d0b0ef0bd3ec8c56bc2700,0x1b73ad9fd5989a1fff9d95875ff00,w3A,ww,0x4760d53165994bba11a62dd90ee80,w3B,0x4b2ee8cecccc97b846846ff15ef00,wq,wx,wy,wz,0x362b5416877d57bb7da56182ab500,wA,wJ,w02]⟩,⟨[r2p,r02,r1K,r0j,rk,r1,r2,r3,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[5,w3C,w3D,0x78f7759b52d20d4f3150200320b00,0x6326ec23af158ae9b1f003e60b400,ww,w3E,0x278cc2224657c966a8364d36350c0,w0g,wq,wx,wy,wz,0x3012ea135db1f399fa4ddec1f0f80,wA,wJ,w02]⟩,⟨[r2p,r02,r1p,rk,r0j,r1,r2,re,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[5,w3z,w3B,w3A,w3F,ww,w3E,0x28db21fe6195a8001fc90dcd38680,w0g,wq,wx,wy,wz,w3G,wA,wJ,w02]⟩,⟨[r2p,r1w,r0j,rk,re,r1,r2,r02,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[5,0xb2554230a987c950d6cd1d5720,w3F,0x3abb3f6eabe9d7c764ad364b294c0,0x286bacb5032bb3224d42cd9ae1f40,ww,0x888ec69816b1440e234845c7b9880,w3C,w0g,wq,wx,wy,wz,w3G,wA,wJ,w02]⟩,⟨[r2p,r1t,r0j,rk,re,r1,r2,r02,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[65,w3D,0x61f577972c7b3329fa2c69dcc9b800,0x302e9027dffe937db17b60528d6900,0x20610fb51e42ed602f17a2d85bbb00,w1L,0x6fa91ff2cbdc3533f2c4e104133b00,0x7a613a7a238622909ba4f5309f00,0x21a50b5497899575d433b4f4397c00,w1N,w1O,w1P,w1Q,0x26e5923438b8da19ec6ceceab35e00,w1R,w1S,w1T]⟩,⟨[r2p,r0t,rk,r2,r1,r0j,re,ri,r4,r02,rv,rL,rD,r0r,r0B,r0,rz],[25,w0r,w1Z,w20,w09,w21,w22,w0s,w0a,w0t,w0b,w0c,w0d,w0u,w0e,w0f,w1j]⟩,⟨[r2p,r09,r4,rc,ru,r1,rK,r1v,r8,r3,rv,rL,rD,r6,rA,r0,rz],[15,w3H,wv,wv,0x1dfa820258fb5ef59dffcbea4e180,wC,w3I,w23,0x3ea3a870246bb5da1ac82c3c3b900,0x818d0399e54b324988a3fcb3fe940,wD,wE,wF,0xaa053e965764929a8225ded3d5580,wG,wV,w1E]⟩,⟨[r2p,rn,r1x,rk,r7,r3,r1,r8,r4,r9,rv,rL,rD,r6,rA,r0,rz],[1,wl,wk,wp,w1J,0xd103133e5d6b77b92b1beb718100,w8,w08,w5,w6,w0,w1,w2,w1K,w3,w7,wm]⟩,⟨[r2p,r09,r1K,r8,r3,r1,rc,r6,r4,rg,rv,rL,rD,rK,rA,r0,rz],[15,w3H,w23,0x47534e11aca2d293c18a1f2bc5300,0x41ac6e7772fe6b95a2ea71c3b12c0,wC,0x60031459ce9e2ce69467f96669700,0x72d44f156d4ee8a0432e46d311900,wv,0x43cc264032a2cf7c8f737e0bfea00,wD,wE,wF,w3I,wG,wV,w1E]⟩,⟨[r2p,r1a,r3,r8,rn,r1,rc,r6,r4,r7,rv,rL,rD,re,rA,r0,rz],[1,wk,wi,w3t,wl,w8,w6,w1d,w6,w3u,w0,w1,w2,wp,w3,w7,wm]⟩,⟨[r2p,r09,r1p,r3,rr,r1,r6,r8,r4,r9,rv,rL,rD,re,rA,r0,rz],[5,0x3fb4a16361aceb83b23c8bdb000,0x94a578928e937addf537f0ff000,0xdc0bc4294b58c7d8036462e5a400,0x11914e8a59ee2cb01305830f62700,ww,0x35c1af5ec298ba66dbb2ea746e400,0x18d1a174976e261b3cb4627f3ec00,w0g,wq,wx,wy,wz,0xf7aea579e291786c54e282e13100,wA,wJ,w02]⟩,⟨[r2p,r1w,r6,r3,r8,r1,rc,r09,r4,rg,rv,rL,rD,rK,rA,r0,rz],[95,w23,0x2acaae6c612c09229bafeb9433ba00,0x1b8c6121021304bf9a83fa2fbf1f80,0x199248b03a3d406853099be1fad400,0x4759b3c875069ea96e3569920f585e,0x28aa939a513724b819a638828cf600,w1M,0x189625d1826e635ff3afa1c62a0200,0x2028db919d9182b04bed2d78c5e800,0x374d3bbebc6589ede526eb051f4f9,0x8dad2011f60205b76e06d0ee7e99,0x1eda412f784bb6ca365176d3cab1d,0x1261f6480bd0cbf00a4ccfb6b6a300,0x15327188729dd867da50c07fc588f,0x314065c56a98efbee636a4750fc000,-0xed5401a067fd508b173138d2fc418]⟩,⟨[r2p,r1k,r8,r3,rr,r1,r6,rn,r4,r9,rv,rL,rD,re,rA,r0,rz],[3,w0q,wT,w3w,w3v,wd,w19,w1a,wr,wg,w9,wa,wb,w01,wc,wf,wW]⟩,⟨[r2p,r1t,r6,r3,r8,r1,rc,r09,r4,rg,rv,rL,rD,rK,rA,r0,rz],[25,0x4422c135cf40d3f3172c4fef418,0xbf61d923b62e2e606ff7cb5fc7f00,0x6f3af5247bb8637e64213a5b0cfe0,0x76e02cc81fba09a0ed3b8948f3500,w09,0xa00521eb0307a02af757f50005100,0xf4217347fa3810832f32b10aee0,w0a,0x70feea6aff0f59cf99c07cbea8600,w0b,w0c,w0d,0x4d6693b616cd75a1da86c8e65f500,w0e,w0f,-0x3e746c37af9380fc2e86375ff18a8]⟩,⟨[r2p,r1y,r8,re,rr,r1,r6,rn,r4,r9,rv,rL,rD,r3,rA,r0,rz],[3,w1b,wT,w01,w3x,wd,w1c,wl,wr,wg,w9,wa,wb,w3y,wc,wf,wW]⟩,⟨[r2p,r0t,rk,rr,r1,rx,rj,r4,r9,r09,rv,rL,rD,rn,r0B,r0,rz],[15,w0h,w24,w25,wC,w26,w27,w0i,wv,w0j,wD,wE,wF,w0k,wG,wV,w0S]⟩,⟨[r2p,r09,r0t,rk,r2,r1,r0j,re,ri,r4,rv,rL,rD,r0r,rA,r0,rz],[15,w0j,w0h,w1k,w1l,wC,w1m,w1n,w0i,wv,wD,wE,wF,w0k,wG,wV,w0S]⟩,⟨[r2p,r0t,rk,r2,r1,r0j,re,ri,r4,r09,rv,rL,rD,r0r,r0B,r0,rz],[15,w0h,w1k,w1l,wC,w1m,w1n,w0i,wv,w0j,wD,wE,wF,w0k,wG,wV,w0S]⟩,⟨[r2p,r8,r7,r12,r2P,r1,r6,re,rb,r0t,rv,rL,r19,rc,rA,r0,rz],[3,wl,w3J,w3K,w3L,wd,w3M,w3N,wg,w4,w9,wa,wb,wg,wc,ws,w3O]⟩,⟨[r2p,r8,r7,r12,r2P,r1,r6,re,rb,r0t,rv,rL,r19,rc,r0B,r0,rz],[3,wl,w3J,w3K,w3L,wd,w3M,w3N,wg,w4,w9,wa,wb,wg,wc,ws,w3O]⟩,⟨[r2p,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r3,r01,rv,r38,r0l,r0y,r1L],[3,wM,wN,wj,wO,wP,wd,wf,wQ,wR,wS,wj,w9,wa,wb,wc,w04]⟩,⟨[r2p,r14,ru,rb,r12,r01,r1,r3n,r6,r0I,r8,rv,r38,r0l,r3,r0y,r1L],[3,wM,wN,wf,wO,wj,wd,wR,wQ,wP,wj,w9,wa,wb,wS,wc,w04]⟩]
theorem Q1:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r2p,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,r38,r0l,rr,r0y,r0,r1L],[3,w4,w05,w10,wT,w11,wd,w00,wr,wg,w9,wa,wb,w12,wc,wf,w0o]⟩,⟨[r2p,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[3,w4,w16,w14,w13,w15,wd,w00,wr,wg,w9,wa,wb,w05,wc,wf,w0o]⟩,⟨[r2p,r2x,r6,r3,re,r1,ru,rn,r4,r9,rv,r38,r0l,r8,r0y,r0,r1L],[1,wk,w17,w1F,wp,w8,w18,wl,w5,w6,w0,w1,w2,w08,w3,w7,wm]⟩,⟨[r2p,r00,rx,r2,r6,r1,rr,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[1,wk,w5,w1U,w06,w8,w1e,wU,w5,w6,w0,w1,w2,wK,w3,w7,wm]⟩,⟨[r2p,r00,r0j,rk,r6,r1,r2,re,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[1,wk,w1f,w1g,w06,w8,w1h,w1i,w5,w6,w0,w1,w2,wK,w3,w7,wm]⟩,⟨[r2p,r2y,re,rc,r6,r1,r0S,r4,r9,rv,r38,r0l,r7,r0y,r0,r1L],[1,wk,wp,w0O,w0P,w8,wU,w0Q,w0N,w0,w1,w2,w0p,w3,w7,wm]⟩,⟨[r2p,r02,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[25,w0t,w0r,w1V,w1W,w09,w1X,w1Y,w0s,w0a,w0b,w0c,w0d,w0u,w0e,w0f,w1j]⟩,⟨[r2p,r02,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[25,w0t,w0r,w1Z,w20,w09,w21,w22,w0s,w0a,w0b,w0c,w0d,w0u,w0e,w0f,w1j]⟩,⟨[r2p,r09,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r38,r0l,rn,r0y,r0,r1L],[15,w0j,w0h,w24,w25,wC,w26,w27,w0i,wv,wD,wE,wF,w0k,wG,wV,w0S]⟩,⟨[r2p,r09,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r38,r0l,r0r,r0y,r0,r1L],[15,w0j,w0h,w1k,w1l,wC,w1m,w1n,w0i,wv,wD,wE,wF,w0k,wG,wV,w0S]⟩,⟨[r2p,r14,ru,r8,r12,r0I,r1,rb,r3n,r3,r01,rv,r2V,r0l,r0y,r6,r1Z],[3,wM,wN,wj,wO,wP,wd,wf,wR,wS,wj,w9,wa,wb,wc,wQ,w3P]⟩,⟨[r2p,r14,ru,r0I,r12,r3,r1,r3n,r6,r8,r01,rv,r2V,r0l,rb,r0y,r1Z],[3,wM,wN,wP,wO,wS,wd,wR,wQ,wj,wj,w9,wa,wb,wf,wc,w3P]⟩,⟨[r2p,r0t,rn,rk,rx,rj,r1,r1H,r4,r9,rv,r2V,r0l,rr,r0y,r0,r1Z],[3,w4,w05,w10,wT,w11,wd,w00,wr,wg,w9,wa,wb,w12,wc,wf,w3Q]⟩,⟨[r2p,r0t,r2,rk,r0j,re,r1,r1H,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[3,w4,w16,w14,w13,w15,wd,w00,wr,wg,w9,wa,wb,w05,wc,wf,w3Q]⟩,⟨[r2p,r2x,r6,r3,re,r1,ru,rn,r4,r9,rv,r2V,r0l,r8,r0y,r0,r1Z],[1,wk,w17,w1F,wp,w8,w18,wl,w5,w6,w0,w1,w2,w08,w3,w7,w1o]⟩,⟨[r2p,r00,rx,r2,r6,r1,rr,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[1,wk,w5,w1U,w06,w8,w1e,wU,w5,w6,w0,w1,w2,wK,w3,w7,w1o]⟩,⟨[r2p,r00,r0j,rk,r6,r1,r2,re,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[1,wk,w1f,w1g,w06,w8,w1h,w1i,w5,w6,w0,w1,w2,wK,w3,w7,w1o]⟩,⟨[r2p,r2y,re,rc,r6,r1,r0S,r4,r9,rv,r2V,r0l,r7,r0y,r0,r1Z],[1,wk,wp,w0O,w0P,w8,wU,w0Q,w0N,w0,w1,w2,w0p,w3,w7,w1o]⟩,⟨[r2p,r02,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[25,w0t,w0r,w1V,w1W,w09,w1X,w1Y,w0s,w0a,w0b,w0c,w0d,w0u,w0e,w0f,w3R]⟩,⟨[r2p,r02,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[25,w0t,w0r,w1Z,w20,w09,w21,w22,w0s,w0a,w0b,w0c,w0d,w0u,w0e,w0f,w3R]⟩,⟨[r2p,r09,r0t,rk,rr,r1,rx,rj,r4,r9,rv,r2V,r0l,rn,r0y,r0,r1Z],[15,w0j,w0h,w24,w25,wC,w26,w27,w0i,wv,wD,wE,wF,w0k,wG,wV,w3S]⟩,⟨[r2p,r09,r0t,rk,r2,r1,r0j,re,ri,r4,rv,r2V,r0l,r0r,r0y,r0,r1Z],[15,w0j,w0h,w1k,w1l,wC,w1m,w1n,w0i,wv,wD,wE,wF,w0k,wG,wV,w3S]⟩,⟨[r3i,r2,r1c,rf,rj,r1,r0b,r5,rb,rG,r7D,r6l,ri,r0G,r0,r0v],[1,0x1a2bf5fd12f2834bc99a7ae193f00,w5,0x199acf4b1fe7bea9d2670e582f800,w3T,w8,wn,w4,w6,w0,w1,w2,w3U,w3,wi,0xa8e1a81a6f0e20ca5aa697be51cf]⟩,⟨[r3i,rd,r6Y,rf,r2,r1,ra,r1c,r5,ri,rb,rG,r7D,r17,r3,r0G,r0,r0v],[1,we,w3V,w0v,w0w,w8,we,w0x,w4,w5,w6,w0,w1,w2,we,w3,wi,w0T]⟩,⟨[r3i,rd,rz,r2,r1,ra,rf,r1c,r5,ri,rb,rG,r4P,r17,r3,r0G,r0,r0v],[1,we,w0U,w0w,w8,we,w0v,w0x,w4,w5,w6,w0,w1,w2,we,w3,wi,w0T]⟩,⟨[r3i,r5,rd,rf,r67,r1,ra,r3,rY,r2,rb,rh,r9k,r17,r0d,r0G,r0,reb],[1,w4,we,w0V,w0x,wh,we,w0n,wh,0x1d43095cc2055df312f32687cf300,w6,w0,w1,w2,w5,w3,wi,w3V]⟩,⟨[r3i,r2z,rq,r3,rr,r1,r2,r5,ry,r7t,rY,r7P,r9l,r1n,r0,r62],[1,wn,w3W,wH,wB,wh,0x9126b1f30ac4a1f7336c8964700,w4,w6,w3,wh,w2,w0,w5,w7,w1]⟩,⟨[r3i,rd,rq,ri,r1,ra,r2,rf,r5,r0w,ry,r7t,rY,r7P,r9l,r0Z,r0,r62],[1,we,w0y,wX,wh,we,0x16e7a4f44269138e31ee4566e1300,wH,w4,w1p,w6,w3,wh,w2,w0,w0x,w7,w1]⟩,⟨[r3i,r2z,rq,r3,rN,r2,r1,rg,rf,r5,rb,r7t,rY,r7P,r9l,r0Z,r62],[1,wn,w3W,w3U,wi,0x1465bc52afa8ad371ac9d3b766b00,wh,w0l,w3T,w4,w7,w3,wh,w2,w0,w5,w1]⟩,⟨[r3i,rn0,rY,rd,r3,r1,ra,r4l,ri,r2,r0I,ry,rG,r0l,r0y,r5,r07,r0],[1,w0x,wh,we,w28,wh,we,w0U,w0V,wt,we,w3X,w0,w1,w2,w4,w3,w7]⟩,⟨[r3i,r8A,rb,rf,rd,riG,r1,rN,r7,rg,r5,rG,r0l,r0y,ra,r07,rY,r4l],[1,w29,w7,w2a,w07,w2b,wh,wi,w2c,w0l,w4,w0,w1,w2,w07,w3,wh,w2d]⟩,⟨[r3i,rN,r8A,r2,r4l,r1,rr,r5,rb,rg,r3,rG,r0l,r0y,riH,r07,rY],[1,wi,w5,wu,w0W,wh,wB,w4,w7,w0l,w1q,w0,w1,w2,wn,w3,wh]⟩]
theorem Q2:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r3i,r2,r5,rd,rU,rY,r1,ra,rr,rg0,rf1,ry,rh,rD,rA,r0G,r0,r5s],[1,wt,w4,we,wX,wh,wh,we,w0V,wH,w28,w6,w0,w1,w2,w3,w7,w0U]⟩,⟨[r3i,ra,r5,rU,rbJ,r1,rd,rf,rY,r8K,ry,rh,rD,rA,r7,r0G,r0,r5s],[1,w07,w4,wX,w2b,wh,w07,w2a,wh,w29,w6,w0,w1,w2,w2c,w3,w7,w2d]⟩,⟨[r3i,rY,r8K,r5,rU,r2,r1,rr,r3,ry,rh,rD,rA,rcW,r0G,r0,r5s],[1,wh,w5,w4,wX,wu,wh,wB,w1q,w6,w0,w1,w2,wn,w3,w7,w0W]⟩,⟨[r3i,rd,rY,r8p,r7,rbJ,r5,r1,ra,r8K,ri,ry,rh,rD,rA,r0G,r0,r5s],[3,wu,w0z,0x51a2fd6f3a79c3e71c29b725afb00,0x17d8b0a2ddc0580d9700c737d6400,w3Y,wo,w0z,wu,0x2777e98c2e7d8c65bdd8771a30b00,w2e,wg,w9,wa,wb,wc,wf,-0x1d7b5271f2f3e762fb342716ff78]⟩,⟨[r3i,r2,r5,rg,rd,rb,r1,ra,rr,rg0,rN,rf1,rh,rD,rA,r0G,rY,r5s],[1,wt,w4,w0l,we,w7,wh,we,w0V,wH,wi,w28,w0,w1,w2,w3,wh,w0U]⟩,⟨[r3i,ra,r5,rg,rbJ,r1,rd,rf,rb,rN,r8K,rh,rD,rA,r7,r0G,rY,r5s],[1,w07,w4,w0l,w2b,wh,w07,w2a,w7,wi,w29,w0,w1,w2,w2c,w3,wh,w2d]⟩,⟨[r3i,rY,r8K,r5,rg,r2,r1,rr,rb,rN,r3,rh,rD,rA,rcW,r0G,r5s],[1,wh,w5,w4,w0l,wu,wh,wB,w7,wi,w1q,w0,w1,w2,wn,w3,w0W]⟩,⟨[r3i,rf,r5,r7,rcl,r1,ra,rY,r7S,rd,rU,ry,rG,r19,r0B,r2R,r0,r42],[3,w0m,wo,w1r,w1s,w0z,wI,w0z,w3Z,wI,w2e,wg,w9,wa,wb,wc,wf,w40]⟩,⟨[r3i,r3,r2,r7S,rU,r1,rr,rY,r5,rcm,ry,rG,r19,r0B,r2R,r0,r42],[1,wH,wu,w5,wX,wh,wB,wh,w4,wn,w6,w0,w1,w2,w3,w7,w0W]⟩,⟨[r3i,rkV,r0I,rd,ri,r1,rY,r2,r3,ra,ry,rG,r19,r0B,r5,r2R,r0,r42],[1,w0x,we,we,w0V,wh,wh,wt,wH,we,w3X,w0,w1,w2,w4,w3,w7,w0U]⟩,⟨[r3i,rf,rN,rb,rcl,r1,ra,rY,r7S,rd,rg,r5,rG,r19,r0B,r2R,r7,r42],[3,w0m,ws,wf,w1s,w0z,wI,w0z,w3Z,wI,w41,wo,w9,wa,wb,wc,w1r,w40]⟩,⟨[r3i,rb,r2,r7S,rcm,r1,rr,rY,rN,rg,r5,rG,r19,r0B,r2R,r3,r42],[1,w7,wu,w5,wn,wh,wB,wh,wi,w0l,w4,w0,w1,w2,w3,wH,w0W]⟩]
theorem Q7:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r3i,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,rG,r7D,r6l,r0G,r0,r0v],[5,0x2b282bb6232a8b0b74662a248900,wY,wY,wL,w2f,ww,wL,w2g,wY,wl,wq,w0A,wx,wy,wz,wA,w2h,w0X]⟩,⟨[r3i,rd,r2i,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r7D,r17,r0G,r0,r0v],[5,wL,0x452355217afe8349f2fb9bae770f,wY,w2g,w2f,ww,wL,wY,wY,wl,wq,w0A,wx,wy,wz,wA,w2h,w0X]⟩,⟨[r3i,rd,rz,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rG,r4P,r17,r0G,r0,r0v],[5,wL,w2i,wY,w2g,w2f,ww,wL,wY,wY,wl,wq,w0A,wx,wy,wz,wA,w2h,w0X]⟩,⟨[r3i,r1q,r0q,rf,r67,r1,ri,rY,r2,rp,rb,rG,r9k,r17,r0d,r0G,r0,r1Z],[1,w1t,w4,w2j,w2k,wh,w2l,wh,w2m,w4,w6,w0,w1,w2,w2n,w3,wi,0x1c84c6139466923183ea8c319efd]⟩,⟨[r3i,r1q,r0q,rf,ri,r67,r1,rb,rY,rp,r2,rG,r2Q,r17,r0d,r0G,r0,rbc],[1,w1t,w4,w2j,w2l,w2k,wh,w6,wh,w4,w2m,w0,w1,w2,w2n,w3,wi,w42]⟩,⟨[r3i,r1q,r0q,rf,ri,r67,r1,rp,rY,r2,rb,rG,r4P,r17,r0d,r0G,r0,r3W],[1,w1t,w4,w2j,w2l,w2k,wh,w4,wh,w2m,w6,w0,w1,w2,w2n,w3,wi,w42]⟩,⟨[r3i,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rf2,rbF,r0y,r79,r3,r0G,r0,r0v],[1,we,w0y,w0w,w1u,w8,we,w0v,w4,w5,w6,w43,w1,w2,w0,we,w3,wi,w0T]⟩,⟨[r3i,rd,rq,r2,r1,ra,rf,r5,ri,rb,r9m,rf3,r0v,r0B,rT,r3,r07,r0,r9A],[1,we,w0y,w0w,w8,we,w0v,w4,w5,w6,w1,w1u,w0T,w2,w1u,we,w3,wi,w0]⟩,⟨[r3i,rd,rq,r2,red,r1,ra,rf,r5,ri,rb,r0v,rT,r0B,r79,r3,r07,r0,r62],[1,we,w0y,w0w,w43,w8,we,w0v,w4,w5,w6,w0T,w1u,w2,w0,we,w3,wi,w1]⟩,⟨[r3i,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0v,rm,r5,rh,rhf,r17,r07,r0,r1L],[3,0x29f3cc1b83526b377c7bb4a5a0b80,0x50d488e380d9ab75ea9f8b1262800,wg,w5,w0m,wI,wd,wI,w07,0x237fc73fb866da857fdede77c686d,-0x1ac322c143e8cf73194f1b8f02d80,wo,w9,wa,wb,wc,ws,w1v]⟩,⟨[r3i,rhk,rm,rf,ra,rd,r1,rX,rp,r0v,r5,r7,ry,rG,r0l,r0y,r07,r0,r4l],[3,0x1f76d914a27dd0699d5cc77c388a0,-0x254015c824bd6a40f86e08b86b060,0xab43ace697e6717c0f4788f46760,w44,w44,wd,0x14afd13038a8f1696c83d7051b860,wX,0x3879ad4d7a1010213e1cb8ca96e2d,wo,0xfb205ff5113ac4096bc27ca30fe0,wg,w9,wa,wb,wc,wf,0x693f60f0be03e2d68fe8b060f958]⟩,⟨[r3i,r8A,rm,r2,r3G,r0z,r4l,r5,rf,ry,r3,rG,r0l,r0y,rU,r07,r0,rY],[1,wL,wn,0x2abc3a94ff06fc235584ac94e3700,wn,0x58a493e8170155e7761861cf01cf,w45,w4,wB,w6,wn,w0,w1,w2,wX,w3,w7,w8]⟩,⟨[r3i,r4l,r9s,rd,rf,r1,ra,rm,r0v,r5,rU,ry,rG,r0l,r0y,r3,r07,r0,r2],[5,w2i,wY,wL,0x3d3d411c8ad116b0015fe36e49000,ww,wL,w1p,w0X,wl,w46,wq,wx,wy,wz,0x90a8ab333d345d2467cdca4e0000,wA,wJ,0x4add0d83d2d1909cb27a8ca661700]⟩,⟨[r3i,r0v,rm,rn1,r3w,ri,r1,ra,r4l,rd,rf,r7,ry,rG,r0l,r0y,r5,r07,r0],[1,w47,w48,w49,0xc6ab1ed619478c052cf583d79020,wX,w8,w1w,w4a,w1w,w4b,0x10462fba631434a53a302e659aaa0,w6,w0,w1,w2,w4,w3,w7]⟩,⟨[r3i,rN,rm,rb,ra,rd,r1,rX,rg,r0v,r5,rf,rhk,rG,r0l,r0y,r07,rp,r4l],[1,wi,w48,w7,w1w,w1w,w8,0xc209d0fd894348e011554efc42c0,0xe50407e5b15bbf0a58f1f6d7020,w47,w4,w4b,w49,w0,w1,w2,w3,0x4a14dd8900443251ba034db4d60,w4a]⟩,⟨[r3i,rm,r0q,r8K,ri,r2,r0z,r0w,rf,rY,ry,rh,rD,rA,r28,r0G,r0,r5s],[1,w1t,w4,w4c,wX,0x2d310bd78a8fd09e7db781cba8b00,0xd80dd6aeda5b2ceeda91798501cf,-0x1d4e3fe92e0d38aea239782970c00,0x28dab33df4a0e4d7ffdac67dcb400,w8,w6,w0,w1,w2,0x96c92e96a37be3d8fb17482b9400,w3,w7,-0x180b6ed5089703311cbc859892e8]⟩,⟨[r3i,r1C,rpF,rcW,rm,r2,rY,r1,rts,rr,ri,r5s,rh,rD,rA,rb,r0G,ry],[1,w4,w2o,w4d,wl,wu,w4e,w4f,0xfb7102a4534934d3814a8fd89000,w4g,w4h,w4i,w0,w1,w2,w7,w3,w4j]⟩,⟨[r3i,r1C,r2,rm,rtt,rf,r1,r3,rY,ri,rb,rh,rD,rA,rcW,r0G,ry,r5s],[1,w4,0x22228a297f2820bc3fe20c5cf3f00,wl,wj,w4g,w4f,0x12ac28d30b48485a38310140e400,w4e,w4h,w7,w0,w1,w2,w4d,w3,w4j,w4i]⟩,⟨[r3i,r7,rd,rcn,rX,rm,r1,ra,r5,r0v,rf,rp,ry,rG,r19,r0B,r2R,r0,r42],[3,0x591cab2f76e3e7e1b094a3ec0a400,wI,w1x,0x3426aa44db26c1d309e09e8154100,w2p,wd,wI,wo,w2q,w0m,wX,wg,w9,wa,wb,wc,wf,w1v]⟩,⟨[r3i,rf,rm,r2,rd,r28,r5,r1,r0w,ra,r0v,rU,ry,rG,r19,r0B,r2R,r0,r42],[5,0x4647cbcfbea45c8247dcc01329000,w1p,w1x,wL,w1p,wl,ww,-0x90a8ab333d345d2467cdca4e0000,wL,w0X,w46,wq,wx,wy,wz,wA,wJ,w2i]⟩,⟨[r3i,rm,rd,r3w,r7,r1,rkW,rf,r0v,ra,r0d,ry,rG,r19,r0B,r5,r2R,r0,r42],[3,w2p,wI,w1s,w1r,wd,w1x,w0m,w2q,wI,w2e,wg,w9,wa,wb,wo,wc,wf,w1v]⟩,⟨[r3i,r7,rd,rb,rX,rm,r1,ra,r5,r0v,rN,rg,rf,rG,r19,r0B,r2R,rcn,r42],[3,w1r,wI,wf,w1s,w2p,wd,wI,wo,w2q,ws,w41,w0m,w9,wa,wb,wc,w1x,w1v]⟩,⟨[r3i,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rh,r2Q,r1d,r07,r2,r2a],[21,w2r,w2s,w2t,w2u,w2v,w2w,w2x,w2y,w0B,w2z,w0B,w2A,w2B,w2C,w2D,w2E,-0x574d0eae90bd8243b1ac69b7e0d08]⟩,⟨[r3i,r13,rp,re,r1Q,rE,r1,r0v,rj,r4,rg,rh,r2Q,r1d,rcX,r07,r0,r2a],[3,w0R,0x4ac1536a2e86a2b02411e1fd71080,0x994d45be971cc5298909e198cf80,w00,0xad95d2010d5dc2637556c9f1f180,wd,0x195ef63d73ecac382a9659d63d36d,0x519a0824e55f8141f477429d84b80,wg,0xc76b935aa97532cd1a565b6b5bd80,w9,wa,wb,0x616359b9c9ce091255f90e152b100,wc,wf,wW]⟩,⟨[r3i,r13,rm,rr,rhl,rf,r0z,r1Q,rY,r4,r9,rh,r2Q,r1d,r6M,r07,r0,r2a],[31,w07,0x2278389459db4d1f7b96c62c3a2b80,0x2249d04cc1b546913ae4c744698a00,0x1aacd6dbe54d3ab2b897942b5a300,0x142dd40dd8708120899980ca6fd600,0x394c3f9d8dc1a615d911f86d163711,0x16eb584b0930313ae77e847ae13c80,0x174863164be9e8523c3727d6bc3fde,0x100bc2732cb3d510cf8ae025b50400,0x805e1399659ea8867c57012da8200,0x120bba91c6e88b5304b677ce78b39,0x2e3b3030fa0b70597f86442d7cd9,0xa11533ffed556983773826572a5d,0xfdd5a2b948dce828ed8e13de46280,0x6eabbf3ef81a7a08a9bb2b06e44f,0x101251b6fd0edfbfa40c70f2ffc000,-0xd2d1d7345e767dc08cf87b6e73918]⟩,⟨[r3i,rm,r3,rr,r6M,r1,rY,rhm,r2,r4,r9,rh,r2Q,r1d,r1Q,r07,r0,r2a],[1,w4k,w1q,wB,0xb2b3f2127af27761d5d6c6ebe600,0x3bf06be1d9c0b6376f210d3d231,0xbc863c0a86d6cdf95106f6197a31,w4,wu,w5,w6,w0,w1,w2,w4k,w3,w7,w45]⟩,⟨[r3i,r13,rm,rH,r0w,r2,r0z,rf,rY,ri,r4,rh,r2Q,r1d,r28,r07,r0,r2a],[3,w0R,w2F,w4c,-0x588aecc286a22ce2b6d636d4c1400,0x26aaf076e8ec13d93aeedcba7d100,w2G,w0m,wd,wr,wg,w9,wa,wb,w2H,wc,wf,wW]⟩,⟨[r3i,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rh,r2Q,r1d,rm,r07,r0,r2a],[9,w2I,w2J,w2K,w2L,w2M,w2N,w2O,w2P,w2Q,w2R,w2S,wZ,w2T,w2U,w2V,w2W,-0x167bd509ce9142ea253a8ed09ea28]⟩,⟨[r3i,r0K,r2,rY,rm,rE,r0L,r0z,r3,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[1,w4,w0C,w8,w0D,w0E,wj,w0F,w0G,w5,w6,w0,w1,w2,wB,w3,w7,w4l]⟩,⟨[r3i,r0K,r3,r2,r0L,rm,r0z,rY,rE,r4,r9,rh,r2Q,r1d,rf,r07,r0,r2a],[1,w4,w0G,w0C,wj,w0D,w0F,w8,w0E,w5,w6,w0,w1,w2,wB,w3,w7,w4l]⟩,⟨[r3i,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rG,r6F,r17,r0G,r2,r3W],[21,w2r,w2s,w2t,w2u,w2v,w2w,w2x,w2y,w0B,w2z,w0B,w2A,w2B,w2C,w2D,w2E,w4m]⟩,⟨[r3i,r13,rm,r2,r1Q,r3,r0z,rY,rf,r4,r9,rG,r6F,r17,rH,r0G,r0,r3W],[3,w0R,w2F,w4n,w2H,w4o,w2G,wd,w4p,wr,wg,w9,wa,wb,w2o,wc,wf,w4q]⟩]
theorem Q3:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r3i,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rG,r6F,r17,rm,r0G,r0,r3W],[9,w2I,w2J,w2K,w2L,w2M,w2N,w2O,w2P,w2Q,w2R,w2S,wZ,w2T,w2U,w2V,w2W,w4r]⟩,⟨[r3i,r0K,r2,r3,rm,rE,r0z,r0L,rY,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[1,w4,w0C,w0G,w0D,w0E,w0F,wj,w8,w5,w6,w0,w1,w2,wB,w3,w7,w1y]⟩,⟨[r3i,r0K,r2,rY,r0L,r3,r0z,rm,rE,r4,r9,rG,r6F,r17,rf,r0G,r0,r3W],[1,w4,w0C,w8,wj,w0G,w0F,w0D,w0E,w5,w6,w0,w1,w2,wB,w3,w7,w1y]⟩,⟨[r3i,r1C,rY,r3,rf,rm,r0z,rb,r6c,rH,rE,rp,rG,r4P,r17,r0G,r2,r4T],[21,w2r,w2s,w2z,w2u,w2t,w2w,w2v,w2y,w0B,w2x,w0B,w2A,w2B,w2C,w2D,w2E,w4m]⟩,⟨[r3i,r13,rm,rf,r1Q,r3,r0z,rY,r2,rH,r4,r9,rG,r4P,r17,r0G,r0,r4T],[3,w0R,w2F,w4p,w2H,w4o,w2G,wd,w4n,w2o,wr,wg,w9,wa,wb,wc,wf,w4q]⟩,⟨[r3i,r29,r2,rY,rX,r0z,rE,r40,rr,r4,r9,rG,r4P,r17,rm,r0G,r0,r4T],[9,w2I,w2N,w2J,w2K,w2M,w2L,w2O,w2P,w2Q,w2R,w2S,wZ,w2T,w2U,w2V,w2W,w4r]⟩,⟨[r3i,r0K,rE,r3,rm,r0L,r0z,r2,rY,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[1,w4,w0E,w0G,w0D,wj,w0F,w0C,w8,w5,w6,w0,w1,w2,wB,w3,w7,w1y]⟩,⟨[r3i,r0K,r2,rY,r0L,r3,r0z,rm,rE,r4,r9,rG,r4P,r17,rf,r0G,r0,r4T],[1,w4,w0C,w8,wj,w0G,w0F,w0D,w0E,w5,w6,w0,w1,w2,wB,w3,w7,w1y]⟩,⟨[r3i,rp,rm,r3,r0f,rH,rf,ra,r2,rd,r5,rb,rg,rG,rD,rA,r07,r0,r5a],[1,w1z,w4s,w4t,-0xc04542c8a472d95cc7f906ed4c62,w4u,w1z,w1A,wt,w1A,w4,w6,w4v,w0,w1,w2,w3,wi,-0xc27e12707f740c6e721c6fdc25b1]⟩,⟨[r3i,rp,r1Y,r3,rH,rf,rm,ra,r2,rd,r5,rb,rg,rG,rD,rA,r07,r0,r7Q],[3,w4w,w8,0x20f28149e7beb8875cfe41e1fb0c0,0xb70412b46c189c97edc3795766f0,w4w,-0x9389299243d7efa0152fe2983f40,w4x,w3Y,w4x,wo,wg,0x2d150e78a99c7aab219afef949c0,w9,wa,wb,wc,ws,-0x18734f488d9e94bee8e5c48a724b1]⟩,⟨[r3i,rp,rm,r3,rH,raa,rf,ra,r2,rd,r5,rb,rg,rG,rD,rA,r07,r0,rbG],[1,w1z,w4s,w4t,w4u,w8,w1z,w1A,wt,w1A,w4,w6,w4v,w0,w1,w2,w3,wi,0x238cfa7db013311aa2368eed94f]⟩]
theorem Q8:WidePrice73.allOkay73 18 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r3i,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rf4,rbF,r0y,r7E,r0G,r0,r0v],[15,w2X,w2Y,w0H,w0A,w1B,wC,w0H,w2Z,w30,wK,w0g,wv,w4y,wE,wF,wD,wG,w31,w32]⟩,⟨[r3i,rq,r3,rd,rX,r1,ra,rf,r2,r5,rp,rb,r9m,rf5,r0v,r0B,r10,r07,r0,r9A],[15,w2X,w2Y,w0H,w0A,wC,w0H,w2Z,w30,wK,w0g,wv,wE,w1B,w32,wF,w1B,wG,w31,wD]⟩,⟨[r3i,rq,r3,rd,rX,rf6,r1,ra,rf,r2,r5,rp,rb,r0v,r10,r0B,r7E,r07,r0,r62],[15,w2X,w2Y,w0H,w0A,w4y,wC,w0H,w2Z,w30,wK,w0g,wv,w32,w1B,wF,wD,wG,w31,wE]⟩,⟨[r3i,rq,rx,rd,r0b,r10,r1,ra,rf,r2,r5,rp,rb,r7t,rY,r7P,r7E,r8,r0,r62],[1,w4z,w4A,w1C,w4B,w0,0xaaa5a3be3d3369e424dd69e3f369,w1C,w4C,0x173a868d6ee4647bc95bbd864d288,w4,w4D,w6,w3,0x159f9f0a673f6f78a31b9d0958f9,w2,w0,0x33dcb083f11c43104c5197f61974,wi,w1]⟩]
theorem Qd:WidePrice73.allOkay73 19 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r3i,rd,rq,r2,rT,rf,ra,rY,r5,ri,rb,rhh,r81,r7F,r79,r5Y,r3,r7G,r1I,r0,r2I],[1,we,w0y,w0w,0x42c933451b36b47bf08d83c2d3e5,w0v,we,w8,w4,w5,w6,w2,0x3978d2f9ddd774d5387166f52a3e,w1,w0,wa,we,w3,w33,wi,w4E]⟩,⟨[r3i,rd,r2v,r2,rf,ra,r3,rY,r5,r1n,rb,rq,r4L,r0Z,r7g,r1I,r56,rT,r0,r2I],[1,we,w0,0xed913eaad2b7726ccf6b1e9e7136,0xbff95d9882cec321f9c590db5c6c,we,0x20ec61cd127264e552966f61f394,w8,w4,w6,w6,w0y,w2,0x4351542a861b8599b17240b869ca,w1,wa,w3,w33,wi,w4E]⟩]
theorem Qf:WidePrice73.allOkay73 20 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r3i,rq,r3,rd,rX,r10,r2,ra,rf,rY,r5,rp,rb,r7H,r8,r6G,r7E,rb7,rhi,r6b,r0,r2I],[3,w34,w35,w0I,w36,w9,w4F,w0I,w37,wd,wo,w5,wg,wb,w4G,wa,w9,wZ,wc,w0Y,ws,w38]⟩,⟨[r3i,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rbH,r5,r8,r4Q,rbI,r0g,r56,r5r,r0,r2I],[3,wd,w39,wZ,w3a,w9,w0J,w0J,w3b,w3c,w4H,wg,wa,wo,w4I,w9,wb,w5,wc,w0Y,ws,w3d]⟩,⟨[r3i,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r4L,r5,r4Q,r8,r6G,r0g,r56,r5r,r0,r2I],[3,wd,w3e,w0Y,w3f,w9,w0K,w0K,w3g,w3h,w4J,wg,wb,wo,w9,w4K,wa,w5,wc,wZ,ws,w3i]⟩,⟨[r3i,rY,rq,rT,r0b,r1D,rd,ra,rx,rf,r2,rb,r4L,r5,r8,r6G,r7e,r0g,r56,r4Q,r0,r2I],[1,w8,w4z,w33,w4B,w0,w1C,w1C,w4A,w4C,0x155eccc6a5d30c989c881d6c46252,w6,w2,w4,0x162114176006c4dd7f179655a93e,w1,wa,w4D,w3,w0,wi,0xe61cdc975f5e6649bf516d24d3d5]⟩,⟨[r3i,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r81,r5,r4Q,r6G,r7H,r5r,r0g,r7G,r0,r2I],[3,wd,w34,w4L,w36,w1D,w0I,w0I,w35,w37,0x24cb41fb47a852b562d7da37b06f0,wg,w4L,wo,w9,wa,wb,wZ,w5,wc,ws,w38]⟩,⟨[r3i,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,r6G,r5,r81,r4Q,r7H,r0g,r7G,r7e,r0,r2I],[3,wd,w39,w4M,w3a,w1D,w0J,w0J,w3b,w3c,0x2707ed9a8d901a35966edd8436798,wg,wa,wo,w4M,w9,wb,w5,wc,wZ,ws,w3d]⟩,⟨[r3i,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rbI,r5,r4Q,r81,r7F,r0g,r7G,r7e,r0,r2I],[3,wd,w3e,w4N,w3f,w4O,w0K,w0K,w3g,w3h,0x29fd7d772605eac1e28f575346720,wg,wb,wo,w9,w4N,wa,w5,wc,w0Y,ws,w3i]⟩,⟨[r3i,r8,r3,r79,r2g,raG,r2,ra,rf,rY,r5,r0g,rb,rd,r7F,r4L,r1D,r98,rq,r0,r2I],[3,w4G,w35,w9,w36,w1D,w4F,w0I,w37,wd,wo,w5,wg,w0I,wa,wb,wZ,wc,w34,ws,w38]⟩,⟨[r3i,rY,r8,rT,r2g,r1D,rd,ra,r3,r4Q,r2,rb,rf,r5,rbH,r7H,r0g,r98,rq,r0,r2I],[3,wd,w4I,wZ,w3a,w1D,w0J,w0J,w3b,w9,w4H,wg,w3c,wo,wa,wb,w5,wc,w39,ws,w3d]⟩,⟨[r3i,rY,r8,rT,r2g,r1D,rd,ra,r3,r4Q,r2,rb,rf,r5,r7F,r4L,r0g,r98,rq,r0,r2I],[3,wd,w4K,w0Y,w3f,w4O,w0K,w0K,w3g,w9,w4J,wg,w3h,wo,wa,wb,w5,wc,w3e,ws,w3i]⟩]
theorem Q9:WidePrice73.allOkay73 21 C16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0LowY0J1
end
open ProximityPrize.SubmissionBinaryLower.GPayG128Boost73psiex301a0n0LowY0J1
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
theorem G128Boost73psiex301a0n0LowY0J1:JRulesB72 .e .psi 128 ⟨4745463180837683751070041816405760,4745463180837683751070041816405760,-9122924469753917789858383135416320,1089332683663153139037841445112736,3472129551213805755891350122595424,-4561462234876958894929191567708160,-784540449583377459161286176835680,0,3899710055687003787020698724944994,9122924469753917789858383135416320,107675235126176629608557944389632,-1343794550815214148365031972879872,-1949855027843501893510349362472497,0,188909740954206883744546630248871,0,30247748962775220388043024434183⟩ 105391865507518703626192470906371 72408782579146288320655199032785:=by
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
  rcases cost with ⟨j,m,d6,c9⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,b3,c0,b8⟩|⟨a3,b3,c0,b8,c7⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b4,b6⟩|⟨d,n,b4,b6,d0⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Q5 0 j erz ezr s v0 y2 l m c9 b8 b6 y;exact p16 Q5 1 j erz ezr s v0 y2 v4 un m c9 b8 b6 l;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Q5 2 j erz ezr s v0 y2 l m c9 b8 d0 y;exact p16 Q5 3 j erz ezr s v0 y2 v4 un l m c9 b8 d0
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b4,b6⟩|⟨d,n,b4,b6,d0⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Q5 4 j erz ezr s v0 y2 l m c9 c7 b6 y;exact p16 Q5 5 j erz ezr s v0 y2 v4 un l m c9 c7 b6;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p16 Q5 6 j erz ezr s v0 y2 l m c9 c7 d0 y;exact p16 Q5 7 j erz ezr s v0 y2 v4 un l m c9 c7 d0
  ·rcases h.noGPay with a3|⟨a3,b3⟩|a3
   ·exact vd8 Qc 0 v6 u4 az a3 h.b0 v8 u5 h.so j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 Q6 0 a3 d
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b2⟩|⟨l,b2,c1⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩|⟨a5,o,c3⟩;exact p17 Q0 0 b3 v6 u7 az a3 s v4 erz n u4 av x m b2 o j;exact p17 Q0 1 v6 u7 az a3 s v4 erz n u4 av b3 x m b2 c3 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩|⟨a5,o,c3⟩;exact p17 Q0 2 v6 u7 az a3 s v4 erz n u4 av b3 x m c1 o j;exact p17 Q0 3 v6 u7 az a3 s v4 erz n u4 av b3 x m c1 c3 j
   ·have mixZ:=pickZero73_1 (by decide) j mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d,n⟩|⟨d,n,b4⟩
    ·rcases h.zeros60 with ⟨l,b2⟩|⟨l,b2⟩|⟨l,b2,c1,b7⟩|⟨l,b2,c1,b7⟩|⟨l,b2,c1,b7⟩|⟨l,b2,c1,b7⟩|⟨l,b2,c1,b7⟩
     ·rcases h.cash67 with a5|⟨a5,o⟩
      ·exact vd1 Q6 0 l a5
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;exact p17 Q0 4 b2 v6 l az av s o erz u4 u7 x m n v4 t j;exact p17 Q0 5 v6 l az av s o erz u4 u7 b2 x m n v4 b9 j
     ·rcases h.vCases with a5|⟨a5,o,c3,d2,d7,d8⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;exact p17 Q0 6 a3 v2 ez re y1 s b2 l ut x m n a5 t y j;exact p17 Q0 7 v2 ez re y1 s b2 l ut a3 x m n a5 b9 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a5
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;exact p17 Q0 8 a3 vr ez u5 s v0 b2 uv l x m n o t y j;exact p17 Q0 9 vr ez u5 s v0 b2 uv l a3 x m n o b9 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩|⟨a5,o,c3⟩;rcases h.zero67plus with a8|a8|a8|a8|⟨a8,t⟩|a8|a8|a8;exact vd1 Q6 0 a8 l;exact vd3 Q4 0 a8 b2;exact p17 Q0 10 b7 ezr u4 erz s v6 c1 l un x m n a8 o y j;exact p17 Q0 11 a8 erz u5 s v6 u7 u4 l ut x m n v2 o y j;exact p17 Q0 12 a8 erz u5 s l v2 t ezr un x m n u4 o y j;exact p17 Q0 13 a8 ut v8 ezr c1 s erz u4 l x m n u5 o y j;exact p17 Q0 14 a8 u5 un s u4 v8 erz ezr l x m n v2 o y j;exact p17 Q0 15 a8 u5 v2 erz v8 s u4 un l x m n ezr o y j;exact p17 Q0 16 erz u4 u5 s v6 v2 l ut b7 x m n u7 c3 y j
     ·rcases h.vCases with a5|⟨a5,o,c3,d2,d7,d8⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;rcases h.zero66 with b1|b1|b1|b1;exact vd1 Q6 0 b1 l;exact vd3 Q4 1 b2 b1;rcases h.alignedZero73 l b2 with ⟨b5,alignedPay⟩|⟨⟨b5,d1⟩,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩|⟨b5,alignedPay⟩;rcases alignedPay with c2|c2;exact p17 Q0 17 b7 u7 u4 erz s ezr b5 l v8 x m n c2 t y j;exact p17 Q0 18 c2 v8 u4 u7 erz s v2 l ut x m n u5 t y j;rcases alignedPay with c2|⟨c2,e5⟩;exact p17 Q0 19 b7 d1 u4 u7 s ezr erz l un x m n c2 t y j;exact p17 Q0 20 v2 e5 u7 u5 s ezr erz l ut x m n u4 t y j;exact p17 Q0 21 b7 b5 u4 s ezr u7 erz l un x m n u5 t y j;rcases alignedPay with c2|c2;exact p17 Q0 22 b5 u7 u4 erz s ezr b7 l un x m n c2 t y j;exact p17 Q0 23 c2 erz u5 s ezr v2 u4 l ut x m n u7 t y j;rcases alignedPay with c2|c2;exact p17 Q0 24 b5 u7 b7 u4 s ezr erz l un x m n c2 t y j;exact p17 Q0 25 c2 u4 v2 erz s ezr u5 l ut x m n u7 t y j;exact p17 Q0 26 b7 b1 y1 erz s a5 v0 l ut x m n re t y j;exact p17 Q0 27 re v0 erz s a5 y1 l ut b7 x m n v2 b9 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a5
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;exact p17 Q0 28 b7 vr ez erz s v0 u5 uv l x m n o t y j;exact p17 Q0 29 vr ez erz s v0 u5 uv l b7 x m n o b9 y j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩|⟨a5,o,c3⟩;exact p17 Q0 30 b7 u5 ezr erz s c1 l ut x m n v8 o y j;exact p17 Q0 31 u5 ezr erz s c1 l ut b7 x m n v8 c3 y j
     ·rcases h.vCases with a5|⟨a5,o,c3,d2,d7,d8⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;rcases h.alignedZero73 l b2 with ⟨b1,alignedPay⟩|⟨⟨b1,c4⟩,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩;rcases alignedPay with b5|b5;exact p17 Q1 0 b7 l ezr u4 s v6 b1 u7 erz x m n b5 t y j;exact p17 Q1 1 v2 b5 u7 v8 u4 s u5 l ut x m n erz t y j;rcases alignedPay with b5|⟨b5,d1⟩;exact p17 Q1 2 c4 erz b1 u4 s u7 ezr l un x m n b5 t y j;exact p17 Q1 3 d1 erz u7 u4 s v2 ezr l v8 x m n u5 t y j;exact p17 Q1 4 b7 b1 u4 a5 s erz u7 l ut x m n u5 t y j;rcases alignedPay with b5|b5;exact p17 Q1 5 b1 u7 u4 erz s ezr b7 l un x m n b5 t y j;exact p17 Q1 6 b5 u7 a5 u5 s erz v2 l ut x m n u4 t y j;rcases alignedPay with b5|b5;exact p17 Q1 7 b1 u7 u4 erz s ezr b7 l un x m n b5 t y j;exact p17 Q1 8 b5 u7 a5 erz s v2 u5 l ut x m n u4 t y j;exact p17 Q1 9 a3 ez a5 s re y1 l ut b7 x m n v2 b9 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a5
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;rcases h.zero67 with b1|b1|b1|⟨b1,c4⟩|b1|b1|b1;exact vd1 Q6 0 b1 l;exact vd3 Q4 0 b1 b2;exact p17 Q1 10 b7 v0 a5 ezr s vr b1 un l x m n o t y j;exact p17 Q1 11 b7 c4 vr ez s v0 u4 uv l x m n o t y j;exact p17 Q1 12 b7 b1 ez vr s v0 u5 uv l x m n o t y j;exact p17 Q1 13 b1 vr ez u5 s v0 b7 uv l x m n o t y j;exact p17 Q1 14 b1 vr ez u5 s v0 b7 uv l x m n o t y j;exact p17 Q1 15 a3 ez v0 s vr u5 uv l b7 x m n o b9 y j
     ·rcases h.vCases with a5|⟨a5,o,c3,d2,d7,d8⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;rcases h.alignedZero73 l b2 with ⟨b1,alignedPay⟩|⟨⟨b1,c4⟩,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩|⟨b1,alignedPay⟩;rcases alignedPay with b5|b5;exact p17 Q1 16 b7 l ezr v6 s b5 b1 u7 u4 x m n erz t y j;exact p17 Q1 17 v2 b5 ez v8 u4 s u7 l ut x m n erz t y j;rcases alignedPay with b5|⟨b5,d1⟩;exact p17 Q1 18 b7 c4 u7 u4 s ezr erz l un x m n b5 t y j;exact p17 Q1 19 d1 u4 u7 v2 s ezr erz l v8 x m n u5 t y j;exact p17 Q1 20 b7 b1 u4 a5 s erz u7 l ut x m n u5 t y j;rcases alignedPay with b5|b5;exact p17 Q1 21 b1 erz u4 u7 s ezr b7 l un x m n b5 t y j;exact p17 Q1 22 b5 u7 u4 a5 s erz v2 l ut x m n u5 t y j;rcases alignedPay with b5|b5;exact p17 Q1 23 b1 erz u4 u7 s ezr b7 l un x m n b5 t y j;exact p17 Q1 24 b5 u7 u5 a5 s erz v2 l ut x m n u4 t y j;exact p17 Q1 25 a3 ez a5 s re y1 l ut b7 x m n v2 b9 y j
      ·obtain ⟨ve,vr,vw,_⟩:=y4 a5
       have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩|⟨a8,t,b9⟩;exact p17 Q1 26 b7 a3 ez v0 s vr u5 uv l x m n o t y j;exact p17 Q1 27 a3 ez v0 s vr u5 uv l b7 x m n o b9 y j
    ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨l,b2⟩|⟨l,b2,c1⟩;exact p17 Q1 28 u7 v8 az h.q.ha s erz u5 v4 a3 x m b4 ezr b2 y j;exact p17 Q1 29 u7 v8 az h.q.ha s erz u5 v4 a3 x m b4 ezr c1 y j
  ·rcases h.noGPay with a3|⟨a3,b3⟩|a3
   ·exact vd8 Qc 1 h.so v6 u4 az a3 h.b0 v8 u5 j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 Q6 0 a3 d
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b2⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩
      ·exact p17 Q1 30 b3 v6 u7 az a3 s v4 erz n u4 av x m b2 o j
   ·rcases h.zeros60 with ⟨d,n⟩|⟨d,n⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩
    ·rcases h.cash67 with l|⟨l,b2⟩
     ·exact vd1 Q6 0 d l
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q1 31 n v6 v4 az av s b2 erz d u7 x m o u4 t j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 0 a3 v2 ez re y1 s n d ut x m o l t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 1 a3 v0 ez vr u5 s n uv d x m o b2 t y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b2⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩
      ·exact p17 Q2 2 b6 erz u4 u5 s v6 v2 d ut x m b2 u7 o y j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 3 b6 re v0 erz s l y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 4 b6 vr ez erz s v0 u5 uv d x m o b2 t y j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b2⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩
      ·exact p17 Q2 5 b6 u5 ezr erz s b4 d ut x m b2 v8 o y j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 6 b6 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 7 b6 a3 ez v0 s vr u5 uv d x m o b2 t y j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 8 b6 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 9 b6 a3 ez v0 s vr u5 uv d x m o b2 t y j
  ·rcases h.noGPay with a3|⟨a3,b3⟩|a3
   ·exact vd8 Qc 2 h.so v6 u4 az a3 h.b0 v8 u5 j
   ·rcases h.cash67 with d|⟨d,n⟩
    ·exact vd1 Q6 0 a3 d
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b2⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩
      ·exact p17 Q2 10 b3 v6 u7 az a3 s v4 n u4 av x m b2 o erz j
   ·rcases h.zeros60 with ⟨d,n⟩|⟨d,n⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩|⟨d,n,b4,b6⟩
    ·rcases h.cash67 with l|⟨l,b2⟩
     ·exact vd1 Q6 0 d l
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 11 n v6 d az u4 s b2 erz u7 av x m o v4 t j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 12 a3 v2 ez re y1 s n d ut x m o l t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 13 a3 v0 ez vr u5 s n uv d x m o b2 t y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b2⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩
      ·exact p17 Q2 14 b6 erz u4 u5 s v6 v2 d ut x m b2 u7 o y j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 15 b6 re v0 erz s l y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 16 b6 vr ez erz s v0 u5 uv d x m o b2 t y j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨l,b2⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨a5,o⟩
      ·exact p17 Q2 17 b6 u5 ezr erz s b4 d ut x m b2 v8 o y j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 18 b6 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 19 b6 a3 ez v0 s vr u5 uv d x m o b2 t y j
    ·rcases h.vCases with l|⟨l,b2,c1,b7,d3,d4⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 20 b6 a3 ez l s re y1 d ut x m o v2 t y j
     ·obtain ⟨ve,vr,vw,_⟩:=y4 l
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a5,o⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨a8,t⟩
       ·exact p17 Q2 21 b6 a3 ez v0 s vr u5 uv d x m o b2 t y j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨a3,b3,c0⟩|⟨a3,b3,c0⟩|⟨a3,b3⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b4⟩|⟨d,n,b4⟩|⟨d,n⟩;exact p16 Q5 8 ez kwz s v0 kz y2 uv v4 x m c0 uk b4 y j;exact p16 Q5 9 ez kwz s v0 kz y2 uv v4 x m c0 uk b4 y j;exact vd3 Q4 2 a3 d
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b4⟩|⟨d,n,b4⟩|⟨d,n⟩;exact p16 Q5 10 ez kwz s v0 kz y2 uv v4 x m c0 uk b4 y j;exact p16 Q5 11 ez kwz s v0 kz y2 uv v4 x m c0 uk b4 y j;exact vd3 Q4 2 a3 d
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d,n,b4⟩|⟨d,n,b4⟩|⟨d,n⟩;exact vd3 Q4 2 d a3;exact vd3 Q4 2 d a3;exact p16 Q5 12 ez kwz s v0 kz y2 uv v4 x m b3 uk n y a3
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d:=h.q.hi
  have u0:=h.q.hc
  have u1:=h.q.hL
  have u2:=h.pay.pos
  have u4:=h.q.he.1
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have o : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,x⟩|⟨l,x⟩|⟨l,x,d6⟩|⟨l,x,d6⟩|⟨l,x⟩;rcases hf with m|m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact p17 Q2 22 d m ie h.q.he.2 u0 uk u2 o u1 x n uv jetCost y hg;exact p17 Q2 23 h.so j ie d u0 h.b0 m u2 uv o u1 x s u4 jetCost y hg;exact vd3 Q4 3 l j;exact vd3 Q4 4 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact p18 Q3 0 l m ie h.so d u0 h.b0 u4 av u2 o un u1 x n jetCost y hg;exact p18 Q3 1 h.so l ie u4 d u0 h.b0 av m u2 o un u1 x s jetCost y hg;exact vd3 Q4 3 l j;exact vd3 Q4 4 l j;rcases hf with m|m;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q4 5 l j;exact p17 Q2 24 h.so l d u0 h.b0 ie m u2 uv o u1 x s u4 jetCost y hg;exact vd3 Q4 6 l j;exact vd3 Q4 7 l j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q4 5 l j;exact p18 Q3 2 h.so l ie u4 d u0 h.b0 av m u2 o un u1 x s jetCost y hg;exact vd3 Q4 6 l j;exact vd3 Q4 7 l j;rcases id hp with m|⟨m,t⟩|m;exact vd3 Q4 8 m l;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q4 9 j l;exact vd3 Q4 8 n l;exact p17 Q2 25 u2 h.so ie her u0 h.b0 u4 cm d o t d6 s um jetCost y l;exact vd3 Q4 10 m j;rcases costs53 mix hp with ⟨j,n⟩|⟨j,n,s⟩|⟨j,n,s⟩|⟨j,n⟩;exact vd3 Q4 4 j m;exact vd3 Q4 11 n m;exact vd3 Q4 10 j m;exact p18 Q3 3 hw u6 ie her u0 uv cm d av o u1 d6 n um jetCost y m;rcases costs53 mix hp with ⟨m,t⟩|⟨m,t,c0⟩|⟨m,t,c0⟩|⟨m,t⟩;exact vd3 Q4 12 m l;exact vd3 Q4 13 t l;exact vd3 Q4 14 m l;exact p18 Q3 4 hw u6 ie uv her u0 o cm av d u1 d6 t um jetCost y l;rcases costs53 mix hp with ⟨m,t⟩|⟨m,t,c0⟩|⟨m,t,c0⟩|⟨m,t⟩;exact vd3 Q4 15 m l;exact vd3 Q4 16 t l;exact vd3 Q4 17 m l;exact p18 Q3 5 hw u6 ie uv her u0 av cm d o u1 x t um jetCost y l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.pay.pos
  have u0:=h.q.he.1
  have u5:=h.q.ha
  have u7:=h.q.hc
  have u8:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have:=h.q.hv;have:=u8;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have x : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9⟩:=mixCell
     obtain ⟨a8,a6⟩:=jetCell
     exact p19 Qd 0 hk u0 h.so u5 j u7 h.b0 ie o d av x wax0 wax1 a9 lmu a6 s hg
    ·rcases nearDiv53 nuq with n|⟨n,a2⟩
     ·have l:=j
      have m:=j
      obtain ⟨a8,a6⟩:=mixCell
      obtain ⟨b1,c4⟩:=jetCell
      exact p18 Q3 6 h.so hk o j u7 h.b0 ie d uv x wax0 wax1 a6 lmu u0 c4 s hg
     ·have l:=j
      have m:=j
      obtain ⟨a8,a6⟩:=mixCell
      obtain ⟨b1,c4⟩:=jetCell
      exact vd2 Qa 0 b1 a2 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c3,d2⟩:=mixCell
     obtain ⟨a8,a6,b9,c5⟩:=jetCell
     exact p19 Qd 1 hk u0 h.so u5 u7 h.b0 ie o d av x wax3 wax0 hg d2 l c5 s wax1
    ·rcases nearDiv53 nuq with n|⟨n,a2⟩
     ·have l:=j
      have m:=j
      obtain ⟨a8,a6,b9,c5⟩:=mixCell
      obtain ⟨b1,c4,c8,c6⟩:=jetCell
      exact p18 Q3 7 h.so hk o u7 h.b0 ie d uv x wax3 wax0 hg c5 m u0 c6 s wax1
     ·have l:=j
      have m:=j
      obtain ⟨a8,a6,b9,c5⟩:=mixCell
      obtain ⟨b1,c4,c8,c6⟩:=jetCell
      exact vd2 Qa 1 a2 b1 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c3,d2⟩:=mixCell
     obtain ⟨a8,a6,b9,c5⟩:=jetCell
     exact p19 Qd 2 hk u0 h.so u5 wax0 u7 h.b0 ie o d av x hg j d2 lmu c5 s wax3
    ·rcases nearDiv53 nuq with n|⟨n,a2⟩
     ·have l:=j
      have m:=j
      obtain ⟨a8,a6,b9,c5⟩:=mixCell
      obtain ⟨b1,c4,c8,c6⟩:=jetCell
      exact p18 Q3 8 h.so hk o wax0 u7 h.b0 ie d uv x hg j c5 lmu u0 c6 s wax3
     ·have l:=j
      have m:=j
      obtain ⟨a8,a6,b9,c5⟩:=mixCell
      obtain ⟨b1,c4,c8,c6⟩:=jetCell
      exact vd2 Qa 2 a2 hg b1
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c3⟩:=mixCell
     obtain ⟨a8,a6,b9⟩:=jetCell
     exact p19 Qd 3 hk re h.so uk j u7 h.b0 ie o d av x b9 cm c3 lmu u8 s wax2
    ·have n:=j
     have l:=j
     obtain ⟨m,a9,c3⟩:=mixCell
     obtain ⟨a8,a6,b9⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with b1|b1
     ·rcases h.vCases with b5|⟨b5,d1,d9,e6,e7,e8⟩
      ·exact p17 Q2 26 h.q.hK hk u0 b5 u7 o d b1 b9 cm c3 wax0 ur s wax2
      ·have vr:=hv b5
       exact p17 Q2 27 h.so hk uv u7 h.b0 o ie d b5 b1 b9 cm c3 wax0 rv s wax2
     ·exact p17 Q2 28 h.q.hK hk u0 b1 o u7 un ie d x b9 cm c3 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with n|n;rcases nu with l|l;exact p21 Q9 0 hk u0 h.so u5 j o h.b0 ie cm d av x y2 u8 y lmu3 l y3 n s g0x0;exact p21 Q9 1 cm hk l u5 j h.so h.b0 u0 ie o x y d u8 lmu3 y2 av y3 n s g0x0;rcases nu with l|l;exact p21 Q9 2 cm hk n u5 j h.so h.b0 u0 ie o x y2 d lmu3 u8 y av y3 l s g0x0;exact p21 Q9 3 cm hk n uk j h.so h.b0 re ie o x y2 d u8 y l av y3 lmu3 s g0x0;rcases nearDiv53 nuq3 with n|⟨n,a2⟩;rcases nu2 with l|l;rcases nu with m|m;exact p21 Q9 4 cm hk j u5 l h.so h.b0 u0 ie o x n d lmu2 y y2 m av y3 s g0x0;exact p21 Q9 5 cm hk j u5 l h.so h.b0 u0 ie o x y d n lmu2 y2 av y3 m s g0x0;rcases nu with m|m;exact p21 Q9 6 cm hk j u5 m h.so h.b0 u0 ie o x y2 d lmu n y av y3 l s g0x0;exact p20 Qf 0 h.so hk o j ie h.b0 cm d uv x y2 n y lmu3 m u0 y3 l s g0x0;rcases nu2 with l|l;rcases nu with m|m;exact p21 Q9 7 u8 u0 lmu2 u5 l o h.b0 ie cm d av x h.so y y2 m y3 hk s g0x0;exact p21 Q9 8 cm u8 m u5 l h.so h.b0 u0 lmu2 o x ie d y y2 av y3 hk s g0x0;rcases nu with m|m;exact p21 Q9 9 cm u8 l u5 m h.so h.b0 u0 lmu o x ie d y y2 av y3 hk s g0x0;exact p20 Qf 1 h.so n o ie h.b0 u0 cm d ur x hk y2 rv y m y3 l s g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have u1:=h.q.hi
  have u3:=h.q.hL
  have u5:=h.q.hc
  have u6:=h.pay.pos
  have u9:=h.q.he.1
  have v1:=h.q.hv.1
  have v4:=h.q.ha
  have v8:=high.w2
  have v9:=h.q.hp
  have y6:=h.q.he.2
  have y8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have u0 : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v2 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Qc 3 hw n h.b0 y8 v1 h.so v4 wax0 hg
   ·exact vd8 Qc 4 v1 v4 y8 wax0 h.b0 hw h.so n hg
   ·obtain ⟨o,m,c0⟩:=mixCell
    obtain ⟨a4,s,b4⟩:=jetCell
    exact p18 Q3 9 hw v1 v2 av ie h.so u5 h.b0 v4 hg n u6 wax1 wax2 c0 b4 u0 wax0
   ·obtain ⟨o,m⟩:=mixCell
    obtain ⟨a4,s⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 v9 (by decide) (57) with x|x;exact p18 Q3 10 x n ie h.b0 h.so u5 v4 av hg u6 v1 j u3 wax1 m s u0 wax0;rcases h.uCases with t|⟨t,a6,b9,c5,d5⟩;rcases h.highCash64 high with ⟨l,c4⟩|l|⟨l,c4,c8,c6⟩|⟨l,c4,c8,c6⟩;exact vd2 Qa 3 l t j;exact p18 Q3 11 x n u1 l g0x0 wax0 u6 ie j u9 u3 wax1 m t s u0 cm;exact p18 Q3 12 wax0 c4 h.so ie u5 h.b0 n hg u6 t j u3 wax1 m u9 s u0 u1;exact vd9 Qb 0 y8 n h.so y6 hw h.b0 c8 hg v1 wax0;rcases splitGap53 v9 (by decide) (58) with l|l;exact p18 Q3 13 hg n l b9 uv u5 h.b0 wax0 h.so ie v1 j u3 wax1 m u6 s u0;exact p17 Q2 29 l cm h.so u9 u5 h.b0 wax0 uv u1 a6 j u3 wax1 m u6 s u0;rcases splitGap53 v9 (by decide) (57) with x|x;exact p18 Q3 14 j n v2 h.b0 h.so u5 v4 un hg u6 ie x u3 wax1 m s av wax0;rcases step53 k (70) with t|t;exact p17 Q2 30 x v2 ie h.so t u5 j v1 un u6 u3 wax1 m h.b0 s cm wax0;rcases h.vCases with l|⟨l,c4,c8,c6,e0,e2⟩;exact p17 Q2 31 j x u1 wax0 u5 l u6 v2 un u9 u3 wax1 m t s cm;exact vd2 Qa 4 j e0 un
   ·obtain ⟨o,m,c0,d⟩:=mixCell
    obtain ⟨a4,s,b4,b6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (102) with x|x;rcases splitGap53 v9 (by decide) (50) with t|t;exact vd9 Qb 1 h.b0 n y8 v1 v4 h.so t hg y6 wax0;exact vd9 Qb 2 x t n h.b0 v4 v1 h.so hg ie wax0;rcases h.uCases with t|⟨t,a6,b9,c5,d5⟩;rcases h.vCases with l|⟨l,c4,c8,c6,e0,e2⟩;rcases splitGap53 v9 (by decide) (51) with b5|b5;exact p17 Q7 0 u1 u6 h.so t cm u5 h.b0 l b5 x j wax1 wax3 d b6 u0 wax0;rcases step53 k (77) with c2|c2;exact p17 Q7 1 h.b0 u6 t c2 u5 h.so ie cm b5 j wax1 wax3 d v1 b6 u0 wax0;exact p17 Q7 2 cm b5 u6 t u1 u5 l u9 j wax1 wax3 d c2 b6 u0 wax0;rcases splitGap53 v9 (by decide) (51) with b5|b5;exact vd6 Qe 0 y6 c4 b5 c6 hg n wax0;exact p18 Q3 15 n h.pay.floor b5 uv u1 g0x0 l ie cm j wax1 wax3 d c4 b6 u0 wax0;rcases step53 k (77) with l|l;rcases step53 e (0) with b5|b5;exact vd9 Qb 3 h.so v1 hg l b5 h.b0 b9 n ie wax0;rcases splitGap53 v9 (by decide) (51) with c2|c2;exact vd9 Qb 4 h.so c2 v1 y6 hg h.b0 b9 n y8 wax0;exact p17 Q7 3 h.so cm b5 v1 l u6 u5 h.b0 c2 uv j wax1 wax3 d b6 u0 wax0;rcases h.fix with b5|⟨b5,d1,d9⟩;exact vd1 Q6 0 a6 b5;rcases step53 r (104) with c2|c2;exact vd5 Qg 0 b9 c2 n l hg wax0;rcases splitGap53 v9 (by decide) (52) with e1|e1;exact p18 Q3 16 d9 c2 l n u1 cm u5 e1 d1 uv wax0 wax1 wax3 d v2 b6 j;exact p18 Q3 17 d9 u1 n e1 ie u5 u9 cm uv v2 wax1 wax3 d l b6 j wax0;rcases step53 r (102) with x|x;rcases splitGap53 v9 (by decide) (50) with t|t;exact vd9 Qb 5 h.b0 n y8 v4 h.so hg y6 t v1 wax0;exact vd9 Qb 6 x t n h.b0 v4 v1 hg ie h.so wax0;rcases h.vCases with t|⟨t,a6,b9,c5,d5,e3⟩;rcases splitGap53 v9 (by decide) (51) with l|l;exact p17 Q7 4 u1 u6 un h.so v2 u5 h.b0 t l j x wax1 wax3 d b6 cm wax0;rcases step53 k (77) with b5|b5;exact p17 Q7 5 h.b0 u6 un b5 u5 h.so ie v2 j l wax1 wax3 d v1 b6 cm wax0;exact p17 Q7 6 cm l u6 un u1 u5 t v2 j u9 wax1 wax3 d b5 b6 wax0;exact vd2 Qa 5 un j d5
   ·obtain ⟨o,m,c0⟩:=mixCell
    obtain ⟨a4,s,b4⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (89) with x|x;exact p18 Q3 18 v1 h.so x v4 n u5 h.b0 u6 hg ie av j u3 wax2 c0 b4 u0 wax0;rcases h.uCases with t|⟨t,a6,b9,c5,d5⟩;rcases h.vCases with l|⟨l,c4,c8,c6,e0,e2⟩;rcases step53 k (83) with b5|b5;exact p17 Q7 7 ie u6 v1 b5 u5 h.b0 cm x h.so t j u3 wax2 c0 b4 u0 wax0;exact p17 Q7 8 u9 u1 x t u5 l cm u6 b5 j u3 wax2 c0 b4 u0 wax0;exact p18 Q3 19 ie n u1 h.so c4 u6 u5 l h.b0 hg t j u3 wax2 c0 b4 u0 wax0;rcases step53 r (91) with l|l;exact p18 Q3 20 n h.so b9 v1 u5 l ie hg h.b0 um j u3 wax2 c0 u6 b4 u0 wax0;exact p17 Q7 9 l a6 h.so uv u5 cm u1 u9 h.b0 j u3 wax2 c0 u6 b4 u0 wax0;rcases step53 r (89) with x|x;exact p18 Q3 21 v1 h.so v2 v4 n u5 h.b0 u6 hg j un ie u3 wax2 c0 b4 x wax0;rcases h.vCases with t|⟨t,a6,b9,c5,d5,e3⟩;rcases step53 k (83) with l|l;exact p17 Q7 10 ie j v2 l u5 h.b0 cm x h.so un u6 u3 wax2 c0 b4 v1 wax0;exact p17 Q7 11 v2 u1 x l u5 t cm j un u6 u3 wax2 c0 b4 u9 wax0;exact vd2 Qa 6 j un d5
   ·rcases h.mains60 high with ⟨o,m⟩|⟨o,m,c0,d⟩|⟨o,m,c0,d⟩|⟨o,m,c0,d,c7⟩|⟨o,m,c0,d,c7⟩
    ·rcases h.cash67 with a4|⟨a4,s⟩
     ·exact vd1 Q6 0 o a4
     ·obtain ⟨j,b2,c1,_⟩:=mixCell
      obtain ⟨x,a9,c3,_⟩:=jetCell
      exact p18 Q3 22 m cm n ie v2 g0x0 lm s v8 u9 av wax1 wax2 c1 c3 u1 wax0
    ·obtain ⟨a4,s,b4,_⟩:=mixCell
     obtain ⟨j,b2,c1,_⟩:=jetCell
     rcases splitGap53 v9 (by decide) (42) with x|x;exact p18 Q3 23 d av y8 m lm u5 hg y6 o un wax1 wax2 b4 x c1 u0 wax0;rcases h.vCases with t|⟨t,a6,b9,c5,d5,e3⟩;rcases step53 p (399) with l|l;exact p18 Q3 24 d n t l ie g0x0 m cm o ut wax1 wax2 b4 x c1 u0 wax0;exact p18 Q3 25 n u9 t x u5 cm l u1 o ut wax1 wax2 b4 m c1 u0 wax0;exact p18 Q3 26 d n v8 t u1 g0x0 ie cm uv o wax1 wax2 b4 a6 c1 u0 wax0
    ·rcases h.vCases with a4|⟨a4,s,b4,b6,d0,e4⟩
     ·obtain ⟨j,b2,c1,_⟩:=mixCell
      obtain ⟨x,a9,c3,_⟩:=jetCell
      exact p18 Q3 27 d cm v4 lm g0x0 u1 m a4 o ut wax1 wax2 c1 n c3 u0 wax0
     ·exact vd6 Qe 1 u1 c0 v8 y6 a4 s
    ·obtain ⟨a4,s,b4,_⟩:=mixCell
     obtain ⟨j,b2,c1,_⟩:=jetCell
     exact p18 Q3 28 d u1 cm n lm m g0x0 u9 o ut wax1 wax2 b4 ie c1 u0 wax0
    ·obtain ⟨a4,s,b4,_⟩:=mixCell
     obtain ⟨j,b2,c1,_⟩:=jetCell
     exact p18 Q3 29 d u9 u1 m n g0x0 cm lm o ut wax1 wax2 b4 ie c1 u0 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o,m⟩|⟨o,m,c0,d⟩|⟨o,m,c0,d⟩|⟨o,m,c0,d,c7⟩|⟨o,m,c0,d,c7⟩
     ·rcases h.cash67 with a4|⟨a4,s⟩
      ·exact vd1 Q6 0 o a4
      ·obtain ⟨j,b2⟩:=mixCell
       obtain ⟨x,a9⟩:=jetCell
       exact p18 Q3 30 m cm n ie v2 g0x0 lm s v8 u9 av u3 y7 b2 a9 u1 wax0
     ·obtain ⟨a4,s⟩:=mixCell
      obtain ⟨j,b2⟩:=jetCell
      exact p18 Q3 31 d n u1 m u9 g0x0 cm ie o ut u3 y7 s v8 b2 u0 wax0
     ·rcases h.vCases with a4|⟨a4,s,b4,b6,d0,e4⟩
      ·obtain ⟨j,b2⟩:=mixCell
       obtain ⟨x,a9⟩:=jetCell
       exact p18 Q8 0 d cm v4 lm g0x0 u1 m a4 o ut u3 y7 b2 n a9 u0 wax0
      ·exact vd6 Qe 1 u1 c0 v8 y6 a4 s
     ·obtain ⟨a4,s⟩:=mixCell
      obtain ⟨j,b2⟩:=jetCell
      exact p18 Q8 1 d u1 u9 n lm g0x0 m cm o ut u3 y7 s ie b2 u0 wax0
     ·obtain ⟨a4,s⟩:=mixCell
      obtain ⟨j,b2⟩:=jetCell
      exact p18 Q8 2 d u1 cm m u9 g0x0 n lm o ut u3 y7 s ie b2 u0 wax0
    ·rcases h.mains60 high with ⟨o,m⟩|⟨o,m,c0,d⟩|⟨o,m,c0,d⟩|⟨o,m,c0,d,c7⟩|⟨o,m,c0,d,c7⟩
     ·rcases h.cash67 with a4|⟨a4,s⟩
      ·exact vd1 Q6 0 o a4
      ·obtain ⟨j,b2⟩:=mixCell
       obtain ⟨x,a9⟩:=jetCell
       exact p18 Q8 3 m cm u9 ie n g0x0 v2 s v8 lm av u3 wax1 b2 a9 u1 ge8
     ·obtain ⟨a4,s⟩:=mixCell
      obtain ⟨j,b2⟩:=jetCell
      exact p18 Q8 4 d n ie m u9 g0x0 cm u1 v8 o ut u3 wax1 s b2 u0 ge8
     ·rcases h.vCases with a4|⟨a4,s,b4,b6,d0,e4⟩
      ·obtain ⟨j,b2⟩:=mixCell
       obtain ⟨x,a9⟩:=jetCell
       exact p18 Q8 5 d u1 cm v4 g0x0 lm m a4 o ut u3 wax1 b2 n a9 u0 ge8
      ·exact vd6 Qe 2 v8 c0 u1 y6 a4 s
     ·obtain ⟨a4,s⟩:=mixCell
      obtain ⟨j,b2⟩:=jetCell
      exact p18 Q8 6 d lm u9 n m g0x0 u1 cm o ut u3 wax1 s ie b2 u0 ge8
     ·obtain ⟨a4,s⟩:=mixCell
      obtain ⟨j,b2⟩:=jetCell
      exact p18 Q8 7 d u1 cm m u9 g0x0 n lm o ut u3 wax1 s ie b2 u0 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q8 8 av n u9 g0x1 v8 ie h.b0 u1 h.so u6 v2 un u3 y y2 y3 u0 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q8 9 av g0x1 u9 v8 ie n h.b0 u1 h.so u6 v2 un u3 y y2 y3 u0 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q8 10 av n u9 v8 g0x1 ie h.b0 u1 h.so u6 v2 un u3 y y2 y3 u0 g0x0
