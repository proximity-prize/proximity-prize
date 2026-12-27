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
namespace ProximityPrize.SubmissionBinaryLower.GPayG64Psi73skipdx462a0n0sb
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x32d9ff4d635f2e7974393f400
def w1:_I:=0x2146f9698d22ae08cefdc4f8
def w2:_I:=0x513ad305809f71cde9a84b96
def w3:_I:=0x7e7888c688320e6f04409e5
def w4:_I:=0x30e77128f3cf3d457a5afd70
def w5:_I:=0x12f00868023c52e26d8acb19e
def w6:_I:=0x7f20fe41786df42fa28f1e200
def w7:_I:=0x65b3fe9ac6be5cf2e8727e800
def w8:_I:=0x515ccbaf05651728b9f53200
def w9:_I:=0x4c46fef4150ec5b62e55dee00
def wa:_I:=-0x210e10f98b773437ec587c598
def wb:_I:=0x28ae65d782b28b945cfa9900
def wc:_I:=0x1942dd945121301e5ef5ef000
def wd:_I:=0x2306f6fa0fe830953104b7b80
def we:_I:=0x32a7700422b44c5506d79e800
def wf:_I:=0xb17c9757ba21ed4e05544b800
def wg:_I:=0x196cffa6b1af973cba1c9fa00
def wh:_I:=0xfe41fc82f0dbe85f451e3c400
def wi:_I:=0x980f97b1087256114b37abe00
def wj:_I:=0x2d3b22eeb42d483d7e9ce16a2
def wk:_I:=0x7ea2980a56c2bed4911b0c400
def wl:_I:=0x5eb02a080b2d9e6c23b5f7816
def wm:_I:=0xa662df0fc1ad662c0af4d8d8
def wn:_I:=0xf48535ccc30c325b63c6f330
def wo:_I:=0x196261f1b831d3905904979ee
def wp:_I:=0x2785aabe0a8fa482b1543179
def wq:_I:=0x27ba4f7475a25c4ee2ccb96a00
def wr:_I:=0x4bc898bcf363905b1ce1cd000
def ws:_I:=0x43cd54672f29934c9af6ff00
def wt:_I:=-0xa54654dfb95405179dba6dbf8
def wu:_I:=0x7a14cf7c387c0cd5de6109240
def wv:_I:=0x1173095f280e04a40edc6ca000
def ww:_I:=0x210e10f98b773437ec587c598
def wx:_I:=0xcb67fd358d7cb9e5d0e4fd000
def wy:_I:=0x6c82238d2774659c27926c180
def wz:_I:=0x4c2db74f74b954a3f7a50e800
def wA:_I:=0x5830434833090e280322707c0
def wB:_I:=0xcb67fd358d7cb9e5d0e4fd00
def wC:_I:=0x363ddd1f58ee0f707bf8cc0
def wD:_I:=0xe45696a51d811bc7798d8ac00
def wE:_I:=0x7ef6dc2f17df8d1147686d800
def wF:_I:=0x1da9d4ed24a2307183cc0f900
def wG:_I:=0x5b9ba11046da8e3f601654880
def wH:_I:=0x6c7bba3eb1dc1ee0f7f1980
def wI:_I:=0x10f35519cbca64d326bdbfc00
def wJ:_I:=0x879aa8ce5e53269935edfe00
def wK:_I:=0x21e6aa339794c9a64d7b7f800
def wL:_I:=0x1d58e1a5794e17a79ac17c640
def wM:_I:=0x5005d774ec8fb13fd3f1ac68
def wN:_I:=0x9409d34fbc3b43867162f8c80
def wO:_I:=0x4c712106759d2cd4897c8f800
def wP:_I:=0xd8f7747d63b83dc1efe3300
def wQ:_I:=0x11ae7526f12bbd452eb5810100
def wR:_I:=0x26237f7a0a8762db172aef700
def wS:_I:=0xce959d2a63b2accd682890f400
def wT:_I:=0x18ee996f900461e1a8a88dc00
def wU:_I:=0x651e928155c448dac341800
def wV:_I:=0x48413a92c8d7b32b54812bc80
def wW:_I:=0x654ee008456898aa0daf3d000
def wX:_I:=0x11b2a6af3792892f512ff2868
def wY:_I:=-0x4c2db74f74b954a3f7a50e800
def wZ:_I:=0xf3b0791081de5569bcf8e2c2
def w00:_I:=0x3285bb28a242603cbdebde000
def w01:_I:=0x1333eea6bc7132b0edd03030
def w02:_I:=0xb8340e8ed10b8734e314ccd0
def w03:_I:=0x9721e891e3fb738ccbd35a5c0
def w04:_I:=0xa1a98f0466aaef69c21fc3f80
def w05:_I:=0xb1fafd8edbcd22a916c85d600
def w06:_I:=0x2492b2392dab2bb6c82fec4c80
def w07:_I:=0x14a0a953fe43f78ba620009400
def w08:_I:=0x6184182719f8e349b3771ac80
def w09:_I:=0xbdc28d0779557f02a2a92e7c0
def w0a:_I:=0x140175dd3b23ec4ff4fc6b1a0
def w0b:_I:=0xf9bdd1ea82f9a07959d577480
def w0c:_I:=-0x1e84454b671e73ecc8ef72e60
def w0d:_I:=0xdfd26c0caf9ed3e18e44c5c80
def w0e:_I:=0x1018a51e2530d060154f06a940
def w0f:_I:=0x5730076bdfc15d840f9709e40
def w0g:_I:=0x160921d4bc20b645b25d12e00
def w0h:_I:=0x1bf7e60429dabff5ffec49300
def w0i:_I:=0x26999929f99da912bf941f2c0
def w0j:_I:=0x3779b258649f39b4576f62a40
def w0k:_I:=0x1b1eee8fac7707b83dfc6600
def w0l:_I:=0x3b53a9da494460e307981f200
def w0m:_I:=0x6ecf8fb7034bc0f04de684b80
def w0n:_I:=0x8f95ed24228d23a7b7d8cc000
def w0o:_I:=0x1b1d72d0662cb1a30f6a73f40
def w0p:_I:=0x16507726b71064f6d3f667e80
def w0q:_I:=0x3bf590699fec9276d9ad45780
def w0r:_I:=0x22f5df8534516ff37fe75b7c00
def w0s:_I:=0x48dc88e1e46b1feb2ba031c0
def w0t:_I:=0x15811da7ea1116d1d977c2dc0
def w0u:_I:=0x325b991641b3f91e62c52d600
def w0v:_I:=0x7508a0b6f88a257c1a32f4280
def w0w:_I:=0x5cbbedd6bf2df52e439f8cc00
def w0x:_I:=0x1c65dac65b38a0d948885e00
def w0y:_I:=0x8305cb61a51472762f6d200
def w0z:_I:=0x864feef50f6ef1897de271200
def w0A:_I:=0x237f5177f206c90f9aaa7580
def w0B:_I:=0x374b83fb5c7d7032c356d00
def w0C:_I:=0x162f92eaf7443da9c0aa897000
def w0D:_I:=0x104ee2fb4489be6f85caff7540
def w0E:_I:=0x5a03404581b86e51eb6154840
def w0F:_I:=0x15302a603ebcfe07f06d2fb00
def w0G:_I:=0x2335bb58040ec81bb7d4926c0
def w0H:_I:=0x3b6e3522adc5ead48b2431840
def w0I:_I:=0x48527c29cbe81495faa1100
def w0J:_I:=0x19eb65ddd35acc97cb90b1800
def w0K:_I:=0x7ed52753976da0f8fe7cad000
def w0L:_I:=0x11ccaac8ba743fe0497a82f98
def w0M:_I:=0x2ea00073b9f295d2e18d59528
def w0N:_I:=0x3cf25cd7e342fd2cfc9569380
def w0O:_I:=0x1afbe93daaafdd5ad4a7287c00
def w0P:_I:=0x12b28db4ce3ec62600d6dbc6a2
def w0Q:_I:=0xa836e4291d06223244b994a80
def w0R:_I:=0x9863dbd5c98f244e01850d200
def w0S:_I:=0x15422f2ca6423476dea5c33380
def w0T:_I:=0x3a7b10a03d26cb74a6751bf98
def w0U:_I:=0x97f6500c681ce4ff1486db800
def w0V:_I:=0x46ca9abcde4a24bd44bfca1a0
def w0W:_I:=0x3b07d2ec68440dac6385ae000
def w0X:_I:=0x2a470d1bdd248afdaa298f000
def w0Y:_I:=0x2aac2bae5e7a4f4684ecd0800
def w0Z:_I:=0x728847aea5fc3e28feaabac80
def w10:_I:=0x332e4372247bfcb62a86a0800
def w11:_I:=0x15830cf20ca2f901b349a7fa6
def w12:_I:=-0x33b354fc5209098696f602798
def w13:_I:=-0x44f38c42941a7d21da4eaf598
def w14:_I:=0x15e45a5c49f11e5d3ea2f2d300
def w15:_I:=0x54c0a980faf3f81fc1b4bec00
def w16:_I:=0x4cef2226891510b7dd03d9191e
def w17:_I:=0x8730553ccd5ce303c8e6f02f8
def w18:_I:=0xc6ac3bb65e79e8ea4111a5970
def w19:_I:=0x149fef9465a87be54853bb3116
def w1a:_I:=0x201c9aba6894b5aa301468325
def w1b:_I:=0x2047608e9f93eb00184656a6200
def w1c:_I:=-0x864924f5c69444233027792b98
def w1d:_I:=0x8bd77e14d145bfcdff9d6df00
def w1e:_I:=0x1fc83f905e1b7d0be8a3c78800
def w1f:_I:=-0x1e7ef400a33dcdfb9d6b5ab98
def w1g:_I:=-0x1ff99765a2a8c106ee87ca498
def w1h:_I:=-0x34d49eecf938a9d8eee086b98
def w1i:_I:=0xa4c61784614a21afa845fbb00
def w1j:_I:=0x228890c2ee3cfb3a1f90a5d80
def w1k:_I:=0x3f907f20bc36fa17d1478f100
def w1l:_I:=0xc38199c372c96434b9a3df00
def w1m:_I:=0x33b354fc5209098696f602798
def w1n:_I:=0x1008bf6dce3afa92298f564e00
def w1o:_I:=0x2779f1e2f74a3d8b560645a6
def w1p:_I:=0x43cd54672f29934c9af6ff000
def w1q:_I:=0x88ce3180376f61b9a859b2800
def w1r:_I:=0xbba830cd9ace90331c92f1c00
def w1s:_I:=0x2421a8c05137ceeb3b585095e
def w1t:_I:=0xfdd6d2372ff98735c28ca6a80
def w1u:_I:=0x56729869f5bb689b459485200
def w1v:_I:=0x2cbcbcb7928212e26d28cf8a2
def w1w:_I:=0x3f7b6e178befc688a3b436c00
def w1x:_I:=-0xf9bdd1ea82f9a07959d577480
def w1y:_I:=0x1214581ad17c07e63a3a603f80
def w1z:_I:=0x1b350787e4f89a5d2c783420c0
def w1A:_I:=0x17d62fac46949dc8ee7ad5a600
def w1B:_I:=0x988dfde82a1d8b6c5cabbdc00
def w1C:_I:=0x7ee1cb25e798598219d515300
def w1D:_I:=0xdabc9f51bf48826f02a572a80
def w1E:_I:=-0x196cffa6b1af973cba1c9fa00
def w1F:_I:=0x3b2987c7e8b5f9c4ac716e800
def w1G:_I:=0xa38e327e85993bc6d77fbe6a2
def w1H:_I:=-0x12f00868023c52e26d8acb19e
def w1I:_I:=0xf416630d102f457a2ddf9600
def w1J:_I:=0x63d4ec3ca7680a1a6cf94ee8
def w1K:_I:=0x92b6537adb6db7d06f10f850
def w1L:_I:=0x17b699a5398962b4d0cc1daf
def w1M:_I:=0x130b6dd3dd2e5528fde943a00
def w1N:_I:=0x25e44c5e79b1c82d8e70e6800
def w1O:_I:=0x3fcfb23c4d0c94c55a0198000
def w1P:_I:=0xb27963c5fd785804283c6f400
def w1Q:_I:=0x6df6378bd73e1409f2673dcf80
def w1R:_I:=0x2484c91c2d51b6119a71e45800
def w1S:_I:=0x777f176a59dfecc0b831f9ab80
def w1T:_I:=-0x6d550feda085f9ee1aae5b398
def w1U:_I:=0x415ad47f7e54f8d70bab2c4d00
def w1V:_I:=0x12f60013f0bbdfea0218f969d0
def w1W:_I:=0x14644bb7433846676c0eaf0f40
def w1X:_I:=0x91b911c3c8d63fd657406380
def w1Y:_I:=0x145732ebc15945ca2e7d4c80
def w1Z:_I:=0x170681d1da2170e69c62999a0
def w20:_I:=0xe480eb9747203eadf117a25f40
def w21:_I:=0x1beaaeaa101076b27e6f3bfe200
def w22:_I:=0xac4bae6d9de50242d8410d0c00
def w23:_I:=0x6c677bd360e7675243de196a80
def w24:_I:=0x5c1a07476885c39a718a6668
def w25:_I:=0x13e9f951df823ea0b63c61e20
def w26:_I:=0x6f3cde79496035a9ae3d3a5c00
def w27:_I:=0xe7f1855c39cb83687127d4580
def w28:_I:=0x61c0cce1b964b21a5cd1ef80
def w29:_I:=0x597be4fe8f91c6af9cd840900
def w2a:_I:=0x38f60c1b7ef5799b1a065e380
def w2b:_I:=0x1247e07d6c7eb9aae70f8cc00
def w2c:_I:=0xc1ce05e22f44208d59fce4e8
def w2d:_I:=0x7a0b31868817a2bd16efcb00
def w2e:_I:=0x145732ebc15945ca2e7d4c800
def w2f:_I:=0x1e3d95a91465dc209965af5ec0
def w2g:_I:=0xd75c1bd6cffefcfc67b82fc40
def w2h:_I:=0xd0505c7818978fbab4f6ba1ca
def w2i:_I:=0x5650869d077dbf00ba55653fc0
def w2j:_I:=0x45ebbf0a68a2dfe6ffceb6f800
def w2k:_I:=0x16e0cb789107d7a60e4e776a8
def w2l:_I:=0x219f1dcc279e7a1fc41e8e3d0
def w2m:_I:=0x37d87113c86d9e3d90a3b3f72
def w2n:_I:=0x135059dca99eb50b2ecde06080
def w2o:_I:=0x56f2de087da269ec52ec6cd7
def w2p:_I:=0x5766aecd02cb97e0bfc264b600
def w2q:_I:=-0x16b9abab8fe1f3e6727cd57d88
def w2r:_I:=0x18d471a8c98579b14dbff3e2400
def w2s:_I:=0xc14f9fab0d98eb324888d3080
def w2t:_I:=0xcae996fe6bd1848abf70eb200
def w2u:_I:=0x6c8ef62a12a4f31286d414480
def w2v:_I:=0xb6ef156e4bb18803597bf000
def w2w:_I:=0x1172a8a394153ad6045f875e80
def w2x:_I:=0x13f79dd37823d118c6ffe21800
def w2y:_I:=0xccd49c47da0cc75f3e02020
def w2z:_I:=0xbe9ab3710fdbed6fdd04dce0
def w2A:_I:=0xaf22d2e24f88f2e9f51796980
def w2B:_I:=0xd501f488ebb5533e47cd15180
def w2C:_I:=0xc3451c0a73590461be4c780
def w2D:_I:=0x1c7a1416db7cfb4e4115d180
def w2E:_I:=0x2566107820816df24d286aac0
def w2F:_I:=0x1dfac834cff6493b6cd6a2bc0
def w2G:_I:=0x12dee5bdb7e0523f12213e78c00
def w2H:_I:=0x4f749ee8eb44b89dc59972d400
def w2I:_I:=0xc2c430964709205de25f6c80
def w2J:_I:=0x1200a5e973dd55fa42ca313480
def w2K:_I:=0x29be6e3126d1ca7c0ec539080
def w2L:_I:=0x90da9b4431e4bbd6c81604c80
def w2M:_I:=0x3e48f0a4481a46f9a9d0fe400
def w2N:_I:=0x87fac6e635630992e16b67680
def w2O:_I:=0x3f064256c7cfc07f525f36080
def w2P:_I:=0x2d4453718c451c6e53f25a1a0
def w2Q:_I:=0xb2251fa13c5b89c771ef0e000
def w2R:_I:=0x1462ef2f0f896cd4de35206c80
def w2S:_I:=0xe4aadac9de9dea042fdaec000
def w2T:_I:=0x3e9f2b4a50c9e3b06d2f7a5a
def w2U:_I:=0x8c5817ac6e585a0377151000
def w2V:_I:=0x86062e8458fc1575cae0f800
def w2W:_I:=0x50a19d7b0e677482b12f3b480
def w2X:_I:=0x5cee7d1fffd8d752b1012d800
def w2Y:_I:=0x11763253bc18b2c655b286ac00
def w2Z:_I:=0x13c68df36dc175a102880a600
def w30:_I:=0x2b453ddd922e9a75c31d02c00
def w31:_I:=0x12149f0a72fa05257ea844000
def w32:_I:=0xbb178bd54736c009f09dafa00
def w33:_I:=0x106ff9d37fdf85815101d346a2
def w34:_I:=0x6a9fa9435686474718eb21000
def w35:_I:=0x142218fab51f21679fa966b800
def w36:_I:=0x2eb065f251356976396c4b980
def w37:_I:=0xa7abab55102a5f60d403da980
def w38:_I:=0x19034519e287122d98945786a2
def w39:_I:=0xf824b9ed1ffeccc83e0dcc8a2
def w3a:_I:=0x6574cb7f35e8c2455fb875900
def w3b:_I:=0xfdc3964bcf30b30433aa2a600
def w3c:_I:=0x59edc5eaf31e63bf59c5dd5e
def w3d:_I:=0x1e62d4996854f88920920e3e8
def w3e:_I:=0xd512c09530a6ca677ee6d440
def w3f:_I:=0x5496876e9a659101668e0e200
def w3g:_I:=0x2a4b43b74d32c880b34707100
def w3h:_I:=-0x6b204bb03545610a70ad3b95e
def w3i:_I:=0x32ed3b38c42802ab031bbb880
def w3j:_I:=0x2f4bff690d41e664115301e00
def w3k:_I:=0x711320c280873af8721cd9400
def w3l:_I:=0x965da8c80daae595c757e5800
def w3m:_I:=0x3b821f6b6abaf33be0cee000
def w3n:_I:=0x523166cf8034249e1d8a8c6a2
def w3o:_I:=0x17bb10bdb6e826c1363cd9400
def w3p:_I:=0x3517f40da6b79b8df38fd7938
def w3q:_I:=-0xe48925ee5e2bfdebe6ef2b800
def w3r:_I:=0xe4d4fcdc3f2c51228b019ca00
def w3s:_I:=-0x12e70daa89d93d03ce47ce7a7c
def w3t:_I:=0x2dc667f11aadade32d672c590
def w3u:_I:=0x8c65d9c23892fc9ff935cfb40
def w3v:_I:=0x1406cd797babfc1363dd2366f0
def w3w:_I:=0x8865620e79a8f7a6e0a7ea4c0
def w3x:_I:=0x2398991c925c3a21d15b45e00
def w3y:_I:=0x163f5fb1db79a45522d90bac00
def w3z:_I:=0x3754bbd6db95e65091dc4543
def w3A:_I:=0x84903ad80fa64430fecb8db52
def w3B:_I:=0xe8f0d1e2dbf2c23da8f062c8
def w3C:_I:=0x215f0f8ac936767fb445918200
def w3D:_I:=0x2389bc526845c1ca1639a111a
def w3E:_I:=0x522e6a9280f1eb4e4958c268
def w3F:_I:=0x201c1120868aae64e512a9de0
def w3G:_I:=0xd3903ff3df2d4d918d662fa4
def w3H:_I:=0x15d4a0e83a6f35ac925f5fab58
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r76,ra,r1o],[1,2,1]⟩]
theorem Qf:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rdv,rfP],[1,1]⟩,⟨[rjU,r9i],[1,-1]⟩,⟨[rjV,r9i],[1,-1]⟩,⟨[r9i,re6],[1,-1]⟩,⟨[r9i,rgM],[1,-1]⟩,⟨[r9i,rgN],[1,-1]⟩,⟨[r9i,rjW],[1,-1]⟩,⟨[r9i,raF],[1,1]⟩,⟨[rjU,re6],[1,-1]⟩,⟨[rjV,re6],[1,-1]⟩,⟨[re6,rgM],[1,-1]⟩,⟨[re6,rgN],[1,-1]⟩,⟨[re6,rjW],[1,-1]⟩,⟨[re6,raF],[1,1]⟩,⟨[rjU,rgM],[1,-1]⟩,⟨[rjV,rgM],[1,-1]⟩,⟨[rgM,rgN],[1,-1]⟩,⟨[rgM,rjW],[1,-1]⟩,⟨[rgM,raF],[1,1]⟩,⟨[rjU,rgN],[1,-1]⟩,⟨[rjV,rgN],[1,-1]⟩,⟨[rgN,rjW],[1,-1]⟩,⟨[rgN,raF],[1,1]⟩,⟨[rjU,raF],[1,1]⟩,⟨[rjV,raF],[1,1]⟩,⟨[rjW,raF],[1,1]⟩,⟨[rjU,rhP],[1,1]⟩,⟨[rjV,rhP],[1,1]⟩,⟨[r9i,rhP],[1,1]⟩,⟨[re6,rhP],[1,1]⟩]
theorem Q4:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C4:_L:=[⟨[r75,r4D,r5q,rc4,r94,rfQ,rii],[10,-6,-6,2,12,10,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qd:WidePrice73.allOkay73 6 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[rb2,rqI,rqJ,rxu,rg,rrJ,rqK,r7],[1,3,1,9,3,6,-1,5]⟩,⟨[r5m,rck,r47,r95,rxv,rqL,rxw,rj],[1,-1,-1,-5,2,1,3,3]⟩]
theorem Qe:WidePrice73.allOkay73 7 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,rkB],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rxx],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rij,r94],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rik,r3,r6o,r6w,r6x,rcQ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r5m,ra,r7L,ril,r3,rim,r7,rcQ,rin],[6,14,2,10,6,-6,2,12,1]⟩,⟨[r5m,ra,r7L,rg,r8Q,rfR,r7,rio,reL],[6,14,2,6,-6,12,2,10,1]⟩,⟨[r44,r9v,rxy,rip,rj,rxz,rpG,rxA],[12,6,4,8,14,6,12,3]⟩,⟨[rb2,rU,rip,r54,rc1,rxB,rcE,rxC],[4,6,8,14,6,12,12,3]⟩]
theorem Q8:WidePrice73.allOkay73 8 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r2m,r9g,r7q,r2,rg1,r7,rkA,r27,rrK,reL],[2,-6,10,14,6,2,12,6,10,1]⟩,⟨[r2,r4D,rfv,rcf,rkC,riq,rkD,rg,r94,rkE],[2,-6,2,6,6,16,6,14,12,1]⟩,⟨[r9N,ra3,rf7,rf8,r2O,rxD,r43,rxE,rmF,rxF],[1,15,42,25,42,50,20,2,5,10]⟩]
theorem Qc:WidePrice73.allOkay73 9 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r2s,r0F,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r1b,r0],[1,w0c,wr,w7,w5,wN,w8,w0,wr,w1,w4,w2,w3,w6]⟩,⟨[r2s,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w0c,w1N,wr,w1O,w5,wN,w8,w6,w1P,w1,w4,w2,w3,w9]⟩,⟨[r2s,r0F,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r2o,r0],[1,w0c,wr,w7,w5,wN,w8,w0,wr,w1,w4,w2,w3,w6]⟩,⟨[r2s,r0F,rx,r6,rc,r1,r2,r5,rb,rg,rN,ro,rh,rF,r2o],[1,w0c,w1N,wr,w1O,w5,wN,w8,w6,w1P,w9,w1,w4,w2,w3]⟩,⟨[r2s,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r0c,r1T,r0J,r1j,r0,rb6],[1,wf,w7,w5,w0d,w00,w8,w10,w0,w1,w4,w2,wc,w3,w9,w11]⟩,⟨[r2s,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r0C,r1T,r0J,r2o,r0,rb6],[1,wf,w7,w5,w0d,w00,w8,w10,w0,w1,w4,w2,wc,w3,w9,w11]⟩,⟨[r2s,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r0C,r1T,r0J,rDW,r0,rdw],[1,wf,w7,w5,w0d,w00,w8,w10,w0,w1,w4,w2,wc,w3,w9,w11]⟩]
theorem Q9:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r2s,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rW,r0C,r0m,r1j,r0,rZ],[1,w1Q,wk,w0,w1R,w5,w0,w1S,w8,w7,w0,w1,w4,w2,w3,w9,w1T]⟩,⟨[r2s,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,rW,r0C,r0m,r1j,r20,rZ],[1,ws,w0e,w0f,w0g,w0h,w5,w0i,w0j,w6,wF,w1,w4,w2,w3,wP,w12]⟩,⟨[r2s,r0t,rn,rk,rc,r4,r1,r1H,r3,rW,r0C,r0m,r2,r1j,r0,rZ],[1,w0k,wi,wf,w0,w0,w5,wf,w0l,w1,w4,w2,wG,w3,w6,w13]⟩,⟨[r2s,r2x,rc,r3,r6,r1,ru,r0S,r4,rg,rW,r0C,r0m,rK,r1j,r0,rZ],[1,wb,0x4140f24a70b4147e269563640,0x3f331b90d59aad88ba08f00,0x63c45855816ba7df0a6aa13c0,w5,0x76f846fc3ddcda8ff83ad16c0,0x4ccfba9af1c4cac3b740c0c0,w0,0x1ccde5fa1aa9cc0964b848480,w1,w4,w2,wd,w3,w6,wa]⟩,⟨[r2s,r1x,r6,re,r1,ru,r3,r4,r9,rW,r0C,r0m,rn,r1j,r0,rZ],[1,wb,0x9381cf22ea2ba412987da8c40,wd,w5,0x50d4c782335577b4e10fe1fc0,0x6126360ca877aaf435b87b640,w7,w0,w1,w4,w2,wg,w3,w6,wa]⟩,⟨[r2s,r7K,rg,r7,r1,rc,rn,r1a,r4,r6,rW,r0C,r0m,r3,r1j,r0,rZ],[5,0x8c1bdbe83fa0c254c412dee0,w14,0x1ca555ec21dfebf3a639d3d00,wl,0x1ad64cf654064db493a35d2d80,0x12e43d123c7f6e71997a6b4b80,0x3f4c214d4ddbf7910cd21e20,wh,wQ,wm,wn,wo,0xce4027e219c0e9a4f295c3c80,wp,wq,wt]⟩,⟨[r2s,r3u,re,r7,rc,r4,r1,r6,r3,r0S,r9,rW,r0C,r0m,r1j,r0,rZ],[1,wb,wd,0x55629010519c29b393c9e5180,wB,0x58fd7ec76de691548b642eb00,w5,wi,0x726a7e6e1f9628914580ce500,wR,wR,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r1k,re,r1,r3,r6,r7,rc,r4,rW,r0C,r0m,rn,r1j,r0,rZ],[1,wH,wd,w5,w15,wk,w0m,w0,w0,w1,w4,w2,wI,w3,w6,wa]⟩,⟨[r2s,r1y,r4,rn,r6,r7,r1,r3,re,rW,r0C,r0m,rc,r1j,r0,rZ],[1,wC,w0,wJ,w0n,0x90b639ea9ae08a969b6204380,w5,w7,wd,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,r00,r8,r3,r6,r1,rc,r1v,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[5,w01,0x6003a941ae35fd74a510f0f00,0x3e22337d69ba939a6751d96a90,w1U,wl,wh,w02,wh,0x3cdaa8906a2a70f593ee6101c0,wm,wn,wo,w03,wp,wq,wt]⟩,⟨[r2s,r1x,r7,r3,r1,r6,rn,r4,r9,rW,r0C,r0m,re,r1j,r0,rZ],[1,wb,w04,w05,w5,wD,wg,w7,w0,w1,w4,w2,wd,w3,w6,wa]⟩,⟨[r2s,r00,r1K,r3,r8,r1,rc,r6,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[5,w01,w02,w1V,w1W,wl,wh,w06,wh,wQ,wm,wn,wo,w03,wp,wq,wt]⟩,⟨[r2s,rn,r1a,r8,re,r1,r7,r6,r4,r9,rW,r0C,r0m,r3,r1j,r0,rZ],[1,wg,wb,w0,wd,w5,w1X,wk,w7,w0,w1,w4,w2,wg,w3,w6,wa]⟩,⟨[r2s,r00,r1p,r3,r1,rc,r8,r6,r4,r9,rW,r0C,r0m,re,r1j,r0,rZ],[1,w1Y,w1Y,0x1b3a77023fd4cb0d35e9c46c0,w5,0x828b7453a91199faa544cb40,0x441e47aeda7dac168401922c0,wk,0x5d8b47558c2d43533e1e31cc0,0x2ab1480828ce14d9c9e4f28c0,w1,w4,w2,0x999f7535e38995876e818180,w3,w6,wa]⟩,⟨[r2s,r1w,r8,r3,r6,r1,rc,r00,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[65,w1Z,0xfab3c72b4186acb05b0143c600,w20,w21,w16,wS,w0o,wS,w22,w17,w18,w19,w23,w1a,w1b,w1c]⟩,⟨[r2s,r1k,r6,re,r1,r7,rn,r3,r4,r9,rW,r0C,r0m,r8,r1j,r0,rZ],[1,wH,wk,wd,w5,w1X,wI,wK,w7,w0,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,r1t,r8,r00,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[35,w24,0x805a00dfae350643d2a9296a80,w25,0x8120fc42cb0de5c2063f69e4a0,0x296d126384e3f54f4f9f9c489a,w26,0x10002df903fae31ff794f761780,w26,0x7bc5341098322ce446f6870700,0x48cb4196e4bbdcb344cb1ede8,0x6afa478995555607fba70a650,0xb1b0ad9c095cc8f26f2025582,0x33bac49cab691bfd776ed78800,0x114a7ab3249ed7f92d94d5a4f,0x116182c2f37708628339911e600,-0x484ec521e114c23a55019003c8]⟩,⟨[r2s,r1y,r3,rn,r6,r1,r7,re,r4,r9,rW,r0C,r0m,r8,r1j,r0,rZ],[1,wC,w0,wJ,w0n,w5,0x2b023b4fd4222da3b2ef85b80,wd,w7,w0,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,r00,r0j,rk,r6,r1,r2,r9,ri,r4,rW,r0C,r0m,r0r,r1j,r0,rZ],[1,wb,wh,w1d,wT,w5,w27,w28,w29,w2a,w1,w4,w2,w9,w3,w6,wa]⟩,⟨[r2s,r00,r6,r7,r8,r1,r2N,r1v,r4,r9,rW,r0C,r0m,r3,r1j,r0,rZ],[5,w01,w1U,0x1d1269000c0ef3e9ab4a9979c0,0x3001d4a0d71afeba528878780,wl,w03,w02,w1e,wh,wm,wn,wo,0x2e3e13b53aacd51472fff5a690,wp,wq,wt]⟩,⟨[r2s,r00,r1K,r2N,r7,r8,r1,r3,rc,r4,rW,r0C,r0m,r6,r1j,r0,rZ],[5,w01,w02,w03,wQ,0x1800ea506b8d7f5d29443c3c0,wl,w1V,wh,wh,wm,wn,wo,w06,wp,wq,wt]⟩,⟨[r2s,r00,r1p,r2N,r8,r1,r7,r3,rc,r4,rW,r0C,r0m,r6,r1j,r0,rZ],[5,0x6f4df5ee24f6f64b5f5a9698,w24,0x24015f78a1543f0bbde65a5a0,0x8b217369ae34b3de37313c3e0,wl,wQ,0x11297def8bb14317fde14569c8,wh,wh,wm,wn,wo,w06,wp,wq,wt]⟩,⟨[r2s,r1w,r2N,r3,rc,r8,r1,r00,r4,r7,rW,r0C,r0m,r6,r1j,r0,rZ],[65,w1Z,w23,w20,wS,0x21e4cf847fb7de0bd34510f100,w16,w0o,wS,w22,w17,w18,w19,w21,w1a,w1b,w1c]⟩,⟨[r2s,r1t,r2N,r2,r3,r0S,r1,r9,rc,r4,rW,r0C,r0m,r6,r1j,r0,rZ],[1,wC,0x2d096b87bee2a5bf617df9600,0xa02748daefa752a307941a80,0x2edc5d2281422ff23343d8400,w2b,w5,w2b,0x20921ecff6e074ce8d29b2800,0x4521dfcacfdde8245b48cc000,w1,w4,w2,0x6b062c29498fb051e9b9b2800,w3,w6,wa]⟩,⟨[r2s,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rW,r0C,r0m,r8,r1j,r0,rZ],[1,wb,w0p,w0q,wi,w5,wR,wB,w7,w0,w1,w4,w2,wB,w3,w6,wa]⟩,⟨[r2s,r02,ru,r9,r3,r1,r1v,r8,r4,r6,rW,r0C,r0m,rK,r1j,r0,rZ],[5,0x999f7535e38995876e81818,0xfa93f7bcb121bed33947f8fb0,wh,0x21c4f3581de384119ee68616d8,wl,w2c,w14,w1e,0x3331a3a8b9fbb4dfaaaaf08110,wm,wn,wo,0xa922984e34a59312aac687890,wp,wq,wt]⟩,⟨[r2s,r1x,r7,re,r1,r3,rn,r4,r9,rW,r0C,r0m,r6,r1j,r0,rZ],[1,wb,w04,wd,w5,w05,wg,w7,w0,w1,w4,w2,wD,w3,w6,wa]⟩,⟨[r2s,r1K,r8,r7B,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[5,w02,w1W,w01,0x14d612623922eddd49524e1e80,wl,wh,w06,wh,wQ,wm,wn,wo,w03,wp,wq,wt]⟩,⟨[r2s,r1a,rn,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,re,r1j,r0,rZ],[1,wb,wg,w9,w5,w0,wk,w0,w0m,w1,w4,w2,wd,w3,w6,wa]⟩,⟨[r2s,r02,r1p,r3,ru,r1,r6,r8,r4,r9,rW,r0C,r0m,re,r1j,r0,rZ],[11,w2d,w2e,w2f,w2g,w2h,w2i,w0r,w2j,w0r,w2k,w2l,w2m,w2n,w2o,w2p,w2q]⟩,⟨[r2s,r1w,r8,r3,r6,r1,rc,r02,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[125,0x307381788bd10823567f393a0,0x20168037eb8d4190f4aa4a5aa00,0x1de89c831f4c3650d60f34bcd40,0x355c305bec6f1faad608f0bf000,0x93f341ac91774788f7cc52ba26,w2r,w0o,w2r,0x140e8ad202fbae769377b8a0800,0x103fa7c889e9eefa4d11e92d18,0x17e10240ff0c30eaecbe6dbfb0,0x27a9b909afcdda918b172ce83e,0x100b401bf5c6a0c87a55252d500,0x3dc0dac8f080710c35138d4d1,0x3e131c25f7cdb03b425fe1b5a00,-0x1023de49d919347f4e6734b7b38]⟩,⟨[r2s,r1k,ru,r3,re,r1,r6,rn,r4,r9,rW,r0C,r0m,r8,r1j,r0,rZ],[1,wH,w0s,wL,wd,w5,wu,wI,w7,w0,w1,w4,w2,w0,w3,w6,wa]⟩]
theorem Q0:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r2s,r1t,r8,r3,r6,r1,rc,r02,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[65,w2c,0x103b41f0969dbbc734a7ada5c80,0x10e098a5850ed3777b27f225fa0,0x1db730ce751b138482a6effe280,w16,wS,w25,wS,0xe5dbf2fa3f389c835f378d0d00,w17,w18,w19,0x81da0f84b4edde39a53d6d2e40,w1a,w1b,w1c]⟩,⟨[r2s,r1y,ru,r3,re,r1,r6,rn,r4,r9,rW,r0C,r0m,r8,r1j,r0,rZ],[1,wC,w0t,wL,wd,w5,wu,wJ,w7,w0,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,rn,r4,r2,rx,r9,r1,rr,r1v,r8,r65,rW,r0C,r0m,r1j,r0,rZ],[1,wg,w7,w2s,w0u,w0,w5,w07,wb,w05,wD,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,rx,r1K,r3,rn,r1,r65,r2,rr,r4,r9,rW,r0C,r0m,r1j,r0,rZ],[1,wf,wb,w9,wg,w5,wk,wG,wv,w7,w0,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r8,r1p,rx,r65,r1,r01,r2,rr,r4,rg,rW,r0C,r0m,r1j,r0,rZ],[1,w9,wb,w0u,wD,w5,w9,w0v,w2t,w0,w6,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r1w,rx,r2,r65,r1,rn,r8,rr,r4,r9,rW,r0C,r0m,r1j,r0,rZ],[1,wH,w0w,wG,wk,w5,wI,w15,wv,w7,w0,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r1t,rx,r2,r65,r1,rn,r8,rr,r4,r9,rW,r0C,r0m,r1j,r0,rZ],[1,wC,w0w,w2u,w0n,w5,wJ,w7,wv,w7,w0,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r02,r0t,rk,r3,r1,r2,r0j,ri,r4,rW,r0C,r0m,r0r,r1j,r0,rZ],[1,w0x,w0y,wf,w2v,w5,w2w,w2x,w7,w0,w1,w4,w2,w0z,w3,w6,w1f]⟩,⟨[r2s,r09,r6,r9,r8,r1,r1v,ru,r4,r3,rW,r0C,r0m,rK,r1j,r0,rZ],[5,w2y,0x3311a2704ec1a2e083c94030c0,wh,0x16e4641fa3c1ae5675b0755580,wl,w2z,0xf493bd28963e5efbeef6e9ec0,w1e,0x2114eca1d0242116490d3c5d20,wm,wn,wo,w2A,wp,wq,wt]⟩,⟨[r2s,r1x,r7,rk,r1,r3,rn,r4,r9,rW,r0C,r0m,r6,r1j,r0,rZ],[1,wb,w04,wd,w5,w2B,wg,w7,w0,w1,w4,w2,wD,w3,w6,wa]⟩,⟨[r2s,r09,r1K,r8,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[5,w2y,w2z,w14,0x1396062e08de39e5c4816afb60,wl,wh,w06,wh,wQ,wm,wn,wo,w2A,wp,wq,wt]⟩,⟨[r2s,r09,r1p,r3,ru,r1,r6,re,r4,r9,rW,r0C,r0m,r8,r1j,r0,rZ],[1,w2C,w2D,w2E,w2F,w5,wu,wd,w7,w0,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,r1w,r6,r3,r8,r1,rc,r09,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[95,0x23bd01a532f93c84f970e96a0,0x28a36f82fe3fcb2eaa3c165e900,0x1618559e49df1d1dda905771640,0x19ff2b4d97ce540eba61805a900,0x707131e98d462c206a6815e9a2,w2G,w0o,w2G,0xf69a2dc6e6cff4d607de4b8a00,0xc59568e2b5fde9544d02c1808,0x1225e2fe3279e7bcc867c40c90,0x1e24d44f0abb2b3b69b5740caa,0xcff95a6cbe72a075d30c02d480,0x2eeebac1ac8a935b3293fabfb,0x2f2d3e5a4bb0cd9dad531c2de00,-0xc44384c9ac13c60c0b4d625368]⟩,⟨[r2s,r1k,re,r3,ru,r1,r6,rn,r4,r9,rW,r0C,r0m,r8,r1j,r0,rZ],[1,wH,wd,wL,w0s,w5,wu,wI,w7,w0,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,r1t,r6,r3,r8,r1,rc,r09,r4,r7,rW,r0C,r0m,rK,r1j,r0,rZ],[25,0x477a034a65f27909f2e1d2d4,0xb6dd7b1de457da91e8ef9d7e80,0x63caa1a6c6fec74e6e2fa31110,0x6d75c3cd71b597d2392ebe1f00,0x1d970d22837e4181cb28dd586e,w2H,0x9f4fca8efc11f505b1e30f10,w2H,0x586849c2b5dab259e98b850500,0x33fee5b4ec862fedc36c83c38,0x4c69a0cffcf3cfbc8f2e2bff0,0x7eebe9b898f921d1bd16f61a6,0x36bae1e6b8dacbe91c975f0f80,0xc59c55b634ce368d76a4f75d,0xc6a38d464c2bcd8a6dff9f1200,-0x33a5fa85e9ea4197614a424bd8]⟩,⟨[r2s,r1y,re,r8,ru,r1,r6,rn,r4,r9,rW,r0C,r0m,r3,r1j,r0,rZ],[1,wC,wd,w0,w0t,w5,wu,wJ,w7,w0,w1,w4,w2,wL,w3,w6,wa]⟩,⟨[r2s,r09,r0t,rk,r3,r1,r2,r0j,ri,r4,rW,r0C,r0m,r0r,r1j,r0,rZ],[1,w0A,w0B,wf,w2I,w5,w2J,w0C,w7,w0,w1,w4,w2,wi,w3,w6,w1g]⟩,⟨[r2s,r14,ru,rk,r12,r8,r1,r6,re,rb,rW,r0C,r0m,rc,r1j,r0t,rZ],[1,ws,w0D,w0E,wg,w0F,w5,w0G,w0H,w6,w1,w4,w2,wF,w3,w0I,w1h]⟩,⟨[r2s,r7,rk,r12,ru,r1,r21,re,r5,r0d,rb,rW,r0C,r0m,r2o,r0,rZ],[1,w1Q,wk,w0,w1R,w5,w0,w1S,w8,w7,w0,w1,w4,w2,w3,w9,w1T]⟩,⟨[r2s,ru,rk,r12,r8,r1,r6,re,rb,rc,r14,rW,r0C,r0m,r2o,r20,rZ],[1,w0e,w0f,w0g,w0h,w5,w0i,w0j,w6,wF,ws,w1,w4,w2,w3,wP,w12]⟩,⟨[r2s,rn,rk,rc,r4,r1,r1H,r3,r0t,rW,r0C,r0m,r2,r2o,r0,rZ],[1,wi,wf,w0,w0,w5,wf,w0l,w0k,w1,w4,w2,wG,w3,w6,w13]⟩,⟨[r2s,r6,r7,re,r1,ru,rn,r4,r9,r2x,rW,r0C,r0m,r2o,r0,rZ],[1,w1i,w1j,wd,w5,w1k,wg,w7,w0,wb,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r8,r2,r6,r1,rr,r9f,r4,r9,r00,rW,r0C,r0m,rn,r2o,r0,rZ],[1,w7,0xfd308535376fde4433487880,wT,w5,0xe553631360d7867d9c75ae800,w1d,w7,w0,wb,w1,w4,w2,w9,w3,w6,wa]⟩,⟨[r2s,r0j,rk,r6,r1,r2,r9,ri,r4,r00,rW,r0C,r0m,r0r,r2o,r0,rZ],[1,wh,w1d,wT,w5,w27,w28,w29,w2a,wb,w1,w4,w2,w9,w3,w6,wa]⟩,⟨[r2s,r2N,rk,r6,r1,r2,r4,rg,rj,r00,rW,r0C,r0m,rc,r2o,r0,rZ],[1,w9,w0J,wT,w5,0x76056d253be090323d1b17e80,w0,w7,w1l,wb,w1,w4,w2,w7,w3,w6,wa]⟩,⟨[r2s,re,r7,r6,r1,r0S,rk,r4,r9,r2y,rW,r0C,r0m,r8,r2o,r0,rZ],[1,w0p,w0q,wi,w5,wR,wB,w7,w0,wb,w1,w4,w2,wB,w3,w6,wa]⟩,⟨[r2s,r3,r6,r1,rn,r1v,re,r4,r9,rW,r0C,r0m,r7,r2o,r0,rZ],[1,w05,wD,w5,wg,wb,wd,w7,w0,w1,w4,w2,w04,w3,w6,wa]⟩,⟨[r2s,r1K,rn,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,re,r2o,r0,rZ],[1,wb,wg,w9,w5,w0,wk,w0,w0m,w1,w4,w2,wd,w3,w6,wa]⟩,⟨[r2s,r1p,r3,ru,r1,r6,r8,r4,r9,r02,rW,r0C,r0m,re,r2o,r0,rZ],[11,w2e,w2f,w2g,w2h,w2i,w0r,w2j,w0r,w2d,w2k,w2l,w2m,w2n,w2o,w2p,w2q]⟩,⟨[r2s,ru,r3,re,r1,r6,rn,r4,r9,r1w,rW,r0C,r0m,r8,r2o,r0,rZ],[1,w0s,wL,wd,w5,wu,wI,w7,w0,wH,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,ru,r3,re,r1,r6,rn,r4,r9,r1t,rW,r0C,r0m,r8,r2o,r0,rZ],[1,w0t,wL,wd,w5,wu,wJ,w7,w0,wC,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,r4,r2,rx,r9,r1,rr,r1v,r8,r65,rn,rW,r0C,r0m,r2o,r0,rZ],[1,w7,w2s,w0u,w0,w5,w07,wb,w05,wD,wg,w1,w4,w2,w3,w6,wa]⟩]
theorem Q1:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r2s,r1K,r3,rn,r1,r65,r2,rr,r4,r9,rx,rW,r0C,r0m,r2o,r0,rZ],[1,wb,w9,wg,w5,wk,wG,wv,w7,w0,wf,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r1p,rx,r65,r1,r01,r2,rr,r4,rg,r8,rW,r0C,r0m,r2o,r0,rZ],[1,wb,w0u,wD,w5,w9,w0v,w2t,w0,w6,w9,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,rx,r2,r65,r1,rn,r8,rr,r4,r9,r1w,rW,r0C,r0m,r2o,r0,rZ],[1,w0w,wG,wk,w5,wI,w15,wv,w7,w0,wH,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,rx,r2,r65,r1,rn,r8,rr,r4,r9,r1t,rW,r0C,r0m,r2o,r0,rZ],[1,w0w,w2u,w0n,w5,wJ,w7,wv,w7,w0,wC,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r0t,rk,r3,r1,r2,r0j,ri,r4,r02,rW,r0C,r0m,r0r,r2o,r0,rZ],[1,w0y,wf,w2v,w5,w2w,w2x,w7,w0,w0x,w1,w4,w2,w0z,w3,w6,w1f]⟩,⟨[r2s,r3,r6,r1,rn,r1v,rk,r4,r9,rW,r0C,r0m,r7,r2o,r0,rZ],[1,w2B,wD,w5,wg,wb,wd,w7,w0,w1,w4,w2,w04,w3,w6,wa]⟩,⟨[r2s,r1K,rn,r3,r1,rc,r6,r4,r7,re,rW,r0C,r0m,r2o,r0,rZ],[1,wb,wg,w9,w5,w0,wk,w0,w0m,wd,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r1p,r3,ru,r1,r6,re,r4,r9,r09,rW,r0C,r0m,r8,r2o,r0,rZ],[1,w2D,w2E,w2F,w5,wu,wd,w7,w0,w2C,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,re,r3,ru,r1,r6,rn,r4,r9,r1w,rW,r0C,r0m,r8,r2o,r0,rZ],[1,wd,wL,w0s,w5,wu,wI,w7,w0,wH,w1,w4,w2,w0,w3,w6,wa]⟩,⟨[r2s,re,r8,ru,r1,r6,rn,r4,r9,r1t,rW,r0C,r0m,r3,r2o,r0,rZ],[1,wd,w0,w0t,w5,wu,wJ,w7,w0,wC,w1,w4,w2,wL,w3,w6,wa]⟩,⟨[r2s,r0t,rk,r3,r1,r2,r0j,ri,r4,r09,rW,r0C,r0m,r0r,r2o,r0,rZ],[1,w0B,wf,w2I,w5,w2J,w0C,w7,w0,w0A,w1,w4,w2,wi,w3,w6,w1g]⟩,⟨[r2s,ru,rk,r12,r8,r1,r6,re,rb,r14,rW,r0C,r0m,rc,r2o,r0t,rZ],[1,w0D,w0E,wg,w0F,w5,w0G,w0H,w6,ws,w1,w4,w2,wF,w3,w0I,w1h]⟩,⟨[r2s,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,rW,r0C,r6D,r1j,r20,r50],[1,ws,w0e,w0f,w0g,w0h,w5,w0i,w0j,w6,wF,w1,w4,w2,w3,wP,w12]⟩,⟨[r2s,r14,ru,rk,r12,r8,r1,r6,re,rb,rW,r0C,r6D,rc,r1j,r0t,r50],[1,ws,w0D,w0E,wg,w0F,w5,w0G,w0H,w6,w1,w4,w2,wF,w3,w0I,w1h]⟩,⟨[r2s,r0t,rn,rk,rc,r4,r1,r1H,r3,rW,r0C,r6D,r2,r1j,r0,r50],[1,w0k,wi,wf,w0,w0,w5,wf,w0l,w1,w4,w2,wG,w3,w6,w13]⟩,⟨[r2s,r2x,r6,r7,re,r1,ru,rn,r4,r9,rW,r0C,r6D,r1j,r0,r50],[1,wb,w1i,w1j,wd,w5,w1k,wg,w7,w0,w1,w4,w2,w3,w6,wa]⟩,⟨[r2s,r00,rc,rk,r6,r1,r2,r4,rg,rj,rW,r0C,r6D,rn,r1j,r0,r50],[1,wb,w7,w0J,wT,w5,w2K,w0,w7,w1l,w1,w4,w2,w9,w3,w6,wa]⟩,⟨[r2s,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rW,r0C,r6D,r8,r1j,r0,r50],[1,wb,w0p,w0q,wi,w5,wR,wB,w7,w0,w1,w4,w2,wB,w3,w6,wa]⟩,⟨[r2s,r02,r0t,rk,r2,r1,rc,r4,r3,rW,r0C,r6D,rn,r1j,r0,r50],[1,w0x,w0y,wf,w2L,w5,w0,w0,w2M,w1,w4,w2,w0z,w3,w6,w1f]⟩,⟨[r2s,r09,r0t,rk,r2,r1,rc,r4,r3,rW,r0C,r6D,rn,r1j,r0,r50],[1,w0A,w0B,wf,w2N,w5,w0,w0,w2O,w1,w4,w2,wi,w3,w6,w1g]⟩,⟨[r2s,r14,ru,rk,r12,r8,r1,r6,re,rb,rc,rW,r0C,r6K,r1j,r20,r8b],[1,ws,w0e,w0f,w0g,w0h,w5,w0i,w0j,w6,wF,w1,w4,w2,w3,wP,w1m]⟩,⟨[r2s,r14,ru,rk,r12,r8,r1,r6,re,rb,rW,r0C,r6K,rc,r1j,r0t,r8b],[1,ws,w0D,w0E,wg,w0F,w5,w0G,w0H,w6,w1,w4,w2,wF,w3,w0I,0x34d49eecf938a9d8eee086b98]⟩,⟨[r2s,r0t,rn,rk,rc,r4,r1,r1H,r3,rW,r0C,r6K,r2,r1j,r0,r8b],[1,w0k,wi,wf,w0,w0,w5,wf,w0l,w1,w4,w2,wG,w3,w6,0x44f38c42941a7d21da4eaf598]⟩,⟨[r2s,r2x,r6,r7,re,r1,ru,rn,r4,r9,rW,r0C,r6K,r1j,r0,r8b],[1,wb,w1i,w1j,wd,w5,w1k,wg,w7,w0,w1,w4,w2,w3,w6,ww]⟩,⟨[r2s,r00,rc,rk,r6,r1,r2,r4,rg,rj,rW,r0C,r6K,rn,r1j,r0,r8b],[1,wb,w7,w0J,wT,w5,w2K,w0,w7,w1l,w1,w4,w2,w9,w3,w6,ww]⟩,⟨[r2s,r2y,re,r7,r6,r1,r0S,rk,r4,r9,rW,r0C,r6K,r8,r1j,r0,r8b],[1,wb,w0p,w0q,wi,w5,wR,wB,w7,w0,w1,w4,w2,wB,w3,w6,ww]⟩,⟨[r2s,r02,r0t,rk,r2,r1,rc,r4,r3,rW,r0C,r6K,rn,r1j,r0,r8b],[1,w0x,w0y,wf,w2L,w5,w0,w0,w2M,w1,w4,w2,w0z,w3,w6,0x1e7ef400a33dcdfb9d6b5ab98]⟩,⟨[r2s,r09,r0t,rk,r2,r1,rc,r4,r3,rW,r0C,r6K,rn,r1j,r0,r8b],[1,w0A,w0B,wf,w2N,w5,w0,w0,w2O,w1,w4,w2,wi,w3,w6,0x1ff99765a2a8c106ee87ca498]⟩,⟨[r4g,rd,rZ,r2,r1,ra,rf,r1c,r5,ri,rb,r0c,rF,r7s,r3,r34,r0,r1l],[1,wc,wM,w08,w5,wc,wO,wE,w8,w7,w0,w1,w4,w2,wc,w3,w9,w09]⟩,⟨[r4g,rd,rZ,r2,r33,rf,ra,r0k,r5,ri,rb,r0c,r2h,r7s,r3,r34,r0,r5H],[1,wc,wM,0xe07af45631d8705afadf88480,wE,wO,wc,w5,w8,w7,w0,w1,w4,w2,wc,w3,w9,0x51bbb94063b244d3c8cb8c15e]⟩,⟨[r4g,r5,rd,r1c,rf,r2,r1,ra,r1l,ri,rb,rh,r2h,rdx,r3,r34,r0,rlS],[1,w8,wc,wE,wO,w08,w5,wc,w09,w7,w0,w1,w4,w2,wc,w3,w9,0xa3aaa19b954ea429e907365a]⟩,⟨[r4g,r2z,rq,r3,rr,r18,r2,r5,ry,rfs,rdp,rft,r1n,r0k,r0,r7M],[1,wr,w2P,w7,wv,wj,0x2e55d4b4f57ce69388f07a480,w8,w0,w4,w3,w1,w7,w5,w6,w2]⟩]
theorem Q2:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r4g,rd,rq,ri,r18,ra,r2,rf,r5,r0w,ry,rfs,rdp,rft,r0Z,r0k,r0,r7M],[1,wc,w0a,wx,wj,wc,w0b,w7,w8,-0x17ce4948d479ea733d63948800,w0,w4,w3,w1,wE,w5,w6,w2]⟩,⟨[r4g,r2z,rq,r3,rN,r2,r18,rf,r5,rb,rg,rfs,rdp,rft,r0Z,r0k,r7M],[1,wr,w2P,w0J,w9,w0d,wj,wr,w8,w6,w0,w4,w3,w1,w7,w5,w2]⟩,⟨[r4g,r5,r7,rd,rU,rgE,ra1,r18,ra,rf,r0k,ry,r0c,r2h,r3S,r5R,r0,rdo],[1,w8,w1n,wy,wx,w0b,0xd2362227ee32c28f1004ea980,wj,wy,w7,w5,w0,w1,w4,w2,-0xfcf7406e6cbd24b74e8047f8,w6,w3]⟩,⟨[r4g,r0k,ra1,r2,ry,r5,r18,rgF,rr,r5R,rU,r0c,r2h,r3S,rf,r0,rdo],[1,w5,w7,0x145866aa7765d30d476b744480,w0,w8,wj,wr,wf,0xb5114dc6311471b94fc96868,wx,w1,w4,w2,w7,w6,w3]⟩,⟨[r4g,r3,rlT,ry,r0k,ri,r18,ra,r5R,rd,r2,r7,r0c,r2h,r3S,r5,r0,rdo],[1,w7,wE,w0,w5,wx,wj,wc,wM,wc,wN,wc,w1,w4,w2,w8,w6,w3]⟩,⟨[r4g,r0k,ra1,r2,rd,r5,rN,r18,ra,rg,rr,r5R,rb,r0c,r2h,r3S,rf,rdo],[1,w5,wE,w0b,wc,w8,w9,wj,wc,w0,wO,wM,w6,w1,w4,w2,w7,w3]⟩,⟨[r4g,rcg,rU,rf,r18,ra,r5,r3,r2,rd,ry,r0c,rF,r2o,r0k,r8c,r0,r6e],[1,wE,wx,w2Q,wj,wc,w8,w00,w2R,wc,w0,w1,w4,w2,w5,w3,w6,wM]⟩,⟨[r4g,r5,r7,rd,ris,r18,ri,r0k,r2,ra,ry,r0c,rF,r2o,rit,r8c,r0,r6e],[1,w8,wc,wc,w2S,wj,wx,w5,wN,wc,w0,w1,w4,w2,w7,w3,w6,wM]⟩,⟨[r4g,riu,r7,ri,r0k,r18,r2,r3,rd,ra,ry,r0c,rF,r2o,r5,r8c,r0,r6e],[1,wE,wc,wx,w5,wj,wN,w2S,wc,wc,w0,w1,w4,w2,w8,w3,w6,wM]⟩,⟨[r4g,rcg,rN,r18,rb,ra,r5,rg,r2,r3,rf,r0c,rF,r2o,rd,r8c,r0k,r6e],[1,wE,w9,wj,w6,wc,w8,w0,w2R,w00,w2Q,w1,w4,w2,wc,w3,w5,wM]⟩]
theorem Q7:WidePrice73.allOkay73 17 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r4g,r2,r1c,rf,rj,r0q,r1,rp,r0b,r5,rb,r0c,r2h,rcR,r2z,r34,r0,r1l],[1,0xa8f87e6dac64779b65c092670,0x560c33c8328be406cd269fe98,0x11346a33ddbd3ac05e6f3d25a6,0xa9a8b1ee7008b0d7f7ae5c34c,w2T,w5,w2T,0x59f6267cd7988241d3f9978f2,0x12bda064b49b33784cc5b7a6,w0,w1,w4,w2,0x20c9d2b7d86278dd9acbd1346,w3,w9,0x6bed3c39aeae2cedae25934f0]⟩,⟨[r4g,r2i,r1O,rf,rd,r2,r1,ra,r3,rp,r5,rb,rg,r0c,r2h,rcR,r34,r0,r1l],[1,w1o,wz,wU,we,wV,w5,we,wW,wz,w8,w0,w0K,w1,w4,w2,w3,w9,wA]⟩,⟨[r4g,rd,rZ,rf,r3,r2,r1,ra,rp,r1O,r5,rb,rg,r0c,rF,r7s,r34,r0,r1l],[1,we,wX,wU,wW,wV,w5,we,wz,wz,w8,w0,w0K,w1,w4,w2,w3,w9,wA]⟩,⟨[r4g,r5,rd,r1O,rf,rX,r2,r1,ra,rp,r1l,ry,r3,rh,r2h,rdx,r34,r0,r50],[1,w8,we,wz,w2U,w2V,w2W,w5,we,w1p,wA,w0,w2X,w1,w4,w2,w3,w6,w1o]⟩,⟨[r4g,rN,rd,r1O,rf,r3,r2,r1,ra,rb,r1l,rg,r5,rh,r2h,rdx,r34,rp,r50],[1,w9,we,wz,wU,wW,wV,w5,we,w6,wA,w2Y,w8,w1,w4,w2,w3,wz,w1o]⟩,⟨[r4g,r1q,r0q,rf,r8z,r33,rp,r0k,r2,ri,rb,r0c,r2h,rdx,rj,r34,r0,r8b],[1,w1q,w8,w1r,w1s,wj,w8,w5,w1t,w1u,w0,w1,w4,w2,w1v,w3,w9,0x2107b259c2922536e54a1125a]⟩,⟨[r4g,r1q,r0q,rf,rp,r8z,r33,rb,r0k,ri,r2,r0c,r2h,r5g,rj,r34,r0,riv],[1,w1q,w8,w1r,w8,w1s,wj,w0,w5,w1u,w1t,w1,w4,w2,w1v,w3,w9,w0L]⟩,⟨[r4g,r1q,r0q,rf,rp,r8z,r33,ri,r0k,r2,rb,r0c,r2h,r7s,rj,r34,r0,r66],[1,w1q,w8,w1r,w8,w1s,wj,w1u,w5,w1t,w0,w1,w4,w2,w1v,w3,w9,w0L]⟩,⟨[r4g,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,riw,r4N,reM,r3,r1l,r8E,r0,rdp],[1,wc,w0a,w08,w1w,w5,wc,wO,w8,w7,w0,0x3d66fe80f31d9ba816c45a708,w4,w2,wc,w09,w1,w9,w3]⟩,⟨[r4g,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,reN,rix,rdp,r3,r1l,rbZ,r0,res],[1,wc,w0a,w08,w1w,w5,wc,wO,w8,w7,w0,w2,0x3c6cf704fcb2d2b44c0e86e90,w3,wc,w09,w4,w9,w1]⟩,⟨[r4g,rd,rq,r2,riy,r1,ra,rf,r5,ri,rb,rdp,rT,rbZ,r3,r1l,r8E,r0,r7M],[1,wc,w0a,w08,0x3a58876e63e0a7d3bf1eaa998,w5,wc,wO,w8,w7,w0,w3,w1w,w4,wc,w09,w1,w9,w2]⟩,⟨[r4g,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r1l,rm,r5,rh,r2h,rmH,r34,r0,r50],[1,0x90a2c0d68be03f31d1d301fc0,0x12272a1107b4472c8e670e4600,w0,wK,w7,wy,w5,wy,0x473466e05f8497a13a86f5cc0,0x920af6d137c9276f23dd3e140,-0x691b1113f71961478802754c0,w8,w1,w4,w2,w3,w9,w0M]⟩,⟨[r4g,rf,rm,r7,rX,rd,r1,ra,ret,r1l,r5,rp,ry,r0c,r2h,r3S,r5R,r0,rdo],[1,w7,w1x,0x144594b4412d93c6f33ec63e00,0xb5f07d8353d00d2cbede78480,wy,w5,wy,w1y,w1z,w8,w1p,w0,w1,w4,w2,w0M,w6,w3]⟩,⟨[r4g,r0w,rd,r1l,rU,r2,r5,r1,ra,r28,r5R,rm,ry,r0c,r2h,r3S,rf,r0,rdo],[1,-0x192128b8d0af4406160a2e800,we,wA,wx,0xad901a9b0e404bd5623068c80,w8,w5,we,wY,wX,wY,w0,w1,w4,w2,w7,w6,w3]⟩,⟨[r4g,r5,rd,rlV,r0d,rf,r1,ra,r5R,r3w,r1l,rm,ry,r0c,r2h,r3S,r7,r0,rdo],[1,w8,wy,w1y,wx,w7,w5,wy,w0M,w0b,w1z,w1x,w0,w1,w4,w2,w1n,w6,w3]⟩,⟨[r4g,rN,rm,rb,rX,rd,r1,ra,rg,r1l,r5,r7,rf,r0c,r2h,r3S,r5R,ret,rdo],[1,w9,w1x,w6,w0b,wy,w5,wy,w0,w1z,w8,w1n,w7,w1,w4,w2,w0M,w1y,w3]⟩,⟨[r4g,rf,rm,ra,rd,rX,r2,r1,rp,r5,rdp,ry,r3,rh,r4N,r2n,r1l,r0,r9y],[1,w2U,wY,we,we,w2V,w2W,w5,w1p,w8,w3,w0,w2X,w1,w4,w2,wA,w6,wX]⟩,⟨[r4g,ra,rm,rd,r3,r2,r1,rN,r5,rdp,rb,rg,rf,rh,r4N,r2n,r1l,rp,r9y],[1,we,wY,we,wW,wV,w5,w9,w8,w3,w6,w2Y,wU,w1,w4,w2,wA,wz,wX]⟩,⟨[r4g,rcS,rm,r5,rU,r1E,r1,ra,rr,rcT,r1l,rp,ry,r0c,rF,r2o,r8c,r0,r6e],[1,0x8326c2a2c4a506ba7c63d1380,-0x5c15384c90538e8e0dd1c7560,w8,0x5f06255960392d24d2233b540,0x37f49b032be7b4f8639131720,w5,0x6fe9360657cf69f0c72262e40,0x133d8c9c6cd59cc9b5416e540,0x9da8999df2a611eb4c03aff20,0x77ff45426a3d81fc2f7be2280,0x24209d49646bd995aa4095e40,w0,w1,w4,w2,w3,w6,0x14593c2ebc2c3d80ff8cbbff8]⟩,⟨[r4g,r1E,rm,rcS,rb,rp,r1,ra,rN,r1l,r5,rg,re,r0c,rF,r2o,r8c,rcT,r6e],[5,0x12165cd5e11f1573ecc76ae640,-0x1e9466c6974e233f4d4fb0a2c0,0x26946b3f4fd8de811037039700,wq,0xc7e09f0b62f0dcb608845bc80,wl,0x242cb9abc23e2ae7d98ed5cc80,w1A,0x291b5002159b4604a0d2fb5c40,wg,0x355e3d9a519ae7e815eab4f980,0x267b1938d9ab39936a82dca80,wm,wn,wo,wp,0x31de9c663f3a927fd56b326e40,0x6a8d9010c8129ab76b1007928]⟩,⟨[r4g,r1C,rp,r3,rH,rf,r18,rE,r0k,rm,rb,r2,r0c,r2h,r7c,r34,r0q,r66],[1,ws,w2Z,w30,w31,w32,w33,w34,w5,w35,w6,w36,w1,w4,w2,w3,wP,w1m]⟩,⟨[r4g,rm,reO,rpx,re,rdz,r18,r0k,r4O,r66,r4,r9,r0c,r2h,r7c,r34,r0,rxG],[1,w37,0x1b50b5544e7131bb4907a33b00,0x1038ebded2cf12e668b25e8300,0x6f84ea9d70b5eae019c2ef680,0x2c26aff34bdfbd8084cf08cc80,0x17c927998d48206ff26a4969a2,w5,w37,0x4884c0ce2503e894d50556c58,w7,w0,w1,w4,w2,w3,w6,w8]⟩,⟨[r4g,r13,reO,r2,rp,rj,r1l,r1,rcj,rm,rjX,r4,rg,r0c,r2h,r7c,r34,r0],[1,wb,0x1fb872c979e616608675454c00,w0v,wv,0x195d32dfcd7a309157ee1d6400,0x1bb5c0140e7f7cae87b2ca83c0,w5,0x1af402da38952a05238fe75e00,-0xfdc3964bcf30b30433aa2a600,0x4ac1fa6f56dd73dca1e7211e8,w0,0x2dfddc33cbbe281cfe0e1df800,w1,w4,w2,w3,w6]⟩,⟨[r4g,r13,r3,rf,r2,r18,r0k,rm,r9Q,r4,r9,r0c,r2h,r7c,r3G,r34,r0,r66],[1,wb,wf,wv,0x18c3936a9796a6fbd07f9be280,w38,w5,wf,w0C,w7,w0,w1,w4,w2,wi,w3,w6,ww]⟩,⟨[r4g,rgT,r1Q,rr,r2,r3,r18,r0k,rm,r4,r9,r0c,r2h,r7c,r9Q,r34,r0,r66],[1,wb,0x4c07cbd884392b08a59bd5f00,wv,w0v,w1B,w39,w5,w3a,w7,w0,w1,w4,w2,w1C,w3,w6,ww]⟩,⟨[r4g,rgU,rr,r1Q,r2,rm,r18,r0k,r4,r9,r0c,r2h,r7c,r9Q,r34,r0,r66],[1,wb,w07,w1C,w1D,w3a,w39,w5,w7,w0,w1,w4,w2,w1C,w3,w6,ww]⟩,⟨[r4g,r13,r2,rf,r0w,r18,r0k,rm,r9Q,ri,r4,r0c,r2h,r7c,r28,r34,r0,r66],[1,wb,0x23db5ce01338c5d0b0d4e09a80,0x1c8ad2d4a3b02378ef31b15800,-0x1173095f280e04a40edc6ca000,w38,w5,wf,w0C,w7,w0,w1,w4,w2,wi,w3,w6,ww]⟩,⟨[r4g,r29,rcj,r2,rr,r1,rm,rjX,r4,r9,r0c,r2h,r7c,r34,r0,r0k],[1,wb,w3b,w1D,w07,w3c,w1E,w3d,w7,w0,w1,w4,w2,w3,w6,w3e]⟩,⟨[r4g,rr,r0k,rm,rgT,r40,r18,r2,r4O,r4,r9,r0c,r2h,r7c,r9s,r34,r0,r66],[1,0x111a63af627fbc2b972f6aa800,w5,w1F,wb,0x70c8b49378876c01de12bd800,w1G,0x69f3eabe46c1166d2492b5280,0x76530f8fd16bf38958e2dd000,w7,w0,w1,w4,w2,w3f,w3,w6,ww]⟩,⟨[r4g,rgU,rm,r0k,r1,rcj,rr,r4,r9,r0c,r2h,r7c,r2,r34,r0,rjX],[1,wb,w1E,w3e,w3c,w3b,w07,w7,w0,w1,w4,w2,w1D,w3,w6,w3d]⟩,⟨[r4g,r0K,r7,r0k,rm,r0L,r18,r3,rE,r4,r9,r0c,r2h,r7c,rf,r34,r0,r66],[1,w8,w0N,w5,w0O,w0,w0P,w0Q,w0R,w7,w0,w1,w4,w2,w0S,w3,w6,w0T]⟩,⟨[r4g,r0K,r3,r0k,r0L,rm,r18,r7,rE,r4,r9,r0c,r2h,r7c,rf,r34,r0,r66],[1,w8,w0Q,w5,w0,w0O,w0P,w0N,w0R,w7,w0,w1,w4,w2,w0S,w3,w6,w0T]⟩]
theorem Q3:WidePrice73.allOkay73 18 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r4g,r1C,rp,r3,rH,rf,r18,r0k,rm,rE,rb,r2,r0c,r2h,r7s,r34,r0q,r80],[1,ws,w2Z,w30,w31,w32,w33,w5,w35,w34,w6,w36,w1,w4,w2,w3,wP,w1m]⟩,⟨[r4g,r13,rm,r7,r1Q,r3,r18,r0k,r2,rH,r4,r9,r0c,r2h,r7s,r34,r0,r80],[1,wb,w1F,w1F,0x21bc882137066287f254cee00,0x43f776798fb7fa6af61dafa00,w1G,w5,0x207219485e24947ab3a4e6080,w3f,w7,w0,w1,w4,w2,w3,w6,ww]⟩,⟨[r4g,r29,rf,r0k,r5u,r2,r18,rH,rj,r4,r9,r0c,r2h,r7s,rm,r34,r0,r80],[1,wb,0xa0dd8662af7456b794e3ed000,w5,w3g,0x7dd68f689f8c262263df35480,w1G,w3g,w9,w7,w0,w1,w4,w2,w1E,w3,w6,ww]⟩,⟨[r4g,r0K,rE,r3,rm,r0L,r18,r7,r0k,r4,r9,r0c,r2h,r7s,rf,r34,r0,r80],[1,w8,w0R,w0Q,w0O,w0,w0P,w0N,w5,w7,w0,w1,w4,w2,w0S,w3,w6,w0T]⟩,⟨[r4g,r0K,r7,r0k,r0L,r3,r18,rm,rE,r4,r9,r0c,r2h,r7s,rf,r34,r0,r80],[1,w8,w0N,w5,w0,w0Q,w0P,w0O,w0R,w7,w0,w1,w4,w2,w0S,w3,w6,w0T]⟩,⟨[r4g,rp,rm,r3,r0f,r2,rmK,ra,rf,rd,r5,rb,rg,r0c,r2h,r2n,r34,r0,r7O],[1,wz,wY,wW,w1H,wV,wX,we,wU,we,w8,w0,w0K,w1,w4,w2,w3,w9,w3h]⟩,⟨[r4g,rd,r2,rp,r0f,rm,r3,ra,r5,r7O,rf,rb,rg,rh,r2h,r2n,r34,r0,rmL],[1,we,wV,wz,w1H,wY,wW,we,w8,w3h,wU,w0,w0K,w1,w4,w2,w3,w9,wX]⟩,⟨[r4g,ra8,r0q,r2,rE,r0f,rm,rf,r3,r7O,rH,rp,rb,r0c,r2h,r2n,r34,r0],[1,w0L,w8,w3i,w3j,w1H,w3k,w3l,w3m,w3n,w3o,wK,w0,w1,w4,w2,w3,w9]⟩,⟨[r4g,rp,r1Y,r3,rkH,r2,rm,ra,rf,rd,r5,rb,rg,r0c,r2h,r2n,r34,r0,r7d],[3,0xe48925ee5e2bfdebe6ef2b800,w5,0x12feca018d039c9fe290db7000,w3p,0xd8c3afb85a871981fd8383580,w3q,w0U,0x12f5bb784014cda9049c4800,w0U,w1I,w1B,0x17c7f75fac648e2eafb7607000,w1J,w1K,wZ,w1L,w3r,w3s]⟩,⟨[r4g,r5,r1Y,r2,rp,rX,rm,r3,ra,rf,r7d,ry,rd,rh,r4N,r2n,r34,r0,riz],[3,w1I,w5,0xf1e4d8712b365d88138db1d80,wx,0x192128b8d0af4406160a2e800,w3q,0x116cb775fff8a85f8130388800,w0U,0x1a50847054b090e0a653f3000,w3s,w1B,w0U,w1J,w1K,wZ,w1L,w1A,w3p]⟩,⟨[r4g,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,r4N,r2n,r34,r7,r7d],[3,w3r,w5,0x16529897a931a1621f6b9530c0,0x56f3f074a197b4715d6f974c0,0x1311bfbd0543b16d8b9577b800,-0x56f3f074a197b4715d6f974c0,0xb0fa82d82bb95bd92bdf79410,w3t,w1A,w3t,0x19d69cf460ee4a8c074fa83a40,w1I,w1J,w1K,wZ,w1L,w3u,-0x13466fb5246b3d47d17dbf3fc]⟩,⟨[r4g,rkI,r7d,r2,rE,rf,rm,r0q,r3,r0k,rH,rp,rb,r0c,r2h,r2n,r34,r0],[1,w0L,w3n,w3i,w3j,w3l,w3k,w8,w3m,w5,w3o,wK,w0,w1,w4,w2,w3,w9]⟩,⟨[r4g,rp,rm,r3,rH,reP,rE,ra,r2,rd,r5,rb,rg,r0c,r2h,r2n,r34,r0,r0k],[21,0x2ed116cf2a3b8ebb98742f2c80,-0x147dfdfabf9fff5d99ba183ac0,0x8e429bc7486309c8d0a9a30340,0x3be0de064c0eb89b040b0b15f0,0x10b7d48cc0e94f127b93bc8736,w3u,w3v,0x937bce897cd239e4dc5db75a00,w3v,0x6ac9cb55b714ae657411d1a00,0x42be1f15926cecff688b230400,0x6f7064259d8d233f846477d80,0x2bad275a893d846b8fad12858,0x402fc485c000006b30976ca30,0x6a9d34f738d1455e42ace334e,0xa5fe338492c1b2f1b594cfc9,0x641d2ea05ba3637f1cd0b48600,0x823367bc205ddb6b4326e0ac0]⟩]
theorem Q5:WidePrice73.allOkay73 18 C14=true:=by decide +kernel
abbrev C15:_L:=[⟨[r4g,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rpp,r4N,reM,r1l,ra2,r0,rdp],[1,w0V,w0W,we,w0X,w1M,w5,we,w0Y,w0Z,w8,wK,w0,0x10f6fe3d445c2a4870f967508,w4,w2,wA,w1,w9,w3]⟩,⟨[r4g,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,reN,rpq,rdp,r1l,rgH,r0,res],[1,w0V,w0W,we,w0X,w1M,w5,we,w0Y,w0Z,w8,wK,w0,w2,0xffcf6c14df16154a64393c90,w3,wA,w4,w9,w1]⟩,⟨[r4g,rq,r3,rd,rX,rxr,r1,ra,rf,r2,r5,rp,rb,rdp,r10,rgH,r1l,ra2,r0,r7M],[1,w0V,w0W,we,w0X,0xde8872ab51f36741953b7798,w5,we,w0Y,w0Z,w8,wK,w0,w3,w1M,w4,wA,w1,w9,w2]⟩,⟨[r4g,rq,rx,rd,r0b,r10,r18,ra,rf,r2,r5,rp,rb,r1n,rdp,rgH,r0k,ra2,r0,r7M],[7,0x1444a208cbde22b266b53e0a00,0x2290160abcea242bda253131a0,w3w,0x1091d417f9c656752289030520,0x23f44ea01869d6f24016d50d8,0x1cfb7f8629ee421c7593817ae,w3w,0x4f0ed56e73dd6cd61fd74889a0,0x865b360f7aae1c24a7e0e5d960,w3x,0x8fd13a8061a75bc9005b54360,w3y,0x7ad829d56ec87fb98bfa4460,w3z,0x15654181eaaaaace6587cee10,w3A,w3B,w3C,w3D]⟩,⟨[r4g,rd,rq,r2,rT,rf,ra,r0k,r5,ri,rb,riA,r0Z,rbZ,r8E,r1n,row,r1I,r0,r5H],[1,wc,w0a,0x9f93be33b29489dd9dfeaa756,w3E,w7,wc,w5,w8,0x2d79015e6a83fe972594e254,w0,w2,0x24ccc878477a76758b91a0ad6,w4,w1,0x316e3742700b0e84bb0c982d6,w3,wZ,w9,0x243c95fa0c86c7f082f787e06]⟩]
theorem Qa:WidePrice73.allOkay73 19 C15=true:=by decide +kernel
abbrev C16:_L:=[⟨[r4g,rq,r3,rd,rX,r10,r2,ra,rf,r0k,r5,rp,rb,rpr,r4N,rgH,ra2,rxs,r6b,r0,r5H],[1,w0V,w0W,we,w0X,0x3d06642d5106fd26219b573e,w0Z,we,w0Y,w5,w8,wK,w0,w2,0x152806652feaee2827bd6b2a,0x1bbf6ac3c3e44f1d529d9246,w1,w3,wZ,w9,0x6b204bb03545610a70ad3b95e]⟩,⟨[r4g,r0k,rq,r2,rT,r3,r1D,rd,ra,rf,r0Z,rb,reQ,r1n,r5,rxH,r0g,rhO,rjT,r0,r5H],[1,w5,0x21b3dcf5a5f6e8dd0135e0d60,0x7abfe10b4c17f414a4d83e794,wZ,0x37f3afc21364f0a7d24ff5838,w3E,w3F,w3F,0x2dc04ed8b3596c4b162288fc8,0x2a3a33f9898fd4c75881b478c,w0,w2,0x140897567304763c18b7f6590,w8,w4,0x148b9aa4a03c7ad39256309a0,w3,w1,w9,0x38c8309eacc342c4154db87a6]⟩,⟨[r4g,r0k,rq,r2,rT,r2g,r1D,rd,ra,r3,rf,rbZ,rb,r5,rjT,rpr,r0g,row,rxH,r0,r5H],[7,w3A,0x1e4f637f77c118a18cd5fd1210,0x32c4df8f921db2a330a89d10d0,w3G,0x1181356f7280f9a518954d8a08,0x81587f981348477769ed55482,w3H,w3H,0x1880ebe11a9f1718e90ea56d60,0x13fdd3829c5431915ca371eaa0,w3G,w3y,w3x,w3B,w3D,0xed4ea7692511838c1e607c800,w3z,0x82c3d82acb7d5f54cb16be6c,w3C,0x3030a1836a4d095713c7a0c432]⟩]
theorem Qb:WidePrice73.allOkay73 20 C16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG64Psi73skipdx462a0n0sb
end
open ProximityPrize.SubmissionBinaryLower.GPayG64Psi73skipdx462a0n0sb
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
theorem G64Psi73skipdx462a0n0sb:JRulesB72 .d .skip 64 ⟨1108312669789998179634845080704,1108312669789998179634845080704,-1382480868568020701821019136000,151111291792849768681108352608,727760199977201447250839832992,-878871491770051215931948185600,-224150823179231961361768882592,0,93774593136737018897008210334,1382480868568020701821019136000,25180468839898474294453547520,-251804688398984742944535475200,-317747665602119595768476780608,0,10298807947809655852720047352,15135076718606197896448245104,25139400013896456609882196886⟩ 0 2446301764997134589656041957:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have d:=h.q.he.1
  have u2:=h.q.hr
  have u3:=h.q.hv.2
  have u4:=h.limit
  have u5:=h.q.hv.1
  have u8:=h.q.hi
  have v0:=hz.hw
  have y3:=h.pay.pos
  have w4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v6 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,m,c4,d1⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩
  ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a7,y,a9,c2⟩|⟨a7,y,a9,c2,d6⟩;rcases splitGap53 h.modT (by decide) (0) with a2|a2;exact p16 Q9 0 j erz ezr n u8 y3 a2 u5 m c4 d1 c2 x;exact p16 Q9 1 j re erz ezr n u8 y3 v6 un m c4 d1 c2 a2;rcases splitGap53 h.modT (by decide) (0) with a2|a2;exact p16 Q9 2 j erz ezr n u8 y3 a2 u5 m c4 d1 d6 x;exact p16 Q9 3 j re erz ezr n u8 y3 v6 un a2 m c4 d1 d6
  ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a7,y⟩|⟨a7,y,a9⟩
   ·rcases h.noGPay with a2|⟨a2,b4⟩|a2
    ·exact p17 Q0 0 u5 ez az v0 n a2 u3 y3 um v6 s t m y x j
    ·exact p17 Q0 1 b4 v0 ez az u2 n erz u3 v6 ezr s t m y w4 j
    ·rcases h.fix with l|⟨l,b7,c1⟩
     ·rcases h.zeros60 with ⟨b1,b3⟩|⟨b1,b3⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩
      ·exact vd1 Q6 0 b1 l
      ·exact p17 Q0 2 a2 u4 ez ezr l n b3 d s t m u8 y x j
      ·rcases h.zero67plus with a5|a5|a5|a5|⟨a5,b9⟩|a5|a5|a5;exact vd1 Q6 0 a5 l;exact vd3 Q4 0 a5 b3;exact p17 Q0 3 b2 ezr d erz n v0 b6 l un s t m a5 y x j;exact p17 Q0 4 a5 erz u3 n v0 d l ut s t m u4 y x j;exact p17 Q0 5 a5 un u5 n ezr u4 b9 l erz s t m d y x j;exact p17 Q0 6 a5 u3 u5 ezr l n erz d b6 ut s t m y x j;exact p17 Q0 7 a5 u3 n d erz u5 ezr l s t m u4 y x j;exact p17 Q0 8 a5 l u4 erz u5 n d u3 s t m ezr y x j
      ·rcases h.zero66 with a5|a5|a5|a5
       ·exact vd1 Q6 0 a5 l
       ·exact vd3 Q4 1 b3 a5
       ·rcases h.vCases with a8|⟨a8,c3,d7,d3,d8,d9⟩
        ·rcases h.alignedZero73 b1 b3 with ⟨o,alignedPay⟩|⟨⟨o,c5⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b5|b5;exact p17 Q0 9 b2 u2 d erz n ezr o l u5 s t m b5 y x j;exact p17 Q0 10 b5 u5 d n erz u4 l ut s t m u3 y x j;rcases alignedPay with b5|⟨b5,d4⟩;exact p17 Q0 11 b2 c5 d u2 n ezr erz l u5 s t m b5 y x j;exact p17 Q0 12 u4 d4 u2 u3 n u5 erz l ut s t m d y x j;exact p17 Q0 13 b2 o d n ezr u2 erz l ut s t m u3 y x j;rcases alignedPay with b5|b5;exact p17 Q0 14 o u2 d erz n ezr b2 l u5 s t m b5 y x j;exact p17 Q0 15 b5 erz u3 n u5 u4 d l ut s t m u2 y x j;rcases alignedPay with b5|b5;exact p17 Q0 16 o u2 b2 d n ezr erz l u5 s t m b5 y x j;exact p17 Q0 17 b5 d u4 erz n u5 u3 l ut s t m u2 y x j
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
         exact p17 Q0 18 b2 vr ez erz n u8 ut uv l s t m c3 y x j
       ·rcases h.zero67 with a8|a8|a8|⟨a8,c3⟩|a8|a8|a8;exact vd1 Q6 0 a8 l;exact vd3 Q4 1 b3 a8;exact p17 Q0 19 b2 erz u5 u2 n a5 a8 l ut s t m d y x j;exact p17 Q0 20 b2 c3 a5 u5 u2 n d ezr l s t m erz y x j;exact p17 Q0 21 b2 a8 a5 u2 n u5 d ezr l s t m erz y x j;exact p17 Q0 22 a8 a5 d ezr u2 n b2 l u5 s t m erz y x j;exact p17 Q0 23 a8 a5 u8 d b6 n ut ezr l s t m erz y x j
      ·exact p17 Q0 24 b2 u3 u5 erz n b6 ez l ut s t m u2 y x j
      ·rcases h.vCases with a5|⟨a5,b9,c7,c6,c9,d0⟩
       ·rcases h.neg hz with a8|⟨a8,c3⟩;rcases h.alignedZero73 b1 b3 with ⟨o,alignedPay⟩|⟨⟨o,c5⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b5|b5;exact p17 Q0 25 b2 v0 ut d n o u2 l erz s t m b5 y x j;exact p17 Q0 26 b5 u5 u3 n d u4 l ut s t m erz y x j;rcases alignedPay with b5|⟨b5,d4⟩;exact p17 Q0 27 c5 u2 o d n ezr erz l u5 s t m b5 y x j;exact p17 Q0 28 d4 u4 d n ezr erz l u5 s t m u3 y x j;exact p17 Q0 29 b2 o d v0 n erz u2 l ut s t m u3 y x j;rcases alignedPay with b5|b5;exact p17 Q0 30 o u2 d erz n ezr b2 l u5 s t m b5 y x j;exact p17 Q0 31 b5 v0 d u3 n erz u4 l ut s t m u2 y x j;rcases alignedPay with b5|b5;exact p17 Q1 0 o u2 d erz n ezr b2 l u5 s t m b5 y x j;exact p17 Q1 1 b5 v0 d u3 n erz u4 l ut s t m u2 y x j;rcases h.zero67 with o|o|o|⟨o,c5⟩|o|o|o;exact vd1 Q6 1 l o;exact vd3 Q4 0 o b3;exact p17 Q1 2 u4 l u8 re ut n a5 o u2 a8 s t m y x j;exact p17 Q1 3 re c5 d u4 n a8 u8 a5 l ut s t m y x j;exact p17 Q1 4 u2 o re a8 n av u8 a5 l un s t m y x j;exact p17 Q1 5 o re u8 a8 n u4 u2 a5 l ut s t m y x j;exact p17 Q1 6 o re u8 a8 n u4 u2 a5 l ut s t m y x j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
        exact p17 Q1 7 b2 a2 ez d n u8 vr uv l s t m b9 y x j
      ·rcases h.vCases with a5|⟨a5,b9,c7,c6,c9,d0⟩
       ·rcases h.alignedZero73 b1 b3 with ⟨a8,alignedPay⟩|⟨⟨a8,c3⟩,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩|⟨a8,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q1 8 b2 erz ut u2 n a8 v0 l d s t m o y x j;exact p17 Q1 9 o u5 ez n d u4 l ut s t m erz y x j;rcases alignedPay with o|⟨o,c5⟩;exact p17 Q1 10 b2 c3 u2 d n ezr erz l u5 s t m o y x j;exact p17 Q0 28 c5 u4 d n ezr erz l u5 s t m u3 y x j;exact p17 Q1 11 b2 a8 d v0 n erz u3 l ut s t m u2 y x j;rcases alignedPay with o|o;exact p17 Q1 12 a8 erz d u2 n ezr b2 l u5 s t m o y x j;exact p17 Q1 13 o u3 d v0 n erz u4 l ut s t m u2 y x j;rcases alignedPay with o|o;exact p17 Q1 14 a8 erz d u2 n ezr b2 l u5 s t m o y x j;exact p17 Q1 15 o u3 u2 v0 n erz u4 l ut s t m d y x j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
        exact p17 Q1 16 b2 a2 ez d n u8 vr uv l s t m b9 y x j
     ·exact p17 Q1 17 c1 v0 ez az u2 n erz u3 v6 s t m ezr y a2 j
   ·rcases h.noGPay with a2|⟨a2,b4⟩|a2
    ·exact p17 Q1 18 u5 ez az v0 n a2 u3 y3 um v6 s t m a9 x j
    ·exact p17 Q1 19 v0 ez az u2 n erz u3 v6 ezr b4 s t m a9 w4 j
    ·rcases h.fix with l|⟨l,b7,c1⟩
     ·rcases h.zeros60 with ⟨b1,b3⟩|⟨b1,b3⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩|⟨b1,b3,b6,b2⟩
      ·exact vd1 Q6 0 b1 l
      ·exact p17 Q1 20 u4 ez ezr l n b3 d a2 s t m u8 a9 x j
      ·exact p17 Q1 21 erz u5 u3 n v0 u4 l ut b2 s t m a9 x j
      ·rcases h.zero66 with a5|a5|a5|a5
       ·exact vd1 Q6 0 a5 l
       ·exact vd3 Q4 0 a5 b3
       ·rcases h.vCases with a8|⟨a8,c3,d7,d3,d8,d9⟩
        ·exact p17 Q1 22 u2 u8 erz n a8 a5 l ut b2 s t m u4 a9 x j
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a8
         exact p17 Q1 23 vr ez erz n u8 ut uv l b2 s t m c3 a9 x j
       ·exact p17 Q1 24 a5 ez erz n u8 l un h.q.he.2 b2 s t m ezr a9 x j
      ·exact p17 Q1 25 u3 u5 erz n b6 ez l ut b2 s t m u2 a9 x j
      ·rcases h.vCases with a5|⟨a5,b9,c7,c6,c9,d0⟩
       ·rcases h.neg hz with a8|⟨a8,c3⟩;rcases h.zero67 with o|o|o|⟨o,c5⟩|o|o|o;exact vd1 Q6 1 l o;exact vd3 Q4 0 o b3;exact p17 Q1 26 d erz n u4 o u3 l ut s t m u5 a9 x j;exact p17 Q1 27 c5 u4 d n ezr erz l u5 s t m u3 a9 x j;exact p17 Q1 28 o d v0 n erz u2 l ut b2 s t m u3 a9 x j;exact p17 Q1 29 v0 d u3 n erz u4 l ut o s t m u2 a9 x j;exact p17 Q1 30 v0 d u3 n erz u4 l ut o s t m u2 a9 x j;rcases h.zero67 with o|o|o|⟨o,c5⟩|o|o|o;exact vd1 Q6 1 l o;exact vd3 Q4 0 o b3;exact p17 Q1 31 l u8 re ut n a5 o u2 a8 u4 s t m a9 x j;exact p17 Q2 0 c5 d u4 n a8 u8 a5 l ut re s t m a9 x j;exact p17 Q2 1 o re a8 n av u8 a5 l un u2 s t m a9 x j;exact p17 Q2 2 re u8 a8 n u4 u2 a5 l ut o s t m a9 x j;exact p17 Q2 3 re u8 a8 n u4 u2 a5 l ut o s t m a9 x j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
        exact p17 Q2 4 a2 ez d n u8 vr uv l b2 s t m b9 a9 x j
      ·rcases h.vCases with a5|⟨a5,b9,c7,c6,c9,d0⟩
       ·rcases h.zero67 with a8|a8|a8|⟨a8,c3⟩|a8|a8|a8;exact vd1 Q6 0 a8 l;exact vd3 Q4 0 a8 b3;exact p17 Q2 5 d erz n u4 a8 ez l ut s t m u5 a9 x j;exact p17 Q2 6 c3 u4 d n ezr erz l u5 u3 s t m a9 x j;exact p17 Q2 7 a8 d v0 n erz u3 l ut b2 s t m u2 a9 x j;exact p17 Q2 8 u3 d v0 n erz u4 l ut a8 s t m u2 a9 x j;exact p17 Q2 9 u3 u2 v0 n erz u4 l ut a8 s t m d a9 x j
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
        exact p17 Q2 10 a2 ez d n u8 vr uv l b2 s t m b9 a9 x j
     ·exact p17 Q2 11 v0 ez az u2 n erz u3 v6 c1 s t m ezr a9 a2 j
  ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a7,y⟩
   ·rcases h.noGPay with a2|⟨a2,b4⟩|a2;exact vd8 Q8 0 v0 d az a2 h.b0 u5 u3 h.so j;exact p17 Q2 12 b4 v0 ez az u2 n erz u3 v6 ezr s t m y w4 j;rcases h.zeros60 with ⟨l,b7⟩|⟨l,b7⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩;exact p17 Q2 13 b7 v0 ez az u2 n erz u3 v6 s t m ezr y a2 j;exact p17 Q2 14 a2 u4 ez ezr l n b7 d s t m u8 y x j;exact p17 Q2 15 b8 erz u5 u3 n v0 u4 l ut s t m y x j;exact p17 Q2 16 b8 ezr ez erz n u8 l un h.q.he.2 s t m u4 y x j;exact p17 Q2 17 b8 u3 u5 erz n c1 ez l ut s t m u2 y x j;exact p17 Q2 18 b8 a2 ez u8 n ezr l d s t m u4 y x j;exact p17 Q2 19 b8 a2 ez u8 n ezr l d s t m u4 y x j
  ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a7,y⟩
   ·rcases h.noGPay with a2|⟨a2,b4⟩|a2;exact vd8 Q8 1 h.so v0 d az a2 h.b0 u5 u3 j;exact p17 Q2 20 b4 v0 ez az u2 n erz u3 v6 ezr s t m y w4 j;rcases h.zeros60 with ⟨l,b7⟩|⟨l,b7⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩|⟨l,b7,c1,b8⟩;exact p17 Q2 21 b7 v0 ez az u2 n erz u3 v6 s t m ezr y a2 j;exact p17 Q2 22 a2 u4 ez ezr l n b7 d s t m u8 y x j;exact p17 Q2 23 b8 erz u5 u3 n v0 u4 l ut s t m y x j;exact p17 Q2 24 b8 ezr ez erz n u8 l un h.q.he.2 s t m u4 y x j;exact p17 Q2 25 b8 u3 u5 erz n c1 ez l ut s t m u2 y x j;exact p17 Q2 26 b8 a2 ez u8 n ezr l d s t m u4 y x j;exact p17 Q2 27 b8 a2 ez u8 n ezr l d s t m u4 y x j
  ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨a7,y,a9⟩|⟨a7,y,a9⟩|⟨a7,y⟩;exact p16 Q9 4 ez kwz n u8 uk y3 uv v6 s y m kz a9 x j;exact p16 Q9 5 ez kwz n u8 uk y3 uv v6 s t m kz a9 x j;exact p16 Q9 6 ez kwz n u8 uk y3 uv v6 s t m kz y x a7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have y:=h.q.hX
  have d:=h.pay.pos
  have u0:=h.q.hL
  have u1:=h.q.hc
  have u2:=h.q.he.1
  have u5:=h.q.he.2
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨l,s⟩|⟨l,s⟩|⟨l,s,o⟩|⟨l,s,o⟩|⟨l,s⟩;rcases hf with j|j;exact p18 Q3 0 t j ie u5 u6 u1 av uk d n u0 y s h.q.hK jetCost m hg;exact p18 Q3 1 l j ie h.so t u1 h.b0 u2 av d n un u0 y s jetCost m hg;rcases h.far1 hg more l with j|j;rcases hf with x|x;exact p17 Q2 28 h.so l t u1 h.b0 ie x d uv n u0 j s u2 jetCost m hg;exact p18 Q3 2 h.so l ie u2 t u1 h.b0 av x d n un u0 j s jetCost m hg;exact p17 Q2 29 h.so l t gr ie h.b0 cm d uv n u0 y s u2 jetCost m j;rcases id hp with j|⟨j,a1⟩|j;exact vd3 Q4 2 j l;rcases hf with x|x;exact p17 Q2 30 d h.so x ie t u1 h.b0 hg uv n a1 y o u2 jetCost m l;rcases splitGap53 h.modT (by decide) (0) with a0|a0;exact p18 Q3 3 d h.so x ie h.q.ha t u1 h.b0 av hg a0 u2 a1 y o jetCost m j;exact p18 Q3 4 a0 h.so x ie u2 t u1 h.b0 n hg un d a1 y o jetCost av j;exact p18 Q3 5 hw u6 ie her gr av cm t uv n u0 y o u5 jetCost m j;exact p18 Q3 6 hw u6 ie av her gr n cm uv t u0 y o u5 jetCost m l;exact p18 Q3 7 hw u6 ie av her gr uv cm t n u0 y s u5 jetCost m l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have o:=h.q.he.1
  have u2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨l,a1⟩:=jetCell
    rcases nu with j|j;exact p19 Qa 0 hk o h.so h.q.ha j u2 h.b0 ie s x av n l hX wax1 hg lmu m a1;exact p18 Q3 8 h.so hk s j u2 h.b0 ie x uv n l hX wax1 o hg lmu m a1
   ·obtain ⟨l,a1,d,c2⟩:=jetCell
    rcases nu with j|j;exact p19 Qa 1 hk o h.so h.q.ha j u2 h.b0 ie s x av n wax3 l c2 hg xmu m wax1;exact p18 Q3 9 h.so hk s j u2 h.b0 ie x uv n wax3 l c2 o hg xmu m wax1
   ·obtain ⟨l,a1,d,c2⟩:=jetCell
    rcases nu with j|j;exact p19 Qa 2 hk o h.so h.q.ha l u2 h.b0 ie s x av n c2 j xmu hg lmu m wax3;exact p18 Q3 10 h.so hk s l u2 h.b0 ie x uv n c2 j xmu o hg lmu m wax3
   ·obtain ⟨l,a1,d⟩:=jetCell
    rcases nu with j|j
    ·exact p19 Qa 3 hk re h.so uk j g0x0 h.b0 ie s x av n ur d xmu cm lmu m wax2
    ·have a0:=j
     rcases splitGap53 h.modT (by decide) (0) with b1|b1
     ·rcases h.vCases with a5|⟨a5,b9,c7,c6,c9,d0⟩
      ·exact p17 Q2 31 h.q.hK hk o a5 g0x0 s x b1 wax1 d wax0 ur cm m wax2
      ·have vr:=hv a5
       exact p17 Q7 0 h.so hk uv g0x0 h.b0 s ie x a5 b1 wax1 d wax0 rv cm m wax2
     ·exact p17 Q7 1 h.q.hK hk o b1 s g0x0 ie x n un wax1 d wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with l|l;rcases nu with j|j;exact p20 Qb 0 hk o h.so h.q.ha l s h.b0 ie cm x av n y hX xmu3 lmu3 y3 j m g0x0;exact p20 Qb 1 cm hk s j o l h.so h.b0 ie rv n y ur x xmu3 av y3 lmu3 m g0x0;rcases nu with j|j;exact p20 Qb 2 cm hk s l h.q.ha j h.so h.b0 o ie xmu3 n x lmu y av y3 xmu m g0x0;exact p19 Qa 4 h.so hk s l ie h.b0 cm x uv n y rv xmu3 lmu3 ur y3 j m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have t:=h.q.hL
  have u0:=h.q.hX
  have u1:=h.q.hi
  have u3:=h.pay.pos
  have u4:=h.q.he.1
  have u5:=h.q.hv.1
  have v0:=h.q.hc
  have v2:=h.q.hv.2
  have v3:=h.q.ha
  have v6:=high.w2
  have v9:=h.q.he.2
  have y9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have s : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u8 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact vd8 Q8 2 hw l h.b0 v2 u5 h.so v3 wax0 hg
   ·exact vd8 Q8 3 u5 v3 v2 wax0 h.b0 hw h.so l hg
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨o,m,a9⟩
    ·exact p18 Q3 11 hw u5 u8 av ie h.so v0 h.b0 v3 hg l u3 wax1 u0 wax2 a9 s wax0
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨o,m⟩
    ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (57) with n|n;exact p18 Q3 12 ie l u5 v3 h.so v0 h.b0 n hg u3 av j t u0 wax1 wax0 s m;rcases h.uCases with x|⟨x,b3,b6,b2,d2⟩;rcases h.vCases with d|⟨d,b9,c7,c6,c9,d0⟩;rcases step53 k (35) with a8|a8;exact p17 Q7 2 u3 u5 h.so x a8 n g0x0 h.b0 ie cm j t u0 wax1 wax0 s m;exact p17 Q7 3 cm n u1 j u3 g0x0 a8 d wax0 x t u0 wax1 ie s m;exact p18 Q3 13 d h.so hg x u1 u3 v0 h.b0 b9 wax0 l j t u0 wax1 ie s m;rcases step53 r (59) with d|d;exact p18 Q3 14 u3 h.so d um ie v0 h.b0 wax0 b6 hg l j t u0 wax1 u5 s m;exact p17 Q7 4 u4 d j cm uv g0x0 h.b0 wax0 h.so u1 u5 t u0 wax1 u3 s m;rcases step53 r (57) with n|n;exact p18 Q3 15 j l u8 v3 h.so v0 h.b0 un hg u3 u5 ie t u0 wax1 wax0 n m;rcases h.vCases with x|⟨x,b3,b6,b2,d2,e0⟩;exact p17 Q7 5 cm n u1 h.so u3 j g0x0 h.b0 un x wax0 u8 t u0 wax1 ie m;exact vd2 Qf 0 j un d2
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨o,m,a9,c2⟩
    ·rcases splitGap53 h.modT (by decide) (0) with j|j;exact p18 Q3 16 ie l h.b0 h.so v3 u1 v0 av u3 c2 j u4 wax1 wax2 wax3 hg s wax0;exact p18 Q3 17 h.b0 l h.so u4 u1 v0 j u3 c2 u8 un ie wax1 wax2 wax3 hg av wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨o,m,a9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 h.q.hp (by decide) (22) with n|n;rcases step53 r (44) with x|x;exact vd8 Q8 4 v2 u5 h.so x v3 l h.b0 hg wax0;rcases h.uCases with d|⟨d,b9,c7,c6,c9⟩;rcases h.vCases with a8|⟨a8,c3,d7,d3,d8,d9⟩;exact p18 Q3 18 x l u3 d la v0 h.b0 a8 n hg av j t wax1 wax2 a9 s wax0;exact vd6 Qd 0 v9 l c3 d3 hg n wax0;exact vd9 Qc 0 h.so l v9 u5 c7 h.b0 hg v2 n wax0;rcases h.uCases with x|⟨x,b3,b6,b2,d2⟩;exact p17 Q7 6 n x ie g0x0 h.b0 u3 u4 u1 h.so j t wax1 wax2 cm a9 s wax0;rcases step53 r (46) with d|d;exact vd9 Qc 1 h.b0 l h.so b6 ie d n u5 hg wax0;rcases splitGap53 h.q.hp (by decide) (23) with a8|a8;exact p17 Q7 7 u3 u5 h.so d g0x0 uv cm u1 h.b0 j t wax1 wax2 a8 a9 s wax0;exact p17 Q7 8 a8 u5 uv cm g0x0 u1 u4 h.so h.b0 j t wax1 wax2 u3 a9 s wax0;rcases splitGap53 h.q.hp (by decide) (22) with n|n;rcases step53 r (44) with x|x;exact vd8 Q8 5 v2 u5 h.so v3 l hg h.b0 x wax0;exact p18 Q3 19 la l x u8 av v0 h.b0 j hg u3 un v2 t wax1 wax2 a9 n wax0;exact p17 Q7 9 n j g0x0 u8 h.b0 u3 un u1 u4 ie t wax1 wax2 h.so a9 cm wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨o,m,a9,c2⟩|⟨o,m,a9⟩|⟨o,m,a9⟩|⟨o,m⟩|⟨o,m,a9,c2⟩|⟨o,m,a9⟩|⟨o,m,a9,_⟩|⟨o,m⟩;exact vd3 Q4 25 o wax0;exact vd3 Q4 26 o wax0;exact vd3 Q4 9 o wax0;exact vd3 Q4 15 o wax0;exact vd3 Q4 20 o wax0;exact vd3 Q4 24 o wax0;exact vd3 Q4 27 o wax0;rcases h.mains60 high with ⟨j,b4⟩|⟨j,b4,c8,c0⟩|⟨j,b4,c8,c0⟩|⟨j,b4,c8,c0,d5⟩|⟨j,b4,c8,c0,d5⟩;exact p18 Q3 20 b4 av u4 v6 ie g0x0 lm cm l u8 u1 t u0 y7 m y9 wax0;rcases splitGap53 h.q.hp (by decide) (21) with n|n;rcases step53 r (42) with x|x;exact vd7 Qe 0 lm v2 b4 x u5 hg l v3;rcases h.vCases with d|⟨d,b9,c7,c6,c9,d0⟩;rcases step53 p (478) with a8|a8;exact vd9 Qc 2 c0 b4 v2 l u5 g0x0 v9 a8 n wax0;rcases step53 k (69) with a6|a6;exact p18 Q3 21 l n a6 v2 x g0x0 cm c8 wax0 j ut t u0 y7 m s a8;exact p18 Q3 22 c0 n u1 av v9 hg v0 a6 l eq7 j un t u0 y7 m s;exact vd7 Qe 1 v2 l b9 d hg v6 n v9;rcases h.vCases with x|⟨x,b3,b6,b2,d2,e0⟩;rcases h.highCash64 high with ⟨d,b9⟩|d|⟨d,b9,c7,c6⟩|⟨d,b9,c7,c6⟩;exact vd1 Q6 0 d j;exact p18 Q3 23 c0 u4 ie u1 g0x0 cm l n j ut t u0 y7 d m s wax0;exact p18 Q3 24 c6 b4 x u1 u4 g0x0 cm l j ut t u0 y7 n m s wax0;exact p18 Q3 25 c6 x b4 u1 l g0x0 cm j ut t u0 y7 n m s wax0;exact p18 Q3 26 c0 u1 ie x g0x0 cm l n uv j t u0 y7 b3 m s wax0;rcases h.vCases with n|⟨n,b7,c1,b8,e1,e2⟩;rcases h.highCash64 high with ⟨x,b3⟩|x|⟨x,b3,b6,b2⟩|⟨x,b3,b6,b2⟩;exact vd1 Q6 0 x j;rcases step53 k (69) with d|d;exact vd8 Q8 6 l n lm g0x0 v9 b4 d wax0;exact p18 Q3 27 c0 d u1 n v0 l eq7 j ut t u0 y7 m s cm;exact p18 Q3 28 n cm l b2 b4 g0x0 u1 b6 j ut t u0 y7 b3 m s wax0;rcases step53 k (69) with d|d;exact vd8 Q8 7 lm n g0x0 v9 b4 d l wax0;exact p18 Q3 29 b2 l cm v0 d n j ut t u0 y7 u1 m s eq7;exact vd6 Qd 1 u1 c8 v6 v9 n b7;exact p18 Q3 30 c0 u5 cm l b4 g0x0 u4 lm j ut t u0 y7 ie m s wax0;exact p18 Q3 31 c0 u4 cm b4 l g0x0 u5 lm j ut t u0 y7 ie m s wax0
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨o,m⟩
     ·rcases h.mains60 high with ⟨j,b4⟩|⟨j,b4,c8,c0⟩|⟨j,b4,c8,c0⟩|⟨j,b4,c8,c0,d5⟩|⟨j,b4,c8,c0,d5⟩;exact p18 Q5 0 b4 av u4 v6 ie g0x0 cm l lm u8 u1 t u0 wax1 m y9 ge8;exact p18 Q5 1 c0 l u5 b4 u4 g0x0 cm u1 v6 j ut t u0 wax1 m s ge8;exact p18 Q5 2 c0 ie cm high.w5 u1 g0x0 v6 v9 j ut t u0 wax1 l m s ge8;exact p18 Q5 3 c0 lm u4 l b4 g0x0 u5 cm j ut t u0 wax1 ie m s ge8;exact p18 Q5 4 c0 u5 cm b4 u4 g0x0 l lm j ut t u0 wax1 ie m s ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with o|⟨o,m⟩|o;exact p18 Q5 5 av l u4 g0x1 u1 o h.b0 ie h.so u3 u8 un t u0 y y3 s g0x0;exact p18 Q5 6 h.so u1 av g0x1 l u4 h.b0 u3 g0x0 ie u8 un m u0 y y3 s o;exact p18 Q5 7 o y9 u1 lm g0x1 l ie u4 g0x0 v6 av u8 t u0 y y3 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with o|⟨o,m,a9⟩|o;exact p18 Q5 8 av g0x1 u4 o u1 l h.b0 ie h.so u3 u8 un t u0 y y3 s g0x0;rcases splitGap53 h.modT (by decide) (0) with j|j;exact p18 Q5 9 u3 g0x1 u1 av v3 l u4 h.b0 ie g0x0 j h.so m a9 y y3 s o;exact p18 Q5 10 j g0x1 u1 av u4 l v6 h.b0 u8 h.so un u3 m a9 y y3 u5 g0x0;exact p18 Q5 11 o g0x0 u1 lm ie l y9 u4 cm v6 av u8 t u0 y y3 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact p18 Q5 12 av l u4 v6 g0x1 lm h.b0 u1 h.so u3 u8 un t u0 y y3 s cm
