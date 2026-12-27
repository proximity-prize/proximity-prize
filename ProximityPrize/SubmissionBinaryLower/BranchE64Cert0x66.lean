import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG64Psi73skipex462a0n0sb
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0x10f35519cbca64d326bdbfc00
def w1:_I:=0x73061e101c152d995755c60
def w2:_I:=0x18d506489519654897e2688f
def w3:_I:=0x16d6ef294c105be2d3143d0f
def w4:_I:=0x6aa91ffddea91a4d2d27e9cc
def w5:_I:=0x2a6054c07d79fc0fe0da5f600
def w6:_I:=0x21e6aa339794c9a64d7b7f800
def w7:_I:=0x1b1eee8fac7707b83dfc6600
def w8:_I:=0x86b9f317060655f74fca5000
def w9:_I:=0x196cffa6b1af973cba1c9fa00
def wa:_I:=0xd8f7747d63b83dc1efe3300
def wb:_I:=-0xab37f63abe01a5b8c40b0f44
def wc:_I:=0xbacfcfe054d65871056e7e80
def wd:_I:=0x3b2987c7e8b5f9c4ac716e800
def we:_I:=0x54c0a980faf3f81fc1b4bec00
def wf:_I:=0xd61a6d8f4a71d44ef8dfebe8
def wg:_I:=0x879aa8ce5e53269935edfe00
def wh:_I:=0x43cd54672f29934c9af6ff000
def wi:_I:=0x32afdd3b02d0c75b19128ea00
def wj:_I:=0x10e27aac0b916ec70247df800
def wk:_I:=0x2154d9ff5594d8381e1c790fc
def wl:_I:=0x23f1e96508c69e3feb4acde0
def wm:_I:=0x7232abce7c51cb6e1f65314b
def wn:_I:=0x7c291f6ae97efa6af76c0acb
def wo:_I:=0xd3e1a7c27361ec4f6443dce00
def wp:_I:=-0x35817cf25b6083c9bd4374c54
def wq:_I:=0xab37f63abe01a5b8c40b0f44
def wr:_I:=0x1fbfac1f2354abdc19c816bc
def ws:_I:=0x242b612f0d26cc89628624080
def wt:_I:=0x2a52496507f52f05c27824800
def wu:_I:=0x2a3632ae1ceb94f185b3aec00
def wv:_I:=0x1699c6cd0fb8866ede525500
def ww:_I:=0x4a7f12d9bf4c2fd9c7a739ad
def wx:_I:=0x1942dd945121301e5ef5ef000
def wy:_I:=0x43cd54672f29934c9af6ff00
def wz:_I:=0x5d1031fb804ac36af9ecee000
def wA:_I:=0x197b0b0227346446d87eda800
def wB:_I:=0x31589bc53ebe6bd77b20fd980
def wC:_I:=0x9e346f9b6e0bad0814405300
def wD:_I:=0x5e4d1b7a5b93f170f91d5ab00
def wE:_I:=0x12149f0a72fa05257ea8440
def wF:_I:=0x44dc89b8cbe63999cd62dafc00
def wG:_I:=0xb4ce36687dc43376f292a800
def wH:_I:=0xd5afd08a3e16fabd54ae6798
def wI:_I:=0x10d73e62e0c0cabee9f94a000
def wJ:_I:=0x48527c29cbe81495faa1100
def wK:_I:=0x1e8935b0179e2f6a755cc6d80
def wL:_I:=0xcb67fd358d7cb9e5d0e4fd00
def wM:_I:=0x24293e14e5f40a4afd50880
def wN:_I:=0x5a671b343ee219bb79495400
def wO:_I:=0x2d338d9a1f710cddbca4aa00
def wP:_I:=0x666a4e23ed0663af9f01010
def wQ:_I:=0x3d66af84f0592d11a106eef0
def wR:_I:=0x3260a2db4bfe7bd9994673740
def wS:_I:=0x4c1cdce1b4805e97d32f2e400
def wT:_I:=0xc30e6130f390e9242baa41980
def wU:_I:=0x28b19a7ebd7eaef1f4cb030c0
def wV:_I:=0x7efeb07c8d52af7067205af0
def wW:_I:=0x533f45f8d653357dc89c7d180
def wX:_I:=0x1ebcec06d09489838d62e1a4c
def wY:_I:=0x32d9ff4d635f2e7974393f400
def wZ:_I:=0x515ccbaf05651728b9f53200
def w00:_I:=0x159125a30543f88cc0601520
def w01:_I:=0x4484cd7be43113a8793cb72d
def w02:_I:=0x909d0f0220ee5e105237bfc0
def w03:_I:=0x9c84b37286f5d37de407ecc0
def w04:_I:=0x6e0387154c15283e20aaadc00
def w05:_I:=0x3b61b535bec92ded25fa5a000
def w06:_I:=0x6cba50fafd8799c4a11b57980
def w07:_I:=0xfdbdbc0c0987e52b86140efc
def w08:_I:=0x1450c99d4bc0ff0efedc78680
def w09:_I:=0x8fea3148e3a9f1e46e262d400
def w0a:_I:=0x620639a304917b50747e47be8
def w0b:_I:=0x38124c0db45760bb6c3ddc380
def w0c:_I:=0x32cbf3f1edda616f55d704600
def w0d:_I:=0x7160fb98cc0bc279f8c966680
def w0e:_I:=0x132d29f091c54cc51f9f90d44
def w0f:_I:=0x4c46fef4150ec5b62e55dee00
def w0g:_I:=0x32a7700422b44c5506d79e800
def w0h:_I:=0x7212c23ad1f5c66d356ada50
def w0i:_I:=0x1e07510a4dd1aebc6889996f
def w0j:_I:=0x55d8c5f61baf020071a578dc0
def w0k:_I:=0x1d1002794a95c9d6afdd034c0
def w0l:_I:=0x758609c3eb592173b745ba00
def w0m:_I:=0x952a2016348eaa7554ec3100
def w0n:_I:=0xcddddb8a889e3063fdc0a640
def w0o:_I:=0x127de61d76dfbde6c7cfcb8c0
def w0p:_I:=0x90a4f85397d0292bf542200
def w0q:_I:=0x13c68df36dc175a102880a600
def w0r:_I:=0x74c1e1ec3505f746a3650f100
def w0s:_I:=0x2fdca46160d9b68d3d4844000
def w0t:_I:=0x35e32fac2238fa78960a96a80
def w0u:_I:=0x3b53a9da494460e307981f200
def w0v:_I:=0x1b14f11f7588efad9877225ccc
def w0w:_I:=0x1d348da217216093ef2cc7460
def w0x:_I:=0x5cc92b97c50275497982380cf
def w0y:_I:=0x64e16986ddb72b76e907c8c4f
def w0z:_I:=0xac27584dfdbf90008177237600
def w0A:_I:=-0x2b793584ea3e6b13e9c6cee044
def w0B:_I:=0x84f887a8556cb4b38382f400
def w0C:_I:=0xa9815301f5e7f03f83697d800
def w0D:_I:=0x77027b7925acc5246a777f80
def w0E:_I:=0x13fc85788aa430d2488f17280
def w0F:_I:=0x2702e03cfd8361d408bba6b80
def w0G:_I:=0x97748ecc912e0486d82ca00
def w0H:_I:=0x2bac99208c5c26276524600
def w0I:_I:=0x2cc54fa70524fb2dd4a0d0600
def w0J:_I:=0xbd51b27fb57985a88e37c80
def w0K:_I:=0x126e8153c97f2566411cf00
def w0L:_I:=0x76530f8fd16bf38958e2dd000
def w0M:_I:=0x56fa0fe6c2dea252c98ffd1c0
def w0N:_I:=0x1e01156c8092cf70a3cb1c2c0
def w0O:_I:=0x7100e2014e9aa02a579ba900
def w0P:_I:=0xbbc93c8015a42b3e7f186240
def w0Q:_I:=0x13cf670b8f41f8f183b6bb2c0
def w0R:_I:=0x181b7eb8994d5c31fe35b00
def w0S:_I:=0x8a3cc9f46739987ee8590800
def w0T:_I:=0x10ea960f43660c206fca88544
def w0U:_I:=0x5583fcf44be53860dda721a00
def w0V:_I:=0x4c38f3989f89f8ac0ff3a4000
def w0W:_I:=0x1964926fd1931c36a7e1af800
def w0X:_I:=0x2d9a1080127a75e88d733b800
def w0Y:_I:=0x3e8d6599de44dabbb430fb400
def w0Z:_I:=0xdbd47b6b7cfea734e6e67418
def w10:_I:=0x549cf0bd0ffdd7bc962ee2380
def w11:_I:=0x1cd0dd78a73e7833c1dc2c600
def w12:_I:=0xd3784c69418b62694674e1e8
def w13:_I:=0x59db2a8bb89c8e900a15dd44
def w14:_I:=0x20815d625dfda1189127b3980
def w15:_I:=0x152924b283fa9782e13c12400
def w16:_I:=-0x533f45f8d653357dc89c7d180
def w17:_I:=0x606c808f07ead4cbe13756a80
def w18:_I:=0x92725318da14bc11ced87cd4c
def w19:_I:=-0x1964926fd1931c36a7e1af800
def w1a:_I:=0x7f20fe41786df42fa28f1e200
def w1b:_I:=0x2a4b43b74d32c880b34707100
def w1c:_I:=0x48e98a7095182b7a563726380
def w1d:_I:=-0x879aa8ce5e53269935edfe00
def w1e:_I:=0x13b88297f83ca896e425cf800
def w1f:_I:=0x34d2ac08e5206e72b7d99dbe8
def w1g:_I:=0x18dda1fcff373dc621087aaf0
def w1h:_I:=0x13ad464ecd6c048ecbd73a000
def w1i:_I:=0xe17af0949b6d8ff38b885000
def w1j:_I:=0xe3963e4ca28c51781a445800
def w1k:_I:=0x262d6d3a375414b854e393980
def w1l:_I:=0x781d44293746baf1a22665bc
def w1m:_I:=-0x8e7535b17eb9fc7e38744510
def w1n:_I:=0x4a9b79598fdf9bf5da16ec980
def w1o:_I:=-0x10ea960f43660c206fca88544
def w1p:_I:=-0x16aaa87c041687fedb92c1f44
def w1q:_I:=0x1c40388053a6a80a95e6ea400
def w1r:_I:=0x24efda92566e95a56f4cd6e80
def w1s:_I:=0x15c8f17fd4c6fd9d03e3b96f00
def w1t:_I:=0x6520006a593f54e00b2fdcdf0
def w1u:_I:=0x6cc193d16681777ceaf8fafc0
def w1v:_I:=0x309305ebed9cbff21d157680
def w1w:_I:=0x6c7bba3eb1dc1ee0f7f1980
def w1x:_I:=0x7acd5f09e0b25a23420ddde0
def w1y:_I:=0x4c2af9326d0abf8f505d361fc0
def w1z:_I:=0x94e3a38b0057ce62a2513ff600
def w1A:_I:=0x396e8f79df4c56164815af0400
def w1B:_I:=0x24227e9bcaf7cd1b6bf4b32380
def w1C:_I:=0x1eb357c2782c9688d0837778
def w1D:_I:=0x6a3531b4a80bf8ae76975f60
def w1E:_I:=0x25144a286dcabc8de4bf137400
def w1F:_I:=0x617f57f242a3de3a25a84400
def w1G:_I:=0x409a01f60fc1602f1dfef6f8
def w1H:_I:=0xba74a81bc1b25512aa273d400
def w1I:_I:=0x846d08d9881d33b19eaa6a0c00
def w1J:_I:=0x184982f5f6ce5ff90e8abb40
def w1K:_I:=0x72b09e2a35b079b487d40f40
def w1L:_I:=0x10c933076b3bfdb4cb970f200
def w1M:_I:=0x1ee94f47950f51ba168a84400
def w1N:_I:=-0x9d9206609224d9cc746fb144
def w1O:_I:=0x4446dec29e04427514ab560
def w1P:_I:=0x3f88e67b05494f2549ac49a0
def w1Q:_I:=0x3a60f0f61a82fba351b287880
def w1R:_I:=0x64a4c9492a01b6a5b606a28400
def w1S:_I:=0x1a7c34f84e6c3d89ec887b9c00
def w1T:_I:=-0xa5756dd08f09ea08cfb20444
def w1U:_I:=-0x114b040a25cb419137c35f144
def w1V:_I:=0x36ecb28175c3608fe2c1fe900
def w1W:_I:=0xb82daeba4befe68b53037480
def w1X:_I:=0x15302a603ebcfe07f06d2fb00
def w1Y:_I:=0xdea24bb0cf098d404ec68580
def w1Z:_I:=0x412b334126432166e88bf500
def w20:_I:=0x3048de6c10a193f242b201980
def w21:_I:=0x14c2fae16d5e17a88df054c00
def w22:_I:=0x2d5397a211cbaddba07922780
def w23:_I:=0x1502161ced45402a70ca67580
def w24:_I:=0x4ad3a6c765f2d01e539fd8180
def w25:_I:=0x1cf0a28c134e11c0d2ea25c18
def w26:_I:=0x105b8a39393590567b6eaaaf0
def w27:_I:=0x910e9f4da75ee7fd9ec8ef1
def w28:_I:=0x21b4db8071ec1848ebc0800
def w29:_I:=0x1815be30ed9d3bb91c2b0e980
def w2a:_I:=0x21c4f5581722dd8e048fbf000
def w2b:_I:=0x5dfd2966132b195d56b9862c
def w2c:_I:=0x1348afa1df1d7c971ab378a91
def w2d:_I:=0x1699c6cd0fb8866ede5255000
def w2e:_I:=0x637687f3fcdcf7188421eabc
def w2f:_I:=0x17aa364ff6af30b511c6f9000
def w2g:_I:=0x69784a679eb2735ab82ae200
def w2h:_I:=0xe6c69f4860f88d1ebb456400
def w2i:_I:=0x606dfae2653570c7f8d6c000
def w2j:_I:=0x3e5d2e9c6d12400350348fe00
def w2k:_I:=0x55f87a46b7eacd3775636fbe8
def w2l:_I:=0x238a8dc11cd76d17b2f90b000
def w2m:_I:=0x6b6085391b50b228a8dcce800
def w2n:_I:=0xf9021fb7067232768796e880
def w2o:_I:=0x37e3e3c70563752046abf3880
def w2p:_I:=0x83b4b668c61310ce4870dbbe8
def w2q:_I:=0x5104d92dc34249732f5e4d1e8
def w2r:_I:=0x21d1992a674d96171fe827300
def w2s:_I:=0x5496876e9a659101668e0e200
def w2t:_I:=0x391ae40d723478e372fc1018
def w2u:_I:=0xa722277fab949e4cd62d293c
def w2v:_I:=0x318e3bf06c74a169ba2bd9b4
def w2w:_I:=0x1c322d24de21db007784af600
def w2x:_I:=0xe1916926f10ed803bc257b00
def w2y:_I:=-0xb8a059933b6f7fa85c54c660
def w2z:_I:=0x6a50dacd7c1b70dec053cc2a0
def w2A:_I:=0x2f41a73c3b76395222c665f98
def w2B:_I:=0x77436de2149f08e97e7665e0
def w2C:_I:=0x74fa83c790935682e3ed91fc0
def w2D:_I:=0x2d75aab6becdca2c00618b40
def w2E:_I:=0x12a6397dbf696e5498c65c034
def w2F:_I:=-0x4c2db74f74b954a3f7a50e800
def w2G:_I:=-0x698be8142d92bfd44dcda227c
def w2H:_I:=0xcbff2200ea05a609c7e36088
def w2I:_I:=0x659249bf464c70da9f86be00
def w2J:_I:=0x10bc32581f8a9f9ec23a6365c
def w2K:_I:=0x172302f6a0c41c7a44f451904
def w2L:_I:=0xb612d6bdd378698ff144c6cc
def w2M:_I:=0x2e12adb7d073234a7990edd4
def w2N:_I:=0x1a201ac3241ba1944b6cdf90
def w2O:_I:=0x3909ad2a3858e620926fd1104
def w2P:_I:=0x62e074ace3a2e648f36e684c8
def w2Q:_I:=0x5089053aba8d78b8e1bb0a3c
def w2R:_I:=0xaec3b47a18733ef285d71c94
def w2S:_I:=0x1d89056fc42e4953a6a4d318
def w2T:_I:=0x7574542b1f45ac022bcc97390
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r5X,rwk,rjP],[1,1,4]⟩,⟨[r5X,rwl,rjP],[1,1,4]⟩,⟨[r5X,rwm,rjP],[1,1,4]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem Q9:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rdv,rfP],[1,1]⟩]
theorem Q7:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r75,r4D,r5q,rc4,r94,rfQ,rii],[10,-6,-6,2,12,10,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩]
theorem Qd:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[rb2,rqI,rqJ,rxu,rg,rrJ,rqK,r7],[1,3,1,9,3,6,-1,5]⟩,⟨[r5m,rck,r47,r95,rxv,rqL,rxw,rj],[1,-1,-1,-5,2,1,3,3]⟩]
theorem Qe:WidePrice73.allOkay73 7 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,rkB],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rxx],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rij,r94],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rik,r3,r6o,r6w,r6x,rcQ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[r5m,ra,r7L,ril,r3,rim,r7,rcQ,rin],[6,14,2,10,6,-6,2,12,1]⟩,⟨[r5m,ra,r7L,rg,r8Q,rfR,r7,rio,reL],[6,14,2,6,-6,12,2,10,1]⟩,⟨[r44,r9v,rxy,rip,rj,rxz,rpG,rxA],[12,6,4,8,14,6,12,3]⟩,⟨[rb2,rU,rip,r54,rc1,rxB,rcE,rxC],[4,6,8,14,6,12,12,3]⟩]
theorem Q5:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r2m,r9g,r7q,r2,rg1,r7,rkA,r27,rrK,reL],[2,-6,10,14,6,2,12,6,10,1]⟩,⟨[r2,r4D,rfv,rcf,rkC,riq,rkD,rg,r94,rkE],[2,-6,2,6,6,16,6,14,12,1]⟩,⟨[r9N,ra3,rf7,rf8,r2O,rxD,r43,rxE,rmF,rxF],[1,15,42,25,42,50,20,2,5,10]⟩]
theorem Qc:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r46,r0F,r6,rc,r1,r2,r5,ry,r7,ro,rh,rF,r0],[1,w1m,wx,w6,w4,wB,w7,w0,wx,w1,w3,w2,w5]⟩,⟨[r46,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,rN],[1,w1m,0xca16eca2890980f2f7af7800,wx,0x15453b696f0431971e0088000,w4,wB,w7,w5,0x3b7dcbeca9d2c80162becfc00,w1,w3,w2,w9]⟩,⟨[r46,rk,r0n,r1,r2,r0b,r5,ri,rb,rW,r0C,r1T,r0J,r0,rb6],[1,wd,w6,w4,w1n,wI,w7,0x110f6bd0b6d3fee7638235800,w0,w1,w3,w2,w8,w9,0x7e89bed983dd38195c016f0f]⟩]
theorem Qa:WidePrice73.allOkay73 15 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r46,r7,rk,r7V,ru,r1,r5o,re,r5,r0d,rb,rW,r0C,r0m,r0,rZ],[1,0x24a767d947bf5c0350cd149a80,wu,w0,0xc2c430964709205de25f6c800,w4,w0,0x27d507ce1df54eeae810a88e80,w7,w6,w0,w1,w3,w2,w9,-0x24207f0a5d8fb198465d50944]⟩,⟨[r46,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rW,r0C,r0m,r8M,rZ],[1,wv,w0j,w0k,w0l,w0m,w4,w0n,w0o,w5,wC,w1,w3,w2,wJ,w1o]⟩,⟨[r46,r5c,r0A,rk,rc,r4,r1,r8L,r3,rW,r0C,r0m,r2,r0,rZ],[1,w0p,wi,wd,w0,w0,w4,wd,w0q,w1,w3,w2,wK,w5,w1p]⟩,⟨[r46,rag,rc,r3,r6,r1,ru,r68,r4,rg,rW,r0C,r0m,r26,r0,rZ],[1,wa,0x15c050c37ae6b17f6231cbcc0,0x1511093047338f2d9358500,0x214172c72b23e29fae238b140,w4,0x27a817a969f448daa8139b240,0x199a9388fb4198ebe7c04040,w0,0x999f7535e38995876e818180,w1,w3,w2,wc,w5,wb]⟩,⟨[r46,r7J,r6,re,r1,ru,r3,r4,r9,rW,r0C,r0m,r0A,r0,rZ],[1,wa,0x312b450ba363e15b8829e2ec0,wc,w4,0x1af197d6111c7d3c4b054b540,0x206212043827e3a6bc92d3cc0,w6,w0,w1,w3,w2,wg,w5,wb]⟩,⟨[r46,rjG,rg,r7,r1,rc,r0A,r74,r4,r6,rW,r0C,r0m,r3,r0,rZ],[5,0x2eb3f3f81535961c415b9fa0,w0r,0x98c71f9609ff95137689bf00,wk,0x8f219a771576f3c3136746480,0x64c145b697fcf7b3328ce6e80,0x1519606f19f3fd30599b5f60,we,wD,wl,wm,wn,0x44c00d4b5deaf88c50dc96980,wo,wp]⟩,⟨[r46,rgt,re,r7,rc,r4,r1,r6,r3,r68,r9,rW,r0C,r0m,r0,rZ],[1,wa,wc,0x1c7630057089633bdbedf7080,wy,0x1da9d4ed24a2307183cc0f900,w4,wi,0x26237f7a0a8762db172aef700,wL,wL,w1,w3,w2,w5,wb]⟩,⟨[r46,r7k,re,r1,r3,r6,r7,rc,r4,rW,r0C,r0m,r0A,r0,rZ],[1,wM,wc,w4,w1q,wu,w1r,w0,w0,w1,w3,w2,wN,w5,wb]⟩,⟨[r46,r7l,r4,r0A,r6,r7,r1,r3,re,rW,r0C,r0m,rc,r0,rZ],[1,wE,w0,wO,w0s,0x303cbdf8de4ad8dcde7601680,w4,w6,wc,w1,w3,w2,w0,w5,wb]⟩,⟨[r46,r3K,r8,r3,r6,r1,rc,r6y,r4,r7,rW,r0C,r0m,r26,r0,rZ],[5,wP,0x2001386b3a11ff26e1b050500,0x14b61129cde8dbde22709dce30,w1s,wk,we,wQ,we,0x1448e2dace0e25a7314f75ab40,wl,wm,wn,wR,wo,wp]⟩,⟨[r46,r7J,r7,r3,r1,r6,r0A,r4,r9,rW,r0C,r0m,re,r0,rZ],[1,wa,w0t,w0u,w4,wS,wg,w6,w0,w1,w3,w2,wc,w5,wb]⟩,⟨[r46,r3K,r6W,r3,r8,r1,rc,r6,r4,r7,rW,r0C,r0m,r26,r0,rZ],[5,wP,wQ,w1t,w1u,wk,we,wT,we,wD,wl,wm,wn,wR,wo,wp]⟩,⟨[r46,r0A,r74,r8,re,r1,r7,r6,r4,r9,rW,r0C,r0m,r3,r0,rZ],[1,wg,wa,w0,wc,w4,w1v,wu,w6,w0,w1,w3,w2,wg,w5,wb]⟩,⟨[r46,r3K,r6N,r3,r1,rc,r8,r6,r4,r9,rW,r0C,r0m,re,r0,rZ],[1,w1w,w1w,0x9137d00bff19904674dec240,w4,0x2b83d171385b33538c6c43c0,0x16b4c28f9e29e4078155db640,wu,0x1f2e6d1c840f167114b4bb440,0xe3b1802b844b19dedf6fb840,w1,w3,w2,0x33352711f68331d7cf808080,w5,wb]⟩,⟨[r46,r6q,r8,r3,r6,r1,rc,r3K,r4,r7,rW,r0C,r0m,r26,r0,rZ],[65,w1x,0x53914263c08239901e55c14200,w1y,w1z,w0v,wF,w02,wF,w1A,w0w,w0x,w0y,w1B,w0z,w0A]⟩,⟨[r46,r7k,r6,re,r1,r7,r0A,r3,r4,r9,rW,r0C,r0m,r8,r0,rZ],[1,wM,wu,wc,w4,w1v,wN,wG,w6,w0,w1,w3,w2,w0,w5,wb]⟩,⟨[r46,r6r,r8,r3K,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,r26,r0,rZ],[35,w1C,0x2ac8aaf53a11acc14638632380,w1D,0x2b0afec0ee59f740acbfcdf6e0,0xe951f5fb5711e988d2c74f6e4,w1E,0x55564a856a8f65ffd31a7cb280,w1E,0x2941bc058810b9a16cfcd7ad00,0xfb9d61c33d6e53bf6f0ba120,0x31f62b2a5663c9002dbc4590d,0x3651fdbec6278d8ecc3f44b8d,0x113e41898e785ea9d27a47d800,0x5cb2b965127ad762bbddb0a200,-0x1768a6aa07fa39a842cd83164c]⟩,⟨[r46,r7l,r3,r0A,r6,r1,r7,re,r4,r9,rW,r0C,r0m,r8,r0,rZ],[1,wE,w0,wO,w0s,w4,0xe5613c546b60f3690fa81e80,wc,w6,w0,w1,w3,w2,w0,w5,wb]⟩,⟨[r46,r3K,r0j,rk,r6,r1,r2,r9,ri,r4,rW,r0C,r0m,r9T,r0,rZ],[1,wa,we,0x2e9d2a06f06c9544aa89cf500,w0B,w4,0x4d5081c968992bcd7b0d46c80,0x209599a0932190b37445fa80,0x1dd3f6ff8530978fdef2c0300,0x12fcaeb3d4fc7dde5e021f680,w1,w3,w2,w9,w5,wb]⟩,⟨[r46,r3K,r6,r7,r8,r1,r7I,r6y,r4,r9,rW,r0C,r0m,r3,r0,rZ],[5,wP,w1s,0x9b0cdaaaeafa6a33918ddd340,0x10009c359d08ff9370d828280,wk,wR,wQ,w0C,we,wl,wm,wn,0xf6a0691be399c5c265551e230,wo,wp]⟩,⟨[r46,r3K,r6W,r7I,r7,r8,r1,r3,rc,r4,rW,r0C,r0m,r6,r0,rZ],[5,wP,wQ,wR,wD,0x8004e1ace847fc9b86c14140,wk,w1t,we,we,wl,wm,wn,wT,wo,wp]⟩,⟨[r46,r3K,r6N,r7I,r8,r1,r7,r3,rc,r4,rW,r0C,r0m,r6,r0,rZ],[5,0x2519fca4b6fcfcc3ca738788,w1C,0xc00752835c6bfae94a21e1e0,0x2e607bcde4bc3bf4bd10696a0,wk,wD,0x5b87f4fd93b165d54a06c7898,we,we,wl,wm,wn,wT,wo,wp]⟩,⟨[r46,r6q,r7I,r3,rc,r8,r1,r3K,r4,r7,rW,r0C,r0m,r6,r0,rZ],[65,w1x,w1B,w1y,wF,0xb4c452c2a929f59466c5afb00,w0v,w02,wF,w1A,w0w,w0x,w0y,w1z,w0z,w0A]⟩,⟨[r46,r6r,r7I,r2,r3,r68,r1,r9,rc,r4,rW,r0C,r0m,r6,r0,rZ],[1,wE,0xf0323d7ea4b8c95207f53200,0x35626d9e4fe270e10286b380,0xf9ec9b62b160ffb666bf2c00,w1F,w4,w1F,0xadb5f9aa7a026ef84633b800,0x170b4a98eff4a2b6c91844000,w1,w3,w2,0x23acb96318853ac5f8933b800,w5,wb]⟩,⟨[r46,rah,re,r7,r6,r1,r68,rk,r4,r9,rW,r0C,r0m,r8,r0,rZ],[1,wa,w0D,w0E,wi,w4,wL,wy,w6,w0,w1,w3,w2,wy,w5,wb]⟩,⟨[r46,r5d,ru,r9,r3,r1,r6y,r8,r4,r6,rW,r0C,r0m,r26,r0,rZ],[5,0x33352711f68331d7cf80808,0x5386a7e9906094f11317fda90,we,0xb41a672b4a12c05dfa22cb248,wk,w1G,w0r,w0C,0x11108be2e8a93c4a8e38fad5b0,wl,wm,wn,0x3860dd6f66e1dbb0e39782830,wo,wp]⟩,⟨[r46,r7J,r7,re,r1,r3,r0A,r4,r9,rW,r0C,r0m,r6,r0,rZ],[1,wa,w0t,wc,w4,w0u,wg,w6,w0,w1,w3,w2,wS,w5,wb]⟩,⟨[r46,r6W,r8,rhI,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,r26,r0,rZ],[5,wQ,w1u,wP,0x6f20620bdb64f49c31b6f5f80,wk,we,wT,we,wD,wl,wm,wn,wR,wo,wp]⟩,⟨[r46,r74,r0A,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,re,r0,rZ],[1,wa,wg,w9,w4,w0,wu,w0,w1r,w1,w3,w2,wc,w5,wb]⟩,⟨[r46,r5d,r6N,r3,ru,r1,r6,r8,r4,r9,rW,r0C,r0m,re,r0,rZ],[11,0x28ae65d782b28b945cfa9900,0x6c7bba3eb1dc1ee0f7f19800,0xa1487385c21f40addcc8fca40,0x47c95e9cefffa9a977e80fec0,0x495445fe891442150f0b70bc4,0x1cc5823457d495003e1c771540,w1H,0x174e950378364aa25544e7a800,w1H,0x4f1434ab134e8f596c0af820,0xfb3c46c644b3f2bf11de9fa5,0x11127451e68175a1e86ba7e25,0x6701df4388a3c590f99f57580,0x1d223a445643dd4aea96219200,-0x75b6794862a121ef06c79a7ec]⟩,⟨[r46,r6q,r8,r3,r6,r1,rc,r5d,r4,r7,rW,r0C,r0m,r26,r0,rZ],[125,0x1026807d83f0580bc77fbdbe0,0xab22abd4e846b30518e18c8e00,0x9f8342bb5196770475a66e99c0,0x11c96573f97a5fe39cada595000,0x3414949ef5b891d7af0c7d289c,w1I,w02,w1I,0x6af839b5653e4d23127e835800,0x3829fcadddb65743dfa4e1ae0,0xb26f2c72a23fcddc110e1d053,0xc20041170cd667472298d0dd3,0x559155ea742359828c70c64700,0x14b10961fd449013c0caa091e00,-0x539a533aaec6cdeb37b9667434]⟩,⟨[r46,r7k,ru,r3,re,r1,r6,r0A,r4,r9,rW,r0C,r0m,r8,r0,rZ],[1,wM,w1J,w03,wc,w4,wU,wN,w6,w0,w1,w3,w2,w0,w5,wb]⟩]
theorem Q0:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r46,r6r,r8,r3,r6,r1,rc,r5d,r4,r7,rW,r0C,r0m,r26,r0,rZ],[65,w1G,0x56915fadcdf3e97bc37e48c980,0x5a032e1d704f127d3b7fb61fe0,0x9e7baef7c5e5bd6d637a554b80,w0v,wF,w1D,wF,0x4c9ea6536a68342bca67d9af00,w0w,w0x,w0y,0x2b48afd6e6f9f4bde1bf2464c0,w0z,w0A]⟩,⟨[r46,r7l,ru,r3,re,r1,r6,r0A,r4,r9,rW,r0C,r0m,r8,r0,rZ],[1,wE,w1K,w03,wc,w4,wU,wO,w6,w0,w1,w3,w2,w0,w5,wb]⟩,⟨[r46,r0A,r4,r2,rx,r9,r1,rr,r6y,r8,r65,rW,r0C,r0m,r0,rZ],[1,wg,w6,0x406fdfe3af32f910c2d846580,w1L,w0,w4,w04,wa,w0u,wS,w1,w3,w2,w5,wb]⟩,⟨[r46,rx,r6W,r3,r0A,r1,r65,r2,rr,r4,r9,rW,r0C,r0m,r0,rZ],[1,wd,wa,w9,wg,w4,wu,wK,wz,w6,w0,w1,w3,w2,w5,wb]⟩,⟨[r46,r8,r6N,rx,r65,r1,r4I,r2,rr,r4,rg,rW,r0C,r0m,r0,rZ],[1,w9,wa,w1L,wS,w4,w9,w0F,0x43a33254ce9b2c2e3fd04e600,w0,w5,w1,w3,w2,w5,wb]⟩,⟨[r46,r6q,rx,r2,r65,r1,r0A,r8,rr,r4,r9,rW,r0C,r0m,r0,rZ],[1,wM,w1M,wK,wu,w4,wN,w1q,wz,w6,w0,w1,w3,w2,w5,wb]⟩,⟨[r46,r6r,rx,r2,r65,r1,r0A,r8,rr,r4,r9,rW,r0C,r0m,r0,rZ],[1,wE,w1M,0x242fa7635b8c51062cf15c180,w0s,w4,wO,w6,wz,w6,w0,w1,w3,w2,w5,wb]⟩,⟨[r46,r5d,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r0C,r0m,r9T,r0,rZ],[1,w0G,w0H,wd,0x3cfa5c7a193b2d5673295000,w4,0x5d0e2e1315c68f201752d1f80,0x6a7df467d6145b2ecfff60800,w6,w0,w1,w3,w2,w0I,w5,w1N]⟩,⟨[r46,r4A,r6,r9,r8,r1,r6y,ru,r4,r3,rW,r0C,r0m,r26,r0,rZ],[5,w1O,0x1105e0d01a408ba02bedc01040,we,0x7a176b53695e4c77c90271c80,wk,w1P,0x51869462dcbf74fea4fcf8a40,w0C,0xb06f98b4561605cc304697460,wl,wm,wn,w1Q,wo,wp]⟩,⟨[r46,r7J,r7,rk,r1,r3,r0A,r4,r9,rW,r0C,r0m,r6,r0,rZ],[1,wa,w0t,wc,w4,0x4700a6d84e91c66a17ef07080,wg,w6,w0,w1,w3,w2,wS,w5,wb]⟩,⟨[r46,r4A,r6W,r8,r3,r1,rc,r6,r4,r7,rW,r0C,r0m,r26,r0,rZ],[5,w1O,w1P,w0r,0x6875764ad9f68a1ec2b23a920,wk,we,wT,we,wD,wl,wm,wn,w1Q,wo,wp]⟩,⟨[r46,r4A,r6N,r3,ru,r1,r6,re,r4,r9,rW,r0C,r0m,r8,r0,rZ],[1,0x41170958d11dac2094c4280,0x97e06b24929a91a15b1f080,0xc775ad2b58079fb6f0d78e40,0x9fe42bc4552186924478b940,w4,wU,wc,w6,w0,w1,w3,w2,w0,w5,wb]⟩,⟨[r46,r6q,r6,r3,r8,r1,rc,r4A,r4,r7,rW,r0C,r0m,r26,r0,rZ],[95,0xbe9ab3710fdbed6fdd04dce0,0xd8bcfd654bfee64e3695cca300,0x75d71df6df509b49e301d25cc0,0x8aa63c487ef715a3e20801e300,0x2794c2df35a0c0c2a3c1cfc2b4,w1R,w02,w1R,0x52336497a245519cad4a192e00,0x2aaf4527fa6bdbebe768d47a0,0x879c2c0533a12192c5482a891,0x9370d54ef546c95f05d04cd11,0x45531e243f7b8ad1f10400f180,0xfb9bf736e904489e4710964a00,-0x3f89c45fcc829c7f90c01aaa3c]⟩,⟨[r46,r7k,re,r3,ru,r1,r6,r0A,r4,r9,rW,r0C,r0m,r8,r0,rZ],[1,wM,wc,w03,w1J,w4,wU,wN,w6,w0,w1,w3,w2,w0,w5,wb]⟩,⟨[r46,r6r,r6,r3,r8,r1,rc,r4A,r4,r7,rW,r0C,r0m,r26,r0,rZ],[25,0x17d3566e21fb7dadfba09b9c,0x3cf47e5f4c1d48db4da5347f80,0x21438b3797aa426f7a0fe105b0,0x247c9699d091dd46130f94b500,0xa6a841fcabe83918968e5d4ec,w1S,0x351a98da5405fc573b4bafb0,w1S,0x1d7818963c9e3b734dd92c5700,0xb3b98ef92be1173f98760560,0x23afd5b086d98f9269cf9f677,0x26ccd9d168f7ae416d51c35f7,0x123e4b4ce848eea30987ca5a80,0x4236846cc40e99d8cf55350600,-0x10b8770bbc8e292f0b25147da4]⟩,⟨[r46,r7l,re,r8,ru,r1,r6,r0A,r4,r9,rW,r0C,r0m,r3,r0,rZ],[1,wE,wc,w0,w1K,w4,wU,wO,w6,w0,w1,w3,w2,w03,w5,wb]⟩,⟨[r46,r4A,r5c,rk,r3,r1,r2,r0j,ri,r4,rW,r0C,r0m,r9T,r0,rZ],[1,w0J,w0K,wd,0x40ec103217adb574a0ca7980,w4,0x600374dd149c7536b98bb1180,w0L,w6,w0,w1,w3,w2,wi,w5,w1T]⟩,⟨[r46,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rW,r0C,r0m,rc,r5c,rZ],[1,wv,w0M,w0N,wg,w0O,w4,w0P,w0Q,w5,w1,w3,w2,wC,w0R,w1U]⟩,⟨[r46,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rW,r0C,r6D,r8M,r50],[1,wv,w0j,w0k,w0l,w0m,w4,w0n,w0o,w5,wC,w1,w3,w2,wJ,w1o]⟩,⟨[r46,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rW,r0C,r6D,rc,r5c,r50],[1,wv,w0M,w0N,wg,w0O,w4,w0P,w0Q,w5,w1,w3,w2,wC,w0R,w1U]⟩,⟨[r46,r5c,r0A,rk,rc,r4,r1,r8L,r3,rW,r0C,r6D,r2,r0,r50],[1,w0p,wi,wd,w0,w0,w4,wd,w0q,w1,w3,w2,wK,w5,w1p]⟩,⟨[r46,rag,r6,r7,re,r1,ru,r0A,r4,r9,rW,r0C,r6D,r0,r50],[1,wa,w1V,w1W,wc,w4,w1X,wg,w6,w0,w1,w3,w2,w5,wb]⟩,⟨[r46,r3K,rc,rk,r6,r1,r2,r4,rg,rj,rW,r0C,r6D,r0A,r0,r50],[1,wa,w6,w0S,w0B,w4,w1Y,w0,w6,w1Z,w1,w3,w2,w9,w5,wb]⟩,⟨[r46,rah,re,r7,r6,r1,r68,rk,r4,r9,rW,r0C,r6D,r8,r0,r50],[1,wa,w0D,w0E,wi,w4,wL,wy,w6,w0,w1,w3,w2,wy,w5,wb]⟩,⟨[r46,r5d,r5c,rk,r2,r1,rc,r4,r3,rW,r0C,r6D,r0A,r0,r50],[1,w0G,w0H,wd,w20,w4,w0,w0,w21,w1,w3,w2,w0I,w5,w1N]⟩,⟨[r46,r4A,r5c,rk,r2,r1,rc,r4,r3,rW,r0C,r6D,r0A,r0,r50],[1,w0J,w0K,wd,w22,w4,w0,w0,w23,w1,w3,w2,wi,w5,w1T]⟩,⟨[r46,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rc,rW,r0C,r6K,r8M,r8b],[1,wv,w0j,w0k,w0l,w0m,w4,w0n,w0o,w5,wC,w1,w3,w2,wJ,w0T]⟩,⟨[r46,r7U,ru,rk,r7V,r8,r1,r6,re,rb,rW,r0C,r6K,rc,r5c,r8b],[1,wv,w0M,w0N,wg,w0O,w4,w0P,w0Q,w5,w1,w3,w2,wC,w0R,0x114b040a25cb419137c35f144]⟩,⟨[r46,r5c,r0A,rk,rc,r4,r1,r8L,r3,rW,r0C,r6K,r2,r0,r8b],[1,w0p,wi,wd,w0,w0,w4,wd,w0q,w1,w3,w2,wK,w5,0x16aaa87c041687fedb92c1f44]⟩,⟨[r46,rag,r6,r7,re,r1,ru,r0A,r4,r9,rW,r0C,r6K,r0,r8b],[1,wa,w1V,w1W,wc,w4,w1X,wg,w6,w0,w1,w3,w2,w5,wq]⟩,⟨[r46,r3K,rc,rk,r6,r1,r2,r4,rg,rj,rW,r0C,r6K,r0A,r0,r8b],[1,wa,w6,w0S,w0B,w4,w1Y,w0,w6,w1Z,w1,w3,w2,w9,w5,wq]⟩,⟨[r46,rah,re,r7,r6,r1,r68,rk,r4,r9,rW,r0C,r6K,r8,r0,r8b],[1,wa,w0D,w0E,wi,w4,wL,wy,w6,w0,w1,w3,w2,wy,w5,wq]⟩]
theorem Q1:WidePrice73.allOkay73 16 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r46,r5d,r5c,rk,r2,r1,rc,r4,r3,rW,r0C,r6K,r0A,r0,r8b],[1,w0G,w0H,wd,w20,w4,w0,w0,w21,w1,w3,w2,w0I,w5,0x9d9206609224d9cc746fb144]⟩,⟨[r46,r4A,r5c,rk,r2,r1,rc,r4,r3,rW,r0C,r6K,r0A,r0,r8b],[1,w0J,w0K,wd,w22,w4,w0,w0,w23,w1,w3,w2,wi,w5,0xa5756dd08f09ea08cfb20444]⟩,⟨[r4p,rd,rZ,r2,r8z,r33,ra,rf,r5,ri,rb,r0c,rF,r7s,r3,r0,r0k],[1,w8,wr,w24,w25,wf,w8,wA,w7,w6,w0,w1,w3,w2,0x255c41bd83ae772047e6cac18,w9,w4]⟩,⟨[r4p,rd,rZ,r2,r33,rf,ra,r0k,r5,ri,rb,r0c,r2h,r7s,r3,r0,r5H],[1,w8,wr,w24,wt,wA,w8,w4,w7,w6,w0,w1,w3,w2,w8,w9,w25]⟩,⟨[r4p,r5,rd,rf,r8z,r33,ra,r1,r0k,r2,rb,rh,r2h,rdx,r0d,r0,rlS],[1,w7,w8,w05,wA,wI,w8,0x3759789ec19ad79fa6b4b418,0x334fa75f1d0e42ad867335b4,w06,w0,w1,w3,w2,w6,w9,0x2abf66ba9bf783fdaddf22f1]⟩,⟨[r4p,r2z,rq,r3,rr,r18,r2,r5,ry,r0k,rft,r1n,rfs,r0,r7M],[1,wx,w26,w6,wz,wf,0xf71f191a729a2312da57e180,w7,w0,w4,w1,w6,w3,w5,w2]⟩,⟨[r4p,rd,rq,ri,r18,ra,r2,rf,r5,r0w,ry,r0k,rft,r0Z,rfs,r0,r7M],[1,w8,wV,wh,wf,w8,wW,w6,w7,-0x7ef6dc2f17df8d1147686d800,w0,w4,w1,wt,w3,w5,w2]⟩,⟨[r4p,r2z,rq,r3,rN,r2,r18,rf,r5,rb,rg,r0k,rft,r0Z,rfs,r7M],[1,wx,w26,w0S,w9,w1n,wf,wx,w7,w5,w0,w4,w1,w6,w3,w2]⟩,⟨[r4p,r5,r7,rd,rU,rgE,ra1,r18,ra,rf,r0k,ry,r0c,r2h,r3S,r0,r5R],[1,w7,w0U,ws,wh,wW,0x46120b62a4bb962fb001a3880,wf,ws,w6,w4,w0,w1,w3,w2,w5,-0x4f3f5bd74fc4f0cb9c5de564]⟩,⟨[r4p,r0k,ra1,r2,ry,r5,r18,rgF,rr,r5R,rU,r0c,r2h,r3S,r0,rf],[1,w4,w6,0x6c82238d2774659c27926c180,w0,w7,wf,wx,wd,0x416e28e4e4d64159edbaaabc,wh,w1,w3,w2,w5,w6]⟩,⟨[r4p,r3,rlT,ry,r0k,ri,r18,ra,r5R,rd,r2,r7,r0c,r2h,r3S,r5,r0],[1,w6,wt,w0,w4,wh,wf,w8,wr,w8,wB,w8,w1,w3,w2,w7,w5]⟩,⟨[r4p,r0k,ra1,r2,rd,r5,rN,r18,ra,rg,rr,r5R,rb,r0c,r2h,r3S,rf],[1,w4,wt,wW,w8,w7,w9,wf,w8,w0,wA,wr,w5,w1,w3,w2,w6]⟩,⟨[r4p,rov,rf,rd,r18,ra,r5,ry,r2,r0k,r3,rh,r4N,r2n,rU,r0,r9y],[1,wt,w05,w8,wf,w8,w7,w0,w06,w4,wI,w1,w3,w2,wh,w5,wr]⟩,⟨[r4p,r3,rxn,ri,rd,r2,r18,r7,r0k,ra,ry,rh,r4N,r2n,r5,r0,r9y],[1,w0V,wt,wh,w8,wB,wf,w8,w4,w8,w0,w1,w3,w2,w7,w5,wr]⟩,⟨[r4p,rcg,rU,rf,r18,ra,r5,r3,r2,rd,ry,r0c,rF,r2o,r0k,r0,r6e],[1,wt,wh,w05,wf,w8,w7,wI,w06,w8,w0,w1,w3,w2,w4,w5,wr]⟩,⟨[r4p,r5,r7,rd,ris,r18,ri,r0k,r2,ra,ry,r0c,rF,r2o,rit,r0,r6e],[1,w7,w8,w8,w0V,wf,wh,w4,wB,w8,w0,w1,w3,w2,w6,w5,wr]⟩,⟨[r4p,riu,r7,ri,r0k,r18,r2,r3,rd,ra,ry,r0c,rF,r2o,r5,r0,r6e],[1,wt,w8,wh,w4,wf,wB,w0V,w8,w8,w0,w1,w3,w2,w7,w5,wr]⟩,⟨[r4p,rcg,rN,r18,rb,ra,r5,rg,r2,r3,rf,r0c,rF,r2o,rd,r0k,r6e],[1,wt,w9,wf,w5,w8,w7,w0,w06,wI,w05,w1,w3,w2,w8,w4,wr]⟩]
theorem Q3:WidePrice73.allOkay73 16 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r4p,r2,r1c,rf,rj,r20,r1,r01,r0b,r5,rb,r0c,r2h,rcR,ri,r0,r1l],[1,0x55b3e95f4ba8876c748b3c3f7,0x1fa26fb660f74e0657005bc3c,0x5c5b321278fe5a92ea165a92e,0x39e3793f93c232049efc1223d,w27,w4,w27,0x200f8d0bf4f9a2fe42675a34c,0x120e049ad2011938640fd70f,w0,w1,w3,w2,0x23f149b9a509f01237ca7e1,w9,0x2b38a693ef5ced22eba03a2c4]⟩,⟨[r4p,r2i,r9X,rf,rd,r2,r1,ra,r3,r01,r5,rb,rg,r0c,r2h,rcR,r0,r1l],[1,0x18f7751a3d90c73ebc7ab10f,w0W,w28,wj,w29,w4,wj,w2a,w0W,w7,w0,0x2a470d1bdd248afdaa298f000,w1,w3,w2,w9,wX]⟩,⟨[r4p,r1q,r20,rf,r8z,r33,r01,r0k,r2,ri,rb,r0c,r2h,rdx,rj,r0,r8b],[1,w0X,w7,w0Y,w0Z,wf,w7,w4,w10,w11,w0,w1,w3,w2,w12,w9,0xa45a3d6577e8be69d1bd16f1]⟩,⟨[r4p,r1q,r20,rf,r01,r8z,r33,rb,r0k,ri,r2,r0c,r2h,r5g,rj,r0,riv],[1,w0X,w7,w0Y,w7,w0Z,wf,w0,w4,w11,w10,w1,w3,w2,w12,w9,w13]⟩,⟨[r4p,r66,r20,rf,r01,r8z,r33,ri,r0k,r2,rb,r0c,r2h,r7s,rj,r0,r1q],[1,w13,w7,w0Y,w7,w0Z,wf,w11,w4,w10,w0,w1,w3,w2,w12,w9,w0X]⟩,⟨[r4p,rd,rq,r2,r4b,r1,ra,rf,r5,ri,rb,roi,r4N,reM,rbl,r3,r0,r1l],[1,w8,wV,w14,w15,w4,w8,wA,w7,w6,w0,0x14b61e9473de825547e4bc7a0,w3,w2,w1,w8,w9,0x409859f13d58af21c28fcba4c]⟩,⟨[r4p,rd,rq,r2,r4b,r18,ra,rf,r5,ri,rb,reN,rbl,r0k,r3,rbY,r0,rhM],[1,w8,wV,w14,w15,w2b,w8,wA,w7,w6,w0,w2,w1,w4,w8,w3,w9,w2c]⟩,⟨[r4p,rd,rq,r2,rhM,r18,ra,rf,r5,ri,rb,r0k,r4b,rbY,r3,rbl,r0,r7M],[1,w8,wV,w14,w2c,w2b,w8,wA,w7,w6,w0,w4,w15,w3,w8,w1,w9,w2]⟩,⟨[r4p,r5W,r7,rb,r01,rf,rd,r1,ra,r2P,r1l,r16,r5,rh,r2h,rmH,r0,r50],[1,0x3036404783f56a65f09bab540,0x60d0e05ad3c17b984cd04c200,w0,wG,w6,ws,w4,ws,0x17bc224aca8187e068d7a7440,0x3205d289d229e745eda1262cc,-0x230905b1525dcb17d800d1c40,w7,w1,w3,w2,w9,w07]⟩,⟨[r4p,rf,r16,r7,r2P,rd,r1,ra,ret,r1l,r5,r01,ry,r0c,r2h,r3S,r0,r5R],[1,w6,w16,0x6c1dc3c15b9dbecfbbf976a00,0x3ca57f2bc69aaf0eea4a28180,ws,w4,ws,w17,w18,w7,w2d,w0,w1,w3,w2,w5,w07]⟩,⟨[r4p,r0w,rd,r1l,rU,r2,r5,r1,ra,r0r,r5R,r16,ry,r0c,r2h,r3S,r0,rf],[1,-0x86062e8458fc1575cae0f800,wj,wX,wh,0x39dab38904c0194720bacd980,w7,w4,wj,w19,w2e,w19,w0,w1,w3,w2,w5,w6]⟩,⟨[r4p,r5,rd,rlV,r0d,rf,r1,ra,r5R,r9c,r1l,r16,ry,r0c,r2h,r3S,r7,r0],[1,w7,ws,w17,wh,w6,w4,ws,w07,wW,w18,w16,w0,w1,w3,w2,w0U,w5]⟩,⟨[r4p,rN,r16,rb,r2P,rd,r1,ra,rg,r1l,r5,r7,rf,r0c,r2h,r3S,ret,r5R],[1,w9,w16,w5,wW,ws,w4,ws,w0,w18,w7,w0U,w6,w1,w3,w2,w17,w07]⟩,⟨[r4p,rrL,r16,r2P,ra,rd,r1,r01,r5,r1l,r83,r7,ry,rh,r4N,r2n,r0,r9y],[1,0x2428b035a2f80fcc7474c07f0,-0x2f1695c3335b25b15427bc990,0x163ac8f4183f591c4edc269a0,0x1a5fd71f378cb8160d587a320,0x15dbcb1b20c62bc9bf65f8340,w4,w2d,w7,0x4a20f2ad94249c78e5eefbd6c,0x24206020b63462626f940ff0,0x1a00d94640138ac37de24bcc0,w0,w1,w3,w2,w5,0x9d513b7d019d105fa4dcb854]⟩,⟨[r4p,rd,r16,r1l,r9c,ra,r1,r2,rxq,r5,r7,ry,rh,r4N,r2n,ri,r0,r9y],[1,w2f,-0x2dbbc55b92ec6200d65efc000,0x476b51de53471517ea5d7aa4c,0x2dbbc55b92ec6200d65efc000,w2f,w4,0x39cd669abd209d6a4c201980,w6,w7,0x4565fbab899b92b5e825f5000,w0,w1,w3,w2,wh,w5,0x99b4651355cb0689001ab6bc]⟩,⟨[r4p,ra,r16,rd,r3,r2,r1,rN,r5,r1l,rb,rg,rf,rh,r4N,r2n,r01,r9y],[1,wj,w19,wj,w2a,w29,w4,w9,w7,wX,w5,0x5d210c694083b9771e62ce400,w28,w1,w3,w2,w0W,w2e]⟩,⟨[r4p,rcS,r16,r5,rU,r83,r1,ra,rr,rcT,r1l,r01,ry,r0c,rF,r2o,r0,r6e],[1,0x2bb79636418c57937ecbf0680,-0x1eb1bd6edac684da049b42720,w7,0x1facb71dcabdb9b6f0b6691c0,0x12a6de5663f7e6fd7685bb260,w4,0x254dbcacc7efcdfaed0b764c0,0x669d989799c899891c07a1c0,0x348d8889fb8cb0a3c4013aa60,0x29574204e2fb5aca46d60788c,0xc0adf1876ce9ddc8e15874c0,w0,w1,w3,w2,w5,0x7199a546c010b8cc2610c7ec]⟩,⟨[r4p,r83,r16,rcS,rb,r01,r1,ra,rN,r1l,r5,rg,re,r0c,rF,r2o,rcT,r6e],[5,0x60774474b0a5c7bf997ce4cc0,-0xa31779787c4b66a6f1a903640,0xcdc23bfc5484a2b0567abdd00,wo,0x42a03503cba59ee7582c1e980,wk,0xc0ee88e9614b8f7f32f9c9980,w1a,0xe1f1d6b4dbbe62bd176f93ffc,wg,0x11ca1488c5de4d4d5ca391a880,0xcd3b312f33913312380f4380,wl,wm,wn,0x109f89776a68db7ff1ce6624c0,0x251a7a087a6c5c25f0555d00c]⟩,⟨[r4p,r14,r01,r3,rH,rf,r18,r4f,r0k,r16,rb,r2,r0c,r2h,r7c,r20,r66],[1,wv,w2g,w2h,w2i,w2j,w2k,w2l,w4,w2m,w5,w2n,w1,w3,w2,wJ,w0T]⟩,⟨[r4p,r16,reO,rpx,re,rdz,r18,r0k,rj7,r66,r4,r9,r0c,r2h,r7c,r0,rxG],[1,w2o,0x91ae71c1a25bb3e6dad366900,0x5684e9f9b9a5ba222e61f8100,0x252c4e347ae74e4ab340fa780,0xeb78ffbc3f53f2ad6efad9980,0x7d296e66ff6e07857ce5e5ce8,w4,w2o,0x17db0f553464567a847a4f184,w6,w0,w1,w3,w2,w5,w7]⟩,⟨[r4p,r8h,reO,r2,r01,rj,r1l,r1,rcj,r16,rjX,r4,rg,r0c,r2h,r7c,r0],[1,wa,0xa92d0edd34cb2202cd1c1c400,w0F,wz,0x874664a99d36585c7fa09cc00,0x9520d604623973190abb9ee4c,w4,0x8fc00f36831b8ac612ff7ca00,-0x5496876e9a659101668e0e200,0x193c8469f4e6c855f87f2e33c,w0,0xf549ebbee94b809aa04b4a800,w1,w3,w2,w5]⟩,⟨[r4p,r8h,r3,rf,r2,r18,r0k,r16,r9Q,r4,r9,r0c,r2h,r7c,rK,r0,r66],[1,wa,wd,wz,0x841312387dce253f02a894b80,w2p,w4,wd,w0L,w6,w0,w1,w3,w2,wi,w5,wq]⟩,⟨[r4p,rxI,rak,rr,r2,r3,r18,r0k,r16,r4,r9,r0c,r2h,r7c,r9Q,r0,r66],[1,wa,0x1957ee9d816863ad8c8947500,wz,w0F,wY,w2q,w4,w2r,w6,w0,w1,w3,w2,w1b,w5,wq]⟩,⟨[r4p,rxJ,rr,rak,r2,r16,r18,r0k,r4,r9,r0c,r2h,r7c,r9Q,r0,r66],[1,wa,w04,w1b,w1c,w2r,w2q,w4,w6,w0,w1,w3,w2,w1b,w5,wq]⟩,⟨[r4p,r8h,r2,rf,r0w,r18,r0k,r16,r9Q,ri,r4,r0c,r2h,r7c,r0r,r0,r66],[1,wa,0xbf3c9a0066841f03af1a03380,0x9839b9c36900bd2fa65e5c800,-0x5d1031fb804ac36af9ecee000,w2p,w4,wd,w0L,w6,w0,w1,w3,w2,wi,w5,wq]⟩,⟨[r4p,ral,rcj,r2,rr,r1,r16,rjX,r4,r9,r0c,r2h,r7c,r0,r0k],[1,wa,w2s,w1c,w04,w2t,w1d,w2u,w6,w0,w1,w3,w2,w5,w2v]⟩,⟨[r4p,rr,r0k,r16,rxI,r40,r18,r2,rj7,r4,r9,r0c,r2h,r7c,ruU,r0,r66],[1,0x5b3768fcb7fe963dd0fce3800,w4,w1e,wa,0x25983c31282d24009f5b94800,w1f,0x23514e3f6ceb0779b6db91b80,0x2771052ff079512dc84b9f000,w6,w0,w1,w3,w2,w2w,w5,wq]⟩,⟨[r4p,rxJ,r16,r0k,r1,rcj,rr,r4,r9,r0c,r2h,r7c,r2,r0,rjX],[1,wa,w1d,w2v,w2t,w2s,w04,w6,w0,w1,w3,w2,w1c,w5,w2u]⟩,⟨[r4p,r70,r7,r0k,r16,r71,r18,r3,r4f,r4,r9,r0c,r2h,r7c,rf,r0,r66],[1,w7,w08,w4,w09,w0,w0a,w0b,w0c,w6,w0,w1,w3,w2,w0d,w5,w0e]⟩,⟨[r4p,r70,r3,r0k,r71,r16,r18,r7,r4f,r4,r9,r0c,r2h,r7c,rf,r0,r66],[1,w7,w0b,w4,w0,w09,w0a,w08,w0c,w6,w0,w1,w3,w2,w0d,w5,w0e]⟩,⟨[r4p,r14,r01,r3,rH,rf,r18,r0k,r16,r4f,rb,r2,r0c,r2h,r7s,r20,r80],[1,wv,w2g,w2h,w2i,w2j,w2k,w4,w2m,w2l,w5,w2n,w1,w3,w2,wJ,w0T]⟩,⟨[r4p,r8h,r16,r7,rak,r3,r18,r0k,r2,rH,r4,r9,r0c,r2h,r7s,r0,r80],[1,wa,w1e,w1e,0xb3ed80b1257762d50c6efa00,0x16a7d228853d5378fcb48fe00,w1f,w4,0xad0b3181f6186d39136f7580,w2w,w6,w0,w1,w3,w2,w5,wq]⟩]
theorem Q2:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r4p,ral,rf,r0k,r5u,r2,r18,rH,rj,r4,r9,r0c,r2h,r7s,r16,r0,r80],[1,wa,0x359f2ccb8fd1723d31a14f000,w4,w2x,0x29f22fcd8a840cb6214a67180,w1f,w2x,w9,w6,w0,w1,w3,w2,w1d,w5,wq]⟩,⟨[r4p,r70,r4f,r3,r16,r71,r18,r7,r0k,r4,r9,r0c,r2h,r7s,rf,r0,r80],[1,w7,w0c,w0b,w09,w0,w0a,w08,w4,w6,w0,w1,w3,w2,w0d,w5,w0e]⟩,⟨[r4p,r70,r7,r0k,r71,r3,r18,r16,r4f,r4,r9,r0c,r2h,r7s,rf,r0,r80],[1,w7,w08,w4,w0,w0b,w0a,w09,w0c,w6,w0,w1,w3,w2,w0d,w5,w0e]⟩,⟨[r4p,r01,r16,r3,r0f,rH,r4f,ra,r2,rd,r5,rb,rf,r0c,r2h,r2n,r0,r7O],[3,w6,w2y,w2z,-0x13ffb5ff99bfb4ee78777bd64,w2A,w2B,wH,w2C,wH,wZ,wY,w2D,w00,w01,ww,w0f,-0xcbff2200ea05a609c7e36088]⟩,⟨[r4p,r01,r1Y,r3,rkH,r2,r16,ra,rf,rd,r5,rb,rg,r0c,r2h,r2n,r0,r7d],[3,0x4c2db74f74b954a3f7a50e800,w4,0x654ee008456898aa0daf3d000,w2E,0x48413a92c8d7b32b54812bc80,w2F,w0g,0x651e928155c448dac341800,w0g,wZ,wY,0x7ed52753976da0f8fe7cad000,w00,w01,ww,w0f,w2G]⟩,⟨[r4p,r5,r1Y,r2,r01,r2P,r16,r3,ra,rf,r7d,ry,rd,rh,r4N,r2n,r0,riz],[3,wZ,w4,0x50a19d7b0e677482b12f3b480,wh,0x86062e8458fc1575cae0f800,w2F,0x5cee7d1fffd8d752b1012d800,w0g,0x8c5817ac6e585a0377151000,w2G,wY,w0g,w00,w01,ww,w1a,w2E]⟩,⟨[r4p,rN,r1Y,r2,r01,r3,r16,rH,ra,rb,rd,rg,r5,rh,r4N,r2n,r7,r7d],[3,w0f,w4,0x79975ffa45f06a6ebbcedfa60,0x1a727355764ad917b59419220,0x65b3fe9ac6be5cf2e8727e800,-0x1a727355764ad917b59419220,0x3e2a14f87e0a1a6f529532b58,wH,w1a,wH,0x8231594dc63fb9c094f58aa60,wZ,w00,w01,ww,0x315625677d18b743674db3de0,-0x615602030b5c8bbc9abb76bc]⟩,⟨[r4p,rkI,r7d,r2,r4f,rf,r16,r20,r3,r0k,rH,r01,rb,r0c,r2h,r2n,r0],[1,w13,0x19b3bd7938a966ba79dd37be8,0x10f9be684162ab8e565e93d80,0xfc3ffcdaf15f776b07100a00,0x321f3842af38f731ed1d4c800,0x25b10aeb802d13a826099dc00,w7,0x13d60a792393a6694aefa000,w4,0x7e90594924d624067699dc00,wG,w0,w1,w3,w2,w9]⟩,⟨[r4p,r01,r16,r3,rH,reP,r4f,ra,r2,rd,r5,rb,rf,r0c,r2h,r2n,r0,r0k],[3,w6,w2y,w2z,w2A,w2H,w2B,wH,w2C,wH,wZ,wY,w2D,w00,w01,ww,w0f,0x73fc3df8b1f5a8ddbf945cdc]⟩]
theorem Q4:WidePrice73.allOkay73 17 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r4p,rq,r3,rd,r2P,r6P,r1,ra,rf,r2,r5,r01,rb,riw,r4N,reM,r8E,r0,r1l],[1,w1g,w1h,wj,w1i,w2I,w4,wj,w1j,w1k,w7,wG,w0,0x5e61e7de448b1e010a1161a0,w3,w2,w1,w9,wX]⟩,⟨[r4p,rq,r3,rd,r2P,r6P,r1,ra,rf,r2,r5,r01,rb,reN,rix,r1l,rbZ,r0,res],[1,w1g,w1h,wj,w1i,w2I,w4,wj,w1j,w1k,w7,wG,w0,w2,0x4ebb5a95fa3c14f7cc7280f1,wX,w3,w9,w1]⟩,⟨[r4p,rq,rx,rd,r0b,r8,r1,ra,rf,r2,r5,r01,rb,r0k,r6P,rbZ,r8E,r0,r7M],[1,w2J,w2K,w0h,w2L,w2M,w2N,w0h,w2O,w2P,w7,w1l,w0,w2Q,w0i,w3,w1,w9,w2]⟩,⟨[r4p,rq,rx,rd,r0b,r6P,r1,ra,rf,r2,r5,r01,rb,r8,r0k,rbZ,r8E,r0,r7M],[1,w2J,w2K,w0h,w2L,w0i,w2N,w0h,w2O,w2P,w7,w1l,w0,w2M,w2Q,w3,w1,w9,w2]⟩,⟨[r4p,rd,rq,r2,r4b,rf,ra,r0k,r5,ri,rb,reQ,r0Z,rbY,rbl,r1n,rT,r0,r5H],[1,w8,wV,0x3572d33bb56ea6b9a71e34664,w0i,w6,w8,w4,w7,0x6f5db2591323c3968b22e38,w0,w2,0xc85d6a7e710a041a0f9dbce4,w3,w1,0x10bba6409f40d2f15b782e4e4,ww,w9,w2H]⟩]
theorem Q8:WidePrice73.allOkay73 18 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r4p,rq,r3,rd,r2P,r6P,r2,ra,rf,r0k,r5,r01,rb,riA,r4N,rbZ,r8E,rjL,r0,r5H],[1,w1g,w1h,wj,w1i,0x1b1336e587004100d7df8453,w1k,wj,w1j,w4,w7,wG,w0,w2,0x2f41a24c6d16dbb90aa151c,0x13e2d504853eee27426a27f3,w1,ww,w9,0x25677e06ae7f1b28603560418]⟩,⟨[r4p,r0k,rq,r2,r4b,r3,r10,rd,ra,rf,r0Z,rb,rwq,r1n,r5,rgH,rp,ra2,r0,r5H],[1,w4,0xcf123342b22c8166d339f418,0x2716374214228500d4aa1c040,ww,0x15a6c1630836fb862150ed4c4,w0i,w2R,w2R,0xc3fe8d08f5dce202c2a9233c,0xecec3e4ebaddcef89151725c,w0,w2,0x5b096b5ee9bc34c7f8a26366,w7,w3,w1l,w1,w9,0x1441c662a214c60fb6a09c644]⟩,⟨[r4p,r0k,rq,r2,r4b,rX,r10,rd,ra,r3,rf,rbY,rb,r5,ra2,riA,rp,rgH,r0,r5H],[7,0x2ea9fdff1169fb81c3c176494,0xac9560d89719f98d1ee6503b0,0x10cb809a9e6b547e81a8e13b60,w2S,0x606eb5a56ee2dcade08c132b0,0x2be23b5cc97a2ccc7aab0f2ac,w2T,w2T,0x86c8d202d722b22c023880e40,0x6685d5664deed1601c27fb9c0,w2S,0x76a753b49288c1c60f303e400,0xbdd885edb7413609b1e6ca00,0x3252ad270c4943f3163586a0,0xadd32bfc13b1c4fc2730dbe9,0x4f1a37cdb705d6840a2029800,0x825784b1504439e01ee8d851,0xb1fafd8edbcd22a916c85d600,0x108c88c538c4b2bd6321fb6e68]⟩]
theorem Qb:WidePrice73.allOkay73 19 C14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG64Psi73skipex462a0n0sb
end
open ProximityPrize.SubmissionBinaryLower.GPayG64Psi73skipex462a0n0sb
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
theorem G64Psi73skipex462a0n0sb:JRulesB72 .e .skip 64 ⟨369437556596666059878281693568,369437556596666059878281693568,-460826956189340233940339712000,44088569275154811848660108560,248868594648195593461989286640,-292957163923350405310649395200,-80998802382205764832298969840,0,33009870581009053289126816204,460826956189340233940339712000,8393489613299491431484515840,-83934896132994914314845158400,-99271612135282215753389430196,0,2224885728283645980706167904,7068509748854016798901943567,7685171108398397937095436431⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.he.1
  have d:=h.q.hr
  have u1:=h.q.hv.1
  have u3:=h.q.hv.2
  have u4:=h.limit
  have u8:=h.q.hi
  have u9:=hz.hw
  have y4:=h.pay.pos
  have y5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v5 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,m,c2,d1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·rcases splitGap53 h.modT (by decide) (0) with a1|a1;exact p15 Qa 0 l erz ezr n u8 y4 a1 u1 m c2 d1 x;exact p15 Qa 1 l re erz ezr n u8 y4 v5 un m c2 d1 a1
  ·rcases h.noGPay with a1|⟨a1,a9⟩|a1
   ·exact p16 Q0 0 u1 ez az u9 n a1 u3 y4 um v5 s t m x l
   ·exact p16 Q0 1 a9 u9 ez az d n erz u3 v5 ezr s t m y5 l
   ·rcases h.fix with j|⟨j,b2,b7⟩
    ·rcases h.zeros60 with ⟨a5,b3⟩|⟨a5,b3⟩|⟨a5,b3,b4,a8⟩|⟨a5,b3,b4,a8⟩|⟨a5,b3,b4,a8⟩|⟨a5,b3,b4,a8⟩|⟨a5,b3,b4,a8⟩
     ·exact vd1 Q6 0 a5 j
     ·exact p16 Q0 2 a1 u4 ez ezr j n b3 y s t m u8 x l
     ·rcases h.zero67plus with a4|a4|a4|a4|⟨a4,b8⟩|a4|a4|a4;exact vd1 Q6 0 a4 j;exact vd3 Q7 0 a4 b3;exact p16 Q0 3 a8 ezr y erz n u9 b4 j un s t m a4 x l;exact p16 Q0 4 a4 erz u3 n u9 y j ut s t m u4 x l;exact p16 Q0 5 a4 un u1 n ezr u4 b8 j erz s t m y x l;exact p16 Q0 6 a4 u3 u1 ezr j n erz y b4 ut s t m x l;exact p16 Q0 7 a4 u3 n y erz u1 ezr j s t m u4 x l;exact p16 Q0 8 a4 j u4 erz u1 n y u3 s t m ezr x l
     ·rcases h.zero66 with a4|a4|a4|a4
      ·exact vd1 Q6 0 a4 j
      ·exact vd3 Q7 1 b3 a4
      ·rcases h.vCases with a6|⟨a6,c0,d2,c7,d3,d4⟩
       ·rcases h.alignedZero73 a5 b3 with ⟨o,alignedPay⟩|⟨⟨o,c3⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p16 Q0 9 a8 d y erz n ezr o j u1 s t m b1 x l;exact p16 Q0 10 b1 u1 y n erz u4 j ut s t m u3 x l;rcases alignedPay with b1|⟨b1,c8⟩;exact p16 Q0 11 a8 c3 y d n ezr erz j u1 s t m b1 x l;exact p16 Q0 12 u4 c8 d u3 n u1 erz j ut s t m y x l;exact p16 Q0 13 a8 o y n ezr d erz j ut s t m u3 x l;rcases alignedPay with b1|b1;exact p16 Q0 14 o d y erz n ezr a8 j u1 s t m b1 x l;exact p16 Q0 15 b1 erz u3 n u1 u4 y j ut s t m d x l;rcases alignedPay with b1|b1;exact p16 Q0 16 o d a8 y n ezr erz j u1 s t m b1 x l;exact p16 Q0 17 b1 y u4 erz n u1 u3 j ut s t m d x l
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
        exact p16 Q0 18 a8 vr ez erz n u8 ut uv j s t m c0 x l
      ·rcases h.zero67 with a6|a6|a6|⟨a6,c0⟩|a6|a6|a6;exact vd1 Q6 0 a6 j;exact vd3 Q7 1 b3 a6;exact p16 Q0 19 a8 erz u1 d n a4 a6 j ut s t m y x l;exact p16 Q0 20 a8 c0 a4 u1 d n y ezr j s t m erz x l;exact p16 Q0 21 a8 a6 a4 d n u1 y ezr j s t m erz x l;exact p16 Q0 22 a6 a4 y ezr d n a8 j u1 s t m erz x l;exact p16 Q0 23 a6 a4 u8 y b4 n ut ezr j s t m erz x l
     ·exact p16 Q0 24 a8 u3 u1 erz n b4 ez j ut s t m d x l
     ·rcases h.vCases with a4|⟨a4,b8,c4,c1,c6,c9⟩
      ·rcases h.neg hz with a6|⟨a6,c0⟩;rcases h.alignedZero73 a5 b3 with ⟨o,alignedPay⟩|⟨⟨o,c3⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b1|b1;exact p16 Q0 25 a8 u9 ut y n o d j erz s t m b1 x l;exact p16 Q0 26 b1 u1 u3 n y u4 j ut s t m erz x l;rcases alignedPay with b1|⟨b1,c8⟩;exact p16 Q0 27 c3 d o y n ezr erz j u1 s t m b1 x l;exact p16 Q0 28 c8 u4 y n ezr erz j u1 s t m u3 x l;exact p16 Q0 29 a8 o y u9 n erz d j ut s t m u3 x l;rcases alignedPay with b1|b1;exact p16 Q0 30 o d y erz n ezr a8 j u1 s t m b1 x l;exact p16 Q0 31 b1 u9 y u3 n erz u4 j ut s t m d x l;rcases alignedPay with b1|b1;exact p16 Q1 0 o d y erz n ezr a8 j u1 s t m b1 x l;exact p16 Q1 1 b1 u9 y u3 n erz u4 j ut s t m d x l;rcases h.zero67 with o|o|o|⟨o,c3⟩|o|o|o;exact vd1 Q6 1 j o;exact vd3 Q7 0 o b3;exact p16 Q1 2 u4 j u8 re ut n a4 o d a6 s t m x l;exact p16 Q1 3 re c3 y u4 n a6 u8 a4 j ut s t m x l;exact p16 Q1 4 d o re a6 n av u8 a4 j un s t m x l;exact p16 Q1 5 o re u8 a6 n u4 d a4 j ut s t m x l;exact p16 Q1 6 o re u8 a6 n u4 d a4 j ut s t m x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a4
       exact p16 Q1 7 a8 a1 ez y n u8 vr uv j s t m b8 x l
     ·rcases h.vCases with a4|⟨a4,b8,c4,c1,c6,c9⟩
      ·rcases h.alignedZero73 a5 b3 with ⟨a6,alignedPay⟩|⟨⟨a6,c0⟩,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩|⟨a6,alignedPay⟩;rcases alignedPay with o|o;exact p16 Q1 8 a8 erz ut d n a6 u9 j y s t m o x l;exact p16 Q1 9 o u1 ez n y u4 j ut s t m erz x l;rcases alignedPay with o|⟨o,c3⟩;exact p16 Q1 10 a8 c0 d y n ezr erz j u1 s t m o x l;exact p16 Q0 28 c3 u4 y n ezr erz j u1 s t m u3 x l;exact p16 Q1 11 a8 a6 y u9 n erz u3 j ut s t m d x l;rcases alignedPay with o|o;exact p16 Q1 12 a6 erz y d n ezr a8 j u1 s t m o x l;exact p16 Q1 13 o u3 y u9 n erz u4 j ut s t m d x l;rcases alignedPay with o|o;exact p16 Q1 14 a6 erz y d n ezr a8 j u1 s t m o x l;exact p16 Q1 15 o u3 d u9 n erz u4 j ut s t m y x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a4
       exact p16 Q1 16 a8 a1 ez y n u8 vr uv j s t m b8 x l
    ·exact p16 Q1 17 b7 u9 ez az d n erz u3 v5 s t m ezr a1 l
  ·rcases h.noGPay with a1|⟨a1,a9⟩|a1;exact vd8 Q5 0 u9 y az a1 h.b0 u1 u3 h.so l;exact p16 Q1 18 a9 u9 ez az d n erz u3 v5 ezr s t m y5 l;rcases h.zeros60 with ⟨j,b2⟩|⟨j,b2⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩;exact p16 Q1 19 b2 u9 ez az d n erz u3 v5 s t m ezr a1 l;exact p16 Q1 20 a1 u4 ez ezr j n b2 y s t m u8 x l;exact p16 Q1 21 b5 erz u1 u3 n u9 u4 j ut s t m x l;exact p16 Q1 22 b5 ezr ez erz n u8 j un h.q.he.2 s t m u4 x l;exact p16 Q1 23 b5 u3 u1 erz n b7 ez j ut s t m d x l;exact p16 Q1 24 b5 a1 ez u8 n ezr j y s t m u4 x l;exact p16 Q1 25 b5 a1 ez u8 n ezr j y s t m u4 x l
  ·rcases h.noGPay with a1|⟨a1,a9⟩|a1;exact vd8 Q5 1 h.so u9 y az a1 h.b0 u1 u3 l;exact p16 Q1 26 a9 u9 ez az d n erz u3 v5 ezr s t m y5 l;rcases h.zeros60 with ⟨j,b2⟩|⟨j,b2⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩|⟨j,b2,b7,b5⟩;exact p16 Q1 27 b2 u9 ez az d n erz u3 v5 s t m ezr a1 l;exact p16 Q1 28 a1 u4 ez ezr j n b2 y s t m u8 x l;exact p16 Q1 29 b5 erz u1 u3 n u9 u4 j ut s t m x l;exact p16 Q1 30 b5 ezr ez erz n u8 j un h.q.he.2 s t m u4 x l;exact p16 Q1 31 b5 u3 u1 erz n b7 ez j ut s t m d x l;exact p16 Q3 0 b5 a1 ez u8 n ezr j y s t m u4 x l;exact p16 Q3 1 b5 a1 ez u8 n ezr j y s t m u4 x l
  ·exact p15 Qa 2 ez kwz n u8 uk y4 uv v5 s t m kz x l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.pay.pos
  have u0:=h.q.he.2
  have u1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,m⟩|⟨j,m⟩|⟨j,m,o⟩|⟨j,m,o⟩|⟨j,m⟩;rcases hf with l|l;exact p17 Q2 0 t l ie u0 u1 h.q.hc av uk d s x y m uv n hg;exact p17 Q2 1 j l ie h.so t h.q.hc h.b0 h.q.he.1 av d s un x y m n hg;rcases h.far1 hg more j with l|l;exact p16 Q3 2 h.so j t her gr h.b0 ie d uv s x l m h.q.he.1 n cm;exact p16 Q3 3 h.so j t gr ie h.b0 cm d uv s x y m h.q.he.1 n l;rcases id hp with l|⟨l,a9⟩|l;exact vd3 Q7 2 l j;exact p16 Q3 4 d h.so ie her gr h.b0 h.q.hc cm t s a9 y o um n j;exact p17 Q2 2 hw u1 ie her gr av cm t uv s x y o u0 n l;exact p17 Q2 3 hw u1 ie av her gr s cm uv t x y o u0 n j;exact p17 Q2 4 j u1 ie av her gr uv cm t s x y m u0 n hw
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have o:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have n : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have l:=j
     exact p18 Q8 0 hk o h.so h.q.ha j h.q.hc h.b0 ie s x av n wax0 hX wax1 lmu m hg
    ·rcases nearDiv53 nuq with l|⟨l,d⟩
     ·have a5:=j
      exact p17 Q2 5 h.so hk s j h.q.hc h.b0 ie x uv n wax0 hX wax1 lmu o m hg
     ·have a5:=j
      exact vd2 Q9 0 d wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     exact p18 Q8 1 hk o h.so h.q.ha j h.q.hc h.b0 ie s x av n wax3 wax0 hg xmu m wax1
    ·rcases nearDiv53 nuq with l|⟨l,d⟩
     ·exact p17 Q2 6 h.so hk s j g0x0 h.b0 ie x uv n wax3 lmu cm o xmu m l
     ·have a5:=j
      exact vd2 Q9 1 d wax0 hg
   ·rcases nu with j|j
    ·exact p18 Q8 2 hk re h.so uk h.q.hr h.q.hc h.b0 ie s x av n cm j xmu lmu m wax3
    ·rcases nearDiv53 nuq with l|⟨l,d⟩
     ·exact p17 Q2 7 h.so hk s l g0x0 h.b0 ie x uv n cm j xmu o lmu m wax3
     ·have a5:=j
      exact vd2 Q9 2 d wax0 hg
   ·rcases nu with j|j
    ·exact p18 Q8 3 hk re h.so uk j h.q.hc h.b0 ie s x av n h.q.hr cm xmu lmu m wax2
    ·have l:=j
     obtain ⟨a5,b3,b4⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a4|a4
     ·rcases h.vCases with a6|⟨a6,c0,d2,c7,d3,d4⟩
      ·exact p16 Q3 5 h.q.hK hk o a6 g0x0 s x a4 cm wax0 ur wax1 m wax2
      ·have vr:=hv a6
       exact p16 Q3 6 h.so hk uv g0x0 h.b0 s ie x a6 a4 cm wax0 rv wax1 m wax2
     ·exact p16 Q3 7 h.q.hK hk o a4 s g0x0 ie x n un cm wax0 rv wax1 wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu with l|l;exact p19 Qb 0 hk o h.so h.q.ha j s h.b0 ie cm x av n y hX xmu3 lmu3 l m g0x0;exact p19 Qb 1 cm hk s l o j h.so h.b0 ie rv n y ur x xmu3 av lmu3 m g0x0;rcases nu with l|l;exact p19 Qb 2 cm hk s j h.q.ha l h.so h.b0 o ie xmu3 n x lmu y av xmu m g0x0;exact p18 Q8 4 h.so hk s j ie h.b0 cm x uv n y rv xmu3 lmu3 ur l m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have x:=h.q.hL
  have o:=h.q.hi
  have d:=h.q.hX
  have u1:=h.q.hv.1
  have u2:=h.pay.pos
  have u3:=h.q.he.1
  have u8:=h.q.hc
  have v1:=h.q.hv.2
  have v2:=h.q.ha
  have v4:=high.w2
  have v6:=h.q.he.2
  have y0:=h.q.hp
  have w0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have n : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u6 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact vd8 Q5 2 hw m h.b0 v1 u1 h.so v2 wax0 hg
   ·exact vd8 Q5 3 u1 v2 v1 wax0 h.b0 hw h.so m hg
   ·exact p17 Q2 8 hw u1 u6 av ie h.so u8 h.b0 v2 hg m u2 wax1 d wax2 n wax0
   ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases step53 r (57) with l|l;exact p17 Q2 9 ie m u1 v2 h.so u8 h.b0 l hg u2 av j x d wax1 n wax0;rcases h.uCases with s|⟨s,b3,b4,a8,c5⟩;rcases h.vCases with t|⟨t,b8,c4,c1,c6,c9⟩;rcases step53 k (35) with a6|a6;exact p16 Q3 8 u2 u1 h.so s a6 l g0x0 h.b0 ie cm j x d wax1 n wax0;exact p16 Q3 9 cm l o j u2 g0x0 a6 t wax0 s x d wax1 n ie;exact p17 Q2 10 t h.so hg s o u2 u8 h.b0 b8 wax0 m j x d wax1 n ie;rcases step53 r (59) with t|t;exact p17 Q2 11 u2 h.so t um ie u8 h.b0 wax0 b4 hg m j x d wax1 u1 n;exact p16 Q3 10 u3 t j cm uv g0x0 h.b0 wax0 h.so o u1 x d wax1 u2 n;rcases step53 r (57) with l|l;exact p17 Q2 12 j m u6 v2 h.so u8 h.b0 un hg u2 u1 ie x d wax1 l wax0;rcases h.vCases with s|⟨s,b3,b4,a8,c5,d5⟩;exact p16 Q3 11 cm l o h.so u2 j g0x0 h.b0 un s wax0 u6 x d wax1 ie;exact vd2 Q9 3 j un c5
   ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 y0 (by decide) (25) with l|l;exact p17 Q2 13 l m v2 h.b0 h.so u8 av u2 hg la u1 j wax1 wax2 wax3 n wax0;rcases h.uCases with s|⟨s,b3,b4,a8,c5⟩;exact p16 Q3 12 l ie h.so g0x0 h.b0 u2 j o cm u3 wax1 wax2 wax3 s n wax0;rcases splitGap53 y0 (by decide) (26) with t|t;exact p17 Q2 14 h.so m hg b4 h.b0 u8 o t u2 u1 j wax1 wax2 wax3 uv n wax0;exact p16 Q3 13 u3 t uv h.so o g0x0 u1 cm h.b0 j wax1 wax2 wax3 u2 n wax0;exact p17 Q2 15 h.b0 m h.so u3 o u8 j u2 hg u6 un ie wax1 wax2 wax3 av wax0
   ·rcases splitGap53 h.modT (by decide) (0) with j|j;rcases splitGap53 y0 (by decide) (22) with l|l;rcases step53 r (44) with s|s;exact vd8 Q5 4 v1 u1 h.so s v2 m h.b0 hg wax0;rcases h.uCases with t|⟨t,b8,c4,c1,c6⟩;rcases h.vCases with a6|⟨a6,c0,d2,c7,d3,d4⟩;exact p17 Q2 16 s m u2 t la u8 h.b0 a6 l hg av j x wax1 wax2 n wax0;exact vd6 Qd 0 v6 m c0 c7 hg l wax0;exact vd9 Qc 0 h.so m v6 u1 c4 h.b0 hg v1 l wax0;rcases h.uCases with s|⟨s,b3,b4,a8,c5⟩;exact p16 Q3 14 l s ie g0x0 h.b0 u2 u3 o h.so j x wax1 wax2 cm n wax0;rcases step53 r (46) with t|t;exact vd9 Qc 1 h.b0 m h.so b4 ie t l u1 hg wax0;rcases splitGap53 y0 (by decide) (23) with a6|a6;exact p16 Q3 15 u2 u1 h.so t g0x0 uv cm o h.b0 j x wax1 wax2 a6 n wax0;exact p16 Q3 16 a6 u1 uv cm g0x0 o u3 h.so h.b0 j x wax1 wax2 u2 n wax0;rcases splitGap53 y0 (by decide) (22) with l|l;rcases step53 r (44) with s|s;exact vd8 Q5 5 v1 u1 h.so v2 m hg h.b0 s wax0;exact p17 Q2 17 la m s u6 av u8 h.b0 j hg u2 un v1 x wax1 wax2 l wax0;exact p16 Q3 17 l j g0x0 u6 h.b0 u2 un o u3 ie x wax1 wax2 h.so cm wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,a9⟩|⟨j,a9,b9,b6⟩|⟨j,a9,b9,b6⟩|⟨j,a9,b9,b6,d0⟩|⟨j,a9,b9,b6,d0⟩;exact p17 Q2 18 a9 av u3 v4 ie g0x0 lm cm m u6 o x d y7 w0 wax0;rcases splitGap53 y0 (by decide) (21) with l|l;rcases step53 r (42) with s|s;exact vd7 Qe 0 lm v1 a9 s u1 hg m v2;rcases h.vCases with t|⟨t,b8,c4,c1,c6,c9⟩;rcases step53 p (478) with a6|a6;exact vd9 Qc 2 b6 a9 v1 m u1 g0x0 v6 a6 l wax0;rcases step53 k (69) with a7|a7;exact p17 Q2 19 m l a7 v1 s g0x0 cm b9 wax0 j ut x d y7 n a6;exact p17 Q2 20 b6 l o av v6 hg u8 a7 m eq7 j un x d y7 n;exact vd7 Qe 1 v1 m b8 t hg v4 l v6;rcases h.vCases with s|⟨s,b3,b4,a8,c5,d5⟩;rcases h.highCash64 high with ⟨t,b8⟩|t|⟨t,b8,c4,c1⟩|⟨t,b8,c4,c1⟩;exact vd1 Q6 0 t j;exact p17 Q2 21 b6 u3 ie o g0x0 cm m l j ut x d y7 t n wax0;exact p17 Q2 22 c1 a9 s o u3 g0x0 cm m j ut x d y7 l n wax0;exact p17 Q2 23 c1 s a9 o m g0x0 cm j ut x d y7 l n wax0;exact p17 Q2 24 b6 o ie s g0x0 cm m l uv j x d y7 b3 n wax0;rcases h.vCases with l|⟨l,b2,b7,b5,d6,d7⟩;rcases h.highCash64 high with ⟨s,b3⟩|s|⟨s,b3,b4,a8⟩|⟨s,b3,b4,a8⟩;exact vd1 Q6 0 s j;rcases step53 k (69) with t|t;exact vd8 Q5 6 m l lm g0x0 v6 a9 t wax0;exact p17 Q2 25 b6 t o l u8 m eq7 j ut x d y7 n cm;exact p17 Q2 26 l cm m a8 a9 g0x0 o b4 j ut x d y7 b3 n wax0;rcases step53 k (69) with t|t;exact vd8 Q5 7 lm l g0x0 v6 a9 t m wax0;exact p17 Q2 27 a8 m cm u8 t l j ut x d y7 o n eq7;exact vd6 Qd 1 o b9 v4 v6 l b2;exact p17 Q2 28 b6 u1 cm m a9 g0x0 u3 lm j ut x d y7 ie n wax0;exact p17 Q2 29 b6 u3 cm a9 m g0x0 u1 lm j ut x d y7 ie n wax0
    ·rcases h.mains60 high with ⟨j,a9⟩|⟨j,a9,b9,b6⟩|⟨j,a9,b9,b6⟩|⟨j,a9,b9,b6,d0⟩|⟨j,a9,b9,b6,d0⟩;exact p17 Q2 30 a9 av u3 v4 ie g0x0 cm m lm u6 o x d wax1 w0 ge8;exact p17 Q2 31 b6 m u1 a9 u3 g0x0 cm o v4 j ut x d wax1 n ge8;exact p17 Q4 0 b6 ie cm high.w5 o g0x0 v4 v6 j ut x d wax1 m n ge8;exact p17 Q4 1 b6 lm u3 m a9 g0x0 u1 cm j ut x d wax1 ie n ge8;exact p17 Q4 2 b6 u1 cm a9 u3 g0x0 m lm j ut x d wax1 ie n ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   exact p17 Q4 3 av m u3 g0x1 v4 lm h.b0 o h.so u2 u6 ie x d y n g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb3 g0x0 with j|⟨j,a9,b9⟩|j;exact p17 Q4 4 av g0x1 u3 j o m h.b0 ie h.so u2 u6 un x d y n g0x0;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p17 Q4 5 u2 g0x1 o av v2 m u3 h.b0 ie g0x0 l h.so a9 b9 y n j;exact p17 Q4 6 l g0x1 o av u3 m v4 h.b0 u6 h.so un u2 a9 b9 y u1 g0x0;exact p17 Q4 7 j g0x0 o lm ie m w0 u3 cm v4 av u6 x d y n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   exact p17 Q4 8 av m u3 v4 g0x1 lm h.b0 o h.so u2 u6 ie x d y n cm
