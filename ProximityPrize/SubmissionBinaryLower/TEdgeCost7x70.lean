import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG128Psi73psidx301a0n0Y1
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private abbrev _I:=Int
def w0:_I:=0xfa2e0cbd2a86e
def w1:_I:=0x48bee01529f175
def w2:_I:=0x6c8e7b2e63429d
def w3:_I:=0x6b65e3c41a9315
def w4:_I:=0x4276fa194c534e
def w5:_I:=0x2cdde9d0d1cf0c0
def w6:_I:=0x182d3b237eda980
def w7:_I:=0x23cca1415e3107
def w8:_I:=6236055000412442
def w9:_I:=6825355986729767
def wa:_I:=0x242f7e64cbc0df
def wb:_I:=0x5364aee9b8d7a
def wc:_I:=0x3c5e481207b200
def wd:_I:=0x5e53509c2c06200
def we:_I:=0xef4a3459b45040
def wf:_I:=0x59bbd3a1a39e180
def wg:_I:=0x1de9468b368a080
def wh:_I:=5664054078596608
def wi:_I:=0x1f711adeb957600
def wj:_I:=0x4ac7305c0859140
def wk:_I:=0x317566cb5a37140
def wl:_I:=0x649d22c8b77e00
def wm:_I:=0x71e90ec52278b00
def wn:_I:=0x6ec64b7f7f3582
def wo:_I:=0x793e202345e7c3
def wp:_I:=0xb4ed77f7fac45b
def wq:_I:=7335351711023970
def wr:_I:=0xb2ff2646d6f523
def ws:_I:=0x4e43bcd2343f380
def wt:_I:=0x3400e6965eced80
def wu:_I:=74247243827324352
def wv:_I:=78067675489215616
def ww:_I:=0x80048771bc35c80
def wx:_I:=0xa0fb6adabf300
def wy:_I:=-0xa1856e1554b759
def wz:_I:=0x9d3586599eb4e00
def wA:_I:=0xeacb36769cbda80
def wB:_I:=84960811178949120
def wC:_I:=0xc02ccb9756b7e80
def wD:_I:=0xe0559114190b3c0
def wE:_I:=0xfff31d7bc51f4ee
def wF:_I:=0x2ac3dcd87ca2d4
def wG:_I:=0x94416abe8d89d00
def wH:_I:=90516668002851587
def wI:_I:=0xc510cc0c981480
def wJ:_I:=-0x3279b266aa794bd
def wK:_I:=-0x1e4904a3ffe260b
def wL:_I:=0x16bba6069d1b749
def wM:_I:=0x4e2e63fb1d4a26
def wN:_I:=0x218fd72d484df69
def wO:_I:=0x31267b29a24a00b
def wP:_I:=0x32e33fba8adc680
def wQ:_I:=0x8460ee5daf4a00
def wR:_I:=0x24f326425c83d80
def wS:_I:=0x58f40cd8bb52b00
def wT:_I:=0x1da6aef2e91b900
def wU:_I:=0x1ceddbcbb6be200
def wV:_I:=0x526e55fd965bcc0
def wW:_I:=0x6e942af203cfb9c
def wX:_I:=0x28a915b751ddf80
def wY:_I:=0x15eea2644783a200
def wZ:_I:=0x123e0a79c2d5e880
def w00:_I:=0x11af9f1d48412600
def w01:_I:=0xda3ca03f7dd45f
def w02:_I:=91667871585388503
def w03:_I:=0x2ee8a26377f94a
def w04:_I:=90689554290293055
def w05:_I:=93540825006186630
def w06:_I:=0x21ec867e7f04d11
def w07:_I:=0x958e60b810b2280
def w08:_I:=0xa243850c202de00
def w09:_I:=0xab68ad50b15c700
def w0a:_I:=0x309d0ddf4b23a80
def w0b:_I:=0x291ec5c2587a700
def w0c:_I:=0x17eaa38b316c200
def w0d:_I:=0x53bd30a19e80300
def w0e:_I:=6893135689733504
def w0f:_I:=-0x31267b29a24a00b
def w0g:_I:=0x507db56d5f980
def w0h:_I:=0x40c6d1b53c78180
def w0i:_I:=0x31bebed64ecc100
def w0j:_I:=0x9d79bf2eeaa9fc4
def w0k:_I:=99366135146569978
def w0l:_I:=0xc169d91bf6d4c0
def w0m:_I:=-0x71e90ec52278b00
def w0n:_I:=0xf74b01f8c313640
def w0o:_I:=0x1d255324aa90b75
def w0p:_I:=0x38f48762913c580
def w0q:_I:=0xc764ee4be4f9ea
def w0r:_I:=0x4c1fdd908aa880
def w0s:_I:=0x7e6e6ef4e66780
def w0t:_I:=0x652726034d0559
def w0u:_I:=0xf12f528debe4424
def w0v:_I:=0x11569a155e2c3680
def w0w:_I:=0xa75a9ee5c5da080
def w0x:_I:=0x140045e15666f400
def w0y:_I:=0x361681aeb564a00
def w0z:_I:=0x77a51a2cda2820
def w0A:_I:=0x9a82a556e016300
def w0B:_I:=0x30fa8a7059ab00
def w0C:_I:=5029266181478328
def w0D:_I:=0x98738880960a580
def w0E:_I:=84363355998117168
def w0F:_I:=0x8f660e867dc6400
def w0G:_I:=0x2a8030c9cd5a48
def w0H:_I:=0x34ea2d5a3fa6380
def w0I:_I:=0xe45f98b19ff980
def w0J:_I:=0x2b0ab1a92142380
def w0K:_I:=0xc93a45916efc00
def w0L:_I:=708006759824576
def w0M:_I:=0x99a03889b6c4b00
def w0N:_I:=0x261cdea365ba980
def w0O:_I:=0x24c0df7c95ca580
def w0P:_I:=8496081117894912
def w0Q:_I:=0x6b2235d13f7e5c0
def w0R:_I:=0x7c0e68291ff3c0
def w0S:_I:=0xab0f7361f28b5
def w0T:_I:=0x3a596cf72d62340
def w0U:_I:=0x4230eeb9c5822ee
def w0V:_I:=0x3da0ed802593e00
def w0W:_I:=0x3e9c583fa55fc80
def w0X:_I:=0x3bd28d166d14100
def w0Y:_I:=0x56c99363243a600
def w0Z:_I:=0x4db5f60d6076c80
def w10:_I:=0x5a8d6c1b0b8b00
def w11:_I:=96422106164622912
def w12:_I:=0xd3b8ebd77a64f40
def w13:_I:=0x1d201f01928e3eca
def w14:_I:=0x23dfeefc4dcb6c0
def w15:_I:=0x54112c0a052b2c0
def w16:_I:=0x3b6e8a8da661a9c0
def w17:_I:=0x10d337ae4eada480
def w18:_I:=0x8699bd72756d240
def w19:_I:=0x22d2969a4e0f8980
def w1a:_I:=0x16d71c3cbaf5816
def w1b:_I:=0x556ecb13d9da840
def w1c:_I:=0x2286ad7858ae2e4
def w1d:_I:=-0xf3a12d3274e564
def w1e:_I:=0x20f5a94cbc44380
def w1f:_I:=0x62e0fbe634cca80
def w1g:_I:=0x305a7646fdb5300
def w1h:_I:=0x83e3bcc8f092e0
def w1i:_I:=0x96ebb42d133d00
def w1j:_I:=0x6e429e75c15f080
def w1k:_I:=0xc0e75287c12d0
def w1l:_I:=0x26401c3bdfac30
def w1m:_I:=0x2e832d51546ee40
def w1n:_I:=0xb9996ca67ead80
def w1o:_I:=0x1d7a0930cdc1ea00
def w1p:_I:=-0x155bb2c4f676a100
def w1q:_I:=0x3922e4703b1ed00
def w1r:_I:=0xb0827c9a0eb07d
def w1s:_I:=0xc4a1e9f566967d
def w1t:_I:=0x477312024816c83
def w1u:_I:=0x5999129188e7f83
def w1v:_I:=0x324cf4f1a1b21fd
def w1w:_I:=0x2d11ba11eba786
def w1x:_I:=0x25b950988ac25fd
def w1y:_I:=0x6f51552ccb22f7
def w1z:_I:=0x2746aa07d29e60
def w1A:_I:=0x119939d7bf9d1000
def w1B:_I:=0xa48b66ea3d7d280
def w1C:_I:=0x5d59430d7d01380
def w1D:_I:=5936942054445984
def w1E:_I:=0x249f5f819d3e600
def w1F:_I:=0x65d982fef776880
def w1G:_I:=0x2c9285fca40f900
def w1H:_I:=0x9b55fab30da14ee
def w1I:_I:=0x19b50f7701a7f00
def w1J:_I:=0x5adb0debffa7221
def w1K:_I:=0x14bbc80d60b6f2d4
def w1L:_I:=0xd6cbc78835262a
private abbrev _L:=List FQ.C
abbrev C0:_L:=[⟨[r24,r1o],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:_L:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[r5X,rAk,r8e],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[rfu,rps,rpt],[1,1,1]⟩,⟨[r5X,rea,r8e],[1,1,4]⟩,⟨[r76,ra,r1o],[1,2,1]⟩]
theorem Q9:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:_L:=[⟨[r5U,r5V],[1,1]⟩,⟨[r5L,r5M],[1,1]⟩,⟨[rb9,rpH],[-1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[rat,rtw],[1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩,⟨[rAl,rva],[1,-1]⟩,⟨[rva,rAm],[1,1]⟩]
theorem Q0:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:_L:=[⟨[r6j,rpI,rg,rb5,rpJ],[4,4,4,4,1]⟩,⟨[r6j,r1r,rtz,rc9,rtA],[4,4,4,4,1]⟩,⟨[r6j,r1r,rfM,rtB,rtC],[4,4,4,4,1]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩,⟨[r92,rtD,rg,r43,rl4,r47],[-3,1,1,2,1,1]⟩]
theorem Q8:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:_L:=[⟨[r2,r27,rl7,rAn,rAo,rAp,rAq,r8],[3,3,9,1,1,-6,-1,5]⟩]
theorem Qe:WidePrice73.allOkay73 7 C4=true:=by decide +kernel
abbrev C5:_L:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩]
theorem Qa:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:_L:=[⟨[r9N,r2O,rf7,ra3,riI,rf8,rl0,r43,riJ,rl1],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem Qd:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:_L:=[⟨[r4a,r0F,r2,r6,r7,r1,rc,r5,ry,ro,rh,rF,r1b,r0],[1,w1d,w1e,w6,0x186fd2bbcc49100,w8,wg,wh,we,w9,wa,wb,w7,wi]⟩,⟨[r4a,r0F,rx,r6,rc,r1,r2,r5,rb,rg,ro,rh,rF,r1b,rN],[1,w1d,0xc37e95de624880,w6,79681413670393856,w8,w1e,wh,wi,0x26726301a665b00,w9,wa,wb,w7,wu]⟩,⟨[r4a,r0F,rg,r2,r6,r1,rx,rc,r5,rb,rh,rF,r0B,r0,r0v],[1,w1d,0x57973cf6a40f80,w1e,w6,w8,0xc37e95de624880,79681413670393856,wh,we,wa,wb,w7,wu,w9]⟩,⟨[r4a,r0v,rk,r0n,r1,r2,r0b,r5,ri,rb,rG,r2B,rA,r0J,r0,r5I],[3,w1,w08,wf,w4,w09,w0a,wc,w0b,w5,w2,w0,w3,w0c,wk,w0o]⟩,⟨[r4a,r0v,rk,r0n,r1,r2,r0b,r5,ri,rb,rG,r0p,r0B,r0J,r0,r5I],[3,w1,w08,wf,w4,w09,w0a,wc,w0b,w5,w2,w0,w3,w0c,wk,w0o]⟩,⟨[r4a,rj,r0v,r9,r1,r2,r2z,r5,r4,rr,r0n,rG,r0p,r6l,r0,rn6],[1,w0y,w9,we,w8,0x30c62c185ba300,w6,wh,wg,w0d,wg,wa,wb,w7,wi,w0z]⟩,⟨[r4a,r4,r0v,rr,r1,ra,rd,r2,r5,r9,rac,rG,r0p,r6l,rj,r0,rhn],[3,wf,w1,w0A,w4,w6,w6,w1f,wc,w5,wm,w2,w0,w3,w1g,wd,0x60b4ec8dfb6a60]⟩,⟨[r4a,rr,rj,r0v,r1,r2,rN,r5,rb,r0n,rG,r0p,r6l,r2z,rg,rn6],[1,w0d,w0y,w9,w8,0x30c62c185ba300,wu,wh,wi,wg,wa,wb,w7,w6,w0B,w0z]⟩,⟨[r4a,rN,rg,r0v,rr,r1,ra,rd,r2,r5,rb,rac,rG,r0p,r6l,rj,rhn],[3,wk,0x92ef9f510d0100,w1,w0A,w4,w6,w6,w1f,wc,wd,wm,w2,w0,w3,w1g,0x60b4ec8dfb6a60]⟩,⟨[r4a,r2O,rk,r0v,r2,r1,ra,rd,r5,ri,r4,rG,r0p,r6l,r0w,r0,r8g],[1,w0p,w0y,w9,0x1e17a398e06c800,w8,0x1b0b40d75ab2500,0x1b0b40d75ab2500,wh,wg,we,wa,wb,w7,-0x6c6f9af5b837b80,wi,w0z]⟩,⟨[r4a,ri,rk,r0v,r2,r1,r0J,ri7,r5,r0w,r4,rG,r0p,r6l,r0,r8g],[1,wg,w0y,w9,0x570c2afb71a8d80,w8,w6,wg,wh,-0x4e86546a81adb00,we,wa,wb,w7,wi,w0z]⟩,⟨[r4a,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,rG,r0p,r6l,r0J,r0,rpO],[3,w08,wf,w4,w09,w0a,wc,w0b,w5,w1,w2,w0,w3,w0c,wk,0x166ef4e868e7860]⟩,⟨[r4a,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,rG,r0p,r0y,r0J,rpP,r0],[3,w08,wf,w4,w09,w0a,wc,w0b,w5,w1,w2,w0,w3,w0c,w0o,wk]⟩,⟨[r4a,rk,r0n,r1,r2,r0b,r5,ri,rb,ro,rG,r2B,rA,r0J,r5I,r0],[3,w08,wf,w4,w09,w0a,wc,w0b,w5,w1,w2,w0,w3,w0c,w0o,wk]⟩,⟨[r4a,r0v,rk,r0n,r1,r2,r0b,r5,ri,rb,rG,r0p,r0B,r0J,r5I,r0],[3,w1,w08,wf,w4,w09,w0a,wc,w0b,w5,w2,w0,w3,w0c,w0o,wk]⟩]
theorem Q5:WidePrice73.allOkay73 16 C7=true:=by decide +kernel
abbrev C8:_L:=[⟨[r4a,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,ro,rG,r0p,r1d,rz],[3,w0C,w0D,wv,w0e,w0E,w4,wd,w0F,w0G,w0H,wv,w1,w2,w0,w3,w0f]⟩,⟨[r4a,r0v,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,r14,rG,r0p,r0B,rz],[3,w1,w0D,wv,w0e,w0E,w4,wd,w0F,w0G,w0H,wv,w0C,w2,w0,w3,w0f]⟩,⟨[r4a,r14,ru,rk,r12,r8,r1,r6,re,rb,ro,rG,r0p,r1d,rc,r0t,rz],[9,w1h,0x22a79c6c967cc110,0xf108fcf30159470,0x38986390e736e00,0x3ea0214f722d4a0,w0q,0x6a076c8e35c0370,0x71c9bab7d1297f0,w00,w01,w02,w03,w04,0x5d629273aa3f3e0,4617621597902432,-0x7ef1d0ba16d20a1]⟩,⟨[r4a,r0t,rn,rk,rc,r4,r1,r1H,rg,r3,ro,rG,r0p,r1d,r2,r0,rz],[3,wh,0x812014fb63c6a80,0x9335c4b81de2e00,wt,w5,w4,0x93fd8b81062e480,w0I,0x2b3cf86ee7fbb80,w1,w2,w0,w3,0x4887b16a7c8fc80,wd,-0x3cfe9557b5f612b]⟩,⟨[r4a,r2x,rc,r7,r6,r1,ru,r0S,r4,rg,ro,rG,r0p,r1d,rK,r0,rz],[1,wx,0x1a607a107ca8640,0x5925c3629e1700,0x18911e87f3004c0,w8,0x1f4fcf1292a0240,0x3039d4a1f04b40,we,0x16d7ad95c2c6c00,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r1x,r6,re,r1,ru,r8,r3,r4,r9,ro,rG,r0p,r1d,rn,r0,rz],[1,wx,0x29ffe41cf5f7540,wI,w8,89654457785854016,w0r,87160300261777728,wg,we,w9,wa,wb,w7,wl,wi,wy]⟩,⟨[r4a,r7K,rg,re,r1,rc,rn,r1a,r4,r6,ro,rG,r0p,r1d,r3,r0,rz],[5,0x310129fb726320,0x924cde31c94c780,0x53cb49a08a800,wn,0x93ed9f74ecff500,0x5cb28f590853480,366581513804768,wj,0x3d41747a4efbe80,wo,wp,wq,wr,0x2111dc21dd0a380,wz,wJ]⟩,⟨[r4a,r3u,re,r7,rc,r4,r1,r6,r3,r0S,r9,ro,rG,r0p,r1d,r0,rz],[1,wx,wI,0x1e770d500a52780,w0s,99120946375440640,w8,w0J,0x1c4c31c8739b700,w1i,0x70dbc564cde8c0,w9,wa,wb,w7,wi,wy]⟩,⟨[r4a,r1k,re,rg,r1,r3,r6,r7,rc,r4,ro,rG,r0p,r1d,rn,r0,rz],[3,w0g,wR,w0I,w4,0x3ee235bd72aec00,w1j,w1j,wt,w5,w1,w2,w0,w3,w0K,wd,wK]⟩,⟨[r4a,r1y,r4,rn,r6,r7,r1,r3,rg,re,ro,rG,r0p,r1d,rc,r0,rz],[3,w0L,w5,wl,0x7ad642ced84ec80,0x8769e727ef3e880,w4,0x4b75da16899e800,w0I,wR,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r00,r8,r3,r6,r1,rc,r1v,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,w1k,0x482d44690208640,0xb0e403e9a515130,0xf9407f1f65f3280,wn,wj,w1l,wj,0xb58d4883ec804c0,wo,wp,wq,wr,w1m,wz,wJ]⟩,⟨[r4a,r1x,r7,r3,r8,r6,r1,rn,r4,r9,ro,rG,r0p,r1d,re,r0,rz],[1,wx,0x27d088239b65080,0x2742c15ec79c980,w0r,0x3de8282ec3a9d80,w8,wl,wg,we,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r00,r1K,r3,r8,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,w1k,w1l,0x21739a091e4f5f0,0x77fd67b3d99fa00,wn,wj,w0M,wj,w0N,wo,wp,wq,wr,w1m,wz,wJ]⟩,⟨[r4a,rn,r1a,r8,re,r1,r7,r6,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[1,wl,wx,wv,wI,w8,9387293213809792,w0O,wg,we,w9,wa,wb,w7,w0e,wi,wy]⟩,⟨[r4a,r00,r1p,r3,r1,rc,r8,r6,r4,r9,ro,rG,r0p,r1d,re,r0,rz],[1,w0g,w0g,9279556681074368,w8,9466488589586624,96921457292612032,w0O,0x1bcf2b011c18fc0,0xcda87bb80d3f80,w9,wa,wb,w7,0x6073a943e09680,wi,wy]⟩,⟨[r4a,r1w,r8,r3,r6,r1,rc,r00,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[65,0x4c803877bf5860,0x5e80e20d73583e40,0x1771aa658fc8ac80,0x76d82986898ce780,0x5a011d57975b79a,0x3cc1d74ac6c86040,0xc2fc0f4a2ca0c0,0x3cc1d74ac6c86040,0x13036c120cc1cc80,0x62827a1ca8cc4e7,0x9300f1797bbf89f,95359572243311610,0x916f4f198ea72c7,0x22cd929d6720a580,0x7fbb7d28d0f2f600,-0x2902e0f36a828d99]⟩,⟨[r4a,r1k,r6,re,r1,r7,rn,r3,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[3,w0g,w1j,wR,w4,0x640d14903c1580,w0K,0xae14f2713dfe80,wf,w5,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r1t,r8,r00,r3,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,769038508770088,0x7128d06003f7bc0,4931673091250464,0x1fbe743428e5660,wn,wj,w0M,wj,w0N,wo,wp,wq,wr,0x27ae95fd7ec7000,wz,wJ]⟩,⟨[r4a,r1y,r3,rn,r6,r1,r7,re,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[3,w0L,0x1774f3802acfa80,wl,0x7ad642ced84ec80,w4,0x1f6819fb31a0d80,wR,wf,w5,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r00,r0j,rk,r6,r1,r2,r9,ri,r4,ro,rG,r0p,r1d,r0r,r0,rz],[1,wx,0x43a433967b59480,0x275801ce07bdd80,w1n,w8,0x3a780febf793f00,0x45ba2a637ceb00,95455287048063616,86980572751149888,w9,wa,wb,w7,wB,wi,wy]⟩,⟨[r4a,r00,r2N,rk,r6,r1,r2,r4,rg,rj,ro,rG,r0p,r1d,rc,r0,rz],[1,wx,wB,0xb775f66196700,w1n,w8,89359789344606336,we,wg,0x8b7454c6f9d600,w9,wa,wb,w7,wg,wi,wy]⟩,⟨[r4a,r2y,re,r4,r6,r1,r0S,rk,r7,r9,ro,rG,r0p,r1d,r8,r0,rz],[1,wx,0x46a25d17b1ad00,wg,w0J,w8,w1i,w0s,0xea93f716d85880,we,w9,wa,wb,w7,w0s,wi,wy]⟩,⟨[r4a,r02,r4,rc,r3,r1,ru,r1v,r8,r6,ro,rG,r0p,r1d,rK,r0,rz],[5,0x6073a943e0968,wj,wj,0x6ad639054415428,wn,0x66143217ea91c90,0x2c4756d01db598,0x482d44690208640,0xa23e5f7a1678e30,wo,wp,wq,wr,0x39d0bb2748c0870,wz,wJ]⟩,⟨[r4a,rn,r1x,rk,r7,r3,r1,r8,r4,r9,ro,rG,r0p,r1d,r6,r0,rz],[1,wl,wx,wI,0x27d088239b65080,0x3393ce1f911de00,w8,w0r,wg,we,w9,wa,wb,w7,0x3de8282ec3a9d80,wi,wy]⟩,⟨[r4a,r1K,r6,r7B,r3,r1,r8,rc,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,w1l,w0M,w1k,0x344a3118602cc40,wn,0x77fd67b3d99fa00,wj,wj,w0N,wo,wp,wq,wr,w1m,wz,wJ]⟩,⟨[r4a,r1a,r6,r8,r3,r1,rn,rc,r4,r7,ro,rG,r0p,r1d,re,r0,rz],[1,wx,w0O,0x260feec8455440,wu,w8,wl,we,we,0x1ffee1a38d1fd00,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r02,r1p,r3,r7,r1,r6,r8,r4,r9,ro,rG,r0p,r1d,re,r0,rz],[11,w0P,0x507db56d5f9800,0x78982b759c0cb80,0x68ad564ecd85f80,0xf3b43fb217dc1e,0x1c6982bbecb70c80,0xbeadf8275ba1180,0x1490607fb57ee580,0xa48303fdabf72c0,75078915854027437,0x18e0a6e54c14995,0x39553840af143e,0x189caedcf0c1b4d,0x749e15c30626780,0x159dc2791f6c1200,-0x6f0bbbaeaa3e0d3]⟩,⟨[r4a,r1w,r8,r3,r6,r1,rc,r02,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[125,0xb11d5b4076d660,0xc3cc7daa4ae19940,0x3ea94f37d7ea3f80,0xe2340d36244a9380,0xad15d5f736c39b2,0x74d73b8fcd0b2f40,0xc2fc0f4a2ca0c0,0x74d73b8fcd0b2f40,0x1fe0859d3c620e80,0xbd7112371d3a20b,0x11ab30b7377d2ce3,0x28b829681f41492,0x117aeabceafdf06b,0x589b5b094083bb00,0xf5a3a1ec07fa9e00,-0x4ede26c06a5d8675]⟩,⟨[r4a,r1k,r8,ru,re,r1,r6,rn,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[3,w0g,wt,0x32068a481e0ac0,wR,w4,w0Q,w0K,wf,w5,w1,w2,w0,w3,w0R,wd,wK]⟩,⟨[r4a,r1t,r8,r3,r6,r1,rc,r02,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,958718243048952,0x7b448131c1d9ec0,0x2e10595d4b3b2a0,w0M,wn,wj,0x96f2d908f1760,wj,w0N,wo,wp,wq,wr,0x37afc3499617cc0,wz,wJ]⟩,⟨[r4a,r1y,r8,ru,r6,r1,rn,re,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[3,w0L,wt,0xfb40cfd98d06c0,w0Q,w4,wl,wR,wf,w5,w1,w2,w0,w3,w0R,wd,wK]⟩,⟨[r4a,r02,r0t,rk,r2,r1,r0j,r3,ri,r4,ro,rG,r0p,r1d,r0r,r0,rz],[75,0x24ff62e0418b920,0x6c6d8f3e2fa540,0xfc5159490751db80,0x17fa2b780d914e300,0x67d9e6c7874229e,0x1b6866e443a018800,0xc75cc1860740560,0x8c357aac8fa70580,0x461abd5647d382c0,0x71aa3e21118946d,0xa99ea0787b18155,0x186e7f3e79272be,0xa7cf33e26985d0d,0xb2a282fca2ef2b40,0x93622df404c99200,-0x2d33f37408e37cd3]⟩]
theorem Q1:WidePrice73.allOkay73 17 C8=true:=by decide +kernel
abbrev C9:_L:=[⟨[r4a,r09,r4,rc,ru,r1,rK,r1v,r8,r3,ro,rG,r0p,r1d,r6,r0,rz],[15,6787192147420576,wD,wD,0x126ef0871cb63b80,w05,0xb8bfbf4bce93380,0x7ecec9dc1b1760,0xf6abf2203c48340,0x12bc9d1b236ff720,wL,w06,wM,wN,0x1e2f699d19ca4c80,w1o,-0x976d1733ff6be37]⟩,⟨[r4a,r09,r1K,r8,r3,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[15,6787192147420576,0x7ecec9dc1b1760,0x1952e6e735e256c0,0x7731652a9ccb820,w05,wD,0x1cce0a99d244e100,wD,0x72569bea312fc80,wL,w06,wM,wN,0xb8bfbf4bce93380,w1o,-0x976d1733ff6be37]⟩,⟨[r4a,r1a,r3,r8,rn,r1,rc,r6,r4,r7,ro,rG,r0p,r1d,re,r0,rz],[1,wx,wu,0x260feec8455440,wl,w8,we,w0O,we,0x1ffee1a38d1fd00,w9,wa,wb,w7,wI,wi,wy]⟩,⟨[r4a,r09,r1p,r3,ru,r1,r6,re,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[5,0xf17920481ec80,9912094637544064,0x16e10cf57ad1dc0,0x24a71e9b91cdd40,wn,0xb28e59b2147d440,0x3d953fc3ef86680,w07,wj,wo,wp,wq,wr,0x56ac2afa9e03680,wz,wJ]⟩,⟨[r4a,r1w,r6,r3,r8,r1,rc,r09,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[5,0x6ac915c6d3720,0x914882d62e3fc80,0x244140ae10b7200,0x870f7a2674b7240,wn,wj,0xa432939cc7440,wj,96501059388378240,wo,wp,wq,wr,0x3d953fc3ef86680,wz,wJ]⟩,⟨[r4a,r1k,re,r3,ru,r1,r6,rn,r4,r9,ro,rG,r0p,r1d,r8,r0,rz],[3,w0g,wR,w0R,0x32068a481e0ac0,w4,w0Q,w0K,wf,w5,w1,w2,w0,w3,wt,wd,wK]⟩,⟨[r4a,r1t,r6,r3,r8,r1,rc,r09,r4,r7,ro,rG,r0p,r1d,rK,r0,rz],[25,0xfd9d93b8362ec,0x300211ab091d7700,0xcd426dca7c11bb0,0x2a34d62c04793b40,0x229df797d7c0b8a,0x175e3f1cc29bd640,0x3d52a82ba217f0,0x175e3f1cc29bd640,0xbe905930fca4f80,0x25e36a0b05d86cf,0x388a357d7e5d5c7,0x824d514d30d0ea,0x37efbbf6232c9af,0x133ea3ed3ada0080,0x3120b9fc01988600,-0xfc607c01545e7b1]⟩,⟨[r4a,r1y,re,r8,ru,r1,r6,rn,r4,r9,ro,rG,r0p,r1d,r3,r0,rz],[3,w0L,wR,wt,0xfb40cfd98d06c0,w4,w0Q,wl,wf,w5,w1,w2,w0,w3,w0R,wd,wK]⟩,⟨[r4a,r09,r0t,rk,r2,r1,r0j,r3,ri,r4,ro,rG,r0p,r1d,r0r,r0,rz],[5,0x315483d5acba18,0xa6b3b474adf0,0x10d23927007cec80,0x1a58b3a0763cd560,wn,0x205171b95ea99980,0xe518b61a7482a8,w07,wj,wo,wp,wq,wr,0xd735784da64b180,wz,-0x32459a3e4602f0d]⟩,⟨[r4a,r0v,r8,rk,r12,ru,r1,r6,re,rb,r0t,rG,r0p,r0B,rc,r0,rz],[3,w1,0x722fcc58cffcc0,0x4d23aed6c8d3140,wB,0x4c4a843dc74b280,w4,0x21f81a37fa13e00,73884637821041216,w5,wh,w2,w0,w3,w5,wk,-0x17ff3277746a80b]⟩,⟨[r4a,r14,ru,r8,r12,r0I,r1,rb,r6,r3n,r7,r01,ro,rG,r0p,r17,r1L],[3,w0C,w0D,wv,w0e,w0E,w4,wd,w0F,w0G,w0H,wv,w1,w2,w0,w3,w0f]⟩,⟨[r4a,r14,ru,rk,r12,r8,r1,r6,re,rb,ro,rG,r0p,r17,rc,r0t,r1L],[9,w1h,0x22a79c6c967cc110,0xf108fcf30159470,0x38986390e736e00,0x3ea0214f722d4a0,w0q,0x6a076c8e35c0370,0x71c9bab7d1297f0,w00,w01,w02,w03,w04,0x5d629273aa3f3e0,4617621597902432,-0x7ef1d0ba16d20a1]⟩,⟨[r4a,r0t,rn,rk,rc,r4,r1,r1H,rg,r3,ro,rG,r0p,r17,r2,r0,r1L],[3,wh,0x812014fb63c6a80,0x9335c4b81de2e00,wt,w5,w4,0x93fd8b81062e480,w0I,0x2b3cf86ee7fbb80,w1,w2,w0,w3,0x4887b16a7c8fc80,wd,-0x3cfe9557b5f612b]⟩,⟨[r4a,r2x,r6,r7,re,r1,ru,rn,r4,r9,ro,rG,r0p,r17,r8,r0,r1L],[1,wx,0x32f198986fa8b00,80561833013291904,wI,w8,0xaf68f965401280,wl,wg,we,w9,wa,wb,w7,w0r,wi,wy]⟩,⟨[r4a,r00,rc,rk,r6,r1,r2,r4,rg,rj,ro,rG,r0p,r17,rn,r0,r1L],[1,wx,wg,0xb775f66196700,w1n,w8,0xfa0d8eaf04e80,we,wg,0x8b7454c6f9d600,w9,wa,wb,w7,wB,wi,wy]⟩,⟨[r4a,r2y,re,r4,r6,r1,r0S,rk,r7,r9,ro,rG,r0p,r17,r8,r0,r1L],[1,wx,0x46a25d17b1ad00,wg,w0J,w8,w1i,w0s,0xea93f716d85880,we,w9,wa,wb,w7,w0s,wi,wy]⟩,⟨[r4a,r02,r0t,rk,r2,r1,rc,r4,rg,r3,ro,rG,r0p,r17,rn,r0,r1L],[75,0x24ff62e0418b920,0x6c6d8f3e2fa540,0xe604035faeb27e00,0xb6b2de9add865a40,0x67d9e6c7874229e,0x5141684af4233180,0x461abd5647d382c0,0x164d55e9589f5d80,0x4769de79fbf7d960,0x71aa3e21118946d,0xa99ea0787b18155,0x186e7f3e79272be,0xa7cf33e26985d0d,0xb2a282fca2ef2b40,0x93622df404c99200,-0x2d33f37408e37cd3]⟩,⟨[r4a,r09,r0t,rk,r2,r1,rc,r4,rg,r3,ro,rG,r0p,r17,rn,r0,r1L],[5,0x315483d5acba18,0xa6b3b474adf0,0xf5599d32dc7a200,0xb68bcc7c922d960,wn,0x56ac2afa9e03680,wj,0x17c9f53d2b54a80,0x4d33c11f19f6ea8,wo,wp,wq,wr,0xd735784da64b180,wz,-0x32459a3e4602f0d]⟩,⟨[r4a,r14,ru,r8,r12,r0I,r1,rb,r3n,r7,r01,ro,rG,r0p,r17,r6,r1Z],[3,w0C,w0D,wv,w0e,w0E,w4,wd,w0G,w0H,wv,w1,w2,w0,w3,w0F,wO]⟩,⟨[r4a,r0t,r8,rk,r12,ru,r1,r6,re,rb,ro,rG,r0p,r17,rc,r0,r1Z],[3,wh,0x722fcc58cffcc0,0x4d23aed6c8d3140,wB,0x4c4a843dc74b280,w4,0x21f81a37fa13e00,73884637821041216,w5,w1,w2,w0,w3,w5,wk,0x17ff3277746a80b]⟩,⟨[r4a,rj,r3n,rac,r0v,r2,r1,r8k,rb,r01,rr,rG,r0p,r6l,r63,r0,r8g],[1,w0J,wh,w0r,w9,80468258903653248,w8,0x63a3153a0879180,90010324451977280,wl,0x4d735e751308500,wa,wb,w7,w0e,0xb749c424818dc0,wl]⟩,⟨[r3q,r2,r1c,rf,rj,r1,r0b,r5,rb,rh,r2B,rA,riL,ri,r0,r0v],[1,0x510d87fb6c8af00,wg,0x4e012539e6d0c00,w1g,w8,w6,wh,we,w9,wa,wb,w7,0x5bc0b67b7af700,wu,0x245fc2f7f9a6eec]⟩,⟨[r3q,rd,r2i,rf,r2,r1,ra,r1c,r5,ri,rb,rh,r2B,rA,r4H,r3,r0,r0v],[3,w6,w0S,w0h,w0i,w4,w6,wm,wc,wf,w5,w1,w2,w0,w3,w6,wk,w0j]⟩,⟨[r3q,rd,rz,r2,r1,ra,rf,r1c,r5,ri,rb,rh,r2B,rA,r4H,r3,r0,r0v],[3,w6,w0S,w0i,w4,w6,w0h,wm,wc,wf,w5,w1,w2,w0,w3,w6,wk,w0j]⟩,⟨[r3q,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rh,rF,rA,r4H,r3,r0,r1L],[3,wc,w6,wm,w0h,w0i,w4,w6,w0j,wf,w5,w1,w2,w0,w3,w6,wk,w0S]⟩,⟨[r3q,r5,rd,r1c,rf,r2,r1,ra,r0v,ri,rb,rh,r2B,rA,r4H,r3,r0,rbD],[1,wh,0x646ea82cfc2148,0x25864ff4ca31332,0x175fc47019597b8,84708422367758342,w8,0x79d096993a72b2,0x3399d5cb20f5450,wg,we,w9,wa,wb,w7,0x79d096993a72b2,wu,6018651157057898]⟩,⟨[r3q,rf,rq,r0z,rdb,rvb,ra,r5,rb,rac,rh,ri,r9m,r2R,rd,r7,rY,r0],[1,0x75e962754d07cc0,-0x316644a6d5d5f24,w0k,0x96df0bc2094c040,wb,w0T,wh,we,0x5842b38263ec3c0,w9,wg,wa,w7,w0T,0x1297b2c3b9a9a740,w8,wu]⟩,⟨[r3q,rq,r5F,r3,rr,r0z,r8,r2,r5,ry,rh,rdH,rcp,rcY,r1n,rY,r0],[3,wF,w0l,wS,0xfb3791e4db80900,w0U,w0l,0x9252844912e900,wc,w5,w1,w0,w3,w2,wf,w4,wd]⟩,⟨[r3q,rd,rq,ri,r0z,ra,r2,rf,r5,r0w,ry,rh,rdH,rcp,rcY,r0Z,rY,r0],[3,w6,wF,0xb377a743473c300,w0U,w6,0xbbd508bef01f580,wS,wc,w1p,w5,w1,w0,w3,w2,wm,w4,wd]⟩,⟨[r3q,rq,r5F,r3,rN,r2,r0z,rg,rf,r5,rb,rh,rdH,rcp,rcY,r0Z,rY],[3,wF,w0l,0x29615d5aa5e8e80,wk,0x9273ab644a36700,w0U,0x92ef9f510d0100,0x2f92af7e1569c80,wc,wd,w1,w0,w3,w2,0x65d27133630b640,w4]⟩,⟨[r3q,rf,r5,r7,rcl,r0z,ra,rY,r7S,rd,rU,ry,rh,r2B,r1b,r2R,r0,r42],[1,wT,wh,w0V,w0W,w0k,wU,w8,0x3ad72256ed48280,wU,w0X,we,w9,wa,wb,w7,wi,-0x4feacded7cc779]⟩,⟨[r3q,r3,r2,r7S,rU,r0z,rr,rY,r5,rcm,ry,rh,r2B,r1b,r2R,r0,r42],[1,wT,w1q,wg,w0X,w0k,w0d,w8,wh,w6,we,w9,wa,wb,w7,wi,w7]⟩]
theorem Q2:WidePrice73.allOkay73 17 C9=true:=by decide +kernel
abbrev C10:_L:=[⟨[r3q,rkV,r7,rd,ri,r0z,rY,r2,r3,ra,ry,rh,r2B,r1b,r2R,r5,r0,r42],[3,wm,0x18f501ec6726000,w6,0xb377a743473c300,w0U,w4,w1f,wS,w6,w5,w1,w2,w0,w3,wc,wd,w0S]⟩,⟨[r3q,rf,rN,rb,rcl,r0z,ra,rY,r7S,rd,rg,r5,rh,r2B,r1b,r2R,r7,r42],[1,wT,wu,wi,w0W,w0k,wU,w8,0x3ad72256ed48280,wU,w0B,wh,w9,wa,wb,w7,w0V,-0x4feacded7cc779]⟩,⟨[r3q,rb,r2,r7S,rcm,r0z,rr,rY,rN,rg,r5,rh,r2B,r1b,r2R,r3,r42],[1,wi,w1q,wg,w6,w0k,w0d,w8,wu,w0B,wh,w9,wa,wb,w7,wT,w7]⟩]
theorem Qc:WidePrice73.allOkay73 17 C10=true:=by decide +kernel
abbrev C11:_L:=[⟨[r3q,r2i,r1O,r2,rd,r7,r1,ra,r3,rp,r5,rb,rg,rh,r2B,rA,riL,r0,r0v],[5,0x8e9547cbb8e5e0,wm,wP,ws,wQ,wn,ws,wG,wm,wl,wj,wC,wo,wp,wq,wr,wV,wW]⟩,⟨[r3q,rd,r2i,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r2B,rA,r4H,r0,r0v],[5,ws,wH,wQ,wG,wP,wn,ws,wm,wm,wl,wj,wC,wo,wp,wq,wr,wV,wW]⟩,⟨[r3q,rd,rz,r7,r3,r2,r1,ra,rp,r1O,r5,rb,rg,rh,r2B,rA,r4H,r0,r0v],[5,ws,wH,wQ,wG,wP,wn,ws,wm,wm,wl,wj,wC,wo,wp,wq,wr,wV,wW]⟩,⟨[r3q,r5,rd,r1O,rp,r7,r2,r1,ra,r3,r0v,ry,rg,rh,rF,rA,r4H,r0,r1L],[5,wl,ws,wm,wm,wQ,wP,wn,ws,wG,wW,wj,0x2a9e6adf4605c00,wo,wp,wq,wr,wz,wH]⟩,⟨[r3q,rN,rd,r1O,rb,r7,r2,r1,ra,r3,r0v,rg,r5,rh,rF,rA,r4H,rp,r1L],[5,wV,ws,wm,wz,wQ,wP,wn,ws,wG,wW,0x165097792836f800,wl,wo,wp,wq,wr,wm,wH]⟩,⟨[r3q,r0q,r1O,rp,rf,r2,r1q,r67,rY,rj,rg,rb,rh,r2B,rA,r4H,r0,r1Z],[1,wh,w1r,w1s,w1t,w1u,w1v,w1w,w8,w1x,w1y,we,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r1q,r0q,rf,rp,r2,r1,r1c,r0v,re,ri,rb,rh,r2B,rA,r4H,r0,rbc],[1,0x2744cd2800c7180,wh,0x1ee8a5c89e99f00,wh,0x319c6d1cb333900,w8,0x18e16b346090880,0x1a500c4a4db3eec,0x196f31f93458f80,0x1a23620a160ee80,we,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r0q,r1O,rp,rf,r67,rj,r1q,rY,r2,rb,rg,rh,r2B,rA,r4H,r0,rbc],[1,wh,w1r,w1s,w1t,w1w,w1x,w1v,w8,w1u,we,w1y,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r1q,r0q,rf,rp,r2,r1,r1c,r0v,re,ri,rb,rh,r2B,rA,r4H,r0,r3W],[1,0x2744cd2800c7180,wh,0x1ee8a5c89e99f00,wh,0x319c6d1cb333900,w8,0x18e16b346090880,0x1a500c4a4db3eec,0x196f31f93458f80,0x1a23620a160ee80,we,w9,wa,wb,w7,wu,w0t]⟩,⟨[r3q,r3W,r0q,rf,rg,r1q,r67,rj,rp,rY,r1O,r2,rb,rh,r2B,rA,r4H,r0],[1,w0t,wh,w1t,w1y,w1v,w1w,w1x,w1s,w8,w1r,w1u,we,w9,wa,wb,w7,wu]⟩,⟨[r3q,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh,rf2,rdI,r0G,rfj,r3,r0,r0v],[3,w6,wF,w0i,w0p,w4,w6,w0h,wc,wf,w5,w1,0x322b9fafab082e3,w0,w3,w2,w6,wk,w0j]⟩,⟨[r3q,rd,rq,r2,rT,r1,ra,rf,r5,ri,rb,rh,rf3,r0v,r2R,rem,r3,r0,r9m],[3,w6,wF,w0i,w0p,w4,w6,w0h,wc,wf,w5,w1,0x37fa5955d411d12,w0j,w3,w0,w6,wk,w2]⟩,⟨[r3q,rq,rf,rd,r0z,rfj,ra,r81,rdb,r5,r4,r9,rh,rT,rem,r2R,r7,rY,r0],[1,-0x544eae5a3dfd44,wT,0xe381335fb6c160,0xbb6dd3e6802796,wa,0xe381335fb6c160,87720157411566231,83228528681065120,wh,wg,we,w9,99372546818814192,wb,w7,0x2c9cb29384bb80,w8,wi]⟩,⟨[r3q,r0d,rq,rj,r81,r0z,rfj,ra,re,rd,r5,rh,rT,rem,r2R,rb,rqo,rY,r0],[3,wf,wF,0x3286859f3717780,0x76eebadee712bb5,0x232497bb38076c2,w2,w6,w0A,w6,wc,w1,0x7eb1d09e8a716c0,w0,w3,w5,0x8b7a9277f26a280,w4,wk]⟩,⟨[r3q,rq,rj,rqo,r0z,rfj,ra,re,r5,r81,r0d,rh,rT,rem,r2R,rd,rb,rY,r0],[3,wF,0x3286859f3717780,0x8b7a9277f26a280,0x232497bb38076c2,w2,w6,w0A,wc,0x76eebadee712bb5,wf,w1,0x7eb1d09e8a716c0,w0,w3,w6,w5,w4,wk]⟩,⟨[r3q,rdc,rq,r3,rr,red,r1,r2,r5,rb,rh,rT,rem,r2R,rfj,r0d,r0v,r0],[1,w6,0x8f32850578c41c,wT,w0d,0xc5e46b064d01e7,w8,0x1b399de50494c80,wh,we,w9,we,wb,w7,wa,wg,0x245fc2f7f9a6eec,wu]⟩,⟨[r3q,rd,rq,r9,red,r1,ra,r2,rf,r5,ri,r4,rh,rT,rem,r2R,rfj,r0v,r0],[3,w6,wF,w0l,0x313171a2eddda75,w4,w6,0x49ebf9f9cda6a80,wS,wc,0x418e987e24c3800,w0p,w1,w0p,w0,w3,w2,w0j,wd]⟩,⟨[r3q,r5W,r7,rb,rp,rf,rd,r1,ra,rX,r0v,rm,r5,rh,rF,rA,r4H,r0,r1L],[3,0x6392553c8c331c0,0xd6cc0f0ba745a80,w5,wg,wS,w0Y,w4,w0Y,w0T,0x6a2d08a96d91144,-0x5842b38263ec3c0,wc,w1,w2,w0,w3,wk,0x1ff93b9334a26f5]⟩,⟨[r3q,r7,rm,rd,r3,r2,r1,ra,rp,r0v,r5,rb,rg,rh,r2B,rA,rad,r0,r4l],[5,wQ,w0m,ws,wG,wP,wn,ws,wm,wW,wl,wj,wC,wo,wp,wq,wr,wV,wH]⟩,⟨[r3q,ra,rm,rd,r3,r2,r1,r7,r5,rp,rb,rg,rh,rF,rdI,r07,r0v,r0,r5s],[5,ws,w0m,ws,wG,wP,wn,wQ,wl,wm,wj,wC,wo,wp,wq,wr,wW,wV,wH]⟩,⟨[r3q,r7,rd,rcn,rX,rm,r1,ra,r5,r0v,rf,rp,ry,rh,r2B,r1b,r2R,r0,r42],[3,0xf4b55596ddcfb00,w0Y,0xc724aa791866380,0x80027ba8830b480,-0xbbd508bef01f580,w4,w0Y,wc,0x13151b32285f74c4,wS,w0X,w5,w1,w2,w0,w3,wd,0x1ff93b9334a26f5]⟩,⟨[r3q,rf,rm,r2,rd,r28,r5,r1,r0w,ra,r0v,rU,ry,rh,r2B,r1b,r2R,r0,r42],[5,wG,w0m,0xc724aa791866380,ws,w0m,wl,wn,-0x2a9e6adf4605c00,ws,wW,0x12b1cc1702164500,wj,wo,wp,wq,wr,wz,wH]⟩,⟨[r3q,rm,rd,r3w,r7,r1,rkW,rf,r0v,ra,r0d,ry,rh,r2B,r1b,r2R,r5,r0,r42],[1,-0x3e9c583fa55fc80,wU,w0W,w0V,w8,0x42618e285d77680,wT,0x65c5e660d7526ec,wU,w0X,we,w9,wa,wb,w7,wh,wi,0xaa86931118b7a7]⟩,⟨[r3q,r7,rd,rb,rX,rm,r1,ra,r5,r0v,rN,rg,rf,rh,r2B,r1b,r2R,rcn,r42],[1,w0V,wU,wi,w0W,-0x3e9c583fa55fc80,w8,wU,wh,0x65c5e660d7526ec,wu,w0B,wT,w9,wa,wb,w7,0x42618e285d77680,0xaa86931118b7a7]⟩,⟨[r3q,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rh,rF,rA,rad,r2,r2a],[3,w1z,w4,w1A,w1B,wd,wE,w1C,w1D,wv,w1E,wv,w1,w2,w0,w3,w1F,w0f]⟩,⟨[r3q,rp,r4O,rcX,rX,rm,r1,r0v,ree,re,r4,r7,rh,rF,rA,rad,r0,r2a],[3,wg,0x143bf434f5810580,0x2e07293776b73600,0x2210d8ea8fd06e00,-0xfb3791e4db80900,w4,0x1b016c56e5cb9bc4,wc,0x1dc15d94dfec4400,w5,0x24286d143b1de100,w1,w2,w0,w3,wd,-0xb6b8e1e5d7ac0b]⟩,⟨[r3q,r13,rm,rr,rhl,rf,r0z,r1Q,rY,r4,r9,rh,rF,rA,rad,r6M,r0,r2a],[31,w0T,0x72978b8c99cd3480,0x77c76ac9be824780,w0Z,0x2a77236f64961580,0x10feeb14683292746,0x4e1fa7721d6fd400,0x2aecd6db014b226,0x39f3f8adb9ab6f80,0x1cf9fc56dcd5b7c0,0x2efb460dab169b9,0x461c04e34ac5b01,0xa19312e4d621c6,0x455c786ea67efd9,0x3f23d7eade608280,0x3ceb240f87194a00,-0x2bd80538c3675247]⟩,⟨[r3q,rm,r3,rr,r6M,r0z,rY,rhm,r2,r4,r9,rh,rF,rA,rad,r1Q,r0,r2a],[1,w0l,0x3b8ff57e1fa5980,w0d,0x29ffe41cf5f7540,0x2e3d8ab6c0b0a7a,w8,wh,w1q,wg,we,w9,wa,wb,w7,w0l,wi,-0x3ce84b4c9d3959]⟩,⟨[r3q,r13,rm,rH,r0w,r2,r0z,rf,rY,ri,r4,rh,rF,rA,rad,r28,r0,r2a],[3,w0P,w1G,0x676b0584621eb80,-0x1552464a70beb180,w0Z,w1H,wS,w4,wf,w5,w1,w2,w0,w3,w1I,wd,wK]⟩,⟨[r3q,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rh,rF,rA,rad,rm,r0,r2a],[9,w10,w0q,w11,w12,w13,w14,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,-0x5adb0debffa7221]⟩,⟨[r3q,r0K,r7,rY,rm,rE,r0L,r0z,r3,r4,r9,rh,rF,rA,rad,rf,r0,r2a],[3,wc,wX,w4,wY,ww,wt,wE,ww,wf,w5,w1,w2,w0,w3,wZ,wd,w0f]⟩,⟨[r3q,r0K,r3,r7,r0L,rm,r0z,rY,rE,r4,r9,rh,rF,rA,rad,rf,r0,r2a],[3,wc,ww,wX,wt,wY,wE,w4,ww,wf,w5,w1,w2,w0,w3,wZ,wd,w0f]⟩]
theorem Q3:WidePrice73.allOkay73 18 C11=true:=by decide +kernel
abbrev C12:_L:=[⟨[r3q,r1C,rY,rm,rf,rb,r0z,rE,r6c,rH,r3,rp,rh,r2B,rA,r4H,r2,r3W],[3,w1z,w4,w1A,w1B,wd,wE,w1C,w1D,wv,w1E,wv,w1,w2,w0,w3,w1F,wO]⟩,⟨[r3q,r13,rm,r2,r1Q,r3,r0z,rY,r7,r4,r9,rh,r2B,rA,r4H,rH,r0,r3W],[3,w0P,w1G,0xe76f8aba6cc080,w1I,0x3f3efd61b9aac00,w1H,w4,0x3ba04650a65a900,wf,w5,w1,w2,w0,w3,w0Z,wd,0x1e4904a3ffe260b]⟩,⟨[r3q,r29,rY,rX,rE,r0z,r2,r40,rr,r4,r9,rh,r2B,rA,r4H,rm,r0,r3W],[9,w10,w0q,w11,w12,w13,w14,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,w1J]⟩,⟨[r3q,r0K,r7,r3,rm,rE,r0z,r0L,rY,r4,r9,rh,r2B,rA,r4H,rf,r0,r3W],[3,wc,wX,ww,wY,ww,wE,wt,w4,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,r0K,r7,rY,r0L,r3,r0z,rm,rE,r4,r9,rh,r2B,rA,r4H,rf,r0,r3W],[3,wc,wX,w4,wt,ww,wE,wY,ww,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,r1C,rY,r3,rf,rm,r0z,rb,r6c,rH,rE,rp,rh,r2B,rA,r4H,r2,r4T],[3,w1z,w4,w1E,w1B,w1A,wE,wd,w1D,wv,w1C,wv,w1,w2,w0,w3,w1F,wO]⟩,⟨[r3q,r13,rm,r7,r1Q,r3,r0z,rY,r2,rH,r4,r9,rh,r2B,rA,r4H,r0,r4T],[3,w0P,w1G,0x3ba04650a65a900,w1I,0x3f3efd61b9aac00,w1H,w4,0xe76f8aba6cc080,w0Z,wf,w5,w1,w2,w0,w3,wd,0x1e4904a3ffe260b]⟩,⟨[r3q,r29,r2,rY,rX,r0z,rE,r40,rr,r4,r9,rh,r2B,rA,r4H,rm,r0,r4T],[9,w10,w14,w0q,w11,w13,w12,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,w1J]⟩,⟨[r3q,r0K,rE,r3,rm,r0L,r0z,r7,rY,r4,r9,rh,r2B,rA,r4H,rf,r0,r4T],[3,wc,ww,ww,wY,wt,wE,wX,w4,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,r0K,r7,rY,r0L,r3,r0z,rm,rE,r4,r9,rh,r2B,rA,r4H,rf,r0,r4T],[3,wc,wX,w4,wt,ww,wE,wY,ww,wf,w5,w1,w2,w0,w3,wZ,wd,wO]⟩,⟨[r3q,rp,rm,r3,r0f,r7,rfT,ra,r2,rd,r5,rb,rg,rh,r2B,rA,r07,r0,r5a],[5,wm,w0m,wG,-0x6ec64b7f7f3582,wQ,wH,ws,wP,ws,wl,wj,wC,wo,wp,wq,wr,wV,-0x75808fa9fbc311e]⟩,⟨[r3q,rd,r2,rp,r0f,rm,r3,ra,r5,r5a,r7,rb,rg,rh,rF,rA,r07,r0,rfU],[5,ws,wP,wm,-0x6ec64b7f7f3582,w0m,wG,ws,wl,-0x75808fa9fbc311e,wQ,wj,wC,wo,wp,wq,wr,wV,wH]⟩,⟨[r3q,r1C,r0f,r2,r0q,r3,rE,rH,rf,r5a,rb,rp,rh,r2B,rA,r07,rm,r5J],[9,w1h,-0xc764ee4be4f9ea,0x76cb6c57db1b2a0,0x31371b6d268320,0x5128a3da8143f80,0xecfb9128f550ec0,0x381ad38a2204700,0x1d2f9b08e439b1c0,0x27c9bb9fae8aaeca,w00,0x3e41b6f7c6d4d40,w01,w02,w03,w04,0x2b4fb9938b6b4080,0x7ad7e3c6539c721]⟩,⟨[r3q,r13,rm,rg7,r0f,rf,r5a,r4O,rH,r4,r9,rh,r2B,rA,r07,rct,r0,r5J],[7,0x466dfebfb3a500,0x90c361fb8051180,0x1bd1d30f041d2400,-0x9b159ce5b217b6,0x563759458288f80,0x1bbf8f0fdcd7c9d6,0x64bea2c3b009f80,0x63cd961888bb980,0xd160edce7dc6380,0x68b076e73ee31c0,0xa9bd603161de11,0xfd4c74c1924619,0x247c0c8640de56,0xfa9868c9935731,0x142d4b4e63d4be80,0xdc17bc171163a00,0x46aa6029551036f]⟩,⟨[r3q,r13,r1Q,r2,r0f,raK,r4O,r5a,rm,r4,r9,rh,r2B,rA,r07,rf,r0,r5J],[1,wx,0xc5520f56b2e860,0x56e62dec85e95e0,-6236055000412442,0x26dafb06b03b640,0x93037df2572960,0x4daea5957a0807a,0x1bcf2b011c18fc0,wg,we,w9,wa,wb,w7,0x4a8cf8c2790d9a0,wi,0xa1856e1554b759]⟩,⟨[r3q,r29,r0f,r5a,rX,rE,r2,r40,rr,r4,r9,rh,r2B,rA,r07,rm,r0,r5J],[9,w10,-0xc764ee4be4f9ea,w13,w11,w12,w14,w15,w16,w17,w18,w01,w02,w03,w04,w19,w00,w1J]⟩,⟨[r3q,r0K,rE,r7,rm,r0L,r5a,r0f,rf,r3,r4,r9,rh,r2B,rA,r07,r0,r5J],[3,wc,ww,wX,wY,wt,wE,-0x4276fa194c534e,wZ,ww,wf,w5,w1,w2,w0,w3,wd,wO]⟩,⟨[r3q,r0K,r0f,r3,r0L,rf,rm,r5a,r7,rE,r4,r9,rh,r2B,rA,r07,r0,r5J],[3,wc,-0x4276fa194c534e,ww,wt,wZ,wY,wE,wX,ww,wf,w5,w1,w2,w0,w3,wd,wO]⟩,⟨[r3q,rp,r1Y,r3,rfV,r7,rm,ra,r2,rd,r5,rb,rg,rh,r2B,rA,r07,r0,r7Q],[15,0x155bb2c4f676a100,wn,0x1bcc4403ba89d700,0x3c4bd4a37af9109,0x18d22cb190dde00,w1p,wA,0x98a9bf2fa095380,wA,wB,wD,0x2408662c60427b80,wL,w06,wM,wN,w0n,-0x159954a45fb55dd8]⟩,⟨[r3q,r5,r1Y,r2,rp,rX,rm,r3,ra,rf,r7Q,ry,rd,rh,rF,rdI,r07,r0,rpA],[15,wB,wn,0xaa75fd5d55bd180,0x12b1cc1702164500,0x2a9e6adf4605c00,w1p,0x1aaf8020df375900,wA,80154272495468032,-0x159954a45fb55dd8,wD,wA,wL,w06,wM,wN,w1o,0x3c4bd4a37af9109]⟩,⟨[r3q,rN,r1Y,r2,rp,r3,rm,rH,ra,rb,rd,rg,r5,rh,rF,rdI,r07,r7,r7Q],[3,wk,w8,0x3eb0cad82e808b8,0x2430310e064c1c8,wS,-0x2430310e064c1c8,0x28328dc251fb606,w1a,wd,w1a,0x75bf8d1f23b4658,wc,w1,w2,w0,w3,0x251f47255e8f138,-0x4ccf8d7157ef88]⟩,⟨[r3q,rfW,r7Q,r2,rE,rf,rm,r0q,r3,rY,rH,rp,rb,rh,r2B,rA,r07,r0],[3,85416050596188171,0x5ef7b2a105ef4ee,0x2a588d6178b6c80,0x2886c3fdb645780,0x83d85535cea7680,0x5f70e9ef0cc1800,wc,6339793109040640,w4,0x165d7d88f593c80,wg,w5,w1,w2,w0,w3,wk]⟩,⟨[r3q,rp,rm,r3,r2,raa,rE,ra,rf,rd,r5,rb,rg,rh,r2B,rA,r07,r0,rbG],[3,0x384977ef2f49ccb,0x4025cb44baf43e,0x57baab723efa26,0x92292cf9c5e3992,w4,wH,w1a,0x6791a902c060bdd,w1a,wc,w5,0x4f20942bea3f4e1,w1,w2,w0,w3,wk,9148194628111700]⟩]
theorem Q4:WidePrice73.allOkay73 18 C12=true:=by decide +kernel
abbrev C13:_L:=[⟨[r3q,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh,rf4,rdI,r0G,rfa,r0,r0v],[15,w0u,w0v,wA,wC,w1b,w05,wA,w0w,w0x,wB,w07,wD,wL,0x338244955ad5b2f,wM,wN,w06,w0n,w1K]⟩,⟨[r3q,rq,r3,rd,rX,r10,r1,ra,rf,r2,r5,rp,rb,rh,rf5,r0v,r2R,rfb,r0,r9m],[15,w0u,w0v,wA,wC,w1b,w05,wA,w0w,w0x,wB,w07,wD,wL,0x508be4d42805e1a,w1K,wN,wM,w0n,w06]⟩,⟨[r3q,rq,r3,rd,rX,rf6,r1,ra,rf,r2,r5,rp,rb,rh,r0v,r10,rfb,r2R,rfa,r0],[15,w0u,w0v,wA,wC,0x2e9f5e55a901109,w05,wA,w0w,w0x,wB,w07,wD,wL,w1K,w1b,wM,wN,w06,w0n]⟩,⟨[r3q,rt2,rq,r0z,rdb,r7,rvb,ra,rac,r6c,r0d,rb,rh,rf,r9m,r2R,rt3,rd,rY,r0],[1,wl,-0x2cff64bada9ba24,w0k,0x89aa6bfe179d140,0x160767b09bee2bc0,wb,0x4f19d5bd6007640,0x53dbd39668b1ec0,wh,wv,90010324451977280,w9,0x77cc54b5dd455c0,wa,w7,wl,0x4f19d5bd6007640,w8,0xb749c424818dc0]⟩,⟨[r3q,rq,r3,rd,rX,r10,r0z,ra,rf,r2,r5,rp,rb,rh,r8,rY,rcp,rfb,rfa,r0],[3,0x175f22773b7159c,0x5c077607914e10,w1c,5120456611793836,0x7c315bfa35eb0b,0x41840bcaa8ca96,w1c,0x53339578423dcf0,0x97083a5fe98fb44,wc,wg,w5,w1,0x3e29d31ce156c0c,w4,w3,w0,w2,wk]⟩,⟨[r3q,rd,rq,r2,rT,rf,ra,rY,r5,ri,rb,rh,rnb,r81,rem,rfj,r3,r1I,r0,r2I],[3,w6,wF,w0i,0x2b87caea0de9f56,w0h,w6,w4,wc,wf,w5,w1,w3,0x23c4b52a6a8b44b,w0,w2,w6,w1L,wk,83569078888047078]⟩,⟨[r3q,r97,r3,rfj,r2g,raG,r2,ra,rf,rY,r5,r0g,rb,rh,rd,rem,rvc,rq,r0,r2I],[15,92329291235831241,w0v,0xd6c36799769f48,wC,w1b,w0x,wA,w0w,w05,wB,w07,wD,wL,wA,wM,wN,w0u,w0n,0x1b282ef1191b4a7e]⟩,⟨[r3q,rd,r97,r2,rem,rf,ra,r3,rY,r5,rb,rh,r7R,rq,r0Z,rnb,r1n,r1I,r0,r2I],[3,w6,w2,0x6148e674a865494,w0,0x461f4d504c0c728,w6,84807498778043352,w4,wc,w5,w1,w0,wF,0x2a31ac034a04dec,w3,w5,w1L,wk,83569078888047078]⟩]
theorem Q7:WidePrice73.allOkay73 19 C13=true:=by decide +kernel
abbrev C14:_L:=[⟨[r3q,rq,r3,rd,rX,r10,r2,ra,rf,rY,r5,rp,rb,rh,rna,rdI,rF,rfa,r6b,r0,r2I],[15,w0u,w0v,wA,wC,82456549872888174,w0x,wA,w0w,w05,wB,w07,wD,wL,wN,wM,0xf9d69c535c63a3,82456549872888174,0x431fae5a909bed2,w0n,0x16081aefdf34935a]⟩,⟨[r3q,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rh,rvc,r5,r8,rn9,r0g,riO,r0,r2I],[3,w4,0x175f22773b7159c,w1L,5120456611793836,0x7c315bfa35eb0b,w1c,w1c,0x5c077607914e10,0x53339578423dcf0,0x7c2ec16ee2eaef0,w5,w1,w3,wc,0x23505a2bdab1fb8,w0,wg,w2,wk,0x319ab12562bce12]⟩,⟨[r3q,rY,rq,rT,r2g,r1D,rd,ra,r3,rf,r2,rb,rh,rem,r5,riO,rna,r0g,rfj,r0,r2I],[21,0x1d140d6b1164722,0x130db59f20ae1624,0x2900a009cf35b92,0xdbd7902e80c1004,0x6b4e1f7f3fa1ce1,0x1384f72a222273ac,0x1384f72a222273ac,0x142c615022522030,0x12be644eafa20cd0,0x1e0d36a25cec6ba8,0x13a1164b5bca9540,0x1fd382094259a33,0x6d742592c29b02,0x1a693f87e35de00,0xd54f833a8611bb,0x2efc93a5cba0593,0xd160edce7dc6380,0x22295db0a30c090,0x15a35cf8f77818c0,0x22f1cf50cd3560ce]⟩]
theorem Qb:WidePrice73.allOkay73 20 C14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG128Psi73psidx301a0n0Y1
end
open ProximityPrize.SubmissionBinaryLower.GPayG128Psi73psidx301a0n0Y1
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
theorem G128Psi73psidx301a0n0Y1:JRulesB72 .d .psi 128 ⟨257319011253087488,257319011253087488,-377127034153337600,68575634832811364,175014684848645276,-243590319681456640,-40306468573463580,0,6236055000412442,377127034153337600,5664054078596608,-67354108137590848,-105602190146982420,6825355986729767,10185319065043167,1467070342204794,0⟩ 10076617143365895 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have d:=h.q.he.1
  have u0:=h.q.hr
  have u2:=h.q.hv.1
  have u7:=h.q.hv.2
  have u8:=h.q.hi
  have v0:=h.limit
  have v2:=hz.hw
  have v4:=h.pay.pos
  have y1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have x : 0 ≤ max (T-2) 0:=le_max_right _ _
  have v1 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  have cashZ : 128≤z∨4*(k-r+w)≤ -3*128∨(4*(k-r+w)= -2*128∧4*128≤yJ∧-4*128≤yW)∨(4*(k-r+w)= -128∧2*128≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨l,c2,c9,e6⟩|⟨l,c2⟩|⟨l,c2⟩|⟨l,c2⟩|⟨l,c2⟩
  ·have mixZ:=pickZero73_0 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨y,a8,b3,b6⟩|⟨y,a8,b3,b6,c6⟩;rcases splitGap53 h.modT (by decide) (0) with a0|a0;exact p16 Q5 0 l u8 erz u2 n ezr v4 a0 h.cz c2 c9 b6 x;exact p16 Q5 1 l re erz ezr n u8 v4 v1 un h.cz c2 c9 b6 a0;exact p16 Q5 2 l un u8 erz n re ezr v4 v1 c2 c9 c6 x b6
  ·rcases h.noGPay with y|⟨y,a8⟩|y
   ·exact vd8 Qa 0 v2 d az y h.b0 u2 u7 h.so l
   ·rcases h.cash67 with a0|⟨a0,j⟩
    ·exact vd1 Q6 0 y a0
    ·have mixZ:=pickZero73_1 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,a6⟩|⟨m,a6,b5⟩;exact p17 Q1 0 a8 v2 u0 az y n v1 erz j u2 av h.cz s t a6 l;exact p17 Q1 1 a6 v2 u0 az y n v1 erz j u2 av a8 s t b5 l
   ·have mixZ:=pickZero73_1 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j⟩|⟨a0,j,b1⟩
    ·rcases h.zeros60 with ⟨m,a6⟩|⟨m,a6⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩
     ·exact p17 Q1 2 a6 v2 ez az u0 n erz u7 v1 h.cz s t j ezr y l
     ·exact p17 Q1 3 y v0 ez ezr m n a6 un d h.cz s t j u8 x l
     ·rcases h.zero67plus with a5|a5|a5|a5|⟨a5,b7⟩|a5|a5|a5;exact vd1 Q6 0 a5 m;exact vd3 Q0 0 a5 a6;exact p17 Q1 4 b2 ezr u2 erz n v2 b5 m un h.cz s t j a5 x l;exact p17 Q1 5 a5 erz u7 n v2 u0 d m ut h.cz s t j v0 x l;exact p17 Q1 6 a5 un u7 n ezr v0 b7 m erz h.cz s t j d x l;exact p17 Q1 7 a5 u7 u2 ezr m n erz d b5 ut h.cz s t j x l;exact p17 Q1 8 a5 u7 un n d erz u2 ezr m h.cz s t j v0 x l;exact p17 Q1 9 a5 m v0 erz u2 n d un u7 h.cz s t j ezr x l
     ·rcases h.zero66 with a5|a5|a5|a5
      ·exact vd1 Q6 0 a5 m
      ·exact vd3 Q0 1 a6 a5
      ·rcases h.vCases with a9|⟨a9,b8,c7,b9,d2,e0⟩
       ·rcases h.alignedZero73 m a6 with ⟨o,alignedPay⟩|⟨⟨o,c4⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with b4|b4;exact p17 Q1 10 b2 u0 d erz n ezr o m u2 h.cz s t j b4 x l;exact p17 Q1 11 b4 u2 d u0 erz n v0 m ut h.cz s t j u7 x l;rcases alignedPay with b4|⟨b4,d6⟩;exact p17 Q1 12 b2 c4 d u0 n ezr erz m u2 h.cz s t j b4 x l;exact p17 Q1 13 v0 d6 u0 u7 n u2 erz m ut h.cz s t j d x l;exact p17 Q1 14 b2 o d n ezr u0 erz m ut h.cz s t j u7 x l;rcases alignedPay with b4|b4;exact p17 Q1 15 o u0 d erz n ezr b2 m u2 h.cz s t j b4 x l;exact p17 Q1 16 b4 erz u7 n u2 v0 d m ut h.cz s t j u0 x l;rcases alignedPay with b4|b4;exact p17 Q1 17 o u0 b2 d n ezr erz m u2 h.cz s t j b4 x l;exact p17 Q1 18 b4 d v0 erz n u2 u7 m ut h.cz s t j u0 x l
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a9
        exact p17 Q1 19 b2 vr ez erz n u8 ut uv m h.cz s t j b8 x l
      ·exact p17 Q1 20 b2 a5 ez erz n u8 m un y1 h.cz s t j ezr x l
     ·exact p17 Q1 21 b2 u7 m erz n b5 ez u2 ut h.cz s t j u0 x l
     ·rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩
      ·rcases h.alignedZero73 m a6 with ⟨a9,alignedPay⟩|⟨⟨a9,b8⟩,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q1 22 b2 m ezr d n v2 a9 u0 erz h.cz s t j o x l;exact p17 Q1 23 v0 o ez u2 d n u0 m ut h.cz s t j erz x l;rcases alignedPay with o|⟨o,c4⟩;exact p17 Q1 24 b8 erz a9 d n u0 ezr m u2 h.cz s t j o x l;exact p17 Q1 25 c4 erz u0 d n v0 ezr m u2 h.cz s t j u7 x l;exact p17 Q1 26 b2 a9 d u2 n erz u0 m ut h.cz s t j u7 x l;rcases alignedPay with o|o;exact p17 Q1 27 a9 u0 d erz n ezr b2 m u2 h.cz s t j o x l;exact p17 Q1 28 o u0 v2 u7 n erz v0 m ut h.cz s t j d x l;rcases alignedPay with o|o;exact p17 Q1 29 a9 u0 d erz n ezr b2 m u2 h.cz s t j o x l;exact p17 Q1 30 o u0 v2 erz n v0 u7 m ut h.cz s t j d x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
       exact p17 Q1 31 b2 y ez u8 n vr d uv m h.cz s t j b7 x l
     ·rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩
      ·rcases h.alignedZero73 m a6 with ⟨a9,alignedPay⟩|⟨⟨a9,b8⟩,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩|⟨a9,alignedPay⟩;rcases alignedPay with o|o;exact p17 Q2 0 b2 m ezr v2 n o a9 u0 d h.cz s t j erz x l;exact p17 Q1 23 v0 o ez u2 d n u0 m ut h.cz s t j erz x l;rcases alignedPay with o|⟨o,c4⟩;exact p17 Q2 1 b2 b8 u0 d n ezr erz m u2 h.cz s t j o x l;exact p17 Q2 2 c4 d u0 v0 n ezr erz m u2 h.cz s t j u7 x l;exact p17 Q2 3 b2 a9 d v2 n erz u7 m ut h.cz s t j u0 x l;rcases alignedPay with o|o;exact p17 Q2 4 a9 erz d u0 n ezr b2 m u2 h.cz s t j o x l;exact p17 Q2 5 o u7 d v2 n erz v0 m ut h.cz s t j u0 x l;rcases alignedPay with o|o;exact p17 Q2 6 a9 erz d u0 n ezr b2 m u2 h.cz s t j o x l;exact p17 Q2 7 o u7 u0 v2 n erz v0 m ut h.cz s t j d x l
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a5
       exact p17 Q2 8 b2 y ez u8 n vr d uv m h.cz s t j b7 x l
    ·exact p17 Q2 9 j u0 ez az v2 n erz u7 v1 y s t b1 ezr x l
  ·rcases h.noGPay with y|⟨y,a8⟩|y
   ·exact vd8 Qa 1 h.so v2 d az y h.b0 u2 u7 l
   ·rcases h.cash67 with a0|⟨a0,j⟩
    ·exact vd1 Q6 0 y a0
    ·have mixZ:=pickZero73_2 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,a6⟩
     ·exact p17 Q2 10 a8 v2 u0 az y n v1 erz j u2 av h.cz s t a6 l
   ·have mixZ:=pickZero73_2 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j⟩
    ·rcases h.zeros60 with ⟨m,a6⟩|⟨m,a6⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩|⟨m,a6,b5,b2⟩;exact p17 Q2 11 a6 v2 ez az u0 n erz u7 v1 h.cz s t j ezr y l;exact p17 Q2 12 y v0 ez ezr m n a6 un d h.cz s t j u8 x l;exact p17 Q2 13 b2 erz u2 u7 n v2 v0 m ut h.cz s t j u0 x l;exact p17 Q2 14 b2 ezr ez erz n u8 m un y1 h.cz s t j v0 x l;exact p17 Q2 15 b2 u7 m erz n b5 ez u2 ut h.cz s t j u0 x l;exact p17 Q2 16 b2 y ez u8 n ezr m un d h.cz s t j v0 x l;exact p17 Q2 17 b2 y ez u8 n ezr m un d h.cz s t j v0 x l
  ·rcases h.noGPay with y|⟨y,a8⟩|y
   ·exact vd8 Qa 2 h.so v2 d az y h.b0 u2 u7 l
   ·rcases h.cash67 with a0|⟨a0,j⟩
    ·exact vd1 Q6 0 y a0
    ·have mixZ:=pickZero73_3 (by decide) l mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m,a6⟩
     ·exact p17 Q2 18 a8 v2 u0 az y n v1 j u2 av h.cz s t a6 erz l
   ·have mixZ:=pickZero73_3 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j⟩
    ·exact p17 Q2 19 y u0 ez az v2 n erz u7 v1 h.cz s t j ezr x l
  ·rcases cashZ with y|y|⟨y,a8,b3⟩|⟨y,a8⟩|y
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j,b1⟩|⟨a0,j,b1⟩|⟨a0,j⟩
    ·exact p16 Q5 3 y ez kwz n u8 uk v4 uv v1 s j b1 kz x l
    ·exact p16 Q5 4 y ez kwz n u8 uk v4 uv v1 s t b1 kz x l
    ·rcases h.vCases with m|⟨m,a6,b5,b2,d4,e1⟩
     ·rcases h.fix with a5|⟨a5,b7,c0⟩;rcases splitGap53 h.q.hp (by decide) (31) with a9|a9;exact vd6 Q8 0 kwz a9 u2 ez a0;rcases splitMultiple53 hb0 (by decide) (-3) with o|o;exact p16 Q5 5 y1 y ut n u8 h.q.hK v4 a5 m kwz s t j x o;exact p16 Q5 6 a5 y m n h.b0 h.so u8 v4 ut a9 s t j y1 x o;rcases h.uCases with a9|⟨a9,b8,c7,b9,d2⟩;rcases splitGap53 h.q.hp (by decide) (31) with o|o;exact vd6 Q8 1 kwz u2 o ez a0;rcases splitGap53 h.modT (by decide) (0) with b4|b4;exact vd2 Q9 0 a5 a9 b4;rcases splitMultiple53 hb0 (by decide) (-3) with c3|c3;exact p16 Q5 7 m y1 y n u8 b4 v4 v1 kwz s t j h.q.hK un c3;exact p16 Q5 8 b4 un y m n h.b0 h.so u8 v4 v1 o s t j y1 c3;rcases h.cash67 with o|⟨o,c4⟩;exact vd1 Q6 0 a5 o;rcases splitGap53 h.q.hp (by decide) (31) with b4|b4;exact vd6 Q8 2 kwz u2 ez b4 a0;exact p17 Q2 20 y1 c4 b4 y u8 n d2 v1 av m s t j a9 x a0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m
      rcases h.neg hz with a5|⟨a5,b7⟩;exact p16 Q5 9 a5 ez y u8 n h.b0 h.so v4 uv d4 s t j m x a0;exact p16 Q5 10 uv ez y u8 n kz b7 v4 m d4 s t j x a0
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j,b1⟩|⟨a0,j,b1⟩|⟨a0,j⟩;exact vd3 Q0 2 a0 y;exact vd3 Q0 2 a0 y;exact p16 Q5 11 ez kwz n u8 uk v4 uv v1 h.cz s t j kz x y
   ·exact p16 Q5 12 ez kwz n u8 uk v4 uv v1 h.cz s t b3 kz y x
   ·have mixZ:=pickZero73_4 (by decide) l mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨a0,j,b1⟩|⟨a0,j,b1⟩|⟨a0,j⟩;exact p16 Q5 13 ez kwz n u8 uk v4 uv v1 h.cz s j b1 kz l x;exact p16 Q5 14 j ez kwz n u8 uk v4 uv v1 s t b1 kz l x;exact vd3 Q0 3 y a0
   ·exact vd3 Q0 4 y l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d:=h.q.hi
  have u0:=h.q.hX
  have u1:=h.q.hc
  have u2:=h.q.hL
  have u4:=h.pay.pos
  have u5:=h.q.he.1
  have u7:=h.q.hv.1
  have u9:=h.pay.floor
  have v0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have y : 0 ≤ max (T-2) 0:=le_max_right _ _
  have o : T-2 ≤ max (T-2) 0:=le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,c2⟩|⟨m,c2⟩|⟨m,c2,c9⟩|⟨m,c2,c9⟩|⟨m,c2⟩
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact p17 Q2 21 d n ie v0 u1 uk u4 o h.cz u2 u0 l uv y hg;exact p17 Q2 22 h.so m ie d u1 h.b0 n u4 uv o h.cz u2 u0 x u5 y hg;exact vd3 Q0 5 m j;exact vd3 Q0 6 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact p18 Q3 0 m n d h.so u7 u1 h.b0 u5 av u4 o un h.cz u2 u0 l y hg;exact p18 Q3 1 h.so m u7 u5 d u1 h.b0 av n u4 o un h.cz u2 u0 x y hg;exact vd3 Q0 5 m j;exact vd3 Q0 6 m j
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 7 m j;exact p17 Q2 23 h.so m d u1 h.b0 ie n u4 uv o h.cz u2 u0 x u5 y hg;exact vd3 Q0 8 m j;exact vd3 Q0 9 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 7 m j;exact p18 Q3 2 h.so m u7 u5 d u1 h.b0 av n u4 o un h.cz u2 u0 x y hg;exact vd3 Q0 8 m j;exact vd3 Q0 9 m j
  ·rcases hf with n|n;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 10 j m;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 11 s m;exact vd3 Q0 10 t m;exact p17 Q2 24 u4 h.so n ie d u1 h.b0 hg uv o h.cz l u0 b5 u5 y j;exact vd3 Q0 12 j s;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 6 s j;exact vd3 Q0 13 t j;exact vd3 Q0 12 s j;exact p17 Q2 25 u4 h.so n ie d u1 h.b0 hg uv o h.cz u2 u0 t u5 y ef;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 10 j m;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 11 s m;exact vd3 Q0 10 t m;rcases splitGap53 h.modT (by decide) (0) with a5|a5;exact p18 Q3 3 u4 h.so n av u7 d u1 h.b0 u5 hg a5 un h.cz l u0 b5 y j;exact p18 Q3 4 a5 h.so n o u7 d u1 h.b0 u5 hg un u4 h.cz l u0 b5 av j;exact vd3 Q0 12 j s;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b5⟩|⟨s,t,b5⟩|⟨s,t⟩;exact vd3 Q0 6 s j;exact vd3 Q0 13 t j;exact vd3 Q0 12 s j;exact p18 Q3 5 u9 n av ie d hw her cm v0 un o h.cz u2 u0 t y j
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 14 j m;exact vd3 Q0 15 l m;exact vd3 Q0 16 j m;exact p18 Q3 6 hw u9 ie av d u1 n hg h.q.hv.2 uv o h.cz u2 u0 l y m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 14 j m;exact vd3 Q0 15 l m;exact vd3 Q0 16 j m;exact p18 Q3 7 u9 n av ie her v0 hw cm d o un h.cz u2 u0 l y m
  ·rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 17 j m;exact vd3 Q0 18 l m;exact vd3 Q0 19 j m;exact p18 Q3 8 hw u9 ie av d u1 n hg h.q.hv.2 uv o h.cz u2 u0 l y m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 17 j m;exact vd3 Q0 18 l m;exact vd3 Q0 19 j m;exact p18 Q3 9 m u9 ie un hw her v0 av cm n d o h.cz u2 u0 l y
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  have o:=h.q.hi
  have d:=h.q.he.1
  have u8:=h.q.ha
  have v1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have m : 0 ≤ max (T-2) 0:=le_max_right _ _
  have s : T-2 ≤ max (T-2) 0:=le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7⟩:=mixCell
     exact p19 Q7 0 hk d h.so u8 j v1 h.b0 ie o n av s h.cz wax0 hX b7 lmu m hg
    ·rcases nearDiv53 nuq with l|⟨l,a2⟩
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8⟩:=mixCell
      exact p18 Q3 10 h.so hk o j v1 h.b0 ie n uv s h.cz wax0 hX b8 lmu d m hg
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8⟩:=mixCell
      exact vd2 Q9 1 a2 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0,c5⟩:=mixCell
     exact p19 Q7 1 hk d h.so u8 j v1 h.b0 ie o n av s h.cz wax0 hg c5 xmu m wax1
    ·rcases nearDiv53 nuq with l|⟨l,a2⟩
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      exact p18 Q3 11 h.so hk o j v1 h.b0 ie n uv s h.cz wax0 hg b9 xmu d m wax1
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      exact vd2 Q9 2 a2 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0,c5⟩:=mixCell
     exact p19 Q7 2 hk d h.so u8 wax0 v1 h.b0 ie o n av s h.cz hg j xmu c5 lmu m
    ·rcases nearDiv53 nuq with l|⟨l,a2⟩
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      obtain ⟨a7,c4,e7,e8⟩:=jetCell
      rcases step53 k (21) with b4|b4
      ·rcases h.fix with c3|⟨c3,e2,e3⟩;exact p18 Q3 12 hk ie h.so g0x0 lmu h.b0 l b4 n c3 ut h.cz j xmu b9 h.q.hv.1 cm m;rcases h.cash67 with d7|⟨d7,e4⟩;exact vd1 Q6 0 c3 d7;rcases step53 a (5) with d8|d8;rcases splitGap53 h.q.hp (by decide) (31) with c8|c8;exact p18 Q3 13 um hk h.q.he.2 l g0x0 lmu h.b0 h.q.hv.2 h.so n h.cz j xmu b9 s c8 cm m;exact p17 Q2 26 ie hk g0x0 b4 wax2 h.b0 n s c8 h.cz uv wax1 b9 h.so h.q.hv.1 cm m;rcases splitGap53 (remAeps73 a) (by decide) (2) with c8|c8;exact vd2 Q9 3 ay d8 c8;rcases splitGap53 h.q.hp (by decide) (31) with d5|d5;exact p18 Q3 14 hk h.q.he.2 d5 g0x0 lmu h.b0 h.q.hv.2 n l um h.cz j xmu b9 h.so s cm m;exact p19 Q7 3 c8 hk g0x0 b4 h.q.hv.1 wax2 h.b0 d5 e4 um s h.cz ie wax1 b9 ya h.so cm m
      ·rcases h.vCases with c3|⟨c3,e2,e3,e9,e5,g0⟩
       ·exact p18 Q3 15 b4 hk d c3 wax0 v1 o n s h.cz j xmu b9 lmu um hg m
       ·have vr:=hv c3
        exact p18 Q3 16 h.so hk ut wax0 v1 h.b0 o ie n uv e5 h.cz j xmu b9 lmu hg m
     ·have x:=j
      have a5:=j
      obtain ⟨a9,b8,c7,b9⟩:=mixCell
      exact vd2 Q9 4 a2 wax0 hg
   ·rcases nu with j|j
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0⟩:=mixCell
     exact p19 Q7 4 hk d h.so u8 j g0x0 h.b0 ie o n av s h.cz h.q.hr cm c0 xmu lmu m
    ·have l:=j
     have x:=j
     obtain ⟨a5,b7,c0⟩:=mixCell
     obtain ⟨a9,b8,c7⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with a7|a7
     ·rcases h.vCases with b4|⟨b4,d6,g1,g2,g3,g4⟩
      ·exact p17 Q2 27 hk h.q.hs d b4 g0x0 h.q.hr o n a7 h.cz wax1 c0 wax0 ur cm m
      ·have vr:=hv b4
       exact p17 Q2 28 h.so hk uv g0x0 h.b0 o ie n b4 a7 h.cz wax1 c0 wax0 rv cm m
     ·exact p17 Q2 29 hk h.q.hs d a7 o g0x0 un ie n s h.cz wax1 c0 wax0 rv cm
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with l|l;exact p20 Qb 0 hk d h.so u8 j o h.b0 ie cm n av s h.cz y2 hX hL lmu3 l m g0x0;exact p20 Qb 1 cm hk l u8 j h.so h.b0 d ie o s h.cz y2 n h.q.hr xmu3 av lmu3 m g0x0;rcases nearDiv53 nuq3 with l|⟨l,a2⟩;rcases nu2 with x|x;exact p20 Qb 2 cm hk j u8 x h.so h.b0 d ie o s h.cz xmu3 n lmu2 y2 av lmu3 m g0x0;exact p19 Q7 5 h.so hk o j ie h.b0 cm n uv s h.cz y2 l xmu3 lmu3 d x m g0x0;rcases nu2 with x|x;exact p19 Q7 6 l d lmu2 u8 x o h.b0 ie cm n av s h.cz h.so xmu2 y2 hk m g0x0;exact p19 Q7 7 h.so l o xmu3 ie h.b0 d cm n s h.cz a2 hk rv y2 ur x m g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have o:=h.q.hX
  have u0:=h.q.hi
  have u1:=h.q.hL
  have u2:=h.q.hv.1
  have u4:=h.q.he.1
  have u8:=h.pay.pos
  have v1:=high.w2
  have v3:=h.q.ha
  have v4:=h.q.hc
  have v8:=h.q.hv.2
  have y5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have t : 0 ≤ max (T-2) 0:=le_max_right _ _
  have u7 : T-2 ≤ max (T-2) 0:=le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*128∨4*(k-r+w)=3*128∧-3*128≤yW∨4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Qa 3 hw n h.b0 v8 u2 h.so v3 wax0 hg
   ·exact vd8 Qa 4 u2 v3 v8 wax0 h.b0 hw h.so n hg
   ·obtain ⟨j,m,x⟩:=mixCell
    exact p18 Q3 17 hw u2 u7 av ie h.so v4 h.b0 v3 hg n u8 h.cz wax1 o x t wax0
   ·rcases fresh73 with j|⟨j,m⟩|j;exact vd3 Q0 20 j wax0;exact p18 Q3 18 u2 n h.so u4 u0 v4 h.b0 av hg u8 u7 un h.cz u1 o m t wax0;exact vd3 Q0 21 wax0 j
   ·obtain ⟨j,m,x,b6⟩:=jetCell
    obtain ⟨l,s,b1,c1⟩:=mixCell
    exact p18 Q3 19 h.b0 n h.so u4 u0 v4 u2 u8 av u7 un h.cz wax1 wax2 c1 hg t wax0
   ·obtain ⟨j,m,x⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with l|l;rcases step53 r (89) with d|d;exact p18 Q3 20 u2 h.so d v3 n v4 h.b0 u8 hg ie av l h.cz u1 wax1 x t wax0;rcases h.uCases with a5|⟨a5,b7,c0,c5,d0⟩;rcases h.vCases with a9|⟨a9,b8,c7,b9,d2,e0⟩;rcases step53 k (83) with a7|a7;exact p17 Q2 30 ie u8 u2 a7 g0x0 h.b0 cm d h.so a5 l h.cz u1 wax1 x t wax0;exact p17 Q2 31 u4 u0 d a5 g0x0 a9 cm u8 a7 l h.cz u1 wax1 x t wax0;exact p18 Q3 21 ie n u0 h.so b8 u8 v4 a9 h.b0 hg a5 l h.cz u1 wax1 x t wax0;rcases step53 r (91) with a9|a9;exact p18 Q3 22 n h.so c0 u2 v4 a9 ie hg h.b0 um l h.cz u1 wax1 x u8 t wax0;exact p17 Qc 0 a9 u2 h.so uv g0x0 cm u0 u4 h.b0 l h.cz u1 wax1 x u8 t wax0;rcases step53 r (89) with d|d;exact p18 Q3 23 u2 h.so u7 v3 n v4 h.b0 u8 hg l un ie h.cz u1 wax1 x d wax0;rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩;rcases step53 k (83) with a9|a9;exact p17 Qc 1 ie l u7 a9 g0x0 h.b0 cm d h.so un u8 h.cz u1 wax1 x u2 wax0;exact p17 Qc 2 u7 u0 d a9 g0x0 a5 cm l un u8 h.cz u1 wax1 x u4 wax0;exact vd2 Q9 5 l un d0
   ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6,c6⟩|⟨j,m,x,b6,c6⟩
    ·rcases h.cash67 with l|⟨l,s⟩
     ·exact vd1 Q6 0 j l
     ·obtain ⟨d,a6,b5,_⟩:=mixCell
      exact p18 Q3 24 m cm n ie u7 g0x0 lm s v1 u4 av h.cz wax1 o b5 u0 wax0
    ·obtain ⟨l,s,b1,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d|d;rcases step53 p (373) with a5|a5;exact vd9 Qd 0 b6 u2 v8 m a5 n g0x0 y5 d wax0;exact p18 Q3 25 av x d v3 n v4 hg a5 v8 j u2 h.cz wax1 o b1 t wax0;rcases h.vCases with a5|⟨a5,b7,c0,c5,d0,d3⟩;rcases step53 p (399) with a9|a9;exact p18 Q3 26 b6 n a5 a9 ie g0x0 m cm j ut h.cz wax1 o b1 d t wax0;exact p18 Q3 27 n u4 a5 d g0x0 cm a9 u0 j ut h.cz wax1 o b1 m t wax0;exact p18 Q3 28 b6 n v1 a5 u0 g0x0 ie cm uv j h.cz wax1 o b1 b7 t wax0
    ·rcases h.vCases with l|⟨l,s,b1,c1,d1,d9⟩
     ·obtain ⟨d,a6,b5,_⟩:=mixCell
      exact p18 Q3 29 b6 cm v3 lm g0x0 u0 m l j ut h.cz wax1 o b5 n t wax0
     ·exact vd6 Q8 3 u0 x v1 y5 l s
    ·obtain ⟨l,s,b1,_⟩:=mixCell
     exact p18 Q3 30 b6 u2 cm n lm m g0x0 u4 j ut h.cz wax1 o b1 ie t wax0
    ·obtain ⟨l,s,b1,_⟩:=mixCell
     exact p18 Q3 31 b6 u4 u2 m n g0x0 cm lm j ut h.cz wax1 o b1 ie t wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,m⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6,c6⟩|⟨j,m,x,b6,c6⟩
     ·rcases h.cash67 with l|⟨l,s⟩
      ·exact vd1 Q6 0 j l
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 0 m cm n ie u7 g0x0 lm s v1 u4 av h.cz u1 o a6 u0 wax0
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 1 b6 n u0 m u4 g0x0 cm u2 j ut h.cz u1 o s v1 t wax0
     ·rcases h.vCases with l|⟨l,s,b1,c1,d1,d9⟩
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 2 b6 cm v3 lm g0x0 u0 m l j ut h.cz u1 o a6 n t wax0
      ·exact vd6 Q8 3 u0 x v1 y5 l s
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 3 b6 u2 u4 n lm g0x0 m cm j ut h.cz u1 o s ie t wax0
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 4 b6 u2 cm m u4 g0x0 n lm j ut h.cz u1 o s ie t wax0
    ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6⟩|⟨j,m,x,b6,c6⟩|⟨j,m,x,b6,c6⟩
     ·rcases h.cash67 with l|⟨l,s⟩
      ·exact vd1 Q6 0 j l
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 5 m cm u4 ie n g0x0 u7 s v1 lm av h.cz u1 o a6 u0 ge8
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 6 b6 n u2 m u4 g0x0 cm u0 v1 j ut h.cz u1 o s t ge8
     ·rcases h.vCases with l|⟨l,s,b1,c1,d1,d9⟩
      ·obtain ⟨d,a6⟩:=mixCell
       exact p18 Q4 7 b6 u0 cm v3 g0x0 lm m l j ut h.cz u1 o a6 n t ge8
      ·exact vd6 Q8 4 v1 x u0 y5 l s
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 8 b6 lm u4 n m g0x0 u2 cm j ut h.cz u1 o s ie t ge8
     ·obtain ⟨l,s⟩:=mixCell
      exact p18 Q4 9 b6 u2 cm m u4 g0x0 n lm j ut h.cz u1 o s ie t ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,m⟩|j;exact p18 Q4 10 av n u4 g0x1 u2 j h.b0 u0 h.so u8 u7 un h.cz u1 o y2 t g0x0;exact p18 Q4 11 h.so u0 av g0x1 n u4 h.b0 u8 g0x0 u2 u7 un h.cz m o y2 t j;rcases h.mains60 high with ⟨l,s⟩|⟨l,s,b1,c1⟩|⟨l,s,b1,c1⟩|⟨l,s,b1,c1,d1⟩|⟨l,s,b1,c1,d1⟩;exact p18 Q4 12 s g0x1 u0 h.pay.floor u4 lm v1 ie g0x0 u7 av h.cz u1 o y2 n j;rcases splitGap53 h.q.hp (by decide) (85) with d|d;rcases step53 r (170) with a5|a5;exact vd7 Qe 0 u2 v8 a5 lm s g0x0 n v3;exact p18 Q4 13 c1 n a5 g0x1 ie g0x0 b1 v1 l ut h.cz u1 o y2 d t j;exact p18 Q4 14 c1 s u0 g0x1 d b1 g0x0 n l ut h.cz u1 o y2 ie t j;rcases h.vCases with d|⟨d,a6,b5,b2,d4,e1⟩;exact p18 Q4 15 c1 g0x1 g0x0 v3 lm u0 s d l ut h.cz u1 o y2 n t j;exact vd6 Q8 5 d b1 u0 y5 v1 a6;exact p18 Q4 16 c1 lm u2 n s g0x0 g0x1 ie u4 l ut h.cz u1 o y2 t j;exact p18 Q4 17 c1 g0x1 u4 s ie n g0x0 u2 lm l ut h.cz u1 o y2 t j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,m,x⟩|j;exact p18 Q4 18 av g0x1 u4 j u2 n h.b0 u0 h.so u8 u7 un h.cz u1 o y2 t g0x0;rcases splitGap53 h.modT (by decide) (0) with l|l;exact p18 Q4 19 u8 g0x1 u0 av v3 n u4 h.b0 ie g0x0 l h.so h.cz m x y2 t j;exact p18 Q4 20 l g0x1 u0 av u4 n v1 h.b0 u7 h.so un u8 h.cz m x y2 u2 g0x0;exact p18 Q4 21 j g0x0 u0 lm ie n h.pay.floor u4 cm v1 av u7 h.cz u1 o y2 t
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p18 Q4 22 av n u4 u0 g0x1 lm h.b0 ie h.so u8 u7 un h.cz u1 o y2 t g0x0
