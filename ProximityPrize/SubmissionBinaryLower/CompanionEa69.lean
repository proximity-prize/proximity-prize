import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz4 {a b c d:Prop} (x:a) (y:b) (z:c) (w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionEa69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem uDrX {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG:ℤ}
 (e5:0<= i)
 (M:0<= -i+e)
 (n:0<= H)
 (P:0<= a)
 (h:0<= a-z)
 (g0:0<= z)
 (k2:0<= 1-z)
 (e8:0<= m)
 (a3:bZAT o g m)
 (E:0<= k+2*i-m)
 (a6:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (b6:0<= g)
 (e0:0<= s)
 (y:0<= yy)
 (f:0<= -l+2*s-o)
 (D:0<= k+3*i+T)
 (G:bZm l i m)
 (e6:bZ7 a d o R g i e m)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (p:bZh l a o R g yr)
 (L:bZAs a o R T g uu)
 (B:0<= a-o-yy+R-g+zz)
 (c0:bZF3 a o yy R g zz)
 (e4:bZ9 xr yr)
 (h5:bZAR xr yr)
 (C:bZAC xr yr)
 (b0:bZ2 yr uu zz)
 (S:bZMu R T v)
 (c8:bZBE k s a d o z i b)
 (p6:0<= 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:bZOt k s a d z i)
 (j:bZF2 k l s a d o z i v)
 (U:0<= 2-rD)
 (x:0<= 2-rE)
 (u:0<= 2*w+yr+rD)
 (c7:0<= 2-rF)
 (a5:bZM1 w xr rF yr zz rE)
 (w2:0<= rG)
 (d3:0<= 2-rG)
 (c5:bZAB d)
 (j6:bZCd yy g)
 (e3:bZAY yr zz)
 (f8:bZEF xr rD)
 (c2:bZAY a z)
 (b8:bZCh k z)
 (s1:bZLP yy g xr yr rG)
 (h4:bZFB k z zz)
 (v5:bZNA R xr rD)
 (old62:0<= 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (ubd:0<= -b)
 (utp:0<= rD)
 (plusred:bZAC g yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYB k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG)
   jFQ
  (jP 42 (jD 398216 0x28009fc37403affc157) (jP 47 (jP 26 (wNq 0xe2f03f440220218540439229d0fa10de7a) (jP 45 (wC 0xc4683485a) (jP 48 (wSg 0x7af8780af80974120b3588e71673fe0998157) (jP 28 (jP 39 (jP 29 (wBK 0x1b89bfa0835102ad41a88c16a22c588100a02b409836e29f3a5fa9414ea05181cf) (wDk 0x1bc46feb58b78c1a7587589a14b8b180af895f29a188e263ce7feb0063ef4eb06d01cf)) (jP 44 (wDk 0x1bc46feb5937841a7587589a14b8b180af895f29a188e263ce7feb00610326f60101af) (wCn 0x3b13bc0376e10402a1ae3a88c235c231fe1fc9bf1539d0f2859857e5ba9901cf))) (jP 29 (jP 54 (jP 18 jGpz (wDk 0x163258e095a45c8200c28d86288a06028703180b187d02fb393f17e08b9176d34be012f)) (jD 1414 0x1c3abf2cc3a)) (wCE 0x6f11bfa4be7bc40c059097c5c05711904681ed8414127134673fd2f96f123bc4be12ec51d81af)))))) (jP 39 (jP 45 (jP 29 (wHN 0x793fb830a628b360c408f0c994b1dc5f3a1f04b2c5a701df) (wEJ 0x29c4a7f69c5ea0054a871a11131143811840c905c49c349c7379d0fd40fa8933953a54381df)) (jP 28 (jP 29 (wA9 0x3626fd182e202ae0b8882b8044a8d21411cf1833a1e90dc4510d3702581cf) (wEg 0xe8bb002c6c6026f0ae2106102f3a8c480b4c636743e126a26d3782501cf)) (jP 29 (jP 27 (wCy 0xa6253fa988100225e81e88489e80911b96c0647153ce87930d311b63d07d06701bf) (jP 54 (jP 18 jGpz (wBm 0x17d897dc0926933882802a292c19908c81762a6007b00bec04c60763393fabf311824cf09b26612)) (jP 46 (jP 50 jGp0 (jP 43 (jP 49 (wE7 0x44a300de1e12264e14c195b064c5e020c4e5fb232b6a60981cf) (wFs 0x592e0b70a44a98e10685782c70263d9cdf404aa05fb01bf)) (jP 18 (wAD 0x7f895f71fe31803c9fc1fc220174668344c27f86ef393fd9c7884d024d8747012badf2) (wC6 0x708955818b6bc618015496855c43a12f54d803c1c20b303f3393fa0d86835e1cafca6959012f)))) (wD7 0x6e4d7c6e26e00203e834ba0c2691c54e2b6747cecfd9a0d01cf)))) (jP 50 (jP 46 jGp0 (wEJ 0x4be4c3f92f8f1842804a00c34b852c24a4bd038880d17bc5879d1fd00258991e4b812f81cf)) (wCy 0xa6253fa9881000a10f186152418043c8099151a61c1ce6fb612609c125788785301cf))))) (wBu 0xe89dc02ed84002236169980d9ea1406ac68ce87b48ae5b027f))))
  (_zz8 (_zz7 e5 M n P h g0 k2) (_zz7 e8 a3 E a6 q b6 e0) (_zz7 y f D G e6 a8 a4) (_zz7 a7 p L B c0 e4 h5) (_zz7 C b0 S c8 p6 W j) (_zz7 U x u c7 a5 w2 d3) (_zz7 c5 j6 e3 f8 c2 b8 s1) (_zz7 h4 v5 old62 ubd utp plusred bad62))
  (by decide +kernel)
private def bKA:=tree85 jP (fun i=>[jGFO,jGFP,jGp1,jGp2,jGp3,jGp4,jGp5,jGp6,jGp7,jGp8].getD i jGFO) (fun i=>[(wQB),(wCk),(wC),(wCS),(wDc),(wDf),(wE3),(wIn),(wAX),(wAF),(wC6),(wA8),(wAB),(wAY),(wBk),((fun t=>jD (t%268435456) (t >>> 28))),(wFw),(wR8),(wAJ),(wT),(wS),(wM),(wCn),(wXg),(wI5),(wAw),(wCY),(wJO),(wF2),(wAN),(wE4),(wGX),(wAx),(wFb),(wAt),(wPt),(wBE)].getD i (wQB)) (wQB) 6 4 6
set_option maxHeartbeats 14000000 in
private theorem uDrY {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG:ℤ}
 (M:0<= -i+e)
 (b1:0<= 1-e)
 (n:0<= H)
 (P:0<= a)
 (h:0<= a-z)
 (g0:0<= z)
 (k2:0<= 1-z)
 (e8:0<= m)
 (a3:bZAT o g m)
 (E:0<= k+2*i-m)
 (a6:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (b6:0<= g)
 (e0:0<= s)
 (y:0<= yy)
 (f:0<= -l+2*s-o)
 (D:0<= k+3*i+T)
 (G:bZm l i m)
 (d0:bZAI o g m a i R)
 (e6:bZ7 a d o R g i e m)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (p:bZh l a o R g yr)
 (L:bZAs a o R T g uu)
 (B:0<= a-o-yy+R-g+zz)
 (c0:bZF3 a o yy R g zz)
 (e4:bZ9 xr yr)
 (h5:bZAR xr yr)
 (C:bZAC xr yr)
 (b0:bZ2 yr uu zz)
 (S:bZMu R T v)
 (c8:bZBE k s a d o z i b)
 (p6:0<= 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:bZOt k s a d z i)
 (j:bZF2 k l s a d o z i v)
 (U:0<= 2-rD)
 (x:0<= 2-rE)
 (u:0<= 2*w+yr+rD)
 (c7:0<= 2-rF)
 (a5:bZM1 w xr rF yr zz rE)
 (w2:0<= rG)
 (d3:0<= 2-rG)
 (c5:bZAB d)
 (j6:bZCd yy g)
 (e3:bZAY yr zz)
 (f8:bZEF xr rD)
 (c2:bZAY a z)
 (b8:bZCh k z)
 (s1:bZLP yy g xr yr rG)
 (h4:bZFB k z zz)
 (v5:bZNA R xr rD)
 (old62:0<= 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (ubc:bZC a e i m k z)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (utp:0<= rD)
 (plusboost63:bZo b m k i)
 (plusred:bZAC g yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYB k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG)
   jFR
  (jP 51 (jP 46 (jP 27 (jP 47 (wQB 0x1205a21f38658e12c838c14080e8f139df4c7681391fb) (wCk 0xe1ae07e3c17c8cd6031780b9af39df01f0325db)) (wC 0xc4883685c)) (bKA 0x283ac9fe752c2bf023c84374c7c01fcef2fe22063e23e12bd5a830b0020ba57255dce774c0cc36e5dd028e2839f06ad5a89f98b0316025e7e08b213805584e213222a40ccbc120060185819af2c0272bb00945822c53e00fe7e015e2e03bc5b6f8f1f607e47971705160307080111d614437811397f4448249cf56e86cd770e380fcb8acd60317873c3c15e733e5c200609f081795dd0c19fe3be03f21e5c5c14580c1c2002239e35e02272fe444826ce3d5ba1ab1fb76ec6fe4dfe0baf02c60436103ec3f2016234f810be305e069e11f85f6e71bf9e4e89c043429f42e2ca86d5dcfa2bafc9141c55bc5a3b1c6c1de61bb708296b8ea230ad702c68d14684212c3bf3a9f985ae5ba9901df1056efc4680b302bf7b27e31cf186f12c41c99809d1274010ea18dce2fbeaec4681b27e051e232bebcd3b04df771b60ec208433f6123ca2212425c0f113c401091e3939c5f6d5b89b2f6aa4077c4b53b35bb76ec6e351837f9f1ee1053b84b10424422815ec302d1d9ce37f87482f892131cb754a03be22a7c77cf470efcffaa673de1069de2c20e63c01160d1cc28ed8e57c8ae9433392516ee5bd52c077c4c4b8a0b369d097925c154467c047cbd04a0006b8f2d9171a8bc2d0d640142405820811b0840ebfe385c780ff50e0778a68f1b8da80df037180a5ac26a20c2b5802c23404c023051800c1260ed9d4fb590dd4a3d1110f8bc3a1fd39ff50a1d000058704cfef3f1966057ef62fca39e30de25883933013a24e8021d431b9c5f7d5da3f4c60c4077c433bbe3d80afab1341120d1105c4a1c403264140d05b0c5ce2fbd030ac552b531014c0ef8886f4c418e5e0818c96c580f0801008382d0c40b07a0150d0613b9c3fffd0e13c2ad4ea62119cdbd5bb76ece8e1ae07e3c1e233580c5e3de71beb9c07c00877427079c35c0fc38ecd603178f79c6fae701f000bcaee84e0f32f39ce18dcf3d5961c7182840cd8e3c90648ee022a459694e393f15672c2a6c71c2662c7028f134ae2822b00840eafe07d60797dd76eddb0564de2c3ec73bc1cf9c1b5dc40210748884ec64c10d4688fec3d2387fe9e11046a1bc0f97e534ba009f8985748e05e1a8c0bf8de0ea22e3de1041ae0ae18a2de0cdc248e27d2a71465c0fcebc81004fc84527aa8c1c6abc083c72cd6e1012c2826c32808523e8641c3f470ff01d0a823a01303120ac97c988e47f160578e5702be3f9a37842004bd83a0d20946e827b8cb738bfa9d7e01e00d61a9f0a3cc441fa47043703c60c40f1808983671beae00ae900164120dd544d1f966a0a1029e0bc20a79c6fa3e3feddd0845e3e084080e67f0f0500e0483ba0c89c91412205a20ac647c3c12c98608a8f139df443832811067bfd0b83e5d)) (bKA 0x6d41e1f97031c1fc5c25fce532f85c36430f8cfd5c05e73ff94e971400df86f2795e1f9702fc1fccbf1ce65f0b86c861f11811d5c06e73ff94e9f1000df86f2796b6ad5abb76ec4389e835e04bfc8bb8e35b043f63433da14c10520002081e1286404b02a6a0a198329c4b1825941c4fd9416ca020a47d4e7c876c5a8f8a0bc85d7f1c9c0ff197daf04621c848170d801c39826b2bc0d8e6fc9a158f33c8fb0f22f92e3994c0c818c8276c6e091a18140236417a055c1a86023600da12f6094d658b02f2c72ffe582d48ef49fd9b62d43ec78a01caf01fe60af0040286054ff820a0a40ac60740f008c1f56ad5dbb7621c4f41af025fe3c7f07c305fd810c11c6f2448e27d2590781f6133dc505e42e9fc72703fc2904bed782310e4240b86c00e0cc33f95e06c737e4d0ac69a047d87eeffe3af81fe32fb5e08c4390902e1b00383309402b4af089a72fe4d0ac698173c8fb108ce2b))
  (_zz8 (_zz7 M b1 n P h g0 k2) (_zz8 e8 a3 E a6 q b6 e0 y) (_zz8 f D G d0 e6 a8 a4 a7) (_zz8 p L B c0 e4 h5 C b0) (_zz7 S c8 p6 W j U x) (_zz8 u c7 a5 w2 d3 c5 j6 e3) (_zz8 f8 c2 b8 s1 h4 v5 old62 ubc) (_zz8 ud9 ub3 ubn ubd utp plusboost63 plusred bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDrZ {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rF rG:ℤ}
 (e5:0<= i)
 (M:0<= -i+e)
 (b1:0<= 1-e)
 (n:0<= H)
 (P:0<= a)
 (h:0<= a-z)
 (g0:0<= z)
 (k2:0<= 1-z)
 (e8:0<= m)
 (a3:bZAT o g m)
 (E:0<= k+2*i-m)
 (a6:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (b6:0<= g)
 (e0:0<= s)
 (y:0<= yy)
 (f:0<= -l+2*s-o)
 (D:0<= k+3*i+T)
 (G:bZm l i m)
 (d0:bZAI o g m a i R)
 (e6:bZ7 a d o R g i e m)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (p:bZh l a o R g yr)
 (L:bZAs a o R T g uu)
 (B:0<= a-o-yy+R-g+zz)
 (c0:bZF3 a o yy R g zz)
 (e4:bZ9 xr yr)
 (h5:bZAR xr yr)
 (C:bZAC xr yr)
 (b0:bZ2 yr uu zz)
 (S:bZMu R T v)
 (c8:bZBE k s a d o z i b)
 (p6:0<= 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:bZOt k s a d z i)
 (j:bZF2 k l s a d o z i v)
 (U:0<= 2-rD)
 (x:0<= 2-rE)
 (u:0<= 2*w+yr+rD)
 (c7:0<= 2-rF)
 (a5:bZM1 w xr rF yr zz rE)
 (w2:0<= rG)
 (d3:0<= 2-rG)
 (c5:bZAB d)
 (j6:bZCd yy g)
 (e3:bZAY yr zz)
 (f8:bZEF xr rD)
 (c2:bZAY a z)
 (b8:bZCh k z)
 (s1:bZLP yy g xr yr rG)
 (h4:bZFB k z zz)
 (v5:bZNA R xr rD)
 (old62:0<= 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (ubc:bZC a e i m k z)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (utp:0<= rD)
 (plusboost63:bZo b m k i)
 (plusred:bZAC g yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 obtain ubd|ubd:=ubd
 .exact uDrX e5 M n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u c7 a5 w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 ubd utp plusred bad62
 .exact uDrY M b1 n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G d0 e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u c7 a5 w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 ubc ud9 ub3 ubn ubd utp plusboost63 plusred bad62
private def bKB:=tree85 jP (fun i=>[jGp9,jGUY,jGqA,jGHt,jGHu,jGqB,jGqC,jGqD,jGqE,jGqF,jGqG,jGqH,jGqI].getD i jGp9) (fun i=>[(wJz),(wDN),(wAX),(wCn),(wFo),(wBu),(wOW),(wEV),(wMS),(wCO),(wU),(wIp),(wC8),(wL1),(wB7),((fun t=>jD (t%268435456) (t >>> 28))),(wC5),(wCZ),(wDR),(wGX),(wAx),(wEr),(wBi),(wSf),(wDG),(wGp),(wBc),(wC),(wAJ),(wT),(wSY),(wT9),(wCA),(wKC),(wJn),(wD4),(wRM),(wEI),(wVd)].getD i (wJz)) (wJz) 6 4 6
set_option maxHeartbeats 14000000 in
private theorem uDra {k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rG:ℤ}
 (e5:0<= i)
 (M:0<= -i+e)
 (b1:0<= 1-e)
 (n:0<= H)
 (P:0<= a)
 (h:0<= a-z)
 (g0:0<= z)
 (k2:0<= 1-z)
 (e8:0<= m)
 (a3:bZAT o g m)
 (E:0<= k+2*i-m)
 (a6:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (b6:0<= g)
 (e0:0<= s)
 (y:0<= yy)
 (f:0<= -l+2*s-o)
 (D:0<= k+3*i+T)
 (G:bZm l i m)
 (d0:bZAI o g m a i R)
 (e6:bZ7 a d o R g i e m)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (p:bZh l a o R g yr)
 (L:bZAs a o R T g uu)
 (B:0<= a-o-yy+R-g+zz)
 (c0:bZF3 a o yy R g zz)
 (e4:bZ9 xr yr)
 (h5:bZAR xr yr)
 (C:bZAC xr yr)
 (b0:bZ2 yr uu zz)
 (S:bZMu R T v)
 (c8:bZBE k s a d o z i b)
 (p6:0<= 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:bZOt k s a d z i)
 (j:bZF2 k l s a d o z i v)
 (U:0<= 2-rD)
 (x:0<= 2-rE)
 (u:0<= 2*w+yr-zz+rE)
 (w2:0<= rG)
 (d3:0<= 2-rG)
 (c5:bZAB d)
 (j6:bZCd yy g)
 (e3:bZAY yr zz)
 (f8:bZEF xr rD)
 (c2:bZAY a z)
 (b8:bZCh k z)
 (s1:bZLP yy g xr yr rG)
 (h4:bZFB k z zz)
 (v5:bZNA R xr rD)
 (old62:0<= 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (ubc:bZC a e i m k z)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (utp:0<= rD)
 (plusboost63:bZo b m k i)
 (plusred:bZAC g yy)
 (bad62:2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w<0) : False:=by
 exact IntSum67.sumFalse
  (jYA k l s a d o z i b yy R H T v w g e m xr yr uu zz rD rE rG)
   jFS
  (jP 56 (bKB 0xa97ba80af60d84002236169d80d9ea1406aca8ce3fbbc348ae0abc3217b8c161e0f7494d21f703dc31e0020655387601b91fc408d6806b6015aa94071fe2853a9a40ce122dc24055c6b42d51e0b0273b406bdc1b84100a86b8ea230ad708c7f87f26fc94e71fddf050b30afed901ef1003e6f4b583bc0de08327583ac2683170b18057c257c534188e231e71fe6fcfac00c1033c0b82405dff0cfa5785c171880435c5f015d4d20d93b12cea6538ffcd757830d2aa0abc3e07ffc33eee0b8c4021ae2f80aea690a055e36259d4ca71ff9b0c34aaeabc0e787a0f4134068d001cafe37ea04c0e0d) (jP 28 (bKB 0xc96077adc5df2539fc02fee1b882013d4f3a8f2ca782c8e32701c5685e397f27bba9be03ff6039c4b6bda7589cac7c03fb83a9af8b8aa18f9185a18af397efd805320300ef603bc3667bea65c4389789f1ede0e5653e3c348c27cf918539cbfcea4428ce8371703be1bb1df532d4c5d3a7478f01fce0f6ab3504566928dce4749be33c1570997e5e97ccfdf072b2972a026780c25c578d2b1caf523bd89a3ea7039e1b2dd1357256f5c0b88108202d2590b02e40cb2857395f7ca400b19025dabf03757d6ed40399e03fcc156008050c0a9ff0494168150c1081d81153e8d1a3a74e8438de834e04a7fc9f1bf7021823880449041471be90f4720ee3f0274ba2693a27c07f9c2754d6711c4b33c131fcaf097d579478bc727b1dde222082b83fc06f5c073890873fcff26657c05ff0f03475f22305ec8438c3a3087be399ffdb2e316701dd9c0e71051ffa3fdde017cf03c0341d4f2441734007143ad830b4f2c8727bfde4c18e612f01bf301ce23a1de583710df7ee06e0824d1e1d41a46a3c0581f8061812701e04c06c05a39df48d70fb50f094fc124af81a3c98ead68f0b4781a3c2076002a082a19a3c23ee114f2a2d8c50c0bea124b0125891883cde72bf8ea768f9c97f00601654633fdabda2176b6267a74e8ab3e99f9b3f56c81cf6c76c0cc69423c60c0cb9d0fe2151d4801682d80e8483a784580e788e7744d26a6211a7220ee1d00bf25849601c984e092afca25d8898892831e1f28cdaa449be6ce57b59d0e40cc67e380de6980e716cde50dd1adf0277c9db54e6041fc107f0631c907019e55ac6f784212249f10139ec8e743fc60135613989139261ff5357039e3119c1bc9e89780ff3c2782630609d678a726069c1384f23a184e4b7b39caf21d4c5b0043ba01ee2397ec0dc437dfb81b82093478750691a8f01607e0186049c13013004d9cff98e858287da8785b7e09457b552e186590becc2b5f82fcd60218ae350b0a7b0fafb672bdf7030234320338c0c1578804f1124203448c40492104848934b2743e588c03402c4ead70a7c0c88e2d4c567a487329f65fc0bf83a25c0498fb8d6190a3dc0e38947994e72be43aba07438124be8cf039e260fdc1d33fc0f62c5afee0fb8140c022221a5ee059156ecbde994f3a1ec203ec3a80ef8540faf9e073c4f1b8253) (bKB 0x19135668f290646d1b18c43d1afa3074618385001ba30da21e8c722863624c5ebab827b772ffae5ac832dd1bb3a41a204ff1766f885925e3e6ec1b2d4b571a8623902a1b995812549394ddcafe1dbe5eba684013fc0391454473f93fa9c197e03fa7f09fe0784fa5194f8cea4f84f993826f0a1e6272a3ce5742f6703c568c03bcf004750e04f8b12fc558c913c07fc3555328c602b8e00a38e5faea12a603be039c2e938b22f147b60b2a9658a85064050e723079345e395fedb0bae941009f8711f7dfae17f2e25e02fb83a9af8b8da18f99fd702f397f1ef009772801ce1bc5fca85fb700bee0ea6ce0e2e96bebe1e397ebda03011ee48039c3287da7960dc437dfb81b82093478750691a8f01607e0186049c0781301b0168e77d235c3ed6dc253f0492bded10bb829abca2a301bd4d5ca9ab8535722f8109a2204ca6ae63f44c454f985c74822c7920ad0415b385dce575c73b18a2a6aea31403bc15b95f9f039c07b0e5c793fd6c4cf4e9d1567d33f367ead9039ed8ed8198d28478c181973a1fc42a3a9002d05b01d09075b08b01cf11cee89a4e0b83721bfb987706e1053b87513250c05840064029c4a701870f9caf355f30cc05de20c1ea28ed631b547702ae09c638bfd3d1c0031c029c1d7ff6b18dae76c15f6d9c7ed7a1b01302bd814e0ebdc5a9d3a7437237f9f06e0dc20a770962084884502bd8605a3b39c8ff02a35482f892131ee501ef115de3be9df9ff54ce1bc1bc20d3bc5841cc78022c1a39851db1ccf91474754a199c928b77b9603de2639d1345c4a83885a025be3d)))
  (_zz8 (_zz7 e5 M b1 n P h g0) (_zz8 k2 e8 a3 E a6 q b6 e0) (_zz7 y f D G d0 e6 a8) (_zz8 a4 a7 p L B c0 e4 h5) (_zz7 C b0 S c8 p6 W j) (_zz8 U x u w2 d3 c5 j6 e3) (_zz8 f8 c2 b8 s1 h4 v5 old62 ubc) (_zz8 ud9 ub3 ubn ubd utp plusboost63 plusred bad62))
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
private theorem uDrW {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0<= i)
 (M:0<= -i+e)
 (b1:0<= 1-e)
 (n:0<= H)
 (P:0<= a)
 (h:0<= a-z)
 (g0:0<= z)
 (k2:0<= 1-z)
 (e8:0<= m)
 (a3:bZAT o g m)
 (E:0<= k+2*i-m)
 (a6:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (b6:0<= g)
 (e0:0<= s)
 (y:0<= yy)
 (f:0<= -l+2*s-o)
 (D:0<= k+3*i+T)
 (G:bZm l i m)
 (d0:bZAI o g m a i R)
 (e6:bZ7 a d o R g i e m)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (p:bZh l a o R g yr)
 (L:bZAs a o R T g uu)
 (B:0<= a-o-yy+R-g+zz)
 (c0:bZF3 a o yy R g zz)
 (e4:bZ9 xr yr)
 (h5:bZAR xr yr)
 (C:bZAC xr yr)
 (b0:bZ2 yr uu zz)
 (S:bZMu R T v)
 (c8:bZBE k s a d o z i b)
 (p6:0<= 9*k-l-2*s+3*a+3*d-2*o-z+33*i-5*b+yy+8*v)
 (W:bZOt k s a d z i)
 (j:bZF2 k l s a d o z i v)
 (U:0<= 2-rD)
 (x:0<= 2-rE)
 (u:bZJc w yr rD zz rE)
 (c7:0<= 2-rF)
 (a5:bZM1 w xr rF yr zz rE)
 (w2:0<= rG)
 (d3:0<= 2-rG)
 (c5:bZAB d)
 (j6:bZCd yy g)
 (e3:bZAY yr zz)
 (f8:bZEF xr rD)
 (c2:bZAY a z)
 (b8:bZCh k z)
 (s1:bZLP yy g xr yr rG)
 (h4:bZFB k z zz)
 (v5:bZNA R xr rD)
 (old62:0<= 2*k-l+a-z+6*i-R+2*H+v+2*w)
 (ubc:bZC a e i m k z)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (utp:0<= rD)
 (plusboost63:bZo b m k i)
 (plusred:0<= -g\/0<= -yy):
 0<=2*k-1*l+1*a+2*d-1*o-1*z+8*i-2*b-1*R+3*H+1*v+2*w:=by
 by_contra! bad62
 rcases u with u|u
 .exact uDrZ e5 M b1 n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G d0 e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u c7 a5 w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 ubc ud9 ub3 ubn ubd utp plusboost63 plusred bad62
 .exact uDra e5 M b1 n P h g0 k2 e8 a3 E a6 q b6 e0 y f D G d0 e6 a8 a4 a7 p L B c0 e4 h5 C b0 S c8 p6 W j U x u w2 d3 c5 j6 e3 f8 c2 b8 s1 h4 v5 old62 ubc ud9 ub3 ubn ubd utp plusboost63 plusred bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0<=2*k-1*l+1*a+2*d-1*o-1*(a%2)+8*i-2*b-1*R+3*H+1*v+2*w:=by
 have old62:=row_f r pr
 simp only[grade] at old62
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine uDrW (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r31;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - ty;omega
 .clear * - tz;omega
 .clear * - tw;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pa;omega
 .clear * - pc;omega
 .clear * - pe;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf nh;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf ni;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - nd nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ;omega
 .clear * - ex na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - old62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - ;omega
 .clear * - r33 r0 r3 r5 r11;omega
 .clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEa69
section ProofsCompanionEb69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem uDrc {k l s a d o z i b R H T v e m π₀ xr rA:ℤ}
 (a7:0<= -i+e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (d3:0<= m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (y:bZDN a d o i)
 (d9:0<= s)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (d4:bZBl R e π₀)
 (G:bZAK a i R m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (t:0<= -R-T+2*v+rA)
 (score62:bZNc k s a d o i v)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ufx:bZBr π₀ i a m e)
 (ucO:bZS R)
 (plusboost63:bZo b m k i)
 (ucE:0<= (0)-(R-1*T+rA))
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebS k l s a d o z i b R H T v e m π₀ xr rA)
   jFT
  (jP 27 (jP 23 (wUR 0x20dae9c1d3d135440604df1e5ecbbc0bf) (jP 21 (jD 787087 0x18c244036488807d40900150e0e0b5b3d3c6b6057) (jP 26 (wUd 0xc1baf4f031f363b110d06a1aaae79be9180bf) (jD 799630 0x40dae9cb9139440626a1f9e7e9d6f3c40af)))) (jP 27 (jP 24 (wA 0xc28830) (jP 26 (jD 803472 0x61bd6009f87364cb231644685a2dab9e6f406b) (jP 22 (jP 21 (wV5 0x46a7a45e99520184894e0cf272861c0af) (jD 656272 0x21a8f0e8e929a4a400cfe5a793b04db4700af)) (jP 22 (jP 24 (wV5 0x46a7a45e0812a403096e0cf2724e440b7) (jP 21 (wV5 0x46a7a45e0812a403096e0cf272821c0af) (jP 24 (wLU 0x4349d1c9ca4b4544018df96e793b509cef3a0e40af) (wV5 0x46a78e08bc102548068e0cf27252440b7)))) (jP 24 (wLU 0x50a697d815e84b451920521bbf0d1e4f4062bce80b7) (jP 21 (wV5 0x46a7a45e99520184814e0cf272861c0af) (jP 24 (wbO 0x21a8f0e8e929a4a400cfe5a793b04cecb4700af) (wLU 0x50a697c5e2057a12d1464814cf0d1e4f4062dce80b7)))))))) (jD 938895 0x83aa238f0d4006a2c81c0608a22062473cbe1c0df)))
  (_zz4 (_zz7 a7 J E d8 d3 w e0) (_zz8 y d9 d0 r d4 G L B) (_zz7 h d1 t score62 ub3 ubn ubd) (_zz8 ufx ucO plusboost63 ucE uc5 uce plusyz bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDrd {k l s a d o z i b yy R H T v g e m xr yr uu zz rA:ℤ}
 (a7:0<= -i+e)
 (J:0<= H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (y:bZDN a d o i)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (f:bZG s yy R T g)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (Q:0<= 2-rA)
 (c4:bZAB d)
 (score62:bZNc k s a d o i v)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ub0:bZEr yr)
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:0<= (-4)-(xr))
 (uce:bZAd a z)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYC k l s a d o z i b yy R H T v g e m xr yr uu zz rA)
   jFU
  (jP 32 (jP 22 (jD 656271 0x4284ad61b57445610884a4a4e2e7abb40b7) (jP 25 (jP 24 (jD 1074064 0x602ba5d363bb4b55386f04a9b40004bd9f85f9e6e282fc0c7) (jP 28 (jP 13 (wP3 0x1a70b9c51c01c9010801e7f72aed) (jP 13 (wOw 0x525a161782e08a043c7e99aeba2fd) (wDO 0xb829e6f857e798ab1e203c6f335d8c80904f8f07de36392dcaf45ed))) (jP 24 (jP 19 (jD 1415 0x102018f8fc93) (wMU 0x306e51bf055f23282b3f0725cace7838999583a1809f)) (wSg 0x69cf01754a4696ab9e0e3609280b7)))) (jD 787342 0x1044456984aa7422d839b1080f9e7e3a240b7))) (jP 32 (jD 934799 0x121166c3c93c2acf04faa2de0ed2022d7f3c1cb4107) (wUS 0x1267c32f523c2900c0c58217cf0784107)))
  (_zz4 (_zz8 a7 J d8 n d3 V w e0) (_zz8 y d9 p d0 r f L ⟨B,c2⟩) (_zz8 d2 e2 b4 h Q c4 score62 ⟨ucr,uhG⟩) (_zz8 ub3 ubd ub0 udT ucE uc5 uce ⟨plusyz,bad62⟩))
  (by decide +kernel)
private def bKC:=tree85 jP (fun i=>[jGqK,jGqJ].getD i jGqK) (fun i=>[(wDo),((fun t=>jD (t%268435456) (t >>> 28))),(wE2),(wIT),(wKF),(wLu),(wCU),(wDB),(wBu),(wEc),(wIS),(wKq),(wZv),(wGU),(wRF),(wE1),(wHn),(wbJ),(wB0),(wNq),(wNp),(wFy)].getD i (wDo)) (wDo) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDrm {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (f:bZG s yy R T g)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:0<= -4-3*yy-R+T+3*g+rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:0<= -(R)+(0))
 (ub0:bZEr yr)
 (ucE:bZLw R T rA)
 (uc5:0<= (xr)-(0))
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFV
  (bKC 0x2a3c79d300eb3b2240a34518c484b060c203a841c49a0525c797f274baa0c07f8735ee2d44593294284d90d97034343174249080b873c1febeaaaa03fc25a74f4100808832099d4fc8d04a810282489608a7c83a905a04231580e372022ca79d128d0462721c44e5618e2ace97c8d0eacdc1a54016f0d25e3404f70f0e197852440b264d1973b1d40cf501fc288f106a5c0e431b9c892080584c26230b9dbfdc14aaf0a61d5811f0f850b580d7f20340ffe4407c00605850503c83a9058c5681680e374365c1e4c5d0924202c4c4c8c5cf2f9b2aa80ff09dde06d70e2cfa9388cf43a19d0523b93e3a71edeeebb01fc2d6f40dae1c61bea4e233d0e8674148764f8e9c7b7bbaec07f0b9bdd1ad939fbfa3aa80302c28281eda142b16102907047683012ec9089702f45f230267ceafc4f4acaf2594057c356720229b953825970a7621370e4bf3abf0a62b255015f0ad7e04080620922c810a73abf9232a826afb3805e64715a2b1b8b4eefe0483512e02be11a7ca9420505d0678fc6b5678acae170283a40be777f83701cd0a037e1923881417419e3f1ad59e2b2b85c0a0e9a0be5c1dafe0dc0e74280df86a7f4907520b408462b01c6f62c082a41f61c04bd928897817b17e038140a3384cfc53a9d3f91349d6e580af87a5f208b3f2a7d7853d944de0764814547f1553a7e5b4ab7602be1893b2e100853854e9fe52aea82a3f1109240406414aceffc1b94d417179d884f300ced622239146d4c0f9dbe6f1b7181be01c671c1687b4c9010705ab9daf9bf580af8300e3b)
  (_zz8 (_zz6 a7 d7 J E d8 n) (_zz6 w e0 j y d9 p) (_zz6 d0 r C f L B) (_zz6 c2 d2 e2 a2 b4 h) (_zz6 d1 Q t c4 c5 c7) (_zz6 a3 old62 umO ucr uhG ub3) (_zz6 ubd ufx ubg ucO uhH ub0) (_zz6 ucE uc5 uce plusred plusyz bad62))
  (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[jGMJ,jGqL,jGMK,jGqM,jGqN,jGqO,jGqP,jGqQ,jGqR].getD i jGMJ) (fun i=>[(wE1),(wZE),(wbi),(wBg),(wHJ),(wNO),(wT5),(wZ),(wCs),(wWH),(wD9),(wAy),((fun t=>jD (t%268435456) (t >>> 28))),(wS4),(wFS),(wCl),(wE2),(wF7),(wJq),(wGL),(wIw),(wTC),(wQ6),(wAm),(wEc),(wC1),(wMO),(wMR),(wEr),(wA),(wGX),(wXl),(wTq),(wBI),(wDp),(wBE),(wOr),(wFM),(wRL),(wEO),(wEP)].getD i (wE1)) (wE1) 6 4 6
set_option maxHeartbeats 14000000 in
private theorem uDrn {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (b1:bZBE k s a d o z i b)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (a3:0<= 3*yy+R-T-3*g-rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:0<= -(R)+(0))
 (ucf:bZZ d)
 (udM:bZBB yr)
 (ub0:bZEr yr)
 (ucE:bZLw R T rA)
 (uc5:0<= (xr)-(0))
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFW
  (jP 26 (wE1 0xc0085811fcfda) (jP 52 (bKD 0x60a9511506914306b3d70564eb1572c13500d115705b14a0cf73bf969a180b1806030907e6728291120aceb8164d625ca21900a225c0c08a08673be5a50c0510d0ee9a448908a54a95711367181373cbc7f03867cc9012706c29f97e0c95ccff1e9905f4ee08d186c6fb8a8d05373be7eeabe0865be09e9ea2fa39a23dc35f5ccffc75a5f129432a6f9b10455823f809328a09c6726e226ca952b30a0dc9cc06e75e3f010b3cc201382c26e5f078733fbd2417a6a08a21817fe0776ffac106a8cb805a7409df09c2dc1fe15ece67cfeae4cf43cd45cc9004fc402bb4e8359ccfee2e2322010882c4f2730a09031d191f551719420d12e6c3c08737e7325454e498809f85e4761e244e786075bf05e404c7f72f63aec0cd2662004044d58239be502057200d784a371dc1cb8bc877c09fa9c13fc81f81c6c0097032e2c5cacf83874be3f81cf1e0a2bc1d31145ee180d7395d70446f7e1ea88de00dc2ffc686dc06f81759aab06f99e4f87a00e6feeaf33c6e2d8fceab1526fca1b765d6027e3209f07476012684c384c0105c5639df8c7158374c250f8d44c696d5e06404fd2b3044e3662d0f9cfe98a6c07f006b8601780f689c06dc86802f8410dc30f409a15645489166ce77a6db815f0c0d70e81e33) (bKD 0x8b05c9c9a64c20295ae0358bb57022382815c28e97db3d3201d10a28e6b967836639248423d70e3a1f230477190a023e13cfc8145adab6ac08150021082b0a0e97da7348011c4289bb2d80b1b5810b80119d4fdd10888372f5654a950c891227581052d60574824c26e97021ae2b39dfd370dc6e87c701af0ba4f5934c98d061db781ca219582c72343021975311105bc44733d1f546d0d8024023e1dc7c84aa3a1f81c18480bae180444198bc0c1bd970190368d82a9f1a41d86a5ccfe6ad596c990e13b34027023f806228a0806780f17e18104403130421f3260b4410edd9e1e0693a80616cc0a7fbfee07ecb19090770538cde90090366bce77978f08cba277f7fb80d78ab0716860531f9bec0c1259ed6036149ebb2970c954f0c254f0cd310b4da80737cbc7c33399faaf4b5811ca4f5d9cb5070c3e2e3e19a6a9e1c0b24047f022d5151f4ce53810e9b44bac0a00005819f030302956e893c0cfc0c09167e36c8e678628c0c96caf034302023e03149262b19d30a413a739e3be9d13c728596be097a7422dc8e4ea3a70d1e5ccfed5d671ed6cf1fc02e29af9ad01101823f8acff6875b0f80c72ffdd97872358523008260a088ce984026d38340d314e1a389b32c5304042397f49c36c4c2c18b8047c356fc0d7d1c1cef813015132603c098c1cbfbcd7b4e5f64c7008f8624719dbe0127025ef091094033bc64498f37d4a44400016241533c247c3e0805fe02c5b1ec000c5cc45cddd5657634ab0e8f45ced6285c834e57dcefa46bdd883cf806047e03008242d19f0244952a0a0a4448273ae058e186312e510c805112e0604504339df2d28602886ee7b93990e1bbc66f8558fa16e404e1194eaf89074bcf32093d5d9702c08f86adf81b744f819ce64664289359cea7b346d019f091af2a54abceb2c96c9280c24f4e97d9a86ae9a80c41b67ede019993c248349637169d2f4d85b780cf846c726f3aca6cd9a1883a7437041179303a846028e3c70319ca4277e49b255a243712f1ccf37709b782900ffc730104d8047c555ff2a06d3a580a09dd3f2b81824e903c20a420e0538700e181808d0421c143cd98a924733f6178214d48e96704201fe70e61130d3d808f8d8b7952a5033970539dac6be0b63a7813c61ec2c03b811cc8e15f0961ccff796fc65827ba9dc440578be02cc990edefe831f8404208291c0234ce86ec12c246fe16719ccf95faa78d97de2b27a2398dc1b3808f8aca72413d81b028b6e17a75533db808e93307b700fc5c36d6b381b241725369e76cace399f736c5cb6700fe2e65ef9ef808f1753e402943b1396a17604d00fc466aacc8798a660ad0be73fa99294c07f201ae1e25ce0424d40928f8fe9ec8134798eb0849a81251d7fdcd3d902e8710148b89c35c099c80434c6804c0c580aa0444b918e7fe870d511110dcfe59)))
  (_zz8 (_zz6 N a7 d7 J E d8) (_zz7 n V w e0 y a9 d0) (_zz7 r C d5 G W f rowX63) (_zz7 L B c2 d2 e2 a2 b4) (_zz7 h b1 d1 Q t a3 old62) (_zz7 score61 score62 ubc umO ucr uhG ub3) (_zz7 ubd ufx ubg ucO uhH ucf udM) (_zz7 ub0 ucE uc5 uce plusred plusyz bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDro {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (b1:bZBE k s a d o z i b)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:0<= -(R)+(0))
 (ucf:bZZ d)
 (udM:bZBB yr)
 (ub0:bZEr yr)
 (ucE:bZLw R T rA)
 (uc5:0<= (xr)-(0))
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain a3|a3:=a3
 .exact uDrm a7 d7 J E d8 n w e0 j y d9 p d0 r C f L B c2 d2 e2 a2 b4 h d1 Q t c4 c5 c7 a3 old62 umO ucr uhG ub3 ubd ufx ubg ucO uhH ub0 ucE uc5 uce plusred plusyz bad62
 .exact uDrn N a7 d7 J E d8 n V w e0 y a9 d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t a3 old62 score61 score62 ubc umO ucr uhG ub3 ubd ufx ubg ucO uhH ucf udM ub0 ucE uc5 uce plusred plusyz bad62
set_option maxHeartbeats 14000000 in
private theorem uDrp {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (b1:bZBE k s a d o z i b)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (ub0:bZEr yr)
 (ucE:bZLw R T rA)
 (uc5:0<= (xr)-(0))
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain uhH|uhH:=uhH
 .exact uDro N a7 d7 J E d8 n V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 ubc umO ucr uhG ub3 ubd ufx ubg ucO uhH ucf udM ub0 ucE uc5 uce plusred plusyz bad62
 .linarith only[B,N,bad62,d0,d8,e0,h,ubd,uhH,uc5,plusyz,r,y]
set_option maxHeartbeats 14000000 in
private theorem uDrq {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (b1:bZBE k s a d o z i b)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (ub0:bZEr yr)
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain uc5|uc5:=uc5
 .exact uDrd a7 J d8 n d3 V w e0 y d9 p d0 r f L B c2 d2 e2 b4 h Q c4 score62 ucr uhG ub3 ubd ub0 udT ucE uc5 uce plusyz bad62
 .exact uDrp N a7 d7 J E d8 n V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 ubc umO ucr uhG ub3 ubd ufx ubg ucO uhH ucf udM ub0 ucE uc5 uce plusred plusyz bad62
private def bKE:=tree85 jP (fun i=>[jGML,jGqS,jGqT,jGqU].getD i jGML) (fun i=>[(wGO),(wC),(wTj),(wND),((fun t=>jD (t%268435456) (t >>> 28))),(wDo),(wIX),(wFr),(wER),(wDB),(wO1),(wMR),(wCb),(wD9),(wQJ),(wMU),(wLU),(wLk),(wNu),(wE),(wIS),(wKt),(wOr),(wV6),(wE8),(wSk),(wE1)].getD i (wGO)) (wGO) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDrr {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (w:0<= k+2*i-m)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (f:bZG s yy R T g)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:0<= uu-zz)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (score61:bZFa k s a d o z i b yy H v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (ucO:bZS R)
 (uhH:bZn R)
 (plusboost63:bZo b m k i)
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFX
  (bKE 0xe2f0506047dfe700dd7b4f9f40a14284a948288155824050b5019850e3139d9f69191e0b03fe14e7ac99b1ba780aeb3f840b60021231d0a88954442a220a88608601c14ca8411bf24c0eb44c8e0a75fbe7c8705870585bcc04754440b701c03961bc9c9045d2781cca7b28b42764842d17f1d1d7f6f2d2781162c05bc33c7d95291e0677874b8d50a7a80108377a465b33af17eaddc129e7578c516ce8b6725663ca03fc0624e484d2723c33b4e950d5053d40048355d23b645af13f55146129ead91d2e18a5b3d5b292b30f280ff018a3931449f6721b692f520a408c2e767dc1584180ff83f7eb1020836d7270d8ec3606548303627639d9f381d9f2d56810f0b6de0db5c9c1a2d06819520c0d89d8e767ce0767cb55a043c2db7836d727068b41a06548301a27639d9f38559f2d56810f0b6dec584b15653d946de0764832d27f3abf7269efe0458b016f0b2bd208bb5594f651b781d9219fceaf969a7bf81162c05bc2cafb00629ceafe24984d604a9c6b4ca14284a94a296fe5c2c01fbe57a0b34a2828513ceb70d368daa01fe01807221a93bc78f30020f21431700c9fc0e635483e062f920ac828d17838ed7ac08ad0981ef0ae5c869dfbc0e011ef97593d152046a1fad1d4e9eeab06f03dc2f7f7037b4bde38f80474b9fa93de86e4357f9509d5e9f8e71a5d835c0f70e23e654a869dfbc0e011ef97593d15204c07e75fa74dd6ab00ff0b21c869dfbc0e011ef97593d152046a1fad1d4e9d6f5aac03fc2f7f9101b9e37ca4d68811a83f3afe9cb877af0601ff09ddc56204140a52ec05d16c25c91005c8141581138c702f2471d7f5ea7e3b6544d513021e1fb7d05236cbd81741262b908905c8280ad089c48f0bc8479d7fbdd69513544c08787ece81a64aba03c3623a3404ac01a8b609a3e75fd34ce515d575021e1a2fb6a14284a9420446fb260cbbe29b004609d2b9d9f644f031583250102de182bf0379ccdf026bcc3f32c4c0dd33e2c1d7f6714706153cde4b80b786a9eb2a50c3bec6093df132a0f0248f1d7f913315e18541880df8588e6f3f66875ff1c004be091fac0d9c3b2f03cc86c854ce767f85164cd9280b784c6e2f2e4061c16ae76fe6bd202de0c17d8b0415a0f04eb01c04bd928c97817b17e03839c267e757e4484b5a0503fe028e91e2013c822cfcc9e0aafe14f651b781d9219fceaf9685ad140ff85c3e23c0cef54f03dc800220db4189af0bf44b660b667afe753c620b08106e906c3ca03fe228bbd747aff08e0160f80107d8900487bd74777f40e0160e59)
  (_zz8 (_zz6 a7 d7 J E d8 n) (_zz6 d3 w j y d9 p) (_zz6 d0 r C d5 f L) (_zz6 B c2 d2 e2 a2 b4) (_zz6 h d1 Q c4 c5 score61) (_zz6 ubc ucr uhG ud9 ub3 ubn) (_zz6 ubd ufx ucO uhH plusboost63 udT) (_zz6 ucE uc5 uce plusred plusyz bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDrs {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0<= -i+e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (b4:0<= -yr+uu)
 (h:bZMu R T v)
 (Q:0<= 2-rA)
 (c4:bZAB d)
 (score62:bZNc k s a d o i v)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (uhH:bZn R)
 (plusboost63:bZo b m k i)
 (ub0:0<= (-4)-(yr))
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebW k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA)
   jFY
  (jP 29 (jP 18 (wKn 0x1036d386ef18edc8d82793be7830507e793f00aedc097) (jP 18 (wMM 0x6a6c60ecd5b183a1d0e85608c7e113c6b8f7ffc097) (jP 26 (wMU 0xc720dde81b196823217c13d6868f8f277eb9807edc097) (jP 17 (jP 39 (jP 34 (wUd 0x306ea9bc1eca0f4646a2cc4756b9d9fa8b4117) (jP 40 (wOr 0x18d21b3e00d864d02341482d068bcecfbabe417d812f) (jP 40 (jD 799630 0x40db4f388edcc9ea60723f3b3daddf380ef) (wJt 0x2f43c0878bf82fd1ce8971785e1c80ecc9b5c4db2200849f9d8f4f80aed80ef)))) jGqV) jGqW)))) (jP 33 (wUd 0x10d34f381d9ce53454c058f01f9e0fa77c0ef) (jP 33 (jP 17 (jP 39 (jP 35 (wA 0xc3e846) (jP 35 (jP 28 (wC 0xc00838c40) (jP 28 (wOG 0x4f08be94154fd163701a703bd53f32fc59f070ec7dc69f8b866f813f53011f) (jD 934798 0x908b015d56a7c546f076d14b4bf9d9f669f7c1140e7))) (jP 35 (wLU 0x10d34f381d9ce53454c058da87e74773ef3a77c0ef) (wWf 0x908b013d3c1cd4f8a7a276d05159697f1a3b1ecdbce9f80ef)))) jGqV) jGqW) (jD 787344 0x514b0eae16abb061a5161150368a279dfe6b7c0ef))))
  (_zz8 (_zz5 a7 J E d8 d3) (_zz5 V w e0 j y) (_zz5 a9 d9 p d0 r) (_zz6 C d5 W f L B) (_zz5 c2 d2 b4 h Q) (_zz6 c4 score62 ucr uhG ub3 ubn) (_zz5 ubd ufx uhH plusboost63 ub0) (_zz6 udT ucE uc5 uce plusyz bad62))
  (by decide +kernel)
private def bKF:=tree85 jP (fun i=>[jGqX,jGqY].getD i jGqX) (fun i=>[(wC),(wA),(wIh),(wNT),(wMU),(wOG),(wE5),(wER),(wGO),(wB0),(wA7),(wG2),(wBu),(wLU),(wKq),(wOV),(wEN),(wKc),((fun t=>jD (t%268435456) (t >>> 28))),(wKt),(wE8),(wQH),(wB5)].getD i (wC)) (wC) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDrt {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0<= -i+e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (f:bZG s yy R T g)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (b4:0<= -yr+uu)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (score61:bZFa k s a d o z i b yy H v)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:0<= (yr)-(0))
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:0<= (-4)-(xr))
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebW k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA)
   jFZ
  (bKF 0x3a9961d4678d10222165304a134089b03a4817cf178e0c11206bc03012382f979911b0e0689179719dc20d644c61c0e158ab416651c75cea79de9f83b8c80df8756f126285281bae0b42e6091a28984a509e76bdb334df0500ef85b5e7500a02a29a6ee4c600cba2c74d0487a8d7e0bf73b5d02fbe757c63961eb343d4f6bf0b0021aa035e03569242c4bcc241165694f03984f450e84ecd0a5a2fe1a3b3ede7a3f02281df0ce9cea0280894d27393180195a2c6a68287a0abf04fdcf7b00bef0c3d0e9f863961eb9c3d0db5f82c00835406bc073124c5e97ea014054534ddc98c0197458e9a090f51afc17ee76ba05f7ceaf8c74a1ea7b5f858010d501af01ab49114e5d208b2b52ac27a289bc0ecd0a5a2fe76bd3dfc08a077c2c9f695ab0cd66079c002574a09443b1d266757feba558445c0d780702470672e642c01cb306c11e1f8fd611035e0dc78d2d3804644719a0d3b9d5f19812480d78430fd83bc57aa3632002de91787661fd090d82e78c682346b3e753cc5b7a39bf035e203f8c0dcb4148f03d6a0f9184d42c627ae777d6ae80ef854eef081153923270ac0474e10108c9c8e54eec639e2fa1203bc2e6f6d1a44ad2d38146000091008b8160b3b9dbf0c8101df094deb564351c2c7002a01806019220e95949a2473abf46a305c0d023f0c99c6a600af0d38000147022e4c75bdefb54077c245f40828a03020449dbfa541cf8028ae4c3659018cd9e0d618bc2613261ad90420928c39dcff64f03bc3217101495824246b02f670d8080425129082d9639d4f54237101bf0cd3e0ae3ddf826c0b477901149c4864e0ae1382010462721c54e7618e753e5ba03de179fc895a5a7028c000122011702c16773a9e983203de129bd6ac92674a4e078b9803186c1b06c231a0eae292c4a39d5f98d76039d6a03de1d97a0454e1a28c9c2bda29c202119391ca9ec73a9e42c0af85a4e810518450402813bffef00447c8c3659018cd9e0d618bc2613261ad90420928c39d4e9e01ffc09386a2f8810980307e0041d6210120e41)
  (_zz8 (_zz5 a7 J E d8 n) (_zz6 d3 w e0 j y a9) (_zz6 d9 p d0 r C f) (_zz6 L B c2 d2 b4 h) (_zz6 d1 Q t c4 c5 score61) (_zz6 ucr uhG ub3 ubn ubd ufx) (_zz6 uhH ucf udM plusboost63 ub0 udT) (_zz6 ucE uc5 uce plusred plusyz bad62))
  (by decide +kernel)
private def bKG:=tree85 jP (fun i=>[jGqZ,jGHv,jGUZ].getD i jGqZ) (fun i=>[(wC),(wCU),(wBj),(wCb),(wRF),(wAC),(wOt),(wB7),(wLS),(wSk),(wMN),(wVz),(wMU),(wFU),(wA),(wDo),(wIX),(wQJ),(wIS),(wKt),(wA5),(wFc),(wE),(wO1),(wLU),((fun t=>jD (t%268435456) (t >>> 28))),(wLe),(wbD),(wKq),(wCM),(wMc),(wN4)].getD i (wC)) (wC) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDre {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (w:0<= k+2*i-m)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (f:bZG s yy R T g)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (a2:bZAC xr yr)
 (b4:0<= -yr+uu)
 (h:bZMu R T v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:0<= -8-4*yy+4*g-xr)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (ucO:bZS R)
 (uhH:bZn R)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:0<= (yr)-(0))
 (ucE:bZLw R T rA)
 (uc5:0<= (xr)-(0))
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebW k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA)
   jFa
  (bKG 0x366cc2a388d30a10e1a20ecec62845212640e239082a4ac94d5f3afcee8854cb01da42063875ff2a54a1308bc4d93e3a47cb715c1314c8f1707b5bc63e5c1d5f3a39db8a9f5b80c70f7de88b0ed7f0e109f00fef5d011712a289c36521370e2c05f9dcf4f2c49c1202fe15738c85e2126444902a0950f3afed1ca26040bf849beb0345341c1749c89168251007f1dff671d131c0c037e15eb901b51fcff1bc00302c28299e619482462840a80707c8850a54a9428524183eeb82d0f82e8091a289044509e773db33554037e185fc34938bfb81c027df0e925a2a40580fceef6ef55806f8598e28524183f0b43e0ba02468a2410b60509e773d733554037e185fab468d254a958010690958ac065b940ecb4ea10f039476be4c600d78375e920921200677711a695210eb7dda0229d208bc5594f5513781d9211fcec7969a7c781162c04bc2c9faf0421cec7e2c984d204a5e2080d9277e37c84d28809a83f3bbfc5bd78300df84f1eba06ce219880e5426429e73b9fc48b266c9404bc26878981820e0b373bff35e9012f061fd5241242400cef20d1f9b013e7c13d543a1764825a3fc299dffd2c50def6025e193790d24e2fee07009f7c3a4968a901350fd68ef7d560de06b85eceba54a94c6dd81860dc8a7600edfc32b011102fe102f989317ee0c027de1a42c29683e777d2f2c0c4405f852aec366f83c3c1ee20982dde083b7ef312cc164702fe14a7a988985f8d86013d78690b0a23a27a3e549dff99bae605f85c8e268d4698509502664fd15c0ed0878571e501f1260a9e1978f001804d0a71def65c1b853210fa65f4453f952a561bb782a0e0f3299062171391c5e243b5f3059114e47a5e85e6f80b422070cc2c8e8fc198c9584015109790d7e083c08284e119f2a23b5ea3c12b951423fa8cfa2697c371e0c1cc924202c4c8c5cee7b82c191d2e8484ea2282915e06cdd81749260b8c8905c6280ad089c48f0bc4479def44eed5227a1e8fc0a0ba009a54161a1de058e80713a0531589005f3bdea76d529e8682e619482501b18a00707e0041b6200120e59)
  (_zz8 (_zz5 a7 d7 J E d8) (_zz6 w j y d9 p d0) (_zz5 r C f L B) (_zz6 c2 d2 a2 b4 h Q) (_zz5 t c4 c5 c7 ubc) (_zz6 ucr uhG ud9 ub3 ubn ubd) (_zz6 ufx ucO uhH udM plusboost63 ub0) (_zz6 ucE uc5 uce plusred plusyz bad62))
  (by decide +kernel)
private def bKH:=tree85 jP (fun i=>[jGHw,jGB0,jGqa,jGUa,jGqb,jGqc,jGqd,jGqe,jGqf].getD i jGHw) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wBF),(wCn),(wBE),(wFU),(wD8),(wNp),(wDN),(wOs),(wY4),(wBI),(wOF),(wNT),(wF7),(wIU),(wEF),(wBO),(wAO),(wAl),(wF9),(wKq),(wCk),(wAU),(wV7),(wBj),(wDG),(wA9),(wOt),(wAk),(wDf),(wAy),(wS4),(wBP),(wRa),(wCy),(wRF),(wFr),(wBT),(wAm),(wNO),(wB7),(wVz),(wD7),(wAJ),(wLY),(wQ9),(wBm),(wDk),(wEZ),(wHy),(wJ4),(wMR)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 4 6
set_option maxHeartbeats 14000000 in
private theorem uDrf {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (a2:bZAC xr yr)
 (b4:0<= -yr+uu)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c7:0<= 4+4*yy-4*g+xr)
 (a3:bZHb yy R T g rA)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:0<= (yr)-(0))
 (ucE:bZLw R T rA)
 (uc5:0<= (xr)-(0))
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebW k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA)
   jFb
  (jP 32 (bKH 0x612242448f295261829c04f6c1b895f96d8e04c71703f1d639d8e74c9ae6da7d3c0970dc9f7af5e30de3c052717995c8310bc3c48743e6a44f99c7eab55812f0c08e814137e2e059fa2978ac8e3502839340be541d0f53ad08e193c4a03de1c8fd0dd393173289080b873a5ef5e663eaaaa04bc251b8a20504df8b8167e8a5e2b238d40a0f1017cecfd08e193c4a03de198bccbd019e44fc4c7a044210de3c0b278f17bf112b756e04bc2f13b099e2406771338981b45b41340ce005305b1b0392c7abcb566c09786e1f141489bf11d05cfd8afe2b8370ee0dc0ea1264f0061e805f9e2f4fbee56f812f1002e2870840e0b61218c40883c138a173f7f675800605850500e17) (jP 51 (bKH 0x56a54af5ebcb0a620c2780b85e0ba678af01622c40b1c1468bc8b0a739de5cdca9c053e1e43c60d853c33c067e01eacf17806118666e056478b407f39fe71b9af00a7c3a83a283a19836a92761b9226a06a4b82e1b3a1fcc771dc34b86300806120d80f83613836a627617906650564781e141d0f9c6f18c2ab862179fc58d1a326bd79d456a55864c09bb785fcb9012706c49f93e0c95ccff1e3f852f1483fa370468c367faa2065a73cb212c15c525ccfeb97835cf8f809460144c1a1681ed4ab0cb01bb50afcb201382c46e4f078733fbc7e12f1107e8a8228860f75704f4df2d02c0f88b399f5cb82b9f3c044422778b8190280e1dc80caa04c0e078142084463f1cfff33f2ede617b9d81c8e037583e8e2f0188e082b4793c5e0e39be7778916608fc326f8c1b0a786780cfc03d59e2f00c230ccdc0ac8f13783f970733ce9e179c11f87ad7203629c15813f30ea563c042424db06938df8a939beceec715b823f0dd9e306c29e19e033f00f5678bc0308c333702b23c5a03f9cff3a78053e1bb1ed4aa5490dc708b7b415490910173a9e6262876097c235fa6201b1923818be01049000260a21f270489ccfc7397080fa2d30c96ec1c21804b604061300427118e77e36d47a611abd832a304acc886c091107e3abe215e383be097c2653dca549340442a12981a4d014c0204441a1388c8181a6114e67e120825826d4298729f4535ebd79806e2f27c0827c1f00c132181b10fc9e0969ccfc78c9c06117859574c394b9ad603578b4ca3254e9802604b81ee0fb809e38e025fe45a721af84824e67e77c66be05708adc238ab9a629a3c5449489295230184320792dc1a4f82dc6e020dc0b90bf16503b1b8e9ffc0b63e5bd20e50f7af5ec1b63c025bc65390310dc5f23c243a1f98160f8c833c9720bcfe6a0d69adc64890406c5e473a5f70283ce7259048771493a1150d024a3d7f2db204cde348a18091d8fcfc640899d30c0c804880514180c49221300990932008c082c0444784359ccfd36539c24adc3598865f26080878ff14c9303cae53) (bKH 0xa54af5ebcb05388c11e0b42f82ecbf8af82c2b084dc0a3a2f95829e73bee3735e20e041e1fb5d60a61ee097c059eb017aa4f15e0161161766ac14645e2a005fce7f971ab6b5901c083c46a3a2a1a461867aad38c6ba416a03452b85b19433dcefcb3aeb4221f05047f00c05131000e28522484f4b4c62ba08c80a28b8302508673bcb35d5080f82023e1ae7c54d1a346bd79d455a55886448160d3eca62e2a7dc81770a3bd7c6be32399f979d7cebe321fc15f3bb96047f00e45131140e604ddbc2fe5c809383624fc9f064ae87ff0a5e2907f031f0b823461b3fc140978d1e7af511649238c1362af85dca4733f51ec7cb5e86428b84047f00e45131040f22434187a7268696290218a1810cbaa88482de22399e8e6df4a276c009008f8761fb5028d3ad6c58104b80435846743eb0bc253160109221565c52a17a36ab99fe32df0d70d09ec7a6582e8c028d8302b03835a558864482f0a7ea563c49fb803bc11ee8f15f8c0e6797cd7e64718195c17e7eeb011f0f71ec06ed42bf2c804e0b11b93c1e1d0ff84bc441f81be0a08a2183dc1501945373c7a18a6426c449712fc20e481ccf58ee3cbaec2810dc2011f0e87f52d30a9053beaa6c0f84741c637739f009c095e8f568a9e27c399ebe354f134f1fb09f207cfde653011f13f0f717c1844972a2dc3a09401e01e513ca14c358eaf51bea5b739de9ecd7f84a1209ad272b6063c4abf8ab028bdaa5aa1300cbc69e0a18a080183811fc912e477f0960e87d57c13e026f8483c208843882698a37723303f14323b08ebc04bcfa610088487e121f8008e048e9a17e1368a374e22ca59ccfbe439a33c293af1438b81bcbc217e83f6be37c831ae011f1d2deb85390fd2cc2fe50a03b823a2f9178af8a1ccf2f35f46f048eea023e1c59c54c138d339604fcee25c098534381ec8df2bc29f098737e9f2e158e5bb0f013f0fc2e2c14c3dc12f80b3d602f549e2bc02c22c2ecd5828c8bc4a782fe558733cba6b16b720e041e2557ed56603714f0478e70f5238f909db03642737f14d3a7ee1771c2b3823f0daaf7af5e6272c0cb17645244600e8fc12655023f0829e6dc6a0d5cb5a93b9660120960f61f604e73815fd1eb46bc2b0e6fa9e6d782b21c2f3137020f1228e3b83970f969fa9c03fc61f81c6c0097032e4c5c8cf838747eef807f039e3c14577ba622cfc517053861c1fe0ff3bf817d2be3ff0ff850ccc4033023a2bc2b839bf07ea73e6c4528f22bfc43013f1426f6081a0e02e3f3038ec2380e0b8324289a12b03f39ff6e6cf8b4c3273c891cdc0bede71974647c0ec02000c7c171d63c358f007ece09e0202385e8cc27b179bc209e1ccfaa1f904f11687cf82ec465f027e03da92a3681ef5ebc606e4604f1e02478d38a7840d91fa7850733fb9a754258d3e3f027e1bcbcea9f4d0e87e5900a7c12938c40092306682928048e8673bf8ce88d31c09f84d1f141160a61ee097c059eb017aa4f15e0161161766ac14645e2a005fce7f974d6407020f10e2e55)))
  (_zz8 (_zz6 a7 d7 J E d8 V) (_zz7 w e0 j y a9 p d0) (_zz7 r C d5 G W f rowX63) (_zz7 L B c2 d2 a2 b4 h) (_zz6 d1 Q t c4 c7 a3) (_zz7 score61 score62 ubc ucr uhG ub3 ubn) (_zz7 ubd ufx ubg ucO uhH ucf udM) (_zz7 plusboost63 ub0 ucE uc5 plusred plusyz bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDrg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (a2:bZAC xr yr)
 (b4:0<= -yr+uu)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:0<= (yr)-(0))
 (ucE:bZLw R T rA)
 (uc5:0<= (xr)-(0))
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain c7|c7:=c7
 .exact uDre a7 d7 J E d8 w j y d9 p d0 r C f L B c2 d2 a2 b4 h Q t c4 c5 c7 ubc ucr uhG ud9 ub3 ubn ubd ufx ucO uhH udM plusboost63 ub0 ucE uc5 uce plusred plusyz bad62
 .exact uDrf a7 d7 J E d8 V w e0 j y a9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c7 a3 score61 score62 ubc ucr uhG ub3 ubn ubd ufx ubg ucO uhH ucf udM plusboost63 ub0 ucE uc5 plusred plusyz bad62
set_option maxHeartbeats 14000000 in
private theorem uDrh {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (a2:bZAC xr yr)
 (b4:0<= -yr+uu)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:0<= (yr)-(0))
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain uc5|uc5:=uc5
 .exact uDrt a7 J E d8 n d3 w e0 j y a9 d9 p d0 r C f L B c2 d2 b4 h d1 Q t c4 c5 score61 ucr uhG ub3 ubn ubd ufx uhH ucf udM plusboost63 ub0 udT ucE uc5 uce plusred plusyz bad62
 .exact uDrg a7 d7 J E d8 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 ubc ucr uhG ud9 ub3 ubn ubd ufx ubg ucO uhH ucf udM plusboost63 ub0 ucE uc5 uce plusred plusyz bad62
set_option maxHeartbeats 14000000 in
private theorem uDri {k l s a d o z i b yy R H T v g e m π₀ xr yr uu rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (a2:bZAC xr yr)
 (b4:0<= -yr+uu)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:bZEr yr)
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain ub0|ub0:=ub0
 .exact uDrs a7 J E d8 d3 V w e0 j y a9 d9 p d0 r C d5 W f L B c2 d2 b4 h Q c4 score62 ucr uhG ub3 ubn ubd ufx uhH plusboost63 ub0 udT ucE uc5 uce plusyz bad62
 .exact uDrh a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 ubc ucr uhG ud9 ub3 ubn ubd ufx ubg ucO uhH ucf udM plusboost63 ub0 udT ucE uc5 uce plusred plusyz bad62
set_option maxHeartbeats 14000000 in
private theorem uDrj {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:bZEr yr)
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain b4|b4:=b4
 .exact uDrr a7 d7 J E d8 n d3 w j y d9 p d0 r C d5 f L B c2 d2 e2 a2 b4 h d1 Q c4 c5 score61 ubc ucr uhG ud9 ub3 ubn ubd ufx ucO uhH plusboost63 udT ucE uc5 uce plusred plusyz bad62
 .exact uDri a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 ubc ucr uhG ud9 ub3 ubn ubd ufx ubg ucO uhH ucf udM plusboost63 ub0 udT ucE uc5 uce plusred plusyz bad62
set_option maxHeartbeats 14000000 in
private theorem uDrk {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (b1:bZBE k s a d o z i b)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:bZEr yr)
 (udT:bZQX xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain ubd|ubd:=ubd
 .exact uDrq N a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 ubc umO ucr uhG ub3 ubd ufx ubg ucO uhH ucf udM ub0 udT ucE uc5 uce plusred plusyz bad62
 .exact uDrj a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h d1 Q t c4 c5 c7 a3 score61 score62 ubc ucr uhG ud9 ub3 ubn ubd ufx ubg ucO uhH ucf udM plusboost63 ub0 udT ucE uc5 uce plusred plusyz bad62
set_option maxHeartbeats 14000000 in
private theorem uDrl {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (b1:bZBE k s a d o z i b)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:bZEr yr)
 (udT:bZJ5 xr)
 (ucE:bZLw R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z)
 (bad62:5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v<0) : False:=by
 obtain udT|udT:=udT
 .linarith only[J,L,bad62,d0,d3,d8,e0,h,ub3,ubn,udT,plusyz,r,w,y]
 .exact uDrk N a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 ubc umO ucr uhG ud9 ub3 ubn ubd ufx ubg ucO uhH ucf udM plusboost63 ub0 udT ucE uc5 uce plusred plusyz bad62
set_option maxHeartbeats 140000000 in
private theorem uDrb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0<= i)
 (a7:0<= -i+e)
 (d7:0<= 1-e)
 (J:0<= H)
 (E:0<= 1-i-H)
 (d8:0<= a)
 (n:0<= a-z)
 (d3:0<= m)
 (V:bZAT o g m)
 (w:0<= k+2*i-m)
 (e0:0<= -2*d+o)
 (j:0<= 1+2*d-o)
 (y:bZDN a d o i)
 (a9:0<= g)
 (d9:0<= s)
 (p:0<= yy)
 (d0:0<= -l+2*s-o)
 (r:0<= k+3*i+T)
 (d4:bZBl R e π₀)
 (C:bZAh T π₀)
 (d5:bZm l i m)
 (G:bZAK a i R m)
 (W:bZAI o g m a i R)
 (f:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (L:bZq k a R H xr)
 (B:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (d2:bZBJ a o R T g uu)
 (e2:0<= a-o-yy+R-g+zz)
 (a2:bZAC xr yr)
 (b4:bZAZ uu zz yr)
 (h:bZMu R T v)
 (b1:bZBE k s a d o z i b)
 (d1:bZF2 k l s a d o z i v)
 (Q:0<= 2-rA)
 (t:0<= -R-T+2*v+rA)
 (c4:bZAB d)
 (c5:bZF6 yy R T g rA)
 (c7:bZHE yy g xr)
 (a3:bZHb yy R T g rA)
 (old62:0<= 2*k-s+a+d-z+7*i+yy+2*v)
 (score61:bZFa k s a d o z i b yy H v)
 (score62:bZNc k s a d o i v)
 (ubc:bZC a e i m k z)
 (umO:bZDc a e i m)
 (ucr:bZR e g o d)
 (uhG:bZAA R T)
 (ud9:0<= 1+o)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ufx:bZBr π₀ i a m e)
 (ubg:bZEu rA)
 (ucO:bZS R)
 (uhH:bZn R)
 (ucf:bZZ d)
 (udM:bZBB yr)
 (plusboost63:bZo b m k i)
 (ub0:bZEr yr)
 (udT:bZJ5 xr)
 (ucE:bZLa R T rA)
 (uc5:bZEr xr)
 (uce:bZAd a z)
 (plusred:bZAC g yy)
 (plusyz:0<= z):
 0<=5*k-3*l+6*s+3*a-8*d+2*o+7*z+13*i-4*b+4*H+8*v:=by
 by_contra! bad62
 obtain ucE|ucE:=ucE
 .exact uDrc a7 J E d8 d3 w e0 y d9 d0 r d4 G L B h d1 t score62 ub3 ubn ubd ufx ucO plusboost63 ucE uc5 uce plusyz bad62
 .exact uDrl N a7 d7 J E d8 n d3 V w e0 j y a9 d9 p d0 r C d5 G W f rowX63 L B c2 d2 e2 a2 b4 h b1 d1 Q t c4 c5 c7 a3 old62 score61 score62 ubc umO ucr uhG ud9 ub3 ubn ubd ufx ubg ucO uhH ucf udM plusboost63 ub0 udT ucE uc5 uce plusred plusyz bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0<=5*k-3*l+6*s+3*a-8*d+2*o+7*(a%2)+13*i-4*b+4*H+8*v:=by
 have old62:=row_g r pr
 simp only[grade] at old62
 have score61:=uAlU r pr
 have score62:=row62g r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine uDrb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r31;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tz;omega
 .clear * - tu;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pe;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear * - old62;omega
 .simp only[ue7] at score61;linarith only[score61]
 .clear * - score62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r26;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r23 r6;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r33 r0 r3 r5 r11;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 .clear * - ;omega
 .clear * - red;omega
 .clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEb69
