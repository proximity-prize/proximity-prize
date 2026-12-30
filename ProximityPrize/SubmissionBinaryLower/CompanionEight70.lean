import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionEight67
import ProximityPrize.SubmissionBinaryLower.IntSum67
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
private abbrev W7 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev TB {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev MC {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def NT:=XO jP (fun i=>[MHZ,P8g,Pzo,ROt,MNW,MNX,MNY].getD i MHZ) (fun i=>[((fun t=>jD (t%268435456) (t>>>28))),(wA),(wTq),(wGc),(wKO),(wJs),(wYH),(wSn),(wKF),(wD2),(wX2),(wMK),(wJu),(wPh),(wag),(wFU),(wCT),(wEd),(wZu)].getD i ((fun t=>jD (t%268435456) (t>>>28)))) ((fun t=>jD (t%268435456) (t>>>28))) 6 3 5
set_option maxHeartbeats 14000000 in
private theorem K3 {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:0<=2*o+4*g-3*m)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:0<=k-2*a-4*R+4*H)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (ZS:0<= -b)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (Au6:0<=i)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 exact IntSum67.WO
  (ebT k l s a d o z i b yy R H T g e m KZ xr yr)
   jFx
  (jP 32 (NT 0x13962a5d412102cfdc4a26105f0ac40111884ec789dc083c04112342d0744aa3468cb067fef034042478b3c0cb171a0424675fd91491792605bc2e4f4c79ffdbc4e01096998b27996ab39daf322f97a4c48626023e1823bcffede270084b4dcc9e65aace76bcc8be5e9311089808f85e8f09abfb8a44c42a9a318763e42ee13ce023e119fcc84684c0183cb226484c6527ca6225604ea68ca5d023678151c664e451d0841f808339d9f232e7ed5c17e361658931d1678023e299ba4332a7f552b8710a4e1d10c653089e311daf15ce9fe6dc7418808f86e5e9a02058fb88448c06c0b8c0223b1dcfa1ab0804fc04112382e07118442c7f710e26a8016a17c618471de00076feb1b6a0c21840011f0dc9cb3162616e773f25f207849c0b652573d40f8be03814fcebfdb84b7c5e540ffc93d2ade57e1d4011f1287cb73b9f92f903c24e05b2e58f503e2f80e053f3aff6e12df179503ff24f4ab792f8750047c491f217ef8ff95fe32dfcce00a8c33bcac7782be0e1c397a69ff3afee08e67b023fedf704a2063bce51011f14c5ca3008dcd8ea1590111af503fb0a4510cb2814258b0195029304d3487d1dff916807c191602be03969222903ac12230839301bba3eabfdefc20a0ee0372ca5e98d7bd09d65e18e69d2e822ffe3afedcb817ff341de82ffc1a91917bd011f022e4931a41c7e28cecc7bcd7200320d36c563c0814c12f3810b3c75041688105d356e8ebfc0a82c7cd63e856e042c92164047c083124c62072f8838058ecfdc57c4f98004013a84382da2f8f07bf433017f016748e0e41c309d0580307884c6bf0fcd206da0253cd16d88b100aff40eda05ca13e3bbf056db408380e51c70840e2d) (NT 0x4c2611cb3fbbe06c650d247e08c1404709e3c9fbb0c3027e174bac44b2c2a5421cbfc43ce87b0848b09e28f179727816278a023e14c7cccce1a18c3b8710842b07880c03e03075122b9d3f8845707bbf227910d21d3382930f2ff8a3e761ee14405c27c58eb797b2f2948f8b011f0b53ec2a5585cbfe14749b0283f8a70b22e1f0f8f17da7c1614a3e023e183fcc2318fbe1b60c4350e3a297ca39815630a03c10af45e4767e8817de405e787a00de51111de73f8446242f99e456521a0120b022d842c2a707a442f73b1f447044bbea442258880de99c148f09f2bff05c6b945c12f8cf038227c2fc32c75bd7ad7a658a7065808f874cf627468caa347f99162b0e15675be90b7c9830bed0cc84684c0183d6562a9a14ac4233e5a721765af23b2e76ee03e20e5ce0a2445984cc426c8d0f88e9f95e7b2bcf28ea48ad38d69011f14cdc53cf3c721ac623851f1a2089645e2f144f861f44990b92496474fe3f5c7e9f5c412058c6047c4c57b13a13a0b0060f4a70c1f560e42cabc6a9a57c20484db2d60363aff7d77d33fcb4009f80a3a4787c0e39))
  (MC (W7 n w r c1 a1) (TB G V B d2 y b8) (TB b4 a9 v W L N) (TB J b1 c2 t S q) (W7 M P a4 E d0) (TB c3 b2 c9 K b3 OD) (TB Od RL ucp ZS ueN ujx) (TB ucR BF2 AOW Au6 AB7 MB))
  (by decide+kernel)
private def iU:=XO jP (fun i=>[MKE,P8h,P8i,MGG,P8j,ROu,Pyd,P8k,ROv,P7x,P7y,ROw].getD i MKE) (fun i=>[(wHS),((fun t=>jD (t%268435456) (t>>>28))),(wCu),(wKO),(wDB),(wBu),(wH1),(wIW),(wEN),(wE8),(wA),(wIP),(waa),(wFx),(waw),(wOK),(wTj),(wSa),(wBy),(waI),(wD3),(wD8),(wA5),(wNM),(wFy),(wBj),(wTS),(wDO),(wKB),(wXR),(wJu),(wQJ)].getD i (wHS)) (wHS) 6 4 5
set_option maxHeartbeats 14000000 in
private theorem K4 {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (y:0<=k+2*i-m)
 (A:0<= -2*d+o)
 (b8:0<=1+2*d-o)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:0<=2*o+4*g-3*m)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:0<=k-2*a-4*R+4*H)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (C:Qk b)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:0<=i-1)
 (ueN:bZn m)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 exact IntSum67.WO
  (ebT k l s a d o z i b yy R H T g e m KZ xr yr)
   jFy
  (jP 45 (iU 0x264c84c85a0195d72e451212a54c32aa83fcab094947c270f88dc114e97cbd5a5c04a30e64a047c324f10815d12ab24c52e10e97deb4bc20dce011f0911d53535550c245fba1c50ed783587e71c409f83e7e3cb72971b68383e705ccf87f19c3a5f79831de0ffca5cfb09c023e1b1baa5432f80ff4139c761346211c2f16c161d2fda86ab061cec023e1897b2970482922970dc5744c550afa303f1cc767df4d7ea619f39808f86c4e2328c910e289c31842e42990308e2bc010ecfd038d41063f984023e1b8fa28a12a54988bc03f918ca0572982e168143a5fb1a4ea0618441a442c1722f00fe4432815ca60b85a050e97ec693a81861006910b05c6525a3630f20a96204a65fa95b825f4ced78d0e3345ececfde126354b030c74e7780047c06ad2404f0f3530cbd7188e32c15e6f2270bc751d2fb9a647f9a8e21a808f85e0e32f5c6214cb0579bc89c2f1d474bee6991fe6a3406a023e17839228227) (jP 33 (wIP 0x151011232111d3fc17e1) (jP 24 (iU 0xa952e5c8932c590bc2830e122e44025e4349d804124189077b9e011e3090126296511900478777ecac590bacc22004bd450247a7c6dc04782f1e8a54a9421dafbea045bac5835727ec9955607876e41bb5269679958ad871d5cdb153c1cba5019d4970378562e121165d2811e03547242a87a66d2f09da8cd93b1fe2ad376a3ecedfbc77f82383c07f0418c42f011f0e2bc8140b09169e13a5a113061daf83781c072120f4428a7645c1248a748ce202300328c8fd16745d40a31dafa518ca68c2f4ce8c047c3b9f81042de151848edfe6c1b1d10625e11002dfcaa8123d3e36e023c188fd0c206700a6c57f720dcc5e301c8c31489445b3121bce9ffd5c1b8644b5018458e1083d12e5d2f2cdea77c42f35ad09e056c1831b3c7e70b579b569d2f17af3e97f87f5cff4023e21c392cb4fa7710b35a4d613ce3cc3803e42d59bb677bf3a5f87f534b408f872fe258122a282ed313106467e92f490a5d13d3ccd5321281e98e97864b6e52cefabd2023e233bae5c25ac850ee45305080adcf239c8a855b3a7e5599e7e188d0023e19b7c8b4e9d108c64944f23c0a78d3a3e81477bf2978463a808f8600ea14b40519d41849089bc13d443208a8740ce245913ea1d2f115cda601ebd4023e20b39a2d) (iU 0x225458b12b03f9426b960844cd8789d9d6fe7ab9605bc25ff4498a658fd13f30e1a622e0f44d476e145c64063f13e3b3ebcea7dbf162604fc3cf77696664c58b135a8994e8807f928443d484514c670bc1201c13afe43ce5f9ad625c84b8c8047c3cef1152a16131f830651e84559d6c00bf2054f3cf054005f810d19d7f2ace788bccf6b1b0e4270c4270811f01c949316c3d35a89da595cb912a549a4a8c17cf8256c6c3849418e97f180d5a5090852cc29e71cba81ff2584254a22cc785f156094757c518235d52861229065011f0e37d5351449932a3c2feef095ce4492cc226f178de3a5ef30c6af9391c604fc336fe53583fe5611054b5825e6f31787e3259d5f28c9e77512cfa125811f0e31c9141a53262c588952a197c07fa09ce3b09a298ce178b60b0ecfbf98d76e10e76011f0c8be5349e51c9b27b636491001d4558ca9a5b08c1ddf87b6e11f80af53ca8023c3ad744228a10a193c19648c5045090993942a5744f1524767b59d985ff015d93c24011e02907242407d2cae5c8952a58b065f01fe82738ec2698e178b60b0ecf8c6353c1b0439d8047c312f362f8a244f6988c438de38fb88eb7d44b669e1ff0003c11e0f26f011f0e73d994d4512a54b160cbe03fd04e71984d03fa9c2f16c161d9f98c6a78360873b008f8684ed8be28909ed3118873c3ee23adf511ecc9e0ff8001e04781e4de023e1c63b329a48a0892ff92d824ad2dc97570ddf22548c3a9c13e3ab84e08780701c806a1e57))))
  (MC (W7 n w r c1 G) (TB V B d2 y A b8) (TB b4 a9 v W L N) (TB J b1 c2 t c S) (TB q M P a4 E d0) (TB c3 b2 c9 K C b3) (TB OD Od RL ucp mV ZS) (TB ueN ucR BF2 AOW AB7 MB))
  (by decide+kernel)
set_option maxHeartbeats 14000000 in
private theorem K5 {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (y:0<=k+2*i-m)
 (A:0<= -2*d+o)
 (b8:0<=1+2*d-o)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:0<=2*o+4*g-3*m)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:0<=k-2*a-4*R+4*H)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (C:Qk b)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (Au6:0<=i)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 obtain ZS|ZS:=ZS
 .exact K3 n w r c1 a1 G V B d2 y b8 b4 a9 v W L N J b1 c2 t S q M P a4 E d0 c3 b2 c9 K b3 OD Od RL ucp ZS ueN ujx ucR BF2 AOW Au6 AB7 MB
 .exact K4 n w r c1 G V B d2 y A b8 b4 a9 v W L N J b1 c2 t c S q M P a4 E d0 c3 b2 c9 K C b3 OD Od RL ucp mV ZS ueN ucR BF2 AOW AB7 MB
private def kB:=XO jP (fun i=>[MNZ,P0z,P7z,P70,P71,ROx,ROy].getD i MNZ) (fun i=>[((fun t=>jD (t%268435456) (t>>>28))),(wR1),(wA),(wOo),(wKt),(wC),(wQH),(wF0),(wKO),(wX9),(wSn),(wDm),(wHS),(wY5),(wDN),(wIX),(wJP),(wKe),(wbl)].getD i ((fun t=>jD (t%268435456) (t>>>28)))) ((fun t=>jD (t%268435456) (t>>>28))) 6 3 5
set_option maxHeartbeats 14000000 in
private theorem K6 {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (t:Ece a o i R g m)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:0<=k-2*a-4*R+4*H)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (C:Qk b)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (Au6:0<=i)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 exact IntSum67.WO
  (ebT k l s a d o z i b yy R H T g e m KZ xr yr)
   jFz
  (jP 43 (kB 0x4c75222448a4489931e54a2fc117e8c5474b61f0cd8d2bb7fad1965875c30ca57c0186a1e1a038e44d469e1e1cedfea332e3f0d96f0030a870480f663c2701a0a451ee68084279ddf405947e6b06c8a01fe169bd4aa0c245c8328ac04ad73dc254629ddfdc2f93fd49025e01c091c1983c1d41200c2f8010890900497c1d42400c2e9934a54f0815738191c7406044261a098f0fe827dc4057c262789123012708448e04c2804436111ddf81a823ee002be020891c1703c285094282141c39246071a914069753fe4d22ac1fa2280947cf61b3bc54eca4cebad71b2ea7fa6b9707f8848f005128785a0ed49e43960c3ea3506a288b2c6e1e9dfff818677ef30eb9e9e00c450f0d01c9b71c0ccf2e126e84302d1465c802d1a6f499b714a16de0ffb685271709d499416c1baab7a6f069bde79bd7807b14485f0784284a0185d4283558a41572a8c5384e298c20c691d4fecab0af03e3b86e6014014f0d83cf32378e391358c21610a8c28015a1ec349a8df7bbbfbef0eb1e57bcf02b4154675af00a3a890940ed4c489140634047b4988c198b01dff8137eed015f010548b0a41d428131d6cdd25843152e118a036675bf4bef7ef33864051f010550d0d01cf138e032fbba88e8d709826e3b36c383a9fa3edfdf1e18075cf0f00722888760ed4ad15f6d421024f234093f01620c11a0003b9e1c13cf6fc0ef80a3a470700ee0960bae0041044b9180900be1705c7abe1f247027e020a91c190394243) (kB 0x98f1548a36bed84ac25700844d8e14a38ea7ec57080af8512f0d33999009c2b8828d1e1d6f0c78302be10c7c8549931e489145f822fd18a8e8a4561f0cd8d2bb7fadeb0eb86194af8030d43c34072e22b38092846b23196964a488ec19395afc5823c90ea798cd3cbc8d0f6c0a5e47600ff11e1f312221702424123152403e284477be07febce807f84afe53c4b91c45148f2097cf41948882db1a8ea79cd551219ad0a0a5ce401fe1dbbe004224240125eb9060bc1645a9089aae2881c8b91276fe1e1063027e15b7952244c98f51dd132c4e466e254d50f8edffc59a2dc7dc34cbcf00622878620ec16c0a43907238000d87de15148787e4e086dc1fcac01fe17b3d4a8a9346012c382421aa168b180bc6188b467ae9daf10db5de48ca80025e028091e2083e554ea2003b8ab0ad3170620488c9dae4afc12700e338d0a41e5264d0a14214683c868540a3a9f81b84a10617cf426f0a44c22a9a30876be2fc8bb84f3807f846aeead68c90469880200542461fa626fe21ed6200087369d9f0ac22d34239d91615200d0f484e9b9f4c01fe03949262d83c2142500c2f122095c67a9c1f254e2374cd600d9127e67f008df23103b3edd8b65f1689c35459ca14fcc09f8929e4a185608a89738d2610a32880d31dcf0008ff1a601225e80802be02ce91e1e038f5658d60709506e8210de0c8df04539d4f58d15c45f822b082e809f8708e22a6ece2c6f8168460d0c9181202ec15cf4c763d885e83dbf29090f027e1d9f9445108fc067000fe4324ef4a011df8232171291d8e0082e1de114f049c0620e3c40072c32ac2011e50490a8041683ade134bfd1015f012548c0b41c239))
  (MC (W7 n a0 w r G) (TB V B d2 y b8 b4) (W7 a9 v W N J) (TB b1 t c S q M) (W7 P a4 E d0 c3) (TB b2 c9 C b3 OD Od) (TB RL ucp mV ZS ueN ujx) (TB ucR BF2 AOW Au6 AB7 MB))
  (by decide+kernel)
set_option maxHeartbeats 14000000 in
private theorem K7 {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (y:0<=k+2*i-m)
 (A:0<= -2*d+o)
 (b8:0<=1+2*d-o)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:AxA o g m a i R)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:0<=k-2*a-4*R+4*H)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (C:Qk b)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (Au6:0<=i)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 rcases t with t|t
 .exact K5 n w r c1 a1 G V B d2 y A b8 b4 a9 v W L N J b1 c2 t c S q M P a4 E d0 c3 b2 c9 K C b3 OD Od RL ucp mV ZS ueN ujx ucR BF2 AOW Au6 AB7 MB
 .exact K6 n a0 w r G V B d2 y b8 b4 a9 v W N J b1 t c S q M P a4 E d0 c3 b2 c9 C b3 OD Od RL ucp mV ZS ueN ujx ucR BF2 AOW Au6 AB7 MB
private def bKD:=XO jP (fun i=>[MGH,Pzp,ROz,RO0,RO1,RO2,RO3,HsU,MIa,RO4,RO5,JKY,RO6,RO7].getD i MGH) (fun i=>[((fun t=>jD (t%268435456) (t>>>28))),(wRX),(wIc),(wD8),(wLe),(wK2),(wSD),(wI8),(wHZ),(wX9),(wUa),(wGM),(wKO),(wKA),(wGc),(wA),(wZa)].getD i ((fun t=>jD (t%268435456) (t>>>28)))) ((fun t=>jD (t%268435456) (t>>>28))) 6 4 5
set_option maxHeartbeats 14000000 in
private theorem K8 {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:UQ o g m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (a7:AM0 a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:AxA o g m a i R)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:0<=k+l-o+4*H-2*g)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (ZS:0<= -b)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (Au6:0<=i)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 exact IntSum67.WO
  (ebT k l s a d o z i b yy R H T g e m KZ xr yr)
   jF0
  (jP 20 (bKD 0x5268b221ac995360b3ec0932381ffb73804abc459e79b10c03834848240740d2295f8eb795f9957ce2be0bb324d880a781062490b60fd62cb0268f13ec2df13311d2849a05472ea00a4690c75bd0ccce7210540860350029e229b82c9909901615813847c7fed648437f3c8c84c53c2d249d46446e28df8eb78dfb837c1e8622af0c8c80a780f62488ae0f3260844c933120844028218ab813097018250787d96162282580a78665fc1e0e82492254307b84c4f647088773ce27dcf13c029e1693935e6e4b168062014b030010d41347c2ab3ade112af124480a78663e0d460c09ae9644fb961d08c87c506e32e05cc023e144811051ca245c0c2e9f67851d9eb9011e8ffbc280a701a93921541c5a0c99389c1037e6422102703e58b063afe2186b810a600a78562e40d43f145000218ac06a821d9fc1d0242811078236a39b338f271590608c61f5932b85ec4a5542f250865eb309df77e4a3abf95e09d7004c99d1088ebe4a029e04989222f83d3a0c89605a9ce5f81a18f0d100e83180243585050180d0af2a2217c20e8ed7eecba03aa00d52c809e0e21) (jP 41 (wI8 0x7068c0be42b11038fc8008b847c4ce15f111848ed7efe814) (jP 26 (bKD 0x282cb8b0650e5f284011df20e80208a0e9fc29c4342c024ab181683b2643e1961e7e6bca003fc05433c10877c74fffa79807b2024cb1a19038d824025873f9430233d301f0970232170481d1fc69c6010210a0688e0b0609190e1edeec038e400891d9f16e0702002de020891a1583a229203c7fe6011084a87729404530c8c7032a2823319cc75bce6012175de52980a780d4a480900e0f) (bKD 0x59528205bf30a8c1783e03080243193aff29b58038d6342a0760c284436e4a952b185d9930f17805e67f934f06ae62031d0d4eb7b8f5e06ba50f3cf8053c3287d47a78ae45896070e741086f0e49f8229ce8fac717e08a820ba15005bc38679932132170067fd5732a4164ca54a2dcee7e4be30f093816d3a81f17e070a9f9d5fb7096f8bca81ff927a15bc495c2fc3a8029e253bca9529e2cd7fa8f3044cc0a50fd333abf22fb8201610c053c2b5785d641556053d2e3a3ab203229dc0fd84322afe409f82fee0610a6223ade96dc620227ae324405bc07ad2404f0716a3060498e7d9307dcacbd0e391317e19c067180475811255381fa7a2387811e4ac773b031d9ece2023d175e5088560405381061c90c60e2d060c220c3b153fba4cd0ee252a363e10f8914342783e4efc29714388940a78081a4887c0f32642ad5fb421b28a1e302850293b1e6cffe8f11e280a7856de2308858fec21c4d5002d42f94308e3bc200ecfd636d21843080029e1bb3aeb92a54ac6d747a78ae45896070e741086f0e49f8229ce8fac717e08a820ba05005fc386765482c994a945bc773f897e187c12580b704063ea81f13c14fe757f6f04b7e179480ffe24b90adf0e5c06183aa50505f952a53c59aff51e60899814a1fa66757e45f7040240180a7856af0bac8288ac182a367142a0794702fadc654ad1b4049670664d8827105ca7679d6f5bdc1ab1d1282fad9ed0029e26278a5b))))
  (MC (TB n a0 w r c1 a1) (TB G V B d2 b6 y) (TB b8 a7 b4 a9 v W) (TB L N J b1 c2 t) (TB S q M P a4 E) (TB d0 c3 b2 c9 b3 OD) (TB Od RL ucp ZS ueN ujx) (TB ucR BF2 AOW Au6 AB7 MB))
  (by decide+kernel)
private def bKE:=XO jP (fun i=>[MNa,RO8,RO9].getD i MNa) (fun i=>[(wC),(wRC),((fun t=>jD (t%268435456) (t>>>28))),(wR1),(wGT),(wA),(wH1),(wD8),(wQJ),(wFc),(wCu),(wA5),(wFi),(wBu),(wNq),(wKB)].getD i (wC)) (wC) 6 2 4
set_option maxHeartbeats 14000000 in
private theorem K9 {k l s a d o z i b yy R H T g e m KZ yr:ℤ}
 (n:0<= -i+e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (b6:UQ o g m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (a7:AM0 a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:AxA o g m a i R)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (M:bZ7 a d o R g i e m)
 (P:0<=k+l-o+4*H-2*g)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:0<=i-1)
 (ueN:bZn m)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 exact IntSum67.WO
  (ebS k l s a d o z i b yy R H T g e m KZ yr)
   jF1
  (bKE 0x991a3527ca18491182f9b04ac001084d870d2831d6fe4ab321a5a053fd1280e331004e02050d170ebfc12e631ad022eeb9724c9d103fc24c50ef21147311c2f0c81c13bde7f393ba5c92e32012f0d9fcc9ec4fc0081727ec5c5488cd277bf35e01ff23a05380619c80625c8ec1a2e2d6d5329a0aea1004230bd130bde11c94df22a6f53b1e0084624acc2f6e845e4624a053c07ad240562eb972458b153052b45f825f2ab4e4ac7ce6c52bcff61ae30c298a824f00c340f0ccba8ae1f12658a3c6aa2a0f1e0fccd6e1ee1a60466e024f80622878685c64f01fe428b09a3988e178f60b0ee7bf98cf6e10e0715804bc32df059098032f59482c26f0784a6872b5340a411725814eeb014cee7ec7b3c5d28025e1abf390b9850347226e20c04486015006fc92b0c26a01603b9f4c634f17a30012f0fb38a02c2ba5b94af5e66e981b5b088c2307880ddf387ad038b527e678edf88c22716a4bb431878a7cab3c0bf81172480ba5e11a148065eb162e5c922448829ddfaec045f60a912b417f295168d60f87360a5773f92ac0d706181431590030d83c352e444207f2a09415e4305c3d030773ee50015c10c04152416d75541aa4ed31706773f2ae1f0d8234093e00c2a1c131794404ba300fe554a2cfc336430413b9c8e24027d855c3bc6915409701043910f8bc2242600cbe0443a4f4163bbea157859c04bc1a9f0221d27a0b1daf896fc2ce025e0d4f5185ccc446170c2387481dafc25b71c178a1029e13474821913c4be9311c6545c58705a8202f9d9f40927ef2e10f1c06e025e1bbf108a70de44c438c545e2c3816a04178ecfd024fde5c21e2006f012f0ddb8c1642600cbe92b05cb92139324093234e20bb30a12c6082c1d6f1bea5a9302609fe62009786a7c484c4a4510d18a4823b3f895003c3f3404bc244e6e22c229dcd008f245425c152ba6d475bcb39342154d023055f02de1b9f1508086608f6d610c780eefc14d0efc4c029e020a91614976d2a0664ca08236a563b5e441bae1df8c014f010348d0b0be004236250121e34693e4b04b5004775a4909dbfcac11f0747893e4b04b535cd2484edfe4e08f8363f00211b128090e4f)
  (MC (W7 n w r c1 a1) (W7 G V B b6 y) (W7 b8 a7 b4 a9 v) (TB W L N J b1 c2) (W7 t c S M P) (TB d0 c3 b2 c9 K b3) (W7 OD Od RL ucp mV) (TB ZS ueN BF2 AOW AB7 MB))
  (by decide+kernel)
set_option maxHeartbeats 14000000 in
private theorem Kj {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:UQ o g m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (a7:AM0 a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:AxA o g m a i R)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:0<=k+l-o+4*H-2*g)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (Au6:0<=i)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 obtain ZS|ZS:=ZS
 .exact K8 n a0 w r c1 a1 G V B d2 b6 y b8 a7 b4 a9 v W L N J b1 c2 t S q M P a4 E d0 c3 b2 c9 b3 OD Od RL ucp ZS ueN ujx ucR BF2 AOW Au6 AB7 MB
 .exact K9 n w r c1 a1 G V B b6 y b8 a7 b4 a9 v W L N J b1 c2 t c S M P d0 c3 b2 c9 K b3 OD Od RL ucp mV ZS ueN BF2 AOW AB7 MB
set_option maxHeartbeats 14000000 in
private theorem L5 {k l s a d o z i b yy R H T g e m KZ xr yr:ℤ}
 (n:0<= -i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:UQ o g m)
 (y:0<=k+2*i-m)
 (A:0<= -2*d+o)
 (b8:0<=1+2*d-o)
 (a7:AM0 a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:AxA o g m a i R)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:BQ4 k a R H l o g)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (C:Qk b)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:0<=d)
 (Au6:0<=i)
 (AB7:tA g yy)
 (MB:17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H<0):False:=by
 rcases P with P|P
 .exact K7 n a0 w r c1 a1 G V B d2 y A b8 b4 a9 v W L N J b1 c2 t c S q M P a4 E d0 c3 b2 c9 K C b3 OD Od RL ucp mV ZS ueN ujx ucR BF2 AOW Au6 AB7 MB
 .exact Kj n a0 w r c1 a1 G V B d2 b6 y b8 a7 b4 a9 v W L N J b1 c2 t c S q M P a4 E d0 c3 b2 c9 K b3 OD Od RL ucp mV ZS ueN ujx ucR BF2 AOW Au6 AB7 MB
set_option maxHeartbeats 140000000 in
private theorem K2 {k l s a d o z i b yy R H T g e m KZ xr yr uu zz:ℤ}
 (n:0<= -i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (a1:0<=a)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:UQ o g m)
 (y:0<=k+2*i-m)
 (A:0<= -2*d+o)
 (b8:0<=1+2*d-o)
 (a7:AM0 a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (L:rW R e KZ)
 (N:WL T KZ)
 (J:bZN a i m KZ e)
 (b1:UI l i m)
 (c2:CAD a i R m o g)
 (t:AxA o g m a i R)
 (c:bZd b m k i)
 (S:WR s yy R T g)
 (q:A6g s yy KZ d o T)
 (M:bZ7 a d o R g i e m)
 (P:BQ4 k a R H l o g)
 (a4:Ye k a R H xr)
 (E:VA k a R H xr)
 (d0:WN l a o R g yr)
 (c3:VV l a o R g yr)
 (b2:Axl k l s a d o z i H)
 (c9:CNp k l s a d o z i b yy R H)
 (K:Dqu k l s a d o i b yy R H)
 (C:Qk b)
 (b3:BXi yr)
 (OD:B6B k l s a d o z i b H R)
 (Od:CYH k l a d o z i b R H)
 (RL:vU a e i m k z)
 (ucp:BFA e o d g)
 (mV:0<=1-b)
 (ZS:kA b i)
 (ueN:bZn m)
 (ujx:bZn s)
 (ucR:DdV g xr)
 (BF2:CSx k l s a d o z i b R H)
 (AOW:A7b d)
 (Au6:0<=i)
 (AB7:0<= -g\/0<= -yy):
 0<=17*k-3*l-16*s+5*a+10*d-5*o-6*z+59*i-16*b+2*R+7*H:=by
 by_contra! MB
 rcases AOW with AOW|AOW
 .linarith only[G,a7,b1,b2,b8,MB,OD,AOW,w,y]
 .exact L5 n a0 w r c1 a1 G V B d2 b6 y A b8 a7 b4 a9 v W L N J b1 c2 t c S q M P a4 E d0 c3 b2 c9 K C b3 OD Od RL ucp mV ZS ueN ujx ucR BF2 AOW Au6 AB7 MB
variable {o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w MO:ℤ}
set_option maxHeartbeats 7000000 in
theorem Jq6 (r:Cell .eight o g a h y m k Q l R T θ KI f d s KZ zd i e b H yy P v w) (pr:AHb .eight k l s a d o i b yy P R H T v)
 {flag active:Bool} (AXs:ulN .eight flag active (k+4*H) o l a g yy R T v w MO):
 0<=17*k-3*l-16*s+5*a+10*d-5*o-6*(a%2)+59*i-16*b+2*R+7*H:=by
 have OD:=Dov r pr
 simp only[ABY] at OD
 have Od:=EsF r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.tX
 have r9:=r.data.Sk
 have NG:=r.data.AD6
 have NZ:=r.data.oA
 have OI:=r.data.ADp
 have OZ:=r.data.source
 have Nu:=r.data.ABq
 have OP:=r.data.Px
 have LQ:=r.data.Zd
 have Oc:=r.data.ADu
 have Ot:=r.data.polar
 have O6:=r.data.AEc
 have PM:=r.data.AJY
 have Oo:=r.data.Uu
 have Pr:=r.data.mX
 have PN:=r.data.AFy
 have VR:=r.data.ALS
 have UW:=r.g0
 have Qo:=r.g1
 have PT:=r.node
 have My:=r.par
 have TS:=r.s0
 have NA:=r.ke
 have Vo:=r.Ov
 have Vg:=r.h0
 have WK:=r.hc
 have Sj:=r.tp
 have XZ:=r.ro
 have Tw:=r.one
 have Rk:=r.WW
 have RC:=r.AIl
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.ZU
 obtain ⟨Sl,PZ,Oe,Rb,TM,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=Amr r.raw rfl
 simp only[Tag.kM,AML.jJ] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.kM,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.kM])
 simp only[Tag.kM,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.AHq
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 obtain ⟨AFb,y₀,Kc,AF7,_,_,hu,hz,det⟩:=AXs
 rw[show Kc=uu by omega,show AF7=zz by omega] at det
 simp only[unC] at det
 obtain ⟨eo,et,_⟩:=det
 have FRG:=G3r r pr
 refine K2 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (KZ:=KZ) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .exact OB r0
 .exact OB r0
 .exact OB Vg
 .exact OB WK
 .exact OB hh
 .exact OB r5
 .exact OB r5
 .clear * - ;omega
 .clear * - ;omega
 .exact OB r9
 .clear * - NG r8;omega
 .exact OB NZ
 .clear * - Nu LQ;omega
 .clear * - Nu LQ;omega
 .clear * - LQ PZ r6 r7;omega
 .exact OB UW
 .exact OB OP
 .exact OB Oe
 .exact OB Sj
 .exact OB XZ
 .exact OB Pr
 .clear * - LQ Oo PZ r6 r7 r9;omega
 .clear * - NG OI r8 r9;omega
 .clear * - O6 r8;omega
 .clear * - Ot r8;omega
 .clear * - r0 r3 Vo;omega
 .clear * - LQ PN Sl;omega
 .clear * - LQ PN Sl;omega
 .clear * - LQ Oc Rk Sl r8;omega
 .clear * - r8 tr;omega
 .exact OB ex
 .exact OB ex
 .exact OB ey
 .exact OB ey
 .exact OB pa
 .exact OB pb
 .exact OB pe
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .exact OB OD
 .exact OB Od
 .clear * - VR NA r0 NZ;omega
 .clear * - PT PZ LQ r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r0 NA My LQ na op we je ex ey eu ez eo et;omega
 .clear * - r0 NA My LQ na op we je ex ey eu ez eo et;omega
 .clear * - r0 NA My LQ na op we je ex ey eu ez eo et;omega
 .exact OB FRG
 .clear * - ;omega
 .exact OB r0
 .exact OB red
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
