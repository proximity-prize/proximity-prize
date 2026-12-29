import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.Frame53Part4
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.CrossArithmeticHa68
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CompanionNrStep6473
import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
import ProximityPrize.SubmissionBinaryLower.CompanionNs73
import ProximityPrize.SubmissionBinaryLower.CompanionEb73
import ProximityPrize.SubmissionBinaryLower.CompanionRoot73
import ProximityPrize.SubmissionBinaryLower.CompanionHaXAlt71
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthRoot72
import ProximityPrize.SubmissionBinaryLower.CompanionEa64
import ProximityPrize.SubmissionBinaryLower.CompanionCharge70
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthFlat70
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthFlat70
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (rL8)
noncomputable section
section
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
private def bKA:=tree85 jP (rL8 [xZg,jGANW,jGANX,jGef,jGeg,jGANY,jGeh,jGANZ,jGANa,jGANb,jGANc,jGANd,jGANe,jGANf,jGANg,jGANh] xZg).get (rL8 [(wAd),(wBe),(wDr),(wC4),(wBf),(wJE),(wBQ),((fun t=>jD (t%268435456) (t >>> 28))),(wAs),(wCZ),(wZp),(wPN),(wCW),(wQt),(wAc),(wAB),(wCt),(wNr),(wB4),(wA),(wDG),(wG7),(wG5),(wV9),(wCS),(wO8),(wPS),(wY1),(wRe),(wWy),(wS1),(wS2),(wXJ),(wE),(wQe),(wWz),(wRO),(wZR),(wLT),(wbY),(wRu),(wMh),(wPT),(wQs),(wN7),(wb8),(wUx),(wFc),(wS3),(wbc),(wbX),(wbv)] (wAd)).get (wAd) 7 4 6
set_option maxHeartbeats 140000000 in
private theorem uDwi {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rJ sec:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (W:0<= 1-i-H)
 (a0:0<= a)
 (j:0<= a-z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:wc9 o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (f3:0<= y)
 (b9:0<= 1-y)
 (b1:wdu a o i y)
 (b3:0<= g)
 (s2:0<= s)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (c5:wkf i R g P a o m y)
 (p:0<= k+3*i+T)
 (V:wo4 l i o g m)
 (a3:bZm l i m)
 (b8:wds a i R m)
 (b4:bZP a d o R g g₁ i e m)
 (A:wew g a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:wdo a o R T g uu)
 (a8:wdU a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:wdC a o yy R g zz)
 (c4:weW xr yr)
 (c6:wdS xr yr)
 (a2:we3 uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:we1 yy v g zz)
 (c0:weT yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (s4:0<= rA)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (h1:0<= rB)
 (e0:0<= 1-rB)
 (f4:wmy uu rB)
 (e1:wej d)
 (c2:bZH d)
 (e9:zGi yy g rA)
 (g1:bZH g₁)
 (q2:wiQ g g₁)
 (q4:bZr k o yy R g rA)
 (r7:bZY k o T g₁)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (uhH:bZn yr)
 (ucI:0<= 1+o)
 (ucd:bZZ d)
 (plusbsec72:0<= sec-g₁+rJ)
 (ubZ:bZi P d g g₁)
 (ub0:zHv R T)
 (ubp:qTL R T)
 (pluseq67b17:xPz l o)
 (pluseq67b35:0<= 8-(P-d)\/0<= (P-d)-(10))
 (plusmn67103:0<= 4-(g-yy-rA)\/0<= (g-yy-rA)-(6))
 (plusmn67136:0<= 20-(xr-rB)\/0<= (xr-rB)-(22))
 (plusnsec:0<= sec)
 (plusrJ0:wsC rJ)
 (plusred:0<= -g\/0<= -yy):
 0<=1*k-1*l+1*a+5*d-1*z+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebf k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rJ sec)
   jFEh
  (jP 52 (jP 65 (bKA 0x1d8d9a9b1715f12f7df4afbaf2a047f8147165c93e52e181161c58ee0febd78d37c6bc347c0309454481fa73c2542543c00c9fe2bf85f880fb1f682042264e103a061ae707cfa1f04e057d9825f0d52e4bc280ff9e240900d4920919410e17c8d05a4423b504fe1723ce2bf8bef4626112307080d88e4b0587c2c37127383f0d67a2704e1ac4609fc3e43a38b5ec47ad1e22a2800a1c4258330260bc3201d0dae0f8e07d1e5a195fe047e3ed8867f16147b0bd65e21448010d42313c2b0080500c247383f2f2b198bf0bfb0e4eee090c89c557417b04dbcff684bb8a248eb0ad45921bac093067c4820a940ad0a8cc589edf7ffa2cdd8a7839770d67abad18f542e1bc6f0a9fe0df881910c24229300f0b0c00e35700c029c086129f146f37df37e54de637e180ea868e35451339b0ae147df7021f9bca257e0bcb593214a68c138770402a9cb476fbf4bad06528e6f1abebf04ef89c5f342c223e44782df85f153487b0c2f299e133c6e78c41216c135c6238dcdffe6588e592f5fdda66069f012451715c7f6111f223c16fc2f8a9a43d861794cf099e373c620b0b6098e311dc1fccb11cb25ebfbb4fc0d3e2695e19a992004ebbc0c737b6011d49490196d544cd484953adb37dd3c13c77a9e0dceb80df6049c4327dc51f031e5f212dc270802990a60082090a0e4b7379e20ec0e21ad8be2cbde8127884476c219e20fef19e09fe20ee0fc9b8ef15e7c83f8250cc384c38dd7af009b71927707f19620cb92f57efe091f01455181787e2a507031e2421284d0a6924803f60cc0a9f590145a6a1e6fbbd4be9a46f1100ff3024e230dc449ae063dcd6cb42814c84918803f2390808a2011e943cde7b8e54d7ae069c3e179a32152c28fc17d5485134210242470880de6fbe6e54710865e16fb8084a86c275851f82faa9ba0102204848e1101bcdf7cdca8e210cbc2df7012d50d84e2c247f85ee20143b045e23d80f6181874050ac035848e111bff8dca47108bafb8342187d90a8b8a3f05f5a45106c001607091c4de6fbe6e547110cbc2df762254350bd0a3e0bd51b8020901848c4dcdf7cd95188065c2dee44aa85e0f184bf1d40010d888c08c2ec34001300b84b9c1f97297110f837eeda0dc0e2d) (jP 38 (jP 27 (jD 1414 0x71d0fe95b) (jD 534038 0x82ba572571e2f039101a0c020178a0101a250eb060776fbfad72b36)) (jP 36 (bKA 0x1b17403b3e0e0b829e7f12be1e0789e0c838168b363f165cbe0483be0d383ff832e2cba4832e8d0e970061b0c89e3fc0a9a54c9530d8111360dc498ba0e22f0488140b241d381fd00b03b0b269706e4743b2e00c46181387f0cf9083057a57d6582892c341c171678e8bc4a050bb82786fb79fe0283c4af4a0cf44f1f5c0144c32258fcc25fd205108742a2d0e8ec36147010499bcfc0082c14e22f62e821a5c3957b834129d253d62f04c48bc770ae4cc59fc320fa0781a4c1807056fbfc81d067b14a628967f2301d57008230c0ac3f8a60af4af851259658658a03459e3e2d13879c14c37dbafe8740e2571546587914c726e00a26191307e382ae131f5e321cd82449b0cf8a81c169d322787ae0ab0d3b75fc87a07895e2e467c3268ab1cadc0186c342b0fdaa2b81df8248621e3956b042b2d9bcf2948b53f409bc2a5f9146077e0a62884a92d526c508c5d37dc0911a980ee8e011f3405f86cb7402704b67b89358740989d0660dc2c8b251cc59897006c1c28220d05befe8061998327444382e00e46191507eed428ec46fe0b13825c44c0c620d05840000972d008848e0fc8aa685dc7ee1dabc1209de1db24e5e12182a52a50c7560386692137de985a425e0d81bf0d94e19) (jP 23 (jP 59 xZg (wCS 0x828d3048c4b36103c0c09652cb008289c1f82b34c14cd7)) (jP 27 (jP 26 (wO8 0x1c2bf2be95f7f67c313483715cdb1603304c55e5aedf7eecfb7e1a78df0af069f) (jD 804119 0x1c2bf2be95f7f67c313483715cdb1485705c35e3b06bb7dfbb3edf869e37c2a069f)) (jP 21 (jP 59 (bKA 0x347c5828f4a3ed2f37c1b11b0e5e588bb0360d1c3d02f6df7f30a4e2a3d3e0ced1102e1501daa1265ee114382be95f878be3483a340321d7966cbe07835e1d03edbaffc9af16a320cda684f540186c2e250fe024a2199d6c66051251470d9251a5a8ab463196203a068373fe0f1e1b1cb50442501440d27154364b50c8546605215cb804958605b1fabae789142d7141e377fbce78afb9e1c093e1149e2231b210c15e95f1f13c6f0646806c9b16c0d06b8740cedd7fe158d5e9e0d74d096a8028d858441fb33a159e56703ff89a778a4341290de39de290c20ec5358c9e1d3b73fc43e86436acca4258fd9a73034f8a51f247057d2befd067c93e6d0641a42c5f0a5c5eedcffa04fa6bc580e3bf4193478161683ea8030d8604e1fb13370afcaf82df9f6d0e0a0be39fbf0506dc64438db9fc87d15e504b31955866e20182a02ef8061a8c89e3f28a3812f8e08fdd36d91a95162735c3b50d8e5aeb6e7f2173a3154a3584bf39019fb048f00c441813c7f0990918c10c40643e30704be92fbf637c6a58680d46887f166e5b815f1ec099b9ff60dbc52f16fc52fa52c35f4d429037fa80391864581fb10b848fc91f03ff50db79b058ce1712c933de5b9eb5c14dc70f8e3375f98e36dcb1f85e71e1e523e705e5d4d114802ef8bf1784c848c608620321ecc50a3ca382dfd9bcae0f66e0e00a0a8ca46fbf12d195895f9e0f91704c550d40abe2133e2229921076159f2b3c16ffb9b8431868c0e68fdd77608f0d672b4edefe4cd59ca44ba6be10fda2d41342940dd8157c56838b0a3e51e087e5f970d11b1d7da24d8a8e110dddbafcbca66a3c4deee191c64131583b02af894ff2117917043f97368838e2ca542546bd70498c5842b79fd3171af787442ae055f00c151711c7f24dc8bc12fd25fc77f25f1b985045900e3267853829e057077835cdbff9f8f2f1f7177874d0e60ef265893d5008330c0b43f356147ca3c16fee6b79407cc7b9792d60ec3470e4defebe5475a394e4dbe5bc6d71c8ec0ddc157c4d73c43237333c2bf95f82df9fb7c393483f1cfda61c076098abe5b76eff7457debf9f0d1e6be9702af88ef7706c8c84170a3f28f82df97da70d2698b2fadae5a0b70761a3cb776f7f39a8f2dc32f957f9387b76e055f135de49213bc9dfb93e66a28d22b0bb0f32d65690781d19686e7fc9296be92ee54fca28db7a902af894e71028d28ed2cd01c64b2e1705445d5befe0b445819e3a5c066a66932a0e1bf14b851f947c10fcbf92b8e2688398ebf8a03382f151e58fb75fdd34794e0ac9fae571a7e6af4dc0abe2817fc22fe45f821fbecdce524b3038c7fcbbc59853c5bcdefee784f148f5de2a5e141cf5fe6e71d7f3afc1a7c556bc51857caf047f3d27c5340cf6e0e2ae14103c75dbdff4d73969ff7a6ba702af805128b0883f922851e51c11fffa6cdf4483d6603104c546dcff9cf7ce8d68cee4dafe1fa68d2a055f1119e2d091e48e0b7e2ede1b3407471729f84fc6fe542d04ec646e0fe4b238f3df863f3234d02af8071a8b8a03f7057d2bf69f34f8746807c39f2d854178160d78b1dbbffc2f16be93e1b74d7927ea00c36161287e49) (bKA 0xd198b0a3e51e947047f2f6f86c8d8e5eb12ec1b0d1c7a6fff32dede4f9f0cee220b8a81d8157c497fb72c28f947a51ee5f9371b32beb4b5d825e3471e9bffccbc33d8ecf9371a9c44171503b02af892ff8a84160a3d28f251e32f37c188d40761cbcbb1760441a382a6fff98d73a7c193a360484daa00e46161347e615f2bd2bdcf19f911c7bcb030792030ab84b6f3f7cb9b482dfa896783c0abe1fcfe49b2e147e51f4a3f3f24bed78a12d8193cef2cee52696e0ac347b83f9cb2b9de0c7c0ffde1addb8157c4f2f8e5cf593101ca0c3636ff9e38e32e9201f173098792420b85e0f359141474a3928e32e6f06c6807439745032058546e0ff22dfa25d7e0cfa68c9aa83f9bc542160a3d28f251e32f37c1a8d20761cbc530260ec2a05b0a8e099bffe635de9f066e89813726d5007230c0a63f10af2ba57738cf9231ee5830e5c55866f3f7966cc16fe8c18a0e055f00815170fc7f252c217)) (jP 64 (bKA 0x68dcecd6150f950f4a87bef2f39a63c6ed1663a8f49d0483af583fc350e3286dffe8c15e4e3b3b7021f98f1a7f9d015786380abe3157e21c198e15f95f05bf3eda1c468e7d24de0b0d78c9875b77fb4579492bf3433f382a0c0157c030d45c4b1fb66314c12f497c38bc8a34165cb1e5e14b8b1dbaff89c49717063e3c8a04680184c281f8fc809da4ee3913235018a591680401f05aedd7f90e80504f05406ac553280e0898110a4b803118604e1fb31428f28e0b7f66a3af8f66ab380282a31c1bffc4152519649a7946347140585502ef888cf8a84ec2b3e567821f9df978cab16a86659ddfbf60861ace53fdbdfd30fb256729961ec75d978c6c3c4bf0de2cc05df16aae7825fa4bf87e0d1eaa41988843c3cbb8b7852f8b0f6ebfa5c59837892f8ed42907722b0250a85c020ac2e2a8fd1130bba5ded4e6bf0c3a24c74e491045964c13e1bb0ce8385bbfedc5560a725dd2fc39e98e1458622a00e06181607eed15082382d7d2d7c96be347cdbe0c08d440e38747c50e04383d614b058e15af0419bffe5c1c71367d37c1e322dc09968024ec30310fec51e04be3e51c0bf979af82bf33dfa908909919b9403454719379f8f5273b4bc83ffd0896c0bbc039105c551fc9365c28fca3e947e5e497db71425b03f8ff25609dca412dc13868f707f3969f39c18f81ffdc39ba502af8a31ff79648a7057d2bf19f24fba00b067cda0685460b0bc3af6f7ff13c4af1cb93deda05340fe6f243f097fc97f823fcdf4bf9b1628a96541cdb28829f8b7e1979b7fdef9db79e9c13f26fc75b26fd78b0d7d117048c0d3e0290a30330fc5828f4a3e32f24bcd571445b032f4540d8580b607c1a386460e9b6ffde7ab968e3da1570d3d38124a80391864591fd088f22382dfd9ae289661a8f629142451a8ca42a823b188c30703f1054911c647770cd18036f808228c0a83f766416147ca3d28e08fe5edf0d4d20ec72f488ee1c8222a3b83f982e4c5c4fefe19bcd1d20055f129ff150970a3f28fa51e08fe5f6fc349a60ee397cb3066199cb416e2a3dc0fce1dc977c7ebfc333cd1e0d3e2797d84be4bd25efc34f90cc72f07874363b14b849bcfdb9786c94e0b7e5120f150177c030d45c491fc94b0b36ae0d988e04b349676f46901b06805f42942dc5b80801964585b7dfc804424b22b81f4f901f89f448950082b0b8a63f6e8ab47c22ff22fe087efd992e50a5920e58ffc91e3b00c7823c5be6f7f51e7ee5df14ef84c39d9fe64b8e3fce3fa438157c5ea7b24553243e12ff25fc11ff3f4bf3758a14b241cb4478ec031e08f16f9b9febf3d1e7ee5df1d592fd7d61df4ef921c0abe2cd1cd2e123f247c16fc5f6fc349a60ee38be545c28b8e472d05b82778c8f707f3837248f8fff7f8633cc8f069f01255171707e41) (bKA 0x34768a84100b5a5ac96b1a336c180d10701d18a61605c056a0a9bffe40c04d9a6c1e91902214c18aa00c46181407e569592abc1d583d8a0206120ea0cde7f7140c26c1fff0e5c00c2c281b8fdb9016b96b4b5bb9726f8648a0ecd705c0261b51a9bffc81827e9cc087fe1ab8a82a2a8177c48cfc93620a39469473925b5142d0c93a5a252cb0a8b83f80c49a741bc0ffd04cf87597f796e7088667628c12f497c38bc8a34165cb1e5e14b8b1dbaff89c497174f91408d0030984c3c1fb633013b49dc722646a0314b22d00803e0b5dbaff21d00a09e0a80ec2a99407044c088525c0188c30268fd56620a39460b7f4daac1e9b072081512a2df7e0144a2524af9a1d458245405df0f71f1114c908202d72d6087f25b9ab6b23b7a802e2b52d36f7f20e096a55050955d68d6c6c151600bbe0188a2e270fcf0afe57e087e7e32fa886c8c8f5f5705c55f2efb75fab87c3276af9d495fb887e8d82a2c0177c4dc38f4e45bad31c9f824fb71a2300bf8397f444b92c10fd652517cbc90781c39b77fe2c0a530e0f3ca47238e8177c02094583e1fb24445425c28fca3e08fe5f497da70cc68032fb720b45c937151e5b9bdfce6a3cf7258f738754620a05706502af8a777a0a3a51e12f7b0ebc5e07878140181518201a56ebfa30683e3518e84a3b601216ae00c36171287f243e12ff25fc11fedf4fe696e534b58325f2c0af8a5f8cf36ffcbe78bce6785f24bf3d64feb96e3fd15c14c0d3e2cd5c704be92fc7e27c6978a22d01f93b0b015c0b832f0ec0d9b6ff3e4b852f2cbc77425e193a6ad00391860531f940a0d2838ea26a3681483ea35804c1421d41d041e03a9bbff90b403812823a90d01a88f03bc18950072b0c8ae3f4111c88c16fe9ac50590d0f45250928d456811d188869c0fc0289118cbdd8651a06df00e35171307f10dcec50a3ca3a51df96cd2e36680c8e9d74541b048a8dc1fc8349c676043f2e34f35e0d3e0186a2e258fdc19b56c64b851e947da5e6e0c4cd05978b8527140a2e2a38baedf7fc0e251c5170c7dfc197a65e4aa8038985c501fc55be0afd2bfb7e375c328d203d87f89383b835037875f157dbafede3dc5af8a9e0ed0eb87de9ff92354285bdda2a12828e947251c65cde0d8d00e872e2d02c1d0a42d0a8dc0fe41912ee9e0cfa69c90a8030d85c4a1f8ad2b255783991107b16060c2c155bdfee28184cdb26fa0030b0a06a3f921051ca34a395d34de1834069342a0c820545b9fe8eb9e02898414ff869cd7069f00a35171207e7097e4be9bb2f25e6dc509640de9ac570630462dcdcff3e938b72d639c087f70e69dc0d3e24b9d922a9927097e4be08ffbe979bb14259039b2e0ce3dcdcff7e7af3fc139371d64bd7d8774fe069f11ece2d091e48e0b7e2ede1b340747172a5852c716542d04ec646e0fe41a491c7fefc31f997834f8071a8b8a03f154a92a326b0c2207228040a0703a16b77fd8a8199b0ea7f400606150e07e4b)))))))) (wE 0xc20c5a868c24))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,a4⟩⟩,⟨⟨W,a0⟩,⟨j,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,e2⟩⟩,⟨⟨f3,b9⟩,⟨b1,⟨b3,s2⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,c5⟩⟩,⟨⟨p,V⟩,⟨a3,⟨b8,b4⟩⟩⟩⟩,⟨⟨⟨A,c7⟩,⟨b7,⟨b2,B⟩⟩⟩,⟨⟨J,a8⟩,⟨c8,⟨r,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c6,a2⟩,⟨C,q⟩⟩,⟨⟨K,c0⟩,⟨F,⟨s4,d7⟩⟩⟩⟩,⟨⟨⟨d2,h1⟩,⟨e0,⟨f4,e1⟩⟩⟩,⟨⟨c2,e9⟩,⟨g1,⟨q2,q4⟩⟩⟩⟩⟩,⟨⟨⟨⟨r7,ubT⟩,⟨ubU,ubW⟩⟩,⟨⟨uhH,ucI⟩,⟨ucd,⟨plusbsec72,ubZ⟩⟩⟩⟩,⟨⟨⟨ub0,ubp⟩,⟨pluseq67b17,⟨pluseq67b35,plusmn67103⟩⟩⟩,⟨⟨plusmn67136,plusnsec⟩,⟨plusrJ0,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBr (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (sec:ℤ) (red72:g₁=0\/zd=0) (s72:g₁-g₁%2<=sec)
 (rootLoc:(R-T)%16=0)
 (common67:zqR d g g₁ P)
 (strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1):
 0<=1*k-1*l+1*a+5*d-1*(a%2)+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec:=by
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have nsec:0<=sec:=by clear*-rGG s72;omega
 refine uDwi (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) (rJ:=((g₁)%2)) (sec:=sec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r13;omega
 ·clear*-r13;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r31;omega
 ·clear*-yr0;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-r46 r7 r8;omega
 ·clear*-r38;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 r19 r41 r8;omega
 ·clear*-r18 r19 r42;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-tw;omega
 ·clear*-ext₀;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-nonzero;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ext₀;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex na nb;omega
 ·clear*-eu ex nb;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear*-s72 nsec;omega
 ·clear*-common67;omega
 ·clear*-rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear*-rootLoc s72 r32 r30 r18 r45 na nb;omega
 ·clear*-r18 r30;omega
 ·clear*-r45;omega
 ·clear*-na nb;omega
 ·clear*-na nb;omega
 ·clear*-s72 nsec;omega
 ·clear*-;omega
 ·clear*-red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
section
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
section ProofsCompanionFourU71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
private noncomputable abbrev jD:=ubO.jD
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(wES 0x408a249294)
private abbrev JB:=(wBR 0x8fc21fca3c30eb959c2e414be3e007917e03b8d21ef8708ec828f1d1809e190894e053881e09a7808447b0b7c3)
private abbrev JC:=(wV 0x4f0cbe4712381af2b860f38069f959e132bd470848573239c43339c1f32dc161586ce8cf2)
private abbrev JD:=(jD 526217 0x2eb922fdfd0088719604c0b83)
private abbrev JE:=(wVp 0x4d1833fa4ef149df7625c0d7ac685047852f2f300bca50fde293a5277da4ef393b0c119ef1c132a1767101785feba485f125f152d72)
private abbrev JF:=(wBJ 0xd83cfdc375f786ff3806999b9d5e9b9ee3b8d6169dbc361792bc1a1686fc6629f2)
private abbrev JG:=(wES 0x400a2e5280)
private abbrev JH:=(wES 0x408a529372)
private abbrev JI:=(wJk 0x571e1e5e05bf845ff054f602b23770975e9e71f917747247037461615f4772)
private abbrev JJ:=(wS 0xff12fc117fe0adf786f07bf4c04a652cae19d80ffbce6f9de35c379e67259c3b09215ed22f124c9f72)
private abbrev JK:=(wT 0x25c7c7a9e5f0c20cbff87f026f8c3082978e00d3d95de043ff5fe37c309e70161bc419ace93f2)
private abbrev JL:=(jD 657290 0x4804f92823f4fa018878b381382783)
private abbrev JM:=(WD 57 (wCL 0xbf72ce0c9f0ba500f2d64f215852f8bc00b94d71093f0bf880f1d7e097c22e8e62f167c0f78641f20ec13985b70201e1) (WD 185 JH (WD 54 (WD 52 (wCz 0x978eafbf73b8327c3ae48e16414be3c00e54710ef8237bff98fc13e09b0de8883c447c0bc10e13d12184fc3) (WD 48 (wA4 0x963abfec9f867f8b67617fe6009446477029e7ecf05c2f1d1c48e0b0446ef08852e2) JL)) (wEy 0x25e3abefd7fa275064f876389ef5852f8f003951c477e1f470223f04f8504743c48f817821c7061cde2))))
private abbrev JN:=(wA4 0x7b47e19be20f7f3004a2323b814f11cec9e0b85e3a3891c160882964ef08852e2)
private abbrev JO:=(jD 394375 0x7620441f9043ec5bf1)
private abbrev JP:=(WD 185 JH (WD 23 (wA6 0x69f309e46f1248332dbfadee08de3f007d61f2577c087e64277243d05b3bdc207093c051f10f8bde75785ee1) (wR6 0x69e487fd062f23711402b7a4ee14bdf01eb3c954e043c56c7b2087c9e6f421867014789e21ef813f00f71)))
private abbrev JQ:=(wTA 0x82d116222c88641134400e)
private abbrev JR:=(WD 23 (wAE 0x2d41c7fbff2d3d535c382379f807d63ea1f52d3677f25228d1c385fc29fc85c33bc19d9ebf459e10e1) (wAC 0x2d606be182b7f7fe5a7a4bc297bf01f59f51f52d3677f32c457ce187f853f9170cef06fe7afd1ef810f1))
private abbrev JS:=(WD 64 JR (WD 57 JG (WD 185 JH (WD 23 (wAm 0x225c7c7bfbea51880f31bd52fbf3046f6f01bacdc793ee0e931b66df92976f30eb8507c8cc479e78fe997e1e61) (wCJ 0xebc7c7bdfd43606bf3065f247abbc297de05d6b8e8f811f24623916fc9776cc22bc4df92e233e757d37f80cf1)))))
private abbrev JT:=(wSH 0x2cdc4b7e2e0c1e57805758ae3a0f84dfc087e2e203c6adf9b34f83813f0e9e212c2d7708158c0ac66fe9a4f2)
private abbrev JU:=(jD 669579 0x146ab47114f7d02a09fa0610f8ee02f83)
private abbrev JV:=(jD 669581 0x71aeeff854c7d5ce05c948470b7c0b01e05781)
private abbrev JW:=(WD 47 (jD 665484 0x22a822fb81fe2f5c409043d79e02f0c786) (WD 64 (wHy 0x41c817add15e22f0ddf67c5bea86ae14bec0ab5014f57bba49eecf0118a3ebc7872) (WD 26 (wLY 0x571f1e7f28e85e3c1efcdf485de1dc24fb0159014f2f7e91f72f0a12fe972) (WD 154 (WD 23 (wAE 0xaf09ef5be137e61dcba644970c47c1efe9da3edb7046f0f003a26194d33ef010f7f010f5335b923c05e96f123f3) (wBR 0xaf09efc4f84dfbffd6fc48ff08fae44e18fe57ed1f054f87800e43ff8a03c7de83fa15e3113923c02f24efc2f2021586641)) (WD 23 (wFZ 0x1b6f2ff19bf6afa92e12707bfe69a12094977e08df13002486ae26d634ae08aef9f41446bf08741772a0c242e3) (wCW 0x78fe67e38fe9fc8a9c35d7ce0c7f566d2a0cdb0a5f560152ca8749e0a9ce2c92265ce1410507aa58755c19c1))))))
private abbrev JX:=(jD 668810 0x28357a7dfb7094f28ec5c5838af1)
private abbrev JY:=(WD 194 (wUk 0x25876f7711de7e237f82a7b015925017f3f91f747247017126ef122972) (WD 322 (jD 526217 0xcc77f5d5255f9fa0110e32c1b83) (WD 23 (jD 661387 0x741dfd3d4d953cd560b4106874e0602783) (jD 526220 0x3a0efea6c674957e7a804308eb02605c0881))))
private abbrev JZ:=(WD 53 (wPa 0xe18120e1f59ea4befd828bc297ee02cb5a891cb5a48ba26095f07c115e653e49de185e0) (wAT 0x1c2a809070fbbe820fc14be3002585448f525e3dc02837115c8de4970fc0))
private abbrev Ja:=(wD9 0x4bc7c7a9fb8408422fc3850f0a5e3c01d61c6ef810f427ba98679e02e1be20e66fd27f2)
private abbrev Jb:=(wAD 0x37edb83bff079ce0a9f4c024b24395cd393b8ff93b8ec38967022e36dc8ef8470a37060e1)
private abbrev Jc:=(wYS 0x32655f86c630cc051e)
private abbrev Jd:=(jD 132997 0xfea9dd82c3)
private abbrev Je:=(WD 52 (WD 23 (wZQ 0x7a260dff15cdc48f9f046f98025688ee07f82198fc960b83a1978fc32f05806127820c322ab87c1) (wMf 0x7d11c093f38257c35c9f111ed21c297c700329b10ef041f021cdf88b82782286887387780b803844f816325e213e1)) (WD 23 (wZQ 0xf44c7270cff1691f3e08df3004ad11dc1682198fc960b85237865e0b00c24f0298641bf23383c1) (wGI 0xb744bc7287e2f8257c5da34f0c1f2f005ca9f1157e263e10310bbc90e0ad854211686be190f827c02f08f3c06b63a5f231782fc1)))
private abbrev Jf:=(wA6 0x19f056fb3fdaf1c997e183d7e02facbe4ac7a97d4cbf659fc178cd44679f0dfc277f22385d9e17234d38a61e267f1)
private abbrev Jg:=(WD 52 (WD 18 (wPl 0x1d39e138377fd7638f05df01fff5e083f17c00bc8f3c7fbfc3a704b311970c2707d705eb01c70dc515f7101b0542e04c787010877097fe3) (WD 78 (wDY 0x11f843ea3c0cf4be8a780deec14b9f01e011d47a1e99bc08729e5da10f6a3d9471e4faa94f83c5a78ea89c987b) (WD 23 (jD 935323 0x270f9e60ddf360dc47f9f046f98025e86ee07f82f98fc9e0180e0e865e3f0cdc161a7820c322ab87c1) (jD 934811 0x4e7c03f981277049e6031cdd1f860e602017f4ddc3f810ebf8fe781838e99fb73371669e20c8aab9f1)))) JQ)
private abbrev Jh:=(WD 65 (wTy 0x65d78ff392a82e1c3eaa5fb08a0b517852fcab012a91f9c24aa1c493d41784957e3fce29a8ba0488c7f9c0117f0913b9212bc9dd0e2) (WD 23 (WD 26 (wIe 0xf07fa94407a1b0629e3b91708de1c01d8302be859fc9362e22c57a5705e7bd338171) (WD 154 (wX 0xbe163de09fe9ec407a563093eee08de700d631bbc08fa4c7f999ae1584be8af46fa33c2e1) (wIe 0x178d8f1e0ff52880f4360c53d9708de1c01d833ee047d0b3f926c5c458af4ae9bd338171))) (wAK 0x702be9581af5065fd5884fc297980562377023fa63f9f3285425e8ae05e6de92e161)))
private abbrev Ji:=(wYR 0x78703a66fe8b069e)
private abbrev Jj:=(wAv 0x6c73259508d139c32792c3a1025ff6817be283c24f95c02b487c05bd5fd0067d083da3bd9f16057863646f749c74dc72)
private abbrev Jk:=(jD 133000 0x9ae6a5dd82a180a0)
private abbrev Jl:=(jD 1872790 0xaf8d7c02fcf7f017d6fbb527e17f857f15f010faa3c07f57ff05ed5f357816fb69a6e317f0317c985f51716bde134dc1a1ea6a7b)
private abbrev Jm:=(jD 526219 0x120273b95534762d0186314e14c0f83)
private abbrev Jn:=(wZ8 0x7edc8dc2b7dc45060b50cf81ffa5f083ff01d088e6f2f4410e548e12460086924e63ee4cde10ee125e3)
private abbrev Jo:=(wZ8 0x3f6e46f14be113ee12470a83a99f0c3ff01d088e6f2f4410e548e12460086924e63ee4cde10ee125e3)
private abbrev Jp:=(wBJ 0xf83cffc3f026fb82a78c014f4aee11603ffebf8de179d1c91c1610852c3e1f85bc422972)
private abbrev Jq:=(wBJ 0x77879fd83cfdc3707bf3806999b9d5e9b9ee3b8d6169dbc361792bc1a1686fc6629f2)
private abbrev Jr:=(wBG 0x2325584)
private abbrev Js:=(wUp 0x101c20f84e498bd416a)
private abbrev Jt:=(wGF 0x1d2c7bd9056fce08a0c66abc35fcb0052b512ce0a7bc51d664bc24c10c79f81107de4db929e4cc2)
private abbrev Ju:=(wWb 0x1fe7e7d7c1879184afc1efc3c3564ef0df01ff9dde4bcd09190b8a79219b2631df1232ef0231)
private abbrev Jv:=(wJl 0x27101e3f6d44f64163d83dfb01492bb84b80ff2f7e365e7770a1e1e24f46f4572)
private abbrev Jw:=(wAE 0x50b201ebe0f3f4e1a707bf27009a64caebc285a9ba69c41e43f1d38d4c25e743e1264050b8b56d1a6f2)
private abbrev Jx:=(wIe 0x11d5b031e7c2b7832461e7c380301ff9c33a8fc028ad51891122e3c0fba915238c4195f2)
private abbrev Jy:=(jD 1328278 0x1e915e1a7ec2cff57786bf05e16a60e8b3c087d9cb3a2ef8518ff008e39fc8b7886f0704894fa08f2)
private abbrev Jz:=(wGy 0x11c6ce2b0923cf866e4101be7bb031d4608dd06041008e2f678b810e83f805638af9d5463090838cdc4e24a731473ef5c90da)
private abbrev J0:=(jD 1193367 0x2c70b3f46c7c933c12f816fc15612bfc1efe0f839eefc0ff5f258255882f08de1e127e46fc287885f01561)
private abbrev J1:=(WD 26 (wCo 0x85e6cd2536144193d981479dfc327849f6e03692ed06810b726336651df71e70d61d6166247f463f48af2) (WD 154 J0 (wGK 0x1e78d9f4a99b3a4a6e146033ef2095ece051e77f0a5ede0374979593ee0e810bb931cd9ca3bf57916b875c2ce247fa31fd22be0f21)))
private abbrev J2:=(wVw 0x1eccd78f4eded2e051991)
private abbrev J3:=(wES 0x421a49129a)
private abbrev J4:=(wEM 0x15af28ac153e6d826d80697831b2738f7aa0e17fedb806dad2f92b5facdb0d83074b095110f57013ce124fc4038325785510ab5f2495e2)
private abbrev J5:=(wAf 0x3bc057f7dad60ade2e069f0208de5e01750b92cf852b5874fb807f9a9e0452a2730558a2386b80ac50bc42451e2)
private abbrev J6:=(wAY 0x3bc0e793f55e15bc6069e1046f3806a7ba3bc21e03fcaef323bc5e80859e53f0b8721358d4110b7d2e2)
private abbrev J7:=(wPZ 0x44a06bc63d45c2afc86495cebe1bfc3b00762257e5d43ba705411068d64316b546d4525aab0524f1d11548b32)
private abbrev J8:=(jD 1328025 0x20702dcef862fe3e2c3c12f61e14f83f1e01fddf86fe03f9ff019d77861e5c481bb321e02f923e8c53b866657596ff267a)
private abbrev J9:=(wNJ 0x3f826f3f87df27854f300ac4677045817f1fb8fe48e5470b090c541e1f09bc44562)
private abbrev JAA:=(WD 36 (WD 74 Jk (WD 37 J9 (wBK 0x7e049ef86f07efbc14fc3002b047d813605fdf25e0bc2ba73141c0b0b21349b8491162))) (WD 77 (WD 37 (wV 0x4181af3fea1c2afa1c13fa5c2a78c01420d8ee087021e137ca87143cfc55705848e2304c3309bd162) Jc) J3))
private abbrev JAB:=(jD 938636 0x9060ee7e0ebeb820de00fa45c0234fbe7e9fd99)
private abbrev JAC:=(wVa 0x6091e13f13e197f890fdcefe6d3f0d7efc07d4c3f02be7ce3bf45ff94f0087d1b841848be17c35ff227f985bc8dfe40406fb1021)
private abbrev JAD:=(jD 534411 0xc29e02e2901d5b27bdec8de02e051e)
private abbrev JAE:=(wBg 0xe510130c7fe1f02fa559f47e133fc6edf1191c7e43e3)
private abbrev JAF:=(wK 0x4e930e18fe1875811f997338f0dfe9c04d35c05bf588890af9eb1a1091f7fe0be31e26ce929d2b789770)
private abbrev JAG:=(wEh 0x6405fcabe31c2bf940e7cc7083eb0154521ce1700ff28861188a3531c4631ea08b117d1174b7d10f2)
private abbrev JAH:=(wIY 0x42c167dbce8e0ddfca4073f8881a18af2a0a67c9f3)
private abbrev JAI:=(wBw 0xbcbbca1412d08f845fde1ceabeb23c2afef1b36ef0c501322b1e3183053e3)
private abbrev JAJ:=(wGf 0x18716da2112c042b5957c1274107e117f8700e9f738f862f97c01793571a21efcb84b3230e0957c3eb041647dc652794ee1d3c2)
private abbrev JAK:=(jD 2008216 0x81ff84f565e02be251e719923dfc22f89e193df912bf0dfe4f804f020fdfcebf8c4f2081fa04e18cc47798c67d045fc6ff013d180acd89e21)
private abbrev JAL:=(wCu 0x8edb2eca506c15bf61faa9c367ec6ffbb0d40721fbbc17e3)
private abbrev JAM:=(wTl 0x1ceff6141eb4710a6e117ffeba5fc31fc7c00f27bc61cfbffc43b1bfc32838098e361091c22c390dc11bb84606168b841c2a5b851c1)
private abbrev JAN:=(wCQ 0x20be073cbdfabbfb2e82579241efd26024aa1e6915709dda99d268377a920be32741742c972b138145c74e14538ddc4f5f4dd80ba1)
private abbrev JAO:=(WD 26 (wCV 0x15e6e93184acc163dc08f061eef093ee034980b788dcb66e523b93c2c3e1f127d1be94f2) (WD 154 J0 (wLj 0x4f1b3ec337498c2566d904af7023c3d7b80d26577810f11b96cdca47591587c3e24fa37d29e121)))
private abbrev JAP:=(wPD 0x4b1ddfd62f6a0b1f40c7eee127f80948a46f473b48b9d3c01612f12367844c4ee2)
private abbrev JAQ:=(wE9 0x25f93c67fcd62f689b2095f107bf98025088ee073c473b4d8b212825e211b3c3213b8241)
private abbrev JAR:=(wCz 0x195b587247e12cec2207df2e3652197f00871c835e0b239102387d0c3340446049614619b121824404560)
private abbrev JAS:=(wKu 0x812428a24d184)
private abbrev JAT:=(wA6 0x65819ff1c0f3c98f522f2cb836fa3d397013f05ab2e51880166658cca35f91961b89156041857e3b091f064a8b0)
private abbrev JAU:=(wAL 0x2ef3bc0b7d9042f43f4af025e9b08b09befa4af5d7c0c790e46aaf1ae3bc6c88b09e2dc1d852f3ec9df8e61)
private abbrev JAV:=(WD 75 JAT (WD 25 (jD 1476247 0x11e61907e606f0bacd6d3e41e762be5712da16dbd86d08060a64290787060f0c1e28751013a0527c36b0902e0e281) JAU))
private abbrev JAW:=(wAb 0x32ce8f08bfb5f914826fcbc48f2b2fe72c427063c4cb023c271011caaf05af8b7c0bf169c471e265e0)
private abbrev JAX:=(jD 1611414 0x75b9e58f9cb5fd142c8e3b591be4b892858b32f678e0c1e0b8e1ec615520e4608c614ce0511e0d540b9c252fc19181)
private abbrev JAY:=(wA6 0x3adc07f963c10fa44a5af075e50b8e383a7a5d250b5997819fe38c1e2e39ec659d8d2223194ce14478b0c2e7252fc6461)
private abbrev JAZ:=(WD 25 (WD 75 (wTc 0x21fc2fe01f93f833e6be11fb3f823e3ee037e703eefd09fc1279e27d3fa10f827f221e509cd3ce45c87a11dbfe59c62fd26f8) (wNk 0xe5761d266ad5cc86febba04be5dfc35f93b7dbac0fbdaf210dfa51fe063c1d120a4b948395c086f8f2a22d4d75887312fe316c02ebe21378dd61)) (WD 75 (wTV 0x21f85f807e4fc16f654d7847ecfc11f25e133be84fc1279c4f4fd087827e44390cf33648b21d09bbfcb3198e9378) (wNk 0xdcf61d5e6a29cc81febce03feba94b8786bf2f7e133d9f2103fa4b7e063c6f122e48fc8373c081f8ee6277ccba8853142e323c02ebe24bf8dd61)))
private abbrev JAa:=(wFI 0x8741094f407fd6de1bfdc9fc3609be3e45f58f80c7c38d0c4be48702f88a5e07873125b16dcf6c02df0c31092c736e9c474)
private abbrev JAb:=(wGz 0x12db833e586e03fefb9871f142085bc2cfa3725d75771e063f53907e9d2db0bae264a05d6805a14e6cd8f3047fc107b5e5a4ba4ca6e30)
private abbrev JAc:=(wB2 0x2e04bc8f09dccb011ef3cbc3875d17432c0ffbd13123eae51816015caf6b87e178ae2b894f2874cb8)
private abbrev JAd:=(WD 25 (wIy 0x2ebc057a17c07f99cd23067e41f835f8b81f757c03fdb7e067a7dec0f220fe175e883f448b62e9af94461a98aaf6491b3fba6ade7171) (wJU 0x5d729a5fbd33870edd316093f83e0e9f2be7adbfc93ef180f0a0f8975c283e121d18c588d7c2446035304931858082513c9073c2c5c1))
private abbrev JAe:=(wF6 0x131d4c2c097d0f70aff46c09bc14826f91f230b541fe067d3c730a600aa16be637613b2030aa9723e5609660856578a45c0c93730)
private abbrev JAf:=(wAr 0x32e63a3ba61c07fdac4eb6769c2d79afc197e08bdef6137cbe44c3823f8f8c0e8cb8130e4d3b0d5b1e2e3da706c78463d4d1eedcf0)
private abbrev JAg:=(wIC 0x3cd255e98603fe4c613fcf5731e057c4d9aeef703ef4726184f408bc83c8147ae4f30618d84fee42371f303788f7cd4c5ee18e726170)
private abbrev JAh:=(wCX 0x1966f3398381ffb37d3504df65f029e36d5ef09be5e4307047e4e3031b3932c060e499e19e73523b38d9b827f82a78eba05c2d604770)
private abbrev JAi:=(wES 0x400a311296)
private abbrev JAj:=(WD 25 (wGg 0xeb70dbf759b0f1c79cd47e07ffd3e1fbe107cc581f795e451fd5b7c0c7846401c4f592eb028fc98c61479d8b2493c7d3e0d872c5c66b91f70b161) (wIL 0x8e786dfbacd878d1e7328fc0ffc99fa628387a736137caf2147f4b6f818f08c80389eb25d6028fc8f7b0a3ce629187f1933c109f2c5c66b91f70b161))
private abbrev JAk:=(wBG 0x224d488)
private abbrev JAl:=(WD 25 (wIz 0x2eb3e1e128feaeb69fec7a7c3f7a107cc581f795e428fe96df031f0790073dd6028fc8c630a3cec5920f713fdc0d8703adc71719ae47dc2c5811e70) (wIz 0x2eb3e1e128feaeb69fec933f4c5070f4e6c26f95e428fe96df031f0790073dd6028fc8f7b0a3ce62927271589c109f0473c71719ae47dc2c5811e70))
private abbrev JAm:=(jD 526219 0x38647addb5221c45382f02609c1181)
private abbrev JAn:=(wAv 0x1536bbc5b7163c06ff1e097e4f3a1b863c0ef2d47818f7798067db81de2099d53cf1e25481da529853a2bdf258b0)
private abbrev JAo:=(wBq 0x3bd17704ff953c3bc1abe9e3a439ea3f1de3018fde07784763acf9914089154c1b10b47c4ac60)
private abbrev JAp:=(wOX 0x12b80e7437851f53806f13d61be0a3bfa07dc9f008f0df027ad47c0c713d807063d657295c12b67f561beaa70cbc7fb329c491268fa6358)
private abbrev JAq:=(wFq 0xadc7ba9b703bfcdc06294fef159c19b86b7067f9dc69b8069016e059deb386091c9be285806f090a3a31ce6315160c8c2a7388fbe0)
private abbrev JAr:=(jD 1610909 0x2ebc687b5ed46e039f4b75d4a45f077f97043dbdf0e5c6ff067f4f9b2e04781fe0ef96a3e063fbe60390cbe55f024c4af2dd52872a9c37f16ffc6ea1)
private abbrev JAs:=(WD 156 (wLx 0x367850f99d952ff89eeed9041fc3a0fe1c6f867f8f8877e1870637cc87e83df187a69e1ff8277e24370778db22b6f8c5c50f05dc0d902944) JAr)
private abbrev JAt:=(wCJ 0x3df079e54f57098fe49e173e73ab315ca93c167817f5c57a18f918f2bd06fc44790e3dc6afc4679c1f3)
private abbrev JAu:=(wKV 0x477c36f05efdd6841e6f660b9f2bc720c7b6fe20f055f08071e3be099c183c1c343cd44c5c38e78adf0377073509a3e9)
private abbrev JAv:=(jD 669578 0x31a3ffdf531f575f33c3c8470c9c2704)
private abbrev JAw:=(jD 394375 0x7643ec4bf933c53974)
private abbrev JAx:=(wUo 0x40510186eca092)
private abbrev JAy:=(WD 217 (wLC 0x30ff105e65f820f4b7c367cbc52f6977e03ff46099f7f4cbc04fc3ea21ff0cbf197808bf1c28e72476fccbbf218bc082f19c88aff121fce8cf3) (WD 345 JAv (WD 473 JAw (WD 601 (wUo 0x453916e66ca012) (WD 729 JAx (jD 2012564 0x90a9205fb26041fe6e0fbf502f0b9f29e7e9f60d184494119e3d93096482502e811b70083f893b80549e2166220d384fb7c4f27e4))))))
private abbrev JAz:=(wYS 0x10747180d4731c0920)
private abbrev JA0:=(wCo 0x3b0c53813feee760a3e54fa3be0afea3c20fcf3a708eff7300ff1df60667643a3b2325761609e121b32874c2f3)
private abbrev JA1:=(wKX 0x483c8b86093f4e0139c09f97be12bffe1270c35fc3d048387fcaf4f818fff88ae43f8ca7f2ff820e27f9cf9f11394be5df87de2b8fc921f0)
private abbrev JA2:=(wA6 0x82ec82f03bf89040c143eeae39386cf2b9232a5b781df018a0e482f8147c9020a3a3163f539213c11cea6b23ec47670)
private abbrev JA3:=(jD 1750424 0x1759147d7c4e6c99e193e827e539b09bf15e251f0d04f32dbf841e092b08038ebac0a3e17bd014790c5c3f53c484f811cf28d710fb85d9c0)
private abbrev JA4:=(WD 75 (wV 0x2e025e6f079e43a5797c350459305df39ca63f01ef588a82b913c22239fe478c64992be4770) (wGF 0x28f39d0bd29c0f3f09b782880a98d82efc71d906f15df84c20488c29c05423c77c70c55b933e3))
private abbrev JA5:=(wMX 0x118a4a6a24e)
private abbrev JA6:=(wKu 0x851461249d276)
private abbrev JA7:=(wL6 0xbae7d05410970d3fbafca4cdd5ea099f2be23d15cd5969ccc7f1c0f44183e086d237686fe380fb833b40aee304b0ee0f13a1e0)
private abbrev JA8:=(wBN 0x32e82b8127c1416305bfcbf857f0cfe5f215c6afe04fc5eccb99de4cb80ae10c8456854738af2b48362517850a2c1f27930)
private abbrev JA9:=(wEL 0x54e0bfcb2e177dec2f6a67f812f38584df4f4bd9551e067f5ca060ef22d85ec252b0127c0b5cf79e477f0403aa993fc46c70)
private abbrev JBA:=(wAM 0x65c24bd94e194f9617810f3d784cf2f9d94e194f665f819f7afa05431f265c2ca7065867a8ad847a1e3f9201c10deaa1261447bb0)
private abbrev JBB:=(jD 264329 0x11a4075f42b02e1f0ac1120)
private abbrev JBC:=(wSN 0x87fa911bbcdb50593c8c2f84af9247092470d7f7fc9248e56f3f828c23144f3c3271e2248e012b6271c7365e122c51cc5e2c1d5c2ac7e3)
private abbrev JBD:=(wAr 0x32ea40fa329c087b47c0f5e233cf5e133cbe4653d32fc0c7c7c607471fc194e2cb0cf48291d6c7c7f23e7821bc4fa337936e3)
private abbrev JBE:=(wJR 0xa9fe93fe243e138267d3f3e9cfc89e2856077e2153e2a9c204c745fc28b8254f8ab1036d156b06050ad9f12cd60)
private abbrev JBF:=(WS 14 5 0x1040454118c4a2a04a)
private abbrev JBG:=(wBL 0x43a9a7a49b8adcc209b064f57e19fc7c926357ecefc0cfc3841c89e46be126209019a1fc77fcb9c1ee58722df3)
private abbrev JBH:=(wTs 0x30db75cc37fe5bcfb3ff108c1c36001504138f86c261a5265e12560dc709ad8109c54c60a3b0b22f1327e0)
private abbrev JBI:=(wJY 0x1e187f6bc327e87826fc4a34a04183e8f4)
private abbrev JBJ:=(wTA 0x81b103e287085ba0044012)
private abbrev JBK:=(WD 156 (wFZ 0x20f09dfad1c74f7732b4147f96f7d82e7cbcfcbec172ddcdcb08740e30d07917f801c527013c45fe15708bc4) JBJ)
private abbrev JBL:=(wKV 0x5ae7b720a1fdcdb81c087ef081f7ccf1b73235ff89bc119c409c82d4878414cc381c093c13b405141f0c33dc4e9f8989e0)
private abbrev JBM:=(wa0 0x149f0c1e76fc0df91ef04feecbc1c7efe63b7f1b1ff4175149f423d57999391a93f113fe2403cd6f175a21abe34f8bbcf9415f0)
private abbrev JBN:=(jD 2016151 0x3fbc077f2f83677d6f418e218e0d7cefc02786380ff0c750830b3f4e5f10c707f72063007e699e4d1c797c9ec42795510c5894a287d218d8)
private abbrev JBO:=(wCK 0x261c287ebbca896edb03bdb77041f953cd12c347d3c62a74547a22cfef180c92f701b7909ac2ee4a1857a120b85ac077031c4)
private abbrev JBP:=(jD 264326 0x5f11d40780c1120)
private abbrev JBQ:=(wCX 0x1d80d7d08287e5b8ec2eeaef1137998b859f2f36588ecacbe063e3c6067ef11d84442b27d7315814c2436243626e497f240f0)
private abbrev JBR:=(wBG 0x22cd296)
private abbrev JBS:=(wAM 0x5d5ba8f02098103c22c7987f023fea7097e573bc43a8f55b7818f839006640f9661c20e1a3a3165f538213c11cea6b23ec47670)
private abbrev JBT:=(wAO 0x778307ddc0db43bde7704bfa78cee01cb9ea3f1de3018fde07784763acf9914089154c1b10b47c4ac60)
private abbrev JBU:=(WD 75 (wAf 0x2bb43dc95c27fe5ab2f93f8a3c0c7ebc0e3cbcf0617f01ef8f181a8dc11e1211c8935ce4e19119b92cf940f0) (wAC 0x227bab592310ee25613ff2b5f8a3818fd7038f2e78217e565e063e38c0a8d82389b9f59c9953fa5173))
private abbrev JBV:=(wHg 0x2b602fe1782f7ff6afef953e069f9781c79de9a7c07becf2916756c6568d4f2346190c87f80d70a6200745499320e51570)
private abbrev JBW:=(wAv 0x2065e980e7a1b851f32b91e047b5afcdd3c2cf85c84d565c063c8e3009e3e1598ba602ca0d6586f091826e50d90863)
private abbrev JBX:=(wIK 0xa8ee90e01fd7df099f85ce76f83afdbfadb5505f071dbf421c4edf02beef00bf27806f21c72f110db6d383d4471355c05e20e8a227e6fb)
private abbrev JBY:=(wAM 0x246c287c7fd4cbe03fd29e083f0b9e65f07be7f29fbc1c7afc865f132fc65ff36eb43b4cbe597065c93f09fc757306c2311bdc6e3f3)
private abbrev JBZ:=(wAP 0x69d56a739a68107c5e0f3f2b7a85eb4982ef974f52b1e063c988ca3d8878028839c785398d925939f3)
private abbrev JBa:=(wEM 0xbfdd61f031b6835041fbde04166c16057f7f7d054f838f9de33de1416937e5a1e282e49ee406a0cae0b7e303e09ae090e2c25e10d41)
private abbrev JBb:=(wC9 0x1f56143edff59bc03fd40f04cfc0d7bfe083e76f843f40bc1c7b7e49bc276fc76ff84d7d8ced9bc2a3853733fe3fdc83f842b08523c5c7a9f8bfe1)
private abbrev JBc:=(wCQ 0x155e15fcee0f1ee5b7a7b4bfe16f5c2dd55041fd381fe085e45f071e9f213c3a7454ff09ebc7b69e169894e5aa807f93c35716efc6aa1)
private abbrev JBd:=(wFI 0x197d2abc07fb38dcc1bbe5c32e023e39f0b3ebe9972b2ff13d79ec670cb83fc50a716788f916c1261119888cc7dc91af3)
private abbrev JBe:=(wL1 0xcbc053e5e011dcd14ac645069f97f0e1cbf028f1f880a615b65e4cb912a40ba56e23d9e5e0d9843620b8047f53adaf8)
private abbrev JBf:=(wF6 0x13cc13feb18204f48c2c32611e21e360bdf1841efc83807fc49e063d8b860188059d18708c2336e309e0316387a345bc8e6ad6e73)
private abbrev JBg:=(WD 88 (wLs 0x32837ff2a91cd47f68c0fbe5c756cf97e5eb20d0638d1c2463a309c871c07e03b05a804428223d614604060) (wBN 0x32e129fa76c5f81bf8b81f797cfa73e5f819fbef40a863e667f06585a678b887a367f0a182ee1e280d22509196c62e09eb0))
private abbrev JBh:=(WD 40 (wai 0x175b9ff2dd6c40f871fdbc06bc9974c607de5795ff0ab7dedbe063e0f200e7bac3b781750b6e698ca95859ae14583230fde035c46b9155e4ecf0) (wFm 0x32dc765cb665b0a4193fbc0a7e9c0fbcbca7614aef97c0c7c78c0d1961ef03285dcd4e783e15e0d70a2703b11b9177940f0))
private abbrev JBi:=(wC8 0xb7c183ca9fba73dea701bff7c133d3f3153e1538107dbe60ac06f9aa7054e226ce9478a2e457410c956b0c922c77c95e30)
private abbrev JBj:=(jD 1075089 0x1e74d9e499e6e355ac33361678193afac0af068c0430a5407301cc063009b84)
private abbrev JBk:=(WD 19 (wCQ 0x3be01f80df864107c87f70ff53785fe05ffbf038f3f9887e16f014f1fac7e77f9ade0bf894e50c84a1ee5f119c47ff20c86ee652ff0) (wIx 0x1df01cf0c977e077e43fb87fa37c06f0f7d57f05df3f9887e065f029e3f65fcd3f1efc465f0bf894e50c84a1ee5f119c47ff4b9f886413330))
private abbrev JBl:=(jD 1885082 0xdef2def00ffb3e037cdc4107f6f805fedfe033c4fa203f04be37f838e6febbde1dbe045c13c8c7ce9fd77bc99fc1bdd8dc4721c50ffe2bf15272a7ff1cdf852d2)
private abbrev JBm:=(wL9 0xafc61e3d549f4b9822fc06fd17c107fa6d7d33dd54982ffc07038f36f374d80af8c7ae2fcc0069dfb0211f4c250a2fa4a6c53fe2532e2716045f26d5f0)
private abbrev JBn:=(wQ5 0x3862a7e05e60bbf75d6bafc1bfe7f038f2be6bae043ebcca12c24acebac4a7c6034753c232ca31c40a4449dd225b938870)
private abbrev JBo:=(wYG 0x2363063df6f83be52dc05fa5bf0fb7aac2914d08e184e66177a6f6296e1b3810f4e671818f4f37dbe9b3899070eb50bca9bb7ce5c40c93a7f8a0dc4532)
private abbrev JBp:=(wMf 0x1bb0f1fd4e8dcbc5dc0efe43ae1f23612c61a3e78c43812fa0e9ce1ee125e14c029c908379258447889f0ae05e239e0)
private abbrev JBq:=(wAM 0x145138408bcabe0effb6b6bf991417113b551905df379bb602a5815f0aae326918cb8e454b07689aa7b4849650baab7e518f0)
private abbrev JBr:=(wOP 0x3b20d511f7f0a99545c4820d7fa70e57e71a03b8320e10506743fd03dc2010c50c1320b4784efc0)
private abbrev JBs:=(wGe 0x3d786efe5d3827dd6f84cf97c6cb803b1f2ffc15063e27af8476032c19e915b047a0faf8747c100e086f2a844c284f760)
private abbrev JBt:=(wGv 0x43f6c4653ca43f833e06fc882afcf068f7e59e113f787fc7ebfec21f19e010f14e41612212af13e47e0be2d677bf1221)
private abbrev JBu:=(wAO 0x778307ddc0db42cc13b068fa78cee01cb9ea3f1de3018fde07784763acf9914089154c1b10b47c4ac60)
private abbrev JBv:=(jD 1750424 0x756e143eb03952cf63fbfe7be083ffee9a59e1a3e77c6fee47ebf8b3e0a93e402e4d6b012cf258505ef8383c6346033b095a847dc14a9c0f7c5)
private abbrev JBw:=(wVn 0x7afe2d3d66cfc1079a52b1ff077f17c04fbeb25fd3d7f0cbed7caf5fc22f82567820f287e837cfa7c0d3c28bc269cc69426ebc7f7945f8b4b8bdf931bf89a5044cb0)
private abbrev JBx:=(wJT 0xc5e1a1f07dc08fc930bbb71ff718b2d2f03bf87e032ee0320512507e0cbe57cd0fc10eceb6fc0ef80f141f1d1312a3021f132f298b492f54a5f13161)
private abbrev JBy:=(wDL 0x86fbeb8047e143eca959908fe17fe2e39199ccbf3afe2010d1c6b3063c05921ac386f1123809bca362218440e0)
private abbrev JBz:=(wPl 0x1c1f09df52792cfefc2fbf0b010dede0c10bea983dfc4f16cfe176b9d51e822cf3bc600c65278a1b02931b83244314530582e0b1407a422f41)
private abbrev JB0:=(jD 1602969 0x3f6ea820fdf803bf80afc23df04df87fa06fe0e3ffc67e0297e8fcb7e387fcc69f00bfc31c6aa09bbcf7c215789f88fbf0d5018560)
private abbrev JB1:=(jD 1574298 0x6fa853fa3bc99ff691e107e6e710b50d26868f867951dc06e60f7b3ee7b019d640eeb0301378532cc91e114b305a805444892206709e08123c8b2a0)
private abbrev JB2:=(jD 1882005 0xc778723e44e180d3f015e6bb75ce975f88cfe7057c1aeb90af303096064ac1d758129f0301a0753c048b840290223be122a783)
private abbrev JB3:=(jD 2008729 0x17599c4ac619a59ae2d3e1d52083f843fc058cf15ebff07f852eb30021fc02eb31c87fd8bfc284e261f022c66206e06a90623862bdf0e667c1e0c09adf84ca82)
private abbrev JB4:=(WD 62 JBl (WD 190 JBm (WD 318 (wBN 0x21dcbc7a6ff61c073c9e083f975e5fba6fcc578437824faf81c797cd97022f86f2038e3e8d183564b0849e9278a522fe757d715570) (wII 0x2023ebf9b8b3770160bdf53aea7e047d03605a8127b57c1c793e5cdc15380afbbecfb442ea73713c6065500f87c3321614045163442b8a021))))
private abbrev JB5:=(WD 62 JBo (WD 190 JBp (WD 318 (wHE 0x10ee5e3d87fb0e045f5f03bfcbaf2fd15e24ff98af0b2f0bbe5f365c01f021fb2f2038e3e3af883e14870d59362b2789b22fe7587715570) (wZ2 0xa67e3d55e10c117d5e0efccbbcbd15724365070a9c2ef85ec65821e087ea7210cc8f3abc90f13bc063a5fd857114cba3451c4531))))
private abbrev JB6:=(wAM 0x6bc047fd1a8217b2c04beced55785af179c8cee65f033eaaf2018d1e6b3863e0599c6a686f8123c09be2d718dc88709ac04e70)
private abbrev JB7:=(WD 50 (wPy 0x12bfe4c77fb24f041f9187a191c28c3fa2c37895dfc14e7f460ff4f01f838fa0f8a95fe0230f02bc7820fe2f860ae532381186092f790734124f05da3d0533e1ea91493c5) (wAr 0x672024043f5e1378902e16be2e02ea975e0dffce071e572824117021f32943615094ce145894678784be50faa1ae4da70))
private abbrev JB8:=(wTi 0x11e0eff9979597ea41a223fe17c3907cc6e048fc58f07120f4424781e708de017c0e8887df0937c0)
private abbrev JB9:=(wA6 0x17c3030c7c2d8b033e09041fcbad97e0b7cce929f838f2f9b2e043f1f18556cb1204a090edc253409c5d3244dc4121)
private abbrev JCA:=(wNp 0xe2e233dc327b823f7bf0733318f230313111f3f4)
private abbrev JCB:=(wK 0x2811808791fd46029f1c0efe380ea997870f2e50a08e045e1440471ca8c28c4d4facc0c05ca9dd28394470)
private abbrev JCC:=(WD 75 (wGv 0x21fe9e521fc19f037e44137e1fde78347bf2cf089f814f7ebfec21f19e010f14e41612212af13e47e0be2d677bf12206230) JBt)
private abbrev JCD:=(WD 53 (waj 0x21f521f6a8f3421055fc0e6f0e0b5f1fc781c787fe17f0141e414c687c181c10dc040c7084258c38bf8337030f04870d7b13f304430131e0) JCC)
private abbrev JCE:=(wLF 0x178b8c5e681c0ef2e0e07bd010beec3c03fe17f033cbf885510264441e1a075a058958d015310eb2e8110bb07c65096d77340420ff8)
private abbrev JCF:=(jD 526220 0x724ff647ad2702e23d4888719e04c1384)
private abbrev JCG:=(jD 526222 0x3e9f92f1c630f11e1f03ec8c319070220341081)
private abbrev JCH:=(jD 264328 0xc131a60751c8f0cc0920)
private abbrev JCI:=(wZ 0x6120ad234ffe3ccc260)
private abbrev JCJ:=(wYE 0x18f403fa2de7a3916f01bfb24193a89e19f977545bd289faa0f033ddeb61f4a33a3a3e13c904505d6011cf68cad1c1cd24fe127bafb518934db18)
private abbrev JCK:=(wB7 0x32863836fe5665e03fe383079739d021fca42618e447c23891811aab85af2de0be5a6471c9970)
private abbrev JCL:=(wAJ 0x81cb2863836fe501cf8e0c1e5ce74f97819fca20238e447c2389181191a9daf2960be150ccd92373)
private abbrev JCM:=(WD 19 (wAE 0x32d17e66ee25e0ad0ee9d7c1bff2f837fef038f2f2b7702debec71e81e12f22f83bc42eb9720faf2f947f0) (wGz 0xa1681be6ff62aea179a78fe04ffdfc117ca385c5f0e1e4bcbfec05fc5fad84f641e55de215e005ea6fe219e139e685e48cfc927f0))
private abbrev JCN:=(WD 19 (wII 0x483bbf9da64e2b783250a8ec120e1dbef3e60f8087c2e045eb6f071e879664e05fcc75b3e667c8ec7099391c602dd5a589b70c1ebd1f954e0) (jD 2020505 0x82aefaab326bb9599433c1020ab82efaff822f8dac35abe053ddae0b7e7af2a6bb817f2bfad81e660791055c135dc8c1e0383aaf3e2587866fe0297aac1fcab9e0))
set_option maxRecDepth 19000
private def wdv:=tree85 WD (rL8 [JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JM,JN,JO,JP,JQ,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,JR,Jg,Jh,Ji,Jj,Jk,Jl,Jm,JL,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J1,J2,J3,J4,J5,J6,J7,J8,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,J9,J0,JAO,JAP,JAQ] JA).get (rL8 [(wBG),(wM),(wAj),(wEm),(wBv),(wCi),(wPO),(wIK),(wC3),(wAC),(wAJ),(wBU),(wLv),((fun t=>jD (t%268435456) (t >>> 28))),(wLd),(wGH),(wEY),(wB3),(wNB),(wDi),(wBQ),(wTU),(wXU),(wFa),(wCJ),(wS),(wDZ),(wbz),(wWb),(wGz),(wR4),(wV),(wCK),(wDy),(wLr),(wLn),(wAE),(wC4),(wAY),(wEh),(wU6),(wZo),(wCV),(wAS),(wAP),(wFI),(wWk),(wAG),(wHX),(wCC),(wBV),(wBL),(wEt),(wC5),(wCn),(wFB),(wC8),(wL2),(wWs),(wOH),(wAM),(wJM),(wHC),(wBo),(wCo),(wAn),(wIM),(wFm),(wT),(wFF),(wAi),(wLm),(wBk),(wHI),(wIo),(wIg),(wIG),(wIs),(wPq),(wMY),(wGF),(wKP),(wBr),(wLG),(wHQ),(wTv),(wZM),(wEi),(wCQ),(wPj),(wBJ),(wAV),(wPD),(wMr),(wTr),(wTT),(wGE),(wCI),(wAR),(wCW),(wXT),(wHS),(wXv),(wAF),(wAv),(wCP),(wU4),(wKW),(wJl),(wFq),(wGx),(wDu),(wOa),(wTL),(wGG),(wCj)] (wBG)).get (wBG) 9 7 7
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourU71
section ProofsCompanionFourM71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def wfZ:=tree85 WD (rL8 [JAR,JAS,JAV,JAW,JAX,JAY,JAZ,JAU,JAa,JAb,JAc,JAd,JAe,JAf,JAg,JAh,JAi,JAj,JAk,JAl,JAm,JAn,JAo,JAp,JAq,JAs,JAt,JAu,JAy,JAz,JA0,JA1,JA2,JAT,JA3,JA4,JA5,JA6,JAr,JA7,JA8,JA9,JBA,JBB,JBC,JBD,JBE,JBF,JBG,JBH,JAv,JAw,JAx,JBI,JBK,JBJ,JBL,JBM,JBN,JBO,JBP,JBQ,JBR,JBS,JBT,JBU,JBV,JBW,JBX,JBY,JBZ,JBa,JBb,JBc,JBd,JBe,JBf,JBg,JBh,JBi,JBj,JBk,JBl,JBm,JBn,JBo,JBp,JBq,JBr,JBs,JBt,JBu,JBv,JBw,JBx,JBy,JBz,JB0,JB1,JB2,JB3,JB4,JB5,JB6,JB7,JB8,JB9,JCA,JCB,JCD,JCE,JCC,JCF,JCG,JCH,JCI,JCJ,JCK,JCL,JCM,JCN] JAR).get (rL8 [(wBG),(wYR),(wAJ),(wAf),(wKU),(wAm),(wKz),(wCQ),(wAn),(wFI),(wBN),(wGJ),(wEY),(wAM),(wGy),(wAv),(wGz),(wFa),(wFK),(wVG),(wDz),(wK9),(wEI),(wGi),((fun t=>jD (t%268435456) (t >>> 28))),(wK3),(wIo),(wED),(wC9),(wIz),(wKM),(wIt),(wJT),(wQo),(wTz),(wSP),(wPs),(wR7),(wJO),(wHe),(wVm),(wCX),(wKu),(wCi),(wGu),(wAR),(wIv),(wCL),(wEM),(wKW),(wVw),(wGI),(wLx),(wAr),(wPk),(wKb),(wQy),(wF6),(wE0),(wA2),(wQ6),(wT8),(wIM),(wF4),(wEC),(wEX),(wR2),(wTt),(wJQ),(wVr),(wL7),(wAe),(wCc),(wHX),(wCC),(wAC),(wUo),(wK),(wAX),(wJb),(wL8),(wC8),(wTx),(wKV),(wX8),(wBL),(wHk),(wGN),(wEz),(wIx),(wNm),(wMr),(wDb),(wLy),(wEh),(wAO),(wa6),(wKY),(wVq),(wEZ),(wES),(wOB),(wL5),(wCo),(wL6),(wGg),(wMq),(wEn),(wYN),(wA6),(wNh),(wFB),(wIE),(wC6),(wJV),(wHJ),(wKa),(wDK),(wMb),(wEm),(wCe),(wOQ),(wLE),(wMB),(wKX),(wIK),(wMm),(wA1),(wFH),(wEL),(wBr),(wTw),(wT1),(wL1),(wSK),(wPi),(waj),(wSB),(wBm),(wIy),(wKZ),(wBB),(wPl),(wHE),(wCB),(wF5),(wIL),(wAG),(wHj),(wCW),(wSL),(wPm),(wAs),(wKp),(wOL),(wAA),(wCy),(wFq),(wD8),(wY7),(wMa),(wAN),(wYL),(wav),(wOX),(wFn),(wTk),(wHI),(wBR),(wEx),(wL3),(wET),(wJK),(wJU),(wCS),(wIC),(wDy),(wIG),(wID),(WS 14 5),(wDu),(wQh),(wI0),(wNj),(wD0),(wYF),(wPj),(wPn),(wPw),(wHh),(was),(wTr),(wAE),(wFh),(wGK),(wQk),(wXr),(wGM),(wTo),(wIw),(wEN),(wSQ),(wAH),(wS),(wMA),(wGb),(wLh),(wL4),(wPy),(wDE),(wT),(wAI),(wJ3),(wOd),(wAD),(wAj),(wEy),(wYS),(wPY),(wM),(wBk),(wGx),(wSO),(wGe),(wB3),(wCd),(wCz),(wIF),(wBH),(wQf),(wai),(wah),(wXz),(wCx)] (wBG)).get (wBG) 10 7 8
set_option maxHeartbeats 140000000 in
private theorem uDwT {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG restM restX restD:ℤ}
 (w:0<= i)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (q0:0<= s)
 (f:0<= yy)
 (g6:wdS g yy)
 (J:0<= -l+2*s-o)
 (a8:0<= -d+o-z+i)
 (u:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (b1:wdg T π₀)
 (S:bZN a i m π₀ e)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (f6:bZd b m k i)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (Q:wdS xr yr)
 (b2:zMB l o yy R T g)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (p6:0<= rA)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (e6:bZH z)
 (d9:bZH i)
 (c5:zh4 rA)
 (g0:qvx R T rA)
 (n4:zxh k z xr)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (h9:zMr k z R T)
 (c8:0<= -R+T+3*rA\/0<= -8+R-T-3*rA)
 (k3:Vbl yy g yr)
 (old62:zAS k l s a d o z i b yy R H v)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (uAjx:0<= -(xr)+(4)\/0<= (xr)-(8))
 (uCrh:jfb g yy)
 (ud9:0<= 1+o)
 (uAHE:bZMY g yy restG)
 (uoX:0<= -(xr+uu-restM+(-2)*(xr))+(-8)\/0<= (xr+uu-restM+(-2)*(xr))-(0))
 (ucp:wxH e o d g)
 (uAj1:zBy xr uu restM yr)
 (uhM:zBy xr uu restM zz)
 (uCrk:0<= -(xr+uu-restM+(-2)*(g-yy))+(0)\/0<= (xr+uu-restM+(-2)*(g-yy))-(8))
 (uAj3:0<= -(restM+rA-restD)+(0)\/0<= (restM+rA-restD)-(8))
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (uj6:bZZ d)
 (pluscongrestM3:0<= restM-(xr+uu)+(0)\/0<= (xr+uu)-restM-(8))
 (pluscongrestM4:0<= restM-(xr+uu)+(8)\/0<= (xr+uu)-restM-(16))
 (ub0:0<= (-16)-(R-T-rA)\/0<= (R-T-rA)-(-8))
 (plushirestD:0<= 4-restD)
 (plushirestG:0<= 4-restG)
 (plushirestM:0<= 4-restM)
 (plushirestX:0<= 4-restX)
 (pluslorestD:0<= restD)
 (pluslorestM:0<= restM)
 (plusmixA:0<= 4*fee+restM\/0<= 4*fee-zz+yr+rA)
 (plusmixB:0<= 4*fee+restX+yr\/0<= 4*fee-zz+yr+restG)
 (plusmixD:0<= 4*fee+restD\/0<= 4*fee-uu+yr+rA)
 (ub1:0<= b-2\/0<= -b\/0<= a-2\/0<= -a\/0<= k+1\/0<= -k-3\/0<= R):
 0<=9*k-3*l-1*s+2*d+1*o+1*z+39*i-17*b-3*R+18*H+3*v+17*fee:=by
 by_contra! bad62
 exact IntSum67.M71.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf rA) (.leaf fee))) (.branch 26 (.branch 25 (.leaf restG) (.leaf restM)) (.branch 27 (.leaf restX) (.leaf restD))))))
  jFAh
  (WD 89 (wBG 0x21291b2) (WD 72 (WD 53 (WD 57 (wYR 0x20dd79851a050388) (WD 77 (wfZ 0x5604c32e05fe33e163b29e329c09761785ae5f009eca7acbf033eb681518fa65c594e19633d008f5b11e8e5c729e100e10df54298523dd81a83b85032c0b7cb6c2d791fa11f812f767e50f097e5e923f565f033ed7e40638f265848fc7741668d71e587d1c123c137d4dc90e240f01982388411d96ee983cf979d23e025ed765b4250f097e2f4c7ca65f033e83100c68f232c31f0b740b3435cb0df02478137d46e4438881e03206f15c2583b655903c6530f386df2134213025e3979e426f612fcba484d4cbc0c7a31811a326509098b105946b2c3781238137a9b24318c419c659681e8658437f5e952418f825fc5e7b2ff0061a3c4658701011e208c3478710e1f581b703be09ac31b89170c5a0be8780a7c3c1d3d16187f2458097c7dd7704bf1fa51603fe9320b42bf243c28b08cc07540ac2c51b9f85cc1572b24887648d60320570ecd070c7f969185a263c0d06047d1ffcc5f097e5e6cb1263d4cbe063d1c6063473263c23c3668d72c37c091e04df5372438881e03304f06435041fcb01bf61758f6263896784bf2f365a197c0cfc7880c71e83a70b339a93e9c66c091e09be3ae33724385ac09ce03004700996111f1f247ca98fc6bb2da128784bf17a131e11f2997c0cfa0c4031a3c8cb0c7c2dd02cd0d71c37c891e04df51b910e220780cc0fc2659c27fcca87d92c328f85af85d3612e5f041283420533ec435408c2391fdc0ab029ca4122b44dd009e0dc4b05040e08bfa4147d9511e4f5012f47fe287097e2e9f52997819f2932011a39a3c342059435961bc091c09bd46c886316c17876103df0f064fb2c89189ef4abe621c140f097f1793ef1597f08f0c06548c13d80711082194c589f04fc0b382c50c6e263c318813903c3a7e5b72d89bd4ed88cc78c12fcbd3965cbe063e3c606c4360e24411a98f6b8f1813f82cf1c519b918f98b007d60c5f9505c39797d012fa6e8e097e5d3f407bd494984e98b85180baab8fb82b82395d9227271c04e02e1d) (WD 71 (wfZ 0x5604c19702ff19f0bbd94e194e047b0bc2d72f804f653d65f819f5b40a8c7d32e2ca70cb19e8047ad88f478fe900e10df54298523dd819c4b85065a2b1024f5b417fd1f07a2023fd9ba8704bf0bd28f972f019fd7c4018c8f2196147c26e80b341ae386f948e09bca1b9087140e01a047e5a286109f1f0131c08fb5d96d0943c25f8bd31f2997c0cfa0c4031a3c8cb0c7c2dd02cd0d71c37c891e04df51b910e220780c81bc2659c27fccadb081f718f85af85d3612e5f041283420533ec435408c2390fdc4ab029ca4122b44dd009e0dc285a1c127ea9051f5d6ddfe07abc08fc17fc93384bf15e9dfe55b7c0cfa57e601c483cd04c32640a3d0c5c7ea79213e08e7a8d721f7176700dc21c5f83b7b2db67056c047daec6586fe097e2f4d9cacbe063d1e50ca13615f80e282984d2189f2b582ce53e92922e0805d0fe0b) (WD 40 (WD 66 (wfZ 0x130ac09ccb00ef1e03fdaf864ed7c0cf2904de5e91e6d7f65f033f2d09c63d32c23c9c411c02bd78b5f5be17eb4e8e3d32f02e0b716197010f2f033f1f050f9701aecb04ce5f4979e5da7fc0cfcb88ad18ec6706588c4d3a92f113a15c0be29d35ba5f7a78f0300af0ec278320c84b054a4103c98e35c731e1c3d1d24c607ff5c8661d76858ca45462770bf817c3663e324738a9812bc04d14e25823944470797e245f171394fc708340c7224413908b402903640b50304261609100ef802209f068240a13) (WD 86 (wfZ 0x130244f06809c0c9879ca3f025e7fb24cfd31410beeb02df5a1c26f95e48cd4b6f818f83c803a0a3f2499c28f398a461fc64cf0427c11cf1c5c66b91f70b160479c0741cec39d47c0979fd9e9e143eea05bf36fcc503ef2b9232ab6f031f07200d0a3e4f4e1473b14924e3e9e0d860eb638b19ac8fb0b1411e60358df14e127f03f85df90e0b7ed00a79a7e0e3ef116527f8984d289f2042489706632c04862b924f124e01406b8960641d8665ce0a0e1f7569b404fd32b83ba2e5a581c795d26d2db7818f8390068838d063388e2e8258527c0a22359205c62e117c2ba3076fccb2b2f08834c54047f0b8920de23c5343c60d1071848c0f211b00b818c190624f61376009c33c191058217dad69a76dad01fe13609bccdc027ed6ad9ef031d01504dc96840378079905948592bf8b1b82e38c1f9ca7a67af282e0df3c00e61cb0e231c6f076f24a6d81cc45cc0ff85371c728df038f44e922e6afb3c0c7ab120a713c5286f183739c71623242f045f0900f18ee1ade48a9e271c0b1bc07417e11) (wfZ 0x3b02609c1b83409e15c4d12c220c4489a49d276a4401a55c8a411300c836435d19091fb2da6a5af03bfcb5b2f815f4b61e826f97910c396045e962031c7950c2a226f31aa09c3ae34ff26b0d83944f80c653c7a391a8b01889606415088a44a2113c190dc2585a0c8e5783cefd4127943f7cafd30ef0dbdafa30ef8c3bc1272be250fe1caf5cad5139bf52326272bc7371e1e1ebc51ffbefe9c4fcfeb086ce06e28e65c06b9ec1afc7cf2fc18f7581f72f814f56f81518fa65ca12013dd691b03d8a6c19e2a665822a14cfb2eb089b02d93f0645121f886f7f017ec2e077b9c0fb9fc03ffff819ee7ec1e57f443f50f1c29df4dce46f141f5270bb8cf59d38547d52f2e711809b84e0dc1a04f0ae268961106209245208980641b1457a8123b939ad4107e32eb65facb31ea82be0e3ebc48608cb822fcb0818623e5860d10b78cd484e08d78d3fc945e1d604bb806625e3d1c8d4580c44b0b45225108ae13c0c84c73a9f0d3f54c7028f2c20e1e1bc1d5c04fedb81c791f253f53c7e063d4f882f840f9e63829f8531888588418cb08815896393058d3f92f9f1586057dc07c24e3d9ee475c51d7d1ecf133e414059ff74b95447838f73e4475f5a87c0c791d721f2102e73d9e08ebc7d985a58f5d8f4b889594b1853eb9e0b2672f1d2e0b02e03f91f064bf394bf3a84f6824ff0df4c087284b77059f1f5c7ecc37c1843c1437c25f9c12fcc4a7b41118c123dc0953c01efc0a08f8072704aef097fbe0cf6c043738003dad30420c71253c82ba8929c397e4b8137820b9fc40fbd13c80aea8a5f033f92e3083167790929c015c3252102b3bf888e0c6468e13aa0c9909ddf8efd85b8c4fe21a49b259b702108b89e06425b739bab86e1854539a5b69e701ff2ea0e3e5efc09f970f071e67c840fe92df818f0de222e447e4dce0207e2dcc477cc5d4414c485c623c175d125fc575847b20f0fc2fc8d7b9816f64137b3f047c97813e6bc1c77d09f824f389e9fa10f04fc887219e66c91643a1377fa45f3982d702f10f12c72b37490ddf0ab57351ed3ba123e4edf57594bbf838f35e421bf4a3fc0c781d110522e5272b010df172a216a65d620e622fe30b60bae884de2bac23b10743f8bf935f7383dfcfe08f9f701bf3ab5f071dfa27f049e789f4fe887c27f243ca139a79c8b90f4476ffa7ef39c2d7817c7f89c06463b803fbff034eada083d21c0bf96bf813e721e0e39ffa5ff8a438047757f033f1dcc49caffd31dc2ffc61fc957d95b48dfc6d3c39bc821c4adbdce3a57b79adb04547003d8736470c7bcf783b7a605ffbb6729ce0e3cf25e14d0ef819fbc618af25e0bc3088334e2343582b106127ce3246e33812f01647b84c533c277cb803f7af87ebd7eb86de5f6cb93f5eb2fc0c71da8545c6cfd70cb19e8047ad88f4f8fe100e10df54298523dd81844b8321f8e08798a083eeb007eb8b84bdea5ee07ffea2e9b84be57b5d6497bd5b7c0cf83cc07283d92f72f2851e00fcc56f53c213e11cf38b99ae8fb8b1608f3801aa39b20863b6dc31fdd674bdc0ed753b5c0ffee21645f18b03ef2bcd7588ed755b7c0cfc1e301c50798ed715841479d8b361de06c381d6e38b8cd723ee162c08f380f23bc1a5d))) (wfZ 0x5804e196a167824f2b18287c38fa3fc2d7979059f465f033ea972031c7966c44430b346b961be048f026fa9b921c440f0170bb89606487eafc2e1e047c3c043cddc860c7e53fad6099e7e4bf543fe0fb12fda7cc9e0870948e5468673703384d2e1ebc61c22f04743eaf85c3811f0e021e6c1cbca7e936c303ef3e4bea87f83d897da79938218528dc8e19cd81984c1c34f1861160b7887eafc093cdc173e1fc0afa7b56c133cfc97e02fe3ec2bf69f327821c26239d210fb1b819c33a31f23b792df80b40bc270b3824e62e143c277ca045d1fc2d72e82cf32a997819e8fe809c75167450e2c8047d6b0de091c137d3690c881c0b459c13032115a80f7880773a9bc1d721822e700de6f099ce84f843aaf033ce2545a93e1d8eaf3187ce695f2f04b814cafdd0ba4f5d2883fa2a71371a6bcd9ef938431e215315d7b2dc099090c298f103869e15f8316009f876c25df0678064e000a3b4c8cc31c1939d2478e35040ff2d1638da3275ee0bc27384cb0b97d9c704060e3c2f3832107220cd4413815a619b84b3e0b5809ce000a434c0cc31c4be093efc13fc87c117f7b68db0e5df038f3f212fa10fac3fe0fb3bcd3e525f3451c48e1d05e133331f23678c381b3c06008e11))))) (WD 66 (WD 19 JAS (WD 77 (wfZ 0x450501581c094bf7b59e7a416be1dc40ee2cc3067fa2f2261801dc593df92ce281b0347884a5c21dc094a103b1d2478ce0f8ab681d2454960c290a84f89391807537f96850ee5620b5f47ca7a3a7b305df85e22ce1bd1cd97b28ff1006191e219602ce1442016641ae1c37c52381378a1b8843850380339b7118499810f81b20e0a3f754104e988e19fcae48c8d88ecb6f031f03200c4032499c0a3e747462c7ea724278239d4d647d88ece0321af0e00c857038270a9e313e54f10933bcf4f3aa414be621cf833fd3c72700f9cd51f8ef180c5ef049c09f084c5a914c7c5520768aa60ce857be1a901b7c0361a78e7089f2a78acfb0a9dec56e2390adfc570cff09f22cf8fbfcd51f81df08639001ca54e059f122580b3cc47212571f7f8912c09a650a70a19908e4099a0018059b208638a9c08f84b3bc03fd3c187cc473e04bf51e107d3ce4e03e703ffde6032f7849c13e2133aa7998f95483b4aa619d15ef92c580c811c4b03832951ca36e52a845e0eff960439bde0e586fe04bfa8f083f4f1b2c04701fc0ef7bbc60310cbc55e02484ae3aeb9d0c55306fc2dff18d067cc25d9c70a0f13e6d062b08a0050cb8ac175a0933bf13833fe0994827e539b09bf15e251f0d04f32dbf841e092b08038ebac0a3e17bd014790c5c3f53c484f811cf28d710fb85d9c001ab5981dc63a4cdf8982f7d7522092904f95a184df8ae22321a09ccb6fc20e0c161006451e124cc0a390c587ea71213c08e728d621f6176600cc63c460ac1759e9cdc0c4f0cff209ce4c84827867f95e2147e3413ccb6fe20f052b08071ed0f0147e183c1a3c8c5c3f53c484f811cf29ae23ee11d9e01c0c39686043cc4e17beea8209bc1c48270cfe572464682765b7818f838482e4033da1c0a3e3070d1d18b1fa9c909e08e753591f623b380d21bc260701582a7f4bbf11182efd16122c1abe9f25162d47f0d3180e042c42a78516077c2198eab71953c535037a2a9c1a08581f12c2c03117f2c9d8426050789f36035582d100203c503c31c5615308dfb71548434b1e037f1e097c9e011f1e1b75a8f031cc6c03045b6dc1de413007ea9ef1e4a9076a94c53a57be962c0c22bcaa27) (WD 55 (wfZ 0x5604ebae05debaf864f5d7e9a0f0b9e57d0bafb5bf03cd6063eeb850784119eeb8d758341aa7d85a872488c2f2924cb12ea2406401ab4951a86388a5d782ebbd75c3efee45ee9a133e2be45d752df83937441e10233aeb8175c45d6050d527d8464c4c4a02f927bc845d467a6301805961a8639c42709ef0a1e10fdbe5bea78785cf3e74e0be0be610f817fbe486b27b81e1cc49697c25b7136213f8049c84963ad715e2e23a0c271c450bae3eeba190ef2eb9e8d6cf51cc267e57c7b9f0196fb375c020f0219c45d70575c06a515f9c25bf0071c2639e0aeb04f7c200d5b4a8d631c461b4d20d) (WD 38 (wfZ 0x5605009c1c1ece813d4305de27866fdcf104f2b1ffcb4e097227f621ece013c1f64109c852bc2458263f888bf012ee5d0c185c2fffc506380663febad147c093d39b0933c327ef0f2d7385df15e4a3e3de1d96df033f05f9807120f22eb051f17bd028f43171fa9e484f8239ea35c87dc5d9c0381f7c90c07006a0cc58112004cf784e44aeb46a380bff278467ef0822b78351f097e15e4d4755b780c79078654c400e72eb06a38af44051e83171bd4f284f04739435c83ee276700dc79c4505009c0c84608e12c1d05a5e6e6806d58562f8dd8b80a7d9e079e5d7ef360dbeafa79b2db7e063c83f403ce6d823b21a6320c683fb12e071c4c5892ef4ddfcc6b3bf275cdcd807f9267ea4e0a3fd35aec4a527de0f82ff9b74149f07625725e067c8ad981315272b9b22cb3fbb1b03125f03db2a9074a6ee6369d742a04571f44b038329e4c25d3a84ea3d7c4cd933850faea9a09f2b4309bf15c44643413996df841c182c200c8a3c24998147218b0fd4e2427811ce51ac43ec2ecc0198c78d4602ffc9c17bcba816ffab0456e0d4784bf0ae4a5aab6e031e41c387c400d1a8c5a8c051d062c6f5394270473286b20fb13b300d073caa23) (WD 86 (wfZ 0x450960a013819038270230e68687dfda41dd03720dc41042fbab4da583833f95d10701b4b6de063cda4018932441f0838c024208482562728b82c654e74c27120846d44e2b8fa9946fe13beb2b861ba644c145e6311609dddb1bc10beedd3af7c33fc6f89dcc3af7ccd1fe117840dca595c49dd82858d1bc5abfc59dc0dce2b77078f811bc51f10f9e4ba750ec1392a42f1728936e19170487c39de655af404504cfcb8f61e681150c0c3179408704d43e50e3c2a6f127f86292171039519f1ce11f09ffcad1afc8a1c26fcb8f04732fc470c0928c21f7059235870de2247013794d890c314d0388e4285009c231022b865f35c093c82c0b1c2dfe5fc2bf867fbe4ae38af027ebc04fc77d0cbc2b84c855a151ce2bc8b4c0d8d578442cb07c9e4c06241e613a87609c9550b13a6c2afb43dfde50b14e2fc443404ab04cfc979d17e2907811d62e858237a00178a6fe08678139e1a17848cfc249fc001ab6951a86388cf8e708f84ffe528cbde6bf228709bf2e3c1020fc70c0928c21f7059235870de2247013794d890c220700ac81c272444638a306e8c2f7d0998176fd3764267c3e77fa6f82edc27f5880a53f1460426425db8415f42d823dff4052d851170261a51c949ec889d5d000e02cb0ea31c381651a2b) (wfZ 0x3a314580681181382809660a84baca28fef9d9b267864fac4f94e6c26fcaf10a3f1ac4e65b7f027880384df8b19847bd828f23170fd4f1213e0473ca6b88fb84767806b3fe65d4cb338fc087b47c0f5e233d5be133cbe47ebd32fc0c7c7ca15371fc194e2cb0cf515b08f43c7f2403821bd5424c288f760329af0a0d83390bae3984a84f84afbe0ee0d7f3c97c577f2d82189386478bb02108f1cff38e2ae0be157e243c0292572f86645d73810fc9f095ff8237f5209bf793f15dfcec1188278cb7113e010c4f1cff39c5b83f0abf121e015527c83d03e115e443bcae56a7c2cfa1e407c6443b317e063dc3116ab231c241081e8f3c21b86d702ae1a5c11d967b24b7e48eb80c891c4b0681142302705060a256a140a9e0fc2be6aca039f560bfede122b3d7067f4f46b81bcb53f84ece33638f5c4de04311b9d47d9141025270ce8b3fcc5e47ebd09c910e0b9118b50ecb10a02195aa9528ede53dd79e85048b9d0241c7e573c2cfcdf9ed7fda15ca91e676f09db844f47b4e092f0707850cc09262a0572462f18be8dc4505009ca13a87609c953d14043e6a804f2f3ba68361a7bb57822e856059961339cba66a811fac760df5f450cd5169b24c7007e5fff379c459c097d51dd29e7d16ff81c5179190230e1679b0430cbc79d39223f9a5c2609101038e088c0c6bc05908d6070de0891c01378536090c0881c000b3bca8be31c272444627553820fd773f82d7d4f97786a408a0d5e9e9ef012f275b99d4cdde0ef11b9d47d9141025270ce8b3fc97cc05605e39)))))) (WD 55 (wfZ 0x56038270dd11454845fa1e0877a1c3efe8e173e1f221d49f014742f4a1c087110c0e719cc011293c227120404127b4221157c80240b2e300c709cd53890fe083ebe0fbcb57035e1ff083cff01ceaf806737d99f421fd43e36a9d6a84ff937c487f51384ee35a92abe5073353d8c0a9c4509a0a00e1b223c093e47828ff2f363f43536b2fe107e5f8e2f831fbd1f8a2b8e4786f8871c896782ab889f80a7831c8489f091e1a57c63129f09c7f6bca66fa9c287ffb7b4b39b96137e779f69f6926534e09565ff613d4c1d186208d7f836f70b29c0eef030bc42083ab90b3803318fc373f0dc17bf86ef36fb72438086cc267cb7cfadf02603e70dc044f041bc8c370b0dc0b6d2affc4ca30164c495ce13d70cf5c31994b872a2d7648c6905ef08504d3815f559c2e780e79a4083c1708a2410cf23868b010d668e9aa3194be0fd8137123a1d57d208f4189479b2564eca595b227ed227f5167ce505ef8212134aa8a0c2e7c038147c0b8333440863021094580458d136c0f2602a30e6982c1443c0612e86288de41a543b4441ff014fb5fa9903504f095047029e100311e282718ecdf347fc1efeb8570dbfff39e58d11f4a3de408d3fa1f127f860ddf86e21f0a870b9f1e84bf5af661850c030e3a20250ccb853885c01e0987210f13df20a09dc27354461b443026349b2564eca595b2318915f560d9f95b1c51dac5c11fd7038f2e77218e565e063e38c0a8d823848bc633930ac315860b9c5879107416937b4514e45b99b280480e4cecd64d4f12bf2dbdc17bca9810fe6d2ee08fc97838f4e7346083fb941a1383988089f9117b9f09d312a6087c598ecb98b497ea7f7bf177e1257ecca70b9e9f9d3ff1efcb51f818fefcc079d0df0efc3d08f29230bec8b822709a2095c2a6f89ce33fbcc6248e33) (WD 59 (WD 70 (WD 67 (wfZ 0x571187814f230f0f3fd8612cb15fb9d71c183d07d3d865893f031f8be126310179efbc3d8605df0a4a90cfc66c8eb69e06b70523848d40f12250f236f792c6f80fcb7c3808a0a00c813096158fef5218d812fe5f06ff0c70863835f9dfa431cafade067c31ca1060b3f272f8431c0fee206339a6789a38797c4f6209e52a21858945143e6382d70d80e09c26bc687cbec0a7cfdab374d4a45f077e4af027b7be18b88ee0d1e9f312bcbbe5a8f818fef980e422f963c12b13bcb354a1ca64f17f8bbfe33508e6b3ddbfdc938314d76a3b03bff70189b3c13a053fa8e107e9c6ee14f7bb8c0447611d01d84c474d662603514b585f85cbc62eac70704e0c438d0f330c117cc6ec04a46f83bf263fb5f0fbead7c94382dfa3e6263c07f0ebe594fc0c7ebe403cc7bf97be02cc4558c130e02307ca779b9f1da7e3808406a92708418f7c7f3c5c4fd8933f1e70c502719f04f03f045020140f1a170c75e045f854fc0efe43baf0772af123661f083f3c621c03837bd78608e6f8b70090891d570862963661d0e31552b8ac7495cf65a9b703bfe5c03294fef143c185945f060f9dc6cb8061061ef59c3048e42f142c04d84851d18e7318a8b06461539c47df00ceafdcae15e967060f252fd49c58d43294e44bc307a2f312970b661a4e593de063f47980d9cadb868f10c73a5a73225e503c17aca92c31bc553fc934b80deadf2dcf5c6b449edd5b94f70bbe5e6cb13d75cbe067e3c84e18f1ab727ae28e0475578daf86f82fcb4e471e4cbc05955e1d) (wfZ 0x570961101b0c443c76790fb6bf043ec981786d79f00ff87f8bd6bd843ca18849ef84d88386182585285284b9267989e97c9386cf21fb6cf821fb4e0ce1b5efc03fe1ff2baf3b087c843c899c67c5b8c73c3f8a980482e85b9267cc5467eb269ac902c983dfd649499391b270b7f29e7e0f023efd1f70407967fc07fe53f712978097c19260c930292f08ff0fa78630b3720b95f027c59c0e57c067287f0d3f95fe0b380572cf060ed7e051ca1fe933b19dfacef216731b5350ff22f65cae0aae0f3e131e4a425bee9df9e9a57c00f61cc0fc31c280320d0130380ac2a7c9165177de8b0446197f4f888b2aa3f8238c07032e2153c08b06a610cc755b8ca9e29a81bd154e0d042c0f89616017cbf8ef5778d8d7de17704ff2a7d6306df4f4b196a3c0c7f7980cdde43b3acfb228224aa61b1168f92b180a2c7d5a098330883101c056225e04bf1ea27fe8badebd20a1eb307cf08be98f0acd127be081f80ffb398360149e844bc31e112964c73a5a73225e7db2849712f8aa7f980e4a4c0ec31c6dabbc8ac75ca0a1eee0db02ff6304bf4f33ba2a3c0c7f7980cdb610911d9d67d9141125530d88b47cc5363ee46ff929e5302c6f22eab3ec5704c094000c0f18140c70704e0563fc2bfc706dfa694268e0a9ea84e7c527c1dfef38b06d01ffde097f3c6bc22c577f61893864788b00908f15f3d705f0abf0be080932ce0da31c7f0afe3080f8b46153d4dcf293c1dfdc096a43101ff9825f9cd7124aef031ed10485191cc22395e01feb0bc55f17845e65e208f0b1e2ecfa39c2e2475cedd044a603e0efc94bc0878bb381ff370f097f17cc4a5f11eff82e3f639c414d05d9e91dc083cd0446281e833c24fcba1c719fe3044203d6934450c72b080fcf3d53abba98c0efe54dc241b254f52c9351c20fd38c54c425e123010368659c42434e3ae330919483742dbe317d63a005188933014c9c4b3e4380ac74edabbc03ff94143ddc1b6aa8f049ec6097e9e677021fef3019b6c21223b3acfb228224aa61b1168f92b180aac7e335a755536bc0eff6d65db5f2466947d613dda3cb6097f2af1adad551f31eec400f04bbc3466e436d0467c79df0505cc23f0f6af8a03f806f62e258330381104e0c4124ff0aff38407f2690e0d80a7aa677c107e43c0a54c09fe4f838fbc498243a1dfc09e2190b0660dc278bf3ee0fc2afc3f04049566c6818f49858f1ed2ef02bf06bf033f7c107c87c18789f812f2cf071efc83c243f10ff829f65da3c2dc31cd7c621ec4c2d479c6d7e37c2338672096a6fcc09d80cbb85bf90ff05a956b50c64c3fe82a3c1c7dfe310ff5123d6b72ed61cdc2418e2ab878e308c35d828b0e81f18c8c3df2abdb4421c11ec173e41deb83bf22cd2acda82b6f2362f071f7be27ef0483bebf5cb78e28f316cd83fbc42ae3c1b04555cc7cc52361c8438973fc03ab0712c2b07f6526be74d5a4d4187e9a94638c6cb859f9de7bf5f8b3c602c563c266424d4729dc72b84b3811983da83da827d823d855b78c663fe1c158ceee5779f660a1f77036c1efe9e33b80c63d47e3bc60319dc13b08ec759f32281122a98362168f8c525fef51a301aff3a0a1e5f9eef5fa1a35149f621be167d6798bf3821f21bec0dc8d1c6344468cebd5cf8380c786028316958386808b92f92f6b01b8eb8707084c5686812c0e09c6d8d0f58c0af9fe057ddc143c87061f360d60fbde621e21f8d8ceb13c07fdc2930d72b184270944f798a4bdc130ffb0a1fc1fe3f6634ff00138b18ca1d9fd975e87667d8ef30a77caf862ebc8bafccd1c59ae2cecf134f0143848e4094e0e970c218579c1ba7e180d534c8f631cffa0a1f07fbe9f6a19e1e3c173eeb8187aebf829cbd9c0e3caf934f86eba2ebfc68eb1aedd3e25d6050e4472114e352e608653ce374fcc6e3ef49f53f780afebbb050f90fc187e9c987f886a60fbefe310fea8e589bdf760a98c35318388e2066826a719b833e13d7c6302ef7ef02bfddf828790fee1fe093e7d835707defe621f815f47589bc07fdf853cc35760f0b6832426af3370cc89efe4a3b018173bd4260ac528d784ffcad8e146a3ef025e50e137cb9e086394cbc0c7c71813c712308fb85946b1c3791238137a9b243110380b283de253)) (wfZ 0x280ae12c21fb93e9ce343f90ec0d06cff3060f3f273ab5fe8daa1d96fc39c21a173421861c329c52b82ff053eb5e48fe62caaf98e021e099cc700ced7c1a7cc7e03fcc7060e47d209811f6bea26599df104cd04a029355629c459df2b3c2fd85e720fa4bb514934a91801ab3981d06388624dc882fb076188c287dd406fd626183cae46a78dd50b6f031f07200cf26f06a79104c28e8c58faf62950213c11cea6b23ec476701a4378720e82b18a2585f9d36eb57889dfc99050f99836e0f7eaf34cd159f031e41f40d9cdbe1b70a6445f391dc5b61353973c0457562ba6a9cc6135e8358b831fe5ab2f923b11c183cbd28e03df1e521320f083111810462e4230c8854f95d829c22e39523e326a602caaf0d00c84d07015832f80ff51b1aa020d87cf598307afc8a35487c0cfc84275254c88ef051867a128a3ce145850fe4517025fd61bca3fe02fb6f04c2384b09c146c5affd007b8c2ff51b051f2ebfba0db03c17fd5fa74196dbf819fb56303e220fe807c14ac8e046644649dd94b827b865a8dbbfa7dcf31bd5ba6c6334780d1ed707fb22083f32fa149f3cb82ffd7e259c132fa32ff823f8c1e4347c167072e0acc4298391215e053c157b838e137c4a8f872208e8ddd0a8399267b0300ff83828fdd5c6230d9e5724654b6f031f03200c4032499c0a3e747462c7ea724278239d4d647d88ece02fb6f72d1f049d686143dd406fd54d417c2ef2ba147cdd4023adbc0cf82fb01941d4a3e926628e011f16754b295b084f08e7a6b47d91d9c0d025c3868ffaadfcf2fc06bc3d4107f2fd3c1e0e5e5fe4c2f0e5fa32ff818f8ff28579b47f86178597c2c2e60f50f5b847bc3a3fc90bf824bf23d7128791b8f887a81fe5800e624d91231c4b038270998e343f3227135f1321daa89041f975fa761c4440f2147f9c0fc24ff05dfabf8c5d7e2440f2db7fe083fc807e4a20782e3c137b109dc1a89214bc09ef0acac7a79f0d4482453671a05c287d0ab400f64418dfc386737035fdca083f75ee705e8e13c34795f9aebc4e0bd6dbf818f83f200f9c07c2e0bc175c3c3641330f72a0a5c09ee2b271ed385e3c6eaa101cc49c24463959f409b1e61398a560b9e65f9c890dbe9f1385c42301bfc3f841f5f98cbe46df027e0f510ff04e136f862cc511a3bd99e0a789ea7d3f98dcd7c4c6bd5d80efa9050f32f28c397dcb9cbf860f5e632e09fc9848fa7710509741c719614de58cdac961c9d380a897d87061fb274b46830078593f2920e8efadd007944df0bbe53e6b271490703de42630371ae59a483893782ecc8a4e386b1a00f249ae164fcbddd4fbfc0786affb812af6868287dd6eb0c9619ce7021fae40fbcaf35d62b0cb6df031f0790074d8604042b09ab929be23740ba8511609688d72357c9d9e037b4f1477711050faea9a8e3962602cfcb1e7859f8ae32ea416df841c400c7a3c3824051c862c340ac273d8084f011ce51ac43ec2ecc01a0ffeca61bb843013eef401f8d3b938670bdc07a176b908602bc17809710ead94e0bb5d67b01ee78264e638d771871f4493e0857d1cd2719f2e3c5e57e00f59cc0fa31c562eb3e8fa189c1e7e827ca56826fc578947ca5b7f083c125610071da57051f094e80a3c862e1fa9e2427c08e7946b887dc2ece00ccd1ca3d0c4c17bebab4827962209bf15c4464a5b7e107060b08031d47e0a3c2824051c862c3f538909e0473946b10fb0bb3006153e2f)) (WD 70 (WD 87 (WD 86 (WD 69 (wfZ 0x470264e047cc087d1e0f3c87ae19048357b9c662e557818fb12a04e72572785cc607189d23e4970129bf84c0e05910d0509c8fc287e56a8790d7898bd23f85df2e782150f532f031f1c605498e11c3651acb0de048e04dea6c90c440e02b33f195aa1e51c286f48fe043c8fc267973c10a87a997818f8e302a4c708e1b28d6586f0247026f536486220701599f8708084e23f0a1f95aa1e498f88fe047d8bc25f973c10a87a997818f8e302a4c708e1b28d6586f0247026f536486220701659f8cad50f24c7c47f021e47e10de12fcb9e08543d4cbc0c7c718152638470d946b2c3781238137a9b243110380aecfc260702c88604c8d828bab751e04130207841c2f53ac3f85df2b9de21d47aadbc0c7c1c8033207cb30e1070d1d18b2fa9c109e08e753591f623b380c81bc38405fa1b) (wfZ 0x28096110238137039b4d66f1e2c08fcc4e0f3f72d9b84de0d7e6738743372b03c0c7cdc81b337c26308dc4933b4c2ff284ca817491398be6bc3a101ff0a9f0b0dc17fe461e10fe4dfe0e3e83e31187a230ff18be0937f8438cb8c30986c30290cb7fc268e292b840fa11e5784e1c2c1cf18dcf7c38537e04bc955860fcbc030df461bedea04de647c1c7c5e6cbc430dd652f818f1a3e65fad97318e333be3b394af14ae2ebc2d78a5df98d4f5cc4124340320704e0434945a7af3de240ca9f0021f35c5047801878d41f0821ebcafdc5f061e0483e172fcc11f830e1421e00380c30411703c4304bc16f04b3f03c404059de687718f218e8382703bf5cbbc2a32a7fc015f162d4087bdb20bbce0f8310f110fc60f0b9e1f0c18380d90d46023c04e8147f062abcf8ac44197783c7fe75a76dfb937f1a8217e5b48c03fe579d870b3e5e9232e5f031f1e3034d38a9c21663534df0c716b8db7a70f16b08c6f1c80c3c7f75972cd9b395b851fe5bb07c74ff46a07df2f3f2fe23c303272c2cb005c73501ac5ade0d909ac35be4bde135046177e0c8380261ce795c2b809a327f8433860d9f9c392c777b1302300116301504b0e5f1c614ce09c15fc3125db943390e7fe39041f903e0733a3c0cfe7af838f843e6207c01039db1fc083e10c7c11e5c780207891c53904aaf0cb8c1e0f38422f86bc2a1fc272080d42cd0f831c340268c8382706209221a4a26f0f1e40e03fc47da082efe56be980d7808f921bd35f85df2e97d3532f031f1c604e47e4e0e11c3651acb0de048ec6c90c6323af90c761a1c2e8ee3806754f80fe2a70a1ca9e0f7912c1f79f4c712a7808f51f031c77e4dbf01db1c62c58d88965dda2c044e512ee9c7d4a6bec6870e1a0134641c1387bc687aab01fff29ff02ff6b050f21fcf03c0b7c5da8df071ff310f27961fe3d627f9e014e4728bb9b8c3b8bc3914bf3014549a19c63c56230d2082667f4e7b813fa58f83cf2573a7ecf2d070db7835fa339ea843a0e027e02ead0720ab98b6fc93bc20061277391f78e91aedfc2b8e2a42f2472f01c96b89a848741978317b2e0c355297837f323c1c7a2e665c1868107e8e1323cc5f4996618c66778aa6515c4958a3709ae2947c941f017dd3870955860f65e0c36a94be586dabd409bcc8f838f45e665e2c3603dfa3ca2fd265cc31c6677c5539457892b8a3784d78a51f9283f019dcf8860d81a056d0c0eb777c142e0b9f5b6059b541df837f362f071e7be47ef0d6d80afbebacf1ca1e67d8b20ab9d06c355661f3288d8e421c973fc06c72e2e4222cbf6a930a3f96acbe04bd7f9c1f0b3e5e051f1e3034e58ae42167d72cdf0c707795b7a70f2e1e02a38f7dc0919e691fe17bf32fcacbfd41d9e2467f8bfa823fc5bb8732fc2fb8050835c8414fc0bf8027fc2197c157825c88a07c301a96951a8638683bc08d6173bb814ac057c37a36dcd702fe80f071edd9dc8db607b913e9d8047d703b16b46f33ef9cf53f214fa16bca8ba7338195c38e981cf2630a3f95023e265e59496548fe6886167cba7280f7c718160e985946b2c3781238137a9b243110380b0cfd7a4d)) (wfZ 0x4b0860d023a1fea42f364403fedb0ca60dde46835f9fe440d50ffe2bec7acccf93230206187c4759eef09be445c0b394aaf4ad7cc5e51e130132c465e99bb93fd39fc65c2f795065032f4fe0e3d7911aa7f818f3622a48e5461ca24e749e24ca0cb6c31c5ffcc574de098dcd471fbd927d3c09fd0df095e5f878901ff2c9c25f99e92fca7cf819facc25f90ef1f3e22fc04b885f3b5e145cc57924f089e280fcc6c3be3fb52ceee6efbe6e5399c2db08df327c0979e3e0e3cef21bbf4cdfe35eb16c430a7fb01bbe238884f393e17ecc5590032487e63324794898fa629c07f8bc1cbca8f1125c85f70d1f1f4951eb31fe23d67f3893e82f0951e027b895c8711a05ecfb074c57d009c28f0a6c52df98d8f9ccbc0d7897a98f869fcbf2fe1fe0d7f7d3fc04bdbafb9f7904bc7f808bc9f9d7bc4392a804cd53845acbdfc9d0c05b41e0f)) (wfZ 0x382a7814e4afc4f23478dde9f008e4f6a8f818fdf1b3a01d4a9eaf6c313527e45844c92a4a7161959fd301c0aafdc4b068197ee3ff05ef61b94afe15f0d9f5fa06e6cbfe37d75f6197cb666028d07e27f231c11712f40ab107c7aff3159b78ac9488e54f80bf947b9e403f976e72306ee16808f26c167a7e9259953faa3f031fbf603d49e71258d4e4e399166497e45c227168cda0f9d9fb1adf784c2a7eefe782a7e8a63135dd7a838fdce0b3e9f807fd47e063fbf301e52a7caa7123a322c6497a953e135837b0b4635d9d35ef31954788a0a10d5ebf4394b436131f814e4c7e02f96786bf834f98ff0e1d1fc0a3ebfa8abb131fa98f21673119335ff20c6504e0bce0afe0e9e469a5c4e94a5e9577c0d68bcebdf43af7b3fce0d3febdfc4b33e2c6782dfdbbee7f7cb4df8362728ebde2ebd82c67109d21ab3bc224f08b4fe1387804ff09d7a157fc4c81f8c08356587b18e15)) (wfZ 0x570968c2ba3bd1808e3098e68e56864686d790723015449e063d8b84ba88059d4cb0602162e21aa7946385218c2063607fe554fd2b5731a0fb8729694fbe105e194fbcc20bf28aabc34fe9f7f130bf85efcef8905eb8a7fd713e0e5b9474af0417823a570a0b880721a343c8403f0a4f807fe153e8139e0ab2fc942bf181062cc91431c560960d01384503211d75ea788f34450072a933c7ea6194b0daf2bf2295a96dfc0cf9318c07c507e4d7b0295860fc4a267c5f314b813dca881e914be6333975d7fa7e29a111fea377eac4ff095fb1ea7fa7a9051f6c78367abfc94af55b7fc0c7907fd00fe7733f852bc241ff152b98f5215027b297c13df17a9c4d7f24d0fc4f52121a13f4daa507a55980abd31edd7a7b8431fc61de237f7640fbcdbc9ac6ae4be063e93c804e7900e1ac61a4f0b589b765067a06350ab2b061d121b9224f98eed5cecc45a1c313020b3162613febaa3888357c57128f0575216df841c400c7b43828f05070547218b0ecfe14138109e0473946b10fb0c6a36e32a881d0fee949510c0b9c46794984cf2e43fba32f031f1c605118607f631c3651ac70de448e04dea6c90c62bb3f461d51de980a9cd192b6248d880fbac167d072602a893c0c7e2e402cea6586021c5c46a9c9473445cb1b07fe554fd2b5731894788609d5a500ff1da899227e8897e82dc9182dfd56f870f28b9208e02fe5ab5a66cc0932f44410470b324446d3e254227d1334c237900ffd5b59e4bc8e003da92e3d8c71143d1403fa158454804f2f3ba68361a7bb57823e59961339cba66a811fac760df52f3b19aa358e498e00fcbffe6f388b3812faa3ba53cfa2dff03922f4e84e06409942f035eaabd4c27ea73fd654a64fc23fcb3f2b7c96f8347cbe9b7c04fc57509df75fc850bc6df00bcf15bccca84f1f89be53fc432bcbbf132a194d64c5fc0072926c8418e50bc0d7916f5309fa37ff59504df967e56f92df02ff327e0e3e5f4dbe027e2ba84efbafe4285e36f805e78ade6654278fc4df29fe2195e5df89950ca6b262fe00394936438c72c9efae6823ff0d3fa1fe7ae6053fd6a07df53ee8832b6b98b07c564c1ae63635003f8471c14ffe120e01293013b3095e702770a5788bafc21fc06d3e01e8df898e9495182efe55b2f74c606fdaf84cf2e6ca043e8c60468c931ca386ca358e398bfb048e09bd4d921890380b09bc4b0381301c89c08ec5f19fe5782a0f3494096bb1b09360bde5d7ef060dbeafa7832db7e063c83f403cf2d825320c6383c733991f03ee53f3d33ff319923832aa3c67fa39f09b7e9bc6a41fe087d54410beebdb07e0b3306cf2bf385f860fcb6dfc0c7c1f9007cede3c0abc307e115730b180fb490c7c9a1cc6be4adfe327e12020f8e2fc67f939f838d1a130fd18bfaafb82f79187eb3381fbc0b7f8bc0fbd07d2cce5893f031f8be402f3a61f858f8717c2b1e61cd063090e87c98fcca1e4661f1c610908b7e62593ebf55556c6aa43cb417bfea80e797730bde75c03fdb07e88954730ab951f570faa155a152a83e16293c2413d0b77a418f452be63539f135f25d4a20f8cbf618382f7eea4f8c1c7e573d6df88388031cbae0ba830709863a6436b8501008fe5667924ae316e0bbb7d166ab38f5e16b82f7e5da4702bf65f841f2f9d3612380f7c7c607459c0b30acc47d18d4743315c0a70a84679f48a798c41bc3904e10d12451e4e449c606849584989e91e70a1e461ea30f870f41e051f8bc2d6464ecc449c08c3902f08ad3ae70d232403039b54847275be0359d711c0990a26a121408e6050fa9b2c7b104147f2d074f132fba68347978147c78c0d0a1f0cb0a686cd1ae586f8123c09bea6e4871103c05c81ff6023faf05effeabfbc117d9c137cee7808107d9c24708252fb19f4743221b9b5c4a3041c3431a2c998e544e02cc0798ea695182efc1023532f246035e7641a3cb9a089180f7c718144c728e1b28d63f163c4091c137a9b24312070165ffb2f511fe31a85c509a1617bf2f532fe08ffc104cf2fc0a3e3f09116207a0cbf0cbc31f892b3ebe377c49381c75483e501780c6a3c9d2adde39b2113e0bdf3a553a7811f519c2f792701cf656b09610a6a4e9c27485bb8403a31a8d718297848a80539782f4a57cc6639e3d)))))) (WD 67 (WD 86 (WD 25 (wfZ 0x4206a15d3911423028147c756021ee5f8f5050f1182a2079f3703ef2b9547c046046b7b6f031f07200ced5e1ab08442d534dcad4e52705cc3fd01c446b22c393b380e289ce5f1a5c043e4fe17beeb02df83dd1681f795e572f8bc1dedbe063e0f200e752f852e352cd169651e57b838f0a2dccd7094227079362c06d11e0981c13815b8d3fc3c967a151fda1f427c12afa785f1f850f0087c081e3fff62fc203864fe13ef021c0ad86e1066e149c1338267020a0ae78548c0014869b1d463965856fdab3fb42aff687a045848fd2ebe7c321e463ec76091108b8891808f886f82e869c08a0010528221c19c2bae0009334c8cc31c7e025ebe043f9e077f2e021dce5e7026f97eaa607dcbea3f0cb830f820f1f50aaf3c967c32c4fed5331ea8cc50cc23494221728fb4f16005a4e6c7518e0e09c10cc69fd07e4cbe177f974dfe053fa98bcf038f97c541f065c061f3e5fe23e285487f80cb04fe354c31e8a33091a128410b851f6278b00db13cb67853fede136fdea9f0bbfa9d3dbc0a7e778b1781c7c9f176f02a722a3f877c601c6dbc258b8149e4ed413bc921c2664229c167c095f8a57e1527807888e20f812ecbe177e5c04fbfc09be5faa9af3c0e397d507c65c187c1078fa854023bfc19627f6a998f5466286611a4a110b947da78b034c3f2d7a4a5f85dfd2f00b9a085c140fc14ff2881f7cc78b6bc0a5e0456e7d33f12bc60263a8de095e0b031b289057405620a77e058611a31201f143ce01de1bcd4283be0a3ea7012f2b8437c1477f40fb93e00fd3fe21bfaa3e07f80e0efb4ae495b3fab0df553865e3fd994e2489347d31ac0c30bc5d52db80dbf9839cc503ef95c765b036f9adbfa030a0e36dc26d866b095e00544af716c40fe83f70cd61054158313b3806104e19) (WD 39 (wfZ 0x420ae12c1aad2cbd6917c65e051e5682afb29faee7e9ebe133cbf3b29eecbf819f773d02b0c7e4cbc2ca7832e19ece56887b1f1fe0807821be35b8d432616156c23ac9787ea43f028f81504dfc3fe785ed9df04cf8ff1e17a81fd34fe243f06178087c124e206f040a8395c5bfe025f018f8469c20fe2357e102a02e5601d21b86a119650d82581c1380e0575c687dd4395bef4a2083f2a7e753b7ef8267d3f18a9f054e3d47e88bcfb7c603c037c6a9c0a9c226c322c1944943c553c14fc2c77c3288238c8f63b8d0fe9b742edf892820fca9f9d4e539e80b6099f4fc62a7c1538f51fe5cf140f03bf1aa702a709c70c8b05252117022715a0f2767e149411ca47a61e143fdeba36e03bede2a083fa9d3897868f93e354e044bcf51f422e7bbe300e3c4bc0a983b78822838a924385d08482f09ae0cfe162a08e11dd00f47505ef90fce1db6d2a1fc20fcfc621f043a0661aba6ce343810e1168fde09b885601f8ba625378c535fe1c27a26201e05bd0705df263ee63f7ebc06fc887099e8f9898f0ebc083d072882195cdd782631092740bc4b91d2e2d9c8f29294325ccc06651e2281308eb0872ae87c2f89f2f1f8f3cc18fcbe0efc87afc10fa25e481cfe087c087a6099e7988704fc10fc3e4b8ef1cbe49f895e13a90f8bc4efa13e37846490e43b978f61f063f5f03bfcbaf2fd15e24ff959f081f021f8704cf2f9b2e00f810fc0f901c71f1d7c41f0a4386ac9b1593c4d9174cb0ee2aae038c7facd54395443e17c4f84047d7f9b859b836fea72ea7f140180a9400b4dabe0e3e4f8b9b8153aaef99f0842e939b84f180ca900f83e18c858280851032215c2808237c778772f1fa6fd64f041ff2e2f2fc74df2567c055f430e4ebee0be1b2e8957c203838f88d180d584b081278927829482e9857d70555c001696981c463d3693450704e11c69fdd276fc157edec8373d852fb82fe0bfede23b37986e1ff0985de2f043d8df4129a083f2a7e6d17b104373256aa9fc20fe7e3153e068be9b74c40f3345e0153c24519a9a0a79e18b895d0382114de181cc2810ca6f0d3411be3395a083f97809fbf5fb217eab7e133cbf365e07ebdd97f033f217a05618fccfd7832e19ece56887b1f1fe0807821be35b8d432616156c091780e239c380ae153e03ba7e01fc9ff121c2704ce9faa7e29f8153fa9cf031fbf60ad4a9f553902600fd17f28b8953eab10db556b1814ad9f4b3581a22f8960a02f7cbbcf45050f953cd8dbdb04cfa78c54e0631ea3d1167f78c063b1815211d8eb3e743154c16b0b47c62a2ffbf3cd7c30fca9c16ffbc01704cfa78b7e0a139ea3f1de30196163a9f8cefc57a0101954c1990ae7c4b2601562bcf46593ec1f74c7e08f099f0b9ec20fb9b2f98f901a12399f621aa04611c87ee255814e520915a26e8004816585718e3d) (WD 66 (wfZ 0x280260e02b84d1ece913c483cf305de27866fdcf160f05bf00f67363ff8fec22e493d9c02783ec821390a57848b04c7f1117e025dcba1830b85fff8a0c700df23c4a5dc36cfed679e905af8772a61833fd178a36c12a601c1f349efc68f180d8a4a5c21dc094a103b1d2478ce0f8ab681d2454960c290a84f89391807637e228400741341c81c1380d82596bc687f38c0878f41251129f5dee5a820ff7c0c707bf4f9bbe0639ea3e063d72603824a7778a5255aa11608994c0e9fcf15a84660de22f8e1f4f1e3b5ddd16083fde0635547870f4f377818c083fbcc06877131962d08a08929e38b08b97c62c147602d49f12c23093e343dfad20e58380bfa0dc41042fba83df95ce6d3db781df018a0e441f0838d0634080821209589ca2e0b194d6481712084650aeeef1a1f475a883f7c59ddd14a5e0eff0703c67927df4f05bfabc683808673db7fa070883e349f8893e041847f17ba4a5c6e380670b8de1ee82394ef15ec6dfeb80c7ebb4d410bc98ea63c0a7eb82dfa39c98c127828f5d0d606b25084d444fe5ae2270103b0d8da9c4d406a01864fe044608e58e031f1c143f281cfe5e107cb9ce8137930c7223e11c48c08d55c2d796f05f2d3238e4cb809b39ef852b916594dbbb9b80628f85a97f7841fcee1a6e03a2820e0c120cbe0c85e142c026c12143a31c7318545819182a73847df000625a606d18e0e09c2c878cef8d1894da6b74a2bf27590820fe2ac05ef710fd85ef9b78b4da045581d723f42fc5278c05630d1828aa08688d642418080bda2cb2f0f3885d4bc3642080e62cd10e31f032b6d945d8287fb80c5c257ca8e107e9c52560ee018f81d3fb8c0487653bf31301a8aaac242c567c6284df176f718e5c2e023e7a4143c94bcb1f072f45e52ede04a5c0ed7bc9ef031fa3cc06cec7c1294463ce9cdcc63890d81fb952586698ad9f925cf01c95bdf4390960e864b246fd1cf00e03fe54aabe0efc6fc3980afa3f865f9e546f01bf0557771f031ffc4dd9bd054241e31cc7c35c42be967e25423306711c2601c1382a8f19ff473e08bc632af7b78c0b473554410bf75e9ce1f3e0782ffcafc78ff0270f9adbfe642f8c07c283f14abc25a30055c65511618f89a1c635f12b7f85544101cc59a22463bb309ff9e0130d0b68b02e77b900d9bbc10bf0d282044e19fe3c889ccefe13834b801950c21a0630cc85bca3e32ae0de28c335d678081e8a84008d432c4d6787471dcbf04bc1f2c0167a0d70203038f08110962e0d67822b015f043704d5e0c0521e545f18e8e7943105a701ef2c2e0a03c2879754b174d43f745de17fc2b96188aa1fb5b7019fe266600c441cb69c4501c169b1ecb9119702a8ea1ac74cc839ab7119d9e228fc2aa9b49e779320a1fbacf2c4ccdb832fcaf14a3f05d642dbf90ac301c283c4aa9c051f8575068f23170fd4f1213e0473ca6b88fb863948f0dc0e09c5e6e2227d19f03063914a57bb93006e380c02b850746cbe107f2f0d26024d201838f075e096c024826f0fae1c9c55178602d0d2e318c7311713020e1fc03fcb862f21260bff88b0f93032574e40b66788c0e9752686cc077f5c047e143d95465f0b3efae0bfe2e54d12cf820f5ab2011a390b3c2cc51e0594358e1bc891c09bd46c886220701911f86c97145b514053ebc0efe4c06ea65f453283832f979a4c116049e0638f1d3894c09226f3eb9c9ca3e4a2f289f01624f88e4b80ff99c04fd31e0f3c9074f0f4f38cceba782dfa1ce72303381278bc59719e7ca9e119a4b9e3cb301cb271c4fca3e0181b78667cb1703fe6f077e706550f4b94e0cbe731c06304de30dc65f2b806259de17a8aeb67311663d8cf141de8f52be077f8f807728cbf18cd601f2dea738abdf0b1f2f8b63023e023de083f1f0c0e39f2e238dc08f075642f7e72788f5f84a2f38e52fc4b0382702694b78cef167e95980ffe66091da296d69703cfbac057e8f323bf0bde5796b3496df07fe6063eb3180e283ca2cfc923059e614b724b964978919f23dc2296c47d96f39bc687d9eae585e79e99d39a083f252f4b1f9431e0cff45f1894bc0c7e00c78d27be886f3f0bc6037003bc663f0252c231f16734518f0cedc5497055bc2b67f0ce68243367b89b84ccfce049f21e0efe43ec43cdedc87e107e7c566010f03340086acb667c3291784d8a2453ae1b6147f18ad2bca59fb99e36a9d381dfc9075c83eae9c6245c2f7d0f154b009070296a20e5c4e7c8252c0e11fc408c02bc548fc3cf8531f8c6394f6dd7011f850f65012fb30437ca3f85df1739198437b197819f47f2011a39acc31e0594358e1bc891c09bd46c8862207017a4f815df050f53012f17081f033fbe09bc9e00fd35c40fea8f03fc060ef68b8bbc116011d03dfcfa47309f74a624d26df4c5606027e4f) (WD 87 (WD 70 (WD 71 (WD 53 (wIz 0x15a083f97807f95be056f93f5fbcf785af2fcd978356f765fc0cff3de815863f1ab7e5ab7832e19ece56887b1f1fe0807821be35b8d4312b61233c8f770) (WD 55 (wD8 0x4147fe0f89eb5f864f4fc3ec11f9fc93e5730428fa3867e3f12fc821) (WD 69 (wfZ 0x385b41c13812c35b8d0f6e5823f17b64a085e43f021f97092fe93e0bbe7f3b0bde1ff83f627cd3f31fbc2fe1319a4a837819e29d887e476f8c9423406f35b8f4f17b64a085e43fa87fae5c24bfa4f82ef9fcec2f029e3f627cd3f31fbc2fe1319a4a837819e29d887e476f8c940dcb019437e24131545df81dfc7e077cf6f815f04b3eabfb70ff083f3f8c3f01bbf41f997f1a7e1efc250f82fe091c62a826ef397c2ab843f11f7e12a80c2b00e0ddf0a0b) (WD 40 JBF (WD 56 (wfZ 0x360960704e060dc687ecf3592dc637f70374f2083e54fc09fc96ae7c177e7f3153f8a8fe067f9f283e01dfef818beb197619e51178044fab6ff4f2be33c8472a7eedf3f029c71e17b8cbc07f0b00b2cb00af4e037d97e107afb0cbc71810fa7207311fb172e30cb289329315be570a717d33ffc8d7b19e9b8260e55dcc872a8e541307607588d2f77ea72dab68f3f3c67ccb085e0f3d86807f9ed1086de29305bf16e7e8a7158f031e72c40b50f6c50dc07e43e6cc7cd43d0e666c29dc245fe604c203d6934408c70704e1a5e34fe2778aa64bb5e51c3dab97b74a2d67e0eff97406a77953f84ffc217cbe289de0cb804779cc3f013e6c03950f2cd4f17fc08b83a71b4a512fe350fcfa50406a56708818f4157258f947cddf4ec783cfb29f067b5b1be026f083f171e4550b287c70f0d0788ac21f21ec13b1a1c38f17fc316297c1c0c7b33c1df43c043a99d6f600fd39e9e9e587e16f87ec8783d3c047f7c063bd3c8be213b533d3d3cde615ba0fab2bb1ee2bc8d3be393e0e149c3903ac8896110620920e09c2607ae69ef174e6471fc0665c0619c6cf6504907c79b9801a599120fb843f06241f00d7e0f16fe6219c1013c0915c0da5c09afc0241c0a0ac0c4cc04f640c53c435cfc09ec8080f63cd92631e838d208761305873b3b14e550f0bbf975e5f9a7404900ff40f031ebef324e0e3cbe5b3832e049f041f1f181ce93139c11f0a3d123f0a3e6e7eb1be6358df106b63ec1f3869e5ee36083f131d4a458131f19f502c0f07cda77e3071f478a835804c7022ce083faf0c1651f40d7822819a36096ee7d98446f85c573c6c11f68ffdf830f90700be907f3a7c02b9d3fa53f130af045cb6fc1c721f69070e9f020ecbe173e841ea74feba7c686c136d0a5564fd87fc112c0dd463efee4f98f345c326d26fe060abfd9277015c27022ffc127e360ae2199b03e2041187718e0d4687886088743c1d1f04b1ff2f1066fcce1b3de8ffdf0335cb04b01f085073104719e02a01a6134088141cba4bb6085ffc709f0ef51f27ff9705720da4f18105720f0471bf08104399fe2f) (wfZ 0x1307e1341d04b09c0704e0baf19bf0b84d7b827d17d9d75148be0effc701be70bc0a3835fd3e371c023f9ea3f8ef8c0710a3e2af80e3095e2dd49438aa706fe16ffc37504736ef811392b1810e9e023e2c143e384580774f04f029f51e107a7b638103820fdec0693e4ee0c647600fd67f22844aa98d8968fb18ac397e791c1fde5e023e72c143ca9fc383073f4fe5383e054fc1193bd457892201ffdfcc0a4ee0c153c4704eae5c43195009554858c8b40798dc75cbda87011f5980a7edc0efece04aa9fde61703cc1afcee51782ce0e88107d9c6093f9c50b02cc4853a31dcc654586462a7391f7c06807e202fa0e09c07212d79c3c717a3809c03fd1dcc25af03bf8f01da997cc5c0de0d7e5e68f0618107938c0c6ce3df143811c486561493995c719e2c2054301a2bff8cefe2603ff40cd417be809864fe53784d984808c9f38704f12086b5ddc1f09dfc2d48e7de779dc18217d534a1b20b3f0bff13c718c72a3d0459e778c018c7787498dc192218a298260b82c501e908bd04683fe1b04dac48ed95002d3af03cfe59eae5cfbacbe107e5e3c3810fcefc4061c7875e0a1840a0b78fae3938a9fe4a2f144f805ea8e1f0be27c55e40bf52cf47d4a7c0eff1f80779c8081289f75b397f083f2fc68fc0443d05f2d4b1c930d28e2d4c047c20cc78bf9c8f06af12c70f93e1abc11ce23b6be617ea500ff47ddb596bf03bf8fc077baa5010176108d0a7033ecbf841f2fcd1f80f37041f1f8c0f3a02e46ab823e134cdb5a49f2613e25279a83e0a4390fc3bceb7c387f20a92cbde77ceeb6085f54e946120be78c29b2547c20fc4f8e31d022e79df18038c77c3af6375b24438e65fc16d409f211a5046eade5db01fe8ee5b2d781dfc780edc1a0653adf3c91a07033f97c20f979a3c15e041f1e3033e589cc08e14732d8647b9391cfac6f044e4355670d82581c1383bf1a1f8cf627f04afb15ddc107ca9e718397cf31538633d47c73016f0601df6c601532ee5ee81609e55574eff1ee1179d7bb6475f481adad050f90e998187e1f083f78c4382684c33a6279a600862a8e5798603c539c9778c4cabe1ca63c2c70ed6d4d4143c6a3cc3616a3e1c3d8f30d47086c083ec7284e179cd0d8351158671cde057954f05cea9ade5037c0617af7b6b6403fa2e0a1ca9f013d8f1a8fc08f23ec2f74fd8a9f0c78107b6580f039598f0a9c809007eed7e45c2275525c924ead4f6335571f9ffbc2825fef59fe187ff82df43cc137ef0a7185055ea5c1df85f0a7e21410fea78960704e0b3e343ed972ef3ddceb3041ff780c6b3b8327d3c6ef018c7a8fc778c0643b84762d9908a0448aa60d885a3e1b3045ca8f7156325de1eeea1de00c62cee4551f053c1bbc018c83bc180c21dc08ec1d67c322804482a980d88168f83016879416863f7807fbb8287f7818d551f6ee0c9e9e6ef0318107f7980d0ee23b3acfb228224aa61b1168f92b1809e29d27e795bff8484107e65fef48f033fab9f838faff8b27e0197f8373c79fffc63f8457e5a478197e11238a2420a247849fc139f0c1fc24870adfc155f0ba8fc22420384180886ce33)))))) (WD 40 (wIG 0x155c0ffde5ed35042fe59e35f135b48b709bf2f1cec732ff00c38f0cd7e18f08f2e0b31cd4686f8091e026f875c337121c16b009ce0) (wfZ 0x3508a0dc1b04b02653b0dd90ea8bdbc2a678106bfd387de1ea3be04077060c0b908741bb06f4303009409670d1589a3c31450b888310490704e0dbf5e1de31ae15bc38a3e00bc6e0d04a9e4dbcbc8bee27c18a9e22a3e60bc181c006be1f8c0b5c0df4060c30640971e13a7e060c040621e607118eed7778adbc28f4386c7016f5d285c98f49a85f1048fb89783142e57be176f071f83891e0ae60e31f81a3820dc18c2f09b2f8301a97951a8639041358439544382aa3cbab0526701a083f997e5e5fe8970729cffc5fc2d540197e0555011fe295c48cbe112428340bf7e0bdc2b3c10dc13cce0946e00340ecb6180d4b4c8f431f2a0984e0740704e040208fc6dfe54eba61ce8238a94fe0efe0670340a7ed9cfe0b82dfcc6e3019c06adb3e0f7f422e14a9c36d9f16d9c0019820571a08e1a3ac51778957706e0e1e9178608e080f6acd11c31c8f8d3f7bf4df041f8960f077eb80df02bef7cde0b7ef95ef05c167befe063caf20c23a8b0ae6c464fc6e33c7b78e2078c06290f4118a30fb4cb7ff865f9e4f99ff599cbfc20febf87549e0bcc29be058b069f3844338611874d7c1e7c307e17b7078ef85278001aa6951a863df3c12fe48809cde6bcbc1e7fea9e5a1d6703c6e4c16fe75c7e623adafcd42f190f0ac386b43c228c227360436193b18ac398ab824ec74dbe2f9e00ed6ddf6407fe0db45d9669f83cf2daeef44fe8c03fcb5385bf55e73c1ee78fc0dfbd1206b19e8f2736141a07b66176122e1c9669e615de1314eb077c45d847817e0e8396443e17c4f93f3ebfde0af1f7978419bf2de2a7febd30e26f0578022cabc314e01b601e0c7024d80d984958226daf8f978ffb27581fd576127f822bd117f247f51b0023c23407e157016818fe0a3f02578201257921346393c3aebe5e03f5e06f0217f1f1f0c3af061af9789c0265d028701d9f4f9fd3b007014908c31dd84b9fdb6682d7ef1330b7022fbe07dfec18c8ddb0c95c25c09c63417c15c61c11c6a7861084bb4e1c84b088310490704e04d35f5d3bb430190b046c4091c08f0c7a1cd50451c0274215f70bc14d800a38865f322c0818188f858603440b782b50f4ff0945e05a8080b3bcd0e431c3f10cf5cbef0030baff4b8341cb84cef9658f451f382f8365c0277c3e5f9c0381c7c1a77c032c0756082901c18403c0d2cc0d1f87c18080b4bcc0e431ce5ab93de223608461d23017580d0c30361c5d41cb8ba6caebe705f05118065c00460ecbf311f030385b2c0986061b012e8a4dfc0974040625e647418f41c6904336a44e6944c07e135a1bfcca9fcbaa083f997c99df8397f517be1174dfbf717e18cbe04efe40f0647f1a77e00cbc135788a607540c63c61f068a706bfe3ea8101886981cc6389c5ccf8b812f502e177f2fad97fdfa5429432672e057d2abcb217071e5fca7c5c32f80f8b820f8fe50ae965e1cfa8622e23dcc925ce6bbc8e0e7c88ff7167c3555fed24a083fbf39488ff02fcfe86a87112a2ea952f4fa6fc1c7cb3e2a23fc17e70111fe083f0df142924afcc1d508c92504f01e11d090492f0b624c69251408356649018e0e09c238d6ff656eab6127e08fcc1f897f92e516006e11405c2bc0741b7c138080723c888431e825b2426f19f6c96c55e083fdcfbba1d0a856c6cbc0dcff461cf838f99fc5b6481b9f011caa4dfcf04692de3080260441c61578384306726347cc155f8ebf0e11578203dab34450c704c7dfe8fa5667c1e7c3e01fe57ff3cbe173c7f39e7f124181af2fc227995ff22bfc7ef0135ec3e8787092becf785f70e03e35f897df21f42371df0fc2681c3672e1065c94c78d55866909820ff6927f03cd5a4f21b17f054e1465c05a4a17f70a4c61c65c1285806d30605e0884c0bcf81a9f0c43e061fc0f2585d5302426040731a688618efd2e96fcabfc8fd7bf047c36027c51f03fc1a01ec12020184f1c1a0c7724fd543ce2702e23d4888719e04c1384008078c0a063826118a4a3a020889a24e04acf8960704e0ddc687dbcea3edcc820fc7c0ef42bc1f702ffef81c7cfc61f014bcf0fec1f2c7c77f18d3c17e0918d32497855610f88fbe1990467b2f89c2bf01bfaa083efc03bfa87fa8afc47be0bfc6fe0e3ff99f814be053dfadf9c3fec69f017f8c735509bbdef8855e4fc8fbf1aa0615800c3a4c8e031f3a5f))) (wfZ 0x3906a1341404706e04c2704b0980704e07ef19be830efc0dcda09dc2b3f525cfd041fc582be0f7eaf362c0b33adbe077c0e2107d09e055858a28195fa523888e631fd208f17e846dbef31461ee070f416e17feb20a1fac17c0e7d97c20faf36b02f024f06311f42e05e16a28e722732e226636f48ef315d078ae39684083062dc72fe418287c1c06d498bc38f95cba1041d0b6f033fa1180c507218bc083e283130d64172cd80dceaf37492b98d00fc3b11928e4e3938ef328acbc387e5c3c14c340c70a8c191068c22302e421b005c0a3070424f61376009d87c366c44008f2c780c7c78287e5ab2f814f5305bf2f39d813793863c88fc23c48e0711949abc2d7cb7c17e129423f2ef00b181c3a5d43e17c0cd1945c08e047710dce11f5420a1ff609b532fc387af945c1f6045e2e207188fd23c16617d1599c6becae0a72a53d25fe6306170c91945c08e047710dd129f3420a1ff609b532fc387af945c1f6045e2e207188fd23c16617d1599c6becae0a754bfca11e0306174f93e7d7b8b80efb06ce5f1e63f51f0bddc08f9bc05ff07217813c5007e7f5e1e2b70a5e49fa24e0fe8cbbfc7837fe5ab2f80ff8f22373f4615fcbce76049e0638f223f08f123835471a06b3b5f29705fadd18b43016703b50e1bff872a0ec24f683a100c2a43ce1dd898217b72a6e780ff49f860f19ca83b025e5a8c335a06d5d7949e0ba467989cf02868134e9df0457a8e8d3c47e58fc07fcadfe3d4107ccbfbcbff3d712b7e183d7f2c7e032fc117c7e415c247fac7e28fc08f98f50a51e27b855bf2243c0aaf5a1c957785c217bbc07a1de1d81d43102bee047c0fb12782b3a54a8c0396bf7079e5d4f54c1cfc2b9618a6db80cfc11180311072da712b302d3185300b5080754df206b153323b300e97fc33038270ebe353feab818c6871b785db7a36b9d6527bc1df88fe0ab3d240c3e5e085eaf308ff0b6f818fb7900e24f95561d08a96575807f9d7e91678bac23a5f7370c277b51a2e1816be891883d8bf98cf3d25e8255e91fab0f83cf3b7071e1be10bc37d570e747c0c7917901bd4bd912a823f9a61911f811f287023f5018049a20063a7acf8c8bc4b8617e9a80a78cf83bf11707e71e063ec3e107d79845c0b7835173ef2bf0d516b38cbb9f2a6fa4ff98b883c4b3e4366c432279d9ec64578d3c4a7f81ef327c1df8c0e0f73e044e2f870f779860702de37553cf0f2bdc3bf16bce2b78b5ca0f55afe521f80cb7bcaf7c0eb4d6e6c5707fb3ce2fcdf077f230e8856628c3f45d1e260de0b09f46dbe10be83c557be0230e0677e083f8bc305653ef0317824d5cc79c17a7e82ffe1f3e29e71488bcecbc14ef067ce6f077d20f011ce8f025dd1f0c1e1f5cbc120f011fabf033f2f335c8cbfb9795860cba0ea7978a0df35f0bdc961232be6e9ea64f03a5df074426843180936024f810f25ff71d2295983821785d610bebf7071eae5218e4b6f031f1a40313c9093f02d3c98c02d39a982d420ea26fd1ac4533a0ece00350936400c712c0e09c6df19df8e17c5cb2c206e1d1c7dd932edb041f175c1cfd7a47ef071f5e5cb00baf0b6f818f2b203883c7407065842eb20b5d76d27e540fd23cf1db080d424e0fc31cd5b09df26e346e4b6e21b624c23f0bf3e23f8217ec3c10bfb6071e6f4b0f838f37956de747c0c7c5c41b48dc12de50b023b9a6d943c047e46087947644ef6185794f010f2238cf669050f16b82b038f5e065fc0dfc1c7df2cf00b5c12f87188fd7d842d641a771c7bb72a5bd27fe6315d70d9510cda9139a5d0826bdd1700e9f37303cfc3bcbaf0b9f1f1d5c87f30bcf131d7c02f0874e03038fd461eb9043e0330bd41a6b92bce4169779bc121d07bcd4f7ed2e410bf0fbcdd3c11fc44f838f8fe28de0c0e436abafe221e3a1e010e113df01c2f1e461172196df279e023e10c170e2ff2695f117208fb73d0347920b012fc4db2670a1eba816fad0c26f8ae582c2789d6de063d0720068a3c4933051d0c58ecfe282704278239d46b21f62ecc0345c70a147e2aa9810f279f099050fbad2589872f2bca51f85d685b7c0cf856301c50792aa7028fc5750d1e8c5c754b8a56e084f8239ea6b91f711d9e0390e720b0a4cc087e260bdebaa209024f41c137c572c1613c4eb6f031e8390033c99c28f1a8e862c767f14138213c11cea3590fb176601a2e3850cea09fa31410bd758097d1f6f2f662304df15e7405dd6df033fcbc601c483cd47c304c0a3ce3148c3f8c99e084f8239e2c5c635c87dc262c08f380e76ff5a4f)) JCD)))) (WD 25 (wfZ 0x420ae0d53965d4c583f7f4e6ac7ee2207df2f8fa7001635ffe563c60b0a3e265c1d380cb05a63c4422986d2e0a68189077e018c24d88cce188813d601bb1386a12ca2f297bbc475e91aff85dfc33a6417e0a7fc3e07df45f14ebc086700a07cf27bf8d1f180dc5a2f0482fc12960c17883d20f0f8b45e132f8142e09be7818542497116ffc64436718bda83c04bd01f85df9eebb27ee4f7c14f90f707dea7ca83c13dc05ffc107fdf2899362f093df0b2619ee621ee66c438bc52dc188c269ec1dc8a36919919362302088fcd61e24ba2e22f051c7507dc3f00fd17117effc0cf43d80e8bf887945c10e48b61fa1d586e73748f851ca56c67200a89d52a00500e686918e0b) (wfZ 0x420ae11c13b6a21f9e87c0b7e054157f93dbc3e099f1fe3c2f021f8d0ffb03fa69fc487e0c2f010f8249c40de0815072b8b7fc04be031f08d3841fc46afc205405cac03ca1f0d5bd87c0a790f828f39051f27735b7d9af0b5e7e782f77ff033f35e60e2bf210f8c17843873ce722370a6f8ec7829f82c78f38d9c845e2e6061701c6bf88a0d42581c1380e1b911c33a718be7f7eab3d97170717011f25be06fd9e85f7bbf2f174fa7fd09eb365ec54fd0fef87170ff70b8b190cf02f6167a50fe285e0d5e59fe4d03e2cf423d9071186c9862feebca403b1121784fffe04f3fb27d051fef38367cafc5242f4adbfe67dc301f0a0fc4975f012178575c190b104cc127d173afc471be03d9f29af8995e093e82436870d8c7718bf16cad36e85dbf125041f93cf00b429e4a73c177e9f8c4f382a71ea3fcc56281e077e354e054e138e19160a4a422e044e2b41e4ecfc292823b67f04c58c5f43021e8a0c7fbc267c0911d2f8af85bf0f75f74f03f031f4622f17e4be246046812a4ec3e2222feb1e62c67761c62fccba8cd95a9e77f73414bef4f27e08bee7c1c7d78e1c77bf84612710d893c10e02f0658d3436e31f079825fcb17c334119b378dd3850fe53c5b784dbf7aa7f677820fea74f6f068f93e2ede054e4547d08b9eef8c038db784b170293c9da827792438486845383478077810df20eb11c6e780af5a7a62c98b00ff7384c7dcfc20f67d58b016fe380672c5f22e86e7862c5e71314c0d49cc6f71373d7c61cf881a513ae89ec6a7de1986e780dec5931601fee71ad3c33fdcfc38767d58b016fe380672c5f22e86e7862c5e71314c0d49cc6f71373d7c61cf881a513ae89ec6a7de1b0460cb806f998ccc03fd1c2de0d3f2fc3872faccc08fd6d02a31f47ff133165902401fd6c47a2ffeae61a756639a96b36c0be4dc383fbc077f2f886383577d6f0e1cefc0a78c7a841859fa7f793fb9031803f333f268e3fde502a1492aba62b825143e91c0c00f61ca0d031c1307249b01cf94b13618117f3f81dfc11ad97fd26344822a27305df2ff34118367c087dc3c815e18ff1f3f8b67c0cbe261f3d6f847bca33ea98df27e1f01db33e64395472a1d83904e11832ff6cf0d9ea5bfd52ffd48ff40504dfc3fc0a79fe0b7ebf96cf017f07d4279fef22ffe167848bf179c71788050ab5eccf829f148e796fc4050381603c0ef3b406bcb42be3b3069f76f45f06bf373af80a79ab0e4ce242d0af823445e724b0bd00c901c106a95f253f01581790e81dfa1d5280d23c48030bc403431e16ba27530963069f43c08f9f6548a3f0b1e395d016f5d8dae103a10c31a10714c858072a5e3f984ecbe43041f2834febdef6477177858f9dd297b1962218da0748880fe0f831e2f80be4b92226571618b841703cf2b4157e676bdfc2d797e799cf7ff033f5df305c51f90170abfc1970a6634ec65688a71bf3c2ef06ce1fcc69b895b0cc9c9f1e03834f29da88182ef1c6081e881814fafed5fbc2d7a273b806ff67819fa90cc538b3b905386bf8029855f8cf78c718b118d5ff0e4e0eae1afe3ade4c43c4e382c6f01f89386a0e112fe93ff0c1f16689e9042c8347d178c2cc04863c9efc167180d8149c4225e1486068f08638e969c644bc503c0bd62a4b06378553fc49a5c038db70d8258a64e849ff009041f90ff137c19bca4fc177e7f8c43f834f1e1ff60fe627e34fe369e05fe130e28120919e637c067c209c24dfc981f8409047091e230cb00df4e3a201fefc3bc1a7e5fa520d5cbd69c08fc19019c7a4df14e31e41600ff5ce6fac70ef56df387ae1e05916f4511813acec163f70d4b3591b84ffaeba3b82707d82dfc57c5b3b0175c85b7f820f1003c220f131fb82cec141f0586c862f0f1eb8534381297813c79011c8cd7007ac9f6512c0e09c04ec343d023f7ea0a7f8763c31fbc17fbcb32cc3f4f9210af23b1a1fc588d5718e39ea3af70461846181f09e084080403c706031e8287f4b73063ee414bc43e1bc239fc3e033f0ff083ffce69f021e13f37ec21fb09fd8d3e02ff16e67213a7b1f07f1073de07e2e42339c74c7041e56f0d3f31f49880faebf82dfa3cfaf014f23aca67899b5e0d7882e75cf855ca2704fcd5f1d3fc97e01631fdd6079e62829f9321c05ab570b5e579f9b3db7c0cfc4bcc07141e4bac3cd820f0a66356c66292e30b01c2df06ee147399ae47678b1608f380e0d3c270700704e3722286117d4e03bea701ef4482af59f8b3f867e4f803f59f8b3fea8f818eef83bea03ad4e2b3f0a98d9e8228d12bbcf480b091b32b994e3f6a5120ac703c637153fa4af137f9ef841fa7dd09964f140e06dc42a78aa65207c2770495e2b881a915ee0bd42aef89606014f1785019605bf49011fc31fd9c0f4793b385df179ece07a3b197c0cfa3fc80634791961b38572059a1ae386f9123c09bea37221c440f019c3799605de47f0c7f670287e63e01ff4904df179ece050fb197c0cffac4031a3c8cb0d9c2b902cd0d71c37c891e04df51b910e220780d01bc382e55259))) (WD 70 (WD 40 (wfZ 0x2604e11bc035f47582c112004b6788a5e86e1581c1721a8130320d82597594fb7d084f7913f2a5c133fab9b279e4c826fcaf1f571d6dfc94ee301c283c3f0c2d5c05d4265c7c5c725c5493c92978c6394e8603ffaa7dd49b823fe1f24b3579e34137e3c796a073398c9c3a614b010848478638b1567269e2b1c0296c70704e0649f8c5fc596041f98ddb649c5963c133f4479f3a79a2e6826fc82f1e88f1dfd3f80dac2056c1007c249ac3b94c2a23c045942027c5649c9145c4875c184fc3953f859270408396649118fc5197020fe9ce0ea54f04cff1cfba9a532f2fc20fcbe3f1d417960f1dbe1fdc2e380cb08323c5f9c8e255c1b187c9e31742fc619a1d697ef9d7be93e38267e81dd1cd3a0140fbe41e2875835e63c49fc3178802e35a58540e0230821d634029238e0a0171943826c2141ef125ab00f193c86d9e49ed53f9783ef89014f4fc1c78f2cf4bbe063c98819099218278508879ff8e78c394b84f8abf243c056d7e258190a9eaf27ccde70305b16a0a5fefa077f622c137e9f1fbe3d47f2ccf281c0ef87170bbe054c2948cb51d16044c12d78de6e4fe786d608d6afc5d72bc479e1d410730bff82e820dec266731703ef95f1e0b8f6dfe5c1f180f0a0f8695c282e02eb087e8cc5c7296027b071786deb938cf0b17047486e0c89d3f85ba0c5cc58e09bf9d3e4dde8143f620504dfa4f1f77a8efcc4fce665e1c0b0b77813a4248e32c716978257c039e0963f4657f0d8f01eff807537e285fc1ba1eb82d7e85f271e815fec424eb1c0fbe978fc7a8cf98a8b99ef0e130b8f028504071ec7160f04c7012704b1f454fe1b1c07ebc037c8f0e0590d40984b06c297a126fe413fe43bdb76f04df9e397e787d83a7387b84d86a8e438e7097023153725de31235b8760c80e09c032402f1a1f497b11eb9922e2f138590ec4028b9ee079fe9b3de7dd5c304df9b78a7ae09a139dc97f149e20138de7e13cf8091611e78b00a497b8d09e1cc5786014120743bd5f1a1f232f12257c912bdc47472cf703cff4d9e42def5e93693cef5703ef9b78a895e183573b92ff409c2a4f0d0b7c442de23811bd5c92f719e6c35e1f18fbabc197147abe143f4a9e1727f33570bda7ce4a86952ef2eb3e3a8cd18c71eaff8af0bc9fc1f0ae396df620f08038a6ac099f318f57924b86372e14f5f100729a5c7a18e58e792e19560b609672d125bbc21ed245c3e107f3c390ea0e2db0e587941421c871cb15a78625daf724ffa41f8a5a4e05c47a9110e38c1384008078c0a063b024f41abde8b7087fc0b3e5832647a03fa9c362a9f7526e079f86543e4966af3d7826fc78e8fd0398bc64e1a5e2961a11e18e2c559c9a78ac7009ba7c5ba5a7383a953c0f3f972b2fc9c73eea6c7c137e5f156e0c17d05e5bbcb71f171c30c8f17e723895706c61f278c5b0be3724ed47f2e09ff0816fa6029e9f071e39770e2767818f3c41aa720e7bc6f80741e11c55f2fc026e9704c26a936783cfcc4fb0a18705af91c75273a67b40a5e1c122883f0d61c5610c2a38641458c5b11d6254f8939c02c68f12c0c91439d4b2c84f8113ec31410bf759f05a1679907a94b81c7caf1fab1d6dfcd9e180e141e1905e22fc365c6314825c1c5c3493c9297858b046f91e7dbcea597b0a0a2b09ffbacf82d0b3cc83ce62c5a5c0e3e578fd58f6dfcd9e180e141e1a0bc45f86688cc5904b838b86f3727bfc2c58236c770642bcb19a133316e085f285aa85e4e3a1df338ea57c0e3e971ce7747f99df198e19c7c5170d7632dc5b3841704b7e6b783e1f1343c034abf18f2c43409c709ff296d54b793a743ff33a73adf171f038fa6e39d1746fccffc679c33a7c50b86258d6f8b23842b825bf9adf073ff1359e01c24786ae0832288ac87c47fdfb8d9c4aff0ddd0e07de7e7bf3c3fe0fb137da7c6de2bf04385e474238739b819c2c66259e0d1eaa5e30e11751f90f00ff5fbb661afb17ee4381f78fcfcf3c3fe07d95f327c77f12fc4791a8468738dc0670b198d9c0d1eaa5e28708b815de247) (wfZ 0x2604e626d20606347fe3ccc2600578788ae686e1581c1721a8130320d8258bad4fb7b932c213f4990913e04be9704cfaf5b2782ef95e788ceb6f819f29dcc07141e3a3c5118175132e7c5ce4b9524f494bcc6748e8791a6156d3412ee5b823fe1f27a6de0bbf3c7bd41cc39cd387b8578108508e439cb1567269e2b1c028f070704e18ffe317e404791a74d2887b0d3a763fc5e438267fc527925edc20904cf9e3c7bc58efb9fc218c402b84e4b0f85e15e2c080884109171fe49a1c4f9b8241f71c547c38ff0408356689018fc519748a66e9cc29821d4a9e099fb99f75672fc20fcbe3c7d417960f1dbe1d3c28f80cb08323c5f9c8e255c1b187c9e317b7fa30fa3ac8735a7eff0e684bdf812ff8e099e41cc167900b07de83ca3ac3d5cf127c0c7e2f201737af166b046108eb3100b938e1402e6a1c2d84507bc92d580fa41c65b7bc9ded6cfd3e125eefc1c79797bd33fc0cf8384548c64cb077859444e749e22619f181956c28e2ffe4cdc05a55e25819153ebc9ee8b59bcf9161305e2d414bea6021e77f0b5e9f3b1cf51f033eccf50383be66382a6294996a745822612d79bcdd3f9e36b08d40fea756dd9d14b2c37228277617ff5281dfeed40fbe9e3b18f51f966728181de331815211c8d6a3a28112096b8d8bc9a1e1b50464b2e0ca74f2814b2dce8141c5ccb1c137f3a7c8274e050fc2d7e4f1ee353bf313f39b2f1ae3004e98a471ac71452f855f01cf04b1fa32bf8458f81eff8074dee285e484961b9c8483eb82d7e85f250a815ffbb1c0fbe978ebda8cf98a8b99ef197b028504071ec7160f04c7012704b1f454fe1b1c07ebc037c8f0e0590d40c84b0260704e03615e343e737bd9ab6f0f2c5410bc870f7e79d33c3f098c7013f9cb79152aa80c0794e74bbc550899b7fd5e343ff3420ce241f36439907c138263d5169781e7eeb9ea3cf6420b7f2be286706578f6dfe20f8803c6a3e098f10728af54925e34930f80f0bd5047843e557c29fc1fd2fdb1bfcbf0a77f0aaebbe079e21f01fede0d7e7e583f8c7fdd0ff83eb9f5ef853c63bf62abc97947c299f01dd8090cb342376ef5d67ee6b333b83a5222e0f3e54df140a7f53c20fd38fdd4265b31d78645c2c44523aab39d14983542dde31565798f29c9fac10eec5c36827f90e10bc9f071e79670d6787f1f59edfc849f70aec2c747988db9c360262f6157b784bb025fb81e790f50fa36dbc177cf3de029e3b2f34e3dc29921390ee595674d3cac7013b6fb849632a800e31781ba09ffc3150feeddc0f0a1cb07269c2cb08843c30e2c2ace269e158e0095b5c6713b9a65d9dc147e54d553e9dce0e099f4e2e70499d09978cdee2031da783d8a0c0be35f0edf8c4f9be0984d78462f1bfbe318bc0def927c7791863cf5d6402be20f0b35e0501b8f127d862f0802e19ebc092b830eb0d00a2471c0a0170ca1c09b08283de125ab000731a648118f2fe95bb59bf8d7873704ff98c0f3e312c1e071e47952fe28d7798f818f6bc605a6b7187e68c523b8518e65384ed1483c94a6032dc712c0cbc9efdf59bcfbbe1305e2d410bca9e083cefe16bd3e7639ea3e067cefea07077cbdf24a4cb53a2c113096bcde6e9fcf1b5846335fb76fdeb2c3eef09dd84ff2a7041e77e06fed40fbd3cec67a8f033e77ea060ef2f790e4d6a74504484b5cd8bd343c6d423049f0646eeb16ddbb858b62c6085e4e9d4e9e057ca1f0b5e939d71014f77d850fb32e5ddc89199632d2e12bc07384b1f8cafc6c703dfe033a47e3961b3b8e0fac13fe50b550bea57fdd8c0fbe971d7aa33cc2bf99ee2f1c3018f63160e098c0498258f454fc36301fae0184bf86ae0832288ac10fc8dda37061fc39c6ce12bfdc381f7cfc74f1e1fd83e626f9a7c64f021c1790e843871cdc067058cc259e068f2a97861c1192cbafdabf051f90ff8d9c257fb8703ef9f8e9e3c3fb07cc2bf34f8b7e1bc87421c38e6e03382c6612cf0347954bc30e08bb51f9243)) (WD 57 JCA (WD 66 (wfZ 0x1306e0982c0277444b681b33cf924c852658cfe13c3074fd0301af2e104cf30f2a4c8b40cd79ff426568ced9fec92661869034088414f3ca12130a79f29a70527ab8cf98ead5fb73ddd05dd30b304dd06bff6fd1dbb45f8267cdf15dd0bb74d333165665ac4eec1764076c107c8a44130c17738ad103172bcfe2df7806c8ee2784b07606469b91318b4a8d1ccccc0ef99979c0ebc98c3efa39f1cf25fa0ab2636cb26981a43a22973198184c260430e78dc9d3abc59c23214f101659617f5117883871c08fc9c0ebf2c0fbd940fbcbce96761fd035e59a1c9fe07f0c5888ccca729024872c66fe8f7e2ca1190a7f644507609c951fe630d979d26af04fea0f075e61bc737823fcb8267adcf25015f1bac836267239cbe710ec027570c8f73133d2dbe4c6f0189b7f561fe4f09f8087e9826f90fe43fadf83579f9ce7c0a78fb087da7cd7e0bf10a8954843ec6e0670aaa26bc9ffc05805e0c9099821f05ec482530e075e84ce0bb7874f7ce74266fb13c0cfb8a3330e22edf205ce90445dbcb2b87bb8363849079971f4f91e320c10bdc0703ae43e17c916e90f20bfd617cf8743c7dfd973c32c117e49e1e1045f85381f407204870cb71387061011d80024cd2e2d8c70a1c916013ba26e603fd0b450b441faf581af3810277097e19ea85a4bd6d63fa0ab6f42c38690b6017220fa23230212233639de4a5e094ea44e8dfe4f2e003009323b0c709c65020feb8277d95559f9d7063c12fe2e3b280b3cccbf2ca203828e459808e42382360e2f17381de29788ee177802dd2f32837ff2aab3f26bc06bc0b3c25fcb8f94059e665f9ca2070639059c11c88e09b071788e780ef95789dc23be01678b8b009c879e878887b6a9f0c9f43fa98de173e1f8a878487f7c5220125c3e08aa084e5c3e052654fe0e8612d200ba2549c96970245c63298f1977a5e0edfcb94c4ef3f8267cbe465c69ffce5c11588c71b2e032c1a48769125e089c19f84ef01ee0da42f9f2e5c317b7f83243f18d02cf0b040f43f041e8f6173dfce646f2ffa2ab43f161247908dc23465967c230b0008483d0bdc37c24464b7eac3e22e11991f90bb2ff836f42ec107471c0ef1fc0fbbee00fccbb00fe22f033d0bb2f9882e4ffa7fe0ff995c6ef131fcbf342e3c71e3f892dbf5a5f23f88defbc0a2b) (WD 77 (wfZ 0x5706a65dcfd7171f915bc32ec827867ff5839797cafd7965f818f1d942a17193f5e0fd7165867a8ad847a1e3f9201c10deaa1261447bb01a41f8961141b84f03827128f189f75cf13471c397ef080704fb0aeb05d7407d08fb0dcf2be5fde9b6fc0cfba1180f141f25e707ef120f008d2317514b027b2aab258de6395ff5cce113fa6ce5d4e74b7e4547e31520c75174da320c34ce1b9e6de52a3f9725f031e4664027140d90ff7c0a8fc949c0ab647bb3912b8f4d82cbc1c4ea4f4f31f96fa63bfac6e3f230397443310131e04e10b84d7cc7c20fa3ca60702de6f645cd3f2131c0c0e49f010c913289c887037c2677890f98ce0fc19153fb7caf054fc147a59049f299e2b9c1cbd3f9d739e9cf819f299ea15c1dfc854fc57382a788b9992c89178d06f86d70109f14b2e24b1c56b932cf8cb308f841d9700bf2f6023e5c1cbc7c0d7ab40fb97c03fe5f819f1f2039c7d32e4cb61492b5b2e0bd0868b1799e89bd357cab445d27e4340c81742860e9feeab9e173e3cf5e027fa2e0831fb86ec0e65530d7707b027847403a05ee461c8286c7064bafdd827401e32ebf0aac07fec4829fa6700fffd60b5eafce95cf6dfc0cffeb181f1107f42f3e295c041fc8959ac49d4b827b8551f82eb01e311f71eb1f12c4e24091fbaeb9cb881e0aa432eba0d60e7f4c9f936f1607df578a0f26dbf9d186070883e443f801e0907c2071f16252c12eb83660125c2a67090dcd82f0e2c11dfa388e064cbc03bc7e04bb825dde5e051cad04be737965fc3872fd63f023f1fa05631fa329e23f165c51f007e5690f6719f82a7c16de48272ad8a86887b956c122f00354738410c732e01de3e1af0d79e5c1d3a3f9cbf063d5a07dcbeb1f023f1f40a8c7d27bc47c59628f007ead21e9e178fc822d94132ad150a43d956848b8016939c1dc6383213c22836197803f09da67199cf2f00bf4780e72b4137e5fc3872fd667023f1fa05631fa3ffc4ce2cb9026c5690f6299f39785ce1a78d6e6cc79a972ad871bc00c51ce0fa31fc375f9a6700bafa04c80ffddf826feebf95339f4b416beafdc4ee652d083a8771c42ebe220fe24ce33bf17db81b7c06c603fb04effa3a3387bf81063c03c1bfcbc053e5e051cad049f9389ce397f0e1cbf007e73810fc9d02b18fd32f139c19721cd8ad21ecd3fe2270a3c569e6ef150d3b2e55b091781bb9f88a13c1b1fddd3dc53dc5fdd69ec1abffbf02be29c06fc7481f79df2cf7023fb3e42821b3e4fee09ee21f6027a71d22ab23fee0bd20a8a13a6354ed320311d20b5dc07c24fe1cb80a7cb83978f9e5f831ead03ee5f029f1f40a8c7d32e4cb009ead21e9e5c1b210d153333d150a67d956848b81689fb2d0290f2c81b06dfe5f2949ee6db581f7cbc0a7ee6101871e223f14792d6229839603981360adf0cb8dabc2d6055700beefc3b0b013c2584502661b47771c4fe4dab92a763f74ee0f8a57025f8a7c22fccf072f2de56d5e61dfd15eb627c41f913797c788438483a5f398e7a767f31a443986f0f279c4fe555b8fae02e6c576b7237c6570a5f8a7c1c7ade5aade61dfd2bd6c4f887e49bc87af83cfe44385074fce673d3b3f98d477c191187cc52e4eec249c5595259bc0ffa5104bf206739a0d5e83caeed3127c0cf98ff302e2c5e449e1a0e0c5e270e64a2446e24fe088e1251e49f3d72c78ca308fa47d75b380e53985db12629a1c1cfc9902bf62c0fbcaf2ce69b6f819f55f980e283c9db8477041e101cec593af090e06cc1258717121bd705e2c58473e6e1a8cb00fe98f28c3435f00fd4d510e19f8a4c997c3872f54c7823e29f40671e918707f731e366011f5ce1be891e09bf4dd21c881e06770e0c84577685c07f4ed245009e8380ff75c137d0bf50900fe65785ae97aa76047d93f4379f1ede7871e4d3b3aea40f81fc0df04bc4ebf011f63f3d78377e073bbe22bbb0ef1c154c0c1b7f0f94d3cbfdc207df3c51d61cc55cd389583d8178218f0895824382903504df0d6343e184070c02e72f197088fe784e60e5e5f39ccf97e067db3d02a18f9905c19621c9eb611e8d3fc2260a386ee1bb85424ecb27bb01679389613c1b81978e13bcaebc309e21913907f9fa980ef98b8207dd7a86441cbcafce6be75b7f031f07e027bf301f3909f8427860fc4a266317394b813dc38be3440f48a5f162f090245c78fc4795d78613c400a741fe78760bdf75ea005033f62f03ef2bf39af9edbf818f83f027bf301f3a13f084f0c1f887eccc5e7297027b8717c6debd38cf8b1784073126c8718e4f19b791978b788541abccbe854057f0c173d7ce49eeb7e067ca3c5bc87e4df0378e0d03e1af2127853911cb2be62e49f207232c37f9971784b072f5ce71be5e067d2b204647b16314718e32ae06c17854f1ec2d938731336f89e0dc228361ae6cb8566ab3935e0bbf97632fc38797cee3021f5f903218f92ce059856623e9e8612890f60539503690d3273180b86bc1308e648328b856a7a5813fadb83af483a5a86f3c0a7c2c16fd0e79480af98d7f9333cb1711c405b56944db0c1d7a3e55300c21fcc1ec86f19b814a125986af395e47bc0a7e8c08bd2ce0e3dae55080bfa2d72f087c92f2137c10de4a5024d4503299872ebaaf912dc06a0de32844b0984682f7e5632f58e0d5e5ce51c0a78b66533b2130bd0471253e519311902b0d10d1348f255e02a16ff321e2788506af43e850e7e04fd7f0b9ef9cef029ffb0ef13d2f80f19867e989f423c270fa2bfd56f314b2fe586ff32e2f0961cbc387ae738c10fa5686848f62c629e30f235c1982f0f61ec241a6764dd8097b7c2862e147e2d6d1af0a1fcadb0b0c1f2e2b170652197e58b880871c48fe062e223e0b246b0fc58788091c09bca6c486120700c2b1c267407fe35f09dfcb259513efc8886137e5e365808e3997f8061c788760a38232305991ae1c37c448f0137ca6e2438440f00c3c7c19478c7816735041f96037cc2e04b90dceb825f2f58f0cb008e65f033e3c80ce3d047e23c862e2cc01f9aa431c858123c137ceb99ba438b58139c00c41ce0f431c0255) (wfZ 0x5804e61b54c5229ae27cc4ec406fd5a7199e5bcaa6bccc3e067e10f3156289e47ce089e24b60306ad561676297a0852599610322839c98b301b0fb832c37d61b2226f12c6e0b3d42838f9d4f099eb7ca89be625f819f75be273c93fc8b1bc27f870d84a39d4288598529782f70935f023be250bcf3f8a85873ab9320f02048f997f597912671301c4f796afb4281f7afe5499e659f033ef9389aa4b4c8c0785a61cbc2e19e8510f2152dc0e3094a604fd8942e7958a850d9d64def80f03bc45050e684ef325d481301bf4ef09df7502ff5b826f95ce6d3c97819fba8c4e283960e29d80deac5868e13382ae09b963e474f25ff01803f86e12c1d81942772baec82e183e171203be62c103eeb817fa13018904cf2be7bae75b7e067eeb8c078a0f9d05894498c59ca5813d87178c41922978b1708e0adcf0fe45d7c8a5a497b8ef30d4305ef2ebe0bfe66bb1781f7abf394c77b6fe067cbaf981f1107f529616e223f66c5e752e09ee1318e200cdc67c717847717fd90ec0993a6503a6c7027f2d3c1d793a78de7823f55c133d273dc202be5bac9d3681cb0388a300aead8c457862700de5203d211f2493c06651e8d3292306cf94033e5e08fa3013f1c0e397007e74087e542631d63923022645aba2702e244e9a4ae99702a74fead4cbf06cf54c107aafcf80f04cf9ce69be1e067d5316c238bf2fe2fc06d9fa63dd0ef027c7d133eaef98a797c19142c4a4f87701ff4b8207942c097e6c1abd2e7c69e2de067ca1622b25bc8a4f07b873613d8d4634b9133e0170fdc046f1303c45fc65e083780e2d7d758973e238307975812feb02bfaf03ef573f69e7bc0cf97588d933c8b9e10e1eb0a19ebc8abe02e123f027f135714b351f8d7825bc06b29e1b))))))))
  ⟨⟨⟨⟨⟨⟨w,D⟩,⟨g9,⟨j,c6⟩⟩⟩,⟨⟨b3,⟨e0,y⟩⟩,⟨f7,⟨t,p9⟩⟩⟩⟩,⟨⟨⟨f3,C⟩,⟨d6,⟨r,b6⟩⟩⟩,⟨⟨x,⟨q0,f⟩⟩,⟨g6,⟨J,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨u,b7⟩,⟨b1,⟨S,h6⟩⟩⟩,⟨⟨c1,⟨f6,rowX63⟩⟩,⟨I,⟨a0,A⟩⟩⟩⟩,⟨⟨⟨P,⟨c0,N⟩⟩,⟨k6,⟨e4,h7⟩⟩⟩,⟨⟨Q,⟨b2,L⟩⟩,⟨p7,⟨a5,f4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨d3,h⟩,⟨p6,⟨b0,b4⟩⟩⟩,⟨⟨e6,⟨d9,c5⟩⟩,⟨g0,⟨n4,e7⟩⟩⟩⟩,⟨⟨⟨a7,⟨h9,c8⟩⟩,⟨k3,⟨old62,score62⟩⟩⟩,⟨⟨ubc,⟨uAjx,uCrh⟩⟩,⟨ud9,⟨uAHE,uoX⟩⟩⟩⟩⟩,⟨⟨⟨⟨ucp,uAj1⟩,⟨uhM,⟨uCrk,uAj3⟩⟩⟩,⟨⟨ub3,⟨ubn,ubd⟩⟩,⟨uj6,⟨pluscongrestM3,pluscongrestM4⟩⟩⟩⟩,⟨⟨⟨ub0,⟨plushirestD,plushirestG⟩⟩,⟨plushirestM,⟨plushirestX,pluslorestD⟩⟩⟩,⟨⟨pluslorestM,⟨plusmixA,plusmixB⟩⟩,⟨plusmixD,⟨ub1,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBo (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four true (k+4*H) o l a g yy R T v fee):
 0<=9*k-3*l-1*s+2*d+1*o+1*(a%2)+39*i-17*b-3*R+18*H+3*v+17*fee:=by
 have old62:=xyK r pr
 simp only[grade] at old62
 have score62:=zyp r pr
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,⟨a₂,a₃,a₄,a₅,a₆⟩⟩:=det
 refine uDwT (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restG:=((g-yy)%8)) (restM:=((xr+uu)%8)) (restX:=((xr)%8)) (restD:=((xr+uu+R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r31;omega
 ·clear*-r17;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear*-r38;omega
 ·clear*-r39;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-r18 r19 r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pd;omega
 ·clear*-pc;omega
 ·clear*-pe;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-old62;omega
 ·clear*-score62;omega
 ·clear*-r26 r32 r0 r11;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 ·clear*-r40;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourM71
end
section
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def wcZ:=tree85 jP (fun i=>[jGW1,jGFn,jGy0].getD i jGW1) (rL8 [((fun t=>jD (t%268435456) (t >>> 28))),(wBu),(wO1),(wBB),(wEf),(wAU),(wAh),(wRb),(wBn),(wGP),(wYV),(wAt),(wBz),(wb7),(wBy),(wCF),(wAo),(wN9),(wQH),(wDO),(wHn),(wAw),(wDq),(wSk),(wHY),(wDB),(wBT),(wDz),(wCb),(wMN),(wLV),(wId),(wDR),(wQP),(wBf),(wBg)] ((fun t=>jD (t%268435456) (t >>> 28)))).get ((fun t=>jD (t%268435456) (t >>> 28))) 6 2 6
set_option maxHeartbeats 14000000 in
private theorem uDwl {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (g6:0<= -g)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (a5:wpY k l s a d o z i H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (c5:zh4 rA)
 (g0:qvx R T rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (plusuu0:zHu uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
   jFAi
  (jP 43 (jD 262789 0x39803bfe0af) (jP 52 (wcZ 0x1c2d5eb11bb09f008e9fc07f61177e3bdb141354b095b89be91ba86258e4ac6ec727b174d6029e6c08f80a41c909e0754d313265804e827c0b591e4986f011ae49f1076093ca3293e3b92b1d1f23f1342a428057c3f739a1db63b0214442610d7df0d8e3798bfb602c14b4f0a0b1900af868d751a0ec59665084288815c96698e678c52ed00903b03d194af819f0d19f26d1b9173f620852965080721c637824968e4792e56a8a705d00a107035e1db1ed0bb231042b4d382c496274a88670d0ce67bfcd3edb81342cf556057c394ff6c114238557912c3b027b18c012c84d974421298bc4b1c8f6ab2061e1ab3f9439d12f1e8480b0dea00478c1505562ea956723d3e4e77f495f71408fc3b4faa6989932c0a9415383eac98c9b4396032f61800ea0ca4242cac4a61637646f1c6f095131e1da0dc83602be2637f43b6c760428884c21afbe1b1c6f5e5fdb0160a5a785058c8057c346bab41d8b2f4a10991b03f92cdd14c727d14afda035f0478f261c0cf86acf9368dc8b9fb104294b2840390e31bc124b4723c9b2b545382e80508381af0ed8e5a17646208569a705892c4e9510ce1a19c9f244ffadc09a167aab02be1ca7fc3d16eb2011604e50593d52232c9cbfcc14960b3c295f8a1909d8c859b00ba4191036b034d319d0f368bc584815f85eb764c84866ab1d1f10c0c0c30700d8783c12231cbf90cd995cd3e43057882dcccca2b1b10c02a1860e01b0f0782446397f219b32b9b7c8662f141b546a72490447600060448672ffa353286e3790a54ffa3696a482bf45f923e51e178970901203e849142389ebf6479c7e13e0afc3b4fdaec23a2d0e3781cc5c220d00a45ab623926723d728f2d057e1725ec34f0e031c445e299806f604477ec872c5c0d60b70a670f9bdf9e80cf1a81ae1d23f12ab9804c97968e248370105fd03a06b8b62a787614c158e4fd3ce8f52882543843b2645a0e16296288810110c1c0fc323c0be932111fd555ad9228151430e3fe4c059ae41a3be6cd99820e42cc1583d2078c55935c1d6c3f03f1c4fed1fe0790b860a5829737988766f28b42446e26c284a1ae1a0d1c4fae7a0d0b702e05e6180b4cec9915588a652e4bc5888e6e80b09601c71fe6712c423916e04180bf168110f0a87a5f5aa2c2850051334190516389f2224a420c07283550a0ae62945e24e9cbfa749830762a0c13d28bc4ad38ff4e93060ec541623dcc02e94ab6620a1260206088b212e27654616224672febc6246cf456a1b0fe375ac1105795c1700874e27e811fc703ee3787e130160cf561aea868371d62e120af2f0780874e27e8239f381fe31f1a0b005c33d465bd50d45e356c2008fe5288b88d189c263581c2419c8fa8c4e30ec59b039c0cfb0b6a1e09c4ea978842c17093b0df8c44b0442b0c4713e662f28fc0e8abe8320fa3a2bde4391cc5c220d00a45ab62392672fe335def0b415f860175b5688f1006e55fdbf0c81ac741d0424a8ea381ebed754782df0cc1e57) (wcZ 0x69e0f23e78c12f8082881a890000092c35f45c17804f05c478e1fcae72b33683b2ff0b96ac6264c8647457011485069c4c15c9c1a1ee71fe037c6c246ebe42d33ac83b1658a26e000b12cb05e239cbfc38d301e4fc851071e478963d8a0281320c7148220a8460085e0b8e4fd58c47b44da0cc6f91c4a450ea5788834144045e0d1c9fbe920549341447c723c4b32c05154bbf1483609488c010bc123393f3f1d8a4f3868348bdab1899321602bce9b02a9498d0e9628faa72eee387d07735940ce027d1c0cf0da1eb55658a26e000b12cb05e238e38ff38e34c0793f21441c51e8b7be41883a8763e53c4f957148210528a127272fe398f7be0b3c377fb264702deeee07479c9f2a7e624f1e425271fbd9f5c09700b819e01407261c01c71be04fafbea6dc5e166acbf28cba7888c8e3ff3765e04b805f033c377b8c05bf35c152d9392e6f309624b9b671ff36dc04fae06785cef64c864745704160d026c338a8298602c4e1b1cbfa795c0be42d338c57dc033af62c684d99d514cc169cd8e5f4c0cf5c2e06785eef64745704160d0220fe2a0d61842c4e1be72fe9e5702f90b4ce25)))
  ⟨⟨⟨⟨⟨⟨w,m2⟩,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨t,p9⟩⟩,⟨⟨f3,C⟩,⟨d6,r⟩⟩⟩⟩,⟨⟨⟨⟨b6,x⟩,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨h6,c1⟩⟩⟩,⟨⟨⟨a9,n⟩,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨N,k6⟩,⟨e4,h7⟩⟩,⟨⟨e8,L⟩,⟨a5,d3⟩⟩⟩,⟨⟨⟨h,b0⟩,⟨b4,a4⟩⟩,⟨⟨c5,g0⟩,⟨d5,e7⟩⟩⟩⟩,⟨⟨⟨⟨a7,j0⟩,⟨score62,ubc⟩⟩,⟨⟨unX,uoX⟩,⟨ub3,ubn⟩⟩⟩,⟨⟨⟨ubd,plushirestZ⟩,⟨pluslorestU,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,⟨plusuu0,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwm {k l s a d o z i b yy R H T v g m xr zz rA restZ:ℤ}
 (w:0<= i)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (b4:wq5 R T v rA)
 (a4:0<= -1-d)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plushirestZ:0<= 4-restZ)
 (pluslorestZ:0<= restZ)
 (plustail75:xBm g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYE k l s a d o z i b yy R H T v g m xr zz rA restZ)
   jFAj
  (jP 28 (wCM 0xd1bb121001e9ffc) (jP 18 (wRE 0x4cd96ecc018c4584c00f1faca812f) (jP 15 (jD 1049744 0x9c16490c13d1141dc0144b2254564a20cb459453cf278ee1600ff) (jP 18 (wbM 0x2123a9ad1a33015958946273c9ce027bc097) (jP 17 (wG2 0x2045832605948b8a279a158e3c9fa5608600ff) (jP 29 (jP 31 (wFc 0x2322022c000027273c5f0d6011f) (jD 533386 0xc94bcd43ba590d1e3f80ff)) (jD 935184 0x63b976e5b04875248ce5619f49385c33f78ffb56c05109e)))))))
  ⟨⟨⟨⟨⟨w,j⟩,⟨c6,e0⟩⟩,⟨⟨y,f7⟩,⟨p9,⟨f3,C⟩⟩⟩⟩,⟨⟨⟨r,b6⟩,⟨f,⟨g6,J⟩⟩⟩,⟨⟨u,a1⟩,⟨c1,⟨a9,n⟩⟩⟩⟩⟩,⟨⟨⟨⟨I,a0⟩,⟨k6,e4⟩⟩,⟨⟨e8,L⟩,⟨p7,⟨b4,a4⟩⟩⟩⟩,⟨⟨⟨a7,j0⟩,⟨ud9,⟨ull,ub3⟩⟩⟩,⟨⟨ubn,plushirestZ⟩,⟨pluslorestZ,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def whl:=tree85 jP (fun i=>[jGDr,jGy1,jGW2,jGND,jGy2].getD i jGDr) (rL8 [(wBS),(wJ4),(wRL),(wCH),(wN5),(wEv),(wIm),(wAN),(wCZ),(wAT),(wBz),(wJB),((fun t=>jD (t%268435456) (t >>> 28))),(wF8),(wGY),(wHe),(wTy),(wEt),(wKL),(wEo),(wB2),(wGD),(wEI),(wA3),(wBQ),(wBr),(wLe),(wDR),(wDS),(wDt),(wAh),(wLa),(wEx),(wBy),(wAc),(wA4),(wEy),(wAB),(wF2),(wGu),(wAb),(wDD),(wXf)] (wBS)).get (wBS) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDwp {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:0<= xr-yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:0<= d)
 (c5:zh4 rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ)
   jFAk
  (jP 54 (whl 0x3232b15145cad898303c06faf8837223d3755e17bcf2630e7279fcf2372e025c417d800a70ddfe11816a58ce023188023b81205866258f9ce4fdc4d0a81203d27f80d1ef6bb663a3a9ea66805fd48928cb5254023acc1c143749e23994e2d8e5fecb51ac05f9a8300a7119dec18694838a58a230204430727e850ef94c03ee708aab304001e6089156679c4f948724200b0be53c050df269aaee22091dd06a754f3e87e283391f1227c5c3302bf0b9af67edbf02e600dc258780d0025439280431cbd612e79d82e441f84d602ffce7ff6a10340df832af88d440d282bb3f060c0b843d8c488d8ea1c283b86a1ab9bfe0d4385b0690bc01858443033a8a0da0c08f4291c20d440a011d01af2d143b299b82ccd60ee73ba0ca0cdca1e10604bd405f896c760c1708152352f81a0152dfa3b1383501c251c9fa86a428c8cc168201002050a076bf78118739f3807f2f6411e7419008f6dde9a4e9c398f8e4f1f3e7145133274e36c0439101780412080a714d6e170120258d2df304222c0e8096270031ca0600ff0b586627c7a339bf4b1d43da307810d5eb842055b2ac07fec4500cee022c156a2024027cbe5ef39a6e09b3639bcab2979c4fb015e4b814e2729c4087580cdf0b864c743f062381ea501e4fe2b4b8dba4e64e0693029235244a470651871d0b4213444a8845b397f31c94992d20b43a5dc454bb060909c74f403fafd20a1a440600fed8c0a6d7bb19fb4727f9e988534fc08fc606387c8f98e04f27d2898271c10a60db303f6803c5a23ca0e3a26985c9ccc21e7b0cd50087fc9d3c73fe4b8a3942702a04843fc90fd41910e5b827636f3b7807fb78a000465410ac02a78b7954c116013ea8cd94534e26415ab8f0e48e6fb79e3c067a2b814e2c1fc68c1c1e053cde29ea25dc74e6e9877ea06100a13077109de7cefa376f4268353ce97f5cd25e04384c8a63029c0628e546033e260c0f015ebf9cdc80c854fd573c24e4bd23931cbe7f3d0457c087105f031c393bdcc043c78044620c8da7d16a32d95cac99c9ebbc1590c6047c606386c6f30e053de108848c45e5dd942a6739c9ef22013023ec0c700803940d4cf7014efe23d28dc8e113298ea44dccb492ce6f5f9d428c782ae1917ea2ee1f638709bc940803e1608025141cfff1530f4103d70acaf69830892deba8220f20085a89a0b4c250d7c5f07e1339cefac8a80af35302170e89e12c3434f403fa3ee010d2005007f2e3c1bda3c70673a1cbdea378915f023e1c0c71048e7035e869ab13e297c8600612c0ef909618b866157c44b027ce9fe5e05f84ff0932210feb4aaeb3041cc54384e85071146af1e8548b91cef9d3c860e0abc341bb060561418d06ef01063011068409b61c695011a8582268e4727e471a0f0db015f01f8bc8c2d813f0616cb41504c00485163b4133248fdf1c9ec0739986b031c38139c141c7d14aac0d8924070713033930c086f434cace6ff018f2e08c0c78741f60c08c86ccc81a151168202082011461393f28d19460280bc04150d9810942a22d04041040228c2727e51a328c0540f1c0a2f1c9965828bc04070782c0639b060519c80c676727e7c7d94780e00e51) (whl 0xc8caa28b9d059c5439a87340b6a1c8228059135e086c543915c96ca1fc4d289bb512d642044259c7f572ea1c0c78254024053c5babd6b5995f9cf3cf227f019f3ccbc5a7c060e7a109e80b2a7edadd0f89b7bbef266397d89d67a213814e32818029c55a7b060b31b097923002360051a18a99e1a7393f865c46c81c51e48f00182b241c99c2d6b8142afb808800f04fec37e1af820e320b0a572810cc8c2ca03b8e57e159f3c06661acf132106941428ea8a0fb41f44c033c1304480507e50008f8cacdbd0112396582441ce5f163683ec50d405839b021e0a20014e2bcff15a5c6d1c53c526303400bf8a61c30614838a348017e60ba816526e072ca405cc73fe2829302fce45ce817e294dd830485a4c0edb6633c1206d02c013c440664fbc8b0920c412788ce72fecf218c7bb9e4462821cbcb181bc03e19f3f0821010616801af01f0b581ac96ec29586a87041c60dee73bf1d8cf8eb5567e826c9ec1544d790419892e3418886ae782341589cdf5b9e860c15785ed7ad13815759820e62a1c27428388a3578f42a45c8ec7f218382af0d06f697341531a98acbb014c621002a6b4f0001fe5904bc261119d1fa9e1dc32b8751760c0f053c69e23f62f98c14f410020df87bc7a1f83a11f9cdf8869e474e1c0be025c408fc5ab00ac1a1e91e2881a0908c0e9860458e43110bce6fcac7a215ccaf21bc5ed2860c175c1669b0cbaf1cd460829b1e3618b4cf874ee6ff2e39b1c3d68c0862800c16120f8ce26ca842ac2080b8dce97e1d62e0d43d316932212c903b10206c01663b00b07745b43581c818b9cefb1d1db0b3a071075b04daa7c56ea675bf802ca127c50a7c40075b801a1904e146737d6e69f44782df0102495124ce37))
  ⟨⟨⟨⟨⟨w,⟨m2,D⟩⟩,⟨⟨g9,j⟩,⟨c6,b3⟩⟩⟩,⟨⟨⟨e0,y⟩,⟨f7,t⟩⟩,⟨⟨C,d6⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨⟨x,f⟩,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨h6,c1⟩⟩⟩,⟨⟨⟨a9,n⟩,⟨rowX63,I⟩⟩,⟨⟨a0,A⟩,⟨P,k6⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨e4,h7⟩,⟨e8,L⟩⟩,⟨⟨p7,f4⟩,⟨d3,h⟩⟩⟩,⟨⟨⟨b0,b4⟩,⟨a4,c5⟩⟩,⟨⟨d5,e7⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨⟨score62,ubc⟩,⟨unX,ull⟩⟩,⟨⟨uoX,ub3⟩,⟨ubn,ubd⟩⟩⟩,⟨⟨⟨plushirestZ,pluslorestU⟩,⟨pluslorestZ,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKC:=tree85 jP (fun i=>[jGy3,jGy4,jGy5,jGy6].getD i jGy3) (rL8 [(wJE),(wB5),((fun t=>jD (t%268435456) (t >>> 28))),(wAj),(wAO),(wEo),(wW),(wCW),(wBF),(wCh),(wPk),(wNS),(wR9),(wBy),(wBs),(wAo),(wRL),(wBZ),(wJB),(wBw),(wTD),(wBc),(wFw),(wEZ),(wFW),(wDS),(wCT)] (wJE)).get (wJE) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDwq {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:0<= xr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:0<= d)
 (c5:zh4 rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYF k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ)
   jFAl
  (bKC 0x5c60c142ec8f22e020f004be0491a49a22003590ce8680cc2d0e8fe4f3901e6e1aebe6ad7bb6f8c58b43294eb4eb5280be9d62349309829d459a076f21fd6c5407119257417453399d3a5660cb80901ca89c2f6372cc6c25e68c008d80146862a67869ce47e19711b2071479a3c0060ac90722fa560e296288c08110c1c8fa143be7300fe7b2c52a2520ccf04054b8c8117a443f150e153906e70fe6702931f0980f3134e5a1a3e81fe3dfa11f647e3a1b4a31342c7eac34386c67d9123055e220ce1ff804da6af16fe24fe49b8d57a0091aca8a42e2f71e51f28d19ed43c4b026223230720f2929cd35608a067b3707359f14b7293b38fe53f1ca434305de29dfb2238d1e40864711400b103a0d721a8af423200805a0888e77d1c0a22591a3c4548154112dcc8a06d0351806726d82a81a1803007e6f9c3e2e068e68c8e8740c1a439e6023d7f1098c029c4bafbd8e0af67b0959e18200905a4e04186c342e9e24d8e737c890672b057e1c53dadddb4f91798bf18219819814633cc2086b31dcc33858b391f6437da51e15fcb3603d9fb80a77f11e948e4708994c75226e65a496733afcea1463c15f0ca5c7c6f9df34e015cf85f30e06c978df227e0c3c9e659c24fd3c4396973a3ef827f44d49d905bc4b8fdd7859a6c32ebc73d1820a6c78d862d33e1d3b99fcb8e6c70f6a30218a003058483e171365c215610405c6e747f0eb97069bc8c86cce81a151168202082011461391f28d1a46028871121604cba822132034a2054e1286be3b83f091ceafeaaa981012940ddfd1216064b430884681428215184a1af8420dc14b1239d5fa1d54c7150387f2023e5e02ce14853000ac5828282858eaff55f809ddc897016b658605450c3a3f5aae01a6fc9130381c3956af0ae0203146413c1a0cc6b24f79ef426b0a9989cc484e4efe73be0e35a305de25b3e6ad7ac0d602de78320126dd9106c800003f46ce51ca22cdaf8bfa5fce77ca418278dee0b3886bea3132dd4f033b035f0f5f3c83048900250e5706ae035f092d0074279be836431fc1a3c06bc727ea5f1ebe04b61388030be8a38851a8322bb0c4c312e95079889c4047a19c622510880474060d9ff1dda3c1dc29ce678811c41ca6c3ccbfc4404f95c0bf1393d70920acc4281851f01047de03ff0430e19e95c24402a232b02ed0430d61377c30fc27fc8bcce6fce47e7870c1c1e1472345f660f4150fc480de048693f60805410268121907881f02bc7b116cfb6723eb0d21f034b959e0413711021d70337c2e1931cffc188e07b14078bd4c042b07087c27f08218000800e197b808a41c218f1337635bd2113829c74ffc21eb050c6042bb16ed05327642e08e0ce3ce87680a7ce2860a65182460c5d178a6f15a036081c988e77e7021e4a7847167011f4c033e298f93c0be11568a808f8c5c96125455302803f31cf872489f8289d0e8a8d2b01450d2047b2206780921cb0a42e4fc259305f140291c063e009c8c08c243a54f4273a3e767a27b057e1b879e15ba7701dee22318440822e2774b51954d60534b0c9bd1a399cef2560bb87a0e51)
  ⟨⟨⟨⟨⟨⟨w,m2⟩,⟨D,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨f3,C⟩⟩,⟨⟨d6,r⟩,⟨b6,x⟩⟩⟩⟩,⟨⟨⟨⟨f,g6⟩,⟨J,u⟩⟩,⟨⟨a1,h6⟩,⟨c1,a9⟩⟩⟩,⟨⟨⟨n,rowX63⟩,⟨I,a0⟩⟩,⟨⟨A,P⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨h7,e8⟩,⟨L,p7⟩⟩,⟨⟨a5,f4⟩,⟨d3,h⟩⟩⟩,⟨⟨⟨b0,b4⟩,⟨a4,c5⟩⟩,⟨⟨d5,e7⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨⟨score62,ubc⟩,⟨unX,ull⟩⟩,⟨⟨uoX,ub3⟩,⟨ubn,ubd⟩⟩⟩,⟨⟨⟨plushirestZ,pluslorestU⟩,⟨pluslorestZ,plusmiY⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwr {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:0<= d)
 (c5:zh4 rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain h7|h7:=h7
 ·exact uDwp w m2 D g9 j c6 b3 e0 y f7 t C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
 ·exact uDwq w m2 D g9 j c6 b3 e0 y f7 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
set_option maxHeartbeats 14000000 in
private theorem uDws {k l s a d o z i b yy R H T v g e m xr yr zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:0<= -yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (c5:zh4 rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain a4|a4:=a4
 ·exact uDwm w j c6 e0 y f7 p9 f3 C r b6 f g6 J u a1 c1 a9 n I a0 k6 e4 e8 L p7 b4 a4 a7 j0 ud9 ull ub3 ubn plushirestZ pluslorestZ plustail75 bad62
 ·exact uDwr w m2 D g9 j c6 b3 e0 y f7 t f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
set_option maxHeartbeats 14000000 in
private theorem uDwt {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:wdS g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:0<= l+o+2*T+2*g)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (c5:zh4 rA)
 (g0:qvx R T rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (plusuu0:zHu uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain g6|g6:=g6
 ·exact uDwl w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L a5 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX uoX ub3 ubn ubd plushirestZ pluslorestU plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact uDws w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 bad62
set_option maxHeartbeats 14000000 in
private theorem uDwu {k s a d o z i b yy R H T v g m xr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:wdS g yy)
 (u:0<= k+3*i+T)
 (c1:wds a i R m)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (e8:0<= -2*yy-2*R+2*T+2*g)
 (f4:zf8 k s a d z i b yy R H)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (e7:wzi k z xr)
 (score62:zhU k s a d z i v)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (plusuu0:zHu uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYG k s a d o z i b yy R H T v g m xr uu zz rA restU restZ)
   jFAm
  (jP 30 (jP 16 (wPf 0x14e2fbdf88ffb3ef0121043e2d74cbb337a14bc2d8ad86c8b2328ecf17f100de8dc087) (jP 16 (jD 533392 0xc70a49c732cc4819820a3c5e00df0087) (wLQ 0x234e8b267450d65cc6487322458f17a01be8087))) (jP 33 (jP 26 (jP 13 (jD 263301 0x8801ebff3d) (jD 533642 0x6451982ac41a3c9f8ef97d)) (jP 39 (wSt 0x165c013c64e00030d78f94c348120825a40d3b1d7a7ee80d7) (jP 13 (wDO 0x2b0c1f20e0281764c9380621c44e306f8ec04989a1e4767d92ce027ed7d) (jP 16 (wJ0 0xc6f2c448d083d2c1c500c645c14ec79ab810fb27d) (jP 16 (jD 394129 0x9a033d2118872550c80492cecf35810f4087) (jD 394129 0x9a033d2d18872550c80492cecf35810f4087)))))) (jP 27 (jP 26 (wMK 0x660102605c007838f37d03fa) (jP 13 (wNa 0x57860facf814bac1f017022747017701f7a2bf040222219b0ed8f37f0833d82ed) (wH1 0x2b0c1d6702ad60e0281068e0ba041d15e1d0e90f23cdfc83360ad))) (jP 13 (wB7 0xac31c03c23c51c6ac55c00413c03c8b889459c0c82c80c59c2677fe1321e2bad8ed) (wBK 0xac2d30642c8a7341c05020c19254269a38c0c0980f58d21e59dff8f932255ef2d)))))
  ⟨⟨⟨⟨⟨w,j⟩,⟨c6,⟨e0,y⟩⟩⟩,⟨⟨f7,p9⟩,⟨f3,⟨C,r⟩⟩⟩⟩,⟨⟨⟨b6,x⟩,⟨f,⟨g6,u⟩⟩⟩,⟨⟨c1,n⟩,⟨I,⟨a0,c0⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,k6⟩,⟨e4,⟨e8,f4⟩⟩⟩,⟨⟨b4,a4⟩,⟨e7,⟨score62,ud9⟩⟩⟩⟩,⟨⟨⟨ull,ub3⟩,⟨ubn,⟨ubd,plushirestZ⟩⟩⟩,⟨⟨pluslorestU,⟨pluslorestZ,plustail2⟩⟩,⟨plustail75,⟨plusuu0,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwv {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:wdS g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (e8:qgx l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (c5:zh4 rA)
 (g0:qvx R T rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:xBm g yy R T rA)
 (plusuu0:zHu uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain e8|e8:=e8
 ·exact uDwt w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact uDwu w j c6 e0 y f7 p9 f3 C r b6 x f g6 u c1 n I a0 c0 N k6 e4 e8 f4 b4 a4 e7 score62 ud9 ull ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plustail2 plustail75 plusuu0 bad62
private def bKD:=tree85 jP (fun i=>[jGBD,jGy7,jGy8,jGy9].getD i jGBD) (rL8 [(wIB),(wAO),(wXL),(wF2),((fun t=>jD (t%268435456) (t >>> 28))),(wB7),(wRK),(wGS),(wV),(wDg),(wGA),(wB0),(wKD),(wD1),(wIO),(wMv),(wbD),(wSd),(wBW),(wRl),(wIU),(wCu),(wJg),(wEp),(wAo),(wCk)] (wIB)).get (wIB) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDww {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:wdS g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (c1:wds a i R m)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (c0:wdo a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:wlu uu zz yr)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (c5:zh4 rA)
 (g0:qvx R T rA)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (unX:xcZ yr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:0<= (g-yy+(-1)*(R-T-rA))-(8))
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
   jFAn
  (jP 29 (wIB 0x92027effd) (jP 16 (jP 47 (wAO 0x25818a1937bb1400e040c0070714321308b110761b300aec186061832a23584023a1f26f896987f70) (wXL 0x9b85b60518946e2fbc6e01a882e56d921e41a9aa8c0685a217383242dda3ee4599d0f28c08f8d791b810f)) (bKD 0x38ad4352a54319a54741d0a8200c13a101be294e57d128d6aa1367b8cf4ae1238a20084b8110c606c44318c297395fd134351ceee447806f8f3322a5428cd2a3a0e8542613e57ce87e7322464a1aaa125fb19d2b1c83b15c24e150d39d0fcf3708e4c0d6a84f6ea950952f184740e18918ac470df8ac72be4158cc17836823a85b5f490c6701e9548c39171cdfa9904815491a2a1253aa54319a54741d0a824e07f20f81843e75fe224974a1aaa1533b18e92c7106b109e07f93204c298ebfdc24bd28196a8573e4b4cc5807020c00e098b12d08b033482e0183131b2b47144b3a9f4462316a5a0752e7a023cbd0993b52654a850953c55529243145230b2111233b5e62712ea2804fc2b8f154e254549590a405112075fd098ae85013f0921ea2a5428d40d5cc0544860309212200483854763fb29d114027e16a7ed254a8536ccab2c4801614489618aef7395edac09bceb1404fc2c3f954a87209b66559624189a28912c1ad739ded2bbe0179d62809f85a7e39199c4e230209c3e231581c6a2b39df413a1006a73d84e6183f99202b28e59ccf2cbdf4c087830eeb5152a1d2d600644a280080828ec7e100a0b5079bf47ef32f126e9c898028e5c213f46e37ceb7af2be0de1382b9e043c3557d54952a18cd2a3a0e85412703f8c9c24e21f39bf45888a5e1550ad9e46031c21b0b80f2c76ba5f04dc0208e2820279cb504cd082062223b284c77ae43708e429c737ec4d80ec0abc04192383527eba34044f22408108760be601e12739be2a81230ab12cd010f0c97e60fde75e04d1792722600a397084fd1b8df3b1ebc5bc270573c08786aae35c3c0024131118101d05e0040385c76be06986ca021e16a7de49851c1c62e3739cc61802474727197c1f130c8c26864e0c32878ac8673a3ee3025e7fbe3810f1351e85a4ca950a09aec5aac9658014498a0785490a3bbfa9609963809f85a7f8654f8b5595c9a0151084460f0a90c5ea53afedab80da22a027e1a1b89c117ac3677205077145e51782572101a86b43f819e8680e7a753c9913fa8bc25788bc09f8945f8868a9f90eccaa0884aab400eab40e88a28529a18878899d6f9543bb3b039e02009262293e7a67b21803f74e0acc7c1d3dcf06726b2a3151e75826c86b240e529440743e7b3a7015f3c33c0738a03e5d)))
  ⟨⟨⟨⟨⟨w,⟨m2,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨y,⟨f7,t⟩⟩,⟨⟨p9,C⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨x,⟨f,g6⟩⟩,⟨⟨J,u⟩,⟨a1,c1⟩⟩⟩,⟨⟨n,⟨I,a0⟩⟩,⟨⟨A,c0⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h7,⟨c4,L⟩⟩,⟨⟨p7,a5⟩,⟨f4,d3⟩⟩⟩,⟨⟨h,⟨b0,b4⟩⟩,⟨⟨a4,c5⟩,⟨g0,e7⟩⟩⟩⟩,⟨⟨⟨a7,⟨j0,score62⟩⟩,⟨⟨unX,ud9⟩,⟨ull,ub3⟩⟩⟩,⟨⟨⟨ubn,ubd⟩,⟨plushirestZ,pluslorestU⟩⟩,⟨⟨plusplX,plustail2⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDwn {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:wdS g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:wlu uu zz yr)
 (e8:qgx l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (c5:zh4 rA)
 (g0:qvx R T rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:0<= -(rA-restZ+restU)+(0))
 (plustail75:bZNn g yy R T rA)
 (plusuu0:zHu uu)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 obtain plustail75|plustail75:=plustail75
 ·exact uDwv w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact uDww w m2 g9 j c6 b3 e0 y f7 t p9 C r b6 x f g6 J u a1 c1 n I a0 A c0 k6 e4 h7 c4 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 e7 a7 j0 score62 unX ud9 ull ub3 ubn ubd plushirestZ pluslorestU plusplX plustail2 plustail75 bad62
private def bKE:=tree85 jP (fun i=>[jGzA,jGzB,jGzC,jGFo].getD i jGzA) (rL8 [(wY4),((fun t=>jD (t%268435456) (t >>> 28))),(wNv),(wUJ),(wBF),(wCp),(wX),(wRx),(wBH),(wDe),(wMK),(wBk),(wEX),(wDg),(wGA),(wJ3),(wAU),(wBb),(wCl),(wCs),(wKf),(wD1),(wBW),(wRl),(wKD),(wIU),(wCu),(wJg),(wEp),(wAo),(wCk)] (wY4)).get (wY4) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDwo {k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (f:0<= yy)
 (g6:wdS g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (c1:wds a i R m)
 (n:bZG s yy R T g)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:wlu uu zz yr)
 (e8:qgx l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (g0:qvx R T rA)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (unX:xcZ yr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestU:0<= 4-restU)
 (pluslorestZ:0<= restZ)
 (plusplX:qxy xr)
 (plustail2:0<= (rA-restZ+restU)-(8))
 (plustail35:bZKM yr uu restU)
 (plustail75:bZNn g yy R T rA)
 (bad62:6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYD k l s a d o z i b yy R H T v g e m xr yr uu zz rA restU restZ)
   jFAo
  (bKE 0x3a3e40f2c54dca956c768d290742a000306e8406f8a5391f45236aa84deee3bd1b868e4880212e0442181b150c630a5ce47f4550c474bb911e01bf7d2d0a956a3b469483a150586f95f39df9ce8899488aa849cec7746ca20ec470d385434e73bf3cfc1395045aa13efaa55a54bc612903862461b15c37e2b1c8f90563b03e05a68ea16ebd2431a807a452b0e45c72fea740a0154488a8499ea956c768d290742a01381fca3e0610f9d6f888a5d488aa8558ec73a2b2841ac32781fe5c8130a63adf7052f52085aa15df92d331601c0830038262c6b442c0cd1cb8060c6c6cad1c512ce9fd1184c5a9681d4d9e808f6f5372a55b5bc30d1860191285400c0828ebfeaad41eafa49939ad4aa39220c48a13058c42223391f97980d32950a4c2da7d033f5f2ae7c8c184c8b130ae0c9b1ce733db2be3afa5716027e194fb4f8ab8f88c0c13216130570323614e29c2c723ed8b91cbe4ae16986d2e38ef2ee2dc97044125c03f833e0208ce099c257399fe97707bf3baa1bc788ed1a1bb21d05128074400c210528138938529c8f97bbb4c723b806d0ec38313c0d784d331438e67ca48e055e0fbfd21fdcabc09a2f34e84c01462e10dfa371be75bd783794e0b67810f0d5dc6d8580048364230202a0bc00c070b8ec7c0532dd4043c2d6fc14ae47f46dfea2f01a714e2a2f36df41a70221264d693f064d395f18602e0e612e06bf38df45f2dbe3e403fd10f783c0878bcce5ba5884cad182c0806d19ac689481453ecd122de8499c8f68e6c0a3a90fca120ab4cf021e24af8c354c806584111d5fe35f178032aea956d0a0abcb121a0448502184301a08c196669c5f13008fe8340af8669ede2fe8bfad62f00d0c0608c93fa3c583165b8076ec15c41e351521c906a7cfb04e2fc653fd011f62f86eb02be2ca3d2c426e428d02f96db006a105c56d8d0f206a3550a0682d105ce16482dd91f71166717f6da0a388d6e8de0291fbd964593bcb030208146cf359a1cdb03f80a1285ee8df18b9c6f67c64f0f973f40c08788c6e2908effed3e0517c0840a3551b28e10740409f961950d108146a8390204e8152a954ae9ea7810e11dbd4ebd0e778b3753391fa3a08fce740870bc7d52a95a5a0c4b0ac475acab2ac451884519c170d02309447393f592aa3cee45c03717b834b2b01dd7575686c886d62e64464a8ea271bae1e8c0c79c7810e014072a1e07ad466301de32338ec69acd31410482c90d12727c717a8c7c09f16220438740e257)
  ⟨⟨⟨⟨⟨w,⟨m2,g9⟩⟩,⟨⟨j,c6⟩,⟨b3,e0⟩⟩⟩,⟨⟨⟨y,f7⟩,⟨t,p9⟩⟩,⟨⟨f3,C⟩,⟨r,b6⟩⟩⟩⟩,⟨⟨⟨f,⟨g6,J⟩⟩,⟨⟨u,a1⟩,⟨c1,n⟩⟩⟩,⟨⟨⟨I,a0⟩,⟨A,P⟩⟩,⟨⟨c0,N⟩,⟨k6,e4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h7,⟨c4,e8⟩⟩,⟨⟨L,p7⟩,⟨a5,f4⟩⟩⟩,⟨⟨⟨d3,h⟩,⟨b0,b4⟩⟩,⟨⟨a4,g0⟩,⟨a7,j0⟩⟩⟩⟩,⟨⟨⟨score62,⟨unX,ud9⟩⟩,⟨⟨ull,uoX⟩,⟨ub3,ubn⟩⟩⟩,⟨⟨⟨ubd,plushirestU⟩,⟨pluslorestZ,plusplX⟩⟩,⟨⟨plustail2,plustail35⟩,⟨plustail75,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
private theorem uDwk {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restU restZ:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:wc9 o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:wfY a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:wdS g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (a1:wo4 l i o g m)
 (h6:bZm l i m)
 (c1:wds a i R m)
 (a9:wpu o g m a i R)
 (n:bZG s yy R T g)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:wdo a o R T g uu)
 (N:wdU a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (e4:wdC a o yy R g zz)
 (h7:bZ9 xr yr)
 (c4:wlu uu zz yr)
 (e8:qgx l o T g yy R)
 (L:0<= 4-R-T+v)
 (p7:wkh k s a d o z i b)
 (a5:wpY k l s a d o z i H)
 (f4:zf8 k s a d z i b yy R H)
 (d3:qxN k s a d z i H)
 (h:zhj k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:wq5 R T v rA)
 (a4:wej d)
 (c5:zh4 rA)
 (g0:qvx R T rA)
 (d5:zFh d)
 (e7:wzi k z xr)
 (a7:qs3 R T rA)
 (j0:qpJ k z xr)
 (score62:zhU k s a d z i v)
 (ubc:bZC a e i m k z)
 (unX:xcZ yr)
 (ud9:0<= 1+o)
 (ull:qDt zz restZ g yy)
 (uoX:xuc zz restZ g yy)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plushirestU:0<= 4-restU)
 (plushirestZ:0<= 4-restZ)
 (pluslorestU:0<= restU)
 (pluslorestZ:0<= restZ)
 (plusmiY:xiI yr)
 (plusplX:qxy xr)
 (plustail2:bZPV rA restZ restU)
 (plustail35:bZKM yr uu restU)
 (plustail75:bZNn g yy R T rA)
 (plusuu0:0<= -uu\/0<= uu-4):
 0<=6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v:=by
 by_contra! bad62
 obtain plustail2|plustail2:=plustail2
 ·exact uDwn w m2 D g9 j c6 b3 e0 y f7 t p9 f3 C d6 r b6 x f g6 J u a1 h6 c1 a9 n rowX63 I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 c5 g0 d5 e7 a7 j0 score62 ubc unX ud9 ull uoX ub3 ubn ubd plushirestZ pluslorestU pluslorestZ plusmiY plusplX plustail2 plustail75 plusuu0 bad62
 ·exact uDwo w m2 g9 j c6 b3 e0 y f7 t p9 f3 C r b6 f g6 J u a1 c1 n I a0 A P c0 N k6 e4 h7 c4 e8 L p7 a5 f4 d3 h b0 b4 a4 g0 a7 j0 score62 unX ud9 ull uoX ub3 ubn ubd plushirestU pluslorestZ plusplX plustail2 plustail35 plustail75 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBt (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four false (k+4*H) o l a g yy R T v fee):
 0<=6*k-3*s+3*a+6*d-2*o+1*(a%2)+19*i-2*b+2*H+3*v:=by
 have score62:=zyp r pr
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine uDwk (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restU:=((uu)%8)) (restZ:=((zz)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r17;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r38;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 r19 r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tv;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pd;omega
 ·clear*-pc;omega
 ·clear*-pe;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-score62;omega
 ·clear*-r26 r32 r0 r11;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ eu ez;omega
 ·clear*-r32 r30 r18 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
section
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionQa71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQa71
section ProofsCompanionQb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDwb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0<= i)
 (b1:0<= -i+e)
 (d4:0<= 1-e)
 (y:0<= H)
 (t:0<= 1-i-H)
 (P:0<= a)
 (a8:0<= a-z)
 (E:0<= z)
 (e1:0<= 1-z)
 (b8:0<= m)
 (b2:wc9 o g m)
 (d6:0<= k+2*i-m)
 (Q:0<= -2*d+o)
 (b9:0<= 1+2*d-o)
 (u:wfY a d o i)
 (a3:0<= g)
 (a5:0<= yy)
 (j:0<= -l+2*s-o)
 (A:0<= k+3*i+T)
 (d8:wdg T π₀)
 (c2:qnX a i π₀ e m d o)
 (r:bZm l i m)
 (e5:wds a i R m)
 (n:bZd b m k i)
 (V:bZq k a R H xr)
 (K:bZj k a R H xr)
 (G:bZl l a o R g yr)
 (D:bZh l a o R g yr)
 (d5:wdo a o R T g uu)
 (d0:wdU a o R T g uu)
 (d9:0<= a-o-yy+R-g+zz)
 (h:wdC a o yy R g zz)
 (w:weW xr yr)
 (b3:bZ2 yr uu zz)
 (d2:0<= 1+yy+v-g)
 (F:we1 yy v g zz)
 (I:weT yy v g xr yr zz)
 (J:0<= k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (W:wf7 R T)
 (a6:bZH s)
 (c6:wej d)
 (c7:bZH yr)
 (old62:0<= 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0<= 1+o)
 (ucp:wxH e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ucd:bZZ s)
 (uei:wgX R T)
 (ufF:0<= (0)-(R-1*T+xr+uu)\/0<= (R-1*T+xr+uu)-(2))
 (udP:0<= (-2)-(k-1*xr-1*uu)\/0<= (k-1*xr-1*uu)-(0))
 (plusde:bZPB s l o)
 (plusintD2:whV d)
 (ub1:bZO b a k R)
 (uds:0<= -k\/0<= k-2):
 0<=3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 by_contra! bad62;rcases plusde with plusde|plusde;obtain ubd|ubd:=ubd;obtain c6|c6:=c6;linarith only[G,I,J,K,P,a8,b2,b8,b9,bad62,c6,d6,h,old62,ubd,plusde,u,y];linarith only[G,I,J,K,a3,a8,b0,b8,bad62,c6,d6,h,j,old62,ubd,plusde,u,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[G,I,K,P,a8,b2,b8,bad62,d6,e5,h,j,ucp,ubn,ubd,plusde,t,u];obtain ufF|ufF:=ufF;linarith only[G,I,K,P,a8,b8,b9,bad62,d5,d6,h,j,ud9,ucp,ubn,ubd,ufF,plusde,t];linarith only[G,I,K,P,a8,b9,bad62,d0,d6,e5,h,j,ud9,ucp,ubn,ubd,ufF,plusde,t];obtain ubd|ubd:=ubd;obtain a6|a6:=a6;obtain c6|c6:=c6;linarith only[J,P,a8,b9,bad62,c6,old62,ubd,plusde,u,y];linarith only[G,I,J,K,a3,a6,a8,b0,b8,bad62,c6,d6,h,j,old62,ubd,u,y];obtain c6|c6:=c6;linarith only[J,P,a8,b9,bad62,c6,old62,ubd,plusde,u,y];obtain uds|uds:=uds;linarith only[G,I,J,K,a3,a6,a8,b0,bad62,d6,e1,h,old62,ubd,plusde,uds,r];rcases w with w|w;obtain b3|b3:=b3;linarith only[A,D,F,J,V,a8,b0,b3,bad62,d5,h,ubd,plusde,uds,w,y];linarith only[D,V,a5,b0,b3,bad62,c6,d2,d9,e1,ubd,plusde,uds,w,y];obtain b3|b3:=b3
 linarith only[A,D,J,b0,b3,bad62,d5,ubd,u,w,y];linarith only[D,J,a5,b0,b3,b9,bad62,d2,d6,d9,e1,ubd,plusde,uds,r,u,w,y];rcases w with w|w;obtain ufF|ufF:=ufF;rcases W with W|W;obtain udP|udP:=udP;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain a6|a6:=a6;linarith only[G,I,K,P,a6,a8,b2,b8,bad62,d5,d6,h,j,ucp,ubn,ubd,ufF,t,u];obtain b3|b3:=b3;obtain plusintD2|plusintD2:=plusintD2;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;linarith only[ubn,ub1];linarith only[A,D,J,K,b3,bad62,d5,d6,ubd,udP,ub1,r,u,y];linarith only[ucp,ub3,plusintD2,ub1,u];linarith only[D,V,W,a3,a6,b2,b3,b8,d5,d6,ub3,ufF,plusde,ub1,y];linarith only[D,V,a3,a6,b3,d5,ucp,ub3,ufF,udP,plusde,plusintD2,ub1,u,y];linarith only[b8,d6,ub3,ub1];linarith only[D,W,a3,a6,b3,d5,plusde,ub1];linarith only[A,D,I,K,Q,a3,b3,bad62,d5,e1,h,ubn,ubd,ufF,udP,plusde,plusintD2,t];obtain plusintD2|plusintD2:=plusintD2;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;linarith only[ubn,ub1];linarith only[J,bad62,e1,old62,ubd,plusde,ub1,y]
 linarith only[ucp,ub3,plusintD2,ub1,u];linarith only[D,V,a5,a6,b2,b3,d5,d6,d9,e5,ub3,ufF,plusde,ub1,y];linarith only[D,V,a5,a6,b3,d5,d9,ucp,ub3,ufF,plusde,plusintD2,ub1,u,w,y];linarith only[b8,d6,ub3,ub1];linarith only[D,a5,a6,b3,d9,plusde,ub1];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[I,K,Q,a3,a5,b3,bad62,d5,d6,e1,n,ubn,ubd,ufF,plusde,plusintD2,r,t];linarith only[D,Q,a3,a5,b3,bad62,d2,d9,e1,n,ubn,ubd,plusde,plusintD2,r,y];obtain b3|b3:=b3;linarith only[D,I,W,a8,b3,b8,b9,bad62,d5,d6,e1,h,ucp,ubn,ubd,ufF,plusde,u,y];obtain c6|c6:=c6;linarith only[D,I,a5,a8,b3,b8,b9,bad62,c6,d5,d6,d9,ucp,ubn,ubd,ufF,plusde,u,y];linarith only[D,I,K,a5,b3,b9,bad62,c6,d5,d6,d9,e1,ucp,ubn,ubd,ufF,plusde,r,t,u];obtain a6|a6:=a6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[G,I,K,P,W,a6,a8,b2,b8,bad62,d5,d6,h,j,ucp,ubn,ubd,udP,t,u];linarith only[G,I,K,W,a6,a8,b9,bad62,d5,h,j,old62,ud9,ucp,ubn,ubd,udP,t];obtain c6|c6:=c6;linarith only[D,V,a6,a8,b9,bad62,c6,d5,old62,ubn,ubd,ufF,plusde,u,w,y]
 obtain b3|b3:=b3;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[D,F,I,V,W,a3,a6,b3,bad62,d5,e1,h,ucp,ubn,ubd,udP,plusde,u,y];linarith only[D,I,W,b3,b9,bad62,c6,d5,e1,h,ucp,ubn,ubd,ufF,udP,plusde,u,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[D,F,I,V,W,a3,a5,a6,b3,bad62,d5,d9,e1,ucp,ubn,ubd,udP,plusde,u,y];linarith only[D,I,W,a5,b3,b9,bad62,c6,d5,d9,e1,ucp,ubn,ubd,ufF,udP,plusde,u,y];obtain a6|a6:=a6;obtain c2|c2|c2:=c2;linarith only[G,I,K,P,W,a6,a8,b2,b8,b9,bad62,c2,d8,h,old62,ubn,ubd,t];linarith only[A,G,I,K,P,W,a6,a8,b1,b2,b9,bad62,c2,d8,h,j,ud9,ubn,ubd,t];linarith only[G,I,K,P,W,a6,a8,b2,b9,bad62,c2,d6,d8,h,j,old62,ud9,ubn,ubd,t];obtain c6|c6:=c6;linarith only[D,V,a6,a8,b9,bad62,c6,d5,old62,ubn,ubd,ufF,plusde,u,w,y];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain plusintD2|plusintD2:=plusintD2;linarith only[A,D,V,W,a6,a8,bad62,old62,ucr,ucp,ub3,ubn,plusde,plusintD2,w,y]
 obtain uei|uei:=uei;obtain b3|b3:=b3;obtain c2|c2|c2:=c2;linarith only[A,D,I,K,Q,W,a3,a8,b3,bad62,c2,d5,d8,e1,h,ubn,ubd,plusde,plusintD2,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[A,D,I,K,P,Q,W,a3,a8,b1,b3,bad62,c2,d5,d8,h,n,ubn,ubd,plusde,plusintD2,t];linarith only[D,Q,V,a3,a5,b1,b3,bad62,c2,d2,d5,d8,e1,n,ubn,ubd,uei,plusde,plusintD2,w,y];linarith only[D,F,Q,V,W,a3,a5,b3,bad62,c2,d2,d5,d6,d8,e1,h,ubn,ubd,plusde,plusintD2,w,y];linarith only[A,D,Q,V,W,a3,a5,b3,bad62,d2,d9,e1,ubn,ubd,plusde,plusintD2,w,y];obtain c2|c2|c2:=c2;obtain b3|b3:=b3;linarith only[A,D,I,K,Q,a3,a8,b3,bad62,c2,d5,d8,e1,h,ubn,ubd,uei,plusde,plusintD2,t];linarith only[A,D,F,I,K,a3,a5,a6,b3,bad62,c2,d8,d9,e1,ubn,ubd,uei,plusde,plusintD2,u];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];obtain b3|b3:=b3;linarith only[A,D,I,K,P,Q,a3,a8,b1,b3,bad62,c2,d5,d8,h,n,ubn,ubd,uei,plusde,plusintD2,t];linarith only[A,D,I,K,P,Q,a5,a6,a8,b1,b2,b3,bad62,c2,d8,d9,n,ubn,uei,plusde,plusintD2,t];obtain ucd|ucd:=ucd;linarith only[F,G,I,K,P,Q,a3,a8,b1,bad62,c2,d8,h,j,n,ubn,ubd,ucd,uei,plusintD2,t]
 obtain uds|uds:=uds;obtain ubc|ubc|ubc|ubc:=ubc;obtain b3|b3:=b3;linarith only[D,F,V,a3,a8,b3,bad62,c2,d4,d5,d8,h,n,ubc,ucp,ubn,ubd,uei,plusde,uds,w,y];linarith only[D,F,I,K,Q,a5,b2,b3,bad62,c2,d4,d8,d9,e1,n,ubc,ubn,ucd,uei,plusde,plusintD2,uds];obtain b3|b3:=b3;linarith only[D,a3,b1,b3,c2,d5,d8,ubc,ub3,ucd,plusde];linarith only[D,a5,b1,b3,c2,d8,d9,ubc,ub3,ucd,uei,plusde];obtain b3|b3:=b3;linarith only[D,F,V,a3,a8,b3,bad62,c2,d4,d5,d8,h,n,ubc,ucp,ubn,ubd,uei,plusde,uds,w,y];linarith only[D,F,I,K,Q,a5,a8,b2,b3,bad62,c2,d8,d9,e1,n,ubc,ubn,uei,plusde,plusintD2,uds,y];linarith only[E,b1,n,ubc];obtain b3|b3:=b3;linarith only[D,F,V,a3,a5,a8,b1,b3,bad62,c2,d2,d5,d8,h,n,ucp,ubn,ubd,plusde,uds,w,y];linarith only[D,F,V,a5,b1,b3,bad62,c2,d2,d5,d8,d9,e1,n,ucp,ubn,ubd,ucd,uei,ufF,plusde,w,y];obtain b3|b3:=b3;linarith only[D,F,Q,V,a3,a8,b3,bad62,c2,d5,d6,d8,e1,h,ubn,ubd,uei,plusde,plusintD2,w,y];linarith only[D,F,Q,a5,b2,b3,bad62,c2,d6,d8,d9,e1,ucr,ubn,ubd,uei,plusde,plusintD2,y];linarith only[ucr,ucp]
 obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[ucr,ucp];obtain ucd|ucd:=ucd;linarith only[A,G,I,K,P,W,a8,bad62,c6,d5,h,j,ucr,ucp,ubn,ubd,ucd,ufF,t];obtain b3|b3:=b3;obtain uei|uei:=uei;linarith only[A,D,V,a5,b3,bad62,c6,d2,d5,e1,ucr,ucp,ubn,ubd,uei,plusde,w,y];obtain c2|c2|c2:=c2;linarith only[A,D,F,I,K,b3,b9,bad62,c2,d5,d8,e1,h,old62,ucp,ubn,ubd,ucd,uei,plusde];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[D,b1,b3,c2,d5,d8,n,ucp,ub3,ucd,plusde];linarith only[D,F,V,a5,a8,b1,b3,b9,bad62,c2,d2,d5,d8,h,n,ucp,ubn,ubd,ucd,plusde,w,y];linarith only[D,F,V,b3,bad62,c2,c6,d5,d6,d8,e1,h,ucr,ucp,ubn,ubd,ucd,uei,plusde,w,y];linarith only[A,D,F,V,W,a5,b3,bad62,c6,d5,d9,e1,ucp,ubn,ubd,ucd,ufF,plusde,w,y];obtain uei|uei:=uei;obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;linarith only[A,K,P,b3,c7,ub3,ufF,udP,t,w];rcases W with W|W;rcases n with n|n|n;linarith only[A,D,J,b3,bad62,c7,d5,n,ubd,u,y];linarith only[D,I,J,K,W,a5,a8,b3,b9,bad62,d2,d5,e1,e5,h,n,ubn,ubd,ufF,plusde,t]
 linarith only[D,K,W,a5,a8,b3,b9,bad62,c7,d2,d5,e1,e5,n,ubn,ubd,ufF,plusde,y];linarith only[A,D,P,V,W,a5,a8,b3,b9,bad62,c7,d2,d5,ubn,ubd,plusde,w,y];obtain c7|c7:=c7;linarith only[D,K,a5,a8,b3,b9,bad62,c7,d0,d2,d9,e1,ubn,ubd,ufF,plusde,t,u,w];obtain a6|a6:=a6;rcases n with n|n|n;linarith only[G,I,J,K,a6,a8,b9,bad62,d0,d6,e1,h,n,old62,ubd,ufF,r,u,y];linarith only[G,I,K,P,a6,a8,b9,bad62,d0,e5,h,j,n,ud9,ubn,ubd,ufF,t];linarith only[D,I,K,a5,a6,a8,b8,b9,bad62,c7,d2,e5,h,n,ubn,ubd,plusde,u];obtain c6|c6:=c6;linarith only[D,V,a5,a6,a8,b3,b9,bad62,c6,d2,d6,d9,e5,ub3,ubn,plusde,u,w,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];rcases n with n|n|n;linarith only[D,J,K,Q,a5,bad62,c7,d0,d2,d6,e1,n,ucr,ubd,ufF,plusde,r,u,y];linarith only[D,J,K,a5,b3,bad62,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,t];linarith only[D,J,K,a5,b3,bad62,c7,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,y];linarith only[ucr,ucp];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];linarith only[ucr,ucp]
 obtain ucd|ucd:=ucd;linarith only[G,I,J,K,a5,b3,b8,bad62,c6,d6,e1,h,j,ucr,ucp,ubn,ubd,ucd,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[D,a5,b3,b9,bad62,d2,d6,d9,e1,n,ucp,ubn,ubd,ucd,plusde,r,y];linarith only[D,a5,b3,bad62,c6,d2,d9,e1,n,ucr,ucp,ubn,ubd,plusde,r,y];obtain b3|b3:=b3;linarith only[D,V,a5,a8,b3,b9,bad62,d2,d5,e1,ubn,ubd,uei,ufF,udP,plusde,w,y];linarith only[D,V,a5,a8,b3,b9,bad62,d2,d9,e1,ubn,ubd,uei,ufF,udP,plusde,u,w,y];obtain b3|b3:=b3;linarith only[A,D,P,V,a5,a8,b3,b9,bad62,d2,d5,ubn,ubd,uei,ufF,plusde,w,y];linarith only[A,D,V,a5,a8,b3,b9,bad62,d0,d2,d9,ud9,ubn,ubd,uei,ufF,plusde,u,w,y];rcases W with W|W;obtain udP|udP:=udP;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[P,c6,ucp,ub3,u];obtain ufF|ufF:=ufF;linarith only[D,I,V,a8,b8,b9,bad62,c6,d5,d6,h,ucp,ubn,ubd,ufF,plusde,u,w,y];obtain a6|a6:=a6;linarith only[G,I,K,P,a6,a8,b9,bad62,d0,d6,e5,h,j,ucp,ubn,ubd,ufF,t,u];obtain b3|b3:=b3
 linarith only[D,W,a6,b2,b3,b9,c6,d5,e5,ub3,plusde,u];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[a6,b9,c6,n,ub3,plusde,r];linarith only[D,a5,a6,a8,b3,b9,bad62,c6,d2,d9,e5,n,ucp,ubn,ubd,plusde,u,y];obtain a6|a6:=a6;linarith only[G,I,K,P,Q,a6,a8,b2,b8,bad62,c6,d6,e5,h,j,ubn,ubd,t];obtain b3|b3:=b3;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;linarith only[ubn,ub1];linarith only[A,D,J,K,b3,bad62,d5,d6,ubd,udP,ub1,r,u,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain plusintD2|plusintD2:=plusintD2;linarith only[ucp,ub3,plusintD2,ub1,u];linarith only[A,D,Q,W,a3,a5,b3,bad62,d2,d5,d6,e1,e5,ubn,ubd,plusde,plusintD2,u,y];linarith only[A,D,I,K,W,a5,b3,bad62,c6,d2,d5,d6,e1,e5,h,ucp,ubn,ubd,plusde,u];linarith only[D,J,Q,W,a3,a6,b2,b3,bad62,d5,d6,e5,ubn,ubd,plusde,ub1,y];obtain ufF|ufF:=ufF;linarith only[D,F,V,a3,b3,b9,bad62,c6,d5,e1,h,ubn,ubd,ufF,udP,plusde,ub1,u,y];rcases n with n|n|n;linarith only[A,D,J,K,b3,bad62,d5,d6,n,ubd,udP,r,u,y];linarith only[D,J,K,W,a5,b3,bad62,c6,d2,d5,e1,e5,n,ubn,ubd,ufF,plusde,ub1,t]
 obtain c7|c7:=c7;linarith only[K,b3,c7,e5,n,udP,t];linarith only[D,J,K,W,a5,b3,bad62,c6,c7,d2,d5,e1,e5,n,ubn,ubd,ufF,plusde,y];linarith only[b8,d6,ub3,ub1];linarith only[D,W,a3,a6,b3,d5,plusde,ub1];obtain ufF|ufF:=ufF;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain plusintD2|plusintD2:=plusintD2;obtain ub1|ub1|ub1|ub1|ub1|ub1|ub1:=ub1;linarith only[ubn,ub1];linarith only[J,bad62,e1,old62,ubd,plusde,ub1,y];linarith only[ucp,ub3,plusintD2,ub1,u];linarith only[D,V,a5,a6,b2,b3,d5,d6,d9,e5,ub3,ufF,plusde,ub1,y];linarith only[D,V,a3,a6,d5,ucp,ub3,ufF,plusde,plusintD2,ub1,u,w,y];linarith only[b8,d6,ub3,ub1];linarith only[D,a5,a6,b3,d9,plusde,ub1];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[I,K,Q,a3,a5,b3,bad62,d5,d6,e1,n,ubn,ubd,ufF,plusde,plusintD2,r,t];linarith only[D,Q,a3,a5,b3,bad62,d2,d9,e1,n,ubn,ubd,plusde,plusintD2,r,y];linarith only[D,I,K,a5,b3,bad62,c6,d5,d6,d9,e1,ucp,ubn,ubd,ufF,plusde,r,u,w];obtain c7|c7:=c7;obtain ucp|ucp|ucp:=ucp
 linarith only[b1,ucp,ubd];linarith only[D,K,a3,a5,b2,b3,bad62,c7,d0,d2,d9,e1,e5,ucp,ubn,ubd,ufF,plusde,t,u];linarith only[D,K,a5,b3,b9,bad62,c6,c7,d0,d2,d9,e1,ucp,ubn,ubd,ufF,plusde,t,u];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];rcases n with n|n|n;linarith only[D,J,K,Q,a5,bad62,c7,d0,d2,d6,e1,n,ucr,ubd,ufF,plusde,r,u,y];linarith only[D,J,K,a5,b3,bad62,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,t];linarith only[D,J,K,a5,b3,bad62,c7,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[ucr,ucp];obtain ucd|ucd:=ucd;linarith only[G,I,J,K,a5,b3,b8,bad62,c6,d6,e1,h,j,ucr,ucp,ubn,ubd,ucd,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[D,a5,b3,b9,bad62,d2,d6,d9,e1,n,ucp,ubn,ubd,ucd,plusde,r,y];linarith only[D,a5,b3,bad62,c6,d2,d9,e1,n,ucr,ucp,ubn,ubd,plusde,r,y];linarith only[D,F,I,V,W,a3,a8,b2,b8,b9,bad62,d5,e1,h,ubn,ubd,udP,plusde,w,y];obtain a6|a6:=a6;linarith only[A,F,I,K,P,W,a6,a8,b9,bad62,h,j,ud9,ubn,ubd,w,y]
 obtain ufF|ufF:=ufF;linarith only[A,D,J,V,W,a3,a5,a6,a8,bad62,d2,d5,e1,ubn,ubd,ufF,plusde,w,y];obtain uei|uei:=uei;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[P,c6,ucp,ub3,u];obtain udP|udP:=udP;obtain c7|c7:=c7;rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[a6,b9,c6,n,ub3,plusde,r];obtain b3|b3:=b3;linarith only[K,b3,c7,e5,n,udP,t];linarith only[G,K,W,a5,b3,b9,c7,d0,d9,e5,n,ud9,udP,r,t,u];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[a6,b9,c6,d4,ubc,ub3,plusde,r,u];linarith only[a6,b9,c6,ubc,ub3,plusde,r];linarith only[D,a5,a8,b9,bad62,c6,c7,d2,d4,e5,ubc,ubn,ubd,plusde,r,u,y];rcases n with n|n|n;linarith only[J,b1,bad62,d6,n,old62,ubc,ubd,plusde,y];linarith only[A,E,I,K,P,W,a6,b1,b9,bad62,c6,c7,h,n,ubc,ubn,plusde,r,t];linarith only[E,b1,n,ubc];linarith only[D,V,a5,a6,a8,b9,bad62,c6,d2,d5,ucp,ubn,ubd,uei,udP,plusde,u,w,y];obtain ucd|ucd:=ucd;obtain c7|c7:=c7;linarith only[G,K,P,Q,a5,a8,bad62,c6,c7,d0,d2,j,ubn,ubd,ucd,ufF,t]
 linarith only[A,D,P,Q,W,a5,a8,b2,bad62,c6,c7,d2,e5,ubn,ubd,ucd,plusde,y];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[A,D,J,K,P,W,a5,a8,b9,bad62,d0,d2,n,ubn,ubd,ucd,ufF,plusde,r,w];obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;linarith only[K,b3,c7,e5,n,udP,t];obtain c2|c2|c2:=c2;linarith only[D,J,K,P,Q,W,b3,b8,bad62,c2,d5,d8,n,ubn,ubd,ucd,udP,plusde,t];linarith only[D,J,a5,a8,b1,b3,bad62,c2,c6,c7,d2,d5,d8,e1,e5,n,ubn,ubd,plusde,y];linarith only[D,K,W,a5,a8,b2,b3,bad62,c2,c6,c7,d2,d5,d8,e1,n,ubn,ubd,udP,plusde,u];linarith only[A,D,K,W,a5,b3,bad62,c6,d0,d2,d9,e1,e5,n,ubn,ubd,ucd,udP,plusde,t,u];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain plusintD2|plusintD2:=plusintD2;obtain c2|c2|c2:=c2;linarith only[D,V,W,a5,a8,bad62,c2,d2,d5,d8,e1,ucp,ubn,ubd,ucd,udP,plusde,plusintD2,w,y];linarith only[D,V,a5,b1,b2,bad62,c2,d2,d5,d8,e1,ucp,ubn,ubd,ucd,uei,udP,plusde,plusintD2,u,w,y];linarith only[D,V,W,a5,a8,b2,bad62,c2,d2,d5,d8,e1,n,ucp,ubn,ubd,udP,plusde,u,w,y];linarith only[A,D,J,Q,V,a3,a5,bad62,d2,d5,e1,ubn,ubd,uei,udP,plusde,plusintD2,w,y]
 linarith only[A,D,V,a5,bad62,c6,d2,d5,e1,ucp,ubn,ubd,ucd,uei,udP,plusde,u,w,y];obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[P,c6,ucp,ub3,u];obtain ucd|ucd:=ucd;linarith only[A,D,P,a5,a8,b9,bad62,d2,ud9,ucp,ubn,ubd,ucd,uei,plusde,w,y];obtain c2|c2|c2:=c2;linarith only[D,I,K,P,a5,a8,b9,bad62,c2,c6,d2,d6,d8,h,ubn,ubd,uei,plusde,r,t,w];obtain uds|uds:=uds;linarith only[A,D,P,a5,a8,b9,bad62,c6,d2,old62,ubn,ubd,uei,plusde,uds,w,y];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[D,I,K,P,a5,a8,b1,b9,bad62,c2,c6,d2,d8,h,n,ubn,ucd,uei,plusde,uds,r,w];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[D,a5,b9,bad62,c2,c6,d2,d4,d8,e1,ubc,ubn,ubd,uei,plusde,uds,r,u,w,y];linarith only[D,I,K,P,a5,a8,b1,b9,bad62,c2,c6,d2,d8,h,ubc,ubn,ucd,uei,plusde,uds,r,w];obtain udP|udP:=udP;obtain b3|b3:=b3;linarith only[D,K,a5,a8,b3,b9,bad62,c2,c6,d2,d4,d5,d8,e5,ubc,ubn,ubd,udP,plusde,t,u];linarith only[D,K,a5,a8,b2,b3,b9,bad62,c2,c6,d0,d2,d8,d9,e5,n,ubc,ubn,ubd,uei,udP,plusde,u]
 linarith only[D,V,a5,a8,b2,b9,bad62,c2,c6,d2,d4,d5,d8,ubc,ubn,ubd,udP,plusde,u,w,y];linarith only[E,b1,n,ubc];obtain b3|b3:=b3;linarith only[D,a5,a8,b2,b3,b9,bad62,c2,d2,d5,d6,d8,e1,ubn,ubd,uei,plusde,u,w,y];linarith only[D,a5,b2,b3,b9,bad62,c2,c6,d2,d6,d8,d9,e1,ubn,ubd,ucd,uei,plusde,u,y];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];rcases n with n|n|n;linarith only[A,D,J,Q,a5,b2,bad62,d2,d6,e1,n,ucr,ubd,uei,plusde,r,w,y];linarith only[A,D,J,P,a3,a5,a8,bad62,c6,d2,n,ubn,ubd,uei,plusde,r,w,y];linarith only[A,D,J,Q,a5,b2,bad62,d2,e1,n,ucr,ubn,ubd,uei,plusde,r,w,y];obtain uds|uds:=uds;linarith only[A,D,P,a5,a8,b9,bad62,d2,d6,ubn,uei,plusde,uds,r,w,y];obtain b3|b3:=b3;obtain c2|c2|c2:=c2;linarith only[D,K,P,a5,a8,b3,b9,bad62,c2,d2,d5,d8,ubn,ubd,uei,ufF,plusde,uds,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,old62,ubd,plusde,y];linarith only[D,K,P,a5,a8,b1,b3,b9,bad62,c2,d2,d5,d8,n,ubn,ubd,uei,ufF,plusde,uds,w];obtain udP|udP:=udP;obtain c7|c7:=c7;linarith only[K,b3,c7,e5,n,udP,t];linarith only[D,J,a5,b1,b3,bad62,c2,c6,c7,d2,d5,d8,e1,e5,n,ucr,ubn,ubd,plusde,y]
 linarith only[D,J,V,a5,b1,b2,bad62,c2,c6,d2,d5,d8,e1,n,ucr,ubn,ubd,udP,plusde,w,y];linarith only[D,a5,b2,b3,bad62,c2,c6,d2,d5,d6,d8,e1,ucr,ubn,ubd,uei,plusde,u,w,y];linarith only[A,D,a3,a5,b2,b3,bad62,c6,d2,d9,e1,ucr,ubn,ubd,uei,plusde,r,y]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0<=3*k-1*l-4*s+2*d+3*o-2*(a%2)+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 have old62:=xBK r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine uDwb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r17;omega
 ·clear*-r45;omega
 ·clear*-r38;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r7;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-pa;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-old62;omega
 ·clear*-r26 r32 r0 r11;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r32 r30 r18 na nb;omega
 ·clear*-r32 r30 r18 na nb;omega
 ·clear*-r32 r30 r18 na nb;omega
 ·clear*-r32 r30 r18 na nb;omega
 ·clear*-r47;omega
 ·clear*-;omega
 ·clear*-r40;omega
 ·clear*-r32;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQb71
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionHaX68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX68
section ProofsCompanionCharge71
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufY (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:wdb) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .four => if flag then 9*k-3*l-1*s+2*d+1*o+1*z+39*i-17*b-3*R+18*H+3*v+17*fee else 6*k-3*s+3*a+6*d-2*o+1*z+19*i-2*b+2*H+3*v
 | .eight => if active then (if flag then 0 else 118*k-74*l+20*a-54*o+1392*i-1180*b+1888*yy+1888*H+19*w) else 9*k-12*s+2*a-12*d+8*o-12*z+40*i+144*H
 | .ha => if flag then (if alt then 23*k-17*l+21*a+90*d-51*o-7*z+138*i-72*b+161*yy+10*v else 9*k-6*l-2*s+7*a+25*d-14*o-2*z+36*i-9*b+27*yy+16*H+3*v+4*fee) else (if alt then 0 else 25*k-50*s+23*a+42*d+4*o-23*z+100*i+74*yy+37*v)
 | .pb => if alt then 5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v else 28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v
 | .qa => 0
 | .qb => 3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v
 | .eb => 0
 | .ns => if alt then (5*k-6*l-4*s-4*a+2*d+6*o-2*z+32*i+14*P) else 0
 | .lg => 0
 | .nr => if alt then (if flat then (if pure then (if fine then (if even then (if deeper then (if top then 14293454964*k-2250752174*l-17382068852*s+4456381378*a+8691034426*d-1992819472*o-4456381378*z+50321516179*i-7066027454*b+640372456*yy+4065023026*P-148966949*R+320186228*v else (match tier with | .two => 1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*sec | .four => 1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*sec | .eight => 1089*k-265*l-1086*s+269*a+618*d-155*o-269*z+3789*i-431*b+166*yy+137*P-71*R+3*H+83*v+68*sec | .full => 3*k-4*s+3*a+3*d-3*z+14*i+3*P+2*T+1*Pay )) else 597*k-107*l-607*s+159*a+307*d-85*o-159*z+2076*i-290*b+38*yy+99*P-1*R+45*T+19*v+20*Pay) else 1*k-1*l+1*a+5*d-1*z+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec) else 0) else 16*k-2*l-17*s+6*a+10*d+1*o-6*z+60*i-9*b+6*yy+7*P-1*R+16*H+6*T+3*v+3*Pay) else 0) else if flat then (if pure then (if fine then 67*k-11*l-77*s+18*a+38*d-8*o-18*z+234*i-54*b+10*yy+12*P-1*R+58*H+5*v else 17*k-4*l-13*s+4*a+8*d+1*o-4*z+80*i-25*b+6*yy+4*P-2*R+32*H+6*T+3*v+3*Pay) else 0) else 3*k-2*s+a-z+10*i+2*T+Pay
 | .nq => if alt then (if flat then (if pure then (if fine then (if even then 0 else 5*k-6*l-6*s+6*a+13*d-1*o-5*z+24*i-2*b+4*yy+7*P-4*R+11*H+5*w+23*sec) else (if even then 98*k-35*l-113*s+45*a+56*d+25*o-45*z+392*i+106*P-59*R+42*H+28*T+60*w+9*Pay else 15*k-8*l-11*s+1*a+13*d-1*o-1*z+66*i-21*b+11*P-6*R+38*H+2*T+7*w+1*Pay)) else 0) else 0) else if flat then (if pure then (if fine then (if even then (if deeper then 14*k-5*l-19*s+7*a+6*d+3*o-7*z+49*i+12*P-8*R+6*H+8*w else 104*k-25*l-89*s+25*a+49*d-19*o-25*z+351*i-32*b+11*P-4*R+8*T+6*w+4*Pay) else 0) else (if even then 0 else 0)) else 0) else 0
 | _ => 0
theorem uAra {c:Tag} {flag active flat pure fine even alt deeper top:Bool} {tier:wdb} {Pay sec:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
    (common:c.zero=false->d+2*min g g₁<=P) (root:u2s c flat R T Pay /\ ((c=.nq\/c=.nr)->uwk flat pure fine R T Pay))
    (hard72:e=1->i=0->∀ j:ℤ,o=2*j->m<=a\/2*m<=h)
    (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc)
    (more:(g₁=0\/zd=0) /\ (if even then (g₁-zd)%2=0 /\ g₁%2=0 else g₁-(g₁-zd)%2<=sec /\ g₁-g₁%2<=sec))
    (layer73:fine=true->if deeper then (R-T)%32=0 /\ (if top then (R-T)%64=0 else R-T-(R-T)%64<=Pay) else R-T-(R-T)%32<=Pay)
    (more73:even=true->utv tier g₁ zd sec):
    0 <= ufY c flag active flat pure fine even alt deeper top tier k l s a d o (a%2) i b yy P R H T v w fee Pay exc sec := by
  have pole0:e=1->i=0->a=1->h=0->m<=1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear*-hn;omega) (by omega))
  cases c with
  | nq =>
    have site:=root.2 (Or.inl rfl)
    cases alt
    ·cases flat
     ·exact le_refl (0:ℤ)
     cases pure
     ·exact le_refl (0:ℤ)
     cases fine
     ·cases even
      ·exact le_refl (0:ℤ)
      ·exact le_refl (0:ℤ)
     ·cases even
      ·exact le_refl (0:ℤ)
      ·have level:=layer73 rfl
       cases deeper
       ·exact uDBx r p exc exc0 exc1 Pay (site.2 rfl rfl) level more.1 more.2 hard72 (common rfl) local66 pole0
       ·exact uDBy r p exc exc0 exc1 (site.2 rfl rfl) level.1 more.1 more.2 hard72 (common rfl) local66 pole0
    ·cases flat
     ·exact le_refl (0:ℤ)
     cases pure
     ·exact le_refl (0:ℤ)
     cases fine
     ·cases even
      ·exact uBCp r p exc exc0 exc1 Pay site.1.2 (site.2 rfl rfl) (common rfl) local66 pole0
      ·exact uDBw r p exc exc0 exc1 Pay site.1.2 (site.2 rfl rfl) more.1 more.2 hard72 (common rfl) local66 pole0
     ·cases even
      ·exact uDBp r p exc exc0 exc1 sec more.1 more.2.2 (site.2 rfl rfl) (common rfl) local66 pole0
      ·exact le_refl (0:ℤ)
  | nr =>
    have site:=root.2 (Or.inr rfl)
    cases alt
    ·cases flat
     ·exact uDBz r p Pay site.1 (common rfl) hard72
     cases pure
     ·exact le_refl (0:ℤ)
     cases fine
     ·exact uDBm r p Pay site.1.2 (site.2 rfl rfl) (common rfl) local66
     ·exact u5J r p (site.2 rfl rfl) (common rfl) local66
    ·cases flat
     ·exact le_refl (0:ℤ)
     cases pure
     ·exact uDBs r p Pay site.1.1 site.1.2 (common rfl) local66
     cases fine
     ·exact le_refl (0:ℤ)
     cases even
     ·exact uDBr r p sec more.1 more.2.2 (site.2 rfl rfl) (common rfl) local66
     ·have m73:=more73 rfl
      have q73:=layer73 rfl
      cases deeper
      ·exact uDB4 r p more.1 more.2 (site.2 rfl rfl) Pay q73 (common rfl) hard72 local66
      cases top
      ·cases tier
       ·exact uDB1 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact uDB2 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact uDB3 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
       ·exact uDB0 r p more.1 more.2 q73.1 Pay q73.2 sec m73 (common rfl) hard72 local66
      ·exact uDB5 r p more.1 more.2 q73.2 (common rfl) hard72 local66
  | eb => exact le_refl (0:ℤ)
  | ns =>
    cases alt
    ·exact le_refl (0:ℤ)
    ·exact r73ns r p (common rfl)
  | pb =>
    cases alt
    ·exact uDBv r p
    ·exact r72pb r p
  | qa => exact le_refl (0:ℤ)
  | qb => exact r71qb r p
  | four =>
    cases flag
    ·exact uDBt r p det0
    ·exact uDBo r p det0
  | eight =>
    cases active
    ·exact uDB7 r p det0
    ·cases flag
     ·exact uDB6 r p det0
     ·exact le_refl (0:ℤ)
  | ha =>
    cases flag
    ·cases alt
     ·exact Vw6 r p det0
     ·exact le_refl (0:ℤ)
    ·cases alt
     ·exact Fxn r p det0
     ·exact VfN r p det0
  | lg => exact le_refl (0:ℤ)
  | _ => exact le_refl (0:ℤ)
theorem uCMk {F:Type} (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:wdb) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F->ℤ):
    (∑ x∈set,ufY c flag active flat pure fine even alt deeper top tier (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    ufY c flag active flat pure fine even alt deeper top tier (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x):=by
  cases c
  case' pb => cases alt
  case' qa => cases alt<;>cases flat
  case' four => cases flag
  case' ha => cases flag<;>cases alt
  case' eight => cases active<;>cases flag
  case' ns => cases alt
  case' nr =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        case' true =>
          cases even
          case' true =>
            cases deeper
            case' true =>
              cases top
              case' false => cases tier
    all_goals cases alt
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        all_goals cases even<;>cases deeper
    all_goals cases alt
  all_goals simp only[ufY,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
theorem uCMj (c:Tag) (flag active flat pure fine even alt deeper top:Bool) (tier:wdb) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)
    (r:0<=ufY c flag active flat pure fine even alt deeper top tier k l s a d o z i b yy P R H T v w fee Pay exc sec) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀) (ff:fee<=F₀) (ef:Pay<=E₀) (ex:exc<=X₀) (se:sec<=S₀):
    0<=ufY c flag active flat pure fine even alt deeper top tier k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
  cases c
  case' pb => cases alt
  case' qa => cases alt<;>cases flat
  case' four => cases flag
  case' ha => cases flag<;>cases alt
  case' eight => cases active<;>cases flag
  case' ns => cases alt
  case' nr =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        case' true =>
          cases even
          case' true =>
            cases deeper
            case' true =>
              cases top
              case' false => cases tier
    all_goals cases alt
  case' nq =>
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        all_goals cases even<;>cases deeper
    all_goals cases alt
  all_goals simp only[ufY,Bool.false_eq_true,ite_false,ite_true] at *<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionCharge71
section ProofsCompanionHaXPlus67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def wd6:=tree85 jP (rL8 [jGCr,jGNH,jGzf,jGzg,jGW7,jGzh,jGzi,jGzj,jGzk,jGW8,jGzl,jGzm,jGzn,jGzo,jGW9,jGXA,jGzp,jGXB,jGzq,jGzr] jGCr).get (rL8 [(wL5),(wAb),((fun t=>jD (t%268435456) (t >>> 28))),(wEA),(wDF),(wBM),(wPt),(wBC),(wT5),(wAa),(wD8),(wYQ),(waU),(wDS),(wB1),(wAN),(wJu),(wDE),(wTj),(wAy),(wGq),(wHH),(wFb),(wC7),(wCY),(wH9),(wLG),(wB8),(wBs),(wC4),(wRY),(wHZ),(wCT),(wBq),(wEK),(wAX),(wIJ),(wVs),(wTs),(way),(wJE),(wDe),(wEM),(wKU),(wVl),(wT0),(wAD),(wNA),(wEV),(wK1),(wEe),(wGw),(wCm),(wK),(wHg),(wBN),(wE0),(wA2),(wAJ),(wGp),(wHJ),(wT),(wVc),(wGM),(wEk),(wQ9),(wBO),(wU),(wCJ),(wGe),(wCH),(wBU),(wA9),(wX),(wD6),(wAT),(wEX),(wL9),(wAA),(wCz),(wAC),(wM),(wDG),(wBJ),(wCS),(wC0),(wF6),(wU6),(wFE),(wPr),(wDb),(wCo),(wS),(wBg),(wBY),(wAs),(wDL),(wE4),(waX),(wAd),(wCa),(wCr),(wAH),(wCQ),(wDJ),(wDT),(wBK),(wAe),(wAM),(wI0),(wEc),(wA0)] (wL5)).get (wL5) 7 5 7
set_option maxHeartbeats 140000000 in
private theorem uDly {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<= i)
 (j:0<= b)
 (x:0<= -i+e)
 (B:0<= H)
 (N:0<= 1-i-H)
 (b5:0<= a)
 (I:0<= a-z)
 (d0:0<= z)
 (b0:0<= 1-z)
 (e4:0<= m)
 (d5:wc9 o g m)
 (C:0<= k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<= 1+2*d-o)
 (a2:wfY a d o i)
 (E:0<= g)
 (t:0<= yy)
 (q:0<= -l+2*s-o)
 (h1:0<= -d+o-z+i)
 (L:0<= k+3*i+T)
 (e5:bZm l i m)
 (A:wpu o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (Q:wdo a o R T g uu)
 (a5:wdU a o R T g uu)
 (F:0<= a-o-yy+R-g+zz)
 (c4:wdC a o yy R g zz)
 (f4:bZ9 xr yr)
 (d4:weW xr yr)
 (c1:wdS xr yr)
 (c7:we3 uu zz yr)
 (J:0<= 2+yy+v-g)
 (b9:0<= 2+2*w)
 (g7:wkh k s a d o z i b)
 (g0:zh6 k l s a d o z i b yy H v)
 (G:zig k l s a d z i b yy v)
 (j2:qeS k s a d z i b yy v)
 (a6:ziN k s a d z i b yy v)
 (s2:0<= rA)
 (S:0<= 2-rA)
 (V:0<= yy+v-g+rA)
 (h9:0<= 2-rB)
 (c6:0<= 2*w+rB)
 (j3:0<= rE)
 (a3:0<= 2-rE)
 (r:qDy w yr rE zz rA)
 (g8:0<= 2-rF)
 (m2:bZH a)
 (b6:wej d)
 (r5:wt0 xr rE)
 (n5:bZH v)
 (h7:bZH yy)
 (q9:wqE k a)
 (m1:0<= 3-d\/0<= -4+d)
 (h4:qpW R)
 (d7:bZH d)
 (c3:whj rA)
 (n:qdI yy g rA)
 (P:bZH i)
 (j9:wej w)
 (w8:VpX l a o g)
 (B8:bZF7 yy g xr rA rE)
 (j5:zxO yy g rA)
 (k7:wp2 d)
 (r1:Fyf R T uu rB rE)
 (u8:qeD R T zz)
 (l0:qiH yy g xr rA rE)
 (s9:0<= -12+yy-R+T-g+2*zz+rA\/0<= 8-yy+R-T+g-2*zz-rA)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (score62:0<= 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w)
 (u78:jfb R T)
 (ud9:0<= 1+o)
 (ubW:wl7 o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plush1:0<= v-g+yy+zz-xr+rE)
 (plush2:0<= v-g+yy+zz-yr+rF)
 (udJ:0<= 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0<=3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee)
   jFAt
  (jP 22 (wd6 0x203e391818137f1f2c19e1b8b26e1c70bf893092fb04837c30b58094a6d6860d00b58b2d063a8198f04ea024a196542a13053237bfeb512d44e04b00b4b480980bc245385ac0948137f5a30680b5965a18ea19d40928cb2a2a130a6470bfad1663eeb52702b08633bb080b3e1428812811804defc1e234a5b03e2fbf20c801fc007c005c00ee518cb4d3818a22413e902d80411488620bb71ab1a302dc56356029d13a6b007d9dc0b9d8f7c6383d43803cd45ae76606f80b49470880bd105783e07811fa4531987f59108f95194dcd8f8dc911c07712780831039f0dc577a1c01c0ec8016ed3ec474804a1c0dc13c11c707f0707607604e01c0ca036c0b106ff10c4f442eff028a1480bbd291f090311013f6291f1148f0148f50315189900099015fdb0079d0f11909f87377f523e2523e3ca9a09ec6315b76523eb92d3601e05971f41749f023c60402091610ddfc10380e85b6004059109c174089043f47c1525c8b3120c49204e4ddff049f65816f0b04702703813fdf37039446612e120d0100889715e1e385f7fac97ec1907ec8f834d81b1c900ce56c3b318673c0a02390b03c7b0eef02ef8439c01ce1329e2ae60f4b1c2faf42bcc68a80e971fec2d86e6f819e04ffc8e3230e0c5df0c8c0931aec242e1690ae00b80adc257e1c31c2fc875efa293d2c1ec2785ef904606045f43c74a80c6786e2cbc6fff0596a2f4bec1404ef4f60254e1fe0a066ac0883f0cc36404a9c1fe0aaac0883f08883cc0df2401c6a109cd3a01d44130c245a501a4263e288e1cb1beff5806014b5037f5759eb0d6cbec2801f46bc08b4e480ed70e96040b68104dc7128f2810806c4f40627a12851a288dbc2eb586fbf28fc038ec12e88a04604d528fcfdebe0ca3f27a3b2c045eb2a3d02ebf02b490363bc33d480c02b28643860218260e051064585dc6f7f1ec09e035869dd53e8d392b2ec2781e97f81287481a622988f549a298175095e6051d1b378482184e7852ec0976130be2845c288f9c2fbd52b8a68a8ee98cbec3080e2d) (jP 22 (jP 34 (wd6 0x7c703c058137e63bcc30af0ca0641f03e00e0bc2cf389f98b8f5696af60d9077e7812022fa38603cc403838102055387f68107652d360a4e772904f808bec8428921830e9985200bb21ee48f4e1fdbf03224eb1a590360e8ff4086230914f544d4dc2098053f0011476261181b0a29c3fb13c832f22c141eed101bc09a61825106881fc278645c289cd8fe7206f82309c063380727b40024ad201f82e20a0c4a01bc80b20e68321041c3a07241ece1fec141810602f88da081818a27dcc76083e241de24045f470c0798807070b0aa70fed0246048a5a6c149cf049c19e169727981804e2cf11380388c60e7037b326226dce0fd38291a7cba1d25dac219be248aa3342f3d4406047f6e00a4c196a6423e0ef7e1be1e60052c216cc6707e87fc50ffc10fff465ad6ccaec0390b242f02e2b402fbc088e381159f7983a409b02906f21f7045b0e85ac460a494e813bba29e6a6c7e7335d11c2642a0543e07ded16d2fae2c339af0060c14c09be7c24282621278588057ccebc5dac264703ec1c27c484c4d252ac1f19e442c107f073f121d71161442883070b337bfc2c1c05c0b80fd26b4ec1c18e240b23d1e802c8137d00202093d075e014232c40aa812350ed0026798d408e0717e773015ed47a3fe8099c527d3b0aa5fc21529f01d9022fb221eca088220763d3e1840014e32be00400484618d40241c8898241b89463381f644fa7d1b849c8d6174b784eec073c183c09fe3906168d078a20104638a87192ab14ebe703e5cb881b02e5f226a377679bd61eec929d6158af765b40c98117f7e1d1d24981211d26078f85da01ec22480490947c09b057a0a059bef94468b116d454ad2e47615c8f86318013075e8acc30a8063188a162c0b970bcc247813505cbcdfff661d78c45a2014869011c174ace010ee078260184601896381f9e0909c300498f27d60b89fa20ae53880981b026fac799601ae0bbb19c2ce6cbeb3abc0b104c0497ac1894e3204609be3ce6540031f000a60802a08609b2f8b76f00f2589266c0182b261e82e58e03f604dfe4c60cc0b1cc118551f8774e774c4e9f88a31b1fa2bdfc988cd2c4697f1ac0314b202782ef0380604dfb1dcc41fb91d85d8978bf89c6bbee9582bc50b496dec1a13e810c4611b86ac1a3023f6aa4560d5acd48a271359d9dc3861a371f18df7b54550e0d5e9420ecc0dfc4725e29e86b80ab01bfd00f59bfda5715bfc9bf0170961c0957189c707f54e06ff037f82ee12688225c132f6b892f3585723c68902c855059026f2220ebaa454892c5d9d070be14fc54b383f63867244355011faa041e2090f08ab0116986c10a902a11c6048c3a7f016c0cc7076c6fbfab04d1c0b2e22e06ab1e80c1ab400290d242802e64025822fc43682732e4ae0101f805cc2473ec07869337df885172b96282734a4ec218fe7c0b813fe7e6f804f5b452b8a8e12d84f604008d03c19859f389f9fef65abec1f8ee49) (wd6 0x1f102188c2323949e035e04dfbbc605c793cb25bc316f853500a530a200a20021e22c7e713e53f91161a4f3e4f2c93fb0a49fb7081e028b0c8380ffd48921ec781e2148234a70b9b03598caab89f4f381f5221b95e42e80d9312079f03cb5f6b0b29b997282ee181b0c63ce07f021f0e1a231e4220d8397485ac09cf7c0dde07aa791589ca20c17bd916d5e703cb92e7725f43a89b97601fec1afb59eb816f1d52fd04e3728278a218aa027c07f96f002b9e29347e1789422f9b33a4c5300af6e9a3e6fa6356349381cda7af69ef33a0c5e2701fd8e4e02f993040b7020d3961f01702d508c93580b38137c930820049b266b0c9b00f21b6b06f9e04dc618c12dc28ef9c4fdfe435fc5359ede82f293bdac2ba4e7f025865c08be2c46e6fb01f880812fe07a040f01a7208199b9c0fff0e0ba1878bf9ebbd6b7ec26a3fb6027408beeb0e32094ac80d01b655280428dc5029404cac25b14be2108ce07dd661cee49d07ee49f7ec2a17e9820e6941b81475856f017106261465069589b80dc22270133848f4e27c291e5f21030dd24986c2722f7e0479200ec5a9adc0ca261472ef03482fa6126f0f881220183817c46ff389f8b5d90bad67ec2621e17)) (jP 35 (wd6 0x448628198811771b556909206903000ae4c2dac9d9bfe9c0ff90100be9c0b70e9df407c848a72649c07408bc1041058bb7026251827863f03a02a0b642645ecdef823562173247490245ed016f12dd71f782f30c36809c0abd1bf057dc885b073c85c04d8f02cc0eeb881e0243ca2a0bee4569ce0796ee76efa19e6e7dcafb82fef6b4b816f1b1cf646e11070ade34b6041ea4502dce658c095199482d23164af1b5e0330ecb3bca6279bdf5222522340e68a2025cbd2f8bb5f82f8acbe3816f1b1c732b98190119083a50480f789975906304c702bc8221b008a0011f11a06d6e53a2703f243c974591abeec60177ef4002de2fb7e740a17c6a84644d6059c09bc931040126d2bcf0dec44d80f236d61be7826e618c25b8a3be713eff435fca6b76f606f42f2a77b016f175b73f8258cb81178b2374adf05be5ec0fc80825fc1e820781a7410666e703ff8e0bc30f2fee5be0bbed6f816f159af58070c6f3c37825f2ac63780de2800515a07c080127084a239c0fbcc3bc4de0283b25176121a7260839a506e051d60c4c2026116f017106261465069589b80dc22270133848f4e27c291e5f1261008186e924c3616d9f42f90cb01d33808bf624ddb1b80e102426c3632b9580a3c5ba764dff44c0ffe00500be86816e2331e810914e45824049d43a007eb6470bb0a950f8f0ada553fc986efa89471b1c02bd1c5802fb9816e2332ef5182e37896055e353c5f42909748fa8d8bf4df9c0f79c2e0976200af7c1500be6b816e22b1efd0053c3b024fdc258a066e36d31847d9140284d1c170ee737bfb8b709bf05c1580bf9891073e24b0eb88c1072e4b80ee3c2781a2b51d23cbd6f37bcba2e4b85e39806c0015e3c25017dd816e23afe34e8164847a2c01d0ce022ff63d8370070204213606c195c2b005198b713b2713e89809bcf000a5a1b612177724c8c0c530bee4c02d01df03f8c3deadc48309a404315444ca95cc5085d0b064c57f381efb92525d9a748d2f57613414030cbd538a9016f1b96f2a38301511402d75da1b8c065f1894782ed8426c01b42b6e006c83c10860281a1443820dd909a2d381f5da7b6b3aed8528c94b16c33acf15089380dd059e4021989a0e90166c474045824ac00b82b8623e889307f0160d9bdfc4c2f287e5eb009db9012dc2eb257bec302bffe017e5006b961e33dce413c08278af7012b19e302c30162f05d60486078a1184018400fe389f8a3c048fbcf73904f11b9e9417ec34aae3040c07ff11a2a80e36cf184130007896101104929bdf5585ee571502de1da9ef85c09fcff7c09f55e15f1aa5754725b27b08046878ccb3e713cfc0d7578d805f57816e23a8e3b) (jP 50 (jP 62 (wHJ 0x442c350a011843d00bfbb52117b676a006e640ce58f8e02c59f46218221817ec24f14a58f893d1c2f22f76ed5c819f1171816f) (jP 69 (wT 0x6608c097f300e44d5389338614393a15c060240361ac5ff11c6eff330ebcdcb7c5b816f) (jP 67 (jP 56 (jP 66 (wd6 0x400304ecf5381d022fe478807fd62102291060586865190f0a3cb56703d1008354202277562152db02de253defcae46bc0f7dd1ff2974b1e54805d0ef92fe9ec2cb97be703c281107ef1ce1248aee63c9aa58f02de27bae4cc09b90176716189cf49860b223e383c1a38518e1b98defff601bc24c7098c107111b3926121c961ac2991e336022c309bc97b186c2289e5404da3f4c12f81a31103e4b579bffe35c06430150594919b44916083e293feed1fc035f5255c91e3467a49c429f0a91358450f0a70078c92b02b06afe6ffe257053002765a440f9dc92762a5ec2d3ef265617b40380c799bfd37542910cb59f3c41e260930822d82bc4181209404c48d98e6fff2d7c0cb5c0619d465060a6065e03d292a3482e0d) (jP 34 (wEk 0x2800f0a02c900601e8088c82384ba134a0060a311482918b670801bbf900a60774add9dbc0d45b476) (jP 81 (wd6 0xf484ec6047fc33de7a5715e25ccf8307715e6bbebc97060c4671e1ca9ec1ad4ed900f5aa0a385704feb2ac33019d98e46505a1de4bf46389fcbde5f735ded79b97426bdddcc70cad8e05bc4a93e42c09fe68195e04f2900e5d8a3c91d17d19cafcd77a3c1c022c8074c86f7278356ee05bc46a7c8047e4cc9b82d0b22223276475005295d2526bbcec205495a6e6c6205bc3ba5caa60ba3a6ba498c88680190400f7b0d9fc1b3354a70ab7720c6013ce4d99aef38693f18e4186563adcd98ab745a816f13a8f1a582017fe446ebc9f493057120150bb5606b0ad9363f4088852e89bd8665a67ea51c9f44dbd74016f14a8768b04bdd2ca0b10c9dc15c3500d0b86009580d60ad9363fa04dd0110891097304dec2cfea77d68b410151527f340031021e8bee2da32a28e2a0828023ce23666bbfc04f8445f53f50ab0d59c5b4245528e4169613a7783182b7c0ffe804f01efd7f3d279596f84a4f24d1619be49a21c23f28c72531876acaa86373f96e2d7f13cbf966fe6cdffa52783647b643e134402be3a4df1c99ecf80e7eb213088bbc3b921483327e18c791dfb3db970794a79aef6e79ce51612267bcee8770aab8f70fc02be2dccee9248e58770f996be445f01b139004c11c31b639873c047e12cf363f1af52d788f9175e1b0f0b70db9f25eb5f7072545b67e2cc356a82806c0b8137fe7fc240c8e2bf12c4f83f0bdc2b1bffa006f0a3806cfc16950f60f65f82a047fe18b9e9242621585011e92f13988bcd77c8c836a8135814cdc0479b291ec20cae9780a050049fb6a03b22086b26e95c8909fcabe6c7c4e259e6c32ae3b602f817694605bc4693dc9d9301c08bd63b9469472380685f2b99dcafc9dcd77cdc71a384c2844dc8f88e05bc4191db10a01e972c0604dfe5149b9481c84b909b9258118af9aeff6bf938a7d11c7c7ee37075400dc0b788d1f88e05a154608049e04ca8358684c88c81236e6c7c8b6d52022b552451dc386eac12498ec3000b789cebb96a986b0500eb41a68137fea502d28332688034978b15ccc8fb2299c6db1711c6451b4f175269818a02d9c5d17669b9067900702de2fb6f385c60604dec03ff898190af94b831b2f2f65478af8a147143eee0eaa0e02de1dc6e29c8127502f6c260b6873d0ea9e29700f841e2c9c661e20ddfc2617c40970513e08a538302ee9ca4e0d395f60179ec2f45e27f2d811f8a116ee47cba0265fc44fdfb0a132f4653bcd77b37276f7382e113fb9dc47c0d5a0f02de28c4e85385cc56b73c0ac08ff39268358e4388205310b09474a862bac4939aef99e2dcc60421c9d813a44387d289fb0990f94030c5e52d47810848028156940a99b4fa38e0460b80a94030523b06f0b8e649700030d4b463e708d820912fe2bde267e6bbe95c4a9e84002a04400286bcece612fb0928fa94a5e5f0f518dfee50d18117860d2c017238898441c83c81cb2c4c4712d686e1a700ef8639fe703c883e6d7b70e318f6be6220ff3005c0cc5f6c01702de3c41e51) (wd6 0x821e457045e6ea21b3a197004a6651e4a688626e5966c7eef8c14257b3721e3b816f10af77e6c422a807ad5305cf51d35a23221b112142407bda6df61009b2548599b9362f8a09363f15d2fa353834235398f374022ccd1a205bc4ea3c4e91137410080584b1b6fd10849823526348406010fc2cbbc58443584017f4d6b1510a364408864845888954a826594da6c7dbd91c040882aca2dc8de30a05bc4fb9cb8a22aa89018fde41c61c7513222f1144d2215322c56527293536de788547986f4343b2365ca278b5205bc56b7f65804ff20062e99c4f87a8680b31b90186b016ae073450637c367f0d7911686297d85304e470c70c05c380b9d0f5041ba4a68807d4809a25407b565c7805d9a4235a0c8418073e177c6ef25a029152d428b1a21202cd8fa24d078f10bba78f8d28e95c6ef121bca22c088605bc5db5cb9d242de8a3560af872646ae4d5074884487f682af0e92a07cd29553378c6207fc6d3be6e057c07e10f974900ff0f580aec601f3702dc6bb3cfa164543057c432872883e4202c985e1f49f93216a2e8acf36de2702be3f7f403fc8602bbae22702dc52b1e28fe8bdb3010f8044377148d90723803521fc8d142245112c14d8fd0a06bfc7ee7141970b8380af89d5fb97242981bb25332817018fe964046ec2e1260264e4816232e26a66c5e0dde1ba1cdb7b57480803d0565818fb76170f7d56cb016f186b79c6a7a4107383f616a02e0e7f22b76062af2e62b5297888b9010016262c21d1516e08a22c15e391212a45439b1fc0223468504586d1c8ab14bb0930fa919dd72254cfd4223e00563811785fcd0912cf22848581fe8c80c6e1e775c23f9b017cb3c84a98358af3940a9bce07bfd1c4c8eef03fd1fa40e3ccff477244b3c2fdd6b49ef7816f0291497258170a2d)))) (wd6 0x6c6a7e60e42428e3526031e1019181d8512150a9124c4213b14a92842d134b94b14e1fc065860e57c5d9ca15c581816f16b179c805045f160031402092159b2f95d1314a3861609b0fe3024c127182d9a70d0c2020028357149c17f104c467290c12fb14b79b4fdb9e86296b95fce7f33fd614b078ae82a045e4d3258a480008fa2148494102e4684f254f389e5f5738ac7a76987f02de21dfe09)) (wd6 0x22364217153d3f0c485303de49e5021509a4842425c91482b97a6fff1c3938dc4c0b786fa7d105428ea224e041ef489fa1614d2270ab64b4024a14be89082ed97fa0d43929aef63e5d8e78087d172b76680b381a015f16b47412020f2a79a8388888c9d91d4014a574949aef3b2874a56a3b04a98816f0f23772241863c29f020fc68f9a5211d3e134d92140592ab4c201d58289b297285b43e61bcf9f82a645ddd120f8d376b601fdc16c02be3367ef016045f387304629c7984514405c27712c4383f0a5cdffee81ce998ae012a1f66f81028107cb1c085a0e2021a2544888278ad37ffd0cecb4056c1965ee014050089e2d8f60e4500a807622043589ba2b88904fe2af9bffc4041fb3b6628ec2264ee05103a5c64c34de2110d8a184018440a115b37ff3ec61f3b98aec1b63fc0a2077864c34de2110d8a184018440a115b37ff3f0e770196aec1ae3e15)))) (wd6 0x7c868c05c09bf1840000151811931805836709e05e2160a0c56737ff47c233a3311f61077f40848a727e1123530701b80822326612b0a01190d84e8ba9c3fe305108d8e82c9b60e71f60482ff8b8348058f7322f383fb0c81b76c4816f0a37744fa6053704ff82a6c60eec9a5419e80836c585c01a42cf30924f84f38106c6465e287de6f7e694274a1a7ab22921a9e9c763c0a94b52af61bb6f1f7053c2f30a9cc11019f6984cee0580e9e4e908f0850724c7947cc9832a839bdf698b8e3887a1e0cff7169c29ab57b816f18f675b821c3ce043edbe315ee0662f12a78bd836c87a12e7144f09170ab01e996d00800ae385f15ed6ebb771af929fc9af816f18b5f02d46008809be02129c00812240096c01c1d4bae1e05cb10870bd4709d2c1c8120d2db02de236ae24011d4c002af383e26000518b2129840db80d84de713ce89791ddf10524b02de20dfe3f817ca0ce30b3a11788093c5687b6120f0b9056003807603f0790521ce27d13af89c93d89aec26cee13)))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨x,⟨B,N⟩⟩⟩,⟨⟨b5,I⟩,⟨d0,⟨b0,e4⟩⟩⟩⟩,⟨⟨⟨d5,C⟩,⟨g5,⟨p,a2⟩⟩⟩,⟨⟨E,⟨t,q⟩⟩,⟨h1,⟨L,e5⟩⟩⟩⟩⟩,⟨⟨⟨⟨A,Xh⟩,⟨W,⟨c0,M⟩⟩⟩,⟨⟨c2,⟨h,Q⟩⟩,⟨a5,⟨F,c4⟩⟩⟩⟩,⟨⟨⟨f4,d4⟩,⟨c1,⟨c7,J⟩⟩⟩,⟨⟨b9,⟨g7,g0⟩⟩,⟨G,⟨j2,a6⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨s2,S⟩,⟨V,⟨h9,c6⟩⟩⟩,⟨⟨j3,a3⟩,⟨r,⟨g8,m2⟩⟩⟩⟩,⟨⟨⟨b6,r5⟩,⟨n5,⟨h7,q9⟩⟩⟩,⟨⟨m1,⟨h4,d7⟩⟩,⟨c3,⟨n,P⟩⟩⟩⟩⟩,⟨⟨⟨⟨j9,w8⟩,⟨B8,⟨j5,k7⟩⟩⟩,⟨⟨r1,⟨u8,l0⟩⟩,⟨s9,⟨old62,score61⟩⟩⟩⟩,⟨⟨⟨score62,u78⟩,⟨ud9,⟨ubW,ub3⟩⟩⟩,⟨⟨ubn,⟨ubd,plush1⟩⟩,⟨plush2,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBc (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=3*k-5*s+3*a+6*d-1*o-4*(a%2)+15*i-3*b+5*yy-1*R+7*H+2*v+2*w:=by
 have old62:=jdm r pr
 simp only[grade] at old62
 have score61:=uAHr r pr
 have score62:=xON r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=qyi r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDly (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r17;omega
 ·clear*-r45;omega
 ·clear*-r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear*-r38;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 r19 r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf nl;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nl;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-old62;omega
 ·simp only[ue7] at score61;linarith only[score61]
 ·clear*-score62;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-prev67;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaXPlus67
end
