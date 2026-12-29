import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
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
private def bKA:=tree85 jP (fun i=>[jGANV,jGANW,jGANX,jGef,jGeg,jGANY,jGeh,jGANZ,jGANa,jGANb,jGANc,jGANd,jGANe,jGANf,jGANg,jGANh].getD i jGANV) (fun i=>[(wAd),(wBe),(wDr),(wC4),(wBf),(wJE),(wBQ),((fun t=>jD (t%268435456) (t >>> 28))),(wAs),(wCZ),(wZp),(wPN),(wCW),(wQt),(wAc),(wAB),(wCt),(wNr),(wB4),(wA),(wDG),(wG7),(wG5),(wV9),(wCS),(wO8),(wPS),(wY1),(wRe),(wWy),(wS1),(wS2),(wXJ),(wE),(wQe),(wWz),(wRO),(wZR),(wLT),(wbY),(wRu),(wMh),(wPT),(wQs),(wN7),(wb8),(wUx),(wFc),(wS3),(wbc),(wbX),(wbv)].getD i (wAd)) (wAd) 7 4 6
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
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (f3:0<= y)
 (b9:0<= 1-y)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (s2:0<= s)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (c5:bZAa i R g P a o m y)
 (p:0<= k+3*i+T)
 (V:bZBx l i o g m)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZAF g a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:bZAR xr yr)
 (c6:bZAC xr yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (s4:0<= rA)
 (d7:0<= 1-rA)
 (d2:0<= yy+v-g+rA)
 (h1:0<= rB)
 (e0:0<= 1-rB)
 (f4:bZCd uu rB)
 (e1:bZAB d)
 (c2:bZH d)
 (e9:bZGZ yy g rA)
 (g1:bZH g₁)
 (q2:bZBH g g₁)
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
 (ub0:bZFs R T)
 (ubp:bZIl R T)
 (pluseq67b17:bZML l o)
 (pluseq67b35:0<= 8-(P-d)\/0<= (P-d)-(10))
 (plusmn67103:0<= 4-(g-yy-rA)\/0<= (g-yy-rA)-(6))
 (plusmn67136:0<= 20-(xr-rB)\/0<= (xr-rB)-(22))
 (plusnsec:0<= sec)
 (plusrJ0:bZEp rJ)
 (plusred:0<= -g\/0<= -yy):
 0<=1*k-1*l+1*a+5*d-1*z+10*i-3*b+4*yy+1*P-1*R+3*H+2*T+2*v+6*sec:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebf k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rJ sec)
   jFEh
  (jP 52 (jP 65 (bKA 0x1d8d9a9b1715f12f7df4afbaf2a047f8147165c93e52e181161c58ee0febd78d37c6bc347c0309454481fa73c2542543c00c9fe2bf85f880fb1f682042264e103a061ae707cfa1f04e057d9825f0d52e4bc280ff9e240900d4920919410e17c8d05a4423b504fe1723ce2bf8bef4626112307080d88e4b0587c2c37127383f0d67a2704e1ac4609fc3e43a38b5ec47ad1e22a2800a1c4258330260bc3201d0dae0f8e07d1e5a195fe047e3ed8867f16147b0bd65e21448010d42313c2b0080500c247383f2f2b198bf0bfb0e4eee090c89c557417b04dbcff684bb8a248eb0ad45921bac093067c4820a940ad0a8cc589edf7ffa2cdd8a7839770d67abad18f542e1bc6f0a9fe0df881910c24229300f0b0c00e35700c029c086129f146f37df37e54de637e180ea868e35451339b0ae147df7021f9bca257e0bcb593214a68c138770402a9cb476fbf4bad06528e6f1abebf04ef89c5f342c223e44782df85f153487b0c2f299e133c6e78c41216c135c6238dcdffe6588e592f5fdda66069f012451715c7f6111f223c16fc2f8a9a43d861794cf099e373c620b0b6098e311dc1fccb11cb25ebfbb4fc0d3e2695e19a992004ebbc0c737b6011d49490196d544cd484953adb37dd3c13c77a9e0dceb80df6049c4327dc51f031e5f212dc270802990a60082090a0e4b7379e20ec0e21ad8be2cbde8127884476c219e20fef19e09fe20ee0fc9b8ef15e7c83f8250cc384c38dd7af009b71927707f19620cb92f57efe091f01455181787e2a507031e2421284d0a6924803f60cc0a9f590145a6a1e6fbbd4be9a46f1100ff3024e230dc449ae063dcd6cb42814c84918803f2390808a2011e943cde7b8e54d7ae069c3e179a32152c28fc17d5485134210242470880de6fbe6e54710865e16fb8084a86c275851f82faa9ba0102204848e1101bcdf7cdca8e210cbc2df7012d50d84e2c247f85ee20143b045e23d80f6181874050ac035848e111bff8dca47108bafb8342187d90a8b8a3f05f5a45106c001607091c4de6fbe6e547110cbc2df762254350bd0a3e0bd51b8020901848c4dcdf7cd95188065c2dee44aa85e0f184bf1d40010d888c08c2ec34001300b84b9c1f97297110f837eeda0dc0e2d) (jP 38 (jP 27 (jD 1414 0x71d0fe95b) (jD 534038 0x82ba572571e2f039101a0c020178a0101a250eb060776fbfad72b36)) (jP 36 (bKA 0x1b17403b3e0e0b829e7f12be1e0789e0c838168b363f165cbe0483be0d383ff832e2cba4832e8d0e970061b0c89e3fc0a9a54c9530d8111360dc498ba0e22f0488140b241d381fd00b03b0b269706e4743b2e00c46181387f0cf9083057a57d6582892c341c171678e8bc4a050bb82786fb79fe0283c4af4a0cf44f1f5c0144c32258fcc25fd205108742a2d0e8ec36147010499bcfc0082c14e22f62e821a5c3957b834129d253d62f04c48bc770ae4cc59fc320fa0781a4c1807056fbfc81d067b14a628967f2301d57008230c0ac3f8a60af4af851259658658a03459e3e2d13879c14c37dbafe8740e2571546587914c726e00a26191307e382ae131f5e321cd82449b0cf8a81c169d322787ae0ab0d3b75fc87a07895e2e467c3268ab1cadc0186c342b0fdaa2b81df8248621e3956b042b2d9bcf2948b53f409bc2a5f9146077e0a62884a92d526c508c5d37dc0911a980ee8e011f3405f86cb7402704b67b89358740989d0660dc2c8b251cc59897006c1c28220d05befe8061998327444382e00e46191507eed428ec46fe0b13825c44c0c620d05840000972d008848e0fc8aa685dc7ee1dabc1209de1db24e5e12182a52a50c7560386692137de985a425e0d81bf0d94e19) (jP 23 (jP 59 jGANV (wCS 0x828d3048c4b36103c0c09652cb008289c1f82b34c14cd7)) (jP 27 (jP 26 (wO8 0x1c2bf2be95f7f67c313483715cdb1603304c55e5aedf7eecfb7e1a78df0af069f) (jD 804119 0x1c2bf2be95f7f67c313483715cdb1485705c35e3b06bb7dfbb3edf869e37c2a069f)) (jP 21 (jP 59 (bKA 0x347c5828f4a3ed2f37c1b11b0e5e588bb0360d1c3d02f6df7f30a4e2a3d3e0ced1102e1501daa1265ee114382be95f878be3483a340321d7966cbe07835e1d03edbaffc9af16a320cda684f540186c2e250fe024a2199d6c66051251470d9251a5a8ab463196203a068373fe0f1e1b1cb50442501440d27154364b50c8546605215cb804958605b1fabae789142d7141e377fbce78afb9e1c093e1149e2231b210c15e95f1f13c6f0646806c9b16c0d06b8740cedd7fe158d5e9e0d74d096a8028d858441fb33a159e56703ff89a778a4341290de39de290c20ec5358c9e1d3b73fc43e86436acca4258fd9a73034f8a51f247057d2befd067c93e6d0641a42c5f0a5c5eedcffa04fa6bc580e3bf4193478161683ea8030d8604e1fb13370afcaf82df9f6d0e0a0be39fbf0506dc64438db9fc87d15e504b31955866e20182a02ef8061a8c89e3f28a3812f8e08fdd36d91a95162735c3b50d8e5aeb6e7f2173a3154a3584bf39019fb048f00c441813c7f0990918c10c40643e30704be92fbf637c6a58680d46887f166e5b815f1ec099b9ff60dbc52f16fc52fa52c35f4d429037fa80391864581fb10b848fc91f03ff50db79b058ce1712c933de5b9eb5c14dc70f8e3375f98e36dcb1f85e71e1e523e705e5d4d114802ef8bf1784c848c608620321ecc50a3ca382dfd9bcae0f66e0e00a0a8ca46fbf12d195895f9e0f91704c550d40abe2133e2229921076159f2b3c16ffb9b8431868c0e68fdd77608f0d672b4edefe4cd59ca44ba6be10fda2d41342940dd8157c56838b0a3e51e087e5f970d11b1d7da24d8a8e110dddbafcbca66a3c4deee191c64131583b02af894ff2117917043f97368838e2ca542546bd70498c5842b79fd3171af787442ae055f00c151711c7f24dc8bc12fd25fc77f25f1b985045900e3267853829e057077835cdbff9f8f2f1f7177874d0e60ef265893d5008330c0b43f356147ca3c16fee6b79407cc7b9792d60ec3470e4defebe5475a394e4dbe5bc6d71c8ec0ddc157c4d73c43237333c2bf95f82df9fb7c393483f1cfda61c076098abe5b76eff7457debf9f0d1e6be9702af88ef7706c8c84170a3f28f82df97da70d2698b2fadae5a0b70761a3cb776f7f39a8f2dc32f957f9387b76e055f135de49213bc9dfb93e66a28d22b0bb0f32d65690781d19686e7fc9296be92ee54fca28db7a902af894e71028d28ed2cd01c64b2e1705445d5befe0b445819e3a5c066a66932a0e1bf14b851f947c10fcbf92b8e2688398ebf8a03382f151e58fb75fdd34794e0ac9fae571a7e6af4dc0abe2817fc22fe45f821fbecdce524b3038c7fcbbc59853c5bcdefee784f148f5de2a5e141cf5fe6e71d7f3afc1a7c556bc51857caf047f3d27c5340cf6e0e2ae14103c75dbdff4d73969ff7a6ba702af805128b0883f922851e51c11fffa6cdf4483d6603104c546dcff9cf7ce8d68cee4dafe1fa68d2a055f1119e2d091e48e0b7e2ede1b3407471729f84fc6fe542d04ec646e0fe4b238f3df863f3234d02af8071a8b8a03f7057d2bf69f34f8746807c39f2d854178160d78b1dbbffc2f16be93e1b74d7927ea00c36161287e49) (bKA 0xd198b0a3e51e947047f2f6f86c8d8e5eb12ec1b0d1c7a6fff32dede4f9f0cee220b8a81d8157c497fb72c28f947a51ee5f9371b32beb4b5d825e3471e9bffccbc33d8ecf9371a9c44171503b02af892ff8a84160a3d28f251e32f37c188d40761cbcbb1760441a382a6fff98d73a7c193a360484daa00e46161347e615f2bd2bdcf19f911c7bcb030792030ab84b6f3f7cb9b482dfa896783c0abe1fcfe49b2e147e51f4a3f3f24bed78a12d8193cef2cee52696e0ac347b83f9cb2b9de0c7c0ffde1addb8157c4f2f8e5cf593101ca0c3636ff9e38e32e9201f173098792420b85e0f359141474a3928e32e6f06c6807439745032058546e0ff22dfa25d7e0cfa68c9aa83f9bc542160a3d28f251e32f37c1a8d20761cbc530260ec2a05b0a8e099bffe635de9f066e89813726d5007230c0a63f10af2ba57738cf9231ee5830e5c55866f3f7966cc16fe8c18a0e055f00815170fc7f252c217)) (jP 64 (bKA 0x68dcecd6150f950f4a87bef2f39a63c6ed1663a8f49d0483af583fc350e3286dffe8c15e4e3b3b7021f98f1a7f9d015786380abe3157e21c198e15f95f05bf3eda1c468e7d24de0b0d78c9875b77fb4579492bf3433f382a0c0157c030d45c4b1fb66314c12f497c38bc8a34165cb1e5e14b8b1dbaff89c49717063e3c8a04680184c281f8fc809da4ee3913235018a591680401f05aedd7f90e80504f05406ac553280e0898110a4b803118604e1fb31428f28e0b7f66a3af8f66ab380282a31c1bffc4152519649a7946347140585502ef888cf8a84ec2b3e567821f9df978cab16a86659ddfbf60861ace53fdbdfd30fb256729961ec75d978c6c3c4bf0de2cc05df16aae7825fa4bf87e0d1eaa41988843c3cbb8b7852f8b0f6ebfa5c59837892f8ed42907722b0250a85c020ac2e2a8fd1130bba5ded4e6bf0c3a24c74e491045964c13e1bb0ce8385bbfedc5560a725dd2fc39e98e1458622a00e06181607eed15082382d7d2d7c96be347cdbe0c08d440e38747c50e04383d614b058e15af0419bffe5c1c71367d37c1e322dc09968024ec30310fec51e04be3e51c0bf979af82bf33dfa908909919b9403454719379f8f5273b4bc83ffd0896c0bbc039105c551fc9365c28fca3e947e5e497db71425b03f8ff25609dca412dc13868f707f3969f39c18f81ffdc39ba502af8a31ff79648a7057d2bf19f24fba00b067cda0685460b0bc3af6f7ff13c4af1cb93deda05340fe6f243f097fc97f823fcdf4bf9b1628a96541cdb28829f8b7e1979b7fdef9db79e9c13f26fc75b26fd78b0d7d117048c0d3e0290a30330fc5828f4a3e32f24bcd571445b032f4540d8580b607c1a386460e9b6ffde7ab968e3da1570d3d38124a80391864591fd088f22382dfd9ae289661a8f629142451a8ca42a823b188c30703f1054911c647770cd18036f808228c0a83f766416147ca3d28e08fe5edf0d4d20ec72f488ee1c8222a3b83f982e4c5c4fefe19bcd1d20055f129ff150970a3f28fa51e08fe5f6fc349a60ee397cb3066199cb416e2a3dc0fce1dc977c7ebfc333cd1e0d3e2797d84be4bd25efc34f90cc72f07874363b14b849bcfdb9786c94e0b7e5120f150177c030d45c491fc94b0b36ae0d988e04b349676f46901b06805f42942dc5b80801964585b7dfc804424b22b81f4f901f89f448950082b0b8a63f6e8ab47c22ff22fe087efd992e50a5920e58ffc91e3b00c7823c5be6f7f51e7ee5df14ef84c39d9fe64b8e3fce3fa438157c5ea7b24553243e12ff25fc11ff3f4bf3758a14b241cb4478ec031e08f16f9b9febf3d1e7ee5df1d592fd7d61df4ef921c0abe2cd1cd2e123f247c16fc5f6fc349a60ee38be545c28b8e472d05b82778c8f707f3837248f8fff7f8633cc8f069f01255171707e41) (bKA 0x34768a84100b5a5ac96b1a336c180d10701d18a61605c056a0a9bffe40c04d9a6c1e91902214c18aa00c46181407e569592abc1d583d8a0206120ea0cde7f7140c26c1fff0e5c00c2c281b8fdb9016b96b4b5bb9726f8648a0ecd705c0261b51a9bffc81827e9cc087fe1ab8a82a2a8177c48cfc93620a39469473925b5142d0c93a5a252cb0a8b83f80c49a741bc0ffd04cf87597f796e7088667628c12f497c38bc8a34165cb1e5e14b8b1dbaff89c497174f91408d0030984c3c1fb633013b49dc722646a0314b22d00803e0b5dbaff21d00a09e0a80ec2a99407044c088525c0188c30268fd56620a39460b7f4daac1e9b072081512a2df7e0144a2524af9a1d458245405df0f71f1114c908202d72d6087f25b9ab6b23b7a802e2b52d36f7f20e096a55050955d68d6c6c151600bbe0188a2e270fcf0afe57e087e7e32fa886c8c8f5f5705c55f2efb75fab87c3276af9d495fb887e8d82a2c0177c4dc38f4e45bad31c9f824fb71a2300bf8397f444b92c10fd652517cbc90781c39b77fe2c0a530e0f3ca47238e8177c02094583e1fb24445425c28fca3e08fe5f497da70cc68032fb720b45c937151e5b9bdfce6a3cf7258f738754620a05706502af8a777a0a3a51e12f7b0ebc5e07878140181518201a56ebfa30683e3518e84a3b601216ae00c36171287f243e12ff25fc11fedf4fe696e534b58325f2c0af8a5f8cf36ffcbe78bce6785f24bf3d64feb96e3fd15c14c0d3e2cd5c704be92fc7e27c6978a22d01f93b0b015c0b832f0ec0d9b6ff3e4b852f2cbc77425e193a6ad00391860531f940a0d2838ea26a3681483ea35804c1421d41d041e03a9bbff90b403812823a90d01a88f03bc18950072b0c8ae3f4111c88c16fe9ac50590d0f45250928d456811d188869c0fc0289118cbdd8651a06df00e35171307f10dcec50a3ca3a51df96cd2e36680c8e9d74541b048a8dc1fc8349c676043f2e34f35e0d3e0186a2e258fdc19b56c64b851e947da5e6e0c4cd05978b8527140a2e2a38baedf7fc0e251c5170c7dfc197a65e4aa8038985c501fc55be0afd2bfb7e375c328d203d87f89383b835037875f157dbafede3dc5af8a9e0ed0eb87de9ff92354285bdda2a12828e947251c65cde0d8d00e872e2d02c1d0a42d0a8dc0fe41912ee9e0cfa69c90a8030d85c4a1f8ad2b255783991107b16060c2c155bdfee28184cdb26fa0030b0a06a3f921051ca34a395d34de1834069342a0c820545b9fe8eb9e02898414ff869cd7069f00a35171207e7097e4be9bb2f25e6dc509640de9ac570630462dcdcff3e938b72d639c087f70e69dc0d3e24b9d922a9927097e4be08ffbe979bb14259039b2e0ce3dcdcff7e7af3fc139371d64bd7d8774fe069f11ece2d091e48e0b7e2ede1b340747172a5852c716542d04ec646e0fe41a491c7fefc31f997834f8071a8b8a03f154a92a326b0c2207228040a0703a16b77fd8a8199b0ea7f400606150e07e4b)))))))) (wE 0xc20c5a868c24))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,a4⟩⟩,⟨⟨W,a0⟩,⟨j,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,e2⟩⟩,⟨⟨f3,b9⟩,⟨b1,⟨b3,s2⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,c5⟩⟩,⟨⟨p,V⟩,⟨a3,⟨b8,b4⟩⟩⟩⟩,⟨⟨⟨A,c7⟩,⟨b7,⟨b2,B⟩⟩⟩,⟨⟨J,a8⟩,⟨c8,⟨r,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c6,a2⟩,⟨C,q⟩⟩,⟨⟨K,c0⟩,⟨F,⟨s4,d7⟩⟩⟩⟩,⟨⟨⟨d2,h1⟩,⟨e0,⟨f4,e1⟩⟩⟩,⟨⟨c2,e9⟩,⟨g1,⟨q2,q4⟩⟩⟩⟩⟩,⟨⟨⟨⟨r7,ubT⟩,⟨ubU,ubW⟩⟩,⟨⟨uhH,ucI⟩,⟨ucd,⟨plusbsec72,ubZ⟩⟩⟩⟩,⟨⟨⟨ub0,ubp⟩,⟨pluseq67b17,⟨pluseq67b35,plusmn67103⟩⟩⟩,⟨⟨plusmn67136,plusnsec⟩,⟨plusrJ0,⟨plusred,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBr (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (sec:ℤ) (red72:g₁=0\/zd=0) (s72:g₁-g₁%2<=sec)
 (rootLoc:(R-T)%16=0)
 (common67:bZOs d g g₁ P)
 (strong67:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1):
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
 have nsec:0<=sec:=by clear * - rGG s72;omega
 refine uDwi (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) (rJ:=((g₁)%2)) (sec:=sec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r13;omega
 .clear * - r13;omega
 .clear * - r6 r7;omega
 .clear * - r27;omega
 .clear * - r31;omega
 .clear * - yr0;omega
 .clear * - r43;omega
 .clear * - r44;omega
 .clear * - r46 r7 r8;omega
 .clear * - r38;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r19 r41 r8;omega
 .clear * - r18 r19 r42;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - ty;omega
 .clear * - tz;omega
 .clear * - tu;omega
 .clear * - tw;omega
 .clear * - ext₀;omega
 .clear * - nc;omega
 .clear * - nd;omega
 .clear * - nonzero;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ext₀;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - nb;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex na nb;omega
 .clear * - eu ex nb;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 .clear * - s72 nsec;omega
 .clear * - common67;omega
 .clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 .clear * - rootLoc s72 r32 r30 r18 r45 na nb;omega
 .clear * - r18 r30;omega
 .clear * - r45;omega
 .clear * - na nb;omega
 .clear * - na nb;omega
 .clear * - s72 nsec;omega
 .clear * - ;omega
 .clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
