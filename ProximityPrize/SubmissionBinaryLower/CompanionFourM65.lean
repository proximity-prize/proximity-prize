import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionFourM65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGvj,jGvk,jGvl,jGvm,jGvn,jGvo,jGvp,jGvq,jGWA,jGvr,jGvs,jGvt,jGvu,jGvv,jGvw,jGvx,jGvy,jGWB,jGV7,jGV9,jGvz,jGv0,jGv1,jGv2,jGv3,jGMt,jGMu,jGv4,jGv5,jGWC,jGMv,jGv6,jGv7,jGDp,jGWD,jGWE,jGMw,jGv8,jGWF,jGv9,jGwA,jGV8,jGwB,jGwC,jGwD,jGwE,jGwF,jGwG,jGwH,jGWG].getD i jGvj) (fun i=>[(wE),(wJY),(wCS),(wI3),(wAy),(wCb),(wEF),(wD3),(wFM),(wHS),(wAk),(wBA),(wFf),(wFU),(wBT),(wE8),(wDB),(wFR),(wB4),(wQI),(wDg),(wA9),(wAh),(wNJ),(wKC),(wDU),(wAm),(wAT),(wGU),(wSf),(wMS),(wSt),(wMc),(wD9),(wAb),(wM),(wAU),(wAc),(wAF),(wJE),(wKd),(wMu),(wBg),(wAw),(wBe),(wBC),(wLO),(wBs),(wJ4),(wEo),(wFu),(wD6),(wJ2),(wG8),(wD7),(wE3),(wJ3),(wJH),(wHd),(wDo),(wKl),(wGM),(wDH),(wJs),(wI6),(wHn),(wEK),(wJ),(wBf),(wFk),(wBB),(wA),(wLK),(wCu),(wCF),(wMI),(wa9),(wD1),(wHr),(wBO),(wGn),(wFS),(wRT),(wAs),(wGA),(wFQ),(wGo),(wG1),(wAl),(wA7),(wJ0),(wWd),(wBI),(wGS),(wAV),(wB0),(wV9),(wSo),(wDq),(wI2),(wHy),(wCA),(wKq),(wKA),(wEP),(wIi),(wME),(wD2),((fun t=>jD (t%268435456) (t >>> 28))),(wEO),(wDG),(wT),(wBj),(wHo)].getD i (wE)) (wE) 6 6 7
set_option maxHeartbeats 140000000 in
private theorem uDkK {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG:ℤ}
 (w:0<= i)
 (D:0<= -i+e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (y:0<= a-z)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (J:0<= -l+2*s-o)
 (p:bZIk s l o)
 (p8:0<= 1+2*d+i)
 (a8:0<= -d+o-z+i)
 (u:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (b1:bZAh T π₀)
 (S:bZN a i m π₀ e)
 (h6:bZm l i m)
 (c1:bZAK a i R m)
 (f6:bZd b m k i)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (h7:bZ9 xr yr)
 (Q:bZAC xr yr)
 (e8:bZGt l o T g yy R)
 (g3:bZMX l o yy R T g)
 (b2:bZGC l o yy R T g)
 (L:0<= 4-R-T+v)
 (a5:bZC7 k l s a d o z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (g0:bZJK R T rA)
 (U:bZD3 R T)
 (n4:bZFR k z xr)
 (e7:bZDY k z xr)
 (score62:bZJy k s a d z i v)
 (u78:bZMW R T)
 (uAHE:bZMY g yy restG)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (uch:bZFz d uu)
 (ueu:bZEJ d uu)
 (uxC:bZFl d uu)
 (plushirestG:0<= 4-restG)
 (pluslorestG:0<= restG)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (plusred:0<= -g\/0<= -yy):
 0<=4*k-1*s+2*a+2*d-1*o-2*z+14*i-4*b+1*R+1*H+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG)
   jF5
  (jP 50 (jP 37 (bKA 0x3e44d892d4698c1b364d454941222f239a63d80641898c3606886268e67d18d7af025e073c120c85798c1b36924927ea7932d1a452470d8d9850e57a539269904e7ae5454012f0d477451224a49d263d724852238361b3397f70e44d190271e7a1120c027416cd984a67ea7932d1a452470d8d9850e57a585ec8273d72a2a0097862379eb039354ae9d263d724852238361b3397f7217990271e7a1120ac67b0a704b888b1c3fd9e438234097e0d0be2a4003544458e1fecf2634097e0d0bf6a3311593cd71e80721c19068056151dc26e733f5c6adcac1e7b390662bb66cc09a67f53e465a2664387e3470a0e57b0c2bc9cf4e542cc04bc3113cc5816948ddc78c0c998c9c3f93b43384f43903a23c9e6b2398a4646601f0bb389fa67e6863a911f7d790541fd88d32f24191c9d93ce70051d02c090801d10cc339fff8fab309e01bd320c0371524d18f9689d08107a731c1042ce0a89e2e38017b3adf279b1ebd14c3263c21022f1082fb49260912524e931eb9242911c1b0d985c727f3c72268c813a089060139290de2604fd71d69f1c35518de707eb73d8b19c176349022f0b01f3013fc2a81884a09e727efc85e19b025f0840fbcc2745c182ba518120d0722302066707f59cf31625cc68924603005df44c1029a419110d071905b0ce707ef9cf31224cc48a25603005f014fc087403109413ce4fdf9166c097c2003e34c609316c1dbc322a221a120a030f98e90c98400600e57) (bKA 0x44491a630d989b364d1c82417d807502f620ca9b405b02081b4e67c0c40e7a0197da0e44151012f0f4bf492263239a63d80641898c3606886268e67d18f1819ab025e073c120d4b7e0aaa23495e8dfbb3a40735c5b0144d6550afbc44b1cdfafb80201981e9b94c025e1e95e445e4734c7b00c8313186c0d10c4d0919cdfaf5e04bc0e7824190afb1b36613248bd27ea7932d1a452470d8d9850e57a535f68060b9eb9515004bc361de48bd27ea7932d1a452470d8d9850e57a535f680b0b9eb9515004bc361de6527e97eaf04cab515260c111ccf44ffb406499ab2555009786053d27e97eaf04cab515260c111ccf44ffb407c99ab2555009786053b098249e83f740f62ac893603e054129ccf873ec02523ed5c8aa8025e1a93e249e83f740f62ac893603e054129ccf873ec02723ed5c8aa8025e1a93f3124f4ed68e62ac444cc102ece67b139f600948fb2b22aa004bc3225d24f4ed68e62ac444cc102ece67b139f6009c8fb2b22aa004bc3225e609117c93a4c7ae490a44706c36672fee1af5a00c0b8f3d0890621389117c93a4c7ae490a44706c36672fee1af5a0160b8f3d08906213cc1222f927498f5c921488e0d86cc2e393f9e35eb40181741120c4271222f927498f5c921488e0d86cc2e393f9e35eb402c1741120c4278cc4564f35c7a01c870641a0158547709b8ab9cdfab72b079ece4198afb1b3661322ba4fea7c8cb44cc870fc68e141caf61357ca84e7a72a166025e1b10e324e8fef41364b220c131ccf54e7c4c999b2c56025e1591ec0649747b4e879a89198e0f82804d399ea1cbe2597cd4e5428c04bc3521f24ba7b5d1e62993338282ee733da4e5f12c8fd94c8a54c04bc321fc488ae49d223d33c8860f868ce5ff4356ca04c79e89482c19c488ae49d223d33c8860f868c3a393f9e356ca04d09482c19e34c60936621d11e0aaa21a120a0245)) (jP 54 (jP 44 (bKA 0x2499798152c4e9040c34183a18907c3e727fe685651a149050a78a96274868d060e854907c3e727fe685651b14904ea3c661602d48e25e820d83d1ac1b07e8ab87c46e72bf7cc8c51caa1595a2aa41b96ed45c47a00e0f1b070690a609cd8e57df31625ca85958aa41782fbaf30f80a74b8189bf4c9ad0627918a8cb595e086246723a417fb6497a300df05380971053f899bd7a6ea4ec0302c33760ae3a3ccef1c7cd384f8103385f6195d029e24469d9460ef251e535211d372ea298040a9a403648882ce6c82d6197385f38d1e6a04a65107227229520ecdf751cc000e8cae113abc7c0f10de70be6e52b017892c6c1399403a3c520e52f750d80026d00361d28fa1814086727ebc543c11b280c8a68a520cd27f5e843f6653dc8a769c088113e0444273808018261b601b02bb9c2f5dd53043f27bcc69c0063c4947df6a3ef09380fbcee20088fb422483c602481ea0b6b36d028b43544e17d586fbe6bf09f7a78c9da605045e6b9d95431060be68205810ab5016ec0caec879b385ed4a80137b65128736408bc4143d87e029e7e0716febc5e3b8eb65fbdeadb93c7b26c727ae17fde94fe8e01beb53c04b88683fe029e7e0716febc5e348d1f97ef7a7b0ebbec8b1c9eb85ff7a53fa3806f47d3c04b88883fc5b9c08f04a753c800ced97c9c1120b2ca2707d7890fb9c0ff040970d8fffa8216cad99864e1bc2b01908233c2c9c1fee63417bc198720c4f761baf080a75a3e918c76d25cb10b9c8e07e92c09f2c04b85277f014ebd1fdc61c3ec7dc94dcf12e98e4f60ff134bc09febc04b86673fc5d59dd7b3446a8c62d8d504a3c46571a399211c09b391f500de2386d098d392622b520e8df7fbb0ca73e44eed260f20209c1c9e4161b0c1065843cc0e3dcb391e9207ff62c3239f93cb907295d812f150d76a1e23d2840694d851220b619ce4fdf161e11f345d20accf1c053af5ece286076de724d83f2636399cc1fe925e04fdab80970d0c7f8bab235) (jP 56 (bKA 0x1f121439ef904074e6a31787c1400c150d4131c1fd32c83e1cf2cb20906a5be1fefe4be6459385f0e00834360d1c1ffe5e0be3fcbd96905eb7a499a7c94e62ac5e13e18010686c12383f8e52613e9e294ca4172cfd336103b731f6430af0f0283c3e0d1c1fef29b0af49b284ca4192be69f25f322c9c2f870041a1b068e0fff2f05f4f65a4152ae09) (bKA 0x24bd6be30b9ca223d541773138a879f2a784c650e7c3ae707f624857e7355a1ea90691b8abd4b009013f986d8090731dad94ef8511a90d5d85ef9c1fae26c149f38f75a6796908b17a873f1006454f1f9eae56b0f8516173383fa32138bc39f19f80ef40907113c8a3b41920b48480361f702531bd3c44a424a689e30b067862524be1a2985f82542aa385f9fb5bd38c4fc06a682533af0c5b027c2fb1df8c00808d04c32461a73b1c1ff339f1df1b015a139fb8182ceb390844c2e730b89426350a9c1f89fd060999942414c1ec2e72898a34c0b780277018766a43ca8344d45e9c9f9e9444e8811f85b03cc12ba7498f5cb20c88e0d86cc2e393f9e4d2902741120ac672598abae6e111e72d6224b61bce37d8579285474193d24152af03887405bc40777106078b5286e5e05a2b11e9393fde89127d9408bc3413c63816f4818f62ac121d9e0b55fc8a588d6b197ce378aa58fa5c44bdcc08bc3d7fe65762a71f3d595b87850c2dce0fe59098b8e7c06cc130905afbc0f2c4e1f4737b1300737a18831781c7fa11e0dec18608606097832389c1fe89cfcdf2361c58945c8e32f0a4c48517be43cfaf5186c0b7a06ecbc10289e706d91bb3670bdd9972de82cb4c0c08fc3379d013f84895ca8738bf6652d008fc1b77e63894ee94e86b18b41a274228700e385088bce17e4ac06ee694f3eb8093669426dc32d16512121d74958a8093a00918c39020d0ec8ed4707f158098d279c1808da2f0f5dc0e5cf7558a84b7259bd1e48e17a38f8b02ef075c770e2db1260a9aec232a7a0d06b1606044244e4fef43605ca8364aa549060b78a9aec232a6a1506b1606044244e4fef44e05ca8364aa549060b7894d388080000690645105c14e2805c32060727f3d1202748932c06a5bcc29baa107b2d8c086b0f9c7f81f341b0394992095bf1f9b7092098b0f0ca9c241c0e1ab8779c7fc06f98d85f81b94a6d20d927b5f2334b2c6405bc4067a0139c12470410c066d29c84707f4ee64f15495823f0d1b7658c9c09fa7923978702437813940bfb16a01caf1719f6a15f04f81f047e1c35f3079bd4708389f2dc70ae18e6fe0fcc50bc0f2c221482a69c7a6dc22458a026f2af18051c321f8e4fd41be6806c06e510a10348362ded30f9189c7d34f3b1c033e361938983c13f0804a428e707fc79f1f115d3ca029bc83c67c8634f74f3b1c033e361938983c13f0804a428e707fc79f42ba7940537906ecb908aeef036783080a8e0a9c9ffa2e816903ec7c4bc3cdea38807d95e828d61d9c7f8c3f3102b03d2279e415b0ed37ab040c13e578c09e1c5c71fe83f320e03f3a4142fe7cdf52608123b01e2837862412cad9c7f921fd0b81f48ef5e4192ee5d))) (jP 47 (jP 18 (bKA 0xf1e3c78f13b1a04c840010001a105e71bf174ceb783c8209be6657d7a918c6014000081019338bf0c195b0640dccec2362616c4679bd70047c708024200040485a727ff2a4d09e83c1f20b25f1a6f8027cf820582b1e38bff971809e810d209257602d45e25ec30e88b06f89c1f0ec056713f7cb4d2be742da417c9e3a389d84314187c300729804e27fcba979894e413c8f0f18d40347e1b) (jP 60 (wA 0x878c6a) (bKA 0x3c78f1e276646b16be34d0b66d4a6472671be1533336085cee9be20411208b8c07416000592c1c5fe17544e07d0c7ff617adec3331ac39b00ffc5804f1b04afa0fb6542971a790e71ba5a6c92d75a46e08f86f6fb029e60226ea0582360a0a9e8e71bc955948d44ac11f8596bcccaccf5ea46c308cd9b528e28164c29c3fad6708c02967daf8d342be6be22214470fc420c8c312020534bc01f9c3fe8ce28bf02fa2c7bf17b01e58f1b18407602a3843f4f8c70fc619f111e8a063c22afe2581537d464be31c350d0de4bad02670fd9a398d53615009785d5bd2fa59684e964286657458a4e1fc6cd896a352a009785757c2faf5231ac3508c2a4580f3883cd14085063a3738be34f965445c11f85d53b549c0800672e047068af02a04524a4538bf35196544bc11f86353b08d8985996385af919a5963202de2033d009ce092382086033694e713f42e513278aa4ac11f868dbb29735d459512b2c63424c28659c5fde3814d0d8172c9c905a67fc2873df2080e9cd462f0f8280182a1a8e1fe987c3904c39e5964120d4b7d3e4a731562f09f0c0083436387f8e13e326124f14a6520b96760aa4625d8c3835068378b82c3a026713f79634c6546c152417ade2a589d80e34183e15039604713fe5b4d946c52413a8f6231319d5b22d7506c6c25c711040713036745b9c6f4fa97cce23792ca3115c11f87f4f8fcdb852e081379cb8409784f8db9c5fdf60b1372a1178690614bfcf5ea458468e8020bac1c64a0b0de274a8813385f140382f2d297664942906947ad1200052819d2818662c912149c2f840503ca731c499a4a09065439692000cb15861f0c824aa70fe203079753390904f23ee603d49e0105b9ac530e865e3be25e130fc056713f7c8a05b4cf289b429a41d4fff49c0085b316108e89971e413813943022713f7905042614539416a250e41e4eff5042d95b330c9c37856032104679c3fee1bc8681978330e4189ee5f))) (jP 62 (jP 45 (bKA 0x2c2498497a7351f150505050712672ff7360ac18a262413afe7257a74102d47b1d4150541911f9cbfcb3583e068a098a41784e25d33438703060c49397fd3415059240fcde926446149f4590f330d0c2399e898472be362c8b50e914025e15e1e52fa591e469a184e6b458472bfec925a865994025e1560f495ead0ac7304c7b15580c091539159cbfd73785a2b06e7924190af1180e95f46c004dcd32450973568fc28e57ef64646d40ea51480978664b9d2beb4001d491950a1b1f913828e57e36e1694070952880978657fb02e96fa4b02052dce13990718221f8062c91bc22395fdedf125a906f4a0a1012f102f7d2fa58015ba84d81061c69302395ff6c4b507a5018f0aeef8952649f570b8f4006508814180300884b9c8fb1eb9898b925de7e419a4e17) (bKA 0x88d9b30b89260d2fe9f3163e1ca58a27c21cafb5cd74619728a8097857b7d27e8f328d14a7a2601caf85cb70e61c8500978050a4885bb3e0a490f2e395adef2b1b9c14932a6fd5e09957a1a4c1822399e8c66c86cd592aa804bc2b23cf4c5824988a725a9260a7b5a398ab90933040bb399ec625b019f6564554009785baf9a94c879b89266b9e9875cb838a58509f397f9ce69d0c19f42904da3ba8d77200cb0cc556191c6faf3ef3f01e458284de437905633f2c5195da40573c8026268c44d05c2f1c4fb99f444311929a0273d7ec338dfaa086670484ce8fec28528c17d5d24c55d737088f396b1125b391f615e4a0d210646bd0920a95775d738df06467c4d8ad0a3ce4fde17f9c405c8f828a67910f20c34f70c2f49616345e12a1244f871c2fde44a3c0fc10e6025d1ee582490f370f97e99c0177431f1893cb1109c3fcf25c9ce1c08bc2acfdc726cdad6b713e89d8009cc6c00103b72bb150c894a9c8fe0989282cc234fd860b3b8f26cdac6b5ae94236753332218e5ae8e4798a5c2a08f20de06fc2acddb569bdab9eb04e628b58cb15631c03852712870bcaf78d5870a6a2be4a298e04bc40cbdb362699fc0813dc2009b07185e3482c150ca397f643bd0ccee58018f0d487b8bf37f41fc1fddc2275009dcdc3e11fa40586ff397fd1737df98440031e1d64e254cc413650505e753ee0f8a88b00e63ebf741f720262aa42c3c2ac9a8c1b1cbf6b0de99af915031e1862e5b)) (bKA 0x44496b16c149f264102cc771cc5d1159c3f88f0cd60d812499e0905927b0b93f44c00939cca308f3368ac31c2f4f2d8b9139d294012f0c2a72a7d52000ca44c6830b8e49a031c2f13c36914a552650012f0c6ffb58b624e99a1c385591272ff531c250499e481fe3ea6d62d8ca57e52c4c9384e7b8c01780e09972473387ed3e5b7c2ce0972f022f0e38761ca5bf4ab0382ab73c2799120021c1187f00e2a48f308c70bdd3fcdbf12ae5f4a2031e22efe2727e8d8209b7686401e060e1e324260c70be9e1b711b9e96031e1aeee15)))))
  (_zz8 (_zz8 w D j c6 b3 e0 y f7) (_zz8 t p9 f3 C d6 r b6 x) (_zz8 f J p p8 a8 u b7 b1) (_zz8 S h6 c1 f6 rowX63 I a0 A) (_zz8 c0 N h7 Q e8 g3 b2 L) (_zz8 a5 h b0 b4 g0 U n4 e7) (_zz8 score62 u78 uAHE ubW ub3 ubn ubd uch) (_zz8 ueu uxC plushirestG pluslorestG ub1 ubb plusred bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four true (k+4*H) o l a g yy R T v fee):
 0<=4*k-1*s+2*a+2*d-1*o-2*(a%2)+14*i-4*b+1*R+1*H+2*v:=by
 have score62:=row62k r pr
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
 refine uDkK (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restG:=((g-yy)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r47;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r0 r3 r33;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - tx;omega
 .clear * - tz;omega
 .clear * - la;omega
 .clear * - la;omega
 .clear * - la;omega
 .clear * - ex ey je op we;omega
 .clear * - pa;omega
 .clear * - pe;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - score62;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - ;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r40;omega
 .clear * - ;omega
 .clear * - red;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionFourM65
section ProofsCompanionFourM63
section UnitCompanionEa63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKB:=tree85 jP (fun i=>[jGMx,jGIJ,jGwI,jGwJ,jGwK].getD i jGMx) (fun i=>[(wST),(wRF),((fun t=>jD (t%268435456) (t >>> 28))),(wYh),(wW7),(wB4),(wE7),(wRa),(wMR),(wBY),(wQN),(wNn),(wBE),(wD4),(wDN),(wAs),(wLQ),(wPr),(wJC),(wGT),(wEd),(wMU),(wZE),(wGY),(wQP)].getD i (wST)) (wST) 6 3 5
set_option maxHeartbeats 140000000 in
private theorem uDjs {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (c3:0<= b)
 (M:0<= -i+e)
 (b1:0<= 1-e)
 (n:0<= H)
 (g0:0<= z)
 (a3:bZAT o g m)
 (E:0<= k+2*i-m)
 (b5:0<= k+2*i)
 (K:0<= -2*d+o)
 (a6:0<= 1+2*d-o)
 (q:bZDN a d o i)
 (b6:0<= g)
 (y:0<= yy)
 (A:bZAC g yy)
 (f:0<= -l+2*s-o)
 (D:0<= k+3*i+T)
 (d5:bZBx l i o g m)
 (G:bZm l i m)
 (b3:bZAK a i R m)
 (r:bZDJ e g d o)
 (t:bZD4 k a R H l o g)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (p:bZh l a o R g yr)
 (B:0<= a-o-yy+R-g+zz)
 (c0:bZF3 a o yy R g zz)
 (S:bZMu R T v)
 (c8:bZBE k s a d o z i b)
 (j:bZF2 k l s a d o z i v)
 (c4:0<= 2-rA)
 (h6:0<= -R-T+2*v+rA)
 (c9:0<= 2-rB)
 (N:0<= 2*w+rB\/0<= 2*w+yr-zz+rA)
 (U:0<= 2-rD)
 (h2:0<= rE)
 (x:0<= 2-rE)
 (u:bZJc w yr rD zz rE)
 (d1:bZAY R T)
 (b4:bZMp yy g rE)
 (e3:bZAY yr zz)
 (c2:bZAY a z)
 (h8:0<= R-T-rA\/0<= -4-R+T+rA)
 (p9:bZP1 g xr rD)
 (old62:0<= 2*k-l+a-z+6*i-R+2*H+v+2*w):
 0<=2*k-l-d+o+6*i-R+2*H+v+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebe k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG)
   jF6
  (bKB 0xa52a71bc07f09b78db248a4de3c220d8746c1be2c161d7ec16f2de0978698f40de023b7e13bf0bf64d46fca88615f12381be303075f9027a6f04bc36bf5082237011f7e02db83784a0a779580523a52148121d7e68b72dc08736cd810e1ddba089a4c986f16ed0256e536b1250a70473a364364164ebfea03bcadc10fcd80f19b95be8038144c461729bc376024dc8da8920a6084f09d1644c8ebfa80de4dc0879b0644dc9be874ae19d0aa569c077d29130917342110c2f811717e9c75ff84a799810f0babcd34ce079a244891884068427cebfe04538e02ff3e8514ed479a244891884068427cebfe04980bfcfa11cfb7809fb0da04f61b648ec0a70180f45246f84909275bec343b1d9ec0878752f5aa3e033b1e5ca8d35c45fd71cc01e3afd71d176c0878530f30d603c04f95fc248e571906d00d272458660e3f0adaa88ba4cc1a5c301f1dac3b580d31d6f01c657f18fc12476b8c04fcafe0378cb1e301f49238ae3106d00691c9130cc0e3f056d2a22e49981a5c180f876b076b00d31d6f80e2c7e0491cd71809fcaffa035692a320b8f80cec3b51a6b88bfae39803c75fae39be176c0878550e68df34f053a049b13469114620f80530e86c0a7858161d5fd8581a789bc0bfd3f4407fdf4a740936268d2228c41f00a61d0d814f0b02c3abfb0b066f02ff4fd0e5dea28844f1e5765214e1254041238e80c4fc4c0e03018eb7c80c3e54f8e029e1c37cf1c69c4991392e9c382831c701786061d6f26183ca9f180a78645f0a821fa4c042a1ef077561350f78b1848984640609048eb7a859da1f1040a7876ce6901a39688bb85000b850381011d6f90203072b83804ebe99343ea484018814f2ccb38a23ee1f43e83d3adf881c0326d43cc0098c8654fd0072a8a0882e56fcdc00937236a248298213c274591323afea037b37c360c89b937d0dd5c280c09f1a1043b0a3c2830204eb7c16560c001016442817a10f90e2a010a87bc1dd584d43de2c6122611901824123adea1ef687c41029e1ea79a4c9887308c20803083395358e509eb8dd1ba175d6fc20b019db0e50026684b3e80301454441728df37204b726d49214c21785d1c8b23aff406edbe361916e5be8668e1510900de1fab70026dc0dc851ee2b80613314c15c130263afe705fab7c0a66408787a7ec0210a0111222a28275bd04410cc0d021e0080926148bcc4159a97e1857160e6a8bc986050e1184213adfc108b0702e6d9c71810f0d0de78e34e04f4ba70e0a0c71c05e181875bc9860f02744f8c053c322f8445f94e00938b822d86226f00e8c5c53420e14a8aa837e0aa0551d6f3781e1e2f81b029e2393d66a04d01f1c0d7c1d509cbc540490440c0404eb798087b3e1014f0b87cd264c852e614a14292614a54293e14af4291614a38528614aeb7e8520c29430a56c297285202148d8f82c29740340a242d8b94bcb05c2001b42121518283adea10f78a1052043c280f08c608784610075fc0a78260e5f)
  (_zz8 (_zz5 c3 M b1 n g0) (_zz6 a3 E b5 K a6 q) (_zz6 b6 y A f D d5) (_zz6 G b3 r t a8 a4) (_zz5 a7 p B c0 S) (_zz6 c8 j c4 h6 c9 N) (_zz6 U h2 x u d1 b4) (_zz6 e3 c2 h8 p9 old62 bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0<=2*k-l-d+o+6*i-R+2*H+v+2*w:=by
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
 refine uDjs (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - ;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r11 r9;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r0 r18 r27 r29 r43 r44 r7;omega
 .clear * - r8 tr;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pe;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf ng;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - na nb nc nd ne nf nh;omega
 .clear * - ex ey je op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - nd nf;omega
 .clear * - ;omega
 .clear * - ex ey je na nb nc nd ne nf op we;omega
 .clear * - na nb nc nd ne nf;omega
 .clear * - old62;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEa63
section UnitCompanionFourM63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKC:=tree85 jP (fun i=>[jGwL,jGwM,jGMy,jGwN,jGwO,jGMz,jGwP,jGwQ,jGwR,jGwS,jGwT,jGwU,jGwV,jGwW,jGwX,jGwY,jGwZ,jGwa].getD i jGwL) (fun i=>[(wV1),(wMv),((fun t=>jD (t%268435456) (t >>> 28))),(wD1),(wE),(wBJ),(wCg),(wBs),(wW),(wYa),(wFQ),(wAq),(wBS),(wAH),(wE5),(wAI),(wKg),(wYo),(wBC),(wNv),(wCl),(wKd),(wCG),(wAF),(wOk),(wDU),(wFL),(wF9),(wDF),(wAk),(wJW),(wCs),(wAV),(wLg),(wGl),(wGS),(wDr),(wB4),(wEb),(wIR),(wBX),(wBg),(wH2),(wKc),(wHl),(wA3),(wMT),(wOm),(wBn),(wML),(wBK),(wWS),(wGn),(wMg),(wCY),(wHX),(wBT)].getD i (wV1)) (wV1) 7 5 6
set_option maxHeartbeats 140000000 in
private theorem uDju {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG restM restX restD:ℤ}
 (w:0<= i)
 (m2:0<= b)
 (D:0<= -i+e)
 (g9:0<= 1-e)
 (j:0<= H)
 (c6:0<= 1-i-H)
 (b3:0<= -H+e)
 (e0:0<= a)
 (f7:0<= z)
 (t:0<= 1-z)
 (p9:0<= m)
 (f3:bZAT o g m)
 (C:0<= k+2*i-m)
 (d6:0<= -2*d+o)
 (r:0<= 1+2*d-o)
 (b6:bZDN a d o i)
 (x:0<= g)
 (f:0<= yy)
 (g6:bZAC g yy)
 (J:0<= -l+2*s-o)
 (u:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (b1:bZAh T π₀)
 (S:bZN a i m π₀ e)
 (h6:bZm l i m)
 (rowX63:bZ7 a d o R g i e m)
 (I:bZq k a R H xr)
 (a0:bZj k a R H xr)
 (A:bZl l a o R g yr)
 (P:bZh l a o R g yr)
 (c0:bZAs a o R T g uu)
 (N:bZBJ a o R T g uu)
 (k6:0<= a-o-yy+R-g+zz)
 (h7:bZ9 xr yr)
 (Q:bZAC xr yr)
 (g3:bZMX l o yy R T g)
 (b2:bZGC l o yy R T g)
 (L:0<= 4-R-T+v)
 (a5:bZC7 k l s a d o z i H)
 (h:bZEC k l s a d o z i b yy R v)
 (p6:0<= rA)
 (b0:0<= 4-rA)
 (b4:bZQZ R T v rA)
 (a2:0<= -4-yr\/0<= yr)
 (d0:bZCh k z)
 (g0:bZJK R T rA)
 (a7:bZJP R T rA)
 (k3:bZQR yy g yr)
 (score62:bZJy k s a d z i v)
 (uCri:0<= -(xr-restX+(-2)*(xr))+(-8)\/0<= (xr-restX+(-2)*(xr))-(0))
 (ud9:0<= 1+o)
 (uAHE:bZMY g yy restG)
 (ucp:bZDV e o d g)
 (uAj1:bZCt xr uu restM yr)
 (u79:0<= -(xr+uu-restM+(-2)*(yr))+(0)\/0<= (xr+uu-restM+(-2)*(yr))-(8))
 (uCrl:0<= -(restM+rA-restD)+(-8)\/0<= (restM+rA-restD)-(0))
 (uAj3:0<= -(restM+rA-restD)+(0)\/0<= (restM+rA-restD)-(8))
 (ub3:0<= 1-i)
 (ubg:bZHr rA)
 (uj6:bZZ d)
 (plushirestD:0<= 4-restD)
 (plushirestG:0<= 4-restG)
 (plushirestM:0<= 4-restM)
 (plushirestX:0<= 4-restX)
 (pluslorestG:0<= restG)
 (pluslorestM:0<= restM)
 (pluslorestX:0<= restX)
 (plusmixB:0<= 4*fee+restX+yr\/0<= 4*fee-zz+yr+restG)
 (plusmixD:0<= 4*fee+restD\/0<= 4*fee-uu+yr+rA):
 0<=3*k-l+9*i-R+v+4*fee:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebc k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee restG restM restX restD)
   jF7
  (jP 45 (jP 23 (bKC 0x6c88e1d5df1f188240414088043e010083294809913377fe6d23aa570d14e90a3490b2d8ca548920214c4d80c0305800126261bef95a946d0f61ae1ba7e19991c06fe48220020838200019501514de7d915c6005fc2b03af2242242f43363d0182750e8956a2d0880022132210a0d8e0fe9b46e530594d70b12e84348e33817f92088a12c7f1381c4eb02d166f3ec8a3a9254c05fc020525c390bb12f5098144ab5168440011099108506c707f4da230794cc6b85c5f421a43b71614004081b8400192805229bcfcc89321492e1513d11a1a08b84a48691008a8730e060e2a02c8b377f4f58b0d21215a95c324791709490d2201150e605830b15016459bbfa7e161a4242b52b8648f22e12921a44022a1cc0b06060e2bce0fd3d62c3484856a570c10e25c221a95908e8a0b1aa51030340dd00a009416f827c28e01c0070301860877c707fd166ec2b09524df5c493f9d1416354a2060681ba01401282df04f851c03800e06030c10ef8e0ffa2cdd86b12a49beb8927f48d017f69850500323b84091931bbf1c9d631b024f0a0ee84cb029ed30cd002191dc2048c98ddf8d5c2c6b2f043e159dda1a065814f698668010c92048c98ddf8d58dd96325e087c2b3bee1860200283c1811250112377f1e9908644a4b80202ca85c171b86180800a0f06040852e707e3e3210c8949700405940b42e84b8cb529c77191c1704c2ec438010020c08060303d8e0fee72c7775e49dae1e1bca31fa431d195828305c23706030264004c019219377fa71f3b75b34e5c3a33ab210528dd46c7462010404426442141b1c1fd2e8248e0b2592d70bcbe8415a1a33c0a7b4c33400864902464c6efc58168dd963262087c2c2beb029fa634802289e114a02a29bbf2c1919ac49d900bf85a07d74d18690010a13c1020c57383f160642a6b089d4970ac9f10845c85a51e3b8c8e0b82617621c008010604030181ec707f72d60ac8775e49dae1f91d43812fb39ac21164f0821910e092377f5b8bc7ddcc05fc2e03a123243234ae3c905c47810106a183c707fad746124eb84e3f64695c7920b88f02020d43078e0ff5ae8c0c149d70a46f0cccba16025f71dc970ac17098bb21c01004302030307b1c2fba96158ae547bca7602fe218bc900e1141243363d01827622402905b71c70f22c31e0c6f3f461ba0149ae0f87fed4201539840aa11288382411098c40e6f7ef171aa00529523c802016583b0b94b22b928d4ca050895d1e4103000406f7eab50a9247757b8600f147812f8e6b084593c20864438248ddfd76371f7f3017f0b80e51) (bKC 0xd91078f5e719e6c242c288ac088581111bbf9edc85eb2e1533d21c36274b71f1584c022e22b0511b0d1bfff3591ba17665c2e4baf31098b809913b2654c5400150891c8506c707e9b53270794cc2b8645f4468681147152872090450a580b08e580590b377f9f78870b6190686f51700a15960f42e229c54a1c8482283d8260588e580b22cddfe7ac471c86866a2e0102b2c1d05c8a71528721208a0f6098160584e579c1fcf588e390d0cd45c31638943895a2c2380283f84e0385210702246eff3631d4b6170b58ee11047d0b1b2e20c0ec6478231dd05f0a3013005063e02008032c3bc1bc6efe8fb41eaeae22afee65e97880176414092342d42586060e1bdfaeb5d4bd65c2e5bc41c8695e3e32e0e11121198081c5e0a614cddff96c1644f58b8625f4879438d0210411a152b860c6eff2e0c87a970955e17)) (jP 55 (wFL 0x899f0ff7) (jP 53 (bKC 0x21998aa32126d00f9a343a7298c02640be927284c703d3d81a54e505010f864ff1806872410088939be682296021f004048f08c2e84cd831aed38702c82ddc082458e07edcfa50a043e1415ecc2d1c2845828a4ce6f9d62c07f816087c227b973111441e2ff04fc78d3c1e098840d74588406098379ff3678efbbfa8970d1de25888c4317532f01050807266005791e6effa586faeb84ae73659c0d85b8b6b6c0d84521e030099f9214030051c0fb6e6c738dbab970e9be15) (jP 68 (bKC 0x21998aae37745dcb2280f934620e37b029ec17783f5f4248441ef348c100d00190ae18087c2c6ffe1f5225302902043f0ba8ef5791211217a19b1e80c139ba053c5ea89208800d9ba4471012c4c0ce637105811048908f379eddc6e8b756563678538b8c1178a157905126c008cc2bc340a47138ddfca898491826043f0aa9e8890f79a460806800c8570c044626379f0fa912981804087e16d1dd720903400642b860223131bcf87a4a110300810fc2a1ba40f79a460806800c8570c044626379f0fa912981804821f85d471d720903400642b860223131bcf87a4a1103009043f0ac6e90c4cce8b048e5a92315bc0d7bd441c6efe31c5f828b2863b0049e10cfe38deac9621ec9ce6fdb0b8d8a093c1d9bae4353649ef95399053e4770467424643c34703d381b029e9e7012786b2f6c66247456321873023c036462cc25009084184688d102a2546f3e33261479da320a40d1f20f88ea5d8eb38ccc1ae067a238c4403e533110806441c37b02c9cb046a16701a859cdffd9ce8e43316b951c2878d7900802cc8b6174265874123cb1684c013120c8c4664f1159bffb328836c25089a3e419c9d59d12a1763b9c666167a238c4403e533110806441c37b02c9cb046a29d2339bcfb39d1c8668470a1e35e40200b2c2885c8333f08b16510145323016a031d1502772717379f1a65e8b2e093c02012603d0ba2383d705f7363cd8345c3181078434377efb78e4c7816f8571f6868b127811f16d0021924091931bbf16d168dca24bbb822f0b4af624f023e2da004323b849c98ddf8b68b461449777045e1695ec49e047c5b400864770811f1c1f16d168e2892eee08bc2d2b8958445e6216a6020aeab238ecde7e8c183014e06045f08c3ed0d115845126c008cc4a052389c6efe4fbc4c16c248c0de08be17a5c4a62188b500263168240a97239bbf8bd4463143064117c2e8b894c43116a004c62d048140a77383f17b88c62860c822f85d1732d79410e962008c26efcc04740744045e00809221385d798b8a77023cbea0b03ce288c81583086c4c85832264717b880cee25c5bb99b36604403f4d049c4a87a658ba6021f314c121209308c2508c1a1c780c32e703e6c9866388e605b708127883073255) (bKC 0x1d0ba1998aa4220b198eb817fb2580c40013432ae340a3205c84379f6d30bfec0a8117871c77a89160ac3312313932744dec081d26110970231918124538c8900a01d202946278085379fe90b1b7b098e3fa633858271f21477eaca5d89c9815d171c01e74106fc0e95f22226498de7e73ce7c1435c2fe34837db9b2760a6898c400e804031030be060e788e0860988b9bcfb674cfd84d1a617e6193b900602cc09817626a653ca81e8b13634c09823bc4906c41e72bc042a035243126eff302689df1fd31e61b09e7e4246bd592bb0996b458c4039c2101be0715e44098419bcfccf34846b0bf039067a7d969a2631003a0100c40c2f81839e2382182622e6f3ed9d349a34c2fcc327720ff3eb8b35a422b174040041d9af05889b84e33c228cb0a21146b8de7de0a403fc525e05de21e5d2110d1dc09fb4c282801915c6048c98ddf8e43745ce1808bc2d8f88d33bc09fb664bc48813315e34151c9c6efcb931bd179546811786aff448b0508f740d8b98081c72bfc6601252841bc7b1243312315aea8610849cdf8f423010087e0c61c48395849cdf88100d402010fc19c3a5781df0dae60871cafd08f02416783b7f4866862a7e785ff656f584b8a44237c3181010cb09711e707dfc3f4cfde0fe2102fe1e5df8761cf9b86e2984e0289024f0c8120a32002bc8b4ddfdceb067bbcc85c3ab79434ed4a616020984cc040c060590016724e6eff496c899f3432ccb86ea7181af76c0a03eec00138bee783af072ce3d)))))
  (_zz8 (_zz8 w m2 D g9 j c6 b3 e0) (_zz8 f7 t p9 f3 C d6 r ⟨b6,x⟩) (_zz8 f g6 J u b7 b1 S ⟨h6,rowX63⟩) (_zz8 I a0 A P c0 N k6 ⟨h7,Q⟩) (_zz8 g3 b2 L a5 h p6 b0 b4) (_zz8 a2 d0 g0 a7 k3 score62 uCri ⟨ud9,uAHE⟩) (_zz8 ucp uAj1 u79 uCrl uAj3 ub3 ubg ⟨uj6,plushirestD⟩) (_zz8 plushirestG plushirestM plushirestX pluslorestG pluslorestM pluslorestX plusmixB ⟨plusmixD,bad62⟩))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBO (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:umA .four true (k+4*H) o l a g yy R T v fee):
 0<=3*k-l+9*i-R+v+4*fee:=by
 have score62:=row62k r pr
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
 refine uDju (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) (restG:=((g-yy)%8)) (restM:=((xr+uu)%8)) (restX:=((xr)%8)) (restD:=((xr+uu+R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - tz;omega
 .clear * - la;omega
 .clear * - la;omega
 .clear * - ex ey je op we;omega
 .clear * - pa;omega
 .clear * - pe;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - score62;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r0;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
 .clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionFourM63
end ProofsCompanionFourM63
